import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the row stride and `x5` holds `1` (used for both the `output_limbs` check
and the final HALT syscall). Each trip copies one signed coordinate (1 or 2 limbs
depending on `a4`), advances both pointers, and decrements the row count. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00100293, -- addi x5, zero, 1
  0x00853383, -- ld   x7, 8(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x00858593, -- addi a1, a1, 8
  0x00570863, -- beq  a4, x5, 16
  0x43f3d393, -- srai x7, x7, 63
  0x0075b023, -- sd   x7, 0(a1)
  0x00858593, -- addi a1, a1, 8
  0x00650533, -- add  a0, a0, x6
  0xfff60613, -- addi a2, a2, -1
  0xfc061ee3, -- bne  a2, zero, -36
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n ow row limb : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (ow * row + limb)
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n ow i j limb : Nat} (dims : n ≤ 64) (how : ow ≤ 2)
    (hi : i < n) (hj : j < n) (hl : limb < ow) :
    source n i + 8 ≤ destination n ow j limb ∧ destination n ow j limb + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hdst : ow * j + limb < 2 * 64 := by nlinarith
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n ow row limb : Nat) :
    destination n ow row limb % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n ow : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, ∀ l < ow, regions.permits image (word (destination n ow i l)).toNat 8 true = true

private theorem outputLimbs_one_or_two {p : Nat} (hp : p ≤ 64) :
    outputLimbs p 34359738360 1 = 1 ∨ outputLimbs p 34359738360 1 = 2 := by
  simp only [outputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
    BASIS_ROUNDING_BITS, OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT, WORD_BITS,
    Nat.ceilDiv_eq_add_pred_div]
  have hbl : Nat.log2 ((34359738360 + 1 - 1) / 1) = 34 := by decide
  rw [hbl]
  omega

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 64) (S : Nat) :
    CopyAccess n (outputLimbs p 34359738360 1)
      (dimensionRegions p n image S 34359738360 1) := by
  have iw : inputLimbs p = 1 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
      BASIS_ROUNDING_BITS, SIGN_BIT_COUNT, WORD_BITS, Nat.ceilDiv_eq_add_pred_div]
    omega
  have how : outputLimbs p 34359738360 1 ≤ 2 := by
    rcases outputLimbs_one_or_two hp with h | h <;> omega
  have how_pos : 0 < outputLimbs p 34359738360 1 := by
    rcases outputLimbs_one_or_two hp with h | h <;> omega
  constructor
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (ow := outputLimbs p 34359738360 1) (limb := 0)
      (by omega) how hi hi how_pos
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi l hl
    obtain ⟨_, hend⟩ := address_bounds (by omega) how hi hi hl
    have haddr : destination n (outputLimbs p 34359738360 1) i l < 2^64 := by
      unfold MEMORY_BYTES at hend; omega
    have hlin : outputLimbs p 34359738360 1 * i + l < n * outputLimbs p 34359738360 1 := by
      have := Nat.mul_le_mul_left (outputLimbs p 34359738360 1) (show i + 1 ≤ n by omega)
      nlinarith
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination n (outputLimbs p 34359738360 1) i l) 8 = true := by
      simp only [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw,
        Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · omega
      · nlinarith
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n ow i j l : Nat} (dims : n ≤ 64) (how : ow ≤ 2)
    (hi : i < n) (hj : j < n) (hl : l < ow) :
    word (source n i) ≠ word (destination n ow j l) := by
  obtain ⟨h, h64⟩ := address_bounds dims how hi hj hl
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem getMem_exec_addi (st : State) (rd rs1 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a := by
  simp [execInstrBr, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getMem_exec_add (st : State) (rd rs1 rs2 : Reg) (a : Word) :
    (execInstrBr st (.ADD rd rs1 rs2)).getMem a = st.getMem a := by
  simp [execInstrBr, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getMem_exec_srai (st : State) (rd rs1 : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr st (.SRAI rd rs1 sh)).getMem a = st.getMem a := by
  simp [execInstrBr, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_addi_ne (st : State) (rd rs1 r : Reg) (imm : BitVec 12) (h : r ≠ rd) :
    (execInstrBr st (.ADDI rd rs1 imm)).getReg r = st.getReg r := by
  simp only [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  split
  · rfl
  · split <;> simp [h]

private theorem getReg_exec_add_ne (st : State) (rd rs1 rs2 r : Reg) (h : r ≠ rd) :
    (execInstrBr st (.ADD rd rs1 rs2)).getReg r = st.getReg r := by
  simp only [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  split
  · rfl
  · split <;> simp [h]

private theorem getReg_exec_sd (st : State) (rs1 rs2 r : Reg) (imm : BitVec 12) :
    (execInstrBr st (.SD rs1 rs2 imm)).getReg r = st.getReg r := by
  simp [execInstrBr, MachineState.getReg, MachineState.setMem, MachineState.setPC]

private theorem getMem_exec_sd (st : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr st (.SD rs1 rs2 imm)).getMem a =
      if a = st.getReg rs1 + signExtend12 imm then st.getReg rs2 else st.getMem a := by
  simp [execInstrBr, MachineState.getMem, MachineState.setMem, MachineState.setPC]

private theorem getReg_exec_addi_eq (st : State) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr st (.ADDI rd rs1 imm)).getReg rd = st.getReg rs1 + signExtend12 imm := by
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

private def rowCycles (ow : Nat) : Nat := if ow = 1 then 7 else 10

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds the low limb and (when `ow = 2`) sign-extended high limb. -/
private structure AtRow (n ow index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1008 else 0x1030
  one : s.getReg .x5 = 1#64
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n ow index 0)
  count : s.getReg .x12 = word (n - index)
  outLimbs : s.getReg .x14 = word ow
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n ow i.val 0)) = input i
  outputsHi : ow = 2 → ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n ow i.val 1)) = (input i).sshiftRight 63

set_option maxHeartbeats 800000 in
private theorem row_step {n ow index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (dims : n ≤ 64)
    (how : ow = 1 ∨ ow = 2) (hi : index < n) (row : AtRow n ow index input s) :
    ∃ next, GuardedRuns regions image s next (rowCycles ow) (rowCycles ow) ∧
      AtRow n ow (index + 1) input next := by
  have how_le : ow ≤ 2 := by rcases how with rfl | rfl <;> omega
  have how_pos : 0 < ow := by rcases how with rfl | rfl <;> omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADDI .x11 .x11 8)
  let s4 := execInstrBr s3 (.BEQ .x14 .x5 16)

  have pc : s.pc = 0x1008 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x100c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1010 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1014 := by change s2.pc + 4 = _; rw [at2]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate0, inMemory0⟩ := address_bounds dims how_le hi hi how_pos
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK0 : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word inMemory0 (destination_aligned _ _ _ _)

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 2 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store0 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 3 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi 0 how_pos
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK0]; rfl
  have advDst0 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 4 (.base (.ADDI .x11 .x11 8)) (by decide) at2 rfl) rfl rfl
  have beqInstr : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 5 (.base (.BEQ .x14 .x5 16)) (by decide) at3 rfl) rfl rfl
  have prefixRun := load.thenDo store0 |>.thenDo advDst0 |>.thenDo beqInstr

  rcases how with rfl | rfl
  · -- Case ow = 1: BEQ is taken, jumping to 0x1024
    have s4_pc : s4.pc = 0x1024 := by
      have h14 : s3.getReg .x14 = 1#64 := row.outLimbs
      have h5 : s3.getReg .x5 = 1#64 := row.one
      simp [s4, execInstrBr, h14, h5, MachineState.setPC, at3, signExtend13]
    let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
    let s6 := execInstrBr s5 (.ADDI .x12 .x12 (-1))
    let next := execInstrBr s6 (.BNE .x12 .x0 (-36))
    have at5 : s5.pc = 0x1028 := by change s4.pc + 4 = _; rw [s4_pc]; rfl
    have at6 : s6.pc = 0x102c := by change s5.pc + 4 = _; rw [at5]; rfl
    have advSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s4 9 (.base (.ADD .x10 .x10 .x6)) (by decide) s4_pc rfl) rfl rfl
    have countDown : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s5 10 (.base (.ADDI .x12 .x12 (-1))) (by decide) at5 rfl) rfl rfl
    have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s6 11 (.base (.BNE .x12 .x0 (-36))) (by decide) at6 rfl) rfl rfl
    refine ⟨next, prefixRun.thenDo advSrc |>.thenDo countDown |>.thenDo branch, ?_⟩
    have s4Regs (r : Reg) : s4.getReg r = s3.getReg r := by
      dsimp [s4, execInstrBr]; split <;> simp
    have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
      dsimp [next, execInstrBr]; split <;> simp
    have counter : s6.getReg .x12 = word (n - (index + 1)) := by
      change s5.getReg .x12 + signExtend12 (-1) = _
      change s4.getReg .x12 + signExtend12 (-1) = _
      rw [s4Regs]; change s.getReg .x12 + signExtend12 (-1) = _; rw [row.count, decrement hi]
    have nextPC : next.pc = if index + 1 < n then 0x1008 else 0x1030 := by
      by_cases more : index + 1 < n
      · have ne := encoded_ne (a := n - (index + 1)) (b := 0) (by omega) (by decide) (by omega)
        change word (n - (index + 1)) ≠ 0#64 at ne
        simp [next, execInstrBr, counter, ne, more, MachineState.setPC, at6,
          show s6.getReg .x0 = 0 from rfl, signExtend13]
      · have done : n - (index + 1) = 0 := by omega
        simp [next, execInstrBr, counter, done, more, MachineState.setPC, at6,
          show s6.getReg .x0 = 0 from rfl, word]
    have nextMem (a : Word) : next.getMem a = if a = word (destination n 1 index 0) then
        input ⟨index, hi⟩ else s.getMem a := by
      have m1 : next.getMem a = s6.getMem a := by dsimp [next, execInstrBr]; split <;> simp
      have m2 : s4.getMem a = s3.getMem a := by dsimp [s4, execInstrBr]; split <;> simp
      rw [m1]; change s4.getMem a = _; rw [m2]
      change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
      rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]
    refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => False.elim (by omega)⟩
    · rw [nextRegs]; change s4.getReg .x5 = _; rw [s4Regs]; exact row.one
    · rw [nextRegs]; change s4.getReg .x6 = _; rw [s4Regs]; exact row.stride
    · rw [nextRegs]; change s4.getReg .x10 + s4.getReg .x6 = _
      rw [s4Regs, s4Regs]; change s.getReg .x10 + s.getReg .x6 = _
      rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
    · rw [nextRegs]; change s4.getReg .x11 = _; rw [s4Regs]
      change s.getReg .x11 + word 8 = _
      rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
    · rw [nextRegs]; exact counter
    · rw [nextRegs]; change s4.getReg .x14 = _; rw [s4Regs]; exact row.outLimbs
    · intro i; rw [nextMem, if_neg (read_write_separate dims how_le i.isLt hi how_pos), row.inputs]
    · intro i earlier; by_cases same : i.val = index
      · subst index; rw [nextMem, if_pos rfl]
      · have bound := (address_bounds dims how_le hi i.isLt how_pos).2
        unfold MEMORY_BYTES at bound inMemory0
        have ne : word (destination n 1 i.val 0) ≠ word (destination n 1 index 0) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        rw [nextMem, if_neg ne, row.outputsLo i (by omega)]
  · -- Case ow = 2: BEQ is not taken, falling through to 0x1018
    have s4_pc : s4.pc = 0x1018 := by
      have h14 : s3.getReg .x14 = 2#64 := row.outLimbs
      have h5 : s3.getReg .x5 = 1#64 := row.one
      simp [s4, execInstrBr, h14, h5, MachineState.setPC, at3]
    have s4Regs (r : Reg) : s4.getReg r = s3.getReg r := by
      dsimp [s4, execInstrBr]; split <;> simp
    let s5 := execInstrBr s4 (.SRAI .x7 .x7 63)
    let s6 := execInstrBr s5 (.SD .x11 .x7 0)
    let s7 := execInstrBr s6 (.ADDI .x11 .x11 8)
    let s8 := execInstrBr s7 (.ADD .x10 .x10 .x6)
    let s9 := execInstrBr s8 (.ADDI .x12 .x12 (-1))
    let next := execInstrBr s9 (.BNE .x12 .x0 (-36))
    have at5 : s5.pc = 0x101c := by change s4.pc + 4 = _; rw [s4_pc]; rfl
    have at6 : s6.pc = 0x1020 := by change s5.pc + 4 = _; rw [at5]; rfl
    have at7 : s7.pc = 0x1024 := by change s6.pc + 4 = _; rw [at6]; rfl
    have at8 : s8.pc = 0x1028 := by change s7.pc + 4 = _; rw [at7]; rfl
    have at9 : s9.pc = 0x102c := by change s8.pc + 4 = _; rw [at8]; rfl
    have dst1 : s5.getReg .x11 = word (destination n 2 index 1) := by
      change s4.getReg .x11 = _; rw [s4Regs]
      change s.getReg .x11 + word 8 = _
      rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
    obtain ⟨_, inMemory1⟩ := address_bounds dims how_le hi hi (show 1 < 2 by omega)
    have storeOK1 : accessValid (s5.getReg .x11) 8 = true := by
      rw [dst1]; exact access_word inMemory1 (destination_aligned _ _ _ _)
    have sraiInstr : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s4 6 (.base (.SRAI .x7 .x7 63)) (by decide) s4_pc rfl) rfl rfl
    have store1 : GuardedRuns regions image s5 s6 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s5 7 (.base (.SD .x11 .x7 0)) (by decide) at5 rfl)
      · change regions.permits image (s5.getReg .x11 + 0#64).toNat 8 true = true
        rw [BitVec.add_zero, dst1]; exact access.store index hi 1 (by omega)
      change (if accessValid (s5.getReg .x11 + 0#64) 8 then some s6 else none) = _
      rw [BitVec.add_zero, storeOK1]; rfl
    have advDst1 : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s6 8 (.base (.ADDI .x11 .x11 8)) (by decide) at6 rfl) rfl rfl
    have advSrc : GuardedRuns regions image s7 s8 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s7 9 (.base (.ADD .x10 .x10 .x6)) (by decide) at7 rfl) rfl rfl
    have countDown : GuardedRuns regions image s8 s9 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s8 10 (.base (.ADDI .x12 .x12 (-1))) (by decide) at8 rfl) rfl rfl
    have branch : GuardedRuns regions image s9 next 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s9 11 (.base (.BNE .x12 .x0 (-36))) (by decide) at9 rfl) rfl rfl
    refine ⟨next, prefixRun.thenDo sraiInstr |>.thenDo store1 |>.thenDo advDst1
      |>.thenDo advSrc |>.thenDo countDown |>.thenDo branch, ?_⟩
    have nextRegs (r : Reg) : next.getReg r = s9.getReg r := by
      dsimp [next, execInstrBr]; split <;> simp
    have counter : s9.getReg .x12 = word (n - (index + 1)) := by
      change s8.getReg .x12 + signExtend12 (-1) = _
      change s4.getReg .x12 + signExtend12 (-1) = _
      rw [s4Regs]; change s.getReg .x12 + signExtend12 (-1) = _; rw [row.count, decrement hi]
    have nextPC : next.pc = if index + 1 < n then 0x1008 else 0x1030 := by
      by_cases more : index + 1 < n
      · have ne := encoded_ne (a := n - (index + 1)) (b := 0) (by omega) (by decide) (by omega)
        change word (n - (index + 1)) ≠ 0#64 at ne
        simp [next, execInstrBr, counter, ne, more, MachineState.setPC, at9,
          show s9.getReg .x0 = 0 from rfl, signExtend13]
      · have done : n - (index + 1) = 0 := by omega
        simp [next, execInstrBr, counter, done, more, MachineState.setPC, at9,
          show s9.getReg .x0 = 0 from rfl, word]
    have x7val : s4.getReg .x7 = input ⟨index, hi⟩ := by
      rw [s4Regs]; change s.getMem (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    have nextMem (a : Word) : next.getMem a =
        if a = word (destination n 2 index 1) then (input ⟨index, hi⟩).sshiftRight 63
        else if a = word (destination n 2 index 0) then input ⟨index, hi⟩
        else s.getMem a := by
      have m1 : next.getMem a = s9.getMem a := by dsimp [next, execInstrBr]; split <;> simp
      have m2 : s4.getMem a = s3.getMem a := by dsimp [s4, execInstrBr]; split <;> simp
      have m6 : s6.getMem a = if a = s5.getReg .x11 + 0#64 then s5.getReg .x7 else s5.getMem a :=
        getMem_exec_sd s5 .x11 .x7 0 a
      have hx7' : s5.getReg .x7 = (input ⟨index, hi⟩).sshiftRight 63 := by
        change (s4.getReg .x7).sshiftRight 63 = _; rw [x7val]
      have m5 : s5.getMem a = s4.getMem a := getMem_exec_srai s4 .x7 .x7 63 a
      have m3 : s3.getMem a = s2.getMem a := getMem_exec_addi s2 .x11 .x11 8 a
      have m2' : s2.getMem a = if a = s1.getReg .x11 + 0#64 then s1.getReg .x7 else s1.getMem a :=
        getMem_exec_sd s1 .x11 .x7 0 a
      have hs1_11 : s1.getReg .x11 = word (destination n 2 index 0) := row.dst
      have hs1_7 : s1.getReg .x7 = input ⟨index, hi⟩ := by
        change s.getMem (s.getReg .x10 + 8) = _; rw [srcWord, row.inputs ⟨index, hi⟩]
      have m1' : s1.getMem a = s.getMem a := rfl
      have m9 : s9.getMem a = s6.getMem a :=
        Eq.trans (getMem_exec_addi s8 .x12 .x12 (-1) a)
          (Eq.trans (getMem_exec_add s7 .x10 .x10 .x6 a)
            (getMem_exec_addi s6 .x11 .x11 8 a))
      rw [m1, m9, m6, BitVec.add_zero, dst1, hx7', m5, m2, m3, m2', BitVec.add_zero, hs1_11,
        hs1_7, m1']
    refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; change s4.getReg .x5 = _; rw [s4Regs]; exact row.one
    · rw [nextRegs]; change s4.getReg .x6 = _; rw [s4Regs]; exact row.stride
    · rw [nextRegs]; change s4.getReg .x10 + s4.getReg .x6 = _
      rw [s4Regs, s4Regs]; change s.getReg .x10 + s.getReg .x6 = _
      rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
    · rw [nextRegs]
      have h11 : s9.getReg .x11 = s7.getReg .x11 :=
        Eq.trans (getReg_exec_addi_ne s8 .x12 .x12 .x11 (-1) (by decide))
          (getReg_exec_add_ne s7 .x10 .x10 .x6 .x11 (by decide))
      have h7 : s7.getReg .x11 = s6.getReg .x11 + signExtend12 8 :=
        getReg_exec_addi_eq s6 .x11 .x11 8 (by decide)
      have h11' : s6.getReg .x11 = s5.getReg .x11 := getReg_exec_sd s5 .x11 .x7 .x11 0
      rw [h11, h7, h11', dst1]
      change word _ + word 8 = _
      rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
    · rw [nextRegs]; exact counter
    · rw [nextRegs]; change s4.getReg .x14 = _; rw [s4Regs]; exact row.outLimbs
    · intro i
      rw [nextMem, if_neg (read_write_separate dims how_le i.isLt hi (by omega)),
        if_neg (read_write_separate dims how_le i.isLt hi (by omega)), row.inputs]
    · intro i earlier
      have bound0 := (address_bounds dims how_le hi i.isLt (by omega : 0 < 2)).2
      unfold MEMORY_BYTES at bound0 inMemory0 inMemory1
      have ne1 : word (destination n 2 i.val 0) ≠ word (destination n 2 index 1) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne1]
      by_cases same : i.val = index
      · subst index; rw [if_pos rfl]
      · have ne0 : word (destination n 2 i.val 0) ≠ word (destination n 2 index 0) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        rw [if_neg ne0, row.outputsLo i (by omega)]
    · intro _ i earlier
      have bound1 := (address_bounds dims how_le hi i.isLt (by omega : 1 < 2)).2
      unfold MEMORY_BYTES at bound1 inMemory0 inMemory1
      by_cases same : i.val = index
      · subst index; rw [nextMem, if_pos rfl]
      · have ne1 : word (destination n 2 i.val 1) ≠ word (destination n 2 index 1) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        have ne0 : word (destination n 2 i.val 1) ≠ word (destination n 2 index 0) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        rw [nextMem, if_neg ne1, if_neg ne0, row.outputsHi rfl i (by omega)]

/-- Compose the checked loop one row at a time. -/
private theorem copy_rows {n ow : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (dims : n ≤ 64)
    (how : ow = 1 ∨ ow = 2) (initial : AtRow n ow 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (rowCycles ow * k) (rowCycles ow * k) ∧
      AtRow n ow k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims how (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n ow fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (pos : 0 < n) (dims : n ≤ 64)
    (how : ow = 1 ∨ ow = 2) (enough : rowCycles ow * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n ow 0 0)) (count : s.getReg .x12 = word n)
    (outLimbs : s.getReg .x14 = word ow)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n ow i.val 0)) = input i) ∧
      (ow = 2 → ∀ i : Fin n, result.state.getMem (word (destination n ow i.val 1)) =
        (input i).sshiftRight 63) ∧
      result.cycles = rowCycles ow * n + 4 := by
  let s0 := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr s0 (.ADDI .x5 .x0 1)
  have at0 : s0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have e0 : GuardedRuns regions image s s0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have e1 : GuardedRuns regions image s0 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 1 (.base (.ADDI .x5 .x0 1)) (by decide) at0 rfl) rfl rfl
  have entry := e0.thenDo e1
  have atZero : AtRow n ow 0 input start := by
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, outLimbs, inputs,
      fun _ h => False.elim (by omega), fun _ _ h => False.elim (by omega)⟩
    · change s0.pc + 4 = if 0 < n then _ else _; rw [at0, if_pos pos]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · exact count
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims how atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1030 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1034 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have setStatus : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 12 (.base (.ADDI .x10 .x0 0)) (by decide) afterLoop rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setStatus
  have haltReg : s1.getReg .x5 = 1#64 := copied.one
  have halted := steps.halt_success (fetch_of_code image s1 13 (.base .ECALL) (by decide) at1 rfl)
    haltReg rfl (fuel - (rowCycles ow * n + 4))
  dsimp only
  rw [show fuel = (1 + 1 + rowCycles ow * n + 1) + (fuel - (rowCycles ow * n + 4) + 1) by omega,
    halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun h i => copied.outputsHi h i i.isLt,
    by dsimp; omega⟩

private theorem decode_two_limbs (x : Int) (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toNat + (2 : Int) ^ 64 * ((BitVec.ofInt 64 x).sshiftRight 63).toInt = x := by
  have htoInt : (BitVec.ofInt 64 x).toInt = x := BitVec.toInt_ofInt_eq_self (by decide) hlo hhi
  have hmsb : ((BitVec.ofInt 64 x).sshiftRight 63).toInt = if x < 0 then -1 else 0 := by
    rw [BitVec.toInt_sshiftRight, htoInt, Int.shiftRight_eq_div_pow]
    split_ifs with h <;> omega
  rw [hmsb]
  have htoNat := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 x)
  rw [htoInt] at htoNat
  split_ifs at htoNat with h1 <;> split_ifs with h2 <;> omega

/-- The copy loop fits the common budget at every dimension and precision through 64. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 10 * n + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
      (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 10 * n + 4 := by
  let initial := riscvDimensionInitial p image basis S 34359738360 1
  have iw : inputLimbs p = 1 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
      BASIS_ROUNDING_BITS, SIGN_BIT_COUNT, WORD_BITS, Nat.ceilDiv_eq_add_pred_div]
    omega
  have how := outputLimbs_one_or_two hp
  have base : riscvDimensionOutputBase p n = destination n (outputLimbs p 34359738360 1) 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hrc : rowCycles (outputLimbs p 34359738360 1) ≤ 10 := by
    unfold rowCycles; split <;> omega
  have enough' : rowCycles (outputLimbs p 34359738360 1) * n + 4 ≤ W := by nlinarith
  obtain ⟨succeeded, outputsLo, outputsHi, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp S) pos (by omega) how enough'
    rfl rfl (congrArg word base) rfl rfl (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, by nlinarith [cycles]⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 32 := by
    simp only [riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      Nat.ceilDiv_eq_add_pred_div]
    omega
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) bits
  have habs : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 := lt_of_lt_of_le entry hpow
  have hlo : -(2 ^ 63) ≤ basis i ⟨0, pos⟩ := by omega
  have hhi : basis i ⟨0, pos⟩ < 2 ^ 63 := by omega
  rcases how with how1 | how2
  · simp only [riscvDimensionOutput, how1, decodeSigned, Nat.mul_one, Nat.add_zero]
    have hmem := outputsLo i
    rw [how1] at hmem
    have haddr : riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    rw [haddr]
    exact (congrArg BitVec.toInt hmem).trans (BitVec.toInt_ofInt_eq_self (by decide) hlo hhi)
  · simp only [riscvDimensionOutput, how2, decodeSigned, Nat.add_zero]
    have h0 := outputsLo i
    have h1 := outputsHi how2 i
    rw [how2] at h0 h1
    have haddr0 : riscvDimensionOutputBase p n + 8 * (i.val * 2) =
        destination n 2 i.val 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]; ring
    have haddr1 : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) =
        destination n 2 i.val 1 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]; ring
    rw [haddr0, haddr1, h0, h1]
    exact decode_two_limbs _ hlo hhi

end HermiteSVP.FirstColumnCopy
