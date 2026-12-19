import Submission.Input
import Submission.Codec

namespace HermiteSVP.FirstColumnCopy18

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 18-instruction (72-byte) single-inner-loop multi-limb first-column copy:
    uses `ld x9, 8(a0)` to eliminate input-pointer setup, folds input copy and
    sign-extension into a single loop via idempotent `srai x9, x9, 63` after `sd`,
    and computes inter-row gap `8 * (k - 1) * mi` directly.
    Cost: `(4 + 2 * mi + 5 * mo) * k + 8` cycles, 72 code bytes, 0 data bytes. -/
def image : Image := ⟨[
  0x00369893, --  0 (0x1000): slli x17, a3, 3
  0xfff60313, --  1 (0x1004): addi x6, a2, -1
  0x03130333, --  2 (0x1008): mul  x6, x6, x17
  0x00371913, --  3 (0x100c): slli x18, a4, 3
  0x01150433, --  4 (0x1010): add  x8, a0, x17
  0x012583b3, --  5 (0x1014): add  x7, a1, x18
  0x00850663, --  6 (0x1018): beq  a0, x8, +12
  0x00853483, --  7 (0x101c): ld   x9, 8(a0)
  0x00850513, --  8 (0x1020): addi a0, a0, 8
  0x0095b023, --  9 (0x1024): sd   x9, 0(a1)
  0x43f4d493, -- 10 (0x1028): srai x9, x9, 63
  0x00858593, -- 11 (0x102c): addi a1, a1, 8
  0xfe7594e3, -- 12 (0x1030): bne  a1, x7, -24
  0x00650533, -- 13 (0x1034): add  a0, a0, x6
  0xfcf59ce3, -- 14 (0x1038): bne  a1, a5, -40
  0x00100293, -- 15 (0x103c): addi t0, zero, 1
  0x00000513, -- 16 (0x1040): addi a0, zero, 0
  0x00000073  -- 17 (0x1044): ecall
], []⟩

private abbrev word := BitVec.ofNat 64
private def srcPtr (n mi row limb : Nat) := DIMENSION_INPUT_BASE + 8 * (row * (n * mi) + limb)
private def source (n mi row limb : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + row * (n * mi) + limb)
private def destination (n mi mo row limb : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + n * (n * mi)) + 8 * (row * mo + limb)

def padded (input : Nat → Nat → Word) (mi row limb : Nat) : Word :=
  if limb < mi then input row limb else (input row (mi - 1)).sshiftRight 63

private structure Sizes (n mi mo : Nat) : Prop where
  npos : 0 < n
  nmax : n ≤ 1024
  ipos : 0 < mi
  imax : mi ≤ 5
  order : mi < mo
  omax : mo ≤ 9

private theorem sshiftRight63_idem (w : Word) :
    (w.sshiftRight 63).sshiftRight 63 = w.sshiftRight 63 := by
  apply BitVec.eq_of_toInt_eq
  have h1 := BitVec.le_toInt w
  have h2 := BitVec.toInt_lt (x := w)
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  norm_num at h1 h2 ⊢
  omega

private theorem srcPtr_add8 (n mi row limb : Nat) :
    srcPtr n mi row limb + 8 = source n mi row limb := by
  unfold srcPtr source; omega

private theorem source_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb ≤ mi) :
    source n mi row limb ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem source_strict_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mi) :
    source n mi row limb + 8 ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem destination_bounds_le {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row ≤ n) (hl : limb ≤ mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES := by
  have nn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul sizes.nmax sizes.nmax
  have nni : n * (n * mi) ≤ 1024 * 1024 * 5 := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul nn sizes.imax
  have no : n * mo ≤ 1024 * 9 := Nat.mul_le_mul sizes.nmax sizes.omax
  have rows : row * mo ≤ n * mo := Nat.mul_le_mul_right mo hr
  have hl9 : limb ≤ 9 := le_trans hl sizes.omax
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE
  omega

private theorem destination_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES :=
  destination_bounds_le sizes (le_of_lt hr) (le_of_lt hl)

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

private theorem source_destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mi) (hlj : lj < mo) :
    word (source n mi i li) ≠ word (destination n mi mo j lj) := by
  have sep := source_strict_bounds sizes hi hli
  have finish := destination_bounds sizes hj hlj
  have order : destination n mi mo 0 0 ≤ destination n mi mo j lj := by
    unfold destination; omega
  unfold MEMORY_BYTES at finish
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mo) (hlj : lj < mo)
    (different : i ≠ j ∨ li ≠ lj) :
    word (destination n mi mo i li) ≠ word (destination n mi mo j lj) := by
  have bi := destination_bounds sizes hi hli
  have bj := destination_bounds sizes hj hlj
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  intro same
  by_cases rows : i = j
  · subst j; unfold destination at same; omega
  · rcases lt_or_gt_of_ne rows with h | h
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure CopyAccess (n mi mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ row < n, ∀ limb < mi,
    regions.permits image (word (source n mi row limb)).toNat 8 false = true
  store : ∀ row < n, ∀ limb < mo,
    regions.permits image (word (destination n mi mo row limb)).toNat 8 true = true

private structure MemoryReady (n mi mo : Nat) (input : Nat → Nat → Word)
    (row upto : Nat) (s : State) : Prop where
  inputs : ∀ i < n, ∀ limb < mi, s.getMem (word (source n mi i limb)) = input i limb
  outputs : ∀ i < n, ∀ limb < mo, (i < row ∨ i = row ∧ limb < upto) →
    s.getMem (word (destination n mi mo i limb)) = padded input mi i limb

private theorem MemoryReady.congr {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = s.getMem a) : MemoryReady n mi mo input row upto t := by
  constructor
  · intro i hi limb hl; rw [mem]; exact ready.inputs i hi limb hl
  · intro i hi limb hl before; rw [mem]; exact ready.outputs i hi limb hl before

private theorem MemoryReady.store {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (sizes : Sizes n mi mo) (hr : row < n) (hu : upto < mo)
    (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = if a = word (destination n mi mo row upto)
      then padded input mi row upto else s.getMem a) :
    MemoryReady n mi mo input row (upto + 1) t := by
  constructor
  · intro i hi limb hl
    rw [mem, if_neg (source_destination_ne sizes hi hr hl hu), ready.inputs i hi limb hl]
  · intro i hi limb hl before
    by_cases same : i = row ∧ limb = upto
    · rcases same with ⟨rfl, rfl⟩; rw [mem, if_pos rfl]
    · have ne : i ≠ row ∨ limb ≠ upto := by omega
      rw [mem, if_neg (destination_ne sizes hi hr hl hu ne)]
      exact ready.outputs i hi limb hl (by omega)

private theorem MemoryReady.advance {n mi mo row : Nat} {input : Nat → Nat → Word}
    {s : State} (ready : MemoryReady n mi mo input row mo s) :
    MemoryReady n mi mo input (row + 1) 0 s := by
  refine ⟨ready.inputs, ?_⟩
  intro i hi limb hl before
  exact ready.outputs i hi limb hl (by omega)

private structure RowRegs (n mi mo : Nat) (s : State) : Prop where
  gap : s.getReg .x6 = word (8 * ((n - 1) * mi))
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  inBytes : s.getReg .x17 = word (8 * mi)
  outBytes : s.getReg .x18 = word (8 * mo)

private structure AtRow (n mi mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if row < n then 0x1010 else 0x103c
  regs : RowRegs n mi mo s
  src : s.getReg .x10 = word (srcPtr n mi row 0)
  dst : s.getReg .x11 = word (destination n mi mo row 0)
  memory : MemoryReady n mi mo input row 0 s

private structure AtInner (n mi mo row index : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if index < mo then 0x1018 else 0x1034
  regs : RowRegs n mi mo s
  src : s.getReg .x10 = word (srcPtr n mi row (min index mi))
  endSrc : s.getReg .x8 = word (srcPtr n mi row mi)
  dst : s.getReg .x11 = word (destination n mi mo row index)
  endDst : s.getReg .x7 = word (destination n mi mo row mo)
  sign : mi ≤ index → s.getReg .x9 = (input row (mi - 1)).sshiftRight 63
  memory : MemoryReady n mi mo input row index s

/-! ### Single-instruction state transition lemmas (avoid nested definitional unfolding) -/

private theorem sd_props (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 ∧
    (∀ r, (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.SD rs1 rs2 off)).getMem a =
      if a = s.getReg rs1 + signExtend12 off then s.getReg rs2 else s.getMem a) := by
  refine ⟨rfl, fun r => rfl, fun a => ?_⟩
  simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem]

private theorem srai_props (s : State) (rd rs1 : Reg) (sh : BitVec 6) (hrd : rd ≠ .x0) :
    (execInstrBr s (.SRAI rd rs1 sh)).pc = s.pc + 4 ∧
    (execInstrBr s (.SRAI rd rs1 sh)).getReg rd = (s.getReg rs1).sshiftRight sh.toNat ∧
    (∀ r, r ≠ rd → (execInstrBr s (.SRAI rd rs1 sh)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.SRAI rd rs1 sh)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem addi_props (s : State) (rd rs1 : Reg) (imm : BitVec 12) (hrd : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 ∧
    (execInstrBr s (.ADDI rd rs1 imm)).getReg rd = s.getReg rs1 + signExtend12 imm ∧
    (∀ r, r ≠ rd → (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.ADDI rd rs1 imm)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem slli_props (s : State) (rd rs1 : Reg) (sh : BitVec 6) (hrd : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = s.pc + 4 ∧
    (execInstrBr s (.SLLI rd rs1 sh)).getReg rd = s.getReg rs1 <<< sh.toNat ∧
    (∀ r, r ≠ rd → (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.SLLI rd rs1 sh)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem add_props (s : State) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = s.pc + 4 ∧
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 ∧
    (∀ r, r ≠ rd → (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.ADD rd rs1 rs2)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem mul_props (s : State) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0) :
    (execInstrBr s (.MUL rd rs1 rs2)).pc = s.pc + 4 ∧
    (execInstrBr s (.MUL rd rs1 rs2)).getReg rd = s.getReg rs1 * s.getReg rs2 ∧
    (∀ r, r ≠ rd → (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.MUL rd rs1 rs2)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem ld_props (s : State) (rd rs1 : Reg) (off : BitVec 12) (hrd : rd ≠ .x0) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 ∧
    (execInstrBr s (.LD rd rs1 off)).getReg rd = s.getMem (s.getReg rs1 + signExtend12 off) ∧
    (∀ r, r ≠ rd → (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.LD rd rs1 off)).getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem beq_props (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ a b off)).pc =
      (if s.getReg a = s.getReg b then s.pc + signExtend13 off else s.pc + 4) ∧
    (∀ r, (execInstrBr s (.BEQ a b off)).getReg r = s.getReg r) ∧
    (∀ x, (execInstrBr s (.BEQ a b off)).getMem x = s.getMem x) := by
  refine ⟨?_, fun r => ?_, fun x => ?_⟩
  · simp only [execInstrBr, beq_iff_eq]; split <;> rfl
  · dsimp only [execInstrBr]; split <;> rfl
  · dsimp only [execInstrBr]; split <;> rfl

private theorem bne_props (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE a b off)).pc =
      (if s.getReg a ≠ s.getReg b then s.pc + signExtend13 off else s.pc + 4) ∧
    (∀ r, (execInstrBr s (.BNE a b off)).getReg r = s.getReg r) ∧
    (∀ x, (execInstrBr s (.BNE a b off)).getMem x = s.getMem x) := by
  refine ⟨?_, fun r => ?_, fun x => ?_⟩
  · simp only [execInstrBr, bne_iff_ne]; split <;> rfl
  · dsimp only [execInstrBr]; split <;> rfl
  · dsimp only [execInstrBr]; split <;> rfl

/-- Execute the shared store/sign/advance/branch suffix (4 instructions, 4 cycles) from `pc = 0x1024`. -/
private theorem store_suffix {n mi mo row index : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hi : index < mo) (pc : s.pc = 0x1024)
    (regs : RowRegs n mi mo s)
    (src : s.getReg .x10 = word (srcPtr n mi row (min (index + 1) mi)))
    (endSrc : s.getReg .x8 = word (srcPtr n mi row mi))
    (dst : s.getReg .x11 = word (destination n mi mo row index))
    (endDst : s.getReg .x7 = word (destination n mi mo row mo))
    (val : s.getReg .x9 = padded input mi row index)
    (mem : MemoryReady n mi mo input row index s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      AtInner n mi mo row (index + 1) input next := by
  let s1 := execInstrBr s (.SD .x11 .x9 0)
  obtain ⟨p1_pc, p1_reg, p1_mem⟩ := sd_props s .x11 .x9 0
  let s2 := execInstrBr s1 (.SRAI .x9 .x9 63)
  obtain ⟨p2_pc, p2_x9, p2_reg, p2_mem⟩ := srai_props s1 .x9 .x9 63 (by decide)
  let s3 := execInstrBr s2 (.ADDI .x11 .x11 8)
  obtain ⟨p3_pc, p3_x11, p3_reg, p3_mem⟩ := addi_props s2 .x11 .x11 8 (by decide)
  let next := execInstrBr s3 (.BNE .x11 .x7 (-24))
  obtain ⟨p4_pc, p4_reg, p4_mem⟩ := bne_props s3 .x11 .x7 (-24)
  have at1 : s1.pc = 0x1028 := by rw [p1_pc, pc]; decide
  have at2 : s2.pc = 0x102c := by rw [p2_pc, at1]; decide
  have at3 : s3.pc = 0x1030 := by rw [p3_pc, at2]; decide
  have storeOK : accessValid (s.getReg .x11) 8 = true := by
    rw [dst]; apply access_word (destination_bounds sizes hr hi)
    unfold destination DIMENSION_INPUT_BASE; omega
  have g0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.SD .x11 .x9 0)) (by decide) pc rfl)
    · simp only [instructionMemoryAllowed, memAccess, signExtend12, show (0 : BitVec 12).signExtend 64 = 0#64 by decide,
        BitVec.add_zero, dst]
      exact access.store row hr index hi
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12,
        show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero, storeOK, ↓reduceIte]
      rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 10 (.base (.SRAI .x9 .x9 63)) (by decide) at1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 11 (.base (.ADDI .x11 .x11 8)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 12 (.base (.BNE .x11 .x7 (-24))) (by decide) at3 rfl) rfl rfl
  have s3Other (r : Reg) (h9 : r ≠ .x9) (h11 : r ≠ .x11) : s3.getReg r = s.getReg r := by
    rw [p3_reg r h11, p2_reg r h9, p1_reg r]
  have nextDst : s3.getReg .x11 = word (destination n mi mo row (index + 1)) := by
    rw [p3_x11, p2_reg .x11 (by decide), p1_reg .x11, dst, show signExtend12 8 = word 8 by decide,
      ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have nextEndDst : s3.getReg .x7 = word (destination n mi mo row mo) := by
    rw [s3Other .x7 (by decide) (by decide)]; exact endDst
  have hse24 : (0x1030 : Word) + signExtend13 (-24) = 0x1018 := by decide
  have nextPC : next.pc = if index + 1 < mo then 0x1018 else 0x1034 := by
    rw [p4_pc, nextDst, nextEndDst, at3]
    by_cases more : index + 1 < mo
    · have b1 := destination_bounds_le sizes (le_of_lt hr) (le_of_lt more)
      have b2 := destination_bounds_le sizes (le_of_lt hr) (le_refl mo)
      unfold MEMORY_BYTES at b1 b2
      have ne := encoded_ne (a := destination n mi mo row (index + 1)) (b := destination n mi mo row mo)
        (by omega) (by omega) (by unfold destination; omega)
      rw [if_pos ne, if_pos more, hse24]
    · have heq : index + 1 = mo := by omega
      rw [heq, if_neg (by intro h; exact h rfl), if_neg (by omega)]; decide
  have nextMem (a : Word) : next.getMem a = if a = word (destination n mi mo row index)
      then padded input mi row index else s.getMem a := by
    rw [p4_mem a, p3_mem a, p2_mem a, p1_mem a, show signExtend12 0 = 0#64 by decide,
      BitVec.add_zero, dst, val]
  refine ⟨next, ((g0.thenDo g1).thenDo g2).thenDo g3,
    nextPC, ?_, ?_, ?_, ?_, ?_, ?_, MemoryReady.store sizes hr hi mem nextMem⟩
  · constructor
    · rw [p4_reg, s3Other .x6 (by decide) (by decide)]; exact regs.gap
    · rw [p4_reg, s3Other .x15 (by decide) (by decide)]; exact regs.endOut
    · rw [p4_reg, s3Other .x17 (by decide) (by decide)]; exact regs.inBytes
    · rw [p4_reg, s3Other .x18 (by decide) (by decide)]; exact regs.outBytes
  · rw [p4_reg, s3Other .x10 (by decide) (by decide)]; exact src
  · rw [p4_reg, s3Other .x8 (by decide) (by decide)]; exact endSrc
  · rw [p4_reg]; exact nextDst
  · rw [p4_reg]; exact nextEndDst
  · intro hge
    rw [p4_reg, p3_reg .x9 (by decide), p2_x9, p1_reg .x9, val]
    change (padded input mi row index).sshiftRight 63 = _
    by_cases hlt : index < mi
    · have heq : index = mi - 1 := by omega
      have hpos : 0 < mi := sizes.ipos
      simp [padded, heq, hpos]
    · simp only [padded, if_neg hlt]
      exact sshiftRight63_idem _

private def innerStepCost (mi index : Nat) : Nat := if index < mi then 7 else 5

private theorem inner_step {n mi mo row index : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hi : index < mo) (stateAt : AtInner n mi mo row index input s) :
    ∃ next, GuardedRuns regions image s next (innerStepCost mi index) (innerStepCost mi index) ∧
      AtInner n mi mo row (index + 1) input next := by
  have pc : s.pc = 0x1018 := stateAt.pc.trans (if_pos hi)
  have bZero := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
  unfold MEMORY_BYTES at bZero
  by_cases hlt : index < mi
  · have hmin : min index mi = index := Nat.min_eq_left (le_of_lt hlt)
    have hmin' : min (index + 1) mi = index + 1 := Nat.min_eq_left hlt
    have srcEq : s.getReg .x10 = word (srcPtr n mi row index) := by simpa [hmin] using stateAt.src
    have b1 := source_bounds sizes hr (le_of_lt hlt)
    have b2 := source_bounds sizes hr (le_refl mi)
    have hlt1 : srcPtr n mi row index < 2 ^ 64 := by have := srcPtr_add8 n mi row index; omega
    have hlt2 : srcPtr n mi row mi < 2 ^ 64 := by have := srcPtr_add8 n mi row mi; omega
    have hne : word (srcPtr n mi row index) ≠ word (srcPtr n mi row mi) :=
      encoded_ne hlt1 hlt2 (by unfold srcPtr; omega)
    let s1 := execInstrBr s (.BEQ .x10 .x8 12)
    obtain ⟨p1_pc, p1_reg, p1_mem⟩ := beq_props s .x10 .x8 12
    have at1 : s1.pc = 0x101c := by rw [p1_pc, srcEq, stateAt.endSrc, if_neg hne, pc]; decide
    have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s 6 (.base (.BEQ .x10 .x8 12)) (by decide) pc rfl) rfl rfl
    have loadAddr : s1.getReg .x10 + signExtend12 8 = word (source n mi row index) := by
      rw [p1_reg, srcEq, show signExtend12 8 = word 8 by decide, ← BitVec.ofNat_add, srcPtr_add8]
    have loadOK : accessValid (s1.getReg .x10 + signExtend12 8) 8 = true := by
      rw [loadAddr]
      have sep := source_strict_bounds sizes hr hlt
      apply access_word (by unfold MEMORY_BYTES; omega)
      unfold source DIMENSION_INPUT_BASE; omega
    let s2 := execInstrBr s1 (.LD .x9 .x10 8)
    obtain ⟨p2_pc, p2_x9, p2_reg, p2_mem⟩ := ld_props s1 .x9 .x10 8 (by decide)
    let s3 := execInstrBr s2 (.ADDI .x10 .x10 8)
    obtain ⟨p3_pc, p3_x10, p3_reg, p3_mem⟩ := addi_props s2 .x10 .x10 8 (by decide)
    have at2 : s2.pc = 0x1020 := by rw [p2_pc, at1]; decide
    have at3 : s3.pc = 0x1024 := by rw [p3_pc, at2]; decide
    have g1 : GuardedRuns regions image s1 s2 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s1 7 (.base (.LD .x9 .x10 8)) (by decide) at1 rfl)
      · simp only [instructionMemoryAllowed, memAccess, loadAddr]; exact access.load row hr index hlt
      · simp only [ordinaryStep, memoryArgumentsValid, memAccess, loadOK, ↓reduceIte]
        rfl
    have g2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s2 8 (.base (.ADDI .x10 .x10 8)) (by decide) at2 rfl) rfl rfl
    have s3Other (r : Reg) (h9 : r ≠ .x9) (h10 : r ≠ .x10) : s3.getReg r = s.getReg r := by
      rw [p3_reg r h10, p2_reg r h9, p1_reg r]
    have s3Src : s3.getReg .x10 = word (srcPtr n mi row (min (index + 1) mi)) := by
      rw [hmin', p3_x10, p2_reg .x10 (by decide), p1_reg .x10, srcEq,
        show signExtend12 8 = word 8 by decide, ← BitVec.ofNat_add]
      apply congrArg word; unfold srcPtr; omega
    have s3Val : s3.getReg .x9 = padded input mi row index := by
      rw [p3_reg .x9 (by decide), p2_x9, loadAddr, p1_mem, stateAt.memory.inputs row hr index hlt]
      simp only [padded, if_pos hlt]
    have s3Regs : RowRegs n mi mo s3 :=
      ⟨by rw [s3Other .x6 (by decide) (by decide)]; exact stateAt.regs.gap,
       by rw [s3Other .x15 (by decide) (by decide)]; exact stateAt.regs.endOut,
       by rw [s3Other .x17 (by decide) (by decide)]; exact stateAt.regs.inBytes,
       by rw [s3Other .x18 (by decide) (by decide)]; exact stateAt.regs.outBytes⟩
    have s3Mem : MemoryReady n mi mo input row index s3 :=
      stateAt.memory.congr (fun a => by rw [p3_mem a, p2_mem a, p1_mem a])
    obtain ⟨next, suf, fin⟩ := store_suffix sizes access hr hi at3 s3Regs s3Src
      (by rw [s3Other .x8 (by decide) (by decide)]; exact stateAt.endSrc)
      (by rw [s3Other .x11 (by decide) (by decide)]; exact stateAt.dst)
      (by rw [s3Other .x7 (by decide) (by decide)]; exact stateAt.endDst)
      s3Val s3Mem
    refine ⟨next, ?_, fin⟩
    simpa only [innerStepCost, if_pos hlt] using ((g0.thenDo g1).thenDo g2).thenDo suf
  · have hge : mi ≤ index := by omega
    have hmin : min index mi = mi := Nat.min_eq_right hge
    have hmin' : min (index + 1) mi = mi := Nat.min_eq_right (by omega)
    have srcEq : s.getReg .x10 = word (srcPtr n mi row mi) := by simpa [hmin] using stateAt.src
    let s1 := execInstrBr s (.BEQ .x10 .x8 12)
    obtain ⟨p1_pc, p1_reg, p1_mem⟩ := beq_props s .x10 .x8 12
    have at1 : s1.pc = 0x1024 := by rw [p1_pc, srcEq, stateAt.endSrc, if_pos rfl, pc]; decide
    have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s 6 (.base (.BEQ .x10 .x8 12)) (by decide) pc rfl) rfl rfl
    have s1Src : s1.getReg .x10 = word (srcPtr n mi row (min (index + 1) mi)) := by
      rw [hmin', p1_reg]; exact srcEq
    have s1Val : s1.getReg .x9 = padded input mi row index := by
      rw [p1_reg, stateAt.sign hge]; simp only [padded, if_neg hlt]
    have s1RowRegs : RowRegs n mi mo s1 :=
      ⟨by rw [p1_reg]; exact stateAt.regs.gap,
       by rw [p1_reg]; exact stateAt.regs.endOut,
       by rw [p1_reg]; exact stateAt.regs.inBytes,
       by rw [p1_reg]; exact stateAt.regs.outBytes⟩
    obtain ⟨next, suf, fin⟩ := store_suffix sizes access hr hi at1 s1RowRegs s1Src
      (by rw [p1_reg]; exact stateAt.endSrc)
      (by rw [p1_reg]; exact stateAt.dst)
      (by rw [p1_reg]; exact stateAt.endDst)
      s1Val (stateAt.memory.congr p1_mem)
    refine ⟨next, ?_, fin⟩
    simpa only [innerStepCost, if_neg hlt] using g0.thenDo suf

private theorem inner_steps {n mi mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (stateAt : AtInner n mi mo row 0 input s) (k : Nat) (hk : k ≤ mo) :
    ∃ finish, GuardedRuns regions image s finish (5 * k + 2 * min k mi) (5 * k + 2 * min k mi) ∧
      AtInner n mi mo row k input finish := by
  induction k with
  | zero => exact ⟨s, by simpa using GuardedRuns.zero regions image s, stateAt⟩
  | succ k ih =>
    obtain ⟨middle, prev, midway⟩ := ih (by omega)
    obtain ⟨finish, step, last⟩ := inner_step sizes access hr (by omega) midway
    have hcost : (5 * k + 2 * min k mi) + innerStepCost mi k = 5 * (k + 1) + 2 * min (k + 1) mi := by
      unfold innerStepCost; split <;> omega
    exact ⟨finish, by simpa only [hcost] using prev.thenDo step, last⟩

def rowCost (mi mo : Nat) : Nat := 4 + 2 * mi + 5 * mo

private theorem row_step {n mi mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (stateAt : AtRow n mi mo row input s) :
    ∃ next, GuardedRuns regions image s next (rowCost mi mo) (rowCost mi mo) ∧
      AtRow n mi mo (row + 1) input next := by
  let s1 := execInstrBr s (.ADD .x8 .x10 .x17)
  obtain ⟨p1_pc, p1_x8, p1_reg, p1_mem⟩ := add_props s .x8 .x10 .x17 (by decide)
  let s2 := execInstrBr s1 (.ADD .x7 .x11 .x18)
  obtain ⟨p2_pc, p2_x7, p2_reg, p2_mem⟩ := add_props s1 .x7 .x11 .x18 (by decide)
  have pc : s.pc = 0x1010 := stateAt.pc.trans (if_pos hr)
  have at1 : s1.pc = 0x1014 := by rw [p1_pc, pc]; decide
  have at2 : s2.pc = 0x1018 := by rw [p2_pc, at1]; decide
  have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 4 (.base (.ADD .x8 .x10 .x17)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 5 (.base (.ADD .x7 .x11 .x18)) (by decide) at1 rfl) rfl rfl
  have hmoPos : 0 < mo := lt_trans sizes.ipos sizes.order
  have s2Reg (r : Reg) (h7 : r ≠ .x7) (h8 : r ≠ .x8) : s2.getReg r = s.getReg r := by
    rw [p2_reg r h7, p1_reg r h8]
  have s2Mem (a : Word) : s2.getMem a = s.getMem a := by
    rw [p2_mem a, p1_mem a]
  have innerStart : AtInner n mi mo row 0 input s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => False.elim (by have := sizes.ipos; omega), ?_⟩
    · rw [if_pos hmoPos]; exact at2
    · exact ⟨by rw [s2Reg .x6 (by decide) (by decide)]; exact stateAt.regs.gap,
             by rw [s2Reg .x15 (by decide) (by decide)]; exact stateAt.regs.endOut,
             by rw [s2Reg .x17 (by decide) (by decide)]; exact stateAt.regs.inBytes,
             by rw [s2Reg .x18 (by decide) (by decide)]; exact stateAt.regs.outBytes⟩
    · rw [s2Reg .x10 (by decide) (by decide)]; simpa using stateAt.src
    · rw [p2_reg .x8 (by decide), p1_x8, stateAt.src, stateAt.regs.inBytes, ← BitVec.ofNat_add]
      apply congrArg word; unfold srcPtr; omega
    · rw [s2Reg .x11 (by decide) (by decide)]; exact stateAt.dst
    · rw [p2_x7, p1_reg .x11 (by decide), p1_reg .x18 (by decide), stateAt.dst,
        stateAt.regs.outBytes, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination; omega
    · exact stateAt.memory.congr s2Mem
  obtain ⟨done, inner, doneAt⟩ := inner_steps sizes access hr innerStart mo (le_refl mo)
  have donePC : done.pc = 0x1034 := by simpa using doneAt.pc
  let s3 := execInstrBr done (.ADD .x10 .x10 .x6)
  obtain ⟨p3_pc, p3_x10, p3_reg, p3_mem⟩ := add_props done .x10 .x10 .x6 (by decide)
  let next := execInstrBr s3 (.BNE .x11 .x15 (-40))
  obtain ⟨p4_pc, p4_reg, p4_mem⟩ := bne_props s3 .x11 .x15 (-40)
  have at3 : s3.pc = 0x1038 := by rw [p3_pc, donePC]; decide
  have g2 : GuardedRuns regions image done s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image done 13 (.base (.ADD .x10 .x10 .x6)) (by decide) donePC rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 14 (.base (.BNE .x11 .x15 (-40))) (by decide) at3 rfl) rfl rfl
  have steps := (((g0.thenDo g1).thenDo inner).thenDo g2).thenDo g3
  have cost : 1 + 1 + (5 * mo + 2 * min mo mi) + 1 + 1 = rowCost mi mo := by
    unfold rowCost; have := sizes.order; omega
  rw [cost] at steps
  refine ⟨next, steps, ?_⟩
  have dstEq : destination n mi mo row mo = destination n mi mo (row + 1) 0 := by
    unfold destination; ring
  have s3Dst : s3.getReg .x11 = word (destination n mi mo (row + 1) 0) := by
    rw [p3_reg .x11 (by decide), doneAt.dst, dstEq]
  have s3End : s3.getReg .x15 = word (destination n mi mo n 0) := by
    rw [p3_reg .x15 (by decide)]; exact doneAt.regs.endOut
  have hse40 : (0x1038 : Word) + signExtend13 (-40) = 0x1010 := by decide
  have nextPC : next.pc = if row + 1 < n then 0x1010 else 0x103c := by
    rw [p4_pc, s3Dst, s3End, at3]
    by_cases more : row + 1 < n
    · have b1 := destination_bounds_le sizes (le_of_lt more) (Nat.zero_le mo)
      have b2 := destination_bounds_le sizes (le_refl n) (Nat.zero_le mo)
      unfold MEMORY_BYTES at b1 b2
      have hmul_lt : (row + 1) * mo < n * mo := Nat.mul_lt_mul_of_pos_right more hmoPos
      have ne := encoded_ne (a := destination n mi mo (row + 1) 0) (b := destination n mi mo n 0)
        (by omega) (by omega) (by unfold destination; omega)
      rw [if_pos ne, if_pos more, hse40]
    · have heq : row + 1 = n := by omega
      rw [heq, if_neg (by intro h; exact h rfl), if_neg (by omega)]; decide
  have nextMem (a : Word) : next.getMem a = done.getMem a := by
    rw [p4_mem a, p3_mem a]
  refine ⟨nextPC, ?_, ?_, ?_, doneAt.memory.advance.congr nextMem⟩
  · constructor
    · rw [p4_reg, p3_reg .x6 (by decide)]; exact doneAt.regs.gap
    · rw [p4_reg]; exact s3End
    · rw [p4_reg, p3_reg .x17 (by decide)]; exact doneAt.regs.inBytes
    · rw [p4_reg, p3_reg .x18 (by decide)]; exact doneAt.regs.outBytes
  · rw [p4_reg, p3_x10]
    have hmin : min mo mi = mi := Nat.min_eq_right sizes.order.le
    rw [doneAt.src, hmin, doneAt.regs.gap, ← BitVec.ofNat_add]
    apply congrArg word
    unfold srcPtr
    have hnpos := sizes.npos
    have hmul : (n - 1) * mi + mi = n * mi := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    have hrow : (row + 1) * (n * mi) = row * (n * mi) + n * mi := by ring
    omega
  · rw [p4_reg]; exact s3Dst

private theorem row_steps {n mi mo : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (stateAt : AtRow n mi mo 0 input s) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image s finish (rowCost mi mo * k) (rowCost mi mo * k) ∧
      AtRow n mi mo k input finish := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, stateAt⟩
  | succ k ih =>
    obtain ⟨middle, previous, midway⟩ := ih (by omega)
    obtain ⟨finish, step, last⟩ := row_step sizes access (by omega) midway
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, last⟩

private theorem execute_copy {n mi mo fuel : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (enough : rowCost mi mo * n + 8 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n mi mo 0 0))
    (count : s.getReg .x12 = word n) (inputWidth : s.getReg .x13 = word mi)
    (outputWidth : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination n mi mo n 0))
    (inputs : ∀ row < n, ∀ limb < mi, s.getMem (word (source n mi row limb)) = input row limb) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ row < n, ∀ limb < mo, result.state.getMem (word (destination n mi mo row limb)) =
        padded input mi row limb) ∧ result.cycles = rowCost mi mo * n + 8 := by
  let s1 := execInstrBr s (.SLLI .x17 .x13 3)
  obtain ⟨p1_pc, p1_x17, p1_reg, p1_mem⟩ := slli_props s .x17 .x13 3 (by decide)
  let s2 := execInstrBr s1 (.ADDI .x6 .x12 (-1))
  obtain ⟨p2_pc, p2_x6, p2_reg, p2_mem⟩ := addi_props s1 .x6 .x12 (-1) (by decide)
  let s3 := execInstrBr s2 (.MUL .x6 .x6 .x17)
  obtain ⟨p3_pc, p3_x6, p3_reg, p3_mem⟩ := mul_props s2 .x6 .x6 .x17 (by decide)
  let s4 := execInstrBr s3 (.SLLI .x18 .x14 3)
  obtain ⟨p4_pc, p4_x18, p4_reg, p4_mem⟩ := slli_props s3 .x18 .x14 3 (by decide)
  have at1 : s1.pc = 0x1004 := by rw [p1_pc, pc]; decide
  have at2 : s2.pc = 0x1008 := by rw [p2_pc, at1]; decide
  have at3 : s3.pc = 0x100c := by rw [p3_pc, at2]; decide
  have at4 : s4.pc = 0x1010 := by rw [p4_pc, at3]; decide
  have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x17 .x13 3)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x6 .x12 (-1))) (by decide) at1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.MUL .x6 .x6 .x17)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 3 (.base (.SLLI .x18 .x14 3)) (by decide) at3 rfl) rfl rfl
  have shift8 (x : Nat) : word x <<< 3 = word (8 * x) := by
    have h2 : BitVec.twoPow 64 3 = word 8 := by decide
    rw [BitVec.shiftLeft_eq_mul_twoPow, h2, ← BitVec.ofNat_mul, Nat.mul_comm]
  have sub1 : word n + signExtend12 (-1) = word (n - 1) := by
    have hm1 : signExtend12 (-1) = (-1#64 : Word) := by decide
    have hadd : word (n - 1) + 1#64 = word n := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel sizes.npos]
    have hcancel : (1#64 : Word) + (-1#64) = 0#64 := by decide
    rw [hm1, ← hadd, BitVec.add_assoc, hcancel, BitVec.add_zero]
  have s4Mem (a : Word) : s4.getMem a = s.getMem a := by
    rw [p4_mem a, p3_mem a, p2_mem a, p1_mem a]
  have s1x17 : s1.getReg .x17 = word (8 * mi) := by
    rw [p1_x17, inputWidth]; exact shift8 mi
  have s2x6 : s2.getReg .x6 = word (n - 1) := by
    rw [p2_x6, p1_reg .x12 (by decide), count, sub1]
  have s3x6 : s3.getReg .x6 = word (8 * ((n - 1) * mi)) := by
    rw [p3_x6, s2x6, p2_reg .x17 (by decide), s1x17, ← BitVec.ofNat_mul]
    apply congrArg word; ring
  have s4x18 : s4.getReg .x18 = word (8 * mo) := by
    rw [p4_x18, p3_reg .x14 (by decide), p2_reg .x14 (by decide), p1_reg .x14 (by decide), outputWidth]
    exact shift8 mo
  have row0 : AtRow n mi mo 0 input s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos sizes.npos]; exact at4
    · refine ⟨?_, ?_, ?_, s4x18⟩
      · rw [p4_reg .x6 (by decide)]; exact s3x6
      · rw [p4_reg .x15 (by decide), p3_reg .x15 (by decide), p2_reg .x15 (by decide), p1_reg .x15 (by decide)]; exact endOut
      · rw [p4_reg .x17 (by decide), p3_reg .x17 (by decide), p2_reg .x17 (by decide)]; exact s1x17
    · rw [p4_reg .x10 (by decide), p3_reg .x10 (by decide), p2_reg .x10 (by decide), p1_reg .x10 (by decide)]; simpa [srcPtr] using src
    · rw [p4_reg .x11 (by decide), p3_reg .x11 (by decide), p2_reg .x11 (by decide), p1_reg .x11 (by decide)]; exact dst
    · refine ⟨fun i hi limb hl => by rw [s4Mem]; exact inputs i hi limb hl, ?_⟩
      intro i hi limb hl before; omega
  obtain ⟨finish, rows, rowEnd⟩ := row_steps sizes access row0 n (le_refl n)
  have finishedPC : finish.pc = 0x103c := by simpa using rowEnd.pc
  let s5 := execInstrBr finish (.ADDI .x5 .x0 1)
  obtain ⟨p5_pc, p5_x5, _, p5_mem⟩ := addi_props finish .x5 .x0 1 (by decide)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  obtain ⟨p6_pc, p6_x10, p6_reg, p6_mem⟩ := addi_props s5 .x10 .x0 0 (by decide)
  have at5 : s5.pc = 0x1040 := by rw [p5_pc, finishedPC]; decide
  have at6 : s6.pc = 0x1044 := by rw [p6_pc, at5]; decide
  have setHalt : GuardedRuns regions image finish s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 15 (.base (.ADDI .x5 .x0 1)) (by decide) finishedPC rfl) rfl rfl
  have setStatus : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 16 (.base (.ADDI .x10 .x0 0)) (by decide) at5 rfl) rfl rfl
  have hs6x5 : s6.getReg .x5 = 1 := by
    rw [p6_reg .x5 (by decide), p5_x5, show finish.getReg .x0 = 0#64 from rfl]; decide
  have hs6x10 : s6.getReg .x10 = 0 := by
    rw [p6_x10, show s5.getReg .x0 = 0#64 from rfl]; decide
  have hs6Mem (a : Word) : s6.getMem a = finish.getMem a := by
    rw [p6_mem a, p5_mem a]
  have steps := (((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo rows).thenDo setHalt).thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s6 17 (.base .ECALL) (by decide) at6 rfl)
    hs6x5 hs6x10 (fuel - (rowCost mi mo * n + 7))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + rowCost mi mo * n + 1 + 1) +
    (fuel - (rowCost mi mo * n + 7) + 1) by omega, halted]
  exact ⟨rfl, fun i hi limb hl => by
    dsimp only; rw [hs6Mem]; exact rowEnd.memory.outputs i hi limb hl (Or.inl hi), by dsimp; omega⟩

private theorem copyAccess {p n a b : Nat} (sizes : Sizes n (inputLimbs p) (outputLimbs p a b))
    (S : Nat) : CopyAccess n (inputLimbs p) (outputLimbs p a b) (dimensionRegions p n image S a b) := by
  constructor
  · intro row hr limb hl
    have sep := source_strict_bounds sizes hr hl
    have finish := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
    have address : source n (inputLimbs p) row limb < 2 ^ 64 := by unfold MEMORY_BYTES at finish; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n)
        (source n (inputLimbs p) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      constructor
      · unfold source; omega
      · simpa only [destination, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, inputBytes, Nat.mul_assoc] using sep
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro row hr limb hl
    have finish := destination_bounds sizes hr hl
    have address : destination n (inputLimbs p) (outputLimbs p a b) row limb < 2 ^ 64 := by
      unfold MEMORY_BYTES at finish; omega
    have rows := Nat.mul_le_mul_right (outputLimbs p a b) (Nat.succ_le_of_lt hr)
    simp only [Nat.succ_mul] at rows
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n a b)
        (destination n (inputLimbs p) (outputLimbs p a b) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq, riscvDimensionOutputBase, inputBytes, outputBytes,
        destination, Nat.mul_assoc]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem decodeSigned_congr {width : Nat} {f g : Nat → Word}
    (same : ∀ j < width, f j = g j) : decodeSigned width f = decodeSigned width g := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
    cases width with
    | zero => exact congrArg BitVec.toInt (same 0 (by decide))
    | succ width =>
      change (f 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => f (j + 1)) =
        (g 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => g (j + 1))
      rw [same 0 (by omega), ih (fun j hj => same (j + 1) (by omega))]

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 1024)
    (S a b : Nat) (order : inputLimbs p < outputLimbs p a b) (outMax : outputLimbs p a b ≤ 9)
    (enough : rowCost (inputLimbs p) (outputLimbs p a b) * n + 8 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p n image S a b))
    result.exit = .success ∧ riscvDimensionOutput p n a b result.state =
      (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      result.cycles = rowCost (inputLimbs p) (outputLimbs p a b) * n + 8 := by
  have inputPositive : 0 < inputLimbs p := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have inputMax : inputLimbs p ≤ 5 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have sizes : Sizes n (inputLimbs p) (outputLimbs p a b) :=
    ⟨pos, by omega, inputPositive, inputMax, order, outMax⟩
  let encoded : Nat → Nat → Word := fun row limb =>
    if h : row < n then signedLimb (basis ⟨row, h⟩ ⟨0, pos⟩) limb else 0
  let initial := riscvDimensionInitial p image basis S a b
  have base : riscvDimensionOutputBase p n = destination n (inputLimbs p) (outputLimbs p a b) 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc]
  have endBase : riscvDimensionOutputBase p n + outputBytes p n a b =
      destination n (inputLimbs p) (outputLimbs p a b) n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, Nat.mul_assoc]
  have words : ∀ row < n, ∀ limb < inputLimbs p,
      initial.getMem (word (source n (inputLimbs p) row limb)) = encoded row limb := by
    intro row hr limb hl
    have got := dimensionInitial_limb hp hn image basis S a b ⟨row, hr⟩ ⟨0, pos⟩ limb hl
    simpa only [initial, encoded, dif_pos hr, source, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using got
  obtain ⟨halted, outputs, cycles⟩ := execute_copy initial encoded sizes (copyAccess sizes S) enough
    rfl rfl (congrArg word base) rfl rfl rfl (congrArg word endBase) words
  refine ⟨halted, ?_, cycles⟩
  funext i
  have encoded_eq (j : Nat) : encoded i.val j = signedLimb (basis i ⟨0, pos⟩) j := by
    simp only [encoded, dif_pos i.isLt, Fin.eta]
  change decodeSigned (outputLimbs p a b) (fun j =>
    (execute image W initial (some (dimensionRegions p n image S a b))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * outputLimbs p a b + j)))) = _
  calc
    _ = decodeSigned (outputLimbs p a b) (fun j => padded encoded (inputLimbs p) i.val j) := by
      apply decodeSigned_congr
      intro j hj
      simpa only [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc] using outputs i.val i.isLt j hj
    _ = decodeSigned (inputLimbs p) (signedLimb (basis i ⟨0, pos⟩)) := by
      simpa only [padded, encoded_eq] using
        Starter.decodeSigned_sign_extend inputPositive order.le (signedLimb (basis i ⟨0, pos⟩))
    _ = basis i ⟨0, pos⟩ := by
      have bits : riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 := by
        simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
        omega
      have cap := (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by decide) bits)
      have absolute : |basis i ⟨0, pos⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast cap
      exact decodeSigned_signedLimb inputPositive _ (abs_lt.mp absolute).1.le (abs_lt.mp absolute).2

end HermiteSVP.FirstColumnCopy18
