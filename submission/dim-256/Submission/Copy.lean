import Submission.Input
import Submission.Codec

set_option maxHeartbeats 1000000

namespace HermiteSVP.CompactMid

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 25-instruction compact two-loop first-column copy for cutoffs 189..288:
    dispatches on inputLimbs == 1 (mi=1 loop handles outputLimbs 2 or 3;
    mi=2 loop handles outputLimbs 3). -/
def image : Image := ⟨[
  0x00371913, --  0 (0x1000): slli x18, x14, 3
  0x00100293, --  1 (0x1004): addi x5, x0, 1
  0x02568a63, --  2 (0x1008): beq  x13, x5, +52   (to 0x103c)
  0x00461313, --  3 (0x100c): slli x6, x12, 4
  0x00853483, --  4 (0x1010): ld   x9, 8(x10)
  0x0095b023, --  5 (0x1014): sd   x9, 0(x11)
  0x01053483, --  6 (0x1018): ld   x9, 16(x10)
  0x0095b423, --  7 (0x101c): sd   x9, 8(x11)
  0x43f4d493, --  8 (0x1020): srai x9, x9, 63
  0x0095b823, --  9 (0x1024): sd   x9, 16(x11)
  0x00650533, -- 10 (0x1028): add  x10, x10, x6
  0x012585b3, -- 11 (0x102c): add  x11, x11, x18
  0xfef590e3, -- 12 (0x1030): bne  x11, x15, -32  (to 0x1010)
  0x00000513, -- 13 (0x1034): addi x10, x0, 0
  0x00000073, -- 14 (0x1038): ecall
  0x00361313, -- 15 (0x103c): slli x6, x12, 3
  0x00853483, -- 16 (0x1040): ld   x9, 8(x10)
  0x0095b023, -- 17 (0x1044): sd   x9, 0(x11)
  0x43f4d493, -- 18 (0x1048): srai x9, x9, 63
  0x0095b423, -- 19 (0x104c): sd   x9, 8(x11)
  0x0095b823, -- 20 (0x1050): sd   x9, 16(x11)
  0x00650533, -- 21 (0x1054): add  x10, x10, x6
  0x012585b3, -- 22 (0x1058): add  x11, x11, x18
  0xfef592e3, -- 23 (0x105c): bne  x11, x15, -28  (to 0x1040)
  0xfd5ff06f  -- 24 (0x1060): jal  x0, -44        (to 0x1034)
], []⟩

set_option maxRecDepth 100000 in
theorem image_length : image.code.length = 25 := by decide +kernel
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


private theorem se12_0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
private theorem se12_8 : signExtend12 (8 : BitVec 12) = word 8 := by decide
private theorem se12_16 : signExtend12 (16 : BitVec 12) = word 16 := by decide
private theorem se12_24 : signExtend12 (24 : BitVec 12) = word 24 := by decide

private theorem word_shl3 (m : Nat) : word m <<< (3 : Nat) = word (8 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * word 8 = word (8 * m)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem word_shl4 (m : Nat) : word m <<< (4 : Nat) = word (16 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * word 16 = word (16 * m)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem outputBytes_eq (p k a b : Nat) :
    outputBytes p k a b = 8 * (k * outputLimbs p a b) := by
  unfold outputBytes; ring

private theorem inputBytes_eq (p k mi : Nat) (hmi : inputLimbs p = mi) :
    inputBytes p k = 8 * (1 + k * k * mi) := by
  unfold inputBytes; rw [hmi]

private theorem fixed_le {N p k a b : Nat} (hkp : k ≤ p) (hpN : p ≤ N) :
    fixedSpaceBits p k image a b ≤ fixedSpaceBits N N image a b := by
  have hkN : k ≤ N := hkp.trans hpN
  have hmi : inputLimbs p ≤ inputLimbs N := inputLimbs_mono hpN
  have hmo : outputLimbs p a b ≤ outputLimbs N a b := outputLimbs_mono hpN
  have hsq : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  have hin : k * k * inputLimbs p ≤ N * N * inputLimbs N := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p a b ≤ N * outputLimbs N a b := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes N N := by
    unfold inputBytes
    exact Nat.mul_le_mul_left 8 (Nat.add_le_add_left hin 1)
  have hout_bytes : outputBytes p k a b ≤ outputBytes N N a b := by
    unfold outputBytes
    rw [show 8 * k * outputLimbs p a b = 8 * (k * outputLimbs p a b) by ring,
        show 8 * N * outputLimbs N a b = 8 * (N * outputLimbs N a b) by ring]
    exact Nat.mul_le_mul_left 8 hout
  unfold fixedSpaceBits
  have hsum : image.byteSize + inputBytes p k + outputBytes p k a b ≤
      image.byteSize + inputBytes N N + outputBytes N N a b := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hsum) (33 * WORD_BITS)

private theorem scratch_eight {N p k S a b : Nat}
    (hkp : k ≤ p) (hpN : p ≤ N) (hS : fixedSpaceBits N N image a b + 64 ≤ S) :
    8 ≤ (S - fixedSpaceBits p k image a b) / 8 := by
  have hfixed := fixed_le (a := a) (b := b) hkp hpN
  have hle : 64 ≤ S - fixedSpaceBits p k image a b := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2 (by omega)

private structure Access (n mi mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, ∀ l < mi,
    regions.permits image (word (source n mi i l)).toNat 8 false = true
  store : ∀ i < n, ∀ l ≤ mo,
    regions.permits image (word (destination n mi mo i l)).toNat 8 true = true

private theorem access_of_layout {N p k mi mo S a b : Nat}
    (sizes : Sizes k mi mo) (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 1024)
    (hmi : inputLimbs p = mi) (hmo : outputLimbs p a b = mo)
    (hS : fixedSpaceBits N N image a b + 64 ≤ S) :
    Access k mi mo (dimensionRegions p k image S a b) := by
  have hkN : k ≤ N := hkp.trans hpN
  have hbase : riscvDimensionOutputBase p k =
      DIMENSION_INPUT_BASE + 8 * (1 + k * k * mi) := by
    simp [riscvDimensionOutputBase, inputBytes_eq p k mi hmi]
  have houtBytes : outputBytes p k a b = 8 * (k * mo) := by
    rw [outputBytes_eq, hmo]
  have hscratch : 8 ≤ (S - fixedSpaceBits p k image a b) / 8 :=
    scratch_eight hkp hpN hS
  have hscrBase : riscvDimensionOutputBase p k + outputBytes p k a b =
      DIMENSION_INPUT_BASE + 8 * (1 + k * k * mi) + 8 * (k * mo) := by
    rw [hbase, houtBytes]
  have hword_lt (x : Nat) (hx : x + 8 ≤ MEMORY_BYTES) : x < 2 ^ 64 := by
    unfold MEMORY_BYTES at hx; omega
  have in_contains (i l : Nat) (hi : i < k) (hl : l < mi) :
      regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
        (source k mi i l) 8 = true := by
    simp only [regionContains, decide_eq_true_eq]
    unfold source
    rw [inputBytes_eq p k mi hmi]
    have hi1 : i + 1 ≤ k := by omega
    have hstep : (i + 1) * (k * mi) ≤ k * (k * mi) := Nat.mul_le_mul_right (k * mi) hi1
    have h2 : (i + 1) * (k * mi) = i * (k * mi) + k * mi := by ring
    have h6 : k * (k * mi) = k * k * mi := by ring
    have h3 : l + 1 ≤ k * mi := by
      have hlm : l + 1 ≤ mi := by omega
      exact hlm.trans (Nat.le_mul_of_pos_left mi sizes.npos)
    have h4 : i * (k * mi) + l + 1 ≤ i * (k * mi) + k * mi := Nat.add_le_add_left h3 _
    have h5 : i * (k * mi) + k * mi ≤ k * k * mi := by omega
    have h1 : i * (k * mi) + l + 1 ≤ k * k * mi := h4.trans h5
    omega
  have out_contains (i l : Nat) (hi : i < k) (hl : l < mo) :
      regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destination k mi mo i l) 8 = true := by
    simp only [regionContains, decide_eq_true_eq]
    rw [hbase, houtBytes]
    unfold destination
    rw [← Nat.mul_assoc k k mi]
    have hi1 : i + 1 ≤ k := by omega
    have hstep : (i + 1) * mo ≤ k * mo := Nat.mul_le_mul_right mo hi1
    have h2 : (i + 1) * mo = i * mo + mo := by ring
    have h3 : l + 1 ≤ mo := by omega
    have h4 : i * mo + l + 1 ≤ i * mo + mo := Nat.add_le_add_left h3 _
    have h5 : i * mo + mo ≤ k * mo := by omega
    have h1 : i * mo + l + 1 ≤ k * mo := h4.trans h5
    omega
  constructor
  · intro i hi l hl
    have hsep := source_strict_bounds sizes hi hl
    have hmem := destination_bounds_le sizes (le_of_lt sizes.npos)
      (Nat.zero_le mo)
    have haddr : source k mi i l + 8 ≤ MEMORY_BYTES := by
      have : destination k mi mo 0 0 + 8 ≤ MEMORY_BYTES := hmem
      omega
    have haddr64 : source k mi i l < 2 ^ 64 := hword_lt _ haddr
    have hword : (word (source k mi i l)).toNat = source k mi i l :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr64)
    rw [hword]
    have allowed := in_contains i l hi hl
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi l hl
    have hbound := destination_bounds_le sizes (le_of_lt hi) hl
    have haddr64 : destination k mi mo i l < 2 ^ 64 := hword_lt _ (by
      have := hbound; omega)
    have hword : (word (destination k mi mo i l)).toNat = destination k mi mo i l :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr64)
    rw [hword]
    by_cases inside : l < mo
    · have allowed := out_contains i l hi inside
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have heq : l = mo := by omega
      subst l
      have permitted : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
            (destination k mi mo i mo) 8 = true ∨
          regionContains (riscvDimensionOutputBase p k + outputBytes p k a b,
            (S - fixedSpaceBits p k image a b) / 8)
            (destination k mi mo i mo) 8 = true := by
        by_cases last : i + 1 < k
        · left
          have hx : destination k mi mo i mo = destination k mi mo (i + 1) 0 := by
            unfold destination; ring
          rw [hx]
          exact out_contains (i + 1) 0 (by omega) (lt_trans sizes.ipos sizes.order)
        · right
          have hi_eq : i + 1 = k := by omega
          have hx : destination k mi mo i mo =
              riscvDimensionOutputBase p k + outputBytes p k a b := by
            rw [hbase, houtBytes]
            unfold destination
            rw [← Nat.mul_assoc k k mi]
            have hlin : i * mo + mo = k * mo := by rw [← hi_eq]; ring
            omega
          simp only [regionContains, decide_eq_true_eq]
          rw [hx]
          omega
      rcases permitted with h | h
      · simp [MemoryRegions.permits, dimensionRegions, h]
      · simp [MemoryRegions.permits, dimensionRegions, h]

/-- Entirely prior output rows are never hit by a store to row `row` at offset `s ≤ mo`. -/
private theorem dest_prior_ne {n mi mo i row l s : Nat} (sizes : Sizes n mi mo)
    (hi : i < row) (hr : row < n) (hl : l < mo) (hs : s ≤ mo) :
    word (destination n mi mo i l) ≠ word (destination n mi mo row s) := by
  have bi := destination_bounds_le sizes (le_of_lt (lt_trans hi hr)) (le_of_lt hl)
  have br := destination_bounds_le sizes (le_of_lt hr) hs
  unfold MEMORY_BYTES at bi br
  apply encoded_ne (by omega) (by omega)
  intro same
  unfold destination at same
  have hstep : (i + 1) * mo ≤ row * mo := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt hi)
  have hstep' : i * mo + mo ≤ row * mo := by simpa [Nat.succ_mul] using hstep
  have h1 : i * mo + l < row * mo + s := by omega
  omega

private theorem dest_row_ne {n mi mo row s t : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hs : s ≤ mo) (ht : t ≤ mo) (hne : s ≠ t) :
    word (destination n mi mo row s) ≠ word (destination n mi mo row t) := by
  have bs := destination_bounds_le sizes (le_of_lt hr) hs
  have bt := destination_bounds_le sizes (le_of_lt hr) ht
  unfold MEMORY_BYTES at bs bt
  apply encoded_ne (by omega) (by omega)
  intro same
  unfold destination at same
  omega

private theorem source_ne_dest_le {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hli : li < mi) (hj : j < n) (hlj : lj ≤ mo) :
    word (source n mi i li) ≠ word (destination n mi mo j lj) := by
  have sep := source_strict_bounds sizes hi hli
  have finish := destination_bounds_le sizes (le_of_lt hj) hlj
  have order : destination n mi mo 0 0 ≤ destination n mi mo j lj := by
    unfold destination; omega
  unfold MEMORY_BYTES at finish
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem source_aligned (n mi row limb : Nat) : source n mi row limb % 8 = 0 := by
  have hfac : source n mi row limb = 8 * (262144 + (1 + row * (n * mi) + limb)) := by
    unfold source DIMENSION_INPUT_BASE
    ring
  rw [hfac]
  exact Nat.mul_mod_right 8 _

private theorem destination_aligned (n mi mo row limb : Nat) :
    destination n mi mo row limb % 8 = 0 := by
  have hfac : destination n mi mo row limb =
      8 * (262144 + (1 + n * (n * mi)) + (row * mo + limb)) := by
    unfold destination DIMENSION_INPUT_BASE
    ring
  rw [hfac]
  exact Nat.mul_mod_right 8 _

/-- Row invariant for the `mi = 1` loop (`outputLimbs` 2 or 3). -/
private structure AtRow1 (n mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if row < n then 0x1040 else 0x1060
  strideIn : s.getReg .x6 = word (8 * n)
  strideOut : s.getReg .x18 = word (8 * mo)
  src : s.getReg .x10 = word (srcPtr n 1 row 0)
  dst : s.getReg .x11 = word (destination n 1 mo row 0)
  endPtr : s.getReg .x15 = word (destination n 1 mo n 0)
  halt : s.getReg .x5 = 1
  inputs : ∀ i < n, s.getMem (word (source n 1 i 0)) = input i 0
  outputsLow : ∀ i < n, i < row →
    s.getMem (word (destination n 1 mo i 0)) = input i 0
  outputsHigh : ∀ i < n, i < row →
    s.getMem (word (destination n 1 mo i 1)) = (input i 0).sshiftRight 63
  outputsThird : mo = 3 → ∀ i < n, i < row →
    s.getMem (word (destination n 1 mo i 2)) = (input i 0).sshiftRight 63

private theorem row_step1 {n mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 1 mo) (access : Access n 1 mo regions)
    (hmo : mo = 2 ∨ mo = 3) (hr : row < n) (st : AtRow1 n mo row input s) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧
      AtRow1 n mo (row + 1) input next := by
  let s1 := execInstrBr s (.LD .x9 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.SRAI .x9 .x9 63)
  let s4 := execInstrBr s3 (.SD .x11 .x9 8)
  let s5 := execInstrBr s4 (.SD .x11 .x9 16)
  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x6)
  let s7 := execInstrBr s6 (.ADD .x11 .x11 .x18)
  let next := execInstrBr s7 (.BNE .x11 .x15 (-28))
  let row0 := destination n 1 mo row 0
  let row1 := destination n 1 mo row 1
  let row2 := destination n 1 mo row 2
  let inputIdx : Word := input row 0
  let signIdx : Word := inputIdx.sshiftRight 63
  have h2mo : 2 ≤ mo := by rcases hmo with rfl | rfl <;> decide
  have h1mo : 1 ≤ mo := by omega
  have h0mo : 0 ≤ mo := Nat.zero_le mo
  obtain ⟨p1pc, p1x9, p1reg, p1mem⟩ := ld_props s .x9 .x10 8 (by decide)
  obtain ⟨p2pc, p2reg, p2mem⟩ := sd_props s1 .x11 .x9 0
  obtain ⟨p3pc, p3x9, p3reg, p3mem⟩ := srai_props s2 .x9 .x9 63 (by decide)
  obtain ⟨p4pc, p4reg, p4mem⟩ := sd_props s3 .x11 .x9 8
  obtain ⟨p5pc, p5reg, p5mem⟩ := sd_props s4 .x11 .x9 16
  obtain ⟨p6pc, p6x10, p6reg, p6mem⟩ := add_props s5 .x10 .x10 .x6 (by decide)
  obtain ⟨p7pc, p7x11, p7reg, p7mem⟩ := add_props s6 .x11 .x11 .x18 (by decide)
  obtain ⟨p8pc, p8reg, p8mem⟩ := bne_props s7 .x11 .x15 (-28)
  have pc : s.pc = 0x1040 := st.pc.trans (if_pos hr)
  have at1 : s1.pc = 0x1044 := by rw [p1pc, pc]; decide
  have at2 : s2.pc = 0x1048 := by rw [p2pc, at1]; decide
  have at3 : s3.pc = 0x104c := by rw [p3pc, at2]; decide
  have at4 : s4.pc = 0x1050 := by rw [p4pc, at3]; decide
  have at5 : s5.pc = 0x1054 := by rw [p5pc, at4]; decide
  have at6 : s6.pc = 0x1058 := by rw [p6pc, at5]; decide
  have at7 : s7.pc = 0x105c := by rw [p7pc, at6]; decide
  have srcWord : s.getReg .x10 + word 8 = word (source n 1 row 0) := by
    rw [st.src, ← BitVec.ofNat_add]
    exact congrArg word (srcPtr_add8 n 1 row 0)
  have loadAddr : s.getReg .x10 + signExtend12 8 = word (source n 1 row 0) := by
    rw [show signExtend12 8 = word 8 from se12_8]; exact srcWord
  have loadOK : accessValid (s.getReg .x10 + signExtend12 8) 8 = true := by
    rw [loadAddr]
    apply access_word
    · have hsep := source_strict_bounds sizes hr (show 0 < 1 by decide)
      have hmem := destination_bounds_le sizes (le_of_lt sizes.npos) (Nat.zero_le mo)
      unfold MEMORY_BYTES at hmem ⊢
      omega
    · exact source_aligned n 1 row 0
  have s1x9 : s1.getReg .x9 = inputIdx := by
    rw [p1x9, loadAddr]; exact st.inputs row hr
  have x11_1 : s1.getReg .x11 = word row0 := by
    rw [p1reg .x11 (by decide)]; exact st.dst
  have x11_2 : s2.getReg .x11 = word row0 := by rw [p2reg .x11]; exact x11_1
  have x11_3 : s3.getReg .x11 = word row0 := by rw [p3reg .x11 (by decide)]; exact x11_2
  have x11_4 : s4.getReg .x11 = word row0 := by rw [p4reg .x11]; exact x11_3
  have x11_5 : s5.getReg .x11 = word row0 := by rw [p5reg .x11]; exact x11_4
  have x11_6 : s6.getReg .x11 = word row0 := by rw [p6reg .x11 (by decide)]; exact x11_5
  have x6_5 : s5.getReg .x6 = word (8 * n) := by
    rw [p5reg .x6, p4reg .x6, p3reg .x6 (by decide), p2reg .x6,
      p1reg .x6 (by decide)]; exact st.strideIn
  have x10_6 : s6.getReg .x10 = word (srcPtr n 1 (row + 1) 0) := by
    rw [p6x10, p5reg .x10, p4reg .x10, p3reg .x10 (by decide),
      p2reg .x10, p1reg .x10 (by decide), st.src, x6_5, ← BitVec.ofNat_add]
    apply congrArg word
    unfold srcPtr
    ring
  have x18_6 : s6.getReg .x18 = word (8 * mo) := by
    rw [p6reg .x18 (by decide), p5reg .x18, p4reg .x18, p3reg .x18 (by decide),
      p2reg .x18, p1reg .x18 (by decide)]; exact st.strideOut
  have x11_7 : s7.getReg .x11 = word (destination n 1 mo (row + 1) 0) := by
    rw [p7x11, x11_6, x18_6, ← BitVec.ofNat_add]
    apply congrArg word
    unfold row0 destination
    ring
  have heq1 : row0 + 8 = row1 := by unfold row0 row1 destination; ring
  have heq2 : row0 + 16 = row2 := by unfold row0 row2 destination; ring
  have storeAddr0 : s1.getReg .x11 + signExtend12 0 = word row0 := by
    rw [show signExtend12 0 = word 0 from se12_0, BitVec.add_zero]; exact x11_1
  have storeAddr1 : s3.getReg .x11 + signExtend12 8 = word row1 := by
    rw [se12_8, x11_3, ← BitVec.ofNat_add, heq1]
  have storeAddr2 : s4.getReg .x11 + signExtend12 16 = word row2 := by
    rw [se12_16, x11_4, ← BitVec.ofNat_add, heq2]
  have storeOK0 : accessValid (s1.getReg .x11 + signExtend12 0) 8 = true := by
    rw [storeAddr0]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) (show 0 ≤ mo by omega)
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 1 mo row 0
  have storeOK1 : accessValid (s3.getReg .x11 + signExtend12 8) 8 = true := by
    rw [storeAddr1]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) h1mo
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 1 mo row 1
  have storeOK2 : accessValid (s4.getReg .x11 + signExtend12 16) 8 = true := by
    rw [storeAddr2]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) h2mo
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 1 mo row 2
  have g0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 16 (.base (.LD .x9 .x10 8)) (by decide) pc rfl)
    · simp only [instructionMemoryAllowed, memAccess, loadAddr]
      exact access.load row hr 0 (by decide)
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, loadOK, ↓reduceIte]
      rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 17 (.base (.SD .x11 .x9 0)) (by decide) at1 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr0]
      exact access.store row hr 0 (by omega)
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK0, ↓reduceIte]
      rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 18 (.base (.SRAI .x9 .x9 63)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 19 (.base (.SD .x11 .x9 8)) (by decide) at3 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr1]
      exact access.store row hr 1 (by omega)
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK1, ↓reduceIte]
      rfl
  have g4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 20 (.base (.SD .x11 .x9 16)) (by decide) at4 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr2]
      exact access.store row hr 2 h2mo
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK2, ↓reduceIte]
      rfl
  have g5 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 21 (.base (.ADD .x10 .x10 .x6)) (by decide) at5 rfl) rfl rfl
  have g6 : GuardedRuns regions image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 22 (.base (.ADD .x11 .x11 .x18)) (by decide) at6 rfl) rfl rfl
  have g7 : GuardedRuns regions image s7 next 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 23 (.base (.BNE .x11 .x15 (-28))) (by decide) at7 rfl) rfl rfl
  have steps8 : (1 : Nat) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 := by decide
  have run8 : GuardedRuns regions image s next 8 8 := by
    simpa only [steps8] using
      ((((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7
  have s2x9 : s2.getReg .x9 = inputIdx := by rw [p2reg .x9]; exact s1x9
  have s3x9 : s3.getReg .x9 = signIdx := by
    rw [p3x9, p2reg .x9, s1x9]; rfl
  have s4x9 : s4.getReg .x9 = signIdx := by rw [p4reg .x9]; exact s3x9
  have s5mem (addr : Word) : s5.getMem addr =
      if addr = word row2 then signIdx
      else if addr = word row1 then signIdx
      else if addr = word row0 then inputIdx
      else s.getMem addr := by
    have h5 : s5.getMem addr = if addr = word row2 then signIdx else s4.getMem addr := by
      change (execInstrBr s4 (.SD .x11 .x9 16)).getMem addr = _
      rw [p5mem addr, show signExtend12 16 = word 16 from se12_16,
        show s4.getReg .x11 = word row0 from x11_4, show s4.getReg .x9 = signIdx from s4x9,
        ← BitVec.ofNat_add, heq2]
    have h4 : s4.getMem addr = if addr = word row1 then signIdx else s3.getMem addr := by
      change (execInstrBr s3 (.SD .x11 .x9 8)).getMem addr = _
      rw [p4mem addr, show signExtend12 8 = word 8 from se12_8,
        show s3.getReg .x11 = word row0 from x11_3, show s3.getReg .x9 = signIdx from s3x9,
        ← BitVec.ofNat_add, heq1]
    have h3 : s3.getMem addr = s2.getMem addr := p3mem addr
    have h2 : s2.getMem addr = if addr = word row0 then inputIdx else s1.getMem addr := by
      change (execInstrBr s1 (.SD .x11 .x9 0)).getMem addr = _
      rw [p2mem addr, show signExtend12 0 = word 0 from se12_0, BitVec.add_zero,
        show s1.getReg .x11 = word row0 from x11_1, show s1.getReg .x9 = inputIdx from s1x9]
    have h1 : s1.getMem addr = s.getMem addr := p1mem addr
    rw [h5, h4, h3, h2, h1]
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word row2 then signIdx
      else if addr = word row1 then signIdx
      else if addr = word row0 then inputIdx
      else s.getMem addr := by
    rw [p8mem addr, p7mem addr, p6mem addr, s5mem]
  have nextEnd : s7.getReg .x15 = word (destination n 1 mo n 0) := by
    rw [p7reg .x15 (by decide), p6reg .x15 (by decide), p5reg .x15, p4reg .x15,
      p3reg .x15 (by decide), p2reg .x15, p1reg .x15 (by decide)]
    exact st.endPtr
  have nextX6 : s7.getReg .x6 = word (8 * n) := by
    rw [p7reg .x6 (by decide), p6reg .x6 (by decide), p5reg .x6, p4reg .x6,
      p3reg .x6 (by decide), p2reg .x6, p1reg .x6 (by decide)]
    exact st.strideIn
  have nextX18 : s7.getReg .x18 = word (8 * mo) := by
    rw [p7reg .x18 (by decide), p6reg .x18 (by decide)]; exact x18_6
  have nextX5 : s7.getReg .x5 = 1 := by
    rw [p7reg .x5 (by decide), p6reg .x5 (by decide), p5reg .x5, p4reg .x5,
      p3reg .x5 (by decide), p2reg .x5, p1reg .x5 (by decide)]
    exact st.halt
  have nextPC : next.pc = if row + 1 < n then 0x1040 else 0x1060 := by
    rw [p8pc, at7]
    by_cases more : row + 1 < n
    · have hne : s7.getReg .x11 ≠ s7.getReg .x15 := by
        rw [x11_7, nextEnd]
        have b1 := destination_bounds_le sizes (le_of_lt more) h0mo
        have b2 := destination_bounds_le sizes (le_refl n) h0mo
        unfold MEMORY_BYTES at b1 b2
        apply encoded_ne (by omega) (by omega)
        intro same
        unfold destination at same
        have hstep : (row + 1 + 1) * mo ≤ n * mo :=
          Nat.mul_le_mul_right mo (by omega : row + 1 + 1 ≤ n)
        have hmopos : 0 < mo := lt_trans sizes.ipos sizes.order
        have hsum : (row + 1) * mo + mo = (row + 1 + 1) * mo := by ring
        omega
      rw [if_pos hne, if_pos more]
      decide
    · have heq : row + 1 = n := by omega
      have hx11n : s7.getReg .x11 = word (destination n 1 mo n 0) := by
        rw [x11_7, heq]
      have hx15n : s7.getReg .x15 = word (destination n 1 mo n 0) := nextEnd
      have hneg : ¬ (s7.getReg .x11 ≠ s7.getReg .x15) := by
        rw [hx11n, hx15n]; intro h; exact h rfl
      rw [if_neg hneg, if_neg more]
      decide
  refine ⟨next, run8, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nextPC
  · rw [p8reg .x6]; exact nextX6
  · rw [p8reg .x18]; exact nextX18
  · rw [p8reg .x10]; exact x10_6
  · rw [p8reg .x11]; exact x11_7
  · rw [p8reg .x15]; exact nextEnd
  · rw [p8reg .x5]; exact nextX5
  · intro i hi
    rw [nextMem]
    have hne0 : word (source n 1 i 0) ≠ word row2 :=
      source_ne_dest_le sizes hi (by decide) hr h2mo
    have hne1 : word (source n 1 i 0) ≠ word row1 :=
      source_ne_dest_le sizes hi (by decide) hr (by omega)
    have hne2 : word (source n 1 i 0) ≠ word row0 :=
      source_ne_dest_le sizes hi (by decide) hr (by omega)
    simp only [hne0, hne1, hne2, ite_false]
    exact st.inputs i hi
  · intro i hi earlier
    rw [nextMem]
    by_cases same : i = row
    · subst i
      have hne2 : word row0 ≠ word row2 :=
        dest_row_ne sizes hr (by omega) h2mo (by decide)
      have hne1 : word row0 ≠ word row1 :=
        dest_row_ne sizes hr (by omega) (by omega) (by decide)
      rw [if_neg hne2, if_neg hne1, if_pos rfl]
    · have hlt : i < row := by omega
      have hlow := st.outputsLow i hi hlt
      have hne2 : word (destination n 1 mo i 0) ≠ word row2 :=
        dest_prior_ne sizes hlt hr (by omega) h2mo
      have hne1 : word (destination n 1 mo i 0) ≠ word row1 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      have hne0 : word (destination n 1 mo i 0) ≠ word row0 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      rw [if_neg hne2, if_neg hne1, if_neg hne0, hlow]
  · intro i hi earlier
    rw [nextMem]
    by_cases same : i = row
    · subst i
      have hne1 : word row1 ≠ word row2 :=
        dest_row_ne sizes hr (by omega) h2mo (by decide)
      rw [if_neg hne1, if_pos rfl]
    · have hlt : i < row := by omega
      have hhigh := st.outputsHigh i hi hlt
      have hne2 : word (destination n 1 mo i 1) ≠ word row2 :=
        dest_prior_ne sizes hlt hr (by omega) h2mo
      have hne1 : word (destination n 1 mo i 1) ≠ word row1 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      have hne0 : word (destination n 1 mo i 1) ≠ word row0 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      rw [if_neg hne2, if_neg hne1, if_neg hne0, hhigh]
  · intro h3 i hi earlier
    rw [nextMem]
    by_cases same : i = row
    · subst i
      rw [if_pos rfl]
    · have hlt : i < row := by omega
      have hthird := st.outputsThird h3 i hi hlt
      have hne2 : word (destination n 1 mo i 2) ≠ word row2 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      have hne1 : word (destination n 1 mo i 2) ≠ word row1 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      have hne0 : word (destination n 1 mo i 2) ≠ word row0 :=
        dest_prior_ne sizes hlt hr (by omega) (by omega)
      rw [if_neg hne2, if_neg hne1, if_neg hne0, hthird]

private theorem copy_rows1 {n mo : Nat} {input : Nat → Nat → Word} {start : State}
    {regions : MemoryRegions} (sizes : Sizes n 1 mo) (access : Access n 1 mo regions)
    (hmo : mo = 2 ∨ mo = 3) (initial : AtRow1 n mo 0 input start)
    (m : Nat) (hm : m ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (8 * m) (8 * m) ∧
      AtRow1 n mo m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step1 sizes access hmo (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

/-- Row invariant for the `mi = 2` loop at `mo = 3` (K25). -/
private structure AtRow2 (n mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if row < n then 0x1010 else 0x1034
  strideIn : s.getReg .x6 = word (16 * n)
  strideOut : s.getReg .x18 = word (8 * mo)
  src : s.getReg .x10 = word (srcPtr n 2 row 0)
  dst : s.getReg .x11 = word (destination n 2 mo row 0)
  endPtr : s.getReg .x15 = word (destination n 2 mo n 0)
  halt : s.getReg .x5 = 1
  inputs : ∀ i < n, ∀ l < 2, s.getMem (word (source n 2 i l)) = input i l
  outputs : ∀ i < n, ∀ l < mo, i < row →
    s.getMem (word (destination n 2 mo i l)) = padded input 2 i l

private theorem row_step2 {n mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 2 mo) (access : Access n 2 mo regions)
    (hmo : mo = 3) (hr : row < n) (st : AtRow2 n mo row input s) :
    ∃ next, GuardedRuns regions image s next 9 9 ∧
      AtRow2 n mo (row + 1) input next := by
  let s1 := execInstrBr s (.LD .x9 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.LD .x9 .x10 16)
  let s4 := execInstrBr s3 (.SD .x11 .x9 8)
  let s5 := execInstrBr s4 (.SRAI .x9 .x9 63)
  let s6 := execInstrBr s5 (.SD .x11 .x9 16)
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  let s8 := execInstrBr s7 (.ADD .x11 .x11 .x18)
  let next := execInstrBr s8 (.BNE .x11 .x15 (-32))
  let lowIdx : Word := input row 0
  let highIdx : Word := input row 1
  let signIdx : Word := highIdx.sshiftRight 63
  have h0mo : 0 ≤ mo := Nat.zero_le mo
  have h1mo : 1 ≤ mo := by omega
  have h2mo : 2 ≤ mo := by omega
  obtain ⟨p1pc, p1x9, p1reg, p1mem⟩ := ld_props s .x9 .x10 8 (by decide)
  obtain ⟨p2pc, p2reg, p2mem⟩ := sd_props s1 .x11 .x9 0
  obtain ⟨p3pc, p3x9, p3reg, p3mem⟩ := ld_props s2 .x9 .x10 16 (by decide)
  obtain ⟨p4pc, p4reg, p4mem⟩ := sd_props s3 .x11 .x9 8
  obtain ⟨p5pc, p5x9, p5reg, p5mem⟩ := srai_props s4 .x9 .x9 63 (by decide)
  obtain ⟨p6pc, p6reg, p6mem⟩ := sd_props s5 .x11 .x9 16
  obtain ⟨p7pc, p7x10, p7reg, p7mem⟩ := add_props s6 .x10 .x10 .x6 (by decide)
  obtain ⟨p8pc, p8x11, p8reg, p8mem⟩ := add_props s7 .x11 .x11 .x18 (by decide)
  obtain ⟨p9pc, p9reg, p9mem⟩ := bne_props s8 .x11 .x15 (-32)
  have pc : s.pc = 0x1010 := st.pc.trans (if_pos hr)
  have at1 : s1.pc = 0x1014 := by rw [p1pc, pc]; decide
  have at2 : s2.pc = 0x1018 := by rw [p2pc, at1]; decide
  have at3 : s3.pc = 0x101c := by rw [p3pc, at2]; decide
  have at4 : s4.pc = 0x1020 := by rw [p4pc, at3]; decide
  have at5 : s5.pc = 0x1024 := by rw [p5pc, at4]; decide
  have at6 : s6.pc = 0x1028 := by rw [p6pc, at5]; decide
  have at7 : s7.pc = 0x102c := by rw [p7pc, at6]; decide
  have at8 : s8.pc = 0x1030 := by rw [p8pc, at7]; decide
  have srcPtrEq0 : s.getReg .x10 + word 8 = word (source n 2 row 0) := by
    rw [st.src, ← BitVec.ofNat_add]; exact congrArg word (srcPtr_add8 n 2 row 0)
  have srcPtrEq1 : s.getReg .x10 + word 16 = word (source n 2 row 1) := by
    rw [st.src, ← BitVec.ofNat_add]
    apply congrArg word
    unfold source srcPtr
    omega
  have loadAddr0 : s.getReg .x10 + signExtend12 8 = word (source n 2 row 0) := by
    rw [show signExtend12 8 = word 8 from se12_8]; exact srcPtrEq0
  have loadAddr1 : s.getReg .x10 + signExtend12 16 = word (source n 2 row 1) := by
    rw [show signExtend12 16 = word 16 from se12_16]; exact srcPtrEq1
  have loadAddr1_2 : s2.getReg .x10 + signExtend12 16 = word (source n 2 row 1) := by
    rw [p2reg .x10, p1reg .x10 (by decide)]; exact loadAddr1
  have loadOK0 : accessValid (s.getReg .x10 + signExtend12 8) 8 = true := by
    rw [loadAddr0]
    apply access_word
    · have hsep := source_strict_bounds sizes hr (show 0 < 2 by decide)
      have hmem := destination_bounds_le sizes (le_of_lt sizes.npos) (Nat.zero_le mo)
      unfold MEMORY_BYTES at hmem ⊢; omega
    · exact source_aligned n 2 row 0
  have loadOK1 : accessValid (s2.getReg .x10 + signExtend12 16) 8 = true := by
    rw [loadAddr1_2]
    apply access_word
    · have hsep := source_strict_bounds sizes hr (show 1 < 2 by decide)
      have hmem := destination_bounds_le sizes (le_of_lt sizes.npos) (Nat.zero_le mo)
      unfold MEMORY_BYTES at hmem ⊢; omega
    · exact source_aligned n 2 row 1
  have x11_1 : s1.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [p1reg .x11 (by decide)]; exact st.dst
  have x11_2 : s2.getReg .x11 = word (destination n 2 mo row 0) := by rw [p2reg .x11]; exact x11_1
  have x11_3 : s3.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [p3reg .x11 (by decide)]; exact x11_2
  have x11_4 : s4.getReg .x11 = word (destination n 2 mo row 0) := by rw [p4reg .x11]; exact x11_3
  have x11_5 : s5.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [p5reg .x11 (by decide)]; exact x11_4
  have x11_6 : s6.getReg .x11 = word (destination n 2 mo row 0) := by rw [p6reg .x11]; exact x11_5
  have x11_7 : s7.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [p7reg .x11 (by decide)]; exact x11_6
  have x6_6 : s6.getReg .x6 = word (16 * n) := by
    rw [p6reg .x6, p5reg .x6 (by decide), p4reg .x6, p3reg .x6 (by decide),
      p2reg .x6, p1reg .x6 (by decide)]; exact st.strideIn
  have x10_7 : s7.getReg .x10 = word (srcPtr n 2 (row + 1) 0) := by
    rw [p7x10, p6reg .x10, p5reg .x10 (by decide), p4reg .x10,
      p3reg .x10 (by decide), p2reg .x10, p1reg .x10 (by decide), st.src, x6_6,
      ← BitVec.ofNat_add]
    apply congrArg word
    unfold srcPtr
    ring
  have x18_6 : s6.getReg .x18 = word (8 * mo) := by
    rw [p6reg .x18, p5reg .x18 (by decide), p4reg .x18, p3reg .x18 (by decide),
      p2reg .x18, p1reg .x18 (by decide)]; exact st.strideOut
  have x11_8 : s8.getReg .x11 = word (destination n 2 mo (row + 1) 0) := by
    rw [p8x11, x11_7, p7reg .x18 (by decide), x18_6, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    ring
  have heq1 : destination n 2 mo row 0 + 8 = destination n 2 mo row 1 := by
    unfold destination; ring
  have heq2 : destination n 2 mo row 0 + 16 = destination n 2 mo row 2 := by
    unfold destination; ring
  have storeAddr0 : s1.getReg .x11 + signExtend12 0 = word (destination n 2 mo row 0) := by
    rw [show signExtend12 0 = word 0 from se12_0, BitVec.add_zero]; exact x11_1
  have storeAddr1 : s3.getReg .x11 + signExtend12 8 = word (destination n 2 mo row 1) := by
    rw [se12_8, x11_3, ← BitVec.ofNat_add, heq1]
  have storeAddr2 : s5.getReg .x11 + signExtend12 16 = word (destination n 2 mo row 2) := by
    rw [se12_16, x11_5, ← BitVec.ofNat_add, heq2]
  have storeOK0 : accessValid (s1.getReg .x11 + signExtend12 0) 8 = true := by
    rw [storeAddr0]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) h0mo
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 2 mo row 0
  have storeOK1 : accessValid (s3.getReg .x11 + signExtend12 8) 8 = true := by
    rw [storeAddr1]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) h1mo
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 2 mo row 1
  have storeOK2 : accessValid (s5.getReg .x11 + signExtend12 16) 8 = true := by
    rw [storeAddr2]
    apply access_word
    · have h := destination_bounds_le sizes (le_of_lt hr) h2mo
      unfold MEMORY_BYTES at h ⊢; omega
    · exact destination_aligned n 2 mo row 2
  have g0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 4 (.base (.LD .x9 .x10 8)) (by decide) pc rfl)
    · simp only [instructionMemoryAllowed, memAccess, loadAddr0]; exact access.load row hr 0 (by decide)
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, loadOK0, ↓reduceIte]; rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 5 (.base (.SD .x11 .x9 0)) (by decide) at1 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr0]; exact access.store row hr 0 h0mo
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK0, ↓reduceIte]; rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 6 (.base (.LD .x9 .x10 16)) (by decide) at2 rfl)
    · simp only [instructionMemoryAllowed, memAccess, loadAddr1_2]; exact access.load row hr 1 (by decide)
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, loadOK1, ↓reduceIte]; rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 7 (.base (.SD .x11 .x9 8)) (by decide) at3 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr1]; exact access.store row hr 1 h1mo
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK1, ↓reduceIte]; rfl
  have g4 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 8 (.base (.SRAI .x9 .x9 63)) (by decide) at4 rfl) rfl rfl
  have g5 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 9 (.base (.SD .x11 .x9 16)) (by decide) at5 rfl)
    · simp only [instructionMemoryAllowed, memAccess, storeAddr2]; exact access.store row hr 2 h2mo
    · simp only [ordinaryStep, memoryArgumentsValid, memAccess, storeOK2, ↓reduceIte]; rfl
  have g6 : GuardedRuns regions image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 10 (.base (.ADD .x10 .x10 .x6)) (by decide) at6 rfl) rfl rfl
  have g7 : GuardedRuns regions image s7 s8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 11 (.base (.ADD .x11 .x11 .x18)) (by decide) at7 rfl) rfl rfl
  have g8 : GuardedRuns regions image s8 next 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 12 (.base (.BNE .x11 .x15 (-32))) (by decide) at8 rfl) rfl rfl
  have steps9 : (1 : Nat) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 := by decide
  have run9 : GuardedRuns regions image s next 9 9 := by
    simpa only [steps9] using
      ((((((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo g8)
  have s1x9 : s1.getReg .x9 = lowIdx := by
    rw [p1x9, loadAddr0]; exact st.inputs row hr 0 (by decide)
  have s2x9 : s2.getReg .x9 = lowIdx := by rw [p2reg .x9]; exact s1x9
  have s3x9 : s3.getReg .x9 = highIdx := by
    rw [p3x9, loadAddr1_2]
    have hne : word (source n 2 row 1) ≠ word (destination n 2 mo row 0) :=
      source_ne_dest_le sizes hr (show 1 < 2 by decide) hr h0mo
    rw [p2mem (word (source n 2 row 1)),
      show signExtend12 0 = word 0 from se12_0, BitVec.add_zero,
      show s1.getReg .x11 = word (destination n 2 mo row 0) from x11_1,
      show s1.getReg .x9 = lowIdx from s1x9, if_neg hne, p1mem]
    exact st.inputs row hr 1 (by decide)
  have s4x9 : s4.getReg .x9 = highIdx := by rw [p4reg .x9]; exact s3x9
  have s5x9 : s5.getReg .x9 = signIdx := by
    rw [p5x9, p4reg .x9, s3x9]; rfl
  have s6mem (addr : Word) : s6.getMem addr =
      if addr = word (destination n 2 mo row 2) then signIdx
      else if addr = word (destination n 2 mo row 1) then highIdx
      else if addr = word (destination n 2 mo row 0) then lowIdx
      else s.getMem addr := by
    have h6 : s6.getMem addr = if addr = word (destination n 2 mo row 2) then signIdx else s5.getMem addr := by
      change (execInstrBr s5 (.SD .x11 .x9 16)).getMem addr = _
      rw [p6mem addr, show signExtend12 16 = word 16 from se12_16,
        show s5.getReg .x11 = word (destination n 2 mo row 0) from x11_5,
        show s5.getReg .x9 = signIdx from s5x9, ← BitVec.ofNat_add, heq2]
    have h5 : s5.getMem addr = s4.getMem addr := p5mem addr
    have h4 : s4.getMem addr = if addr = word (destination n 2 mo row 1) then highIdx else s3.getMem addr := by
      change (execInstrBr s3 (.SD .x11 .x9 8)).getMem addr = _
      rw [p4mem addr, show signExtend12 8 = word 8 from se12_8,
        show s3.getReg .x11 = word (destination n 2 mo row 0) from x11_3,
        show s3.getReg .x9 = highIdx from s3x9, ← BitVec.ofNat_add, heq1]
    have h3 : s3.getMem addr = s2.getMem addr := p3mem addr
    have h2 : s2.getMem addr = if addr = word (destination n 2 mo row 0) then lowIdx else s1.getMem addr := by
      change (execInstrBr s1 (.SD .x11 .x9 0)).getMem addr = _
      rw [p2mem addr, show signExtend12 0 = word 0 from se12_0, BitVec.add_zero,
        show s1.getReg .x11 = word (destination n 2 mo row 0) from x11_1,
        show s1.getReg .x9 = lowIdx from s1x9]
    have h1 : s1.getMem addr = s.getMem addr := p1mem addr
    rw [h6, h5, h4, h3, h2, h1]
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (destination n 2 mo row 2) then signIdx
      else if addr = word (destination n 2 mo row 1) then highIdx
      else if addr = word (destination n 2 mo row 0) then lowIdx
      else s.getMem addr := by
    rw [p9mem addr, p8mem addr, p7mem addr, s6mem]
  have nextEnd : s8.getReg .x15 = word (destination n 2 mo n 0) := by
    rw [p8reg .x15 (by decide), p7reg .x15 (by decide), p6reg .x15,
      p5reg .x15 (by decide), p4reg .x15, p3reg .x15 (by decide), p2reg .x15,
      p1reg .x15 (by decide)]
    exact st.endPtr
  have nextX6 : s8.getReg .x6 = word (16 * n) := by
    rw [p8reg .x6 (by decide), p7reg .x6 (by decide), x6_6]
  have nextX18 : s8.getReg .x18 = word (8 * mo) := by
    rw [p8reg .x18 (by decide), p7reg .x18 (by decide), p6reg .x18,
      p5reg .x18 (by decide), p4reg .x18, p3reg .x18 (by decide), p2reg .x18,
      p1reg .x18 (by decide)]
    exact st.strideOut
  have nextX5 : s8.getReg .x5 = 1 := by
    rw [p8reg .x5 (by decide), p7reg .x5 (by decide), p6reg .x5,
      p5reg .x5 (by decide), p4reg .x5, p3reg .x5 (by decide), p2reg .x5,
      p1reg .x5 (by decide)]
    exact st.halt
  have nextPC : next.pc = if row + 1 < n then 0x1010 else 0x1034 := by
    rw [p9pc, at8]
    by_cases more : row + 1 < n
    · have hne : s8.getReg .x11 ≠ s8.getReg .x15 := by
        rw [x11_8, nextEnd]
        have b1 := destination_bounds_le sizes (le_of_lt more) h0mo
        have b2 := destination_bounds_le sizes (le_refl n) h0mo
        unfold MEMORY_BYTES at b1 b2
        apply encoded_ne (by omega) (by omega)
        intro same
        unfold destination at same
        have hstep : (row + 1 + 1) * mo ≤ n * mo :=
          Nat.mul_le_mul_right mo (by omega : row + 1 + 1 ≤ n)
        have hmopos : 0 < mo := by omega
        have hsum : (row + 1) * mo + mo = (row + 1 + 1) * mo := by ring
        omega
      rw [if_pos hne, if_pos more]
      decide
    · have heq : row + 1 = n := by omega
      have hx11n : s8.getReg .x11 = word (destination n 2 mo n 0) := by
        rw [x11_8, heq]
      have hneg : ¬ (s8.getReg .x11 ≠ s8.getReg .x15) := by
        rw [hx11n, nextEnd]; intro h; exact h rfl
      rw [if_neg hneg, if_neg more]
      decide
  refine ⟨next, run9, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nextPC
  · rw [p9reg .x6]; exact nextX6
  · rw [p9reg .x18]; exact nextX18
  · rw [p9reg .x10]; exact x10_7
  · rw [p9reg .x11]; exact x11_8
  · rw [p9reg .x15]; exact nextEnd
  · rw [p9reg .x5]; exact nextX5
  · intro i hi l hl
    rw [nextMem]
    have hne0 : word (source n 2 i l) ≠ word (destination n 2 mo row 2) :=
      source_ne_dest_le sizes hi hl hr h2mo
    have hne1 : word (source n 2 i l) ≠ word (destination n 2 mo row 1) :=
      source_ne_dest_le sizes hi hl hr h1mo
    have hne2 : word (source n 2 i l) ≠ word (destination n 2 mo row 0) :=
      source_ne_dest_le sizes hi hl hr h0mo
    simp only [hne0, hne1, hne2, ite_false]
    exact st.inputs i hi l hl
  · intro i hi l hl earlier
    rw [nextMem]
    by_cases same : i = row
    · subst i
      have hp : padded input 2 row l =
          if l = 0 then lowIdx else if l = 1 then highIdx else signIdx := by
        have hl3 : l < 3 := by omega
        have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [padded, lowIdx, highIdx, signIdx]
      rw [hp]
      have hl3 : l < 3 := by omega
      have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have hne1 : word (destination n 2 mo row 0) ≠ word (destination n 2 mo row 2) := by
          have b1 := destination_bounds_le sizes (le_of_lt hr) h0mo
          have b2 := destination_bounds_le sizes (le_of_lt hr) h2mo
          unfold MEMORY_BYTES at b1 b2
          apply encoded_ne (by omega) (by omega)
          intro same; unfold destination at same; omega
        have hne2 : word (destination n 2 mo row 0) ≠ word (destination n 2 mo row 1) := by
          have b1 := destination_bounds_le sizes (le_of_lt hr) h0mo
          have b2 := destination_bounds_le sizes (le_of_lt hr) h1mo
          unfold MEMORY_BYTES at b1 b2
          apply encoded_ne (by omega) (by omega)
          intro same; unfold destination at same; omega
        simp [hne1, hne2, lowIdx]
      · have hne : word (destination n 2 mo row 1) ≠ word (destination n 2 mo row 2) := by
          have b1 := destination_bounds_le sizes (le_of_lt hr) h1mo
          have b2 := destination_bounds_le sizes (le_of_lt hr) h2mo
          unfold MEMORY_BYTES at b1 b2
          apply encoded_ne (by omega) (by omega)
          intro same; unfold destination at same; omega
        simp [hne, highIdx]
      · simp [signIdx]
    · have hlt : i < row := by omega
      have hout := st.outputs i hi l hl hlt
      have hne0 := dest_prior_ne sizes hlt hr hl h2mo (s := 2)
      have hne1 := dest_prior_ne sizes hlt hr hl (mo := mo) (s := 1) h1mo
      have hne2 := dest_prior_ne sizes hlt hr hl (mo := mo) (s := 0) h0mo
      -- align target expressions with rows
      have hne0' : word (destination n 2 mo i l) ≠ word (destination n 2 mo row 2) := hne0
      have hne1' : word (destination n 2 mo i l) ≠ word (destination n 2 mo row 1) := hne1
      have hne2' : word (destination n 2 mo i l) ≠ word (destination n 2 mo row 0) := hne2
      rw [if_neg hne0', if_neg hne1', if_neg hne2', hout]

private theorem copy_rows2 {n mo : Nat} {input : Nat → Nat → Word} {start : State}
    {regions : MemoryRegions} (sizes : Sizes n 2 mo) (access : Access n 2 mo regions)
    (hmo : mo = 3) (initial : AtRow2 n mo 0 input start)
    (m : Nat) (hm : m ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (9 * m) (9 * m) ∧
      AtRow2 n mo m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step2 sizes access hmo (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem word_eq_word {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (word a = word b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h; rw [h]

private theorem jal0_props (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc + signExtend21 off ∧
    (∀ r, r ≠ .x0 → (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.JAL .x0 off)).getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstrBr, MachineState.setPC]
  · intro r hr
    simp [execInstrBr, MachineState.setReg, hr]
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem execute_m1 {k W mo : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes k 1 mo) (access : Access k 1 mo regions)
    (hmo : mo = 2 ∨ mo = 3) (enough : 8 * k + 7 ≤ W)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination k 1 mo 0 0))
    (count : s.getReg .x12 = word k) (iw : s.getReg .x13 = word 1)
    (ow : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination k 1 mo k 0))
    (inputs : ∀ row < k, s.getMem (word (source k 1 row 0)) = input row 0) :
    let result := execute image W s (some regions)
    result.exit = .success ∧
      (∀ row < k, ∀ limb < mo,
        result.state.getMem (word (destination k 1 mo row limb)) =
          padded input 1 row limb) ∧
      result.cycles = 8 * k + 7 := by
  let s1 := execInstrBr s (.SLLI .x18 .x14 3)
  obtain ⟨p1pc, p1x18, p1reg, p1mem⟩ := slli_props s .x18 .x14 3 (by decide)
  let s2 := execInstrBr s1 (.ADDI .x5 .x0 1)
  obtain ⟨p2pc, p2x5, p2reg, p2mem⟩ := addi_props s1 .x5 .x0 1 (by decide)
  let s3 := execInstrBr s2 (.BEQ .x13 .x5 52)
  obtain ⟨p3pc, p3reg, p3mem⟩ := beq_props s2 .x13 .x5 52
  let s4 := execInstrBr s3 (.SLLI .x6 .x12 3)
  obtain ⟨p4pc, p4x6, p4reg, p4mem⟩ := slli_props s3 .x6 .x12 3 (by decide)
  have at1 : s1.pc = 0x1004 := by rw [p1pc, pc]; decide
  have at2 : s2.pc = 0x1008 := by rw [p2pc, at1]; decide
  have s2x5 : s2.getReg .x5 = word 1 := by
    rw [p2x5, p1reg .x0 (by decide), show s.getReg .x0 = 0#64 from rfl]; decide
  have s2x13 : s2.getReg .x13 = word 1 := by
    rw [p2reg .x13 (by decide), p1reg .x13 (by decide)]; exact iw
  have s2x12 : s2.getReg .x12 = word k := by
    rw [p2reg .x12 (by decide), p1reg .x12 (by decide)]; exact count
  have s2x14 : s2.getReg .x14 = word mo := by
    rw [p2reg .x14 (by decide), p1reg .x14 (by decide)]; exact ow
  have s2x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [p2reg .x10 (by decide), p1reg .x10 (by decide)]; exact src
  have s2x11 : s2.getReg .x11 = word (destination k 1 mo 0 0) := by
    rw [p2reg .x11 (by decide), p1reg .x11 (by decide)]; exact dst
  have s2x15 : s2.getReg .x15 = word (destination k 1 mo k 0) := by
    rw [p2reg .x15 (by decide), p1reg .x15 (by decide)]; exact endOut
  have hbranch : s2.getReg .x13 = s2.getReg .x5 := by rw [s2x13, s2x5]
  have at3 : s3.pc = 0x103c := by
    rw [p3pc, if_pos hbranch, at2]; decide
  have at4 : s4.pc = 0x1040 := by rw [p4pc, at3]; decide
  have x18s4 : s4.getReg .x18 = word (8 * mo) := by
    rw [p4reg .x18 (by decide), p3reg .x18, p2reg .x18 (by decide), p1x18, ow]
    exact word_shl3 mo
  have x6s4 : s4.getReg .x6 = word (8 * k) := by
    rw [p4x6, p3reg .x12, s2x12]; exact word_shl3 k
  have x10s4 : s4.getReg .x10 = word (srcPtr k 1 0 0) := by
    rw [p4reg .x10 (by decide), p3reg .x10, s2x10]
    simp [srcPtr]
  have x11s4 : s4.getReg .x11 = word (destination k 1 mo 0 0) := by
    rw [p4reg .x11 (by decide), p3reg .x11, s2x11]
  have x15s4 : s4.getReg .x15 = word (destination k 1 mo k 0) := by
    rw [p4reg .x15 (by decide), p3reg .x15, s2x15]
  have x5s4 : s4.getReg .x5 = word 1 := by
    rw [p4reg .x5 (by decide), p3reg .x5, s2x5]
  have s4mem (a : Word) : s4.getMem a = s.getMem a := by
    rw [p4mem a, p3mem a, p2mem a, p1mem a]
  have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x18 .x14 3)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x5 .x0 1)) (by decide) at1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.BEQ .x13 .x5 52)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 15 (.base (.SLLI .x6 .x12 3)) (by decide) at3 rfl) rfl rfl
  have prologue : GuardedRuns regions image s s4 4 4 := ((g0.thenDo g1).thenDo g2).thenDo g3
  have row0 : AtRow1 k mo 0 input s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos sizes.npos]; exact at4
    · exact x6s4
    · exact x18s4
    · exact x10s4
    · exact x11s4
    · exact x15s4
    · exact x5s4
    · intro i hi; rw [s4mem]; exact inputs i hi
    · intro i hi earlier; omega
    · intro i hi earlier; omega
    · intro h3 i hi earlier; omega
  obtain ⟨finish, rows, rowEnd⟩ := copy_rows1 sizes access hmo row0 k (le_refl k)
  have finishPC : finish.pc = 0x1060 := by
    have h : finish.pc = if k < k then 0x1040 else 0x1060 := rowEnd.pc
    rw [h, if_neg (by omega)]
  let j := execInstrBr finish (.JAL .x0 (-44))
  obtain ⟨pjpc, pjreg, pjmem⟩ := jal0_props finish (-44)
  have atj : j.pc = 0x1034 := by rw [pjpc, finishPC]; decide
  let q := execInstrBr j (.ADDI .x10 .x0 0)
  obtain ⟨pqpc, pqx10, pqreg, pqmem⟩ := addi_props j .x10 .x0 0 (by decide)
  have atq : q.pc = 0x1038 := by rw [pqpc, atj]; decide
  have x5q : q.getReg .x5 = 1 := by
    rw [pqreg .x5 (by decide), pjreg .x5 (by decide)]
    exact rowEnd.halt
  have x10q : q.getReg .x10 = 0 := by
    have hj0 : j.getReg .x0 = (0#64 : Word) := rfl
    rw [pqx10, hj0]; decide
  have qMem (a : Word) : q.getMem a = finish.getMem a := by
    rw [pqmem a, pjmem a]
  have gJ : GuardedRuns regions image finish j 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 24 (.base (.JAL .x0 (-44))) (by decide) finishPC rfl) rfl rfl
  have gQ : GuardedRuns regions image j q 1 1 := GuardedRuns.ordinary
    (fetch_of_code image j 13 (.base (.ADDI .x10 .x0 0)) (by decide) atj rfl) rfl rfl
  have steps : GuardedRuns regions image s q (8 * k + 6) (8 * k + 6) := by
    have rows' : GuardedRuns regions image s4 finish (8 * k) (8 * k) := by simpa using rows
    have all : GuardedRuns regions image s q (4 + 8 * k + 1 + 1) (4 + 8 * k + 1 + 1) :=
      (((prologue.thenDo rows').thenDo gJ).thenDo gQ)
    have hst : (4 + 8 * k + 1 + 1) = (8 * k + 6) := by omega
    simpa only [hst] using all
  have halted := steps.halt_success (fetch_of_code image q 14 (.base .ECALL) (by decide) atq rfl)
    x5q x10q (W - (8 * k + 7))
  have hW : W = (8 * k + 6) + ((W - (8 * k + 7)) + 1) := by omega
  dsimp only
  rw [hW, halted]
  refine ⟨rfl, ?_, ?_⟩
  · intro row hr limb hl
    rw [qMem]
    have hpad0 : padded input 1 row 0 = input row 0 := by simp [padded]
    have hpad1 : padded input 1 row 1 = (input row 0).sshiftRight 63 := by simp [padded]
    have hpad2 : padded input 1 row 2 = (input row 0).sshiftRight 63 := by simp [padded]
    have hlim : limb = 0 ∨ limb = 1 ∨ limb = 2 := by
      rcases hmo with h | h <;> omega
    rcases hlim with rfl | rfl | rfl
    · rw [hpad0]; exact rowEnd.outputsLow row hr hr
    · rw [hpad1]; exact rowEnd.outputsHigh row hr hr
    · have h3 : mo = 3 := by omega
      rw [hpad2]; exact rowEnd.outputsThird h3 row hr hr
  · dsimp

private theorem execute_m2 {k W : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes k 2 3) (access : Access k 2 3 regions)
    (enough : 9 * k + 6 ≤ W)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination k 2 3 0 0))
    (count : s.getReg .x12 = word k) (iw : s.getReg .x13 = word 2)
    (ow : s.getReg .x14 = word 3)
    (endOut : s.getReg .x15 = word (destination k 2 3 k 0))
    (inputs : ∀ row < k, ∀ limb < 2,
      s.getMem (word (source k 2 row limb)) = input row limb) :
    let result := execute image W s (some regions)
    result.exit = .success ∧
      (∀ row < k, ∀ limb < 3,
        result.state.getMem (word (destination k 2 3 row limb)) =
          padded input 2 row limb) ∧
      result.cycles = 9 * k + 6 := by
  let s1 := execInstrBr s (.SLLI .x18 .x14 3)
  obtain ⟨p1pc, p1x18, p1reg, p1mem⟩ := slli_props s .x18 .x14 3 (by decide)
  let s2 := execInstrBr s1 (.ADDI .x5 .x0 1)
  obtain ⟨p2pc, p2x5, p2reg, p2mem⟩ := addi_props s1 .x5 .x0 1 (by decide)
  let s3 := execInstrBr s2 (.BEQ .x13 .x5 52)
  obtain ⟨p3pc, p3reg, p3mem⟩ := beq_props s2 .x13 .x5 52
  let s4 := execInstrBr s3 (.SLLI .x6 .x12 4)
  obtain ⟨p4pc, p4x6, p4reg, p4mem⟩ := slli_props s3 .x6 .x12 4 (by decide)
  have at1 : s1.pc = 0x1004 := by rw [p1pc, pc]; decide
  have at2 : s2.pc = 0x1008 := by rw [p2pc, at1]; decide
  have s2x5 : s2.getReg .x5 = word 1 := by
    rw [p2x5, p1reg .x0 (by decide), show s.getReg .x0 = 0#64 from rfl]; decide
  have s2x13 : s2.getReg .x13 = word 2 := by
    rw [p2reg .x13 (by decide), p1reg .x13 (by decide)]; exact iw
  have s2x12 : s2.getReg .x12 = word k := by
    rw [p2reg .x12 (by decide), p1reg .x12 (by decide)]; exact count
  have s2x14 : s2.getReg .x14 = word 3 := by
    rw [p2reg .x14 (by decide), p1reg .x14 (by decide)]; exact ow
  have s2x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [p2reg .x10 (by decide), p1reg .x10 (by decide)]; exact src
  have s2x11 : s2.getReg .x11 = word (destination k 2 3 0 0) := by
    rw [p2reg .x11 (by decide), p1reg .x11 (by decide)]; exact dst
  have s2x15 : s2.getReg .x15 = word (destination k 2 3 k 0) := by
    rw [p2reg .x15 (by decide), p1reg .x15 (by decide)]; exact endOut
  have hneq : s2.getReg .x13 ≠ s2.getReg .x5 := by
    intro h; rw [s2x13, s2x5] at h
    have := (word_eq_word (by decide : 2 < 2 ^ 64) (by decide : 1 < 2 ^ 64)).mp h
    omega
  have at3 : s3.pc = 0x100c := by rw [p3pc, if_neg hneq, at2]; decide
  have at4 : s4.pc = 0x1010 := by rw [p4pc, at3]; decide
  have x18s4 : s4.getReg .x18 = word (8 * 3) := by
    rw [p4reg .x18 (by decide), p3reg .x18, p2reg .x18 (by decide), p1x18, ow]
    exact word_shl3 3
  have x6s4 : s4.getReg .x6 = word (16 * k) := by
    rw [p4x6, p3reg .x12, s2x12]; exact word_shl4 k
  have x10s4 : s4.getReg .x10 = word (srcPtr k 2 0 0) := by
    rw [p4reg .x10 (by decide), p3reg .x10, s2x10]
    simp [srcPtr]
  have x11s4 : s4.getReg .x11 = word (destination k 2 3 0 0) := by
    rw [p4reg .x11 (by decide), p3reg .x11, s2x11]
  have x15s4 : s4.getReg .x15 = word (destination k 2 3 k 0) := by
    rw [p4reg .x15 (by decide), p3reg .x15, s2x15]
  have x5s4 : s4.getReg .x5 = word 1 := by
    rw [p4reg .x5 (by decide), p3reg .x5, s2x5]
  have s4mem (a : Word) : s4.getMem a = s.getMem a := by
    rw [p4mem a, p3mem a, p2mem a, p1mem a]
  have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x18 .x14 3)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x5 .x0 1)) (by decide) at1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.BEQ .x13 .x5 52)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 3 (.base (.SLLI .x6 .x12 4)) (by decide) at3 rfl) rfl rfl
  have prologue : GuardedRuns regions image s s4 4 4 := ((g0.thenDo g1).thenDo g2).thenDo g3
  have row0 : AtRow2 k 3 0 input s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos sizes.npos]; exact at4
    · exact x6s4
    · exact x18s4
    · exact x10s4
    · exact x11s4
    · exact x15s4
    · exact x5s4
    · intro i hi l hl; rw [s4mem]; exact inputs i hi l hl
    · intro i hi l hl earlier; omega
  obtain ⟨finish, rows, rowEnd⟩ := copy_rows2 sizes access rfl row0 k (le_refl k)
  have finishPC : finish.pc = 0x1034 := by
    have h : finish.pc = if k < k then 0x1010 else 0x1034 := rowEnd.pc
    rw [h, if_neg (by omega)]
  let q := execInstrBr finish (.ADDI .x10 .x0 0)
  obtain ⟨pqpc, pqx10, pqreg, pqmem⟩ := addi_props finish .x10 .x0 0 (by decide)
  have atq : q.pc = 0x1038 := by rw [pqpc, finishPC]; decide
  have x5q : q.getReg .x5 = 1 := by
    rw [pqreg .x5 (by decide)]; exact rowEnd.halt
  have x10q : q.getReg .x10 = 0 := by
    have hj0 : finish.getReg .x0 = (0#64 : Word) := rfl
    rw [pqx10, hj0]; decide
  have qMem (a : Word) : q.getMem a = finish.getMem a := pqmem a
  have gQ : GuardedRuns regions image finish q 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 13 (.base (.ADDI .x10 .x0 0)) (by decide) finishPC rfl) rfl rfl
  have rows' : GuardedRuns regions image s4 finish (9 * k) (9 * k) := by simpa using rows
  have steps : GuardedRuns regions image s q (9 * k + 5) (9 * k + 5) := by
    have all : GuardedRuns regions image s q (4 + 9 * k + 1) (4 + 9 * k + 1) :=
      (prologue.thenDo rows').thenDo gQ
    have hst : (4 + 9 * k + 1) = (9 * k + 5) := by omega
    simpa only [hst] using all
  have halted := steps.halt_success (fetch_of_code image q 14 (.base .ECALL) (by decide) atq rfl)
    x5q x10q (W - (9 * k + 6))
  have hW : W = (9 * k + 5) + ((W - (9 * k + 6)) + 1) := by omega
  dsimp only
  rw [hW, halted]
  refine ⟨rfl, ?_, ?_⟩
  · intro row hr limb hl
    rw [qMem]
    exact rowEnd.outputs row hr limb hl hr
  · dsimp

private theorem decodeSigned_congr (limbs : Nat) (f g : Nat → Word)
    (h : ∀ j < limbs, f j = g j) : decodeSigned limbs f = decodeSigned limbs g := by
  induction limbs generalizing f g with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [decodeSigned, h 0 (by omega)]
    | succ m =>
      simp only [decodeSigned, h 0 (by omega)]
      rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun j hj => h (j + 1) (by omega))]


theorem run {N p k W S a b : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 288)
    (hb : 0 < b)
    (hwidth : (inputLimbs p = 1 ∧
        (outputLimbs p a b = 2 ∨ outputLimbs p a b = 3)) ∨
      (inputLimbs p = 2 ∧ outputLimbs p a b = 3))
    (hS : fixedSpaceBits N N image a b + 64 ≤ S)
    (enough8 : 8 * k + 7 ≤ W) (enough9 : 9 * k + 6 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧
      riscvDimensionOutput p k a b result.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      result.cycles ≤ W := by
  have hN1024 : N ≤ 1024 := by omega
  have hk1024 : k ≤ 1024 := by omega
  have hkp1024 : p ≤ 1024 := by omega
  let mi := inputLimbs p
  let mo := outputLimbs p a b
  have mi_pos : 0 < mi := by
    simp only [mi, inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
      BASIS_ROUNDING_BITS, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have mi_max : mi ≤ 5 := by
    simp only [mi, inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
      BASIS_ROUNDING_BITS, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have order : mi < mo := by
    rcases hwidth with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
  have outMax : mo ≤ 9 := by
    rcases hwidth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have sizes : Sizes k mi mo := ⟨hk0, hk1024, mi_pos, mi_max, order, outMax⟩
  let encoded : Nat → Nat → Word := fun row limb =>
    if h : row < k then signedLimb (basis ⟨row, h⟩ ⟨0, hk0⟩) limb else 0
  let initial := riscvDimensionInitial p image basis S a b
  let regions := dimensionRegions p k image S a b
  have base : riscvDimensionOutputBase p k = destination k mi mo 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, mi, mo, Nat.mul_assoc]
  have endBase : riscvDimensionOutputBase p k + outputBytes p k a b =
      destination k mi mo k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, mi, mo, Nat.mul_assoc]
  have initDst : initial.getReg .x11 = word (destination k mi mo 0 0) :=
    congrArg word base
  have initX15 : initial.getReg .x15 = word (destination k mi mo k 0) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p k + outputBytes p k a b) = _
    exact congrArg word endBase
  have initX10 : initial.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have initPC : initial.pc = 0x1000 := rfl
  have initX12 : initial.getReg .x12 = word k := rfl
  have initX13 : initial.getReg .x13 = word mi := rfl
  have initX14 : initial.getReg .x14 = word mo := rfl
  have words : ∀ row < k, ∀ limb < mi,
      initial.getMem (word (source k mi row limb)) = encoded row limb := by
    intro row hr limb hl
    have got := dimensionInitial_limb hkp1024 hkp image basis S a b ⟨row, hr⟩ ⟨0, hk0⟩ limb hl
    simpa only [initial, encoded, dif_pos hr, source, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using got
  have main : (execute image W initial (some regions)).exit = .success ∧
      (∀ row < k, ∀ limb < mo,
        (execute image W initial (some regions)).state.getMem
          (word (destination k mi mo row limb)) = padded encoded mi row limb) ∧
      (execute image W initial (some regions)).cycles ≤ W := by
    rcases hwidth with ⟨hmi1, hmo23⟩ | ⟨hmi2, hmo3⟩
    · have hmi1' : mi = 1 := hmi1
      have hmo23' : mo = 2 ∨ mo = 3 := hmo23
      have sizes1 : Sizes k 1 mo :=
        { npos := sizes.npos, nmax := sizes.nmax, ipos := by decide,
          imax := by decide, order := by rcases hmo23' with h | h <;> omega,
          omax := sizes.omax }
      have access : Access k 1 mo regions :=
        access_of_layout sizes1 hkp hpN hN1024 hmi1 rfl hS
      have in1 : ∀ row < k, initial.getMem (word (source k 1 row 0)) = encoded row 0 := by
        intro row hr
        have hw := words row hr 0 (by omega)
        simpa only [hmi1'] using hw
      have iw1 : initial.getReg .x13 = word 1 := by
        rw [initX13]; exact congrArg word hmi1'
      have dst1 : initial.getReg .x11 = word (destination k 1 mo 0 0) := by
        rw [initDst]; exact congrArg word (by rw [hmi1'])
      have end1 : initial.getReg .x15 = word (destination k 1 mo k 0) := by
        rw [initX15]; exact congrArg word (by rw [hmi1'])
      obtain ⟨hx, ho, hc⟩ := execute_m1 initial encoded sizes1 access hmo23' enough8
        initPC initX10 dst1 initX12 iw1 initX14 end1 in1
      refine ⟨hx, ?_, ?_⟩
      · intro row hr limb hl
        have := ho row hr limb hl
        simpa only [hmi1'] using this
      · rw [hc]; exact enough8
    · have hmi2' : mi = 2 := hmi2
      have hmo3' : mo = 3 := hmo3
      have sizes2 : Sizes k 2 3 :=
        { npos := sizes.npos, nmax := sizes.nmax, ipos := by decide,
          imax := by decide, order := by decide, omax := by decide }
      have access : Access k 2 3 regions :=
        access_of_layout sizes2 hkp hpN hN1024 hmi2 hmo3 hS
      have in2 : ∀ row < k, ∀ limb < 2,
          initial.getMem (word (source k 2 row limb)) = encoded row limb := by
        intro row hr limb hl
        have hw := words row hr limb (by omega)
        simpa only [hmi2'] using hw
      have iw2 : initial.getReg .x13 = word 2 := by
        rw [initX13]; exact congrArg word hmi2'
      have ow2 : initial.getReg .x14 = word 3 := by
        rw [initX14]; exact congrArg word hmo3'
      have dst2 : initial.getReg .x11 = word (destination k 2 3 0 0) := by
        rw [initDst]; exact congrArg word (by rw [hmi2', hmo3'])
      have end2 : initial.getReg .x15 = word (destination k 2 3 k 0) := by
        rw [initX15]; exact congrArg word (by rw [hmi2', hmo3'])
      obtain ⟨hx, ho, hc⟩ := execute_m2 initial encoded sizes2 access enough9
        initPC initX10 dst2 initX12 iw2 ow2 end2 in2
      refine ⟨hx, ?_, ?_⟩
      · intro row hr limb hl
        have hl3 : limb < 3 := by omega
        have := ho row hr limb hl3
        simpa only [hmi2', hmo3'] using this
      · rw [hc]; exact enough9
  obtain ⟨halted, outputs, hcyc⟩ := main
  refine ⟨halted, ?_, hcyc⟩
  funext i
  have encoded_eq (j : Nat) : encoded i.val j =
      signedLimb (basis i ⟨0, hk0⟩) j := by
    simp only [encoded, dif_pos i.isLt, Fin.eta]
  change decodeSigned (outputLimbs p a b) (fun j =>
    (execute image W initial (some regions)).state.getMem
      (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j)))) = _
  calc
    _ = decodeSigned (outputLimbs p a b)
          (fun j => padded encoded (inputLimbs p) i.val j) := by
      apply decodeSigned_congr
      intro j hj
      have hout := outputs i.val i.isLt j (by simpa [mo] using hj)
      simpa only [mi, mo, riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc]
        using hout
    _ = decodeSigned (inputLimbs p) (signedLimb (basis i ⟨0, hk0⟩)) := by
      simpa only [padded, encoded_eq] using
        Starter.decodeSigned_sign_extend mi_pos order.le (signedLimb (basis i ⟨0, hk0⟩))
    _ = basis i ⟨0, hk0⟩ := by
      have bits : riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 := by
        simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
        omega
      have cap := (input.2 i ⟨0, hk0⟩).trans_le
        (Nat.pow_le_pow_right (by decide) bits)
      have absolute : |basis i ⟨0, hk0⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast cap
      exact decodeSigned_signedLimb mi_pos _
        (abs_lt.mp absolute).1.le (abs_lt.mp absolute).2

end HermiteSVP.CompactMid
