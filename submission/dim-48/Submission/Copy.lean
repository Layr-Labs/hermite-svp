import Submission.Input

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  0x00361313, -- 0  (0x1000): slli x6,  x12, 3
  0x00371413, -- 1  (0x1004): slli x8,  x14, 3
  0x00853383, -- 2  (0x1008): ld   x7,  8(x10)
  0x0075b023, -- 3  (0x100c): sd   x7,  0(x11)
  0x00d70663, -- 4  (0x1010): beq  x14, x13, 12
  0x43f3d393, -- 5  (0x1014): srai x7,  x7,  63
  0x0075b423, -- 6  (0x1018): sd   x7,  8(x11)
  0x008585b3, -- 7  (0x101c): add  x11, x11, x8
  0x00650533, -- 8  (0x1020): add  x10, x10, x6
  0xfef592e3, -- 9  (0x1024): bne  x11, x15, -28
  0x00100293, -- 10 (0x1028): addi x5,  x0,  1
  0x00000513, -- 11 (0x102c): addi x10, x0,  0
  0x00000073  -- 12 (0x1030): ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (L n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {L n i j : Nat} (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (dims : n ≤ 48) (hi : i < n) (hj : j ≤ n) :
    source n i + 8 ≤ destination L n j ∧ destination L n j + 16 ≤ MEMORY_BYTES := by
  have hrow : n * i < n * n := Nat.mul_lt_mul_of_pos_left hi (by omega)
  have hsize : n * n ≤ 2304 := Nat.mul_le_mul dims dims
  have hdst : L * j ≤ 96 := Nat.mul_le_mul hL2 (Nat.le_trans hj dims)
  have _ := hL1
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (L n row : Nat) : destination L n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (L n row : Nat) : (destination L n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private structure CopyAccess1 (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination 1 n i)).toNat 8 true = true

private structure CopyAccess2 (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination 2 n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination 2 n i + 8)).toNat 8 true = true

private theorem copyAccess1 {p n : Nat} (hn : n ≤ p) (hp : p ≤ 48) (S : Nat)
    (iw : inputLimbs p = 1) (ow : outputLimbs p 1859775386451476080509 1000000000000 = 1) :
    CopyAccess1 n (dimensionRegions p n image S 1859775386451476080509 1000000000000) := by
  constructor
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := 1) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
    have haddr : source n i < 2^64 := by
      have ⟨hsep, _⟩ := address_bounds (L := 1) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
      unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := 1) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
    have haddr : destination 1 n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1859775386451476080509 1000000000000)
        (destination 1 n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem copyAccess2 {p n : Nat} (hn : n ≤ p) (hp : p ≤ 48) (S : Nat)
    (iw : inputLimbs p = 1) (ow : outputLimbs p 1859775386451476080509 1000000000000 = 2) :
    CopyAccess2 n (dimensionRegions p n image S 1859775386451476080509 1000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (L := 2) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := 2) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
    have haddr : destination 2 n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1859775386451476080509 1000000000000)
        (destination 2 n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := 2) (by omega) (by omega) (by omega) hi (Nat.le_of_lt hi)
    have haddr : destination 2 n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1859775386451476080509 1000000000000)
        (destination 2 n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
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

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

-- ==================== Case L = 1 (6 cycles/row, 6*n + 5 total) ====================

private structure AtRow1 (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1008 else 0x1028
  stride : s.getReg .x6 = word (8 * n)
  outStep : s.getReg .x8 = word 8
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination 1 n index)
  inL : s.getReg .x13 = word 1
  outL : s.getReg .x14 = word 1
  endDst : s.getReg .x15 = word (destination 1 n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination 1 n i.val)) = input i

private theorem row_step1 {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (dims : n ≤ 48)
    (hi : index < n) (row : AtRow1 n index input s) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ AtRow1 n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.BEQ .x14 .x13 12)
  let s4 := execInstrBr s3 (.ADD .x11 .x11 .x8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let next := execInstrBr s5 (.BNE .x11 .x15 (-28))

  have pc : s.pc = 0x1008 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x100c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1010 := by change s1.pc + 4 = _; rw [at1]; rfl
  have eq14_13 : s2.getReg .x14 = s2.getReg .x13 := by
    change s.getReg .x14 = s.getReg .x13; rw [row.outL, row.inL]
  have at3 : s3.pc = 0x101c := by
    simp [s3, execInstrBr, eq14_13, MachineState.setPC, at2, signExtend13]
  have at4 : s4.pc = 0x1020 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1024 := by change s4.pc + 4 = _; rw [at4]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds (L := 1) (by omega) (by omega) dims hi (Nat.le_of_lt hi)
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _ _)

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 2 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 3 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have skipHi : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 4 (.base (.BEQ .x14 .x13 12)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 7 (.base (.ADD .x11 .x11 .x8)) (by decide) at3 rfl) rfl rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 8 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have branch : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 9 (.base (.BNE .x11 .x15 (-28))) (by decide) at5 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo skipHi |>.thenDo advanceDst |>.thenDo advanceSrc |>.thenDo branch, ?_⟩

  have s3Regs (r : Reg) : s3.getReg r = s2.getReg r := by
    dsimp [s3, execInstrBr]; split <;> simp
  have s3Mem (a : Word) : s3.getMem a = s2.getMem a := by
    dsimp [s3, execInstrBr]; split <;> simp
  have dst5 : s5.getReg .x11 = word (destination 1 n (index + 1)) := by
    change s3.getReg .x11 + s3.getReg .x8 = _
    rw [s3Regs, s3Regs]
    change s.getReg .x11 + s.getReg .x8 = _
    rw [row.dst, row.outStep, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have end5 : s5.getReg .x15 = word (destination 1 n n) := by
    change s3.getReg .x15 = _; rw [s3Regs]; exact row.endDst
  obtain ⟨_, endMem⟩ := address_bounds (L := 1) (by omega) (by omega) dims hi (le_refl n)
  obtain ⟨_, nextDstMem⟩ := address_bounds (L := 1) (by omega) (by omega) dims hi (by omega : index + 1 ≤ n)
  have nextPC : next.pc = if index + 1 < n then 0x1008 else 0x1028 := by
    by_cases more : index + 1 < n
    · have ne : word (destination 1 n (index + 1)) ≠ word (destination 1 n n) := by
        unfold MEMORY_BYTES at endMem nextDstMem
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, dst5, end5, ne, more, MachineState.setPC, at5, signExtend13]
    · have eqIdx : index + 1 = n := by omega
      simp [next, execInstrBr, dst5, end5, eqIdx, more, MachineState.setPC, at5]
  have nextRegs (r : Reg) : next.getReg r = s5.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = if a = word (destination 1 n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    have h1 : next.getMem a = s5.getMem a := by dsimp [next, execInstrBr]; split <;> simp
    rw [h1]
    change s3.getMem a = _
    rw [s3Mem]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; change s3.getReg .x6 = _; rw [s3Regs]; exact row.stride
  · rw [nextRegs]; change s3.getReg .x8 = _; rw [s3Regs]; exact row.outStep
  · rw [nextRegs]; change s3.getReg .x10 + s3.getReg .x6 = _
    rw [s3Regs, s3Regs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs, dst5]
  · rw [nextRegs]; change s3.getReg .x13 = _; rw [s3Regs]; exact row.inL
  · rw [nextRegs]; change s3.getReg .x14 = _; rw [s3Regs]; exact row.outL
  · rw [nextRegs, end5]
  · intro i
    obtain ⟨hsep_i, hmem_i⟩ := address_bounds (L := 1) (by omega) (by omega) dims i.isLt (Nat.le_of_lt hi)
    unfold MEMORY_BYTES at hmem_i
    have ne : word (source n i.val) ≠ word (destination 1 n index) :=
      encoded_ne (by omega) (by omega) (by omega)
    rw [nextMem, if_neg ne, row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · obtain ⟨_, bound⟩ := address_bounds (L := 1) (by omega) (by omega) dims hi (Nat.le_of_lt i.isLt)
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination 1 n i.val) ≠ word (destination 1 n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

private theorem copy_rows1 {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (dims : n ≤ 48)
    (initial : AtRow1 n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (6 * k) (6 * k) ∧ AtRow1 n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step1 access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy1 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (pos : 0 < n) (dims : n ≤ 48)
    (enough : 6 * n + 5 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination 1 n 0)) (count : s.getReg .x12 = word n)
    (inL : s.getReg .x13 = word 1) (outL : s.getReg .x14 = word 1)
    (endDst : s.getReg .x15 = word (destination 1 n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination 1 n i.val)) = input i) ∧
      result.cycles = 6 * n + 5 := by
  let start1 := execInstrBr s (.SLLI .x6 .x12 3)
  let start2 := execInstrBr start1 (.SLLI .x8 .x14 3)
  have at01 : start1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have entry1 : GuardedRuns regions image s start1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image start1 start2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image start1 1 (.base (.SLLI .x8 .x14 3)) (by decide) at01 rfl) rfl rfl
  have atZero : AtRow1 n 0 input start2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega)⟩
    · change start1.pc + 4 = if 0 < n then _ else _; rw [at01, if_pos pos]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x14 <<< 3 = _; rw [outL, stride_shift]
    · change s.getReg .x10 = _; simpa using src
    · change s.getReg .x11 = _; exact dst
    · change s.getReg .x13 = _; exact inL
    · change s.getReg .x14 = _; exact outL
    · change s.getReg .x15 = _; exact endDst
  obtain ⟨finish, rows, copied⟩ := copy_rows1 access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1028 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x102c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 10 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 11 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 12 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (6 * n + 5))
  dsimp only
  rw [show fuel = (1 + 1 + 6 * n + 1 + 1) + (fuel - (6 * n + 5) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

-- ==================== Case L = 2 (8 cycles/row, 8*n + 5 total) ====================

private structure AtRow2 (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1008 else 0x1028
  stride : s.getReg .x6 = word (8 * n)
  outStep : s.getReg .x8 = word 16
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination 2 n index)
  inL : s.getReg .x13 = word 1
  outL : s.getReg .x14 = word 2
  endDst : s.getReg .x15 = word (destination 2 n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination 2 n i.val)) = input i
  outputsHi : ∀ i : Fin n, i.val < index → s.getMem (word (destination 2 n i.val + 8)) = (input i).sshiftRight 63

private theorem row_step2 {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess2 n regions) (dims : n ≤ 48)
    (hi : index < n) (row : AtRow2 n index input s) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧ AtRow2 n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.BEQ .x14 .x13 12)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let s5 := execInstrBr s4 (.SD .x11 .x7 8)
  let s6 := execInstrBr s5 (.ADD .x11 .x11 .x8)
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  let next := execInstrBr s7 (.BNE .x11 .x15 (-28))

  have pc : s.pc = 0x1008 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x100c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1010 := by change s1.pc + 4 = _; rw [at1]; rfl
  have ne14_13 : s2.getReg .x14 ≠ s2.getReg .x13 := by
    change s.getReg .x14 ≠ s.getReg .x13; rw [row.outL, row.inL]; decide
  have at3 : s3.pc = 0x1014 := by
    simp [s3, execInstrBr, ne14_13, MachineState.setPC, at2]
  have at4 : s4.pc = 0x1018 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x101c := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1020 := by change s5.pc + 4 = _; rw [at5]; rfl
  have at7 : s7.pc = 0x1024 := by change s6.pc + 4 = _; rw [at6]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dstHiWord : s.getReg .x11 + signExtend12 8 = word (destination 2 n index + 8) := by
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  obtain ⟨separate, inMemory⟩ := address_bounds (L := 2) (by omega) (by omega) dims hi (Nat.le_of_lt hi)
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeLoOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _ _)
  have s3Regs (r : Reg) : s3.getReg r = s2.getReg r := by
    dsimp [s3, execInstrBr]; split <;> simp
  have s3Mem (a : Word) : s3.getMem a = s2.getMem a := by
    dsimp [s3, execInstrBr]; split <;> simp
  have s4Dst : s4.getReg .x11 = s.getReg .x11 := by
    change s3.getReg .x11 = _; rw [s3Regs]; rfl
  have storeHiOK : accessValid (s4.getReg .x11 + signExtend12 8) 8 = true := by
    rw [s4Dst, dstHiWord]; exact access_word (by omega) (destination_hi_aligned _ _ _)

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 2 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have storeLo : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 3 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLo index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have fallHi : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 4 (.base (.BEQ .x14 .x13 12)) (by decide) at2 rfl) rfl rfl
  have signShift : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 5 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have storeHi : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 6 (.base (.SD .x11 .x7 8)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [s4Dst, dstHiWord]; exact access.storeHi index hi
    change (if accessValid (s4.getReg .x11 + signExtend12 8) 8 then some s5 else none) = _
    rw [storeHiOK]; rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 7 (.base (.ADD .x11 .x11 .x8)) (by decide) at5 rfl) rfl rfl
  have advanceSrc : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 8 (.base (.ADD .x10 .x10 .x6)) (by decide) at6 rfl) rfl rfl
  have branch : GuardedRuns regions image s7 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 9 (.base (.BNE .x11 .x15 (-28))) (by decide) at7 rfl) rfl rfl
  refine ⟨next, load.thenDo storeLo |>.thenDo fallHi |>.thenDo signShift |>.thenDo storeHi |>.thenDo advanceDst |>.thenDo advanceSrc |>.thenDo branch, ?_⟩

  have dst7 : s7.getReg .x11 = word (destination 2 n (index + 1)) := by
    change s3.getReg .x11 + s3.getReg .x8 = _
    rw [s3Regs, s3Regs]; change s.getReg .x11 + s.getReg .x8 = _
    rw [row.dst, row.outStep, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have end7 : s7.getReg .x15 = word (destination 2 n n) := by
    change s3.getReg .x15 = _; rw [s3Regs]; exact row.endDst
  obtain ⟨_, endMem⟩ := address_bounds (L := 2) (by omega) (by omega) dims hi (le_refl n)
  obtain ⟨_, nextDstMem⟩ := address_bounds (L := 2) (by omega) (by omega) dims hi (by omega : index + 1 ≤ n)
  have nextPC : next.pc = if index + 1 < n then 0x1008 else 0x1028 := by
    by_cases more : index + 1 < n
    · have ne : word (destination 2 n (index + 1)) ≠ word (destination 2 n n) := by
        unfold MEMORY_BYTES at endMem nextDstMem
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, dst7, end7, ne, more, MachineState.setPC, at7, signExtend13]
    · have eqIdx : index + 1 = n := by omega
      simp [next, execInstrBr, dst7, end7, eqIdx, more, MachineState.setPC, at7]
  have nextRegs (r : Reg) : next.getReg r = s7.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have s4Reg7 : s4.getReg .x7 = (input ⟨index, hi⟩).sshiftRight 63 := by
    change (s3.getReg .x7).sshiftRight 63 = _
    rw [s3Regs]
    change (s.getMem (s.getReg .x10 + 8)).sshiftRight 63 = _
    rw [srcWord, row.inputs ⟨index, hi⟩]
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination 2 n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else if a = word (destination 2 n index) then input ⟨index, hi⟩
      else s.getMem a := by
    have h1 : next.getMem a = s7.getMem a := by dsimp [next, execInstrBr]; split <;> simp
    rw [h1]
    change (s4.setMem (s4.getReg .x11 + signExtend12 8) (s4.getReg .x7)).getMem a = _
    rw [readMem_writeMem, s4Dst, dstHiWord, s4Reg7]
    split
    · rfl
    · change s3.getMem a = _
      rw [s3Mem]
      change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
      rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; change s3.getReg .x6 = _; rw [s3Regs]; exact row.stride
  · rw [nextRegs]; change s3.getReg .x8 = _; rw [s3Regs]; exact row.outStep
  · rw [nextRegs]; change s3.getReg .x10 + s3.getReg .x6 = _
    rw [s3Regs, s3Regs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs, dst7]
  · rw [nextRegs]; change s3.getReg .x13 = _; rw [s3Regs]; exact row.inL
  · rw [nextRegs]; change s3.getReg .x14 = _; rw [s3Regs]; exact row.outL
  · rw [nextRegs, end7]
  · intro i
    obtain ⟨hsep_i, hmem_i⟩ := address_bounds (L := 2) (by omega) (by omega) dims i.isLt (Nat.le_of_lt hi)
    unfold MEMORY_BYTES at hmem_i
    have neHi : word (source n i.val) ≠ word (destination 2 n index + 8) :=
      encoded_ne (by omega) (by omega) (by omega)
    have neLo : word (source n i.val) ≠ word (destination 2 n index) :=
      encoded_ne (by omega) (by omega) (by omega)
    rw [nextMem, if_neg neHi, if_neg neLo, row.inputs]
  · intro i earlier
    unfold MEMORY_BYTES at inMemory
    by_cases same : i.val = index
    · subst index
      have neHi : word (destination 2 n i.val) ≠ word (destination 2 n i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg neHi, if_pos rfl]
    · obtain ⟨_, bound⟩ := address_bounds (L := 2) (by omega) (by omega) dims hi (Nat.le_of_lt i.isLt)
      unfold MEMORY_BYTES at bound
      have neHi : word (destination 2 n i.val) ≠ word (destination 2 n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination 2 n i.val) ≠ word (destination 2 n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi, if_neg neLo, row.outputsLo i (by omega)]
  · intro i earlier
    unfold MEMORY_BYTES at inMemory
    by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · obtain ⟨_, bound⟩ := address_bounds (L := 2) (by omega) (by omega) dims hi (Nat.le_of_lt i.isLt)
      unfold MEMORY_BYTES at bound
      have neHi : word (destination 2 n i.val + 8) ≠ word (destination 2 n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination 2 n i.val + 8) ≠ word (destination 2 n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi, if_neg neLo, row.outputsHi i (by omega)]

private theorem copy_rows2 {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess2 n regions) (dims : n ≤ 48)
    (initial : AtRow2 n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (8 * k) (8 * k) ∧ AtRow2 n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step2 access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy2 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess2 n regions) (pos : 0 < n) (dims : n ≤ 48)
    (enough : 8 * n + 5 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination 2 n 0)) (count : s.getReg .x12 = word n)
    (inL : s.getReg .x13 = word 1) (outL : s.getReg .x14 = word 2)
    (endDst : s.getReg .x15 = word (destination 2 n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination 2 n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination 2 n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 8 * n + 5 := by
  let start1 := execInstrBr s (.SLLI .x6 .x12 3)
  let start2 := execInstrBr start1 (.SLLI .x8 .x14 3)
  have at01 : start1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have entry1 : GuardedRuns regions image s start1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image start1 start2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image start1 1 (.base (.SLLI .x8 .x14 3)) (by decide) at01 rfl) rfl rfl
  have atZero : AtRow2 n 0 input start2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change start1.pc + 4 = if 0 < n then _ else _; rw [at01, if_pos pos]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x14 <<< 3 = _; rw [outL, stride_shift]
    · change s.getReg .x10 = _; simpa using src
    · change s.getReg .x11 = _; exact dst
    · change s.getReg .x13 = _; exact inL
    · change s.getReg .x14 = _; exact outL
    · change s.getReg .x15 = _; exact endDst
  obtain ⟨finish, rows, copied⟩ := copy_rows2 access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1028 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x102c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 10 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 11 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 12 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (8 * n + 5))
  dsimp only
  rw [show fuel = (1 + 1 + 8 * n + 1 + 1) + (fuel - (8 * n + 5) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt, by dsimp; omega⟩

-- ==================== Decoding & Unified Entrypoint ====================

private theorem ofInt64_small (x : Int) (h1 : -(2 : Int) ^ 32 ≤ x) (h2 : x < (2 : Int) ^ 32) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · simp; omega
  · simp; omega

private theorem signext64_ofInt_small (x : Int) (h1 : -(2 : Int) ^ 32 ≤ x) (h2 : x < (2 : Int) ^ 32) :
    let w := BitVec.ofInt 64 x
    (w.toNat : Int) + (2 : Int) ^ 64 * (w.sshiftRight 63).toInt = x := by
  dsimp only
  have hto : (BitVec.ofInt 64 x).toInt = x := ofInt64_small x h1 h2
  have hsh_int : ((BitVec.ofInt 64 x).sshiftRight 63).toInt = x >>> 63 := by
    rw [BitVec.toInt_sshiftRight, hto]
  rw [hsh_int]
  have hw_lt : (BitVec.ofInt 64 x).toNat < 2 ^ 64 := (BitVec.ofInt 64 x).isLt
  by_cases hx : 0 ≤ x
  · have hsh0 : x >>> 63 = 0 := by rw [Int.shiftRight_eq_div_pow]; omega
    rw [hsh0]
    unfold BitVec.toInt at hto
    split at hto <;> omega
  · have hsh1 : x >>> 63 = -1 := by rw [Int.shiftRight_eq_div_pow]; omega
    rw [hsh1]
    unfold BitVec.toInt at hto
    split at hto <;> omega

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 48)
    (S : Nat) (enough : 8 * n + 5 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 1859775386451476080509 1000000000000)
      (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 1859775386451476080509 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 8 * n + 5 := by
  let initial := riscvDimensionInitial p image basis S 1859775386451476080509 1000000000000
  have hp0 : 0 < p := Nat.lt_of_lt_of_le pos hn
  have iw : inputLimbs p = 1 :=
    (by decide : ∀ q : Fin 49, 0 < q.val → inputLimbs q.val = 1) ⟨p, by omega⟩ hp0
  have ow_cases : outputLimbs p 1859775386451476080509 1000000000000 = 1 ∨ outputLimbs p 1859775386451476080509 1000000000000 = 2 :=
    (by decide : ∀ q : Fin 49, 0 < q.val → (outputLimbs q.val 1859775386451476080509 1000000000000 = 1 ∨ outputLimbs q.val 1859775386451476080509 1000000000000 = 2)) ⟨p, by omega⟩ hp0
  have bits : riscvDimensionEntryBits p ≤ 32 :=
    (by decide : ∀ q : Fin 49, 0 < q.val → riscvDimensionEntryBits q.val ≤ 32) ⟨p, by omega⟩ hp0
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) bits
  have entry_bounds : ∀ i : Fin n, -(2 : Int) ^ 32 ≤ basis i ⟨0, pos⟩ ∧ basis i ⟨0, pos⟩ < (2 : Int) ^ 32 := by
    intro i
    have habs : (basis i ⟨0, pos⟩).natAbs < 2 ^ riscvDimensionEntryBits p := input.2 i ⟨0, pos⟩
    have habs32 : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 := Nat.lt_of_lt_of_le habs hpow
    have habs_int : |(basis i ⟨0, pos⟩)| < (2 : Int) ^ 32 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast habs32
    rw [abs_lt] at habs_int
    exact ⟨le_of_lt habs_int.1, habs_int.2⟩
  rcases ow_cases with hL1 | hL2
  · have base1 : riscvDimensionOutputBase p n = destination 1 n 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have end1 : (dimensionRegions p n image S 1859775386451476080509 1000000000000).scratch.1 = destination 1 n n := by
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hL1, destination]
    have reg13 : initial.getReg .x13 = word 1 := by
      change word (inputLimbs p) = word 1; rw [iw]
    have reg14 : initial.getReg .x14 = word 1 := by
      change word (outputLimbs p 1859775386451476080509 1000000000000) = word 1; rw [hL1]
    obtain ⟨succeeded, outputs, cycles⟩ := execute_copy1 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess1 hn hp S iw hL1) pos (by omega) (by omega)
      rfl rfl (congrArg word base1) rfl reg13 reg14 (congrArg word end1)
      (Starter.initial_firstColumn image basis hn hp S)
    dsimp only at succeeded outputs cycles ⊢
    have hcyc : (execute image W (riscvDimensionInitial p image basis S 1859775386451476080509 1000000000000)
        (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))).cycles = 6 * n + 5 := cycles
    refine ⟨succeeded, ?_, by omega⟩
    funext i
    simp only [riscvDimensionOutput, hL1, decodeSigned, Nat.add_zero, Nat.mul_one, base1]
    have haddr : BitVec.ofNat 64 (destination 1 n 0 + 8 * i.val) = word (destination 1 n i.val) := by
      apply congrArg word; unfold destination; omega
    have hlo : (execute image W initial (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))).state.getMem
        (word (destination 1 n i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := outputs i
    rw [haddr, hlo]
    exact ofInt64_small _ (entry_bounds i).1 (entry_bounds i).2
  · have base2 : riscvDimensionOutputBase p n = destination 2 n 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have end2 : (dimensionRegions p n image S 1859775386451476080509 1000000000000).scratch.1 = destination 2 n n := by
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hL2, destination]; omega
    have reg13 : initial.getReg .x13 = word 1 := by
      change word (inputLimbs p) = word 1; rw [iw]
    have reg14 : initial.getReg .x14 = word 2 := by
      change word (outputLimbs p 1859775386451476080509 1000000000000) = word 2; rw [hL2]
    obtain ⟨succeeded, outputsLo, outputsHi, cycles⟩ := execute_copy2 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess2 hn hp S iw hL2) pos (by omega) enough
      rfl rfl (congrArg word base2) rfl reg13 reg14 (congrArg word end2)
      (Starter.initial_firstColumn image basis hn hp S)
    dsimp only at succeeded outputsLo outputsHi cycles ⊢
    have hcyc : (execute image W (riscvDimensionInitial p image basis S 1859775386451476080509 1000000000000)
        (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))).cycles = 8 * n + 5 := cycles
    refine ⟨succeeded, ?_, by omega⟩
    funext i
    simp only [riscvDimensionOutput, hL2, decodeSigned, Nat.add_zero, base2]
    have haddr0 : BitVec.ofNat 64 (destination 2 n 0 + 8 * (i.val * 2)) = word (destination 2 n i.val) := by
      apply congrArg word; unfold destination; omega
    have haddr1 : BitVec.ofNat 64 (destination 2 n 0 + 8 * (i.val * 2 + 1)) = word (destination 2 n i.val + 8) := by
      apply congrArg word; unfold destination; omega
    have hlo : (execute image W initial (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))).state.getMem
        (word (destination 2 n i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := outputsLo i
    have hhi : (execute image W initial (some (dimensionRegions p n image S 1859775386451476080509 1000000000000))).state.getMem
        (word (destination 2 n i.val + 8)) = (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).sshiftRight 63 := outputsHi i
    rw [haddr0, haddr1, hlo, hhi]
    exact signext64_ofInt_small _ (entry_bounds i).1 (entry_bounds i).2

end HermiteSVP.FirstColumnCopy
