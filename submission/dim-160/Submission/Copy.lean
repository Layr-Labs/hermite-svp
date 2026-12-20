import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 11-instruction sign-extending first-column copy loop using `a5` (output end)
    as the loop sentinel: 7*k + 4 cycles (down from 8*k + 4) and -32 bits of S. -/
def image : Image := ⟨[
  0x00361313, -- 0: slli x6, a2, 3
  0x00853383, -- 1: ld   x7, 8(a0)
  0x0075b023, -- 2: sd   x7, 0(a1)
  0x43f3d393, -- 3: srai x7, x7, 63
  0x0075b423, -- 4: sd   x7, 8(a1)
  0x00650533, -- 5: add  a0, a0, x6
  0x01058593, -- 6: addi a1, a1, 16
  0xfef594e3, -- 7: bne  a1, a5, -24 (to 1)
  0x00100293, -- 8: addi t0, zero, 1
  0x00000513, -- 9: addi a0, zero, 0
  0x00000073  -- 10: ecall
], []⟩

private def source (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 16 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {k i j : Nat} (dims : k ≤ 160) (hi : i < k) (hj : j ≤ k) :
    source k i + 8 ≤ destination k 0 ∧ destination k j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (k row : Nat) : destination k row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (k : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  store : ∀ i < k, regions.permits image (word (destination k i)).toNat 8 true = true
  storeHigh : ∀ i < k, regions.permits image (word (destination k i + 8)).toNat 8 true = true

private theorem copyAccess {p k : Nat} (hk0 : 0 < k) (hk : k ≤ p) (hp : p ≤ 160) (S : Nat) :
    CopyAccess k (dimensionRegions p k image S 1822928958972973689 2) := by
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow : outputLimbs p 1822928958972973689 2 = 2 := outputWidth (by omega) hp
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (j := 0) (by omega) hi (by omega)
    have haddr : source k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (j := i) (by omega) hi (by omega)
    have haddr : destination k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 1822928958972973689 2)
        (destination k i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (j := i) (by omega) hi (by omega)
    have haddr : destination k i + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 1822928958972973689 2)
        (destination k i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    word x ≠ word y := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

private theorem read_write_separate {k i j : Nat} (dims : k ≤ 160) (hi : i < k) (hj : j < k)
    (limb : Nat) (hl : limb < 2) :
    word (source k i) ≠ word (destination k j + 8 * limb) := by
  obtain ⟨h, h64⟩ := address_bounds (j := j) dims hi (by omega)
  have hj0 : destination k 0 ≤ destination k j := by unfold destination; omega
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (addr b v : Word) :
    (s.setMem addr v).getMem b = if b = addr then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (k : Nat) : word k <<< 3 = word (8 * k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word k * word 8 = word (8 * k)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (k index : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = if index < k then 0x1004 else 0x1020
  stride : s.getReg .x6 = word (8 * k)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (k * index))
  dst : s.getReg .x11 = word (destination k index)
  endPtr : s.getReg .x15 = word (destination k k)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputs : ∀ i : Fin k, i.val < index → s.getMem (word (destination k i.val)) = input i
  outputHigh : ∀ i : Fin k, i.val < index → s.getMem (word (destination k i.val + 8)) = (input i).sshiftRight 63

private theorem row_step {k index : Nat} {input : Fin k → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 160)
    (hi : index < k) (row : AtRow k index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow k (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.SRAI .x7 .x7 63)
  let s4 := execInstrBr s3 (.SD .x11 .x7 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))
  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source k index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have highWord : s.getReg .x11 + 8 = word (destination k index + 8) := by
    rw [row.dst]; exact (BitVec.ofNat_add ..).symm
  obtain ⟨separate, inMemory⟩ := address_bounds (j := index) dims hi (by omega)
  have hdest0 : destination k 0 ≤ destination k index := by unfold destination; omega
  have inMemEnd := (address_bounds (j := k) dims hi (le_refl k)).2
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    change accessValid (s.getReg .x11 + 8) 8 = true
    rw [highWord]; apply access_word (by omega)
    unfold destination DIMENSION_INPUT_BASE; omega
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have extend : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, (((((load.thenDo store).thenDo extend).thenDo storeHigh).thenDo advanceSrc).thenDo advanceDst).thenDo branch, ?_⟩
  have nextDst : s6.getReg .x11 = word (destination k (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have nextEnd : s6.getReg .x15 = word (destination k k) := row.endPtr
  have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1020 := by
    by_cases more : index + 1 < k
    · have inMemNext := (address_bounds (j := index + 1) dims hi (by omega)).2
      unfold MEMORY_BYTES at inMemNext inMemEnd
      have ne := encoded_ne (x := destination k (index + 1)) (y := destination k k) (by omega) (by omega)
        (by unfold destination; omega)
      simp [next, execInstrBr, nextDst, nextEnd, ne, more, MachineState.setPC, at6, signExtend13]
    · have heq : index + 1 = k := by omega
      simp [next, execInstrBr, nextDst, nextEnd, heq, MachineState.setPC, at6]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (destination k index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else if addr = word (destination k index) then input ⟨index, hi⟩ else s.getMem addr := by
    have afterBranch : next.getMem addr = s6.getMem addr := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem addr = _
    rw [readMem_writeMem, readMem_writeMem, BitVec.add_zero, srcWord, highWord,
      row.dst, row.inputs ⟨index, hi⟩]
  have different (i : Fin k) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (ne : i.val ≠ index ∨ limb ≠ other) :
      word (destination k i.val + 8 * limb) ≠ word (destination k index + 8 * other) := by
    have bound := (address_bounds (j := i.val) dims hi (by omega)).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact nextEnd
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hi 0 (by decide)
    have h1 := read_write_separate dims i.isLt hi 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem copy_rows {k : Nat} {input : Fin k → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 160)
    (initial : AtRow k 0 input start) (m : Nat) (hm : m ≤ k) :
    ∃ finish, GuardedRuns regions image start finish (7 * m) (7 * m) ∧ AtRow k m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {k fuel : Nat} (s : State) (input : Fin k → Word)
    {regions : MemoryRegions} (access : CopyAccess k regions) (pos : 0 < k) (dims : k ≤ 160)
    (enough : 7 * k + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination k 0)) (count : s.getReg .x12 = word k)
    (endPtr : s.getReg .x15 = word (destination k k))
    (inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin k, result.state.getMem (word (destination k i.val)) = input i) ∧
      (∀ i : Fin k, result.state.getMem (word (destination k i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * k + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow k 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < k then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · exact endPtr
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero k (le_refl k)
  have afterLoop : finish.pc = 0x1020 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1024 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 8 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 9 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := ((entry.thenDo rows).thenDo setHalt).thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 10 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (7 * k + 4))
  dsimp only
  rw [show fuel = (1 + 7 * k + 1 + 1) + (fuel - (7 * k + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, fun i => copied.outputHigh i i.isLt, by dsimp; omega⟩

private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int) ^ 64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 160)
    (S : Nat) (enough : 7 * k + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 1822928958972973689 2)
      (some (dimensionRegions p k image S 1822928958972973689 2))
    result.exit = .success ∧ riscvDimensionOutput p k 1822928958972973689 2 result.state =
        (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * k + 4 := by
  let initial := riscvDimensionInitial p image basis S 1822928958972973689 2
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow : outputLimbs p 1822928958972973689 2 = 2 := outputWidth (by omega) hp
  have base : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : riscvDimensionOutputBase p k + outputBytes p k 1822928958972973689 2 = destination k k := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination]
    omega
  obtain ⟨succeeded, outputs, highOutputs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess pos hk hp S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word endBase)
    (Starter.initial_firstColumn image basis hk hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
  have addressLow : riscvDimensionOutputBase p k + 8 * (i.val * 2) = destination k i.val := by
    rw [base]; unfold destination; omega
  have addressHigh : riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1) = destination k i.val + 8 := by
    rw [base]; unfold destination; omega
  rw [addressLow, addressHigh, outputs i, highOutputs i, decode_sign_extension]
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 56 := entryBits_le hp
  have entryBound : (basis i ⟨0, pos⟩).natAbs < 2 ^ 56 :=
    entry.trans_le (Nat.pow_le_pow_right (by decide) bits)
  have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  exact integer

end HermiteSVP.FirstColumnCopy
