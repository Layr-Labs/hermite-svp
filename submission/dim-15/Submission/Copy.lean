import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 9-instruction first-column copy loop using `a5` (scratch base = output end)
    as the loop sentinel, eliminating the decrement counter: 5*k + 4 cycles. -/
def image : Image := ⟨[
  0x00361313, -- 0: slli x6, a2, 3
  0x00853383, -- 1: ld   x7, 8(a0)
  0x0075b023, -- 2: sd   x7, 0(a1)
  0x00650533, -- 3: add  a0, a0, x6
  0x00858593, -- 4: addi a1, a1, 8
  0xfef598e3, -- 5: bne  a1, a5, -16 (to 1)
  0x00100293, -- 6: addi t0, zero, 1
  0x00000513, -- 7: addi a0, zero, 0
  0x00000073  -- 8: ecall
], []⟩

private def source (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {k i j : Nat} (dims : k ≤ 15) (hi : i < k) (hj : j ≤ k) :
    source k i + 8 ≤ destination k 0 ∧ destination k j + 8 ≤ MEMORY_BYTES := by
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

private theorem copyAccess {p k : Nat} (hk : k ≤ p) (hp : p ≤ 15) (S : Nat) :
    CopyAccess k (dimensionRegions p k image S 8641448509267 2127852) := by
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow : outputLimbs p 8641448509267 2127852 = 1 := outputWidth hp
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
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 8641448509267 2127852)
        (destination k i) 8 = true := by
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

private theorem read_write_separate {k i j : Nat} (dims : k ≤ 15) (hi : i < k) (hj : j < k) :
    word (source k i) ≠ word (destination k j) := by
  obtain ⟨h, h64⟩ := address_bounds (j := j) dims hi (by omega)
  unfold MEMORY_BYTES at h64
  have hj0 : destination k 0 ≤ destination k j := by unfold destination; omega
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (addr b v : Word) :
    (s.setMem addr v).getMem b = if b = addr then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (k : Nat) : word k <<< 3 = word (8 * k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word k * word 8 = word (8 * k)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (k index : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = if index < k then 0x1004 else 0x1018
  stride : s.getReg .x6 = word (8 * k)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (k * index))
  dst : s.getReg .x11 = word (destination k index)
  endPtr : s.getReg .x15 = word (destination k k)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputs : ∀ i : Fin k, i.val < index → s.getMem (word (destination k i.val)) = input i

private theorem row_step {k index : Nat} {input : Fin k → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 15)
    (hi : index < k) (row : AtRow k index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ AtRow k (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BNE .x11 .x15 (-16))
  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source k index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds (j := index) dims hi (by omega)
  have hdest0 : destination k 0 ≤ destination k index := by unfold destination; omega
  have inMemEnd := (address_bounds dims hi (le_refl k)).2
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _)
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
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.BNE .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
  refine ⟨next, (((load.thenDo store).thenDo advanceSrc).thenDo advanceDst).thenDo branch, ?_⟩
  have nextDst : s4.getReg .x11 = word (destination k (index + 1)) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have nextEnd : s4.getReg .x15 = word (destination k k) := row.endPtr
  have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1018 := by
    by_cases more : index + 1 < k
    · have inMemNext := (address_bounds dims hi (by omega : index + 1 ≤ k)).2
      unfold MEMORY_BYTES at inMemNext inMemEnd
      have ne := encoded_ne (x := destination k (index + 1)) (y := destination k k) (by omega) (by omega)
        (by unfold destination; omega)
      simp [next, execInstrBr, nextDst, nextEnd, ne, more, MachineState.setPC, at4, signExtend13]
    · have heq : index + 1 = k := by omega
      simp [next, execInstrBr, nextDst, nextEnd, heq, more, MachineState.setPC, at4]
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (destination k index) then input ⟨index, hi⟩ else s.getMem addr := by
    have afterBranch : next.getMem addr = s4.getMem addr := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem addr = _
    rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact nextEnd
  · intro i
    rw [nextMem, if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have b1 := (address_bounds dims hi (by omega : i.val ≤ k)).2
      unfold MEMORY_BYTES at b1 inMemory
      have ne := encoded_ne (x := destination k i.val) (y := destination k index)
        (by omega) (by omega) (by unfold destination; omega)
      rw [if_neg ne, row.outputs i (by omega)]

private theorem copy_rows {k : Nat} {input : Fin k → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 15)
    (initial : AtRow k 0 input start) (m : Nat) (hm : m ≤ k) :
    ∃ finish, GuardedRuns regions image start finish (5 * m) (5 * m) ∧ AtRow k m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {k fuel : Nat} (s : State) (input : Fin k → Word)
    {regions : MemoryRegions} (access : CopyAccess k regions) (pos : 0 < k) (dims : k ≤ 15)
    (enough : 5 * k + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination k 0)) (count : s.getReg .x12 = word k)
    (endPtr : s.getReg .x15 = word (destination k k))
    (inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin k, result.state.getMem (word (destination k i.val)) = input i) ∧
      result.cycles = 5 * k + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow k 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < k then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · exact endPtr
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero k (le_refl k)
  have afterLoop : finish.pc = 0x1018 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x101c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1020 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 6 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 7 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := ((entry.thenDo rows).thenDo setHalt).thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 8 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (5 * k + 4))
  dsimp only
  rw [show fuel = (1 + 5 * k + 1 + 1) + (fuel - (5 * k + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 15)
    (S : Nat) (enough : 5 * k + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 8641448509267 2127852)
      (some (dimensionRegions p k image S 8641448509267 2127852))
    result.exit = .success ∧ riscvDimensionOutput p k 8641448509267 2127852 result.state =
        (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * k + 4 := by
  let initial := riscvDimensionInitial p image basis S 8641448509267 2127852
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow : outputLimbs p 8641448509267 2127852 = 1 := outputWidth hp
  have base : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : riscvDimensionOutputBase p k + outputBytes p k 8641448509267 2127852 = destination k k := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hk hp S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word endBase)
    (Starter.initial_firstColumn image basis hk hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
  have address : riscvDimensionOutputBase p k + 8 * i.val = destination k i.val := by
    rw [base]; unfold destination; omega
  rw [address, outputs i]
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 20 := entryBits_le hp
  have entryBound : (basis i ⟨0, pos⟩).natAbs < 2 ^ 20 :=
    entry.trans_le (Nat.pow_le_pow_right (by decide) bits)
  have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  exact integer

end HermiteSVP.FirstColumnCopy
