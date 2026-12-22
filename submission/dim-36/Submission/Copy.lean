import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Nine instructions. `x6` holds the row stride `8k`. The ABI already puts the
exclusive end of the output region in `a5` (`x15`, the scratch base), so the loop
needs no separate counter: each trip copies one signed coordinate, advances both
pointers, and branches while the output pointer has not reached `a5`. The final
ECALL is a successful HALT. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00853383, -- ld   x7, 8(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x00650533, -- add  a0, a0, x6
  0x00858593, -- addi a1, a1, 8
  0xfef598e3, -- bne  a1, a5, -16
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 36) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The loop sentinel `destination n n` is the exclusive end of the output
region, one word past the last coordinate, and is still a legal address. -/
private theorem sentinel_bound {n j : Nat} (dims : n ≤ 36) (hj : j ≤ n) :
    destination n j + 8 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have : j ≤ 36 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 36) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 201326585833333335748 1000000000000) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 201326585833333335748 1000000000000 = 1 := by interval_cases p <;> decide
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 201326585833333335748 1000000000000)
        (destination n i) 8 = true := by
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 36) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1004 else 0x1018
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 36) (hi : index < n)
    (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ AtRow n (index + 1) input next := by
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

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word inMemory (destination_aligned _ _)

  -- Each instruction is decoded from the submitted image at its actual PC.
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
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst
    |>.thenDo branch, ?_⟩

  -- The output pointer after this row, and the untouched sentinel.
  have dstNext : s4.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s4.getReg .x15 = word (destination n n) := row.limit

  -- The branch continues exactly when there is another row to copy.
  have nextPC : next.pc = if index + 1 < n then 0x1004 else 0x1018 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : s4.getReg .x11 ≠ s4.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at4, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : s4.getReg .x11 = s4.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at4]
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = if a = word (destination n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstNext
  · rw [nextRegs]; exact limitSame
  · intro i; rw [nextMem, if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

/-- Compose the checked five-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 36)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * k) (5 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 36)
    (enough : 5 * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles = 5 * n + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < n then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x15 = _; exact limit
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1018 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x101c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1020 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 6 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 7 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 8 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (5 * n + 4))
  dsimp only
  rw [show fuel = (1 + 5 * n + 1 + 1) + (fuel - (5 * n + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

/-- The same copy loop fits the common budget at every dimension and precision
through the cutoff. Extra reserved scratch and unused cycle fuel do not affect
the output. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 36)
    (S : Nat) (enough : 5 * n + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 201326585833333335748 1000000000000)
      (some (dimensionRegions p n image S 201326585833333335748 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 201326585833333335748 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * n + 4 := by
  let initial := riscvDimensionInitial p image basis S 201326585833333335748 1000000000000
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 201326585833333335748 1000000000000 = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 201326585833333335748 1000000000000 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  obtain ⟨succeeded, outputs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word limitEq)
    (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  refine (congrArg BitVec.toInt (outputs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 25 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 25 := entry.trans_le hpow
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
