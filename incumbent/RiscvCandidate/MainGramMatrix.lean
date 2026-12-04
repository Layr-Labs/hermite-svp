import RiscvCandidate.MainGramIteration

/-! All n² initial Gram entries, including preservation of the input basis and constants. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramLoopState (state : State) (n : Nat) : Nat → State
  | 0 => state
  | count+1 => gramIterationEnd (gramLoopState state n count) n count

def GramMatrixInvariant {n : Nat} (initial current : State) (basis : Basis n) (count : Nat) : Prop :=
  GramControl current n count ∧
  (∀ i j : Fin n, InitialWordStored current (basisSlot i.val j.val) (basis j i)) ∧
  (∀ i j : Fin n, n*i.val+j.val < count →
    StoresInt current (gramSlot i.val j.val) (gramPartial basis i j n)) ∧
  current.getReg .x2 = initial.getReg .x2 ∧
  (∀ index < 288, (index < 128 ∨ 192 ≤ index) → SlotMemoryEq initial current (workSlot index))

theorem run_gramMatrixPrefix {n : Nat} (state : State) (basis : Basis n) (count : Nat)
    (hn : 0 < n) (nle : n ≤ 8) (within : count ≤ n*n)
    (control : GramControl state n 0)
    (words : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i))
    (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles, Runs Program.image state (gramLoopState state n count) steps cycles ∧
      cycles ≤ 232*count ∧ GramMatrixInvariant state (gramLoopState state n count) basis count := by
  induction count with
  | zero =>
    refine ⟨0, 0, Runs.zero _ _, by omega, control, words, ?_, rfl, ?_⟩
    · intro i j impossible; omega
    · intro index inside outside offset bound; rfl
  | succ count induction =>
    obtain ⟨steps, cycles, priorRun, budget, invariant⟩ := induction (by omega)
    have before : count < n*n := by omega
    have rowBound : count/n < n := Nat.div_lt_of_lt_mul before
    have colBound : count%n < n := Nat.mod_lt count hn
    obtain ⟨nextSteps, nextCycles, nextRun, nextBudget, nextControl, stored, sp, frame⟩ :=
      run_gramIteration (gramLoopState state n count) basis count hn nle before invariant.1 invariant.2.1 fits
    refine ⟨steps + nextSteps, cycles + nextCycles, priorRun.thenDo nextRun, by omega,
      nextControl, ?_, ?_, sp.trans invariant.2.2.2.1, ?_⟩
    · intro i j
      apply (invariant.2.1 i j).frame
      rw [basisSlot_work]
      apply frame
      · have hi := i.isLt; have hj := j.isLt; omega
      · have hi := i.isLt; have hj := j.isLt; omega
    · intro i j visited
      by_cases old : n*i.val+j.val < count
      · apply (invariant.2.2.1 i j old).frame
        rw [gramSlot_work]
        apply frame
        · have hi := i.isLt; have hj := j.isLt; omega
        · intro same
          have hi := i.isLt
          have hj := j.isLt
          have rows : i.val = count/n := by omega
          have cols : j.val = count%n := by omega
          have decomposition := Nat.mod_add_div count n
          rw [rows,cols] at old
          omega
      · have current : n*i.val+j.val = count := by omega
        have iEq : i.val = count/n := by
          rw [←current, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have jEq : j.val = count%n := by
          rw [←current, Nat.add_mod]
          simp [Nat.mod_eq_of_lt j.isLt]
        have iFin : i = ⟨count/n,rowBound⟩ := Fin.ext iEq
        have jFin : j = ⟨count%n,colBound⟩ := Fin.ext jEq
        subst i j
        exact stored
    · intro index inside outside
      exact (invariant.2.2.2.2 index inside outside).trans (frame index inside (by omega))

theorem gramPartial_complete {n : Nat} (basis : Basis n) (row col : Fin n) :
    gramPartial basis row col n =
      (((Hex.Matrix.gramMatrix (hexBasis basis)).getRow row).get col) := by
  rw [gramPartial, ←Fin.sum_univ_eq_sum_range]
  simp only [gramTerm, Fin.isLt, ↓reduceDIte]
  change _ = (Hex.Matrix.gramMatrix (hexBasis basis))[row][col]
  rw [Hex.Matrix.getElem_gramMatrix, HexMatrixTheory.dotProduct_eq]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i inside
  simp [HexMatrixTheory.vectorEquiv_apply, Hex.Matrix.row, hexBasis_entry]

theorem gramMatrix_complete {n : Nat} (state : State) (basis : Basis n)
    (hn : 0 < n) (nle : n ≤ 8) (control : GramControl state n 0)
    (words : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i))
    (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles, Runs Program.image state (gramLoopState state n (n*n)) steps cycles ∧
      cycles ≤ 14848 ∧
      (gramLoopState state n (n*n)).pc = BitVec.ofNat 64 (4096 + 4 * 78) ∧
      (gramLoopState state n (n*n)).getReg .x18 = BitVec.ofNat 64 n ∧
      (gramLoopState state n (n*n)).getReg .x2 = state.getReg .x2 ∧
      BasisStored (gramLoopState state n (n*n)) (hexBasis basis) ∧
      GramStored (gramLoopState state n (n*n)) (Hex.Matrix.gramMatrix (hexBasis basis)) ∧
      (∀ index < 288, (index < 128 ∨ 192 ≤ index) →
        SlotMemoryEq state (gramLoopState state n (n*n)) (workSlot index)) := by
  obtain ⟨steps, cycles, run, budget, invariant⟩ :=
    run_gramMatrixPrefix state basis (n*n) hn nle (Nat.le_refl _) control words fits
  refine ⟨steps, cycles, run, ?_, ?_, invariant.1.1, invariant.2.2.2.1, ?_, ?_, invariant.2.2.2.2⟩
  · have square : n*n ≤ 64 := by nlinarith
    omega
  · simpa using invariant.1.2.1
  · intro i j
    change StoresInt _ _ (((hexBasis basis).getRow i)[j.val])
    rw [hexBasis_entry]
    exact (invariant.2.1 i j).1
  · intro i j
    rw [←gramPartial_complete basis i j]
    exact invariant.2.2.1 i j (ProgramInitialInput.entry_index i j)

attribute [irreducible] gramLoopState

end HermiteSVP.RiscvCandidate.MainExecution
