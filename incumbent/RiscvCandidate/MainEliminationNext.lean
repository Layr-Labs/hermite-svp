import RiscvCandidate.MainEliminationRecord

namespace HermiteSVP.RiscvCandidate.MainExecution
open Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

def previousValue {n : Nat} (basis : Hex.Matrix Int n n) (k : Nat) (hk : k < n) : Int :=
  (LLLState.ofBasis basis).d.get ⟨k,Nat.lt_succ_of_lt hk⟩

theorem previousValue_eq {n : Nat} (basis : Hex.Matrix Int n n) (k : Nat) (hk : k < n) :
    previousValue basis k hk = (GramSchmidt.Int.gramDet basis k hk.le : Int) := by
  unfold previousValue
  rw [(HexLLLTheory.LLLState.ofBasis_valid basis).d_eq]
  rfl

theorem previousValue_positive {n : Nat} (basis : Hex.Matrix Int n n)
    (independent : basis.independent) (k : Nat) (hk : k < n) :
    0 < previousValue basis k hk := by
  rw [previousValue_eq]
  rcases Nat.eq_zero_or_pos k with zero | positive
  · subst k; simp [GramSchmidt.Int.gramDet_zero]
  · exact_mod_cast GramSchmidt.Int.gramDet_pos basis independent k hk.le positive

theorem previousValue_bound {n : Nat} (basis : Hex.Matrix Int n n)
    (nle : n ≤ 8) (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (k : Nat) (hk : k < n) : (previousValue basis k hk).natAbs ≤ 2^(38*k) := by
  rw [previousValue_eq,Int.natAbs_natCast]
  exact native_gramDet_bound nle basis fits k hk.le

theorem currentMatrix_next {n : Nat} (basis : Hex.Matrix Int n n)
    (independent : basis.independent) (k : Nat) (hk : k < n) (next : k+1 < n) :
    currentMatrix basis (k+1) =
      Hex.Matrix.stepMatrix (currentMatrix basis k) k
        (currentValues basis k ⟨k,hk⟩ ⟨k,hk⟩) (previousValue basis k hk) := by
  let state := Hex.Matrix.noPivotLoop k (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))
  have step : state.step = k := elimination_step_eq basis independent k hk
  have room : state.step+1 < n := by omega
  have pivot : state.matrix[state.step][state.step] ≠ 0 := by
    have positive := elimination_pivot_positive basis independent ⟨k,hk⟩
    change 0 < state.matrix[k][k] at positive
    simpa only [step] using ne_of_gt positive
  unfold currentMatrix
  rw [Hex.Matrix.noPivotLoop_add k 1,
    Hex.Matrix.noPivotLoop_of_regular 0 state room pivot,
    Hex.Matrix.noPivotLoop_zero_fuel]
  change Hex.Matrix.stepMatrix state.matrix state.step state.matrix[state.step][state.step]
    state.prevPivot = _
  simp only [step]
  have previous : state.prevPivot = previousValue basis k hk :=
    (elimination_previous_eq basis independent k hk).trans (previousValue_eq basis k hk).symm
  rw [previous]
  rfl

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
