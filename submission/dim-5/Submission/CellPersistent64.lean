import Submission.CellReductionRow64
import Submission.CellLovasz64
import Submission.CellSwap64

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellPersistent64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64 CellLovasz64

theorem column_constant (heap : Heap) (n j : Nat) :
    CellReduction64.reducedColumn heap n j constantThree=heap constantThree := by
  unfold CellReduction64.reducedColumn
  split
  · rw [CellReduction64.takenPlan,executeCalls_append,
      CellReduction64.update_frame _ n j constantThree (by simp [constantThree]) (by simp [constantThree]) (by simp [constantThree]),
      CellReduction64.quotient_frame _ j constantThree (by simp [constantThree]) (by simp [constantThree,CellReduction64.quotient])]
    exact CellReduction64.guard_frame heap j constantThree (by simp [constantThree])
  · exact CellReduction64.guard_frame heap j constantThree (by simp [constantThree])

theorem columns_constant (heap : Heap) (n count : Nat) :
    CellReductionRow64.columns heap n count constantThree=heap constantThree := by
  induction count generalizing heap with
  | zero => rfl
  | succ count ih => rw [CellReductionRow64.columns_succ,ih,column_constant]

theorem phase_constant (heap : Heap) (n k : Nat) :
    CellReductionRow64.phase heap n k constantThree=heap constantThree := by
  rw [CellReductionRow64.phase,commit_frame _ k n constantThree
    (by intros;simp [constantThree,basis]) (by intros;simp [constantThree,nu]),columns_constant]
  exact stage_frame heap k n constantThree (by simp [constantThree]) (by simp [constantThree])

theorem lovasz_constant (heap : Heap) (k : Nat) :
    CellLovasz64.state heap k constantThree=heap constantThree :=
  CellLovasz64.frame heap k constantThree (by simp [constantThree])

theorem swap_constant (heap : Heap) (n k : Nat) : CellSwap64.state heap n k constantThree=heap constantThree := by
  rw [CellSwap64.state_parts,executeCall_frame _ _ constantThree (by simp [Call.target,constantThree,CellSwap64.determinant])]
  rw [CellSwap64.tails_frame _ n k constantThree (by simp [constantThree]) (by simp [constantThree])
    (by simp [constantThree,CellSwap64.saved])]
  rw [CellSwap64.coordinates_frame _ .nu k (k-1) constantThree (by simp [constantThree]) (by simp [constantThree]),
    CellSwap64.coordinates_frame _ .basis k n constantThree (by simp [constantThree]) (by simp [constantThree])]
  exact CellSwap64.prepare_frame heap k constantThree (by simp [constantThree]) (by simp [constantThree])

end HermiteSVP.Lll.CellPersistent64
