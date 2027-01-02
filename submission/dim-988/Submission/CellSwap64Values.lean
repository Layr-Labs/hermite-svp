import Submission.CellSwap64Prefix
import Submission.CellSwap64Tail

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

theorem state_nonDeterminant (heap : Heap) (n k : Nat) (cell : Cell)
    (notDet : cell.kind≠.determinant) :
    state heap n k cell=tails (beforeTails heap n k) n k cell := by
  rw [state_parts]
  apply executeCall_frame
  intro same
  exact notDet (congrArg Cell.kind same)

theorem state_basis (heap : Heap) (n k i j : Nat)
    (positive : 0<k) (small : n≤1024) (column : j<n) :
    state heap n k (basis i j)=
      if i=k-1 then heap (basis k j) else if i=k then heap (basis (k-1) j) else heap (basis i j) := by
  rw [state_nonDeterminant heap n k (basis i j) (by simp [basis]),
    tails_frame _ n k (basis i j) (by simp [basis]) (by simp [basis]) (by simp [basis,saved])]
  exact beforeTails_basis heap n k i j positive small column

theorem state_determinant (heap : Heap) (n k i : Nat) :
    state heap n k (determinant i)=if i=k then newDeterminant heap k else heap (determinant i) := by
  rw [state_parts]
  change executeCall (tails (beforeTails heap n k) n k) (.copy (determinant k) (saved 4)) (determinant i)=_
  by_cases same : i=k
  · subst i
    rw [ite_eq_left rfl]
    change executeCall _ (.copy (determinant k) (saved 4)) (Call.copy (determinant k) (saved 4)).target=_
    rw [executeCall_target]
    change tails (beforeTails heap n k) n k (saved 4)=_
    rw [tails_frame _ n k (saved 4) (by simp [saved]) (by simp [saved]) (by simp [saved]),
      beforeTails_newDeterminant]
  · rw [ite_eq_right same,executeCall_frame _ _ (determinant i) (by simpa [Call.target,determinant] using same),
      tails_frame _ n k (determinant i) (by simp [determinant]) (by simp [determinant]) (by simp [determinant,saved]),
      beforeTails_determinant]

theorem beforeTails_previousResult (heap : Heap) (n k i : Nat)
    (positive : 0<k) (small : k<1024) (above : k < i) :
    previousResult (beforeTails heap n k) k i=
      (heap (determinant (k-1))*heap (nu i k)+heap (nu k (k-1))*heap (nu i (k-1)))/heap (determinant k) := by
  rw [previousResult,beforeTails_saved heap n k 0 (by decide),beforeTails_saved heap n k 3 (by decide),
    beforeTails_saved heap n k 1 (by decide),
    beforeTails_nu_above heap n k i k positive (by omega) small above,
    beforeTails_nu_above heap n k i (k-1) positive (by omega) (by omega) above]
  rfl

theorem beforeTails_currentResult (heap : Heap) (n k i : Nat)
    (positive : 0<k) (small : k<1024) (above : k < i) :
    currentResult (beforeTails heap n k) k i=
      (heap (determinant (k+1))*heap (nu i (k-1))-heap (nu k (k-1))*heap (nu i k))/heap (determinant k) := by
  rw [currentResult,beforeTails_saved heap n k 2 (by decide),beforeTails_saved heap n k 3 (by decide),
    beforeTails_saved heap n k 1 (by decide),
    beforeTails_nu_above heap n k i k positive (by omega) small above,
    beforeTails_nu_above heap n k i (k-1) positive (by omega) (by omega) above]
  rfl

theorem state_nu (heap : Heap) (n k i j : Nat)
    (positive : 0<k) (inside : k<n) (small : n≤1024) (row : i<n) (column : j<1024) :
    state heap n k (nu i j)=
      if i=k-1 ∧ j<k-1 then heap (nu k j)
      else if i=k ∧ j<k-1 then heap (nu (k-1) j)
      else if k < i ∧ j=k-1 then
        (heap (determinant (k-1))*heap (nu i k)+heap (nu k (k-1))*heap (nu i (k-1)))/heap (determinant k)
      else if k < i ∧ j=k then
        (heap (determinant (k+1))*heap (nu i (k-1))-heap (nu k (k-1))*heap (nu i k))/heap (determinant k)
      else heap (nu i j) := by
  rw [state_nonDeterminant heap n k (nu i j) (by simp [nu]),
    tails_nu _ n k i j positive inside small column]
  by_cases above : k < i
  · rw [beforeTails_previousResult heap n k i positive (by omega) above,
      beforeTails_currentResult heap n k i positive (by omega) above,
      beforeTails_nu_above heap n k i j positive (by omega) column above]
    simp only [above,row,show i≠k-1 by omega,show i≠k by omega,true_and,false_and,ite_false]
  · rw [beforeTails_nu heap n k i j positive (by omega) column]
    simp only [above,false_and,ite_false,and_comm]

end HermiteSVP.Lll.CellSwap64
