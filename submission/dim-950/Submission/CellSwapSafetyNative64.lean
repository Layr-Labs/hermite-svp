import Submission.CellSwapSafety64
import Submission.CellPhaseSafetyComplete64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellSwapSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64 LLLBounds
open CellSafety64 (Digits)

theorem native_bounds {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (after : TargetBounds.Boundary (nativeState.swapStep k.val)) : Bounds values n k.val := by
  have nextView := CellSwap64.native values nativeState k positive small view
  have dOld (i : Nat) (hi : i ≤ n) : Digits (values (determinant i)) 35137 := by
    have eq := view.determinant ⟨i,by omega⟩
    change values (determinant i)=D nativeState ⟨i,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_determinant boundary small ⟨i,by omega⟩).mono (by decide)⟩
  have nuNew (i l : Nat) (hi : i < n) (hl : l < i) : Digits (state values n k.val (nu i l)) 35137 := by
    have eq := nextView.coefficient ⟨i,hi⟩ ⟨l,by omega⟩ hl
    change state values n k.val (nu i l)=Nu (nativeState.swapStep k.val) ⟨i,hi⟩ ⟨l,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coefficient after small ⟨i,hi⟩ ⟨l,by omega⟩ hl).mono (by decide)⟩
  constructor
  · exact dOld
  · have eq := view.determinant k.castSucc
    change values (determinant k.val)=D nativeState k.castSucc at eq
    rw [eq];exact (boundary.determinant k.castSucc).1
  · intro i hi l hl
    have eq := view.basis ⟨i,hi⟩ ⟨l,hl⟩
    change values (basis i l)=B nativeState ⟨i,hi⟩ ⟨l,hl⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coordinate boundary ⟨i,hi⟩ ⟨l,hl⟩).mono (by decide)⟩
  · intro i hi l hl
    have eq := view.coefficient ⟨i,hi⟩ ⟨l,by omega⟩ hl
    change values (nu i l)=Nu nativeState ⟨i,hi⟩ ⟨l,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coefficient boundary small ⟨i,hi⟩ ⟨l,by omega⟩ hl).mono (by decide)⟩
  · have eq := nextView.determinant k.castSucc
    change state values n k.val (determinant k.val)=D (nativeState.swapStep k.val) k.castSucc at eq
    rw [state_determinant,ite_eq_left rfl] at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_determinant after small k.castSucc).mono (by decide)⟩
  · intro i above hi
    have bounds := nuNew i (k.val-1) hi (by omega)
    have entry := state_nu values n k.val i (k.val-1) positive k.isLt small hi (by have := k.isLt;omega)
    simp only [show i≠k.val-1 by omega,show i≠k.val by omega,above,false_and,true_and,ite_false,ite_true] at entry
    rw [entry] at bounds
    rw [beforeTails_previousResult values n k.val i positive (by have := k.isLt;omega) above]
    exact bounds
  · intro i above hi
    have bounds := nuNew i k.val hi above
    have entry := state_nu values n k.val i k.val positive k.isLt small hi (by have := k.isLt;omega)
    simp only [show i≠k.val-1 by omega,show i≠k.val by omega,show k.val≠k.val-1 by omega,above,false_and,true_and,ite_false,ite_true] at entry
    rw [entry] at bounds
    rw [beforeTails_currentResult values n k.val i positive (by have := k.isLt;omega) above]
    exact bounds

theorem swap_safe {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (failed : 100*(D nativeState k.succ * D nativeState (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu nativeState k (Hex.GramSchmidt.prevRow k positive)^2) < 99*(D nativeState k.castSucc)^2) :
    AllSafe (plan n k.val) values :=
  plan_safe values n k.val positive k.isLt small
    (native_bounds values nativeState k positive small view boundary (boundary.swap k positive failed))

end HermiteSVP.Lll.CellSwapSafety64
