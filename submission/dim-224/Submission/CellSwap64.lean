import Submission.CellSwap64Values

/-! The generated physical swap call schedule implements the native adjacent
LLL swap on every live basis, coefficient, and determinant cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

theorem projection (heap : Heap) (n k : Nat) (positive : 0<k) (inside : k<n) (small : n≤1024)
    (nonnegative : 0≤heap (determinant k)) (cell : Initializer64.Cell)
    (relevant : Controller64.Relevant n cell) :
    project (state heap n k) cell=Controller64.swappedHeap (project heap) k cell := by
  have division (a : Int) : a.fdiv (heap ⟨.determinant,k⟩)=a / heap ⟨.determinant,k⟩ :=
    Int.fdiv_eq_ediv_of_nonneg a nonnegative
  cases cell with
  | basis i j =>
    exact state_basis heap n k i j positive small relevant.2
  | nu i j =>
    change i<n ∧ j < i at relevant
    have value := state_nu heap n k i j positive inside small relevant.1 (by omega)
    simpa only [project,Initializer64.Cell.toLayout,Controller64.swappedHeap,
      basis,nu,determinant,division] using value
  | determinant i =>
    have value := state_determinant heap n k i
    simpa only [project,Initializer64.Cell.toLayout,Controller64.swappedHeap,newDeterminant,Controller64.newDet,
      determinant,nu,division,mul_comm] using value
  | gram i j | wide i => contradiction

theorem native {n : Nat} (heap : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0<k.val) (small : n≤1024) (view : Controller64.NativeView (project heap) nativeState) :
    Controller64.NativeView (project (state heap n k.val)) (nativeState.swapStep k.val) := by
  have nonnegative : 0≤heap (determinant k.val) := by
    have value := view.determinant ⟨k.val,by omega⟩
    change heap (determinant k.val)=_ at value
    rw [value]
    exact Int.natCast_nonneg _
  have semantic := view.swappedHeap_view _ _ k positive
  exact semantic.transfer _ _ _ (projection heap n k.val positive k.isLt small nonnegative)

end HermiteSVP.Lll.CellSwap64
