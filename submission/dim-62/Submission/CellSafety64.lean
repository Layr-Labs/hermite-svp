import Submission.CellPlan64
import Submission.TargetOperandBounds

/-! Semantic safety for one concrete integer-cell call. The representation
adapter derives actual used lengths from canonical cells realizing these values. -/
set_option autoImplicit false
namespace HermiteSVP.Lll.CellSafety64
open CellLayout64 CellHeap64 CellPlan64

def Digits (value : Int) (width : Nat) : Prop :=
  0 < width ∧ TargetOperandBounds.Fits value (32*width)

def Fits (call : Call) (values : Heap) : Prop := match call with
  | .small _ value => value ≤ 3
  | .copy target source => source.placed ∧ Digits (values source) target.kind.capacity
  | .mul target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n,Digits (values left) m ∧ Digits (values right) n ∧ m+n ≤ target.kind.capacity
  | .add target left right | .sub target left right =>
      left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n,Digits (values left) m ∧ Digits (values right) n ∧ max m n+1 ≤ target.kind.capacity
  | .floor target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      Digits (values left) target.kind.capacity ∧ 0 < values right
  | .abs _ => True

structure CallSafe (call : Call) (values : Heap) : Prop where
  targetPlaced : call.target.placed
  fits : Fits call values

end HermiteSVP.Lll.CellSafety64
