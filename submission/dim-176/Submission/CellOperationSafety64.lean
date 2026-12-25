import Submission.CellInitializerSafety64
import Submission.CellReduction64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellOperationSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64
open CellSafety64 (Digits)

theorem digits_add {a b : Int} {m n : Nat} (ha : Digits a m) (hb : Digits b n) :
    Digits (a+b) (max m n+1) := by
  have left := ha.2.mono (Nat.mul_le_mul_left 32 (Nat.le_max_left m n))
  have right := hb.2.mono (Nat.mul_le_mul_left 32 (Nat.le_max_right m n))
  have sum : TargetOperandBounds.Fits (a+b) (32*max m n+1) := by
    simpa only [Nat.max_self] using left.add right
  exact ⟨by omega,sum.mono (by omega)⟩

theorem digits_sub {a b : Int} {m n : Nat} (ha : Digits a m) (hb : Digits b n) :
    Digits (a-b) (max m n+1) := by
  simpa only [sub_eq_add_neg] using digits_add ha (show Digits (-b) n from ⟨hb.1,hb.2.neg⟩)

theorem digits_mul {a b : Int} {m n : Nat} (ha : Digits a m) (hb : Digits b n) :
    Digits (a*b) (m+n) := Initializer64Safety.digits_product ha hb

theorem digits_abs {a : Int} {m : Nat} (ha : Digits a m) : Digits |a| m := ⟨ha.1,ha.2.abs⟩

theorem not_wide (cell : Cell) (kind : cell.kind≠.wide) (i : Nat) : cell≠wide i := by
  intro same
  exact kind (congrArg Cell.kind same)

/-- Shared three-call update, used for basis coordinates, proper coefficients
and the current pivot. Its final destination-width bound is supplied by the
native column invariant; every intermediate source length is explicit. -/
theorem update_step_safe (values : Heap) (target source : Cell) (m n : Nat)
    (targetPlaced : target.placed) (sourcePlaced : source.placed)
    (targetKind : target.kind≠.wide) (sourceKind : source.kind≠.wide)
    (smallSource : m ≤ 35137) (smallTarget : n ≤ 52737)
    (q : Digits (values quotient) 17601) (a : Digits (values source) m) (b : Digits (values target) n)
    (result : Digits (values target-values quotient*values source) target.kind.capacity) :
    AllSafe [.mul (wide 0) quotient source,.sub (wide 1) target (wide 0),.copy target (wide 1)] values := by
  let first : Call := .mul (wide 0) quotient source
  let second : Call := .sub (wide 1) target (wide 0)
  have firstTarget : executeCall values first target=values target :=
    executeCall_frame values first target (not_wide target targetKind 0)
  have firstValue : executeCall values first (wide 0)=values quotient*values source := executeCall_target values first
  have prod := digits_mul q a
  have after : Digits (executeCall (executeCall values first) second (wide 1)) target.kind.capacity := by
    have secondValue : executeCall (executeCall values first) second (wide 1)=
        executeCall values first target-executeCall values first (wide 0) := executeCall_target _ second
    rw [secondValue]
    rw [firstTarget,firstValue]
    exact result
  change CellSafety64.CallSafe first values ∧ CellSafety64.CallSafe second (executeCall values first) ∧
    CellSafety64.CallSafe (.copy target (wide 1)) (executeCall (executeCall values first) second) ∧ True
  have w0 : (wide 0).placed := by change 0 < 4;decide
  have w1 : (wide 1).placed := by change 1 < 4;decide
  have qp : quotient.placed := by change 0 < 1;decide
  refine ⟨⟨w0,?_⟩,⟨w1,?_⟩,⟨targetPlaced,w1,after⟩,True.intro⟩
  · exact ⟨qp,sourcePlaced,by decide,(not_wide source sourceKind 0).symm,
      17601,m,q,a,by change 17601+m ≤ 18022400;omega⟩
  · refine ⟨targetPlaced,w0,(not_wide target targetKind 1).symm,by decide,n,17601+m,?_,?_,?_⟩
    · rw [firstTarget];exact b
    · rw [firstValue];exact prod
    · change max n (17601+m)+1 ≤ 18022400
      omega

end HermiteSVP.Lll.CellOperationSafety64
