import Submission.CellSafety64
import Submission.Initializer64Prefix
import Submission.TargetSchurBounds

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.Initializer64Safety
open Initializer64
open CellSafety64 (Digits)

def capacity (cell : Cell) : Nat := cell.toLayout.kind.capacity

def NumericSafe (call : Call) (heap : Heap) : Prop := match call with
  | .zero _ | .one _ => True
  | .copy target source => Digits (heap source) (capacity target)
  | .mul target left right => ∃m n,Digits (heap left) m ∧ Digits (heap right) n ∧ m+n ≤ capacity target
  | .add target left right | .sub target left right =>
      ∃m n,Digits (heap left) m ∧ Digits (heap right) n ∧ max m n+1 ≤ capacity target
  | .floor target numerator denominator => Digits (heap numerator) (capacity target) ∧ 0 < heap denominator

def SafeCalls : List Call → Heap → Prop
  | [],_ => True
  | call::calls,heap => NumericSafe call heap ∧ SafeCalls calls (executeCall heap call)

theorem safe_append (left right : List Call) (heap : Heap) :
    SafeCalls (left++right) heap ↔ SafeCalls left heap ∧ SafeCalls right (executeCalls left heap) := by
  induction left generalizing heap with
  | nil => simp [SafeCalls,executeCalls]
  | cons call calls ih =>
    simp only [List.cons_append,SafeCalls,ih,executeCalls,List.foldl_cons,and_assoc]

theorem safe_prefix (calls before after : List Call) (call : Call) (heap : Heap)
    (safe : SafeCalls calls heap) (split : before++call::after=calls) : NumericSafe call (executeCalls before heap) := by
  rw [← split,safe_append] at safe
  exact safe.2.1

theorem safe_flatMap {α : Type} (items : List α) (body : α → List Call) (invariant : Heap → Prop)
    (step : ∀item∈items,∀heap,invariant heap → SafeCalls (body item) heap ∧ invariant (executeCalls (body item) heap))
    (heap : Heap) (initial : invariant heap) : SafeCalls (items.flatMap body) heap ∧ invariant (executeCalls (items.flatMap body) heap) := by
  induction items generalizing heap with
  | nil => exact ⟨True.intro,initial⟩
  | cons item items ih =>
    have one := step item (by simp) heap initial
    have rest := ih (by intro item hi;exact step item (by simp [hi])) _ one.2
    refine ⟨(safe_append _ _ _).mpr ⟨one.1,rest.1⟩,?_⟩
    simpa only [List.flatMap_cons,executeCalls_append] using rest.2

theorem digits_of_bits (value : Int) (bits width : Nat) (positive : 0 < width)
    (room : bits ≤ 32*width) (bound : |value| < 2^bits) : Digits value width :=
  ⟨positive,(show TargetOperandBounds.Fits value bits by simpa only [TargetOperandBounds.Fits] using bound).mono room⟩

theorem digits_mono {value : Int} {small big : Nat} (digits : Digits value small) (bound : small ≤ big) :
    Digits value big := ⟨lt_of_lt_of_le digits.1 bound,digits.2.mono (Nat.mul_le_mul_left 32 bound)⟩

theorem numeric_lift (call : Call) (physical : CellHeap64.Heap)
    (safe : NumericSafe call (CellPlan64.project physical)) (allocated : call.allocated)
    (apart : ∀source∈call.sources,call.target≠source) :
    CellSafety64.CallSafe (CellPlan64.liftCall call) physical := by
  have targetPlaced := call.target.toLayout_placed allocated.1
  have sourcePlaced (source : Cell) (member : source∈call.sources) :=
    source.toLayout_placed (allocated.2 source member)
  have different (source : Cell) (member : source∈call.sources) : call.target.toLayout≠source.toLayout := by
    intro same
    exact apart source member (Cell.toLayout_injective call.target source allocated.1 (allocated.2 source member) same)
  refine ⟨?_,?_⟩
  · simpa only [CellPlan64.lift_target] using targetPlaced
  · cases call with
    | zero d => exact (by decide : (0:Nat) ≤ 3)
    | one d => exact (by decide : (1:Nat) ≤ 3)
    | copy d a => exact ⟨sourcePlaced a (by simp [Call.sources]),safe⟩
    | mul d a b | add d a b | sub d a b =>
      exact ⟨sourcePlaced a (by simp [Call.sources]),sourcePlaced b (by simp [Call.sources]),
        different a (by simp [Call.sources]),different b (by simp [Call.sources]),safe⟩
    | floor d a b =>
      exact ⟨sourcePlaced a (by simp [Call.sources]),sourcePlaced b (by simp [Call.sources]),
        different a (by simp [Call.sources]),different b (by simp [Call.sources]),safe⟩

end HermiteSVP.Lll.Initializer64Safety
