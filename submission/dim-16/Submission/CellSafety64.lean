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

theorem Digits.mono {value : Int} {m n : Nat} (h : Digits value m) (bound : m ≤ n) : Digits value n :=
  ⟨Nat.lt_of_lt_of_le h.1 bound, h.2.mono (Nat.mul_le_mul_left 32 bound)⟩

def effCap : Kind → Nat
  | .basis => 1
  | .nu | .determinant | .saved => 23
  | .gram => 3
  | .activeBasis => 13
  | .activeNu => 34
  | .wide => 49
  | .quotient => 12
  | .constant => 1

theorem effCap_le (k : Kind) : effCap k ≤ k.capacity := by
  cases k <;> decide

def FitsEff (call : Call) (values : Heap) : Prop := match call with
  | .small _ value => value ≤ 3
  | .copy target source => source.placed ∧ Digits (values source) (min (effCap source.kind) target.kind.capacity)
  | .mul target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n, Digits (values left) m ∧ Digits (values right) n ∧
        m ≤ effCap left.kind ∧ n ≤ effCap right.kind ∧ m+n ≤ target.kind.capacity
  | .add target left right | .sub target left right =>
      left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n, Digits (values left) m ∧ Digits (values right) n ∧
        m ≤ effCap left.kind ∧ n ≤ effCap right.kind ∧ max m n+1 ≤ target.kind.capacity
  | .floor target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      Digits (values left) (min (effCap left.kind) target.kind.capacity) ∧
      Digits (values right) (effCap right.kind) ∧ 0 < values right
  | .abs _ => True

structure CallSafeEff (call : Call) (values : Heap) : Prop where
  targetPlaced : call.target.placed
  fits : FitsEff call values

theorem CallSafeEff.toCallSafe {call : Call} {values : Heap} (h : CallSafeEff call values) :
    CallSafe call values := by
  refine ⟨h.targetPlaced, ?_⟩
  cases call with
  | small _ _ | abs _ => exact h.fits
  | copy target source =>
    exact ⟨h.fits.1, h.fits.2.mono (Nat.min_le_right _ _)⟩
  | mul target left right =>
    obtain ⟨lp, rp, al, ar, m, n, dm, dn, _, _, room⟩ := h.fits
    exact ⟨lp, rp, al, ar, m, n, dm, dn, room⟩
  | add target left right | sub target left right =>
    obtain ⟨lp, rp, al, ar, m, n, dm, dn, _, _, room⟩ := h.fits
    exact ⟨lp, rp, al, ar, m, n, dm, dn, room⟩
  | floor target left right =>
    obtain ⟨lp, rp, al, ar, dl, _, pos⟩ := h.fits
    exact ⟨lp, rp, al, ar, dl.mono (Nat.min_le_right _ _), pos⟩

end HermiteSVP.Lll.CellSafety64
