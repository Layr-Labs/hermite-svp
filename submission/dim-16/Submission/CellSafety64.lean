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

/-- Tight semantic limb-width ceilings for the `n ≤ 16` LLL main loop (keeping
the physical `dim-256` cell layout untouched). -/
def effCap : Kind → Nat
  | .basis => 3
  | .nu | .determinant | .saved => 85
  | .gram => 6
  | .activeBasis => 43
  | .activeNu => 125
  | .wide => 174
  | .quotient => 41
  | .constant => 1

theorem effCap_le (k : Kind) : effCap k ≤ k.capacity := by cases k <;> decide

theorem Digits.mono {v : Int} {w u : Nat} (h : Digits v w) (bound : w ≤ u) : Digits v u :=
  ⟨Nat.lt_of_lt_of_le h.1 bound, h.2.mono (Nat.mul_le_mul_left 32 bound)⟩

def FitsEff (call : Call) (values : Heap) : Prop := match call with
  | .small _ value => value ≤ 3
  | .copy target source => source.placed ∧ Digits (values source) (min (effCap source.kind) (effCap target.kind))
  | .mul target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n,Digits (values left) m ∧ Digits (values right) n ∧
        m ≤ effCap left.kind ∧ n ≤ effCap right.kind ∧ m+n ≤ effCap target.kind
  | .add target left right | .sub target left right =>
      left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      ∃m n,Digits (values left) m ∧ Digits (values right) n ∧
        m ≤ effCap left.kind ∧ n ≤ effCap right.kind ∧ max m n+1 ≤ effCap target.kind
  | .floor target left right => left.placed ∧ right.placed ∧ target≠left ∧ target≠right ∧
      Digits (values left) (min (effCap left.kind) (effCap target.kind)) ∧
      Digits (values right) (effCap right.kind) ∧ 0 < values right
  | .abs _ => True

theorem FitsEff.toFits {call : Call} {values : Heap} (h : FitsEff call values) : Fits call values := by
  cases call with
  | small _ _ | abs _ => exact h
  | copy target source =>
    exact ⟨h.1, h.2.mono ((Nat.min_le_right _ _).trans (effCap_le target.kind))⟩
  | mul target left right =>
    obtain ⟨lp, rp, h1, h2, m, n, dm, dn, _, _, hmn⟩ := h
    exact ⟨lp, rp, h1, h2, m, n, dm, dn, hmn.trans (effCap_le target.kind)⟩
  | add target left right | sub target left right =>
    obtain ⟨lp, rp, h1, h2, m, n, dm, dn, _, _, hmn⟩ := h
    exact ⟨lp, rp, h1, h2, m, n, dm, dn, hmn.trans (effCap_le target.kind)⟩
  | floor target left right =>
    obtain ⟨lp, rp, h1, h2, dl, _, hr⟩ := h
    exact ⟨lp, rp, h1, h2, dl.mono ((Nat.min_le_right _ _).trans (effCap_le target.kind)), hr⟩

structure CallSafeEff (call : Call) (values : Heap) : Prop where
  targetPlaced : call.target.placed
  fits : FitsEff call values

theorem CallSafeEff.toCallSafe {call : Call} {values : Heap} (h : CallSafeEff call values) :
    CallSafe call values := ⟨h.targetPlaced, h.fits.toFits⟩

end HermiteSVP.Lll.CellSafety64
