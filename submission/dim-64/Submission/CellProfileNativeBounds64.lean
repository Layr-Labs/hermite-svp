import Submission.CellProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.CellProfileNativeBounds64
open LLLBounds
open CellSafety64 (Digits)

theorem digits_bound (value : Int) (bits : Nat) (positive : 0 < bits) (bound : |value| < 2^bits) :
    Digits value (TargetBudget.digits bits) :=
  Initializer64Safety.digits_of_bits value bits _ (by unfold TargetBudget.digits;omega)
    (TargetBudget.bits_le_digits bits) bound

theorem determinant {n m : Nat} {state : NativeState n m} (boundary : TargetBounds.Boundary state)
    (i : Fin (n+1)) : Digits (D state i) (TargetBudget.determinantDigits i.val) := by
  have bound := boundary.determinant i
  apply digits_bound _ _ (by omega)
  rw [abs_of_pos bound.1]
  exact bound.2.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

theorem coefficient {n m : Nat} {state : NativeState n m} (boundary : TargetBounds.Boundary state)
    (i j : Fin n) (below : j.val < i.val) : Digits (Nu state i j) (TargetBudget.coefficientDigits j.val) :=
  digits_bound _ _ (by omega) (boundary.coefficient i j below)

theorem coordinate {n m : Nat} {state : NativeState n m} (boundary : TargetBounds.Boundary state)
    (i : Fin n) (l : Fin m) : Digits (B state i l) 2 :=
  Initializer64Safety.digits_of_bits _ 38 2 (by decide) (by decide) (boundary.coordinate i l)

theorem quotient {n m steps : Nat} {state : NativeState n m} {k : Fin n} (count : steps ≤ 63)
    (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) state)
    (j : Fin n) (below : j.val < k.val) : Digits (Q state j k) TargetBudget.quotientDigits :=
  digits_bound _ 2307 (by decide) (phase.quotient_bound count j below)

theorem other_coefficient {n m steps : Nat} {state : NativeState n m} {k : Fin n}
    (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) state)
    (i j : Fin n) (other : i≠k) (below : j.val < i.val) :
    Digits (Nu state i j) (TargetBudget.coefficientDigits j.val) :=
  digits_bound _ _ (by omega) (phase.otherCoefficients i other j below)

theorem phase_determinant {n m steps : Nat} {state : NativeState n m} {k : Fin n}
    (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) state)
    (gram : TargetBounds.GramGrowth n (dAt state)) (i : Fin (n+1)) :
    Digits (D state i) (TargetBudget.determinantDigits i.val) := by
  apply digits_bound _ _ (by omega)
  rw [abs_of_pos (phase.positive i)]
  have bound := gram.power i.val (by omega)
  have bound : D state i≤(2:Int)^(70*i.val) := by
    simpa only [dAt,show i.val<n+1 from i.isLt,dite_eq_left,TargetBounds.A,←pow_mul] using bound
  exact bound.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

end HermiteSVP.Lll.CellProfileNativeBounds64
