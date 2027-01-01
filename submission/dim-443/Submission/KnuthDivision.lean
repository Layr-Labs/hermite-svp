import Submission.LimbDivide

/-! Integer quotient-estimate and bounded-correction lemmas for the compact
base-2^32 backend. These do not assert a complete machine implementation. -/
set_option autoImplicit false
namespace HermiteSVP.Lll.KnuthDivision

theorem quotient_le_truncated (u v scale : Nat) (scalePos : 0 < scale)
    (leadingPos : 0 < v/scale) : u/v ≤ (u/scale)/(v/scale) := by
  apply (Nat.le_div_iff_mul_le leadingPos).mpr
  apply (Nat.le_div_iff_mul_le scalePos).mpr
  calc
    u/v*(v/scale)*scale = u/v*((v/scale)*scale) := by ring
    _ ≤ u/v*v := Nat.mul_le_mul_left _ (Nat.div_mul_le_self v scale)
    _ ≤ u := Nat.div_mul_le_self u v

theorem truncated_quotient_error (u v scale error : Nat)
    (divisorPos : 0 < v) (scalePos : 0 < scale) (leadingPos : 0 < v/scale)
    (room : u/v+1 ≤ error*(v/scale)) : (u/scale)/(v/scale) ≤ u/v+error := by
  have sourceBound : u < (u/v+1)*v :=
    (Nat.div_lt_iff_lt_mul divisorPos).mp (Nat.lt_succ_self (u/v))
  have divisorBound : v < (v/scale+1)*scale :=
    (Nat.div_lt_iff_lt_mul scalePos).mp (Nat.lt_succ_self (v/scale))
  have upper : u < ((u/v+1)*(v/scale+1))*scale := by
    calc
      u < (u/v+1)*v := sourceBound
      _ < (u/v+1)*((v/scale+1)*scale) :=
        Nat.mul_lt_mul_of_pos_left divisorBound (Nat.succ_pos (u/v))
      _ = _ := by ring
  have leadingBound : u/scale < (u/v+1)*(v/scale+1) :=
    (Nat.div_lt_iff_lt_mul scalePos).mpr upper
  have fit : (u/v+1)*(v/scale+1) ≤ (u/v+error+1)*(v/scale) := by nlinarith
  have bounded : (u/scale)/(v/scale) < u/v+error+1 :=
    (Nat.div_lt_iff_lt_mul leadingPos).mpr (leadingBound.trans_le fit)
  omega

def correct (highU highV estimate : Nat) : Nat :=
  if highU < estimate*highV then estimate-1 else estimate

theorem correct_preserves_lower (highU highV lower estimate : Nat)
    (lowerFits : lower*highV ≤ highU) (lowerBound : lower ≤ estimate) :
    lower ≤ correct highU highV estimate := by
  unfold correct
  split
  · rename_i tooLarge
    have different : lower≠estimate := by intro h;subst estimate;omega
    omega
  · exact lowerBound

theorem correct_le (highU highV estimate : Nat) : correct highU highV estimate ≤ estimate := by
  unfold correct
  split <;> omega

theorem correct_two (highU highV lower estimate : Nat)
    (lowerFits : lower*highV ≤ highU)
    (range : lower ≤ estimate ∧ estimate ≤ lower+2) :
    let corrected := correct highU highV (correct highU highV estimate)
    lower ≤ corrected ∧ corrected ≤ estimate ∧ corrected*highV ≤ highU := by
  dsimp only
  have lower1 := correct_preserves_lower highU highV lower estimate lowerFits range.1
  have lower2 := correct_preserves_lower highU highV lower (correct highU highV estimate) lowerFits lower1
  refine ⟨lower2,(correct_le highU highV _).trans (correct_le highU highV _),?_⟩
  by_cases first : highU < estimate*highV
  · have larger : lower < estimate := by
      by_contra h
      have prod := Nat.mul_le_mul_right highV (Nat.le_of_not_gt h)
      omega
    by_cases second : highU < (estimate-1)*highV
    · have larger1 : lower < estimate-1 := by
        by_contra h
        have prod := Nat.mul_le_mul_right highV (Nat.le_of_not_gt h)
        omega
      have equal : estimate-1-1=lower := by omega
      simp only [correct,first,ite_true,second,equal]
      exact lowerFits
    · simpa only [correct,first,ite_true,second,ite_false] using Nat.le_of_not_gt second
  · simpa only [correct,first,ite_false] using Nat.le_of_not_gt first

theorem corrected_estimate_range (u v scale estimate : Nat)
    (divisorPos : 0 < v) (scalePos : 0 < scale) (leadingPos : 0 < v/scale)
    (prefixWide : u/v+1 ≤ v/scale)
    (estimateRange : u/v ≤ estimate ∧ estimate ≤ u/v+2) :
    let q := correct (u/scale) (v/scale) (correct (u/scale) (v/scale) estimate)
    u/v ≤ q ∧ q ≤ u/v+1 := by
  have lowerTrunc := quotient_le_truncated u v scale scalePos leadingPos
  have lowerFits := (Nat.le_div_iff_mul_le leadingPos).mp lowerTrunc
  have checked := correct_two (u/scale) (v/scale) (u/v) estimate lowerFits estimateRange
  dsimp only at checked ⊢
  refine ⟨checked.1,?_⟩
  have belowTrunc := (Nat.le_div_iff_mul_le leadingPos).mpr checked.2.2
  have truncBound := truncated_quotient_error u v scale 1 divisorPos scalePos leadingPos
    (by simpa using prefixWide)
  exact belowTrunc.trans truncBound

theorem single_addback_quotient (u v estimate : Nat) (divisorPos : 0 < v)
    (estimateRange : u/v ≤ estimate ∧ estimate ≤ u/v+1) :
    (if u < estimate*v then estimate-1 else estimate)=u/v := by
  have lower := Nat.div_mul_le_self u v
  have upper : u < (u/v+1)*v :=
    (Nat.div_lt_iff_lt_mul divisorPos).mp (Nat.lt_succ_self (u/v))
  rcases (show estimate=u/v ∨ estimate=u/v+1 by omega) with h|h
  · subst estimate
    rw [if_neg (Nat.not_lt.mpr lower)]
  · subst estimate
    rw [if_pos upper]
    exact Nat.add_sub_cancel (u/v) 1

end HermiteSVP.Lll.KnuthDivision

#print axioms HermiteSVP.Lll.KnuthDivision.truncated_quotient_error
#print axioms HermiteSVP.Lll.KnuthDivision.corrected_estimate_range
#print axioms HermiteSVP.Lll.KnuthDivision.single_addback_quotient
