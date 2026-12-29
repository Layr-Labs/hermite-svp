import Submission.BKZRectBridge
import Submission.BKZRectCholCert
namespace HermiteSVP.Gen
open scoped BigOperators
open HermiteSVP.FP
set_option maxHeartbeats 0

/-- After entry initialization the exact first pivot induces the
dependent prefix invariant without assuming the remaining rows are independent. -/
theorem dep_first_pivot {k : Nat} (p : FPParams)
    (B : Fin (k+1) → Fin k → Int) (hk : k+1 ≤ FP_N)
    (hrow : ∃ c : Fin k, B ⟨0, by omega⟩ c ≠ 0) :
    DepCholeskyInv (padRows B) (fun _ _ => 0)
      (fun _ => rectGramMat B ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int)^FP_P)
      1 FP_P p.alpha := by
  have hgs : gsSqQ (padRows B) 0 (by omega) =
      (rectGramMat B ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
    rw [rectGram_eq_pad B]
    have hb : bStar (padRows B) 0 (by omega) = fun c => ((padRows B) ⟨0, by omega⟩ c : ℚ) := by
      funext c
      rw [bStar]
      simp
    rw [gsSqQ,hb]
    simp only [gsDot,gramMat,Matrix.of_apply,Int.cast_sum,Int.cast_mul]
  have hnorm : 1 ≤ rowSqQ (padRows B) 0 (by omega) := by
    obtain ⟨c,hc⟩ := hrow
    apply rowSqQ_one_le_of_nonzero_coordinate (padRows B) 0 (by omega) c.castSucc
    simpa [padRows,c.isLt] using hc
  have hgg : 1 ≤ gsSqQ (padRows B) 0 (by omega) := by
    rw [hgs, rectGram_eq_pad B]
    rw [rowSqQ_eq_sum] at hnorm
    simpa only [gramMat,Matrix.of_apply,Int.cast_sum,Int.cast_mul,pow_two] using hnorm
  refine { hi := by omega
           hpos := ?_
           hlo := ?_
           halpha_ge := p.halpha_ge
           halpha_le := p.halpha_le
           hP_big := p.hP_big_k hk
           hmu := fun _ _ ha hb => by omega
           hlov := fun _ ha => by omega
           hD_err := ?_
           hMU_err := fun _ _ ha hb => by omega }
  · intro a ha
    have : a = 0 := by omega
    subst a
    linarith
  · intro a ha
    have : a = 0 := by omega
    subst a
    simpa using hgg
  · intro a ha
    have : a = 0 := by omega
    subst a
    push_cast
    rw [← hgs, mul_div_cancel_right₀ _ (by positivity), sub_self, abs_zero]
    exact mul_nonneg (by positivity) (by linarith)

#print axioms dep_first_pivot
end HermiteSVP.Gen
