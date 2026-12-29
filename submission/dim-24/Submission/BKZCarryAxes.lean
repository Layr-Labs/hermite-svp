import Submission.BKZDepPotentialAll
import Submission.LLLMathGen3
namespace HermiteSVP.Gen
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

/-- All recorded GSO axes from already processed higher ranks remain
bounded when the driver works on a smaller rank. The first GSO square
may decrease; the exterior GSO squares are unchanged by exact exterior
prefix-volume equality. -/
theorem bkz_carry_axis {k l t : Nat} {B E : Fin k → Fin k → Int}
    (ht : t<k) (hlt : l≤t) (hk : 0<k)
    (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hfirst : bD (gramMat E) 1 ≤ bD (gramMat B) 1)
    (hvol : ∀ j, l≤j → j≤k → bD (gramMat E) j = bD (gramMat B) j) :
    Real.sqrt ((gsSqQ E 0 (by omega):ℝ)/(gsSqQ E t ht:ℝ)) ≤
      Real.sqrt ((gsSqQ B 0 (by omega):ℝ)/(gsSqQ B t ht:ℝ)) := by
  have hEq : gsSqQ E t ht = gsSqQ B t ht := by
    rw [gsSqQ_eq_bD_div E he, gsSqQ_eq_bD_div B hd,
      hvol t hlt (by omega),hvol (t+1) (by omega) (by omega)]
  have hF (X : Fin k → Fin k → Int) : (bD (gramMat X) 1 : ℚ) = gsSqQ X 0 (by omega) := by
    rw [dep_bD_eq_prod_gsSqQ_all X (show 1≤k by omega)]
    simp
  have hfirstQ : gsSqQ E 0 (by omega) ≤ gsSqQ B 0 (by omega) := by
    rw [← hF E,← hF B]
    exact_mod_cast hfirst
  apply Real.sqrt_le_sqrt
  rw [hEq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hfirstQ)
    (by exact_mod_cast (bStar_props B hd t ht).2.1.le)

#print axioms bkz_carry_axis
end HermiteSVP.Gen
