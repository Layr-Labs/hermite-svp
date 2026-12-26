import Submission.W6.W8Poly180
import Submission.W6.W8Top163_b0
import Submission.W6.W8Top163_b1
import Submission.W6.W8Top163_b2
import Submission.W6.W8Top163_b3
import Submission.W6.W8Top163_b4
import Submission.W6.W8Top163_b5

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W8.W8Top163

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180

theorem w8_top_s163 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 163 125 38 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 163 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 163, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (2569949184 : ℝ) / (D24 : ℝ) :=
  log_bound_of_w8_top34_180_bin hyp hlgsHi (by decide +kernel) (by decide +kernel) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) HermiteSVP.W8.W8Top163_b0.s163_b0_valid HermiteSVP.W8.W8Top163_b1.s163_b1_valid) HermiteSVP.W8.W8Top163_b2.s163_b2_valid) HermiteSVP.W8.W8Top163_b3.s163_b3_valid) HermiteSVP.W8.W8Top163_b4.s163_b4_valid) HermiteSVP.W8.W8Top163_b5.s163_b5_valid)

end HermiteSVP.W8.W8Top163
