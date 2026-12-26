import Submission.W6.W8Poly180
import Submission.W6.W8Top164_b0
import Submission.W6.W8Top164_b1
import Submission.W6.W8Top164_b2
import Submission.W6.W8Top164_b3
import Submission.W6.W8Top164_b4
import Submission.W6.W8Top164_b5
import Submission.W6.W8Top164_b6

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W8.W8Top164

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180

theorem w8_top_s164 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 164 125 39 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 164 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 164, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (2569039872 : ℝ) / (D24 : ℝ) :=
  log_bound_of_w8_top34_180_bin hyp hlgsHi (by decide +kernel) (by decide +kernel) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) HermiteSVP.W8.W8Top164_b0.s164_b0_valid HermiteSVP.W8.W8Top164_b1.s164_b1_valid) HermiteSVP.W8.W8Top164_b2.s164_b2_valid) HermiteSVP.W8.W8Top164_b3.s164_b3_valid) HermiteSVP.W8.W8Top164_b4.s164_b4_valid) HermiteSVP.W8.W8Top164_b5.s164_b5_valid) HermiteSVP.W8.W8Top164_b6.s164_b6_valid)

end HermiteSVP.W8.W8Top164
