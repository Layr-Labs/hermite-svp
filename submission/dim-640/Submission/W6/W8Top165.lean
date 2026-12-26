import Submission.W6.W8Poly180
import Submission.W6.W8Top165_b0
import Submission.W6.W8Top165_b1
import Submission.W6.W8Top165_b2
import Submission.W6.W8Top165_b3
import Submission.W6.W8Top165_b4
import Submission.W6.W8Top165_b5
import Submission.W6.W8Top165_b6

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W8.W8Top165

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180

theorem w8_top_s165 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 165 125 40 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 165 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 165, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (2600093696 : ℝ) / (D24 : ℝ) :=
  log_bound_of_w8_top34_180_bin hyp hlgsHi (by decide +kernel) (by decide +kernel) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) HermiteSVP.W8.W8Top165_b0.s165_b0_valid HermiteSVP.W8.W8Top165_b1.s165_b1_valid) HermiteSVP.W8.W8Top165_b2.s165_b2_valid) HermiteSVP.W8.W8Top165_b3.s165_b3_valid) HermiteSVP.W8.W8Top165_b4.s165_b4_valid) HermiteSVP.W8.W8Top165_b5.s165_b5_valid) HermiteSVP.W8.W8Top165_b6.s165_b6_valid)

end HermiteSVP.W8.W8Top165
