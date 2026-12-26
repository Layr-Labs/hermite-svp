import Submission.W6.W8Poly180
import Submission.W6.W8Top162_b0
import Submission.W6.W8Top162_b1
import Submission.W6.W8Top162_b2
import Submission.W6.W8Top162_b3
import Submission.W6.W8Top162_b4
import Submission.W6.W8Top162_b5

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W8.W8Top162

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180

theorem w8_top_s162 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 162 125 37 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 162 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 162, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (2569472000 : ℝ) / (D24 : ℝ) :=
  log_bound_of_w8_top34_180_bin hyp hlgsHi (by decide +kernel) (by decide +kernel) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) (w8BinValid_merge (by omega) HermiteSVP.W8.W8Top162_b0.s162_b0_valid HermiteSVP.W8.W8Top162_b1.s162_b1_valid) HermiteSVP.W8.W8Top162_b2.s162_b2_valid) HermiteSVP.W8.W8Top162_b3.s162_b3_valid) HermiteSVP.W8.W8Top162_b4.s162_b4_valid) HermiteSVP.W8.W8Top162_b5.s162_b5_valid)

end HermiteSVP.W8.W8Top162
