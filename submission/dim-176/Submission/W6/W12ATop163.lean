import Submission.W6.W12Helpers
import Submission.W6.W12ATop163_b0
import Submission.W6.W12ATop163_b1
import Submission.W6.W12ATop163_b2
import Submission.W6.W12ATop163_b3

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.W12ATop163

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

theorem w12a_top_dw5_s163 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 163 125 38 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 163 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 163 1 z lgsR caps ∧ w6EnumCyFn 163 caps.toFn ≤ 1535132122073636579429024592764607191468749848693620994776350026811713700 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop163_b0.s163_b0_dw5_valid 1535132122073636579429024592764607191468749848693620994776350026811713700 (by decide)) (HermiteSVP.W12.W12ATop163_b1.s163_b1_dw5_valid 1535132122073636579429024592764607191468749848693620994776350026811713700 (by decide))) (HermiteSVP.W12.W12ATop163_b2.s163_b2_dw5_valid 1535132122073636579429024592764607191468749848693620994776350026811713700 (by decide))) (HermiteSVP.W12.W12ATop163_b3.s163_b3_dw5_valid 1535132122073636579429024592764607191468749848693620994776350026811713700 (by decide)))

end HermiteSVP.W12.W12ATop163
