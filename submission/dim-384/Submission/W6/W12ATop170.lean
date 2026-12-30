import Submission.W6.W12Helpers
import Submission.W6.W12ATop170_b0
import Submission.W6.W12ATop170_b1
import Submission.W6.W12ATop170_b2
import Submission.W6.W12ATop170_b3
import Submission.W6.W12ATop170_b4
import Submission.W6.W12ATop170_b5
import Submission.W6.W12ATop170_b6

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.W12ATop170

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

theorem w12a_top_dw5_s170 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 170 130 40 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 170 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 170 1 z lgsR caps ∧ w6EnumCyFn 170 caps.toFn ≤ 21255734783277705190664592916677968045211976790550412462699758752236751950 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop170_b0.s170_b0_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide)) (HermiteSVP.W12.W12ATop170_b1.s170_b1_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide))) (HermiteSVP.W12.W12ATop170_b2.s170_b2_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide))) (HermiteSVP.W12.W12ATop170_b3.s170_b3_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide))) (HermiteSVP.W12.W12ATop170_b4.s170_b4_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide))) (HermiteSVP.W12.W12ATop170_b5.s170_b5_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide))) (HermiteSVP.W12.W12ATop170_b6.s170_b6_dw5_valid 21255734783277705190664592916677968045211976790550412462699758752236751950 (by decide)))

end HermiteSVP.W12.W12ATop170
