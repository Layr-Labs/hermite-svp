import Submission.W6.W12Helpers
import Submission.W6.W12ATop168_b0
import Submission.W6.W12ATop168_b1
import Submission.W6.W12ATop168_b2
import Submission.W6.W12ATop168_b3
import Submission.W6.W12ATop168_b4
import Submission.W6.W12ATop168_b5

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.W12ATop168

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

theorem w12a_top_dw5_s168 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 168 130 38 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 168 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 168 1 z lgsR caps ∧ w6EnumCyFn 168 caps.toFn ≤ 3779501235518355278141227782812875956911450334921507514678429371533229500 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop168_b0.s168_b0_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide)) (HermiteSVP.W12.W12ATop168_b1.s168_b1_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide))) (HermiteSVP.W12.W12ATop168_b2.s168_b2_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide))) (HermiteSVP.W12.W12ATop168_b3.s168_b3_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide))) (HermiteSVP.W12.W12ATop168_b4.s168_b4_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide))) (HermiteSVP.W12.W12ATop168_b5.s168_b5_dw5_valid 3779501235518355278141227782812875956911450334921507514678429371533229500 (by decide)))

end HermiteSVP.W12.W12ATop168
