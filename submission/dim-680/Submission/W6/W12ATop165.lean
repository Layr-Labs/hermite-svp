import Submission.W6.W12Helpers
import Submission.W6.W12ATop165_b0
import Submission.W6.W12ATop165_b1
import Submission.W6.W12ATop165_b2
import Submission.W6.W12ATop165_b3

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.W12ATop165

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

theorem w12a_top_dw5_s165 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 165 130 35 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 165 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 165 1 z lgsR caps ∧ w6EnumCyFn 165 caps.toFn ≤ 3332869047269975129870169991626491860813962395002788517941360526095820200 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop165_b0.s165_b0_dw5_valid 3332869047269975129870169991626491860813962395002788517941360526095820200 (by decide)) (HermiteSVP.W12.W12ATop165_b1.s165_b1_dw5_valid 3332869047269975129870169991626491860813962395002788517941360526095820200 (by decide))) (HermiteSVP.W12.W12ATop165_b2.s165_b2_dw5_valid 3332869047269975129870169991626491860813962395002788517941360526095820200 (by decide))) (HermiteSVP.W12.W12ATop165_b3.s165_b3_dw5_valid 3332869047269975129870169991626491860813962395002788517941360526095820200 (by decide)))

end HermiteSVP.W12.W12ATop165
