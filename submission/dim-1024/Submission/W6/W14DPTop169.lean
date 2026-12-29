import Submission.W6.W14DPTop169_b0
import Submission.W6.W14DPTop169_b1
import Submission.W6.W14DPTop169_b2
import Submission.W6.W14DPTop169_b3
import Submission.W6.W12Helpers
import Submission.W6.W13PLZBellman
import Submission.W6.W13PLZDualPrimal
import Submission.W6.W14DPConsts

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W14.W14DPTop169

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers
open HermiteSVP.W13.PLZBellman
open HermiteSVP.W14.DualPrimal
open HermiteSVP.W14.L2Helpers

theorem w14_dp_top_dw5_s169 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 169 44 LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 169 125 25).getD 44 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 169 + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 169 1 z lgsR caps ∧ w6EnumCyFn 169 caps.toFn ≤ 2675811108919389741281592603002279475368590928411061719335102873423180400 :=
  w14DPTopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w14DPTopDW5Bin_merge (by omega) (w14DPTopDW5Bin_merge (by omega) (w14DPTopDW5Bin_merge (by omega) (HermiteSVP.W14.W14DPTop169_b0.s169_b0_dw5_valid 2675811108919389741281592603002279475368590928411061719335102873423180400 (by decide)) (HermiteSVP.W14.W14DPTop169_b1.s169_b1_dw5_valid 2675811108919389741281592603002279475368590928411061719335102873423180400 (by decide))) (HermiteSVP.W14.W14DPTop169_b2.s169_b2_dw5_valid 2675811108919389741281592603002279475368590928411061719335102873423180400 (by decide))) (HermiteSVP.W14.W14DPTop169_b3.s169_b3_dw5_valid 2675811108919389741281592603002279475368590928411061719335102873423180400 (by decide)))

end HermiteSVP.W14.W14DPTop169
