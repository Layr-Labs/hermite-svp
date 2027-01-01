import Submission.W6.W14DPTop172_b0
import Submission.W6.W14DPTop172_b1
import Submission.W6.W14DPTop172_b2
import Submission.W6.W14DPTop172_b3
import Submission.W6.W12Helpers
import Submission.W6.W13PLZBellman
import Submission.W6.W13PLZDualPrimal
import Submission.W6.W14DPConsts

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W14.W14DPTop172

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers
open HermiteSVP.W13.PLZBellman
open HermiteSVP.W14.DualPrimal
open HermiteSVP.W14.L2Helpers

theorem w14_dp_top_dw5_s172 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 172 42 LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 172 130 25).getD 42 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 172 + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 172 1 z lgsR caps ∧ w6EnumCyFn 172 caps.toFn ≤ 10565270035194561522611868371091946289835083250251468185353441173062866900 :=
  w14DPTopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w14DPTopDW5Bin_merge (by omega) (w14DPTopDW5Bin_merge (by omega) (w14DPTopDW5Bin_merge (by omega) (HermiteSVP.W14.W14DPTop172_b0.s172_b0_dw5_valid 10565270035194561522611868371091946289835083250251468185353441173062866900 (by decide)) (HermiteSVP.W14.W14DPTop172_b1.s172_b1_dw5_valid 10565270035194561522611868371091946289835083250251468185353441173062866900 (by decide))) (HermiteSVP.W14.W14DPTop172_b2.s172_b2_dw5_valid 10565270035194561522611868371091946289835083250251468185353441173062866900 (by decide))) (HermiteSVP.W14.W14DPTop172_b3.s172_b3_dw5_valid 10565270035194561522611868371091946289835083250251468185353441173062866900 (by decide)))

end HermiteSVP.W14.W14DPTop172
