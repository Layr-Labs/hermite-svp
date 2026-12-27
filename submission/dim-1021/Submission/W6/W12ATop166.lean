import Submission.W6.W12Helpers
import Submission.W6.W12ATop166_b0
import Submission.W6.W12ATop166_b1
import Submission.W6.W12ATop166_b2
import Submission.W6.W12ATop166_b3
import Submission.W6.W12ATop166_b4
import Submission.W6.W12ATop166_b5

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.W12ATop166

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

theorem w12a_top_dw5_s166 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 166 125 41 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 166 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 166 1 z lgsR caps ∧ w6EnumCyFn 166 caps.toFn ≤ 1849904392763308427871602967635943527239287547165807795520962004944587100 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop166_b0.s166_b0_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide)) (HermiteSVP.W12.W12ATop166_b1.s166_b1_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide))) (HermiteSVP.W12.W12ATop166_b2.s166_b2_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide))) (HermiteSVP.W12.W12ATop166_b3.s166_b3_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide))) (HermiteSVP.W12.W12ATop166_b4.s166_b4_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide))) (HermiteSVP.W12.W12ATop166_b5.s166_b5_dw5_valid 1849904392763308427871602967635943527239287547165807795520962004944587100 (by decide)))

end HermiteSVP.W12.W12ATop166
