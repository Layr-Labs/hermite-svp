import Submission.W6.W12Helpers
import Submission.W6.W12ATop166_b0
import Submission.W6.W12ATop166_b1
import Submission.W6.W12ATop166_b2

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
    (hyp : W8Top34BlockHyp180 166 130 36 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 166 + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap 166 1 z lgsR caps ∧ w6EnumCyFn 166 caps.toFn ≤ 19836735641549366371819916123308045324829267504116179390537777999263512050 :=
  w12TopDW5Bin_global hyp hlgsHi (by decide +kernel) (by decide +kernel)
    (w12TopDW5Bin_merge (by omega) (w12TopDW5Bin_merge (by omega) (HermiteSVP.W12.W12ATop166_b0.s166_b0_dw5_valid 19836735641549366371819916123308045324829267504116179390537777999263512050 (by decide)) (HermiteSVP.W12.W12ATop166_b1.s166_b1_dw5_valid 19836735641549366371819916123308045324829267504116179390537777999263512050 (by decide))) (HermiteSVP.W12.W12ATop166_b2.s166_b2_dw5_valid 19836735641549366371819916123308045324829267504116179390537777999263512050 (by decide)))

end HermiteSVP.W12.W12ATop166
