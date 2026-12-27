import Submission.FPSlideDualCerts21

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll132

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff
open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts21

/-- Level 1 (`b0 = 21 → b1 = 42`): exact reuse of Wave 4 `FPSlideDualCerts21`. -/
theorem fpCertProvider21_132 : FPSlideDualCertProvider106 21 41 42 6059441 809523 nodeCap21 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact secantBundle106_to_provider sd114_21_22 sd114_21_22_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_23 sd114_21_23_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_24 sd114_21_24_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_25 sd114_21_25_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_26 sd114_21_26_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_27 sd114_21_27_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_28 sd114_21_28_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_29 sd114_21_29_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_30 sd114_21_30_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_31 sd114_21_31_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_32 sd114_21_32_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_33 sd114_21_33_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_34 sd114_21_34_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_35 sd114_21_35_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_36 sd114_21_36_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_37 sd114_21_37_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_38 sd114_21_38_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_39 sd114_21_39_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_40 sd114_21_40_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_41 sd114_21_41_ok hpos hprof
    · exact secantBundle106_to_provider sd114_21_42 sd114_21_42_ok hpos hprof


end HermiteSVP.Gen.FPSlideDualCertsAll132
