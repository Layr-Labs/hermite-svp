import Submission.FPSlideDualCerts21
import Submission.FPSlideDualCerts42A
import Submission.FPSlideDualCerts42B

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll128

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff
open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts21
open HermiteSVP.Gen.FPSlideDualCerts42A
open HermiteSVP.Gen.FPSlideDualCerts42B

def nodeCap42_128 : Nat := max nodeCap42A nodeCap42B

private theorem cap42A_le : nodeCap42A ≤ nodeCap42_128 := by decide
private theorem cap42B_le : nodeCap42B ≤ nodeCap42_128 := by decide

private theorem raiseNodeCap67 {s c1 c2 : Nat} {gsRatio : Nat → ℝ} (hle : c1 ≤ c2)
    (h : (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c1 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j)) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c2 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) :=
  let ⟨⟨ch, h1, h2, h3, h4⟩, h5⟩ := h
  ⟨⟨ch, h1.trans hle, h2, h3, h4⟩, h5⟩

/-- Level 1 (`b0 = 21 → b1 = 42`): exact reuse of Wave 4 `FPSlideDualCerts21`. -/
theorem fpCertProvider21_128 : FPSlideDualCertProvider106 21 41 42 6059441 809523 nodeCap21 where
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

/-- Level 2 (`43..73`, `b1 = 42`): exact reuse of Wave 4 `FPSlideDualCerts42A/B`. -/
theorem fpCertProvider42_lo : FPSlideDualCertProvider106 42 75 73 6059441 809523 nodeCap42_128 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_43 sd114_42_43_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_44 sd114_42_44_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_45 sd114_42_45_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_46 sd114_42_46_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_47 sd114_42_47_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_48 sd114_42_48_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_49 sd114_42_49_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_50 sd114_42_50_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_51 sd114_42_51_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_52 sd114_42_52_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_53 sd114_42_53_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_54 sd114_42_54_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_55 sd114_42_55_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_56 sd114_42_56_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_57 sd114_42_57_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_58 sd114_42_58_ok hpos hprof)
    · exact raiseNodeCap67 cap42A_le (secantBundle106_to_provider sd114_42_59 sd114_42_59_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_60 sd114_42_60_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_61 sd114_42_61_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_62 sd114_42_62_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_63 sd114_42_63_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_64 sd114_42_64_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_65 sd114_42_65_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_66 sd114_42_66_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_67 sd114_42_67_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_68 sd114_42_68_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_69 sd114_42_69_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_70 sd114_42_70_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_71 sd114_42_71_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_72 sd114_42_72_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_73 sd114_42_73_ok hpos hprof)

end HermiteSVP.Gen.FPSlideDualCertsAll128
