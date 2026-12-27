import Submission.FPSlideDualCut132
import Submission.FPSlideDualCerts21
import Submission.FPSlideDualCerts42A
import Submission.FPSlideDualCerts42B
import Submission.FPSlideDualCerts42C

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll132

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff
open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCut128
open HermiteSVP.Gen.FPSlideDualCut132
open HermiteSVP.Gen.FPSlideDualCerts21
open HermiteSVP.Gen.FPSlideDualCerts42A
open HermiteSVP.Gen.FPSlideDualCerts42B
open HermiteSVP.Gen.FPSlideDualCerts42C

def nodeCap42_132 : Nat := max (max nodeCap42A nodeCap42B) nodeCap42C

private theorem cap42A_le : nodeCap42A ≤ nodeCap42_132 := by decide
private theorem cap42B_le : nodeCap42B ≤ nodeCap42_132 := by decide
private theorem cap42C_le : nodeCap42C ≤ nodeCap42_132 := by decide


private theorem raiseNodeCap67 {s c1 c2 : Nat} {gsRatio : Nat → ℝ} (hle : c1 ≤ c2)
    (h : (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c1 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j)) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c2 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) :=
  let ⟨⟨ch, h1, h2, h3, h4⟩, h5⟩ := h
  ⟨⟨ch, h1.trans hle, h2, h3, h4⟩, h5⟩

private theorem raiseNodeCap122 {s c1 c2 : Nat} {gsRatio : Nat → ℝ} (hle : c1 ≤ c2)
    (h : (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c1 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c2 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) :=
  let ⟨⟨ch, h1, h2, h3, h4⟩, h5⟩ := h
  ⟨⟨ch, h1.trans hle, h2, h3, h4⟩, h5⟩

private theorem profile132_to128_pb127 {s lllNat slackNat : Nat} {u : Nat → ℝ}
    (hs : s ≤ 117) (h : SlideDualProfile132 s 84 131 lllNat slackNat u) :
    SlideDualProfile128 s 84 127 lllNat slackNat u := by
  have h128 := h.to128 (by omega)
  exact {
    hβ := h128.hβ
    hβ128 := h128.hβ128
    hpb_lo := by decide
    hpb_hi := by decide
    hs_lo := h128.hs_lo
    hs_hi := h128.hs_hi
    hs128 := h128.hs128
    hu0_lo := h128.hu0_lo
    hu0_hi := h128.hu0_hi
    hlll := h128.hlll
    htrim := h128.htrim
    hp0 := h128.hp0
    hpb := fun m hmβ hmstop => h128.hpb m hmβ (by omega)
    hdual := h128.hdual
    hcl := h128.hcl
  }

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

/-- Level 2 (`43..76`, `b1 = 42`): exact reuse of Wave 4 `FPSlideDualCerts42A/B`. -/
theorem fpCertProvider42_lo_132 : FPSlideDualCertProvider106 42 75 76 6059441 809523 nodeCap42_132 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_74 sd114_42_74_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_75 sd114_42_75_ok hpos hprof)
    · exact raiseNodeCap67 cap42B_le (secantBundle106_to_provider sd114_42_76 sd114_42_76_ok hpos hprof)

/-- Level 2 (`77..84`, `b1 = 42`): exact reuse of Wave 5 `FPSlideDualCerts42C` via `SlideDualProfile132.to128`! -/
theorem fpCertProvider42_hi_132 :
    ∀ (s : Nat) (gsRatio : Nat → ℝ),
      77 ≤ s → s ≤ 84 →
      (∀ j < s, 0 < gsRatio j) →
      SlideDualProfile132 s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap42_132 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  intro s gsRatio hsLo hsHi hpos hprof
  have h128 := hprof.to128 (by omega)
  have hcases : s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_77 sd128_42_77_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_78 sd128_42_78_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_79 sd128_42_79_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_80 sd128_42_80_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_81 sd128_42_81_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_82 sd128_42_82_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_83 sd128_42_83_ok hpos h128)
  · exact raiseNodeCap122 cap42C_le (secantBundle128_to_provider sd128_42_84 sd128_42_84_ok hpos h128)


end HermiteSVP.Gen.FPSlideDualCertsAll132
