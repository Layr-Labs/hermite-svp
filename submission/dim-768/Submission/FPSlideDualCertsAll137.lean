import Submission.FPSlideDualCerts21
import Submission.FPSlideDualCerts21_512
import Submission.FPSlideDualCerts42A
import Submission.FPSlideDualCerts42B
import Submission.FPSlideDualCerts42C
import Submission.FPSlideDualCerts84A
import Submission.FPSlideDualCerts84B
import Submission.FPSlideDualCerts84C
import Submission.FPSlideDualCerts84D137
import Submission.FPSlideDualCerts84E137
import Submission.FPSlideDualCerts84F137
import Submission.FPSlideDualCerts84G137
import Submission.FPSlideDualCerts84H137
import Submission.FPSlideDualCerts84I137

set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll137

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff
open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCut128
open HermiteSVP.Gen.FPSlideDualCut137
open HermiteSVP.Gen.FPSlideDualCerts21
open HermiteSVP.Gen.FPSlideDualCerts21_512
open HermiteSVP.Gen.FPSlideDualCerts42A
open HermiteSVP.Gen.FPSlideDualCerts42B
open HermiteSVP.Gen.FPSlideDualCerts42C
open HermiteSVP.Gen.FPSlideDualCerts84A
open HermiteSVP.Gen.FPSlideDualCerts84B
open HermiteSVP.Gen.FPSlideDualCerts84C
open HermiteSVP.Gen.FPSlideDualCerts84D137
open HermiteSVP.Gen.FPSlideDualCerts84E137
open HermiteSVP.Gen.FPSlideDualCerts84F137
open HermiteSVP.Gen.FPSlideDualCerts84G137
open HermiteSVP.Gen.FPSlideDualCerts84G137Base
open HermiteSVP.Gen.FPSlideDualCerts84H137
open HermiteSVP.Gen.FPSlideDualCerts84H137Base
open HermiteSVP.Gen.FPSlideDualCerts84I137
open HermiteSVP.Gen.FPSlideDualCerts84I137Base

def nodeCap42_137 : Nat := max (max nodeCap42A nodeCap42B) nodeCap42C

private theorem cap42A_le : nodeCap42A ≤ nodeCap42_137 := by decide
private theorem cap42B_le : nodeCap42B ≤ nodeCap42_137 := by decide
private theorem cap42C_le : nodeCap42C ≤ nodeCap42_137 := by decide

def nodeCap84_137 : Nat :=
  max (max (max nodeCap84A nodeCap84B) (max nodeCap84C nodeCap84D137))
      (max (max nodeCap84E137 nodeCap84F137) (max (max nodeCap84G137 nodeCap84H137) nodeCap84I137))

private theorem cap84A_le : nodeCap84A ≤ nodeCap84_137 := by decide
private theorem cap84B_le : nodeCap84B ≤ nodeCap84_137 := by decide
private theorem cap84C_le : nodeCap84C ≤ nodeCap84_137 := by decide
private theorem cap84D_le : nodeCap84D137 ≤ nodeCap84_137 := by decide
private theorem cap84E_le : nodeCap84E137 ≤ nodeCap84_137 := by decide
private theorem cap84F_le : nodeCap84F137 ≤ nodeCap84_137 := by decide
private theorem cap84G_le : nodeCap84G137 ≤ nodeCap84_137 := by decide
private theorem cap84H_le : nodeCap84H137 ≤ nodeCap84_137 := by decide
private theorem cap84I_le : nodeCap84I137 ≤ nodeCap84_137 := by decide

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

private theorem profile137_to128_pb127 {s lllNat : Nat} {u : Nat → ℝ}
    (hs : s ≤ 117) (h : SlideDualProfile137 s 84 136 lllNat 136449 u) :
    SlideDualProfile128 s 84 127 lllNat 809523 u := by
  have hw := h.weaken_slack (by decide : 136449 ≤ 809523) (by decide : pbSlackOf 136449 ≤ pbSlackOf 809523)
  have h128 := hw.to128 (by omega) rfl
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

/-- Level 1 at `sp = 2` (`b0 = 21 → b1 = 42`, `kap_child = 512`, `SLK = 11234460`). -/
theorem fpCertProvider21_512 :
    ∀ (s : Nat) (gsRatio : Nat → ℝ),
      22 ≤ s → s ≤ 42 →
      (∀ j < s, 0 < gsRatio j) →
      SlideDualProfile137 s 21 41 6059441 11234460 (fun j => Real.log (gsRatio j)) →
      (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap21_512 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) := by
  intro s gsRatio hsLo hsHi hpos hprof
  have hcases : s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_22 sd137_21_22_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_23 sd137_21_23_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_24 sd137_21_24_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_25 sd137_21_25_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_26 sd137_21_26_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_27 sd137_21_27_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_28 sd137_21_28_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_29 sd137_21_29_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_30 sd137_21_30_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_31 sd137_21_31_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_32 sd137_21_32_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_33 sd137_21_33_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_34 sd137_21_34_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_35 sd137_21_35_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_36 sd137_21_36_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_37 sd137_21_37_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_38 sd137_21_38_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_39 sd137_21_39_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_40 sd137_21_40_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_41 sd137_21_41_ok (by decide) hpos hprof
  · exact FPSlideDualCut137.secantBundle132_to_provider_67 sd137_21_42 sd137_21_42_ok (by decide) hpos hprof

/-- Level 1 at `sp ≤ 1` (`b0 = 21 → b1 = 42`, `SLK = 809523`): exact reuse of `FPSlideDualCerts21`. -/
theorem fpCertProvider21_137 : FPSlideDualCertProvider106 21 41 42 6059441 809523 nodeCap21 where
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

/-- Level 2 (`43..76`, `b1 = 42`, `SLK = 809523`): exact reuse of `FPSlideDualCerts42A/B`. -/
theorem fpCertProvider42_lo_137 : FPSlideDualCertProvider106 42 75 76 6059441 809523 nodeCap42_137 where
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

/-- Level 2 (`77..84`, `b1 = 42`, `SLK = 809523`): exact reuse of `FPSlideDualCerts42C` via `SlideDualProfile137.to128`! -/
theorem fpCertProvider42_hi_137 :
    ∀ (s : Nat) (gsRatio : Nat → ℝ),
      77 ≤ s → s ≤ 84 →
      (∀ j < s, 0 < gsRatio j) →
      SlideDualProfile137 s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap42_137 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  intro s gsRatio hsLo hsHi hpos hprof
  have h128 := hprof.to128 (by omega) rfl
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

/-- Level 3 (`85..137`, `b1 = 84`, `pbCap = 136`, `SLK = 136449` with `pbSlackOf 136449 = 809523`):
reuses cached `84A/B/C` (`85..117`) + new split-slack `84D137..84I137` (`118..137`)! -/
theorem fpCertProvider84_137 : FPSlideDualCertProvider137 84 136 137 6059441 136449 nodeCap84_137 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 ∨ s = 107 ∨ s = 108 ∨ s = 109 ∨ s = 110 ∨ s = 111 ∨ s = 112 ∨ s = 113 ∨ s = 114 ∨ s = 115 ∨ s = 116 ∨ s = 117 ∨ s = 118 ∨ s = 119 ∨ s = 120 ∨ s = 121 ∨ s = 122 ∨ s = 123 ∨ s = 124 ∨ s = 125 ∨ s = 126 ∨ s = 127 ∨ s = 128 ∨ s = 129 ∨ s = 130 ∨ s = 131 ∨ s = 132 ∨ s = 133 ∨ s = 134 ∨ s = 135 ∨ s = 136 ∨ s = 137 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_85 sd128_84_85_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_86 sd128_84_86_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_87 sd128_84_87_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_88 sd128_84_88_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_89 sd128_84_89_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_90 sd128_84_90_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_91 sd128_84_91_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_92 sd128_84_92_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_93 sd128_84_93_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_94 sd128_84_94_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_95 sd128_84_95_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_96 sd128_84_96_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_97 sd128_84_97_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_98 sd128_84_98_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_99 sd128_84_99_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_100 sd128_84_100_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_101 sd128_84_101_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_102 sd128_84_102_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_103 sd128_84_103_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_104 sd128_84_104_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_105 sd128_84_105_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_106 sd128_84_106_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_107 sd128_84_107_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_108 sd128_84_108_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_109 sd128_84_109_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_110 sd128_84_110_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_111 sd128_84_111_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_112 sd128_84_112_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_113 sd128_84_113_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_114 sd128_84_114_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_115 sd128_84_115_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_116 sd128_84_116_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_117 sd128_84_117_ok hpos (profile137_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_118 sd137_84_118_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_119 sd137_84_119_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_120 sd137_84_120_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_121 sd137_84_121_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_122 sd137_84_122_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_123 sd137_84_123_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_124 sd137_84_124_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_125 sd137_84_125_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_126 sd137_84_126_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_127 sd137_84_127_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_128 sd137_84_128_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_129 sd137_84_129_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_130 sd137_84_130_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_131 sd137_84_131_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_132 sd137_84_132_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_133 sd137_84_133_ok hpos hprof)
    · exact raiseNodeCap122 cap84F_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_134 sd137_84_134_ok hpos hprof)
    · exact raiseNodeCap122 cap84G_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_135 sd137_84_135_ok hpos hprof)
    · exact raiseNodeCap122 cap84H_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_136 sd137_84_136_ok hpos hprof)
    · exact raiseNodeCap122 cap84I_le (FPSlideDualCut137.secantBundle132_to_provider sd137_84_137 sd137_84_137_ok hpos hprof)

end HermiteSVP.Gen.FPSlideDualCertsAll137
