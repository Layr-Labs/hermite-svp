import Submission.FPSlideDualCertsAll128
import Submission.FPSlideDualCerts84D132
import Submission.FPSlideDualCerts84E132
import Submission.FPSlideDualCerts84F132
import Submission.FPSlideDualCerts84G132
import Submission.FPSlideDualCerts84H132
import Submission.FPSlideDualCerts84I132
import Submission.FPSlideDualCerts84J132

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
open HermiteSVP.Gen.FPSlideDualCerts84A
open HermiteSVP.Gen.FPSlideDualCerts84B
open HermiteSVP.Gen.FPSlideDualCerts84C
open HermiteSVP.Gen.FPSlideDualCerts84D132
open HermiteSVP.Gen.FPSlideDualCerts84E132
open HermiteSVP.Gen.FPSlideDualCerts84F132
open HermiteSVP.Gen.FPSlideDualCerts84G132
open HermiteSVP.Gen.FPSlideDualCerts84H132
open HermiteSVP.Gen.FPSlideDualCerts84I0
open HermiteSVP.Gen.FPSlideDualCerts84I132
open HermiteSVP.Gen.FPSlideDualCerts84J0
open HermiteSVP.Gen.FPSlideDualCerts84J132

def nodeCap42_132 : Nat := HermiteSVP.Gen.FPSlideDualCertsAll128.nodeCap42_128

def nodeCap84_132 : Nat :=
  max (max (max nodeCap84A nodeCap84B) (max nodeCap84C nodeCap84D132))
      (max (max nodeCap84E132 nodeCap84F132) (max (max nodeCap84G132 nodeCap84H132) (max nodeCap84I132 nodeCap84J132)))

private theorem cap84A_le : nodeCap84A ≤ nodeCap84_132 := by decide
private theorem cap84B_le : nodeCap84B ≤ nodeCap84_132 := by decide
private theorem cap84C_le : nodeCap84C ≤ nodeCap84_132 := by decide
private theorem cap84D_le : nodeCap84D132 ≤ nodeCap84_132 := by decide
private theorem cap84E_le : nodeCap84E132 ≤ nodeCap84_132 := by decide
private theorem cap84F_le : nodeCap84F132 ≤ nodeCap84_132 := by decide
private theorem cap84G_le : nodeCap84G132 ≤ nodeCap84_132 := by decide
private theorem cap84H_le : nodeCap84H132 ≤ nodeCap84_132 := by decide
private theorem cap84I_le : nodeCap84I132 ≤ nodeCap84_132 := by decide
private theorem cap84J_le : nodeCap84J132 ≤ nodeCap84_132 := by decide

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

/-- Level 1 (`b0 = 21 → b1 = 42`): exact reuse of Wave 4/5 `fpCertProvider21_128`. -/
theorem fpCertProvider21_132 : FPSlideDualCertProvider106 21 41 42 6059441 809523 nodeCap21 :=
  HermiteSVP.Gen.FPSlideDualCertsAll128.fpCertProvider21_128

/-- Level 2 (`43..76`, `b1 = 42`): exact reuse of Wave 5 `fpCertProvider42_lo`. -/
theorem fpCertProvider42_lo_132 : FPSlideDualCertProvider106 42 75 76 6059441 809523 nodeCap42_132 :=
  HermiteSVP.Gen.FPSlideDualCertsAll128.fpCertProvider42_lo

/-- Level 2 (`77..84`, `b1 = 42`): exact reuse of Wave 5 `fpCertProvider42_hi` via `SlideDualProfile132.to128`! -/
theorem fpCertProvider42_hi_132 :
    ∀ (s : Nat) (gsRatio : Nat → ℝ),
      77 ≤ s → s ≤ 84 →
      (∀ j < s, 0 < gsRatio j) →
      SlideDualProfile132 s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap42_132 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := fun s gsRatio hsLo hsHi hpos hprof =>
  HermiteSVP.Gen.FPSlideDualCertsAll128.fpCertProvider42_hi s gsRatio hsLo hsHi hpos (hprof.to128 (by omega))

/-- Level 3 (`85..132`, `b1 = 84`, `pbCap = 131`): reuses cached `84A/B/C` (`85..117`) + new tight 8-bit `84D132..84J132` (`118..132`)! -/
theorem fpCertProvider84_132 : FPSlideDualCertProvider132 84 131 132 6059441 809523 nodeCap84_132 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 ∨ s = 107 ∨ s = 108 ∨ s = 109 ∨ s = 110 ∨ s = 111 ∨ s = 112 ∨ s = 113 ∨ s = 114 ∨ s = 115 ∨ s = 116 ∨ s = 117 ∨ s = 118 ∨ s = 119 ∨ s = 120 ∨ s = 121 ∨ s = 122 ∨ s = 123 ∨ s = 124 ∨ s = 125 ∨ s = 126 ∨ s = 127 ∨ s = 128 ∨ s = 129 ∨ s = 130 ∨ s = 131 ∨ s = 132 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_85 sd128_84_85_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_86 sd128_84_86_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_87 sd128_84_87_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_88 sd128_84_88_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_89 sd128_84_89_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_90 sd128_84_90_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_91 sd128_84_91_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_92 sd128_84_92_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_93 sd128_84_93_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_94 sd128_84_94_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84A_le (secantBundle128_to_provider sd128_84_95 sd128_84_95_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_96 sd128_84_96_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_97 sd128_84_97_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_98 sd128_84_98_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_99 sd128_84_99_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_100 sd128_84_100_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_101 sd128_84_101_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_102 sd128_84_102_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_103 sd128_84_103_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_104 sd128_84_104_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_105 sd128_84_105_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84B_le (secantBundle128_to_provider sd128_84_106 sd128_84_106_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_107 sd128_84_107_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_108 sd128_84_108_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_109 sd128_84_109_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_110 sd128_84_110_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_111 sd128_84_111_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_112 sd128_84_112_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_113 sd128_84_113_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_114 sd128_84_114_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_115 sd128_84_115_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_116 sd128_84_116_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84C_le (secantBundle128_to_provider sd128_84_117 sd128_84_117_ok hpos (profile132_to128_pb127 (by omega) hprof))
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_118 sd132_84_118_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_119 sd132_84_119_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_120 sd132_84_120_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_121 sd132_84_121_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_122 sd132_84_122_ok hpos hprof)
    · exact raiseNodeCap122 cap84D_le (secantBundle132_to_provider sd132_84_123 sd132_84_123_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (secantBundle132_to_provider sd132_84_124 sd132_84_124_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (secantBundle132_to_provider sd132_84_125 sd132_84_125_ok hpos hprof)
    · exact raiseNodeCap122 cap84E_le (secantBundle132_to_provider sd132_84_126 sd132_84_126_ok hpos hprof)
    · exact raiseNodeCap122 cap84F_le (secantBundle132_to_provider sd132_84_127 sd132_84_127_ok hpos hprof)
    · exact raiseNodeCap122 cap84F_le (secantBundle132_to_provider sd132_84_128 sd132_84_128_ok hpos hprof)
    · exact raiseNodeCap122 cap84G_le (secantBundle132_to_provider sd132_84_129 sd132_84_129_ok hpos hprof)
    · exact raiseNodeCap122 cap84H_le (secantBundle132_to_provider sd132_84_130 sd132_84_130_ok hpos hprof)
    · exact raiseNodeCap122 cap84I_le (secantBundle132_to_provider sd132_84_131 sd132_84_131_ok hpos hprof)
    · exact raiseNodeCap122 cap84J_le (secantBundle132_to_provider sd132_84_132 sd132_84_132_ok hpos hprof)

end HermiteSVP.Gen.FPSlideDualCertsAll132
