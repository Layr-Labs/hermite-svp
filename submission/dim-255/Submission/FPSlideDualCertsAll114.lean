import Submission.FPSlideDualCerts21
import Submission.FPSlideDualCerts42A
import Submission.FPSlideDualCerts42B
import Submission.FPSlideDualCerts76A
import Submission.FPSlideDualCerts76B
import Submission.FPSlideDualCerts76C
import Submission.FPSlideDualCerts76D

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll114

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff
open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts21
open HermiteSVP.Gen.FPSlideDualCerts42A
open HermiteSVP.Gen.FPSlideDualCerts42B
open HermiteSVP.Gen.FPSlideDualCerts76A
open HermiteSVP.Gen.FPSlideDualCerts76B
open HermiteSVP.Gen.FPSlideDualCerts76C
open HermiteSVP.Gen.FPSlideDualCerts76D

def nodeCap42 : Nat := max nodeCap42A nodeCap42B
def nodeCap76 : Nat := max (max nodeCap76A nodeCap76B) (max nodeCap76C nodeCap76D)

private theorem cap42_A_le : nodeCap42A ≤ nodeCap42 := by decide
private theorem cap42_B_le : nodeCap42B ≤ nodeCap42 := by decide
private theorem cap76_A_le : nodeCap76A ≤ nodeCap76 := by decide
private theorem cap76_B_le : nodeCap76B ≤ nodeCap76 := by decide
private theorem cap76_C_le : nodeCap76C ≤ nodeCap76 := by decide
private theorem cap76_D_le : nodeCap76D ≤ nodeCap76 := by decide

structure FPSlideDualCertProvider106Lo122 (β₁ pbCap maxS lllNat slackNat nodeCap : Nat) : Prop where
  provide : ∀ (s : Nat) (gsRatio : Nat → ℝ),
    β₁ < s → s ≤ maxS →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)

private theorem prof_pbCap_cast {s β₁ pb1 pb2 lll slk : Nat} {d : Nat → ℝ}
    (hs : s ≤ pb1) (hpb2_lo : β₁ < pb2) (hpb2_hi : pb2 ≤ 2 * β₁ - 1)
    (h : SlideDualProfile106 s β₁ pb1 lll slk d) :
    SlideDualProfile106 s β₁ pb2 lll slk d := {
  hβ := h.hβ
  hβ106 := h.hβ106
  hpb_lo := hpb2_lo
  hpb_hi := hpb2_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hd0 := h.hd0
  hlll := h.hlll
  htrim := h.htrim
  hp0 := h.hp0
  hpb := fun m hm1 hm2 => h.hpb m hm1 (by omega)
  hdual := h.hdual
}

private theorem raiseNodeCap {s c1 c2 : Nat} {gsRatio : Nat → ℝ} (hle : c1 ≤ c2)
    (h : (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c1 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j)) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c2 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) :=
  let ⟨⟨ch, h1, h2, h3, h4⟩, h5⟩ := h
  ⟨⟨ch, h1.trans hle, h2, h3, h4⟩, h5⟩

private theorem raiseNodeCapLo {s c1 c2 : Nat} {gsRatio : Nat → ℝ} (hle : c1 ≤ c2)
    (h : (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c1 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ c2 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) :=
  let ⟨⟨ch, h1, h2, h3, h4⟩, h5⟩ := h
  ⟨⟨ch, h1.trans hle, h2, h3, h4⟩, h5⟩

theorem fpCertProvider21 : FPSlideDualCertProvider106 21 41 42 6059441 809523 nodeCap21 where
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

theorem fpCertProvider42 : FPSlideDualCertProvider106 42 75 76 6059441 809523 nodeCap42 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_43 sd114_42_43_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_44 sd114_42_44_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_45 sd114_42_45_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_46 sd114_42_46_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_47 sd114_42_47_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_48 sd114_42_48_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_49 sd114_42_49_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_50 sd114_42_50_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_51 sd114_42_51_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_52 sd114_42_52_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_53 sd114_42_53_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_54 sd114_42_54_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_55 sd114_42_55_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_56 sd114_42_56_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_57 sd114_42_57_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_58 sd114_42_58_ok hpos hprof)
    · exact raiseNodeCap cap42_A_le (secantBundle106_to_provider sd114_42_59 sd114_42_59_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_60 sd114_42_60_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_61 sd114_42_61_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_62 sd114_42_62_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_63 sd114_42_63_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_64 sd114_42_64_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_65 sd114_42_65_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_66 sd114_42_66_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_67 sd114_42_67_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_68 sd114_42_68_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_69 sd114_42_69_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_70 sd114_42_70_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_71 sd114_42_71_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_72 sd114_42_72_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_73 sd114_42_73_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_74 sd114_42_74_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_75 sd114_42_75_ok hpos hprof)
    · exact raiseNodeCap cap42_B_le (secantBundle106_to_provider sd114_42_76 sd114_42_76_ok hpos hprof)

theorem fpCertProvider76 : FPSlideDualCertProvider106Lo122 76 111 112 6059441 809523 nodeCap76 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 ∨ s = 107 ∨ s = 108 ∨ s = 109 ∨ s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_77 sd114_76_77_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_78 sd114_76_78_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_79 sd114_76_79_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_80 sd114_76_80_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_81 sd114_76_81_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_82 sd114_76_82_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_83 sd114_76_83_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_84 sd114_76_84_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_85 sd114_76_85_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_A_le (secantBundle106Lo_to_provider sd114_76_86 sd114_76_86_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_87 sd114_76_87_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_88 sd114_76_88_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_89 sd114_76_89_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_90 sd114_76_90_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_91 sd114_76_91_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_92 sd114_76_92_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_93 sd114_76_93_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_94 sd114_76_94_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_95 sd114_76_95_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_B_le (secantBundle106Lo_to_provider sd114_76_96 sd114_76_96_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_97 sd114_76_97_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_98 sd114_76_98_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_99 sd114_76_99_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_100 sd114_76_100_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_101 sd114_76_101_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_102 sd114_76_102_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_103 sd114_76_103_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_104 sd114_76_104_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_C_le (secantBundle106Lo_to_provider sd114_76_105 sd114_76_105_ok hpos (prof_pbCap_cast (by decide) (by decide) (by decide) hprof))
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_106 sd114_76_106_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_107 sd114_76_107_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_108 sd114_76_108_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_109 sd114_76_109_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_110 sd114_76_110_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_111 sd114_76_111_ok hpos hprof)
    · exact raiseNodeCapLo cap76_D_le (secantBundle106Lo_to_provider sd114_76_112 sd114_76_112_ok hpos hprof)

end HermiteSVP.Gen.FPSlideDualCertsAll114
