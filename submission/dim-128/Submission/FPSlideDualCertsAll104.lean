import Submission.FPSlideDualCerts32
import Submission.FPSlideDualCerts64A
import Submission.FPSlideDualCerts64B
import Submission.FPSlideDualCerts64C
import Submission.FPSlideDualCerts64D
import Submission.FPSlideDualCerts64Cut
import Submission.Vendor.License

/-!
# Certified `FPSlideDualCertProvider106` Instances (`32 → 64` & `64 → 104`)

Assembles all 72 verified convex-secant `SecantBundle106` certificates for `FP-SlideDual-104`:
- `fpCertProvider32`: `32 → 64` (`pbCap = 63`, `LLL = 5052206`, `slack = 1790000`, `nodeCap32 ≤ 2^124.12`)
- `fpCertProvider64`: `64 → 104` (`pbCap = 104`, `LLL = 5052206`, `slack = 136500`, `nodeCap64 ≤ 2^212.37`)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option maxRecDepth 5000000
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll104

open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts32
open HermiteSVP.Gen.FPSlideDualCerts64A
open HermiteSVP.Gen.FPSlideDualCerts64B
open HermiteSVP.Gen.FPSlideDualCerts64C
open HermiteSVP.Gen.FPSlideDualCerts64D
open HermiteSVP.Gen.FPSlideDualCerts64Cut

private theorem checkSecantLeaf106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)} {cert : SecantLeafCert}
    (h : checkSecantLeaf106 s β1 pbCap lllNat slackNat cap1 rootBox cuts cert = true)
    (hle : cap1 ≤ cap2) :
    checkSecantLeaf106 s β1 pbCap lllNat slackNat cap2 rootBox cuts cert = true := by
  have hnode : cert.nodeUB ≤ cap1 := by
    unfold checkSecantLeaf106 at h
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.1.1.1.2
  unfold checkSecantLeaf106 at h ⊢
  simp_all only [Bool.and_eq_true, Nat.ble_eq_true_of_le (Nat.le_trans hnode hle), and_true, true_and, and_self]

private theorem checkSecantCutTree106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)}
    (hle : cap1 ≤ cap2) : ∀ (t : SecantCutTree),
    checkSecantCutTree106 s β1 pbCap lllNat slackNat cap1 rootBox cuts t = true →
    checkSecantCutTree106 s β1 pbCap lllNat slackNat cap2 rootBox cuts t = true
  | .leaf cert => by
      intro h
      simp only [checkSecantCutTree106] at h ⊢
      exact checkSecantLeaf106_cap_mono h hle
  | .split j cutNat leT geT => by
      intro h
      simp only [checkSecantCutTree106] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact h.1.1.1
      · exact h.1.1.2
      · exact checkSecantCutTree106_cap_mono hle leT h.1.2
      · exact checkSecantCutTree106_cap_mono hle geT h.2

private theorem checkSecantBundle106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {b : SecantBundle106} (hle : cap1 ≤ cap2)
    (h : checkSecantBundle106 s β1 pbCap lllNat slackNat cap1 b = true) :
    checkSecantBundle106 s β1 pbCap lllNat slackNat cap2 b = true := by
  unfold checkSecantBundle106 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact checkSecantCutTree106_cap_mono hle b.tree h.2

def nodeCap64 : Nat := 4059583735338659493914901356755590226464473487624405596877451

theorem fpCertProvider32 : FPSlideDualCertProvider106 32 63 64 5052206 136500 nodeCap32 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd104_32_33 sd104_32_33_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_34 sd104_32_34_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_35 sd104_32_35_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_36 sd104_32_36_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_37 sd104_32_37_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_38 sd104_32_38_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_39 sd104_32_39_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_40 sd104_32_40_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_41 sd104_32_41_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_42 sd104_32_42_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_43 sd104_32_43_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_44 sd104_32_44_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_45 sd104_32_45_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_46 sd104_32_46_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_47 sd104_32_47_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_48 sd104_32_48_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_49 sd104_32_49_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_50 sd104_32_50_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_51 sd104_32_51_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_52 sd104_32_52_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_53 sd104_32_53_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_54 sd104_32_54_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_55 sd104_32_55_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_56 sd104_32_56_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_57 sd104_32_57_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_58 sd104_32_58_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_59 sd104_32_59_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_60 sd104_32_60_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_61 sd104_32_61_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_62 sd104_32_62_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_63 sd104_32_63_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_64 sd104_32_64_ok hpos hprof


-- =====================================================================
-- Per-`maxS` Level-2 Node Caps (`nodeCapLvl2`) & Tighter Providers
-- =====================================================================

/-- Prefix-max Level-2 node cap: maximum certificate `nodeUB` over `65 ≤ s ≤ M`,
with `nodeCapLvl2 104 = nodeCap64Cut`. -/
def nodeCapLvl2 : Nat → Nat
  | 65 => 2203727398172405033031716750804156
  | 66 => 2203727398172405033031716750804156
  | 67 => 2203727398172405033031716750804156
  | 68 => 2203727398172405033031716750804156
  | 69 => 2203727398172405033031716750804156
  | 70 => 2203727398172405033031716750804156
  | 71 => 2203727398172405033031716750804156
  | 72 => 2203727398172405033031716750804156
  | 73 => 2203727398172405033031716750804156
  | 74 => 2627605956161975283123227390584429176851373
  | 75 => 2627605956161975283123227390584429176851373
  | 76 => 2627605956161975283123227390584429176851373
  | 77 => 2627605956161975283123227390584429176851373
  | 78 => 2627605956161975283123227390584429176851373
  | 79 => 2627605956161975283123227390584429176851373
  | 80 => 2627605956161975283123227390584429176851373
  | 81 => 2627605956161975283123227390584429176851373
  | 82 => 2627605956161975283123227390584429176851373
  | 83 => 2627605956161975283123227390584429176851373
  | 84 => 32549573587456046456450699327954717812481680689113697
  | 85 => 32549573587456046456450699327954717812481680689113697
  | 86 => 32549573587456046456450699327954717812481680689113697
  | 87 => 32549573587456046456450699327954717812481680689113697
  | 88 => 32549573587456046456450699327954717812481680689113697
  | 89 => 32549573587456046456450699327954717812481680689113697
  | 90 => 32549573587456046456450699327954717812481680689113697
  | 91 => 32549573587456046456450699327954717812481680689113697
  | 92 => 32549573587456046456450699327954717812481680689113697
  | 93 => 32549573587456046456450699327954717812481680689113697
  | 94 => 365202048067676347627123987597065661428714537052183113
  | 95 => 4176271210307391390003988307527958969448102835540323279
  | 96 => 48558129655255835822647108480134108596845115923598304663
  | 97 => 570678604603190517459470154935648226083434768432464207651
  | 98 => 6849064655208611596730292846551971408664348700622715612325
  | 99 => 6849064655208611596730292846551971408664348700622715612325
  | 100 => 47447068004588278294250051772089256767157034252293464040490
  | 101 => 47447068004588278294250051772089256767157034252293464040490
  | 102 => 47447068004588278294250051772089256767157034252293464040490
  | 103 => 47447068004588278294250051772089256767157034252293464040490
  | 104 => 4059583735338659493914901356755590226464473487624405596877451
  | _ => 4059583735338659493914901356755590226464473487624405596877451

private def nodeCapLvl2StepCheck (s : Nat) : Bool :=
  if 65 ≤ s ∧ s < 104 then decide (nodeCapLvl2 s ≤ nodeCapLvl2 (s + 1)) else true

private theorem nodeCapLvl2_step_all :
    (List.range 105).all nodeCapLvl2StepCheck = true := by decide

theorem nodeCapLvl2_mono {a b : Nat} (ha : 65 ≤ a) (hab : a ≤ b) (hb : b ≤ 104) :
    nodeCapLvl2 a ≤ nodeCapLvl2 b := by
  have hnat : ∀ k, a + k ≤ 104 → nodeCapLvl2 a ≤ nodeCapLvl2 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
        intro hle
        have h1 := ih (by omega)
        have hchk := List.all_eq_true.mp nodeCapLvl2_step_all (a + k)
          (List.mem_range.mpr (by omega))
        unfold nodeCapLvl2StepCheck at hchk
        have hcond : 65 ≤ a + k ∧ a + k < 104 := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hchk
        exact h1.trans (of_decide_eq_true hchk)
  simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)

private theorem sd104_64_94_okCap :
    checkSecantBundle106 94 64 104 5052206 136500 (nodeCapLvl2 94) sd104_64_94 = true := by decide
private theorem sd104_64_95_okCap :
    checkSecantBundle106 95 64 104 5052206 136500 (nodeCapLvl2 95) sd104_64_95 = true := by decide
private theorem sd104_64_96_okCap :
    checkSecantBundle106 96 64 104 5052206 136500 (nodeCapLvl2 96) sd104_64_96 = true := by decide
private theorem sd104_64_97_okCap :
    checkSecantBundle106 97 64 104 5052206 136500 (nodeCapLvl2 97) sd104_64_97 = true := by decide
private theorem sd104_64_98_okCap :
    checkSecantBundle106 98 64 104 5052206 136500 (nodeCapLvl2 98) sd104_64_98 = true := by decide
private theorem sd104_64_99_okCap :
    checkSecantBundle106 99 64 104 5052206 136500 (nodeCapLvl2 99) sd104_64_99 = true := by decide
private def bundle64 : Nat → SecantBundle106
  | 65 => sd104_64_65
  | 66 => sd104_64_66
  | 67 => sd104_64_67
  | 68 => sd104_64_68
  | 69 => sd104_64_69
  | 70 => sd104_64_70
  | 71 => sd104_64_71
  | 72 => sd104_64_72
  | 73 => sd104_64_73
  | 74 => sd104_64_74
  | 75 => sd104_64_75
  | 76 => sd104_64_76
  | 77 => sd104_64_77
  | 78 => sd104_64_78
  | 79 => sd104_64_79
  | 80 => sd104_64_80
  | 81 => sd104_64_81
  | 82 => sd104_64_82
  | 83 => sd104_64_83
  | 84 => sd104_64_84
  | 85 => sd104_64_85
  | 86 => sd104_64_86
  | 87 => sd104_64_87
  | 88 => sd104_64_88
  | 89 => sd104_64_89
  | 90 => sd104_64_90
  | 91 => sd104_64_91
  | 92 => sd104_64_92
  | 93 => sd104_64_93
  | 94 => sd104_64_94
  | 95 => sd104_64_95
  | 96 => sd104_64_96
  | 97 => sd104_64_97
  | 98 => sd104_64_98
  | 99 => sd104_64_99
  | 100 => HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_100
  | 101 => HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_101
  | 102 => HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_102
  | 103 => HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_103
  | 104 => HermiteSVP.Gen.FPSlideDualCerts64Cut.sd104_64_104
  | _ => sd104_64_65

private theorem capCheck_at {s : Nat} (hs65 : 65 ≤ s) (hs104 : s ≤ 104) :
    checkSecantBundle106 s 64 104 5052206 136500 (nodeCapLvl2 s) (bundle64 s) = true := by
  have hcases : s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_65_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_66_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_67_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_68_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_69_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_70_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_71_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_72_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_73_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_74_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_75_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_76_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_77_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_78_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_79_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_80_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_81_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_82_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_83_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_84_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_85_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_86_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_87_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_88_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_89_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_90_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_91_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_92_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_93_ok
  · simpa [nodeCapLvl2, bundle64] using sd104_64_94_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_95_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_96_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_97_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_98_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_99_okCap
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64D.nodeCap64D] using HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_100_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64D.nodeCap64D] using HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_101_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64D.nodeCap64D] using HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_102_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64D.nodeCap64D] using HermiteSVP.Gen.FPSlideDualCerts64D.sd104_64_103_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64Cut.nodeCap64Cut] using HermiteSVP.Gen.FPSlideDualCerts64Cut.sd104_64_104_ok

theorem fpCertProvider64 : FPSlideDualCertProvider106 64 104 104 5052206 136500 nodeCap64 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hs65 : 65 ≤ s := by omega
    have hs104 : s ≤ 104 := by omega
    obtain ⟨⟨ch, hcap, hc1, hc2, hfZ⟩, hlo⟩ :=
      secantBundle106_to_provider (bundle64 s) (capCheck_at hs65 hs104) hpos hprof
    have hle : nodeCapLvl2 s ≤ nodeCap64 := by
      have hmono := nodeCapLvl2_mono (a := s) (b := 104) hs65 hsHi (le_refl 104)
      have h104 : nodeCapLvl2 104 ≤ nodeCap64 := by
        unfold nodeCapLvl2 nodeCap64; decide
      exact hmono.trans h104
    exact ⟨⟨ch, hcap.trans hle, hc1, hc2, hfZ⟩, hlo⟩

theorem fpCertProvider64_cap (M : Nat) (h65 : 65 ≤ M) (h104 : M ≤ 104) :
    FPSlideDualCertProvider106 64 104 M 5052206 136500 (nodeCapLvl2 M) where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hs65 : 65 ≤ s := by omega
    have hs104 : s ≤ 104 := by omega
    obtain ⟨⟨ch, hcap, hc1, hc2, hfZ⟩, hlo⟩ :=
      secantBundle106_to_provider (bundle64 s) (capCheck_at hs65 hs104) hpos hprof
    exact ⟨⟨ch, hcap.trans (nodeCapLvl2_mono hs65 hsHi h104), hc1, hc2, hfZ⟩, hlo⟩

end HermiteSVP.Gen.FPSlideDualCertsAll104
