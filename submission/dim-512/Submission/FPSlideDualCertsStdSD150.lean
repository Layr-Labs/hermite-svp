import Submission.FPSlideDualCertsFenchel144
import Submission.FPSlideDualCertsStdSD150_S145
import Submission.FPSlideDualCertsStdSD150_S146
import Submission.FPSlideDualCertsStdSD150_S147
import Submission.FPSlideDualCertsStdSD150_S148
import Submission.FPSlideDualCertsStdSD150_S149
import Submission.FPSlideDualCertsStdSD150_S150

/-!
# Aggregator for `5L StdSD-150` (`L5: b1 = 124, s = 125..150`)

Combines the cached `FPSlideDualCertsFenchel144_L5` (`s = 125..144`) with the new
`FPSlideDualCertsStdSD150_S145..S150` (`s = 145..150`) under a single uniform
`nodeCap124_150 = 1.40e67 ≈ 2^223.06`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsStdSD150

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FenchelADR
open HermiteSVP.Gen.FPSlideDualCut144 HermiteSVP.Gen.FPSlideDualCut160

def nodeCap124_150 : Nat := 14000000000000000000000000000000000000000000000000000000000000000000

private theorem lnGb160Match_le_144_all :
    (List.range 145).all (fun d => if 2 ≤ d then decide (lnGb160Match d ≤ lnGbCENat144 d) else true) = true := by
  decide

private theorem lnGb160Match_le_144 {d : Nat} (hd2 : 2 ≤ d) (hd144 : d ≤ 144) :
    lnGb160Match d ≤ lnGbCENat144 d := by
  have h := List.all_eq_true.mp lnGb160Match_le_144_all d (List.mem_range.mpr (by omega))
  simp only [hd2, ↓reduceIte, decide_eq_true_eq] at h
  exact h

private theorem lnClamp160Match_le_144_all :
    (List.range 145).all (fun d => if 2 ≤ d then decide (lnClamp160Match d ≤ lnClampNat144 d) else true) = true := by
  decide

private theorem lnClamp160Match_le_144 {d : Nat} (hd2 : 2 ≤ d) (hd144 : d ≤ 144) :
    lnClamp160Match d ≤ lnClampNat144 d := by
  have h := List.all_eq_true.mp lnClamp160Match_le_144_all d (List.mem_range.mpr (by omega))
  simp only [hd2, ↓reduceIte, decide_eq_true_eq] at h
  exact h

private theorem polyProfile_shrink_pbCap {s β₁ pb₁ pb₂ lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {u : Nat → ℝ}
    (hpb_lo : β₁ < pb₁) (hpb_le : pb₁ ≤ pb₂) (hpb_hi : pb₁ ≤ 2 * β₁ - 1)
    (h : PolyProfile s β₁ pb₂ lllNat slackNat u0Max24 lnGb lnClamp false u) :
    PolyProfile s β₁ pb₁ lllNat slackNat u0Max24 lnGb lnClamp false u where
  hβ := h.hβ
  hpb_lo := hpb_lo
  hpb_hi := hpb_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hs255 := h.hs255
  hu0_lo := h.hu0_lo
  hu0_hi := h.hu0_hi
  hlll := h.hlll
  htrim := h.htrim
  hprimal := fun a L hc => h.hprimal a L (by
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rcases hc with h1 | ⟨rfl, hL2, hLstop⟩
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, hL2, by omega⟩)
  hdual := h.hdual
  hcl := h.hcl

private theorem polyProfile160_to_sd144 {s : Nat} {u : Nat → ℝ}
    (hs144 : s ≤ 144)
    (h : PolyProfile s 124 149 6059441 809523 83886080 lnGb160Match lnClamp160Match false u) :
    SlideDualProfile144 s 124 143 6059441 809523 u where
  hβ := h.hβ
  hβ128 := by decide
  hpb_lo := by decide
  hpb_hi := by decide
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hs144 := hs144
  hu0_lo := h.hu0_lo
  hu0_hi := h.hu0_hi
  hlll := h.hlll
  htrim := h.htrim
  hp0 := fun m hm2 hmβ => by
    have hp := h.hprimal 0 m (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨trivial, hm2, hmβ⟩)
    rw [zero_add, zero_add] at hp
    have hnat : m * (lnGb160Match m + 809523) ≤ m * (lnGbCENat144 m + 809523) :=
      Nat.mul_le_mul_left m (Nat.add_le_add_right (lnGb160Match_le_144 hm2 (by omega)) 809523)
    exact hp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity))
  hpb := fun m hm1 hm2 => by
    have hp := h.hprimal 123 (m - 123) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨trivial, by omega, by omega⟩)
    have hm_eq : 123 + (m - 123) = m := by omega
    rw [show 123 + 1 = 124 by decide, hm_eq] at hp
    have hnat : (m - 123) * (lnGb160Match (m - 123) + 809523) ≤ (m - 123) * (lnGbCENat144 (m - 123) + 809523) :=
      Nat.mul_le_mul_left (m - 123) (Nat.add_le_add_right (lnGb160Match_le_144 (by omega) (by omega)) 809523)
    exact hp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity))
  hdual := fun ap i hc => by
    have hd := h.hdual ap i (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hc)
    have hnat : (i + 1 - ap) * (lnGb160Match (i + 1 - ap) + 809523) ≤ (i + 1 - ap) * (lnGbCENat144 (i + 1 - ap) + 809523) :=
      Nat.mul_le_mul_left (i + 1 - ap) (Nat.add_le_add_right (lnGb160Match_le_144 (by rcases hc with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega) (by rcases hc with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)) 809523)
    exact hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity))
  hcl := fun m hm2 hms => by
    have hc := h.hcl m hm2 hms
    have hnat : m * lnClamp160Match m ≤ m * lnClampNat144 m :=
      Nat.mul_le_mul_left m (lnClamp160Match_le_144 hm2 (by omega))
    exact hc.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity))

theorem prov_124_150 (s : Nat) (gsRatio : Nat → ℝ)
    (hs_lo : 124 < s) (hs_hi : s ≤ 150) (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : PolyProfile s 124 149 6059441 809523 83886080 lnGb160Match lnClamp160Match false
      (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap124_150 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  by_cases h144 : s ≤ 144
  · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
      FPSlideDualCertsFenchel144_L5.fpFenchelProvider_FPSlideDualCertsFenchel144_L5 s gsRatio
        (by omega) h144 hpos (polyProfile160_to_sd144 h144 hprof)
    exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsFenchel144_L5.nodeCap124_144 nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
  · have hcases : s = 145 ∨ s = 146 ∨ s = 147 ∨ s = 148 ∨ s = 149 ∨ s = 150 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S145.prov_124_145 hpos (polyProfile_shrink_pbCap (by decide) (by decide) (by decide) hprof)
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S145.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S146.prov_124_146 hpos (polyProfile_shrink_pbCap (by decide) (by decide) (by decide) hprof)
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S146.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S147.prov_124_147 hpos (polyProfile_shrink_pbCap (by decide) (by decide) (by decide) hprof)
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S147.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S148.prov_124_148 hpos (polyProfile_shrink_pbCap (by decide) (by decide) (by decide) hprof)
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S148.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S149.prov_124_149 hpos (polyProfile_shrink_pbCap (by decide) (by decide) (by decide) hprof)
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S149.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩
    · obtain ⟨⟨ch, hub, hc1, hc50, hf0⟩, h122⟩ :=
        FPSlideDualCertsStdSD150_S150.prov_124_150 hpos hprof
      exact ⟨⟨ch, hub.trans (by unfold FPSlideDualCertsStdSD150_S150.nodeCap nodeCap124_150; decide), hc1, hc50, hf0⟩, h122⟩

end HermiteSVP.Gen.FPSlideDualCertsStdSD150
