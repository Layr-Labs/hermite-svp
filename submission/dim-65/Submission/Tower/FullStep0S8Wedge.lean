import Submission.Tower.FullStep0UVec16Top

/-!
# Step 0 `S8` Core-10 `hRtop_le` & Rank-`r` Wedge Bounds (`FullStep0S8Wedge`)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Wide Core-10 `hRtop_le` Wrappers (`G k ≤ 2^80`, `gsSqQ ≤ 2^213`)
-- =====================================================================

theorem step0_aBound28_lt_10100 : ∀ r < 28, aBound28_136 r < 10100 := by
  have h : (List.range 28).all (fun i => decide (aBound28_136 i < 10100)) = true := by decide
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))

private theorem s8m_core10_abound28_real {m : Nat} (hm11 : 11 ≤ m) (hm28 : m ≤ 28) :
    (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 ≤
    ((aBound28_136 (m - 1) : ℝ) / 1000) ^ 2 := by
  have hnat : 1001001 * 1000001 * (hmCeil100k 10 * hmCeil100k m * coreProdNum m) ^ 2 ≤
      (aBound28_136 (m - 1)) ^ 2 * 10 ^ 26 * (coreProdDen m) ^ 2 := by
    have h := List.all_eq_true.mp check_core10_abound28_all (m - 11) (List.mem_range.mpr (by omega))
    rw [show 11 + (m - 11) = m by omega] at h
    exact of_decide_eq_true h
  have hR : (1001001 * 1000001 : ℝ) * ((hmCeil100k 10 : ℝ) * (hmCeil100k m : ℝ) * (coreProdNum m : ℝ)) ^ 2 ≤
      (aBound28_136 (m - 1) : ℝ) ^ 2 * (10 : ℝ) ^ 26 * (coreProdDen m : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hP : (coreProd1M m : ℝ) = (coreProdNum m : ℝ) / (coreProdDen m : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (coreProd1M_eq_div (by omega : 10 ≤ m))
    simpa only [Rat.cast_div, Rat.cast_natCast] using this
  have hden_pos : (0 : ℝ) < (coreProdDen m : ℝ) := by
    exact_mod_cast (by unfold coreProdDen; exact pow_pos (by decide) _)
  rw [hP]
  have hrew : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((hmCeil100k 10 : ℝ) / 100000 * ((hmCeil100k m : ℝ) / 100000) * ((coreProdNum m : ℝ) / (coreProdDen m : ℝ))) ^ 2 =
      ((1001001 * 1000001 : ℝ) * ((hmCeil100k 10 : ℝ) * (hmCeil100k m : ℝ) * (coreProdNum m : ℝ)) ^ 2) /
      ((10 : ℝ) ^ 32 * (coreProdDen m : ℝ) ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [hrew, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (1000 : ℝ) ^ 2)
  linarith only [hmul]

private theorem s8m_core10_primal_ratio {k a q r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k)
    (hlov10 : ∀ i (hi : i + 1 < 10), gsSqQ B (a + i) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + i + 1) (by omega))
    (hcore10 : gsSq (rowToCol B) a ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / 10))
    (hsuff : ∀ m, 11 ≤ m → m ≤ q →
      (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (m - 1))) :
    (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) ≤
      ((aBound28_136 r : ℝ) / 1000) ^ 2 := by
  by_cases hr10 : r < 10
  · have hchk : (List.range 16).all (fun i =>
        decide (1001001 * 1000001 * 136 ^ i ≤ (aBound16_136 i) ^ 2 * 10 ^ 6 * 100 ^ i)) = true := by decide
    have hsiegel : (gsSqQ B a (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
      have h1 := step0_siegel_ratio_le (B := B) (a := a) (b := a + 10) (by omega) (fun i hi hai => by
        have := hlov10 (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a) (v := a + r) le_rfl (by omega) (by omega)
      have h1R := Rat.cast_le (K := ℝ).mpr h1; push_cast at h1R
      simpa only [show a + r - a = r by omega] using h1R
    have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet (a + r) (by omega)).2.1
    have hdiv : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := (div_le_iff₀ hgsr).mpr hsiegel
    rw [aBound28_eq_16_of_lt_10 hr10]
    have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
    calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ))
        ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
          rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
              ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hc]
  · set m := r + 1
    have hm11 : 11 ≤ m := by omega
    have hmq : m ≤ q := by omega
    let P : Nat → ℝ := fun t => (∏ i ∈ Finset.range t, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (t : ℝ))
    have hgs_pos : ∀ i < q, 0 < gsSq (rowToCol B) (a + i) := fun i hi => by
      rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
      exact_mod_cast (bStar_props B hdet (a + i) (by omega)).2.1
    have hP_pos : ∀ t, 1 ≤ t → t ≤ q → 0 < P t := fun t ht1 htq =>
      Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hgs_pos i (by have := Finset.mem_range.mp hi; omega)) _
    have hdrop : ∀ j, 11 ≤ j → j ≤ q → P (j - 1) ≤ ((coreRoot1M j : ℝ) / 1000000) ^ 2 * P j := fun j hj1 hjq => by
      have hsj := hsuff j hj1 hjq
      have hsplit : ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + i) =
          (∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + i)) * gsSq (rowToCol B) (a + (j - 1)) := by
        have := Finset.prod_range_succ (fun i => gsSq (rowToCol B) (a + i)) (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
      have hPj_pow : P j ^ j = ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hgs_pos i (by have := Finset.mem_range.mp hi; omega)).le),
            one_div_mul_cancel hj_pos.ne', Real.rpow_one]
      have hPjm1_pow : P (j - 1) ^ (j - 1) = ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hgs_pos i (by have := Finset.mem_range.mp hi; omega)).le),
            one_div_mul_cancel hj1_pos.ne', Real.rpow_one]
      have hpow_le : P (j - 1) ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * P j ^ (j - 1) := by
        have h1 : P (j - 1) ^ (j - 1) * gsSq (rowToCol B) (a + (j - 1)) = P j * P j ^ (j - 1) := by
          rw [hPjm1_pow, ← hsplit, ← hPj_pow]; conv_rhs => rw [← pow_succ']; rw [show j - 1 + 1 = j by omega]
        have h2 : P j * P j ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (j - 1)) * P j ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hsj (pow_nonneg (hP_pos j (by omega) hjq).le _)
        exact le_of_mul_le_mul_right (by linarith only [h1, h2]) (hgs_pos (j - 1) (by omega))
      have hrt := Real.rpow_le_rpow (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((j - 1 : Nat) : ℝ))
      rw [← Real.rpow_natCast (P (j - 1)), ← Real.rpow_mul (hP_pos (j - 1) (by omega) (by omega)).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (pow_nonneg (hP_pos j (by omega) hjq).le _),
          ← Real.rpow_natCast (P j), ← Real.rpow_mul (hP_pos j (by omega) hjq).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one] at hrt
      have hh_sq : (((hmCeil100k j : ℝ) / 100000) ^ 2) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ)) =
          (((hmCeil100k j : ℝ) / 100000) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((hmCeil100k j : ℝ) / 100000), ← Real.rpow_mul (by positivity),
            mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [hh_sq] at hrt
      exact hrt.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (step0_hmCeil_root_le hj1 (by omega)) 2) (hP_pos j (by omega) hjq).le)
    have htele : ∀ t, 10 ≤ t → t ≤ q → P 10 ≤ (coreProd1M t : ℝ) ^ 2 * P t := by
      intro t ht10 htq; induction t with
      | zero => omega
      | succ t ih =>
        by_cases h10 : t = 9
        · subst h10
          have hemp : coreProd1M 10 = 1 := by unfold coreProd1M; simp only [show Finset.Icc 11 10 = ∅ by decide, Finset.prod_empty]
          rw [hemp, Rat.cast_one, one_pow, one_mul]
        · have h1 := ih (by omega) (by omega); have h2 := hdrop (t + 1) (by omega) htq
          have hprod_eq : coreProd1M (t + 1) = coreProd1M t * ((coreRoot1M (t + 1) : ℚ) / 1000000) := by
            unfold coreProd1M
            rw [show Finset.Icc 11 (t + 1) = insert (t + 1) (Finset.Icc 11 t) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          calc P 10 ≤ (coreProd1M t : ℝ) ^ 2 * P t := h1
            _ ≤ (coreProd1M t : ℝ) ^ 2 * (((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * P (t + 1)) :=
                mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_cancel] using h2) (sq_nonneg _)
            _ = (coreProd1M (t + 1) : ℝ) ^ 2 * P (t + 1) := by rw [hprod_eq]; push_cast; ring
    have hgs0 : gsSq (rowToCol B) a = (gsSqQ B a (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hdet (by omega)
    have hgsr : gsSq (rowToCol B) (a + r) = (gsSqQ B (a + r) (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hdet (by omega)
    have hrat_core : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 := by
      rw [← hgs0, ← hgsr, div_le_iff₀ (hgs_pos r hr)]
      have h1 : P 10 ≤ (coreProd1M m : ℝ) ^ 2 * P m := htele m (by omega) hmq
      have h2 : P m ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + r) := by
        simpa only [show m - 1 = r by omega] using hsuff m hm11 hmq
      calc gsSq (rowToCol B) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * P 10 := hcore10
        _ ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * ((coreProd1M m : ℝ) ^ 2 * (((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + r))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hrat_core (by norm_num)).trans (by simpa only [show m - 1 = r by omega] using s8m_core10_abound28_real hm11 (by omega))

/-- Wide Core-10 primal `hRtop_le` (`G k ≤ 2^80`, `gsSqQ ∈ [2^{-100}, 2^{213}]`, zero `hlow`). -/
theorem step0_rtop_core10_primal_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hlov10 : ∀ r (hr : r + 1 < 10), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega))
    (hcore10 : gsSq (rowToCol B) a ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / 10))
    (hsuff : ∀ m, 11 ≤ m → m ≤ q →
      (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (m - 1))) :
    (∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound28_136 r : ℝ) / 1000) ∧
    (∀ r (hr : r < q), gsSqQ B a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega)) := by
  have hrat : ∀ r (hr : r < q), (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) ≤ ((aBound28_136 r : ℝ) / 1000) ^ 2 :=
    fun r hr => s8m_core10_primal_ratio hchol.hdet hq17 hq28 hr haq hlov10 hcore10 hsuff
  refine ⟨fun r hr => step0_sqrt_rtop_wide (by omega) hq28 hr haq hk65 hchol hG_le hgs_le hgs_lb (by positivity) (hrat r hr),
    fun r hr => ?_⟩
  have h1 := hrat r hr
  have hab : ((aBound28_136 r : ℝ) / 1000) ^ 2 ≤ (2 : ℝ) ^ 13 := by
    have hlt : (aBound28_136 r : ℝ) ≤ 10100 := by exact_mod_cast (step0_aBound28_lt_10100 r (by omega)).le
    have h2 : ((aBound28_136 r : ℝ) / 1000) ^ 2 ≤ (10100 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlt (by norm_num)) 2
    linarith only [h2, (by norm_num : (10100 / 1000 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 13)]
  have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hgsa : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet a (by omega)).2.1
  have hdiv : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤ (2 : ℝ) ^ 13 := by
    have hfac : (1 : ℝ) ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) := by norm_num
    have hle := mul_le_mul_of_nonneg_right hfac (div_nonneg hgsa.le hgsr.le)
    rw [one_mul] at hle; exact hle.trans (h1.trans hab)
  have hR : (gsSqQ B a (by omega) : ℝ) ≤ (2 : ℝ) ^ 13 * (gsSqQ B (a + r) (by omega) : ℝ) := (div_le_iff₀ hgsr).mp hdiv
  exact_mod_cast hR

private theorem s8m_core10_dual_ratio {k a q r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k)
    (hlov10 : ∀ i (hi : i + 1 < 10),
      gsSqQ B (a + (q - 10) + i) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + (q - 10) + i + 1) (by omega))
    (hcore10 : (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1)))
    (hpref : ∀ m, 11 ≤ m → m ≤ q →
      gsSq (rowToCol B) (a + (q - m)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 *
          (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + (q - m) + i)) ^ ((1 : ℝ) / (m : ℝ))) :
    (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) ≤
      ((aBound28_136 r : ℝ) / 1000) ^ 2 := by
  by_cases hr10 : r < 10
  · have hchk : (List.range 16).all (fun i =>
        decide (1001001 * 1000001 * 136 ^ i ≤ (aBound16_136 i) ^ 2 * 10 ^ 6 * 100 ^ i)) = true := by decide
    have hsiegel : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
      have h1 := step0_siegel_ratio_le (B := B) (a := a + (q - 10)) (b := a + q) (by omega) (fun i hi hai => by
        have := hlov10 (i - (a + (q - 10))) (by omega)
        simpa only [show a + (q - 10) + (i - (a + (q - 10))) = i by omega,
          show i + 1 = a + (q - 10) + (i - (a + (q - 10))) + 1 by omega] using this)
        (u := a + (q - 1 - r)) (v := a + (q - 1)) (by omega) (by omega) (by omega)
      have h1R := Rat.cast_le (K := ℝ).mpr h1; push_cast at h1R
      simpa only [show a + (q - 1) - (a + (q - 1 - r)) = r by omega] using h1R
    have hgsq : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet (a + (q - 1)) (by omega)).2.1
    have hdiv : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := (div_le_iff₀ hgsq).mpr hsiegel
    rw [aBound28_eq_16_of_lt_10 hr10]
    have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
    calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
          ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ))
        ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
          rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
              ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hc]
  · set m := r + 1
    have hm11 : 11 ≤ m := by omega
    have hmq : m ≤ q := by omega
    let P : Nat → ℝ := fun t => (∏ i ∈ Finset.range t, gsSq (rowToCol B) (a + (q - t) + i)) ^ ((1 : ℝ) / (t : ℝ))
    have hgs_pos : ∀ i < q, 0 < gsSq (rowToCol B) (a + i) := fun i hi => by
      rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
      exact_mod_cast (bStar_props B hdet (a + i) (by omega)).2.1
    have hP_pos : ∀ t, 1 ≤ t → t ≤ q → 0 < P t := fun t ht1 htq =>
      Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => by
        have := Finset.mem_range.mp hi; simpa only [Nat.add_assoc] using hgs_pos (q - t + i) (by omega)) _
    have hdrop : ∀ j, 11 ≤ j → j ≤ q → P j ≤ ((coreRoot1M j : ℝ) / 1000000) ^ 2 * P (j - 1) := fun j hj1 hjq => by
      have hpr := hpref j hj1 hjq
      have hsplit : ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + (q - j) + i) =
          gsSq (rowToCol B) (a + (q - j)) * ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + (q - (j - 1)) + i) := by
        have h1 := Finset.prod_range_succ' (fun i => gsSq (rowToCol B) (a + (q - j) + i)) (j - 1)
        rw [show j - 1 + 1 = j by omega, Nat.add_zero] at h1
        rw [h1, mul_comm]; congr 1; exact Finset.prod_congr rfl fun i _ => by congr 1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
      have hPj_pow : P j ^ j = ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + (q - j) + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => by
          have := Finset.mem_range.mp hi; simpa only [Nat.add_assoc] using (hgs_pos (q - j + i) (by omega)).le),
          one_div_mul_cancel hj_pos.ne', Real.rpow_one]
      have hPjm1_pow : P (j - 1) ^ (j - 1) = ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + (q - (j - 1)) + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => by
          have := Finset.mem_range.mp hi; simpa only [Nat.add_assoc] using (hgs_pos (q - (j - 1) + i) (by omega)).le),
          one_div_mul_cancel hj1_pos.ne', Real.rpow_one]
      have hpow_le : P j ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * P (j - 1) ^ (j - 1) := by
        have h1 : P j * P j ^ (j - 1) = gsSq (rowToCol B) (a + (q - j)) * P (j - 1) ^ (j - 1) := by
          rw [← pow_succ', show j - 1 + 1 = j by omega, hPj_pow, hsplit, hPjm1_pow]
        have h2 : gsSq (rowToCol B) (a + (q - j)) * P (j - 1) ^ (j - 1) ≤
            ((hmCeil100k j : ℝ) / 100000) ^ 2 * P j * P (j - 1) ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hpr (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _)
        exact le_of_mul_le_mul_left (by linarith only [h1, h2]) (hP_pos j (by omega) hjq)
      have hrt := Real.rpow_le_rpow (pow_nonneg (hP_pos j (by omega) hjq).le _) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((j - 1 : Nat) : ℝ))
      rw [← Real.rpow_natCast (P j), ← Real.rpow_mul (hP_pos j (by omega) hjq).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _),
          ← Real.rpow_natCast (P (j - 1)), ← Real.rpow_mul (hP_pos (j - 1) (by omega) (by omega)).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one] at hrt
      have hh_sq : (((hmCeil100k j : ℝ) / 100000) ^ 2) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ)) =
          (((hmCeil100k j : ℝ) / 100000) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((hmCeil100k j : ℝ) / 100000), ← Real.rpow_mul (by positivity),
            mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [hh_sq] at hrt
      exact hrt.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (step0_hmCeil_root_le hj1 (by omega)) 2)
        (hP_pos (j - 1) (by omega) (by omega)).le)
    have htele : ∀ t, 10 ≤ t → t ≤ q → P t ≤ (coreProd1M t : ℝ) ^ 2 * P 10 := by
      intro t ht10 htq; induction t with
      | zero => omega
      | succ t ih =>
        by_cases h10 : t = 9
        · subst h10
          have hemp : coreProd1M 10 = 1 := by unfold coreProd1M; simp only [show Finset.Icc 11 10 = ∅ by decide, Finset.prod_empty]
          rw [hemp, Rat.cast_one, one_pow, one_mul]
        · have h1 := ih (by omega) (by omega); have h2 := hdrop (t + 1) (by omega) htq
          have hprod_eq : coreProd1M (t + 1) = coreProd1M t * ((coreRoot1M (t + 1) : ℚ) / 1000000) := by
            unfold coreProd1M
            rw [show Finset.Icc 11 (t + 1) = insert (t + 1) (Finset.Icc 11 t) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          calc P (t + 1) ≤ ((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * P t := by simpa only [Nat.add_sub_cancel] using h2
            _ ≤ ((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * ((coreProd1M t : ℝ) ^ 2 * P 10) :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = (coreProd1M (t + 1) : ℝ) ^ 2 * P 10 := by rw [hprod_eq]; push_cast; ring
    have hgsr : gsSq (rowToCol B) (a + (q - 1 - r)) = (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hdet (by omega)
    have hgsq : gsSq (rowToCol B) (a + (q - 1)) = (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hdet (by omega)
    have hrat_core : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 := by
      rw [← hgsr, ← hgsq, div_le_iff₀ (hgs_pos (q - 1) (by omega))]
      have h1 : P m ≤ (coreProd1M m : ℝ) ^ 2 * P 10 := htele m (by omega) hmq
      have h2 : gsSq (rowToCol B) (a + (q - 1 - r)) ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * P m := by
        dsimp only [P]
        simpa only [show q - m = q - 1 - r by omega] using hpref m hm11 hmq
      calc gsSq (rowToCol B) (a + (q - 1 - r)) ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * P m := h2
        _ ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * ((coreProd1M m : ℝ) ^ 2 * (((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1)))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcore10 (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hrat_core (by norm_num)).trans (by simpa only [show m - 1 = r by omega] using s8m_core10_abound28_real hm11 (by omega))

/-- Wide Core-10 dual `hRtop_le` + `hgs_rat_last ≤ 1000` (`G k ≤ 2^80`, `gsSqQ ∈ [2^{-100}, 2^{213}]`). -/
theorem step0_rtop_core10_dual_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hlov10 : ∀ r (hr : r + 1 < 10),
      gsSqQ B (a + (q - 10) + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + (q - 10) + r + 1) (by omega))
    (hcore10 : (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1)))
    (hpref : ∀ m, 11 ≤ m → m ≤ q →
      gsSq (rowToCol B) (a + (q - m)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 *
          (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + (q - m) + i)) ^ ((1 : ℝ) / (m : ℝ))) :
    (∀ r < q, Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤
      (aBound28_136 r : ℝ) / 1000) ∧
    (∀ l (hl : l < q), gsSqQ B (a + l) (by omega) ≤ (1000 : ℚ) * gsSqQ B (a + (q - 1)) (by omega)) := by
  have hrat : ∀ r (hr : r < q), (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) ≤ ((aBound28_136 r : ℝ) / 1000) ^ 2 :=
    fun r hr => s8m_core10_dual_ratio hchol.hdet hq17 hq28 hr haq hlov10 hcore10 hpref
  have hrl1000 : ∀ r (hr : r < q), gsSqQ B (a + (q - 1 - r)) (by omega) ≤ (1000 : ℚ) * gsSqQ B (a + (q - 1)) (by omega) := fun r hr => by
    have h1 := hrat r hr
    have hab : ((aBound28_136 r : ℝ) / 1000) ^ 2 ≤ 1000 := by
      have hlt : (aBound28_136 r : ℝ) ≤ 10100 := by exact_mod_cast (step0_aBound28_lt_10100 r (by omega)).le
      have h2 : ((aBound28_136 r : ℝ) / 1000) ^ 2 ≤ (10100 / 1000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlt (by norm_num)) 2
      linarith only [h2, (by norm_num : (10100 / 1000 : ℝ) ^ 2 ≤ 1000)]
    have hgsq : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
    have hgsr : (0 : ℝ) < (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1 - r)) (by omega)).2.1
    have hdiv : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ 1000 := by
      have hfac : (1 : ℝ) ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) := by norm_num
      have hle := mul_le_mul_of_nonneg_right hfac (div_nonneg hgsr.le hgsq.le)
      rw [one_mul] at hle; exact hle.trans (h1.trans hab)
    have hR : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) ≤ (1000 : ℝ) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := (div_le_iff₀ hgsq).mp hdiv
    exact_mod_cast hR
  refine ⟨fun r hr => step0_sqrt_dualRTop_wide (by omega) hq28 hr haq hk65 hchol hG_le hgs_le hgs_lb
    ((hrl1000 r hr).trans (mul_le_mul_of_nonneg_right (by norm_num) (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1.le))
    (by positivity) (hrat r hr), fun l hl => ?_⟩
  simpa only [show q - 1 - (q - 1 - l) = l by omega] using hrl1000 (q - 1 - l) (by omega)

-- =====================================================================
-- Section 2: Elementary `r × r` Wedge-Product / Sublattice Determinant Bounds
-- =====================================================================

/-- Rank-1 update increases determinant of any symmetric positive-definite `ℚ` matrix
(5-line block determinant identity via `Matrix.det_fromBlocks₁₁` and `Matrix.det_fromBlocks₂₂`). -/
private theorem s8m_det_add_rankOne_ge {r : Nat} {A : Matrix (Fin r) (Fin r) ℚ}
    (hSym : A.transpose = A) (hPd : ∀ v : Fin r → ℚ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet_pos : 0 < A.det) (w : Fin r → ℚ) {d : ℚ} (hd : 0 ≤ d) :
    let A' := A + d • Matrix.vecMulVec w w
    A.det ≤ A'.det ∧ A'.transpose = A' ∧ (∀ v : Fin r → ℚ, v ≠ 0 → 0 < dotProduct v (A'.mulVec v)) := by
  intro A'
  have hSym' : A'.transpose = A' := by
    dsimp only [A']; ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show A j i = A.transpose i j from rfl, hSym]; ring
  have hPd' : ∀ v : Fin r → ℚ, v ≠ 0 → 0 < dotProduct v (A'.mulVec v) := fun v hv => by
    have h1 := hPd v hv
    have h2 : dotProduct v (A'.mulVec v) = dotProduct v (A.mulVec v) + d * (dotProduct v w) ^ 2 := by
      dsimp only [A', dotProduct, Matrix.mulVec]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_add]
      congr 1
      calc ∑ i : Fin r, v i * ∑ j : Fin r, d * (w i * w j) * v j
          = ∑ i : Fin r, ∑ j : Fin r, d * ((v i * w i) * (v j * w j)) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = d * (∑ i : Fin r, v i * w i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [h2]; nlinarith only [h1, hd, sq_nonneg (dotProduct v w)]
  have hdet_le : A.det ≤ A'.det := by
    let B : Matrix (Fin r) (Fin 1) ℚ := Matrix.of fun i _ => w i
    let C : Matrix (Fin 1) (Fin r) ℚ := Matrix.of fun _ j => -(d * w j)
    let M : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℚ := Matrix.fromBlocks A B C 1
    have hM2 : M.det = A'.det := by
      let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℚ) := invertibleOne
      have h := Matrix.det_fromBlocks₂₂ A B C (1 : Matrix (Fin 1) (Fin 1) ℚ)
      rw [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one] at h
      have hsub : A - B * C = A' := by
        ext i j; dsimp only [A', B, C]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        ring
      rw [hsub] at h; exact h
    have hM1 : M.det = A.det * (1 + d * dotProduct w (A⁻¹.mulVec w)) := by
      let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      have h := Matrix.det_fromBlocks₁₁ A B C (1 : Matrix (Fin 1) (Fin 1) ℚ)
      rw [h, Matrix.invOf_eq_nonsing_inv]; congr 1
      rw [Matrix.det_fin_one]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, C, B, Matrix.of_apply]
      unfold Matrix.mulVec dotProduct
      simp_rw [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
      congr 1; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (by ring)
    have hquad_nn : 0 ≤ dotProduct w (A⁻¹.mulVec w) := by
      have hAv : A.mulVec (A⁻¹.mulVec w) = w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_pos.ne'), Matrix.one_mulVec]
      have hdot_sym : ∀ v : Fin r → ℚ, dotProduct (A.mulVec v) v = dotProduct v (A.mulVec v) := fun v => by
        unfold Matrix.mulVec dotProduct
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [show A j i = A.transpose i j from rfl, hSym]; ring
      have hdot : dotProduct w (A⁻¹.mulVec w) = dotProduct (A⁻¹.mulVec w) (A.mulVec (A⁻¹.mulVec w)) :=
        (congrArg (fun u => dotProduct u (A⁻¹.mulVec w)) hAv.symm).trans (hdot_sym (A⁻¹.mulVec w))
      rw [hdot]
      by_cases hv : A⁻¹.mulVec w = 0
      · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
      · exact (hPd _ hv).le
    have hdet_eq : A'.det = A.det * (1 + d * dotProduct w (A⁻¹.mulVec w)) := hM2.symm.trans hM1
    have hdq : 0 ≤ d * dotProduct w (A⁻¹.mulVec w) := mul_nonneg hd hquad_nn
    nlinarith only [hdet_eq, hdet_pos, hdq]
  exact ⟨hdet_le, hSym', hPd'⟩

/-- Column-expansion identity for `(C * U).det` (proves BOTH nonzero minor existence AND
maximality cancellation for lower-triangular `U`!). -/
private theorem s8m_det_mul_eq_sum_submatrix {r n : Nat} (C : Matrix (Fin r) (Fin n) ℚ) (U : Matrix (Fin n) (Fin r) ℚ) :
    (C * U).det = ∑ s : Fin r → Fin n, (∏ v : Fin r, U (s v) v) * (C.submatrix id s).det := by
  have h1 : (C * U).det = ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : Int) : ℚ) *
      ∑ s : Fin r → Fin n, ∏ v : Fin r, C (σ v) (s v) * U (s v) v := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; congr 1
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun v t => C (σ v) t * U t v)
  rw [h1]
  calc ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : Int) : ℚ) * ∑ s : Fin r → Fin n, ∏ v : Fin r, C (σ v) (s v) * U (s v) v
      = ∑ σ : Equiv.Perm (Fin r), ∑ s : Fin r → Fin n, ((Equiv.Perm.sign σ : Int) : ℚ) * ∏ v : Fin r, C (σ v) (s v) * U (s v) v :=
        Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
    _ = ∑ s : Fin r → Fin n, ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : Int) : ℚ) * ((∏ v : Fin r, C (σ v) (s v)) * (∏ v : Fin r, U (s v) v)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => by rw [Finset.prod_mul_distrib]
    _ = ∑ s : Fin r → Fin n, (∏ v : Fin r, U (s v) v) * (C.submatrix id s).det := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]; simp only [Matrix.submatrix_apply, id_eq]; ring

/-- Any `r` rows of an invertible `n × n` matrix have a nonzero `r × r` minor. -/
private theorem s8m_exists_nonzero_minor {r n : Nat} (hrn : r ≤ n) (W : Matrix (Fin n) (Fin n) ℚ) (hW : W.det ≠ 0) :
    let C : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun u t => W ⟨u.val, by omega⟩ t
    ∃ f : Fin r ↪o Fin n, (C.submatrix id f).det ≠ 0 := by
  intro C
  let Y : Matrix (Fin n) (Fin r) ℚ := Matrix.of fun t v => W⁻¹ t ⟨v.val, by omega⟩
  have hCY : C * Y = 1 := by
    ext u v; dsimp only [C, Y]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW)) ⟨u.val, by omega⟩) ⟨v.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
    · rw [ite_eq_right (fun h => huv (Fin.ext (by simpa only using congrArg Fin.val h))), ite_eq_right huv]
  have hdet1 : (C * Y).det = 1 := by rw [hCY, Matrix.det_one]
  rw [s8m_det_mul_eq_sum_submatrix] at hdet1
  have hex : ∃ s : Fin r → Fin n, (C.submatrix id s).det ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ s : Fin r → Fin n, (∏ v : Fin r, Y (s v) v) * (C.submatrix id s).det = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hall s, mul_zero]
    rw [h0] at hdet1; exact zero_ne_one hdet1
  obtain ⟨s, hs⟩ := hex
  have hinj : Function.Injective s := by
    intro i j hij; by_contra hne
    exact hs (Matrix.det_zero_of_column_eq hne fun u => by simp only [Matrix.submatrix_apply, hij])
  set S : Finset (Fin n) := Finset.univ.image s
  have hcard : S.card = r := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let f : Fin r ↪o Fin n := S.orderEmbOfFin hcard
  have hmem : ∀ v : Fin r, s v ∈ S := fun v => Finset.mem_image_of_mem s (Finset.mem_univ v)
  have hsurj : ∀ t ∈ S, ∃ v : Fin r, f v = t := fun t ht => by
    have h := Finset.range_orderEmbOfFin S hcard
    have ht' : t ∈ Set.range f := by rwa [h]
    exact ht'
  choose g hg using fun v : Fin r => hsurj (s v) (hmem v)
  have hg_inj : Function.Injective g := fun i j hij => hinj (by rw [← hg i, ← hg j, hij])
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  have hsub : C.submatrix id s = (C.submatrix id f).submatrix id σ := by
    ext u v; simp only [Matrix.submatrix_apply, id_eq, σ, Equiv.ofBijective_apply, hg v]
  refine ⟨f, fun hf0 => hs ?_⟩
  rw [hsub, Matrix.det_permute', hf0, mul_zero]

/-- `R * diag d * Rᵀ` has determinant at least `(det (R.submatrix id f))^2 * ∏ d(f u)`. -/
private theorem s8m_det_gram_ge_minor {r n : Nat} (R : Matrix (Fin r) (Fin n) ℚ) (d : Fin n → ℚ)
    (hd : ∀ t, 0 < d t) (f : Fin r ↪o Fin n) (hf : (R.submatrix id f).det ≠ 0) :
    ((R.submatrix id f).det) ^ 2 * (∏ u : Fin r, d (f u)) ≤ (R * Matrix.diagonal d * R.transpose).det := by
  let A0 : Matrix (Fin r) (Fin r) ℚ := (R.submatrix id f) * Matrix.diagonal (fun u => d (f u)) * (R.submatrix id f).transpose
  have hA0_det : A0.det = ((R.submatrix id f).det) ^ 2 * (∏ u : Fin r, d (f u)) := by
    dsimp only [A0]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]; ring
  have hA0_pos : 0 < A0.det := by
    rw [hA0_det]; exact mul_pos (sq_pos_of_ne_zero hf) (Finset.prod_pos fun u _ => hd (f u))
  have hA0_sym : A0.transpose = A0 := by
    dsimp only [A0]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hA0_pd : ∀ v : Fin r → ℚ, v ≠ 0 → 0 < dotProduct v (A0.mulVec v) := fun v hv => by
    let z : Fin r → ℚ := (R.submatrix id f).transpose.mulVec v
    have hz : z ≠ 0 := fun h0 => by
      have hdetT : (R.submatrix id f).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hinv := congrArg ((R.submatrix id f).transpose⁻¹.mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hv hinv
    have hdot : dotProduct v (A0.mulVec v) = ∑ u : Fin r, d (f u) * z u ^ 2 := by
      dsimp only [A0, z]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      unfold dotProduct
      exact Finset.sum_congr rfl fun u _ => by rw [Matrix.mulVec_diagonal]; ring
    rw [hdot]
    obtain ⟨u0, hu0⟩ : ∃ u0 : Fin r, z u0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    exact Finset.sum_pos' (fun u _ => mul_nonneg (hd (f u)).le (sq_nonneg _))
      ⟨u0, Finset.mem_univ _, mul_pos (hd (f u0)) (sq_pos_of_ne_zero hu0)⟩
  let S_rest : Finset (Fin n) := Finset.univ \ Finset.univ.image f
  have hstep : ∀ T : Finset (Fin n),
      let M := A0 + ∑ t ∈ T, d t • Matrix.vecMulVec (fun u => R u t) (fun u => R u t)
      A0.det ≤ M.det ∧ M.transpose = M ∧ (∀ v : Fin r → ℚ, v ≠ 0 → 0 < dotProduct v (M.mulVec v)) := by
    intro T; induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, add_zero]; exact ⟨le_rfl, hA0_sym, hA0_pd⟩
    | @insert t T' ht ih =>
      obtain ⟨hdet_ih, hsym_ih, hpd_ih⟩ := ih
      have hrew : A0 + ∑ x ∈ insert t T', d x • Matrix.vecMulVec (fun u => R u x) (fun u => R u x) =
          (A0 + ∑ x ∈ T', d x • Matrix.vecMulVec (fun u => R u x) (fun u => R u x)) +
          d t • Matrix.vecMulVec (fun u => R u t) (fun u => R u t) := by
        rw [Finset.sum_insert ht]; abel
      dsimp only; rw [hrew]
      obtain ⟨h1, h2, h3⟩ := s8m_det_add_rankOne_ge hsym_ih hpd_ih (lt_of_lt_of_le hA0_pos hdet_ih)
        (fun u => R u t) (hd t).le
      exact ⟨hdet_ih.trans h1, h2, h3⟩
  have hsplit : R * Matrix.diagonal d * R.transpose =
      A0 + ∑ t ∈ S_rest, d t • Matrix.vecMulVec (fun u => R u t) (fun u => R u t) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, A0, Matrix.submatrix_apply, id_eq]
    have hL : ∑ t : Fin n, (∑ t' : Fin n, R i t' * if t' = t then d t' else 0) * R j t =
        ∑ t : Fin n, d t * (R i t * R j t) := Finset.sum_congr rfl fun t _ => by
      rw [Finset.sum_eq_single t]
      · simp only [↓reduceIte]; ring
      · intro t' _ hne; rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hA : ∑ u : Fin r, (∑ u' : Fin r, R i (f u') * if u' = u then d (f u') else 0) * R j (f u) =
        ∑ t ∈ Finset.univ.image f, d t * (R i t * R j t) := by
      rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]; ring
        · intro u' _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ u) h
    rw [hL, hA, ← Finset.sum_union (Finset.disjoint_sdiff)]
    have hun : Finset.univ.image f ∪ S_rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [hun]
  rw [hsplit, ← hA0_det]
  exact (hstep S_rest).1

/-- **Rank-`r` Sublattice Gram-Schmidt Determinant Lower Bound (`step0_wedge_prod_ge_of_subBlock`):**
For ANY full-rank `B0, B` agreeing on `< a` with `B[a .. a+n)` in `span_ℤ(B0[0 .. a+n-1])` and `r ≤ n`,
there exists `f : Fin r ↪o Fin n` with `∏ u < r, gsSqQ B0 (a + f u) ≤ ∏ u < r, gsSqQ B (a + u)`. -/
theorem step0_wedge_prod_ge_of_subBlock {k a n r : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (han : a + n ≤ k) (hrn : r ≤ n)
    (hfixLeft : ∀ i : Fin k, i.val < a → B i = B0 i)
    (hspanBlock : ∀ i : Fin k, a ≤ i.val → i.val < a + n →
      ∃ c : Fin k → Int, (∀ j : Fin k, a + n ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B i col = ∑ j : Fin k, c j * B0 j col) :
    ∃ f : Fin r ↪o Fin n,
      ∏ u : Fin r, gsSqQ B0 (a + (f u).val) (by omega) ≤
        ∏ u : Fin r, gsSqQ B (a + u.val) (by omega) := by
  have hfixL : ∀ l (hl : l < a), bStar B l (by omega) = bStar B0 l (by omega) := by
    intro l; induction l using Nat.strong_induction_on with
    | ind l ihl =>
      intro hl; funext col; rw [bStar, bStar]; dsimp only
      rw [congrFun (hfixLeft ⟨l, by omega⟩ hl) col]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrt : (fun t => (B ⟨l, by omega⟩ t : ℚ)) = fun t => (B0 ⟨l, by omega⟩ t : ℚ) := funext fun t => by
        rw [congrFun (hfixLeft ⟨l, by omega⟩ hl) t]
      rw [ihl u.val u.isLt (by omega), hrt]
  -- Extract block-change matrix W : Fin n → Fin n → Int on [a, a+n)
  have hspan : ∀ i : Fin n, ∃ c : Fin k → Int, (∀ j : Fin k, a + n ≤ j.val → c j = 0) ∧
      ∀ col : Fin k, B ⟨a + i.val, by omega⟩ col = ∑ j : Fin k, c j * B0 j col :=
    fun i => hspanBlock ⟨a + i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  choose cFull hc0 hcFull using hspan
  let W_Z : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => cFull i ⟨a + j.val, by omega⟩
  let W_Q : Matrix (Fin n) (Fin n) ℚ := W_Z.map (Int.cast : Int → ℚ)
  -- Project each B[a + i] orthogonal to B0[0..a-1]: P_i = ∑_s (W_Q * U0)_{i, s} bStar B0 (a + s)
  let U0 : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun s t =>
    if hlt : t.val < s.val then gsMuQ B0 (a + s.val) (a + t.val) (by omega) (by omega)
    else if s = t then 1 else 0
  let Rall : Matrix (Fin n) (Fin n) ℚ := W_Q * U0
  let Lall : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i s =>
    if hlt : s.val < i.val then gsMuQ B (a + i.val) (a + s.val) (by omega) (by omega)
    else if i = s then 1 else 0
  have hP_eq : ∀ i : Fin n, ∀ col : Fin k,
      ∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col =
      ∑ t : Fin n, Rall i t * bStar B0 (a + t.val) (by omega) col := by
    intro i
    -- Both sides equal π_a(B[a + i]) = B[a + i] - ∑_{l < a} gsMuQ B (a+i) l * bStar B0 l
    have hL : ∀ col, ∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col =
        (B ⟨a + i.val, by omega⟩ col : ℚ) -
          ∑ l : Fin a, gsMuQ B (a + i.val) l.val (by omega) (by omega) * bStar B0 l.val (by omega) col := fun col => by
      have hrow := row_eq_bStar_add_sum B (by omega : a + i.val < k) col
      have hsplit : ∑ u : Fin (a + i.val), gsMuQ B (a + i.val) u.val (by omega) (by omega) * bStar B u.val (by omega) col =
          (∑ l : Fin a, gsMuQ B (a + i.val) l.val (by omega) (by omega) * bStar B0 l.val (by omega) col) +
          ∑ s : Fin i.val, gsMuQ B (a + i.val) (a + s.val) (by omega) (by omega) * bStar B (a + s.val) (by omega) col := by
        rw [← Equiv.sum_comp (finSumFinEquiv (m := a) (n := i.val)), Fintype.sum_sum_type]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun l _ => by simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, hfixL l.val l.isLt])
          (Finset.sum_congr rfl fun s _ => by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd])
      have hLsum : ∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col =
          bStar B (a + i.val) (by omega) col +
          ∑ s : Fin i.val, gsMuQ B (a + i.val) (a + s.val) (by omega) (by omega) * bStar B (a + s.val) (by omega) col := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : Lall i i * bStar B (a + i.val) (by omega) col = bStar B (a + i.val) (by omega) col := by
          dsimp only [Lall, Matrix.of_apply]; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl, one_mul]
        rw [hdiag]; congr 1
        calc ∑ s ∈ Finset.univ.erase i, Lall i s * bStar B (a + s.val) (by omega) col
            = ∑ s ∈ (Finset.univ.erase i).filter (fun s : Fin n => s.val < i.val),
                Lall i s * bStar B (a + s.val) (by omega) col := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro s hs hnf
              have hne : s ≠ i := (Finset.mem_erase.mp hs).1
              have hge : ¬s.val < i.val := fun h => hnf (Finset.mem_filter.mpr ⟨hs, h⟩)
              dsimp only [Lall, Matrix.of_apply]; rw [dite_eq_right hge, ite_eq_right hne.symm, zero_mul]
          _ = ∑ s : Fin i.val, gsMuQ B (a + i.val) (a + s.val) (by omega) (by omega) * bStar B (a + s.val) (by omega) col := by
              symm; exact Finset.sum_bij (fun s _ => (⟨s.val, by omega⟩ : Fin n))
                (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, s.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                (fun s hs => ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun s _ => by dsimp only [Lall, Matrix.of_apply]; rw [dite_eq_left s.isLt])
      linarith only [hrow, hsplit, hLsum]
    -- Show LHS - RHS is in span(bStar B0 0..a-1) AND orthogonal to bStar B0 0..a-1 -> zero!
    let diff : Fin k → ℚ := fun col =>
      (∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col) -
      (∑ t : Fin n, Rall i t * bStar B0 (a + t.val) (by omega) col)
    have hdiff_orth : ∀ t : Fin n, gsDot diff (bStar B0 (a + t.val) (by omega)) = 0 := fun t => by
      -- Compute gsDot directly!
      have hdot_L : gsDot (fun col => ∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col)
          (bStar B0 (a + t.val) (by omega)) =
          gsDot (fun col => (B ⟨a + i.val, by omega⟩ col : ℚ)) (bStar B0 (a + t.val) (by omega)) := by
        unfold gsDot; simp_rw [hL, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have hz : ∑ l : Fin a, ∑ col : Fin k,
            gsMuQ B (a + i.val) l.val (by omega) (by omega) * bStar B0 l.val (by omega) col * bStar B0 (a + t.val) (by omega) col = 0 :=
          Finset.sum_eq_zero fun l _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have h := (bStar_props B0 hdet0 (a + t.val) (by omega)).1 l.val (by omega); unfold gsDot at h
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
        rw [hz, sub_zero]
      have hdot_B : gsDot (fun col => (B ⟨a + i.val, by omega⟩ col : ℚ)) (bStar B0 (a + t.val) (by omega)) =
          Rall i t * gsSqQ B0 (a + t.val) (by omega) := by
        unfold gsDot
        have h1 : ∀ col, (B ⟨a + i.val, by omega⟩ col : ℚ) = ∑ j : Fin k, (cFull i j : ℚ) * (B0 j col : ℚ) := fun col => by
          rw [hcFull i col]; simp only [Int.cast_sum, Int.cast_mul]
        simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
        have h2 : ∑ j : Fin k, ∑ col : Fin k, (cFull i j : ℚ) * (B0 j col : ℚ) * bStar B0 (a + t.val) (by omega) col =
            ∑ s : Fin n, W_Q i s * gsDot (fun col => (B0 ⟨a + s.val, by omega⟩ col : ℚ)) (bStar B0 (a + t.val) (by omega)) := by
          calc ∑ j : Fin k, ∑ col : Fin k, (cFull i j : ℚ) * (B0 j col : ℚ) * bStar B0 (a + t.val) (by omega) col
              = ∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.val ∧ j.val < a + n),
                  (cFull i j : ℚ) * gsDot (fun col => (B0 j col : ℚ)) (bStar B0 (a + t.val) (by omega)) := by
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                · exact Finset.sum_congr rfl fun j _ => by simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
                · intro j _ hj; simp_rw [mul_assoc, ← Finset.mul_sum]
                  have hout : j.val < a ∨ a + n ≤ j.val := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj; exact hj
                  rcases hout with hlt | hge
                  · change (cFull i j : ℚ) * gsDot (fun col => (B0 ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B0 (a + t.val) (by omega)) = 0
                    rw [gsDot_row_bStar_of_lt hdet0 (by omega) (by omega), mul_zero]
                  · rw [hc0 i j hge, Int.cast_zero, zero_mul]
            _ = ∑ s : Fin n, W_Q i s * gsDot (fun col => (B0 ⟨a + s.val, by omega⟩ col : ℚ)) (bStar B0 (a + t.val) (by omega)) := by
                symm; exact Finset.sum_bij (fun s _ => (⟨a + s.val, by omega⟩ : Fin k))
                  (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
                  (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  (fun j hj => ⟨⟨j.val - a, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
                    Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
                  (fun s _ => rfl)
        rw [h2]; dsimp only [Rall, Matrix.mul_apply]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc]; congr 1
        dsimp only [U0, Matrix.of_apply]
        by_cases hlt : t.val < s.val
        · rw [dite_eq_left hlt]
          unfold gsDot
          have hrow := row_eq_bStar_add_sum B0 (by omega : a + s.val < k)
          simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
          have h0 : ∑ col : Fin k, bStar B0 (a + s.val) (by omega) col * bStar B0 (a + t.val) (by omega) col = 0 :=
            (bStar_props B0 hdet0 (a + s.val) (by omega)).1 (a + t.val) (by omega)
          rw [h0, zero_add, Finset.sum_eq_single (⟨a + t.val, by omega⟩ : Fin (a + s.val))]
          · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
          · intro u _ hne; simp_rw [mul_assoc, ← Finset.mul_sum]
            have hne' : u.val ≠ a + t.val := fun h => hne (Fin.ext h)
            have horth : ∑ col : Fin k, bStar B0 u.val (by omega) col * bStar B0 (a + t.val) (by omega) col = 0 := by
              rcases (by omega : u.val < a + t.val ∨ a + t.val < u.val) with h1' | h1'
              · have h := (bStar_props B0 hdet0 (a + t.val) (by omega)).1 u.val h1'; unfold gsDot at h
                rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
              · exact (bStar_props B0 hdet0 u.val (by omega)).1 (a + t.val) h1'
            rw [horth, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hlt]
          by_cases heq : s = t
          · subst heq; rw [ite_eq_left rfl, one_mul]; exact gsDot_row_bStar_self hdet0 (by omega)
          · rw [ite_eq_right heq, zero_mul]
            exact gsDot_row_bStar_of_lt hdet0 (by have : s.val ≠ t.val := fun h => heq (Fin.ext h); omega) (by omega)
      have hdot_R : gsDot (fun col => ∑ t' : Fin n, Rall i t' * bStar B0 (a + t'.val) (by omega) col)
          (bStar B0 (a + t.val) (by omega)) = Rall i t * gsSqQ B0 (a + t.val) (by omega) := by
        unfold gsDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        rw [Finset.sum_eq_single t]
        · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
        · intro t' _ hne; simp_rw [mul_assoc, ← Finset.mul_sum]
          have hne' : t'.val ≠ t.val := fun h => hne (Fin.ext h)
          have horth : ∑ col : Fin k, bStar B0 (a + t'.val) (by omega) col * bStar B0 (a + t.val) (by omega) col = 0 := by
            rcases (by omega : t'.val < t.val ∨ t.val < t'.val) with h1' | h1'
            · have h := (bStar_props B0 hdet0 (a + t.val) (by omega)).1 (a + t'.val) (by omega); unfold gsDot at h
              rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
            · exact (bStar_props B0 hdet0 (a + t'.val) (by omega)).1 (a + t.val) (by omega)
          rw [horth, mul_zero]
        · intro h; exact absurd (Finset.mem_univ t) h
      unfold gsDot at hdot_L hdot_B hdot_R ⊢
      dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith only [hdot_L, hdot_B, hdot_R]
    -- Also diff is orthogonal to bStar B0 l for l < a and l ≥ a + n!
    have hdiff_orth_all : ∀ l (hl : l < k), gsDot diff (bStar B0 l hl) = 0 := fun l hl => by
      by_cases hin : a ≤ l ∧ l < a + n
      · have h := hdiff_orth ⟨l - a, by omega⟩
        have hb : bStar B0 l hl = bStar B0 (a + (l - a)) (by omega) := by congr 1; omega
        rw [hb]; exact h
      · unfold gsDot; dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hdot_R : ∑ col : Fin k, (∑ t : Fin n, Rall i t * bStar B0 (a + t.val) (by omega) col) * bStar B0 l hl col = 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun t _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
          have horth : ∑ col : Fin k, bStar B0 (a + t.val) (by omega) col * bStar B0 l hl col = 0 := by
            rcases (by omega : l < a + t.val ∨ a + t.val < l) with h1' | h1'
            · exact (bStar_props B0 hdet0 (a + t.val) (by omega)).1 l h1'
            · have h := (bStar_props B0 hdet0 l hl).1 (a + t.val) h1'; unfold gsDot at h
              rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
          rw [horth, mul_zero]
        have hdot_L : ∑ col : Fin k, (∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col) * bStar B0 l hl col = 0 := by
          rcases (by omega : l < a ∨ a + n ≤ l) with hlt | hge
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun s _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
            have horth : ∑ col : Fin k, bStar B (a + s.val) (by omega) col * bStar B l (by omega) col = 0 :=
              (bStar_props B hdet (a + s.val) (by omega)).1 l (by omega)
            rw [← hfixL l hlt, horth, mul_zero]
          · simp_rw [hL, sub_mul, Finset.sum_sub_distrib]
            have h1 : ∑ col : Fin k, (B ⟨a + i.val, by omega⟩ col : ℚ) * bStar B0 l hl col = 0 := by
              have hbe : ∀ col, (B ⟨a + i.val, by omega⟩ col : ℚ) = ∑ j : Fin k, (cFull i j : ℚ) * (B0 j col : ℚ) := fun col => by
                rw [hcFull i col]; simp only [Int.cast_sum, Int.cast_mul]
              simp_rw [hbe, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
              by_cases hj : a + n ≤ j.val
              · rw [hc0 i j hj, Int.cast_zero, zero_mul]
              · change (cFull i j : ℚ) * gsDot (fun col => (B0 ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B0 l hl) = 0
                rw [gsDot_row_bStar_of_lt hdet0 (by omega) hl, mul_zero]
            have h2 : ∑ col : Fin k, (∑ u : Fin a, gsMuQ B (a + i.val) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col) * bStar B0 l hl col = 0 := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun u _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
              have h := (bStar_props B0 hdet0 l hl).1 u.val (by omega); unfold gsDot at h
              rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
            rw [h1, h2, sub_zero]
        rw [hdot_L, hdot_R, sub_zero]
    -- Since bStar B0 0..k-1 form an orthogonal basis of ℚ^k, diff = 0!
    have hdiff_zero : diff = 0 := by
      -- Every row B0 j is a linear combo of bStar B0, so gsDot diff (B0 j) = 0 -> (Matrix.of B0) * diff = 0 -> diff = 0!
      have hmul0 : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).mulVec diff = 0 := by
        funext j; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        have hrow := row_eq_bStar_add_sum B0 j.isLt
        simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have h1 : ∑ col : Fin k, bStar B0 j.val j.isLt col * diff col = 0 := by
          have := hdiff_orth_all j.val j.isLt; unfold gsDot at this
          rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact this
        have h2 : ∑ u : Fin j.val, ∑ col : Fin k, gsMuQ B0 j.val u.val j.isLt (by omega) * bStar B0 u.val (by omega) col * diff col = 0 :=
          Finset.sum_eq_zero fun u _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have := hdiff_orth_all u.val (by omega); unfold gsDot at this
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, this, mul_zero]
        rw [h1, h2, add_zero]
      have hdetQ : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).det ≠ 0 := by
        have hcast : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).det = ((Matrix.of B0).det : ℚ) := by
          exact (RingHom.map_det (Int.castRingHom ℚ) (Matrix.of B0)).symm
        rw [hcast]; exact_mod_cast hdet0
      have hinv := congrArg ((Matrix.of (fun r c : Fin k => (B0 r c : ℚ)))⁻¹.mulVec) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    intro col
    have h0 := congrFun hdiff_zero col; dsimp only [diff, Pi.zero_apply] at h0; linarith only [h0]
  -- Gram matrix of all n projected rows: Lall * diag(gsSq B) * Lallᵀ = Rall * diag(gsSq B0) * Rallᵀ!
  let dB : Fin n → ℚ := fun s => gsSqQ B (a + s.val) (by omega)
  let d0 : Fin n → ℚ := fun t => gsSqQ B0 (a + t.val) (by omega)
  have hGram_all : Lall * Matrix.diagonal dB * Lall.transpose = Rall * Matrix.diagonal d0 * Rall.transpose := by
    ext i j
    have hLHS : (Lall * Matrix.diagonal dB * Lall.transpose) i j =
        gsDot (fun col => ∑ s : Fin n, Lall i s * bStar B (a + s.val) (by omega) col)
              (fun col => ∑ s : Fin n, Lall j s * bStar B (a + s.val) (by omega) col) := by
      unfold gsDot
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc (Lall * Matrix.diagonal dB * Lall.transpose) i j
          = ∑ s : Fin n, Lall i s * dB s * Lall j s := by
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun s _ => by
              rw [Finset.sum_eq_single s]; · simp only [↓reduceIte]
              · intro s' _ hne; rw [ite_eq_right hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ s) h
        _ = ∑ s : Fin n, ∑ col : Fin k, ∑ s' : Fin n, (Lall i s * bStar B (a + s.val) (by omega) col) * (Lall j s' * bStar B (a + s'.val) (by omega) col) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm, Finset.sum_eq_single s]
            · calc Lall i s * dB s * Lall j s = Lall i s * Lall j s * ∑ col : Fin k, bStar B (a + s.val) (by omega) col * bStar B (a + s.val) (by omega) col := by
                    dsimp only [dB, gsSqQ, gsDot]; ring
                _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
            · intro s' _ hne
              have horth : ∑ col : Fin k, bStar B (a + s.val) (by omega) col * bStar B (a + s'.val) (by omega) col = 0 := by
                have hne' : s.val ≠ s'.val := fun h => hne (Fin.ext h.symm)
                rcases (by omega : s.val < s'.val ∨ s'.val < s.val) with h1' | h1'
                · have h := (bStar_props B hdet (a + s'.val) (by omega)).1 (a + s.val) (by omega); unfold gsDot at h
                  rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
                · exact (bStar_props B hdet (a + s.val) (by omega)).1 (a + s'.val) (by omega)
              calc ∑ col : Fin k, Lall i s * bStar B (a + s.val) (by omega) col * (Lall j s' * bStar B (a + s'.val) (by omega) col)
                  = Lall i s * Lall j s' * ∑ col : Fin k, bStar B (a + s.val) (by omega) col * bStar B (a + s'.val) (by omega) col := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
                _ = 0 := by rw [horth, mul_zero]
            · intro h; exact absurd (Finset.mem_univ s) h
    have hRHS : (Rall * Matrix.diagonal d0 * Rall.transpose) i j =
        gsDot (fun col => ∑ t : Fin n, Rall i t * bStar B0 (a + t.val) (by omega) col)
              (fun col => ∑ t : Fin n, Rall j t * bStar B0 (a + t.val) (by omega) col) := by
      unfold gsDot
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc (Rall * Matrix.diagonal d0 * Rall.transpose) i j
          = ∑ t : Fin n, Rall i t * d0 t * Rall j t := by
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun t _ => by
              rw [Finset.sum_eq_single t]; · simp only [↓reduceIte]
              · intro t' _ hne; rw [ite_eq_right hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ t) h
        _ = ∑ t : Fin n, ∑ col : Fin k, ∑ t' : Fin n, (Rall i t * bStar B0 (a + t.val) (by omega) col) * (Rall j t' * bStar B0 (a + t'.val) (by omega) col) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_comm, Finset.sum_eq_single t]
            · calc Rall i t * d0 t * Rall j t = Rall i t * Rall j t * ∑ col : Fin k, bStar B0 (a + t.val) (by omega) col * bStar B0 (a + t.val) (by omega) col := by
                    dsimp only [d0, gsSqQ, gsDot]; ring
                _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
            · intro t' _ hne
              have horth : ∑ col : Fin k, bStar B0 (a + t.val) (by omega) col * bStar B0 (a + t'.val) (by omega) col = 0 := by
                have hne' : t.val ≠ t'.val := fun h => hne (Fin.ext h.symm)
                rcases (by omega : t.val < t'.val ∨ t'.val < t.val) with h1' | h1'
                · have h := (bStar_props B0 hdet0 (a + t'.val) (by omega)).1 (a + t.val) (by omega); unfold gsDot at h
                  rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
                · exact (bStar_props B0 hdet0 (a + t.val) (by omega)).1 (a + t'.val) (by omega)
              calc ∑ col : Fin k, Rall i t * bStar B0 (a + t.val) (by omega) col * (Rall j t' * bStar B0 (a + t'.val) (by omega) col)
                  = Rall i t * Rall j t' * ∑ col : Fin k, bStar B0 (a + t.val) (by omega) col * bStar B0 (a + t'.val) (by omega) col := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
                _ = 0 := by rw [horth, mul_zero]
            · intro h; exact absurd (Finset.mem_univ t) h
    rw [hLHS, hRHS]; unfold gsDot; exact Finset.sum_congr rfl fun col _ => by dsimp only; rw [hP_eq i col, hP_eq j col]
  -- W_Q is invertible because det(Lall * diag dB * Lallᵀ) > 0!
  have hLall_det : Lall.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Lall (fun i j hij => by
      have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
      dsimp only [Lall, Matrix.of_apply]
      rw [dite_eq_right (by omega), ite_eq_right (Fin.ne_of_lt hij')])]
    exact Finset.prod_eq_one fun i _ => by dsimp only [Lall, Matrix.of_apply]; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hU0_det : U0.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U0 (fun i j hij => by
      have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
      dsimp only [U0, Matrix.of_apply]
      rw [dite_eq_right (by omega), ite_eq_right (Fin.ne_of_lt hij')])]
    exact Finset.prod_eq_one fun i _ => by dsimp only [U0, Matrix.of_apply]; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hW_det_nz : W_Q.det ≠ 0 := fun h0 => by
    have hdet_eq := congrArg Matrix.det hGram_all
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hLall_det, Rall, hU0_det, h0, zero_mul, mul_zero, one_mul, mul_one] at hdet_eq
    have hpos : 0 < ∏ s : Fin n, dB s := Finset.prod_pos fun s _ => (bStar_props B hdet (a + s.val) (by omega)).2.1
    exact hpos.ne' hdet_eq
  -- Restrict to the top r rows!
  let inc : Fin r → Fin n := fun u => ⟨u.val, by omega⟩
  let C_Z : Matrix (Fin r) (Fin n) Int := Matrix.of fun u t => W_Z (inc u) t
  let C_Q : Matrix (Fin r) (Fin n) ℚ := C_Z.map (Int.cast : Int → ℚ)
  let R : Matrix (Fin r) (Fin n) ℚ := C_Q * U0
  let Lr : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun u v => Lall (inc u) (inc v)
  have hGram_r : Lr * Matrix.diagonal (fun u : Fin r => dB (inc u)) * Lr.transpose = R * Matrix.diagonal d0 * R.transpose := by
    ext u v
    have hsub := congrFun (congrFun hGram_all (inc u)) (inc v)
    have hL_eq : (Lr * Matrix.diagonal (fun u : Fin r => dB (inc u)) * Lr.transpose) u v =
        (Lall * Matrix.diagonal dB * Lall.transpose) (inc u) (inc v) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Lr, Matrix.of_apply]
      have h1 : ∀ i j : Fin n, ∑ s : Fin n, (∑ s' : Fin n, Lall i s' * if s' = s then dB s' else 0) * Lall j s =
          ∑ s : Fin n, Lall i s * dB s * Lall j s := fun i j => Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_eq_single s]; · simp only [↓reduceIte]
        · intro s' _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      have h2 : ∑ s : Fin r, (∑ s' : Fin r, Lall (inc u) (inc s') * if s' = s then dB (inc s') else 0) * Lall (inc v) (inc s) =
          ∑ s : Fin r, Lall (inc u) (inc s) * dB (inc s) * Lall (inc v) (inc s) := Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_eq_single s]; · simp only [↓reduceIte]
        · intro s' _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [h1, h2]
      calc ∑ s : Fin r, Lall (inc u) (inc s) * dB (inc s) * Lall (inc v) (inc s)
          = ∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < r), Lall (inc u) s * dB s * Lall (inc v) s :=
            Finset.sum_bij (fun s _ => inc s)
              (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa only [inc] using congrArg Fin.val h))
              (fun s hs => ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
        _ = ∑ s : Fin n, Lall (inc u) s * dB s * Lall (inc v) s := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro s _ hs
            have hge : r ≤ s.val := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs; exact hs
            have h0 : Lall (inc u) s = 0 := by
              dsimp only [Lall, Matrix.of_apply, inc]
              rw [dite_eq_right (by omega), ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
            rw [h0, zero_mul, zero_mul]
    have hR_eq : (R * Matrix.diagonal d0 * R.transpose) u v = (Rall * Matrix.diagonal d0 * Rall.transpose) (inc u) (inc v) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, R, Rall, C_Q, C_Z, W_Q, Matrix.map_apply, Matrix.of_apply, inc]
    rw [hL_eq, hR_eq, hsub]
  have hdet_LHS : (Lr * Matrix.diagonal (fun u : Fin r => dB (inc u)) * Lr.transpose).det =
      ∏ u : Fin r, gsSqQ B (a + u.val) (by omega) := by
    have hLr_det : Lr.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Lr (fun u v huv => by
        have huv' : u.val < v.val := OrderDual.toDual_lt_toDual.mp huv
        dsimp only [Lr, Lall, Matrix.of_apply, inc]
        rw [dite_eq_right (by omega), ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])]
      exact Finset.prod_eq_one fun u _ => by dsimp only [Lr, Lall, Matrix.of_apply, inc]; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLr_det, Matrix.det_diagonal]; ring
  -- Pick f_max maximizing ∑ u, (f u).val among all f : Fin r ↪o Fin n with (C_Q.submatrix id f).det ≠ 0
  have hC_eq : C_Q = Matrix.of fun u t => W_Q ⟨u.val, by omega⟩ t := by
    ext u t; rfl
  obtain ⟨f0, hf0⟩ := s8m_exists_nonzero_minor hrn W_Q hW_det_nz
  rw [← hC_eq] at hf0
  let S_emb : Finset (Fin r ↪o Fin n) := Finset.univ.filter (fun f => (C_Q.submatrix id f).det ≠ 0)
  have hSne : S_emb.Nonempty := ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩⟩
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image S_emb (fun f => ∑ u : Fin r, (f u).val) hSne
  have hf_nz : (C_Q.submatrix id f_max).det ≠ 0 := (Finset.mem_filter.mp hf_mem).2
  -- Key maximality cancellation: (R.submatrix id f_max).det = (C_Q.submatrix id f_max).det!
  have hR_det_eq : (R.submatrix id f_max).det = (C_Q.submatrix id f_max).det := by
    have hsub : R.submatrix id f_max = C_Q * (U0.submatrix id f_max) := by
      ext u v; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, R]
    rw [hsub, s8m_det_mul_eq_sum_submatrix, Finset.sum_eq_single (fun v => f_max v)]
    · have h1 : ∏ v : Fin r, U0.submatrix id f_max (f_max v) v = 1 :=
        Finset.prod_eq_one fun v _ => by
          simp only [Matrix.submatrix_apply, id_eq, U0, Matrix.of_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [h1, one_mul]
    · intro s _ hne
      by_cases hle : ∀ v : Fin r, (f_max v).val ≤ (s v).val
      · by_cases hinj : Function.Injective s
        · -- Sort s into g : Fin r ↪o Fin n; score g = ∑ s > ∑ f_max -> det(C.submatrix id g) = 0!
          set Im : Finset (Fin n) := Finset.univ.image s
          have hcard : Im.card = r := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          let g : Fin r ↪o Fin n := Im.orderEmbOfFin hcard
          have hscore_eq : ∑ v : Fin r, (g v).val = ∑ v : Fin r, (s v).val := by
            have h1 : ∑ v : Fin r, (g v).val = ∑ t ∈ Im, t.val := by
              rw [← Finset.sum_image (f := fun t : Fin n => t.val) (g := fun v : Fin r => g v) (fun _ _ _ _ h => g.injective h)]
              congr 1; ext t
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              have hr := Finset.range_orderEmbOfFin Im hcard
              exact ⟨fun ⟨v, hv⟩ => by rw [← hv]; exact Finset.orderEmbOfFin_mem Im hcard v,
                fun ht => Set.mem_range.mp (hr.symm ▸ Finset.mem_coe.mpr ht)⟩
            rw [h1, Finset.sum_image (fun _ _ _ _ h => hinj h)]
          have hscore_gt : ∑ v : Fin r, (f_max v).val < ∑ v : Fin r, (g v).val := by
            rw [hscore_eq]
            obtain ⟨v0, hv0⟩ : ∃ v0 : Fin r, s v0 ≠ f_max v0 := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            exact Finset.sum_lt_sum (fun v _ => hle v)
              ⟨v0, Finset.mem_univ _, by have := hle v0; have : (s v0).val ≠ (f_max v0).val := fun h => hv0 (Fin.ext h); omega⟩
          have hg0 : (C_Q.submatrix id g).det = 0 := by
            by_contra hgnz
            have hmem : g ∈ S_emb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgnz⟩
            exact absurd (hf_max g hmem) (not_le.mpr hscore_gt)
          have hsurj : ∀ t ∈ Im, ∃ v : Fin r, g v = t := fun t ht => by
            have hr := Finset.range_orderEmbOfFin Im hcard
            exact Set.mem_range.mp (hr.symm ▸ Finset.mem_coe.mpr ht)
          choose p hp using fun v : Fin r => hsurj (s v) (Finset.mem_image_of_mem s (Finset.mem_univ v))
          have hp_inj : Function.Injective p := fun i j hij => hinj (by rw [← hp i, ← hp j, hij])
          let σ : Equiv.Perm (Fin r) := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
          have hCs : C_Q.submatrix id s = (C_Q.submatrix id g).submatrix id σ := by
            ext u v; simp only [Matrix.submatrix_apply, id_eq, σ, Equiv.ofBijective_apply, hp v]
          rw [hCs, Matrix.det_permute', hg0, mul_zero, mul_zero]
        · unfold Function.Injective at hinj; push Not at hinj
          obtain ⟨v1, v2, hseq, hvne⟩ := hinj
          rw [Matrix.det_zero_of_column_eq hvne fun u => by simp only [Matrix.submatrix_apply, hseq], mul_zero]
      · push Not at hle; obtain ⟨v0, hv0⟩ := hle
        have h0 : U0.submatrix id f_max (s v0) v0 = 0 := by
          simp only [Matrix.submatrix_apply, id_eq, U0, Matrix.of_apply]
          rw [dite_eq_right (by omega), ite_eq_right (fun h => by have := congrArg Fin.val h; omega)]
        have hprod0 : ∏ v : Fin r, U0.submatrix id f_max (s v) v = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v0) h0
        rw [hprod0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Integer minor has |det| ≥ 1 -> (det)^2 ≥ 1!
  have hdet_sq_ge1 : (1 : ℚ) ≤ (R.submatrix id f_max).det ^ 2 := by
    rw [hR_det_eq]
    have hcast : (C_Q.submatrix id f_max).det = ((C_Z.submatrix id f_max).det : ℚ) := by
      exact (RingHom.map_det (Int.castRingHom ℚ) (C_Z.submatrix id f_max)).symm
    rw [hcast]
    have hZ_nz : (C_Z.submatrix id f_max).det ≠ 0 := fun h0 => hf_nz (by rw [hcast, h0, Int.cast_zero])
    have hZ1 : (1 : Int) ≤ (C_Z.submatrix id f_max).det ^ 2 := by
      have := Int.one_le_abs hZ_nz; nlinarith only [this, sq_abs (C_Z.submatrix id f_max).det]
    exact_mod_cast hZ1
  refine ⟨f_max, ?_⟩
  have hge := s8m_det_gram_ge_minor R d0 (fun t => (bStar_props B0 hdet0 (a + t.val) (by omega)).2.1)
    f_max (by rw [hR_det_eq]; exact hf_nz)
  rw [← hGram_r, hdet_LHS] at hge
  have hprod_nn : 0 ≤ ∏ u : Fin r, gsSqQ B0 (a + (f_max u).val) (by omega) :=
    Finset.prod_nonneg fun u _ => (bStar_props B0 hdet0 (a + (f_max u).val) (by omega)).2.1.le
  calc ∏ u : Fin r, gsSqQ B0 (a + (f_max u).val) (by omega)
      = 1 * ∏ u : Fin r, d0 (f_max u) := (one_mul _).symm
    _ ≤ (R.submatrix id f_max).det ^ 2 * ∏ u : Fin r, d0 (f_max u) := mul_le_mul_of_nonneg_right hdet_sq_ge1 hprod_nn
    _ ≤ ∏ u : Fin r, gsSqQ B (a + u.val) (by omega) := hge

/-- Corollary for `SameRowBlock`. -/
theorem step0_wedge_prod_ge_of_sameRowBlock {k a n r : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (han : a + n ≤ k) (hrn : r ≤ n) (hblk : SameRowBlock a n B0 B) :
    ∃ f : Fin r ↪o Fin n,
      ∏ u : Fin r, gsSqQ B0 (a + (f u).val) (by omega) ≤
        ∏ u : Fin r, gsSqQ B (a + u.val) (by omega) :=
  step0_wedge_prod_ge_of_subBlock hdet0 hdet han hrn hblk.fixLeft hblk.spanBlock

/-- **Complementary Upper Bound (`step0_wedge_prod_le_of_sameRowBlock`):**
For ANY `B0, B` with `SameRowBlock a n B0 B` and `r ≤ n`, there exists `g : Fin r ↪o Fin n` with
`∏ u < r, gsSqQ B (a + (n - r) + u) ≤ ∏ u < r, gsSqQ B0 (a + g u)`. -/
theorem step0_wedge_prod_le_of_sameRowBlock {k a n r : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (han : a + n ≤ k) (hrn : r ≤ n) (hblk : SameRowBlock a n B0 B) :
    ∃ g : Fin r ↪o Fin n,
      ∏ u : Fin r, gsSqQ B (a + (n - r) + u.val) (by omega) ≤
        ∏ u : Fin r, gsSqQ B0 (a + (g u).val) (by omega) := by
  obtain ⟨f, hf⟩ := step0_wedge_prod_ge_of_sameRowBlock hdet0 hdet han (Nat.sub_le n r) hblk
  -- Total block product is invariant: ∏_{i < n} gsSqQ B (a + i) = ∏_{i < n} gsSqQ B0 (a + i)!
  have hprod_eq : ∏ t : Fin n, gsSqQ B (a + t.val) (by omega) = ∏ t : Fin n, gsSqQ B0 (a + t.val) (by omega) := by
    have hbD := step0_bD_congr_block hdet0 hdet hblk han
    have hsplit : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
        (bD (gramMat M) (a + n) : ℚ) = (bD (gramMat M) a : ℚ) * ∏ t : Fin n, gsSqQ M (a + t.val) (by omega) := fun M hM => by
      rw [bD_eq_prod_gsSqQ M hM han, bD_eq_prod_gsSqQ M hM (by omega : a ≤ k)]
      rw [← Equiv.prod_comp (finSumFinEquiv (m := a) (n := n)), Fintype.prod_sum_type]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ => by simp only [finSumFinEquiv_apply_left, Fin.val_castAdd])
        (Finset.prod_congr rfl fun t _ => by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd])
    have hba_pos : (0 : ℚ) < (bD (gramMat B0) a : ℚ) := by
      rw [bD_eq_prod_gsSqQ B0 hdet0 (by omega : a ≤ k)]
      exact Finset.prod_pos fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1
    have h1 : (bD (gramMat B) a : ℚ) = (bD (gramMat B0) a : ℚ) := by exact_mod_cast hbD.1
    have h2 : (bD (gramMat B) (a + n) : ℚ) = (bD (gramMat B0) (a + n) : ℚ) := by exact_mod_cast hbD.2
    rw [hsplit B hdet, hsplit B0 hdet0, h1] at h2
    exact mul_left_cancel₀ hba_pos.ne' h2
  -- Split LHS at n - r, and split RHS into image f and its complement S_comp (card = r)!
  let S_comp : Finset (Fin n) := Finset.univ \ Finset.univ.image f
  have hcard : S_comp.card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]; omega
  let g : Fin r ↪o Fin n := S_comp.orderEmbOfFin hcard
  have hLHS : ∏ t : Fin n, gsSqQ B (a + t.val) (by omega) =
      (∏ u : Fin (n - r), gsSqQ B (a + u.val) (by omega)) *
      (∏ u : Fin r, gsSqQ B (a + (n - r) + u.val) (by omega)) := by
    let e : Fin (n - r) ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun u _ => by simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd])
      (Finset.prod_congr rfl fun u _ => by simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.add_assoc])
  have hRHS : ∏ t : Fin n, gsSqQ B0 (a + t.val) (by omega) =
      (∏ u : Fin (n - r), gsSqQ B0 (a + (f u).val) (by omega)) *
      (∏ u : Fin r, gsSqQ B0 (a + (g u).val) (by omega)) := by
    have hun : Finset.univ.image f ∪ S_comp = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    conv_lhs => rw [← hun, Finset.prod_union Finset.disjoint_sdiff]
    refine congrArg₂ (· * ·) (Finset.prod_image (fun _ _ _ _ h => f.injective h)) ?_
    rw [← Finset.prod_image (f := fun t : Fin n => gsSqQ B0 (a + t.val) (by omega)) (g := fun u : Fin r => g u) (fun _ _ _ _ h => g.injective h)]
    congr 1; ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hr := Finset.range_orderEmbOfFin S_comp hcard
    exact ⟨fun ht => Set.mem_range.mp (hr.symm ▸ Finset.mem_coe.mpr ht),
      fun ⟨u, hu⟩ => by rw [← hu]; exact Finset.orderEmbOfFin_mem S_comp hcard u⟩
  rw [hLHS, hRHS] at hprod_eq
  have hpos1 : 0 < ∏ u : Fin (n - r), gsSqQ B0 (a + (f u).val) (by omega) :=
    Finset.prod_pos fun u _ => (bStar_props B0 hdet0 (a + (f u).val) (by omega)).2.1
  have hpos2 : 0 < ∏ u : Fin r, gsSqQ B (a + (n - r) + u.val) (by omega) :=
    Finset.prod_pos fun u _ => (bStar_props B hdet (a + (n - r) + u.val) (by omega)).2.1
  refine ⟨g, ?_⟩
  have hmul : (∏ u : Fin (n - r), gsSqQ B0 (a + (f u).val) (by omega)) * (∏ u : Fin r, gsSqQ B (a + (n - r) + u.val) (by omega)) ≤
      (∏ u : Fin (n - r), gsSqQ B0 (a + (f u).val) (by omega)) * (∏ u : Fin r, gsSqQ B0 (a + (g u).val) (by omega)) := by
    rw [← hprod_eq]; exact mul_le_mul_of_nonneg_right hf hpos2.le
  exact le_of_mul_le_mul_left hmul hpos1

/-- **1-Line Last-Row GS Upper Bound (`step0_gsSq_last_le_max_gsSqQ`):**
For ANY `B0, B` with `SameRowBlock a n B0 B` (`1 ≤ n`),
`gsSqQ B (a + n - 1) ≤ M` whenever `∀ t < n, gsSqQ B0 (a + t) ≤ M`. -/
theorem step0_gsSq_last_le_max_gsSqQ {k a n : Nat} {B0 B : Fin k → Fin k → Int} {M : ℚ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hn1 : 1 ≤ n) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B)
    (hM : ∀ t (ht : t < n), gsSqQ B0 (a + t) (by omega) ≤ M) :
    gsSqQ B (a + n - 1) (by omega) ≤ M := by
  obtain ⟨g, hg⟩ := step0_wedge_prod_le_of_sameRowBlock (r := 1) hdet0 hdet han hn1 hblk
  simp only [Fin.prod_univ_one, Fin.val_zero, Nat.add_zero] at hg
  have heq : gsSqQ B (a + (n - 1)) (by omega) = gsSqQ B (a + n - 1) (by omega) := by congr 1; omega
  rw [heq] at hg
  exact hg.trans (hM (g 0).val (g 0).isLt)

/-- **1-Line First-Row GS Lower Bound (`step0_gsSq_first_ge_min_gsSqQ`):**
For ANY `B0, B` with `SameRowBlock a n B0 B` (`1 ≤ n`),
`L ≤ gsSqQ B a` whenever `∀ t < n, L ≤ gsSqQ B0 (a + t)`. -/
theorem step0_gsSq_first_ge_min_gsSqQ {k a n : Nat} {B0 B : Fin k → Fin k → Int} {L : ℚ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hn1 : 1 ≤ n) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B)
    (hL : ∀ t (ht : t < n), L ≤ gsSqQ B0 (a + t) (by omega)) :
    L ≤ gsSqQ B a (by omega) := by
  obtain ⟨f, hf⟩ := step0_wedge_prod_ge_of_sameRowBlock (r := 1) hdet0 hdet han hn1 hblk
  simp only [Fin.prod_univ_one, Fin.val_zero, Nat.add_zero] at hf
  exact (hL (f 0).val (f 0).isLt).trans hf

/-- **6-Line Universal `0.99-LLL` Lower Bound (`step0_gsSq_ge_inv_2_15_of_lll`):**
For ANY full-rank integer matrix `B` (`k ≤ 65`) that is `0.99-LLL` on `[0, m)`,
`1 / 2^15 ≤ gsSqQ B r` for EVERY `r < m` (from `bD (gramMat B) (r + 1) ≥ 1` and `(136/100)^32 ≤ 2^15`)! -/
theorem step0_gsSq_ge_inv_2_15_of_lll {k m r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm_k : m ≤ k) (hk65 : k ≤ 65) (hr : r < m)
    (hlov : ∀ i (hi : i + 1 < m), gsSqQ B i (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (i + 1) (by omega)) :
    (1 : ℚ) / (2 : ℚ) ^ 15 ≤ gsSqQ B r (by omega) := by
  have hbD_pos : (0 : ℚ) < (bD (gramMat B) (r + 1) : ℚ) := by
    rw [bD_eq_prod_gsSqQ B hdet (by omega : r + 1 ≤ k)]
    exact Finset.prod_pos fun i _ => (bStar_props B hdet i.val (by omega)).2.1
  have hbD_ge1 : (1 : ℚ) ≤ (bD (gramMat B) (r + 1) : ℚ) := by
    have hZ : (0 : Int) < bD (gramMat B) (r + 1) := Int.cast_pos.mp hbD_pos
    exact_mod_cast (by omega : (1 : Int) ≤ bD (gramMat B) (r + 1))
  have hprod_le : (bD (gramMat B) (r + 1) : ℚ) ≤ (136 / 100 : ℚ) ^ (∑ i : Fin (r + 1), (r - i.val)) *
      gsSqQ B r (by omega) ^ (r + 1) := by
    rw [bD_eq_prod_gsSqQ B hdet (by omega : r + 1 ≤ k)]
    calc ∏ i : Fin (r + 1), gsSqQ B i.val (by omega)
        ≤ ∏ i : Fin (r + 1), ((136 / 100 : ℚ) ^ (r - i.val) * gsSqQ B r (by omega)) := by
          refine Finset.prod_le_prod₀ (fun i _ => (bStar_props B hdet i.val (by omega)).2.1.le) fun i _ => ?_
          exact step0_siegel_ratio_le (B := B) (a := 0) (b := m) hm_k (fun t ht _ => hlov t ht) (Nat.zero_le _) (by omega) hr
      _ = (136 / 100 : ℚ) ^ (∑ i : Fin (r + 1), (r - i.val)) * gsSqQ B r (by omega) ^ (r + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ i : Fin (r + 1), (r - i.val) ≤ 32 * (r + 1) := by
    have h2 : 2 * ∑ i : Fin (r + 1), (r - i.val) = r * (r + 1) := by
      have h1 : ∑ i : Fin (r + 1), (r - i.val) = ∑ i ∈ Finset.range (r + 1), i :=
        Finset.sum_bij (fun i _ => r - i.val) (fun i _ => Finset.mem_range.mpr (by omega))
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun j hj => ⟨⟨r - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩)
          (fun _ _ => rfl)
      rw [h1, Nat.mul_comm, Finset.sum_range_id_mul_two, show r + 1 - 1 = r by omega, Nat.mul_comm]
    have h64 : r ≤ 64 := by omega
    nlinarith only [h2, h64]
  have h136_32 : (136 / 100 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 15 := by
    have hnat : 136 ^ 32 ≤ 2 ^ 15 * 100 ^ 32 := by decide
    have hq : (136 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 15 * (100 : ℚ) ^ 32 := by exact_mod_cast hnat
    rw [div_pow, div_le_iff₀ (by positivity)]; exact hq
  have hgs_nn : 0 ≤ gsSqQ B r (by omega) := (bStar_props B hdet r (by omega)).2.1.le
  have hpow1 : (1 : ℚ) ^ (r + 1) ≤ ((2 : ℚ) ^ 15 * gsSqQ B r (by omega)) ^ (r + 1) := by
    rw [one_pow, mul_pow, ← pow_mul]
    calc (1 : ℚ) ≤ (bD (gramMat B) (r + 1) : ℚ) := hbD_ge1
      _ ≤ (136 / 100 : ℚ) ^ (∑ i : Fin (r + 1), (r - i.val)) * gsSqQ B r (by omega) ^ (r + 1) := hprod_le
      _ ≤ (136 / 100 : ℚ) ^ (32 * (r + 1)) * gsSqQ B r (by omega) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsum_le) (pow_nonneg hgs_nn _)
      _ = ((136 / 100 : ℚ) ^ 32) ^ (r + 1) * gsSqQ B r (by omega) ^ (r + 1) := by rw [pow_mul]
      _ ≤ ((2 : ℚ) ^ 15) ^ (r + 1) * gsSqQ B r (by omega) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h136_32 (r + 1)) (pow_nonneg hgs_nn _)
      _ = (2 : ℚ) ^ (15 * (r + 1)) * gsSqQ B r (by omega) ^ (r + 1) := by rw [← pow_mul]
  have h1le : (1 : ℚ) ≤ (2 : ℚ) ^ 15 * gsSqQ B r (by omega) :=
    le_of_pow_le_pow_left₀ (Nat.succ_ne_zero r) (mul_nonneg (by positivity) hgs_nn) hpow1
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 15), mul_comm]; exact h1le

end Submission.Tower
