/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Cited/ALNS20/Analysis.lean`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC), implementing `[ALNS20, Theorem 2.3]` / `[ALS21, Theorem 2.23]`,
stripped of abstract word-RAM (`QL.Host`/`QL.Run`) wrappers and bridged directly to
`HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`, Lean v4.36.0).
-/
import Submission.AnthropicLattice.GramCore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace HermiteSVP.AnthropicLattice.DualBKZ

open Matrix Finset Real HermiteSVP.AnthropicLattice

/-! ## Contraction Constants and Envelope Potential (`[MW16, Claims 2–3]`, `[ALNS20, Thm 2.3]`) -/

/-- Per-tour contraction rate `ξ = 1 / (1 + n² / (4 (κ + 1) κ))` for blocksize `k = κ + 1`. -/
noncomputable def xi (n κ : ℕ) : ℝ :=
  1 / (1 + (n : ℝ) ^ 2 / (4 * ((κ : ℝ) + 1) * (κ : ℝ)))

theorem xi_nonneg (n κ : ℕ) : 0 ≤ xi n κ := by
  unfold xi; positivity

theorem one_sub_xi_nonneg (n κ : ℕ) : 0 ≤ 1 - xi n κ :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity)))

/-- Explicit lower bound `ξ ≥ 4 κ² / (5 n²)` for `1 ≤ κ` and `κ + 1 ≤ n`. -/
theorem le_xi {n κ : ℕ} (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) :
    4 * (κ : ℝ) ^ 2 / (5 * (n : ℝ) ^ 2) ≤ xi n κ := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hκ_le : (κ : ℝ) ≤ n := by exact_mod_cast (by omega : κ ≤ n)
  have hn_pos : (0 : ℝ) < n := hκ_pos.trans_le hκ_le
  rw [xi, le_one_div (by positivity) (by positivity), one_div_div]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 :=
    (one_le_div (by positivity)).mpr (by gcongr)
  have h2 : (n : ℝ) ^ 2 / (4 * ((κ : ℝ) + 1) * (κ : ℝ)) ≤ (n : ℝ) ^ 2 / (4 * (κ : ℝ) * (κ : ℝ)) := by
    gcongr
    linarith
  calc 1 + (n : ℝ) ^ 2 / (4 * ((κ : ℝ) + 1) * (κ : ℝ))
      ≤ (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 + (n : ℝ) ^ 2 / (4 * (κ : ℝ) * (κ : ℝ)) := add_le_add h1 h2
    _ = 5 * (n : ℝ) ^ 2 / (4 * (κ : ℝ) ^ 2) := by field_simp; ring

/-- Parabolic envelope `y_t + r * t * (n - t)` around the fixed-point log-volume profile. -/
noncomputable def envelope (h : ℝ) (n κ : ℕ) (r : ℝ) (t : ℕ) : ℝ :=
  (2 * Real.log h / (κ : ℝ) + r) * ((t : ℝ) * ((n : ℝ) - (t : ℝ)))

theorem envelope_sub {h r : ℝ} {n κ t : ℕ} (ht : t ≤ n) :
    envelope h n κ r (n - t) = envelope h n κ r t := by
  rw [envelope, envelope, Nat.cast_sub ht]
  ring

/-- Core inductive contraction step (`[MW16, Claim 3]`): one primal or dual block update
tightens `x₁` into the `(1 - ξ) * r` envelope. -/
theorem le_envelope_succ {h r : ℝ} {n κ i : ℕ} {x₀ x₁ x₂ : ℝ}
    (hκ : 1 ≤ κ) (hr : 0 ≤ r)
    (near : x₀ ≤ envelope h n κ ((1 - xi n κ) * r) i)
    (far : x₂ ≤ envelope h n κ r (i + (κ + 1)))
    (gain : x₁ ≤ x₀ + (2 * Real.log h + (x₂ - x₀) / ((κ : ℝ) + 1))) :
    x₁ ≤ envelope h n κ ((1 - xi n κ) * r) (i + 1) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hκ1_pos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  have slack : xi n κ * (((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1)))) ≤
      (1 - xi n κ) * (((κ : ℝ) + 1) * (κ : ℝ)) := by
    have hquad : ((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1))) ≤
        (n : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((n : ℝ) - 2 * ((i : ℝ) + ((κ : ℝ) + 1)))]
    calc xi n κ * (((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1))))
        ≤ xi n κ * ((n : ℝ) ^ 2 / 4) := mul_le_mul_of_nonneg_left hquad (xi_nonneg n κ)
      _ = (1 - xi n κ) * (((κ : ℝ) + 1) * (κ : ℝ)) := by
          unfold xi
          have hden : (1 + (n : ℝ) ^ 2 / (4 * ((κ : ℝ) + 1) * (κ : ℝ))) ≠ 0 := by positivity
          field_simp
          ring
  simp only [envelope, Nat.cast_add, Nat.cast_one] at near far ⊢
  generalize xi n κ = ξ at *
  refine le_of_mul_le_mul_left ?_ hκ1_pos
  have h1 : ((κ : ℝ) + 1) * x₁ ≤ ((κ : ℝ) + 1) * (x₀ + (2 * Real.log h + (x₂ - x₀) / ((κ : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left gain hκ1_pos.le
  have h2 : ((κ : ℝ) + 1) * (x₀ + (2 * Real.log h + (x₂ - x₀) / ((κ : ℝ) + 1))) =
      (κ : ℝ) * x₀ + x₂ + ((κ : ℝ) + 1) * (2 * Real.log h) := by
    field_simp; ring
  have h3 : (κ : ℝ) * x₀ + x₂ + ((κ : ℝ) + 1) * (2 * Real.log h) ≤
      (κ : ℝ) * ((2 * Real.log h / (κ : ℝ) + (1 - ξ) * r) * ((i : ℝ) * ((n : ℝ) - (i : ℝ)))) +
        (2 * Real.log h / (κ : ℝ) + r) * (((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1)))) +
        ((κ : ℝ) + 1) * (2 * Real.log h) := by
    gcongr
  have h4 : (κ : ℝ) * ((2 * Real.log h / (κ : ℝ) + (1 - ξ) * r) * ((i : ℝ) * ((n : ℝ) - (i : ℝ)))) +
        (2 * Real.log h / (κ : ℝ) + r) * (((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1)))) +
        ((κ : ℝ) + 1) * (2 * Real.log h) =
      ((κ : ℝ) + 1) * ((2 * Real.log h / (κ : ℝ) + (1 - ξ) * r) * (((i : ℝ) + 1) * ((n : ℝ) - ((i : ℝ) + 1)))) +
        r * (ξ * (((i : ℝ) + ((κ : ℝ) + 1)) * ((n : ℝ) - ((i : ℝ) + ((κ : ℝ) + 1)))) -
          (1 - ξ) * (((κ : ℝ) + 1) * (κ : ℝ))) := by
    field_simp; ring
  calc ((κ : ℝ) + 1) * x₁
      ≤ _ := h1.trans_eq h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ ((κ : ℝ) + 1) * ((2 * Real.log h / (κ : ℝ) + (1 - ξ) * r) * (((i : ℝ) + 1) * ((n : ℝ) - ((i : ℝ) + 1)))) :=
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr slack))

/-- Explicit tour-count sufficiency (`[ALNS20, Thm 2.3]`): `N ≥ (2n²/κ²) log₂(n log₂(5b)/ε)`
drives `(1 - ξ)^N * log b * n ≤ log(1 + ε)`. -/
theorem tours_suffice {n κ N : ℕ} {b ε : ℝ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hb : 1 ≤ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hN : 2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * b) / ε) ≤ (N : ℝ)) :
    (1 - xi n κ) ^ N * Real.log b * (n : ℝ) ≤ Real.log (1 + ε) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hone_le_n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h5b_ge2 : (2 : ℝ) ≤ 5 * b := by linarith
  have hone_le_logb : 1 ≤ Real.logb 2 (5 * b) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    simpa using h5b_ge2
  set X : ℝ := (n : ℝ) * Real.logb 2 (5 * b) / ε with hX_def
  have hone_le_X : 1 ≤ X :=
    (one_le_div h0).mpr (h1.trans (one_le_mul_of_one_le_of_one_le hone_le_n hone_le_logb))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hone_le_X
  have hlog2_le : Real.log 2 ≤ 8 / 5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogbX_nonneg : 0 ≤ Real.logb 2 X := Real.logb_nonneg one_lt_two hone_le_X
  have hlog_le : Real.log X ≤ (N : ℝ) * (4 * (κ : ℝ) ^ 2 / (5 * (n : ℝ) ^ 2)) := by
    calc Real.log X
        = Real.log 2 * Real.logb 2 X := by
            rw [Real.logb]; field_simp
      _ ≤ (8 / 5) * Real.logb 2 X := mul_le_mul_of_nonneg_right hlog2_le hlogbX_nonneg
      _ = (2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 * Real.logb 2 X) * (4 * (κ : ℝ) ^ 2 / (5 * (n : ℝ) ^ 2)) := by
            field_simp; ring
      _ ≤ (N : ℝ) * (4 * (κ : ℝ) ^ 2 / (5 * (n : ℝ) ^ 2)) := by
            gcongr
  have hpow_le : (1 - xi n κ) ^ N ≤ X⁻¹ := by
    calc (1 - xi n κ) ^ N
        ≤ Real.exp (-((N : ℝ) * xi n κ)) := by
            have h1sub : 1 - xi n κ ≤ Real.exp (-xi n κ) := by
              linarith [Real.add_one_le_exp (-xi n κ)]
            calc (1 - xi n κ) ^ N
                ≤ (Real.exp (-xi n κ)) ^ N :=
                    pow_le_pow_left₀ (one_sub_xi_nonneg n κ) h1sub N
              _ = Real.exp (-((N : ℝ) * xi n κ)) := by
                    rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((N : ℝ) * (4 * (κ : ℝ) ^ 2 / (5 * (n : ℝ) ^ 2)))) := by
            gcongr; exact le_xi hκ hn
      _ ≤ Real.exp (-Real.log X) := by gcongr
      _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX_pos]
  have htwo_pow_le : (2 : ℝ) ^ ε ≤ 1 + ε := by
    have h := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (p := ε) (by norm_num) h0.le h1
    simpa [one_add_one_eq_two, mul_one] using h
  have hlogb_le : Real.log b ≤ Real.log (5 * b) :=
    Real.log_le_log (by linarith) (by linarith)
  calc (1 - xi n κ) ^ N * Real.log b * (n : ℝ)
      ≤ X⁻¹ * Real.log (5 * b) * (n : ℝ) := by
        have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb
        have hXinv_nn : 0 ≤ X⁻¹ := inv_nonneg.mpr hX_pos.le
        have h1' : (1 - xi n κ) ^ N * Real.log b ≤ X⁻¹ * Real.log (5 * b) :=
          mul_le_mul hpow_le hlogb_le hlogb_nn hXinv_nn
        exact mul_le_mul_of_nonneg_right h1' (by positivity)
    _ = Real.log ((2 : ℝ) ^ ε) := by
        rw [Real.log_rpow two_pos, hX_def, Real.logb]
        have h5b_log : Real.log (5 * b) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have h2_log : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp
    _ ≤ Real.log (1 + ε) := Real.log_le_log (by positivity) htwo_pow_le

/-- Sharp tour-count sufficiency with the exact affine exponent condition
`40 * N * κ * (κ+1) ≥ 7 * L * (4*κ*(κ+1) + n^2)`, replacing the cruder
`2*n^2*L ≤ κ^2*N`. -/
theorem tours_suffice_sharp {n κ N B L : ℕ} {b ε : ℝ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hb : 1 ≤ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hB : 5 * b ≤ (2 : ℝ) ^ B)
    (hL : (n : ℝ) * (B : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 7 * (L : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) ≤
      40 * (N : ℝ) * (κ : ℝ) * ((κ : ℝ) + 1)) :
    (1 - xi n κ) ^ N * Real.log b * (n : ℝ) ≤ Real.log (1 + ε) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hone_le_n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h5b_pos : (0 : ℝ) < 5 * b := by linarith
  have h5b_ge2 : (2 : ℝ) ≤ 5 * b := by linarith
  have hlog1_le : Real.logb 2 (5 * b) ≤ (B : ℝ) := by
    calc Real.logb 2 (5 * b) ≤ Real.logb 2 ((2 : ℝ) ^ B) :=
          Real.logb_le_logb_of_le one_lt_two h5b_pos hB
      _ = (B : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hone_le_logb : 1 ≤ Real.logb 2 (5 * b) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two h5b_pos]
    simpa using h5b_ge2
  set X : ℝ := (n : ℝ) * Real.logb 2 (5 * b) / ε with hX_def
  have hone_le_X : 1 ≤ X :=
    (one_le_div h0).mpr (h1.trans (one_le_mul_of_one_le_of_one_le hone_le_n hone_le_logb))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hone_le_X
  have harg_le : (n : ℝ) * Real.logb 2 (5 * b) / ε ≤ (2 : ℝ) ^ L := by
    rw [div_le_iff₀ h0]
    calc (n : ℝ) * Real.logb 2 (5 * b)
        ≤ (n : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hlog1_le (by positivity)
      _ ≤ ε * (2 : ℝ) ^ L := hL
      _ = (2 : ℝ) ^ L * ε := mul_comm _ _
  have hX_le : X ≤ (2 : ℝ) ^ L := by simpa [hX_def] using harg_le
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
    have hexp : (2 : ℝ) ≤ Real.exp (7 / 10) := by
      have hcalc : (2 : ℝ) ≤
          ∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
        simp [Finset.sum_range_succ]
        norm_num
      linarith [hsum, hcalc]
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hexp
    rwa [Real.log_exp] at hlog
  have hNxi : (7 / 10 : ℝ) * (L : ℝ) ≤ (N : ℝ) * xi n κ := by
    have hDpos : 0 < 4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2 := by positivity
    have hxi_eq : xi n κ = 4 * (κ : ℝ) * ((κ : ℝ) + 1) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) := by
      unfold xi
      field_simp
    have hrew : (N : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2)) =
        ((N : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1))) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) := by ring
    rw [hxi_eq, hrew, le_div_iff₀ hDpos]
    nlinarith [hN]
  have hXexp : X ≤ Real.exp ((N : ℝ) * xi n κ) := by
    calc X ≤ (2 : ℝ) ^ L := hX_le
      _ = Real.exp ((L : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) L, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring_nf
      _ ≤ Real.exp ((N : ℝ) * xi n κ) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hlog2_le, hNxi]
  have hpow_le : (1 - xi n κ) ^ N ≤ X⁻¹ := by
    calc (1 - xi n κ) ^ N
        ≤ Real.exp (-((N : ℝ) * xi n κ)) := by
            have h1sub : 1 - xi n κ ≤ Real.exp (-xi n κ) := by
              linarith [Real.add_one_le_exp (-xi n κ)]
            calc (1 - xi n κ) ^ N
                ≤ (Real.exp (-xi n κ)) ^ N :=
                    pow_le_pow_left₀ (one_sub_xi_nonneg n κ) h1sub N
              _ = Real.exp (-((N : ℝ) * xi n κ)) := by
                    rw [← Real.exp_nat_mul]; ring_nf
      _ = 1 / Real.exp ((N : ℝ) * xi n κ) := by rw [one_div, Real.exp_neg]
      _ ≤ 1 / X := by gcongr
      _ = X⁻¹ := by rw [one_div]
  have htwo_pow_le : (2 : ℝ) ^ ε ≤ 1 + ε := by
    have h := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (p := ε) (by norm_num) h0.le h1
    simpa [one_add_one_eq_two, mul_one] using h
  have hlogb_le : Real.log b ≤ Real.log (5 * b) :=
    Real.log_le_log (by linarith) (by linarith)
  calc (1 - xi n κ) ^ N * Real.log b * (n : ℝ)
      ≤ X⁻¹ * Real.log (5 * b) * (n : ℝ) := by
        have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb
        have hXinv_nn : 0 ≤ X⁻¹ := inv_nonneg.mpr hX_pos.le
        have h1' : (1 - xi n κ) ^ N * Real.log b ≤ X⁻¹ * Real.log (5 * b) :=
          mul_le_mul hpow_le hlogb_le hlogb_nn hXinv_nn
        exact mul_le_mul_of_nonneg_right h1' (by positivity)
    _ = Real.log ((2 : ℝ) ^ ε) := by
        rw [Real.log_rpow two_pos, hX_def, Real.logb]
        have h5b_log : Real.log (5 * b) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have h2_log : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp
    _ ≤ Real.log (1 + ε) := Real.log_le_log (by positivity) htwo_pow_le

/-! ## Host-Free Relational Dual-BKZ Specification on `HermiteSVP.Basis n` -/

/-- Log squared leading Gram volume `log(vol(B, t))`. -/
noncomputable def logVol {n : ℕ} (B : Basis n) (t : ℕ) : ℝ :=
  Real.log (vol B t)

/-- Deviation of `logVol C t` from the linear interpolation `(t/n) logVol C n`. -/
noncomputable def dev {n : ℕ} (C : Basis n) (t : ℕ) : ℝ :=
  logVol C t - (t : ℝ) / (n : ℝ) * logVol C n

/-- Pointwise envelope bound at index `t`. -/
def Near {n : ℕ} (h : ℝ) (κ : ℕ) (r : ℝ) (C : Basis n) (t : ℕ) : Prop :=
  dev C t ≤ envelope h n κ r t

theorem dev_zero {n : ℕ} (C : Basis n) : dev C 0 = 0 := by
  simp [dev, logVol, vol_zero]

theorem dev_self {n : ℕ} (hn : n ≠ 0) (C : Basis n) : dev C n = 0 := by
  simp [dev, hn]

theorem logVol_n_eq_of_sameLattice {n : ℕ} {C C' : Basis n} (hs : SameLattice C C') :
    logVol C' n = logVol C n := by
  unfold logVol
  rw [vol_self, vol_self]
  have hsq : C'.det ^ 2 = C.det ^ 2 := hs.det_sq_eq
  exact congrArg Real.log (by exact_mod_cast hsq)

/-- One primal or dual rank-`(κ + 1)` HSVP block update on projected block `[a, a + κ + 1)`.
Primal step sets `(s, t, u) = (a + 1, a, a + κ + 1)`.
Dual step sets `(s, t, u) = (a + κ, a + κ + 1, a)`.
Outside indices only need to be non-increasing (`logVol C' j ≤ logVol C j`), permitting
interleaved full-basis LLL passes after each block update. -/
structure BlockStep {n : ℕ} (h : ℝ) (κ a s t u : ℕ) (C C' : Basis n) : Prop where
  same : SameLattice C C'
  outside : ∀ j ≤ n, j ≤ a ∨ κ + 1 + a ≤ j → logVol C' j ≤ logVol C j
  gain : logVol C' s ≤ logVol C t + (2 * Real.log h + (logVol C u - logVol C t) / ((κ : ℝ) + 1))

theorem BlockStep.dev_outside {n a s t u κ : ℕ} {h : ℝ} {C C' : Basis n}
    (H : BlockStep h κ a s t u C C') (_ha : κ + 1 + a ≤ n)
    {j : ℕ} (hj : j ≤ n) (out : j ≤ a ∨ κ + 1 + a ≤ j) :
    dev C' j ≤ dev C j := by
  unfold dev
  rw [logVol_n_eq_of_sameLattice H.same]
  linarith [H.outside j hj out]

theorem BlockStep.dev_gain {n a s t u κ : ℕ} {h : ℝ} {C C' : Basis n}
    (H : BlockStep h κ a s t u C C') (_ha : κ + 1 + a ≤ n)
    (havg : (s : ℝ) = (t : ℝ) + ((u : ℝ) - (t : ℝ)) / ((κ : ℝ) + 1)) :
    dev C' s ≤ dev C t + (2 * Real.log h + (dev C u - dev C t) / ((κ : ℝ) + 1)) := by
  calc dev C' s
      = logVol C' s - (s : ℝ) / (n : ℝ) * logVol C n := by
          rw [dev, logVol_n_eq_of_sameLattice H.same]
    _ ≤ logVol C t + (2 * Real.log h + (logVol C u - logVol C t) / ((κ : ℝ) + 1)) -
          (s : ℝ) / (n : ℝ) * logVol C n := by
          gcongr; exact H.gain
    _ = dev C t + (2 * Real.log h + (dev C u - dev C t) / ((κ : ℝ) + 1)) := by
          rw [dev, dev, havg]; ring

/-- Forward primal sweep across `a = 0, 1, ..., m - 1` (`m ≤ n - (κ + 1)`). -/
inductive ForwardSweep {n : ℕ} (h : ℝ) (κ : ℕ) : ℕ → Basis n → Basis n → Prop
  | zero (C : Basis n) : ForwardSweep h κ 0 C C
  | succ {m : ℕ} {C D E : Basis n} :
      ForwardSweep h κ m C D →
      BlockStep h κ m (m + 1) m (m + (κ + 1)) D E →
      ForwardSweep h κ (m + 1) C E

/-- Backward dual sweep across `m` steps starting from the right end of `[0, n)`.
Step `i` (0-indexed from the right, `i < m ≤ n - κ`) acts on block `a = n - (κ + 1) - i`,
updating `s = a + κ = n - (i + 1)` from `t = n - i` and `u = n - (i + κ + 1)`. -/
inductive BackwardSweep {n : ℕ} (h : ℝ) (κ : ℕ) : ℕ → Basis n → Basis n → Prop
  | zero (C : Basis n) : BackwardSweep h κ 0 C C
  | succ {i : ℕ} {C D E : Basis n} :
      BackwardSweep h κ i C D →
      BlockStep h κ (n - (κ + 1) - i) (n - (i + 1)) (n - i) (n - (i + (κ + 1))) D E →
      BackwardSweep h κ (i + 1) C E

/-- One complete DBKZ tour: forward primal sweep (`n - (κ + 1)` steps) then backward dual sweep (`n - κ` steps). -/
def DBKZTour {n : ℕ} (h : ℝ) (κ : ℕ) (C C' : Basis n) : Prop :=
  ∃ mid : Basis n, ForwardSweep h κ (n - (κ + 1)) C mid ∧ BackwardSweep h κ (n - κ) mid C'

/-- `N` sequential DBKZ tours. -/
inductive DBKZRun {n : ℕ} (h : ℝ) (κ : ℕ) : ℕ → Basis n → Basis n → Prop
  | zero (C : Basis n) : DBKZRun h κ 0 C C
  | succ {N : ℕ} {C D E : Basis n} :
      DBKZRun h κ N C D → DBKZTour h κ D E → DBKZRun h κ (N + 1) C E

theorem forwardSweep_contract {n κ m : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hm : m + (κ + 1) ≤ n) (hr : 0 ≤ r)
    (hfar : ∀ j ≤ n, κ + 1 ≤ j → Near h κ r C j)
    (hsweep : ForwardSweep h κ m C C') :
    SameLattice C C' ∧
      (∀ j ≤ m, Near h κ ((1 - xi n κ) * r) C' j) ∧
      (∀ j ≤ n, m + (κ + 1) ≤ j → Near h κ r C' j) := by
  induction hsweep with
  | zero C =>
    refine ⟨SameLattice.refl C, ?_, by simpa using hfar⟩
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp [Near, dev_zero, envelope]
  | @succ i C D E _ hstep ih =>
    obtain ⟨hsame, hnear, hfar'⟩ := ih (by omega) hfar
    have ha : κ + 1 + i ≤ n := by omega
    refine ⟨hsame.trans hstep.same, ?_, ?_⟩
    · intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · have havg : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + (((i + (κ + 1) : ℕ) : ℝ) - (i : ℝ)) / ((κ : ℝ) + 1) := by
          push_cast; field_simp; ring
        have hgain := hstep.dev_gain ha havg
        exact le_envelope_succ hκ hr (hnear i le_rfl) (hfar' (i + (κ + 1)) (by omega) le_rfl) hgain
      · unfold Near
        exact (hstep.dev_outside ha (by omega) (.inl (by omega))).trans (hnear j (by omega))
    · intro j hj hge
      unfold Near
      exact (hstep.dev_outside ha hj (.inr (by omega))).trans (hfar' j hj (by omega))

theorem backwardSweep_contract {n κ m : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hm : m + κ ≤ n) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hfar : ∀ t, t + (κ + 1) ≤ n → Near h κ r C t)
    (hsweep : BackwardSweep h κ m C C') :
    SameLattice C C' ∧
      (∀ j ≤ m, dev C' (n - j) ≤ envelope h n κ ((1 - xi n κ) * r) j) ∧
      (∀ j ≤ n, m + (κ + 1) ≤ j → dev C' (n - j) ≤ envelope h n κ r j) := by
  induction hsweep with
  | zero C =>
    refine ⟨SameLattice.refl C, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp [dev_self (by omega : n ≠ 0), envelope]
    · intro j hj hge
      have hnt : (n - j) + (κ + 1) ≤ n := by omega
      exact (hfar (n - j) hnt).trans_eq (envelope_sub hj)
  | @succ i C D E _ hstep ih =>
    obtain ⟨hsame, hnear, hfar'⟩ := ih (by omega) hfar
    have ha : κ + 1 + (n - (κ + 1) - i) ≤ n := by omega
    refine ⟨hsame.trans hstep.same, ?_, ?_⟩
    · intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · have havg : ((n - (i + 1) : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) +
            (((n - (i + (κ + 1)) : ℕ) : ℝ) - ((n - i : ℕ) : ℝ)) / ((κ : ℝ) + 1) := by
          have hi1 : i + 1 ≤ n := by omega
          have hi2 : i + (κ + 1) ≤ n := by omega
          rw [Nat.cast_sub hi1, Nat.cast_sub (by omega : i ≤ n), Nat.cast_sub hi2]
          push_cast; field_simp; ring
        have hgain := hstep.dev_gain ha havg
        exact le_envelope_succ hκ hr (hnear i le_rfl) (hfar' (i + (κ + 1)) (by omega) le_rfl) hgain
      · exact (hstep.dev_outside ha (Nat.sub_le n j) (.inr (by omega))).trans (hnear j (by omega))
    · intro j hj hge
      exact (hstep.dev_outside ha (Nat.sub_le n j) (.inl (by omega))).trans (hfar' j hj (by omega))

/-- One complete DBKZ tour contracts `Near h κ r` by `(1 - xi n κ)`. -/
theorem dbkz_tour_contract {n κ : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hnear : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t)
    (htour : DBKZTour h κ C C') :
    SameLattice C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) * r) C' t := by
  obtain ⟨mid, hfwd, hbwd⟩ := htour
  obtain ⟨hs1, hnear_mid, _⟩ := forwardSweep_contract hκ (by omega) hr hnear hfwd
  have hmid_far : ∀ t, t + (κ + 1) ≤ n → Near h κ ((1 - xi n κ) * r) mid t := fun t ht =>
    hnear_mid t (by omega)
  have hr' : 0 ≤ (1 - xi n κ) * r := mul_nonneg (one_sub_xi_nonneg n κ) hr
  obtain ⟨hs2, hnear_end, _⟩ := backwardSweep_contract hκ (by omega) hn hr' hmid_far hbwd
  refine ⟨hs1.trans hs2, fun t ht ht' => ?_⟩
  have hrefl : dev C' (n - (n - t)) ≤ envelope h n κ ((1 - xi n κ) * ((1 - xi n κ) * r)) (n - t) :=
    hnear_end (n - t) (by omega)
  rw [Nat.sub_sub_self ht, envelope_sub ht] at hrefl
  have htwice : (1 - xi n κ) * ((1 - xi n κ) * r) ≤ (1 - xi n κ) * r :=
    mul_le_of_le_one_left hr' (sub_le_self _ (xi_nonneg n κ))
  refine hrefl.trans ?_
  unfold envelope
  have htn : 0 ≤ (t : ℝ) * ((n : ℝ) - (t : ℝ)) := by
    have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl htwice) htn

/-- `N` sequential DBKZ tours contract `Near h κ r` by `(1 - xi n κ) ^ N`. -/
theorem dbkz_run_contract {n κ N : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hnear : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t)
    (hrun : DBKZRun h κ N C C') :
    SameLattice C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) ^ N * r) C' t := by
  induction hrun with
  | zero C =>
    exact ⟨SameLattice.refl C, by simpa using hnear⟩
  | @succ k C D E _ htour ih =>
    obtain ⟨hs1, hnearD⟩ := ih hnear
    have hrk : 0 ≤ (1 - xi n κ) ^ k * r := mul_nonneg (pow_nonneg (one_sub_xi_nonneg n κ) k) hr
    obtain ⟨hs2, hnearE⟩ := dbkz_tour_contract hκ hn hrk hnearD htour
    refine ⟨hs1.trans hs2, fun t ht ht' => ?_⟩
    simpa [pow_succ', mul_assoc] using hnearE t ht ht'

/-- Initial envelope bound from column Euclidean norm bound `‖B_j‖ ≤ b` (`1 ≤ b`). -/
theorem near_start {n κ : ℕ} {h b : ℝ} {B : Basis n}
    (hh : 1 ≤ h) (hB : B.det ≠ 0) (hb : 1 ≤ b)
    (hcols : ∀ j : Fin n, (squaredNorm (fun i => B i j) : ℝ) ≤ b ^ 2)
    (t : ℕ) (ht : t ≤ n) :
    Near h κ (2 * Real.log b) B t := by
  rcases ht.eq_or_lt with rfl | hlt
  · by_cases h0 : t = 0
    · subst h0; simp [Near, dev_zero, envelope]
    · simp [Near, dev_self h0, envelope]
  · have hvol_le : vol B t ≤ (b ^ 2) ^ t := by
      have hgen : ∀ m ≤ n, vol B m ≤ (b ^ 2) ^ m := by
        intro m hm
        induction m with
        | zero => simp [vol_zero]
        | succ k ih =>
          rw [vol_succ hB k, pow_succ]
          have hk : k < n := hm
          exact mul_le_mul (ih (Nat.le_of_lt hk))
            ((gsSq_le_squaredNorm hB hk).trans (hcols ⟨k, hk⟩))
            (gsSq_pos hB k).le (by positivity)
      exact hgen t (Nat.le_of_lt hlt)
    have hlog_n : 0 ≤ logVol B n := Real.log_nonneg (one_le_vol hB n)
    have hdev_le : dev B t ≤ logVol B t := sub_le_self _ (by positivity)
    have hgap : (1 : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
      have : t + 1 ≤ n := hlt
      have : (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hlogh_nn : 0 ≤ Real.log h := Real.log_nonneg hh
    have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb
    calc dev B t
        ≤ logVol B t := hdev_le
      _ ≤ Real.log ((b ^ 2) ^ t) := Real.log_le_log (vol_pos hB t) hvol_le
      _ = (0 + 2 * Real.log b) * ((t : ℝ) * 1) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ envelope h n κ (2 * Real.log b) t := by
          unfold envelope
          have hcoef : 0 + 2 * Real.log b ≤ 2 * Real.log h / (κ : ℝ) + 2 * Real.log b := by
            have : 0 ≤ 2 * Real.log h / (κ : ℝ) := by positivity
            linarith
          have hfac : (t : ℝ) * 1 ≤ (t : ℝ) * ((n : ℝ) - (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg t)
          exact mul_le_mul hcoef hfac (by positivity) (by positivity)

/-- Final primal step on block `[0, κ + 1)` converts `Near h κ r C (κ + 1)` into a
direct bound on `logVol D 1`. -/
theorem final_step_logVol_one {n κ : ℕ} {h r : ℝ} {C D : Basis n}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hnear : Near h κ r C (κ + 1))
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) C D) :
    logVol D 1 ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) + r * (n : ℝ) + logVol C n / (n : ℝ) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hκ1_pos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  have hblock : logVol C (κ + 1) ≤
      (2 * Real.log h / (κ : ℝ) + r) * (((κ : ℝ) + 1) * ((n : ℝ) - ((κ : ℝ) + 1))) +
      ((κ : ℝ) + 1) / (n : ℝ) * logVol C n := by
    have := hnear
    unfold Near dev envelope at this
    push_cast at this
    linarith
  have hgain : logVol D 1 ≤ 2 * Real.log h + logVol C (κ + 1) / ((κ : ℝ) + 1) := by
    simpa [logVol, vol_zero] using hfinal.gain
  calc logVol D 1
      ≤ 2 * Real.log h + logVol C (κ + 1) / ((κ : ℝ) + 1) := hgain
    _ ≤ 2 * Real.log h +
        ((2 * Real.log h / (κ : ℝ) + r) * (((κ : ℝ) + 1) * ((n : ℝ) - ((κ : ℝ) + 1))) +
          ((κ : ℝ) + 1) / (n : ℝ) * logVol C n) / ((κ : ℝ) + 1) := by gcongr
    _ = ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) + r * ((n : ℝ) - ((κ : ℝ) + 1)) +
        logVol C n / (n : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp; ring
    _ ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) + r * (n : ℝ) + logVol C n / (n : ℝ) := by
          nlinarith

/-! ## Main Endpoint Theorems for `HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`) -/

/-- Main Dual-BKZ Hermite-SVP certificate (`[ALS21, Theorem 2.23]` bridged directly to `Challenge.lean`):
any `N`-tour `DBKZRun` plus final block-0 primal step yields `HermiteShortVector a b B (col 0)`
with exact explicit factor `γ = (1 + ε) * h ^ ((n - 1) / κ)`. -/
theorem hermiteShortVector_of_dbkz {n κ N a b_den : ℕ} {h b ε : ℝ} {B C D : Basis n}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hB : B.det ≠ 0) (hb : 1 ≤ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hcols : ∀ j : Fin n, (squaredNorm (fun i => B i j) : ℝ) ≤ b ^ 2)
    (hN : 2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * b) / ε) ≤ (N : ℝ))
    (hrun : DBKZRun h κ N B C)
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) C D)
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B (fun i => D i ⟨0, by omega⟩) := by
  have hstart_nn : 0 ≤ 2 * Real.log b := mul_nonneg zero_le_two (Real.log_nonneg hb)
  obtain ⟨hs1, hnearC⟩ := dbkz_run_contract hκ hn hstart_nn
    (fun t ht _ => near_start hh hB hb hcols t ht) hrun
  have hsame : SameLattice B D := hs1.trans hfinal.same
  have hγ_pos : 0 < (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) := by
    have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
    positivity
  apply hermiteShortVector_of_logVol_one (by omega) hB hsame hγ_pos hγ
  have hstep := final_step_logVol_one hκ hn
    (mul_nonneg (pow_nonneg (one_sub_xi_nonneg n κ) N) hstart_nn)
    (hnearC (κ + 1) hn le_rfl) hfinal
  have hvoln : logVol C n = logVol B n := by
    unfold logVol
    rw [vol_self, vol_self]
    have hsq : C.det ^ 2 = B.det ^ 2 := hs1.det_sq_eq
    exact congrArg Real.log (by exact_mod_cast hsq)
  have htours := tours_suffice hκ hn hb h0 h1 hN
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  calc logVol D 1
      ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) +
          (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) + logVol C n / (n : ℝ) := hstep
    _ = 2 * (((n : ℝ) - 1) / (κ : ℝ) * Real.log h + (1 - xi n κ) ^ N * Real.log b * (n : ℝ)) +
          logVol B n / (n : ℝ) := by rw [hvoln]; ring
    _ ≤ 2 * (((n : ℝ) - 1) / (κ : ℝ) * Real.log h + Real.log (1 + ε)) +
          logVol B n / (n : ℝ) := by linarith
    _ = 2 * Real.log ((1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ))) + logVol B n / (n : ℝ) := by
          rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hh_pos _).ne', Real.log_rpow hh_pos]
          ring

/-- Direct `RiscvDimensionInput p B` wrapper: automatically supplies `b = √n * 2^(riscvDimensionEntryBits p)`
from `EntriesFit`, ready for `dim-8` through `dim-1024` certificates. -/
theorem hermiteShortVector_of_dbkz_input {p n κ N a b_den : ℕ} {h ε : ℝ} {B C D : Basis n}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hN : 2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 *
      Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε) ≤ (N : ℝ))
    (hrun : DBKZRun h κ N B C)
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) C D)
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B (fun i => D i ⟨0, by omega⟩) := by
  set b : ℝ := Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p
  have hb : 1 ≤ b := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ riscvDimensionEntryBits p := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hcols : ∀ j : Fin n, (squaredNorm (fun i => B i j) : ℝ) ≤ b ^ 2 := by
    intro j
    have hfit := squaredNorm_le_of_entriesFit hin.2 j
    have hb2 : b ^ 2 = (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 := by
      simp only [b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  exact hermiteShortVector_of_dbkz hh hκ hn hin.1 hb h0 h1 hcols hN hrun hfinal hγ

/-- Exponent collapse for plugging a certified `dim-4` Hermite oracle (`h = 2^(1/4)`, `κ = 3`):
achieves `γ = (1 + ε) * 2^((n - 1) / 12)`, a 3x exponent improvement over `δ = 3/4` LLL (`2^((n-1)/4)`). -/
theorem dbkz_dim4_oracle_factor (n : ℕ) (ε : ℝ) :
    (1 + ε) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (((n : ℝ) - 1) / (3 : ℝ)) =
      (1 + ε) * (2 : ℝ) ^ (((n : ℝ) - 1) / 12) := by
  rw [← Real.rpow_mul zero_le_two]
  congr 2
  ring

/-- Exponent collapse for plugging a certified `dim-2` Lagrange oracle (`h = (4/3)^(1/4)`, `κ = 1`):
achieves `γ = (1 + ε) * (4/3)^((n - 1) / 4)`. -/
theorem dbkz_dim2_oracle_factor (n : ℕ) (ε : ℝ) :
    (1 + ε) * (((4 : ℝ) / 3) ^ ((1 : ℝ) / 4)) ^ (((n : ℝ) - 1) / (1 : ℝ)) =
      (1 + ε) * ((4 : ℝ) / 3) ^ (((n : ℝ) - 1) / 4) := by
  rw [← Real.rpow_mul (by norm_num)]
  congr 2
  ring

end HermiteSVP.AnthropicLattice.DualBKZ
