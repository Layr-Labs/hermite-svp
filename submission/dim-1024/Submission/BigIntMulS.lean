import Submission.BigIntMul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

section _mod_Submission_AnthropicLattice_DualBKZ
/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Cited/ALNS20/Analysis.lean`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC), implementing `[ALNS20, Theorem 2.3]` / `[ALS21, Theorem 2.23]`,
stripped of abstract word-RAM (`QL.Host`/`QL.Run`) wrappers and bridged directly to
`HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`, Lean v4.36.0).
-/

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
`80 * N * κ * (κ+1) ≥ 7 * L * (4*κ*(κ+1) + n^2)`, using the two sweeps per tour
(each contracting the envelope by `(1 - ξ)`), replacing the cruder
`2*n^2*L ≤ κ^2*N`. -/
theorem tours_suffice_sharp {n κ N B L : ℕ} {b ε : ℝ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hb : 1 ≤ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hB : 5 * b ≤ (2 : ℝ) ^ B)
    (hL : (n : ℝ) * (B : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 7 * (L : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) ≤
      80 * (N : ℝ) * (κ : ℝ) * ((κ : ℝ) + 1)) :
    (1 - xi n κ) ^ (2 * N) * Real.log b * (n : ℝ) ≤ Real.log (1 + ε) := by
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
  have hNxi : (7 / 10 : ℝ) * (L : ℝ) ≤ (2 * (N : ℝ)) * xi n κ := by
    have hDpos : 0 < 4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2 := by positivity
    have hxi_eq : xi n κ = 4 * (κ : ℝ) * ((κ : ℝ) + 1) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) := by
      unfold xi
      field_simp
    have hrew : (2 * (N : ℝ)) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2)) =
        ((2 * (N : ℝ)) * (4 * (κ : ℝ) * ((κ : ℝ) + 1))) /
        (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) := by ring
    rw [hxi_eq, hrew, le_div_iff₀ hDpos]
    nlinarith [hN]
  have hXexp : X ≤ Real.exp ((2 * (N : ℝ)) * xi n κ) := by
    calc X ≤ (2 : ℝ) ^ L := hX_le
      _ = Real.exp ((L : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) L, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring_nf
      _ ≤ Real.exp ((2 * (N : ℝ)) * xi n κ) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hlog2_le, hNxi]
  have hpow_le : (1 - xi n κ) ^ (2 * N) ≤ X⁻¹ := by
    calc (1 - xi n κ) ^ (2 * N)
        ≤ Real.exp (-((2 * (N : ℝ)) * xi n κ)) := by
            have h1sub : 1 - xi n κ ≤ Real.exp (-xi n κ) := by
              linarith [Real.add_one_le_exp (-xi n κ)]
            calc (1 - xi n κ) ^ (2 * N)
                ≤ (Real.exp (-xi n κ)) ^ (2 * N) :=
                    pow_le_pow_left₀ (one_sub_xi_nonneg n κ) h1sub (2 * N)
              _ = Real.exp (-((2 * (N : ℝ)) * xi n κ)) := by
                    rw [← Real.exp_nat_mul]
                    congr 1
                    push_cast
                    ring
      _ = 1 / Real.exp ((2 * (N : ℝ)) * xi n κ) := by rw [one_div, Real.exp_neg]
      _ ≤ 1 / X := by gcongr
      _ = X⁻¹ := by rw [one_div]
  have htwo_pow_le : (2 : ℝ) ^ ε ≤ 1 + ε := by
    have h := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (p := ε) (by norm_num) h0.le h1
    simpa [one_add_one_eq_two, mul_one] using h
  have hlogb_le : Real.log b ≤ Real.log (5 * b) :=
    Real.log_le_log (by linarith) (by linarith)
  calc (1 - xi n κ) ^ (2 * N) * Real.log b * (n : ℝ)
      ≤ X⁻¹ * Real.log (5 * b) * (n : ℝ) := by
        have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb
        have hXinv_nn : 0 ≤ X⁻¹ := inv_nonneg.mpr hX_pos.le
        have h1' : (1 - xi n κ) ^ (2 * N) * Real.log b ≤ X⁻¹ * Real.log (5 * b) :=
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

/-- One complete DBKZ tour contracts `Near h κ r` by `(1 - xi n κ) ^ 2` (both sweeps). -/
theorem dbkz_tour_contract {n κ : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hnear : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t)
    (htour : DBKZTour h κ C C') :
    SameLattice C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) ^ 2 * r) C' t := by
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
  have heq : (1 - xi n κ) * ((1 - xi n κ) * r) = (1 - xi n κ) ^ 2 * r := by ring
  rwa [heq] at hrefl

/-- `N` sequential DBKZ tours contract `Near h κ r` by `(1 - xi n κ) ^ (2 * N)` (two sweeps per tour). -/
theorem dbkz_run_contract {n κ N : ℕ} {h r : ℝ} {C C' : Basis n}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r)
    (hnear : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t)
    (hrun : DBKZRun h κ N C C') :
    SameLattice C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) ^ (2 * N) * r) C' t := by
  induction hrun with
  | zero C =>
    exact ⟨SameLattice.refl C, by simpa using hnear⟩
  | @succ k C D E _ htour ih =>
    obtain ⟨hs1, hnearD⟩ := ih hnear
    have hrk : 0 ≤ (1 - xi n κ) ^ (2 * k) * r :=
      mul_nonneg (pow_nonneg (one_sub_xi_nonneg n κ) (2 * k)) hr
    obtain ⟨hs2, hnearE⟩ := dbkz_tour_contract hκ hn hrk hnearD htour
    refine ⟨hs1.trans hs2, fun t ht ht' => ?_⟩
    have h2 : (1 - xi n κ) ^ 2 * ((1 - xi n κ) ^ (2 * k) * r) =
        (1 - xi n κ) ^ (2 * (k + 1)) * r := by
      rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]
    have hE := hnearE t ht ht'
    rwa [h2] at hE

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
    (mul_nonneg (pow_nonneg (one_sub_xi_nonneg n κ) (2 * N)) hstart_nn)
    (hnearC (κ + 1) hn le_rfl) hfinal
  have hpow2 : (1 - xi n κ) ^ (2 * N) ≤ (1 - xi n κ) ^ N := by
    have h0' : (0 : ℝ) ≤ 1 - xi n κ := one_sub_xi_nonneg n κ
    have h1' : 1 - xi n κ ≤ 1 := by linarith [xi_nonneg n κ]
    exact pow_le_pow_of_le_one h0' h1' (show N ≤ 2 * N by omega)
  have hstep' : logVol D 1 ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) +
      (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) + logVol C n / (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (2 * Real.log b) * (n : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hb)) (Nat.cast_nonneg n)
    have hmul : (1 - xi n κ) ^ (2 * N) * (2 * Real.log b) * (n : ℝ) ≤
        (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) := by
      calc (1 - xi n κ) ^ (2 * N) * (2 * Real.log b) * (n : ℝ)
          = (1 - xi n κ) ^ (2 * N) * ((2 * Real.log b) * (n : ℝ)) := by ring
        _ ≤ (1 - xi n κ) ^ N * ((2 * Real.log b) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow2 hnn
        _ = (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) := by ring
    linarith [hstep, hmul]
  have hvoln : logVol C n = logVol B n := by
    unfold logVol
    rw [vol_self, vol_self]
    have hsq : C.det ^ 2 = B.det ^ 2 := hs1.det_sq_eq
    exact congrArg Real.log (by exact_mod_cast hsq)
  have htours := tours_suffice hκ hn hb h0 h1 hN
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  calc logVol D 1
      ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) +
          (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) + logVol C n / (n : ℝ) := hstep'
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

end _mod_Submission_AnthropicLattice_DualBKZ

section _mod_Submission_AnthropicLattice_LLLCore
/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Lattice/Reduce/`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC) for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
-/

namespace HermiteSVP.AnthropicLattice

open Matrix Finset Real

/-! ## Generalized Siegel / Lovász Reduction and `[LLL82]` Hermite-SVP Bounds -/

/-- Generalized Siegel condition `‖b_i*‖² ≤ β * ‖b_{i+1}*‖²` for all `i + 1 < n`.
For `δ`-LLL (`δ ∈ (1/4, 1)`) with size-reduction `|μ| ≤ 1/2`, Lovász implies Siegel with `β = 1 / (δ - 1/4)`
(`β = 2` for standard `δ = 3/4`; `β = 50/37` for `δ = 99/100`). -/
def IsSiegelReduced {n : ℕ} (β : ℝ) (B : Basis n) : Prop :=
  ∀ i : ℕ, i + 1 < n → gsSq B i ≤ β * gsSq B (i + 1)

theorem IsSiegelReduced.gsSq_le {n : ℕ} {β : ℝ} {B : Basis n}
    (hβ : 0 ≤ β) (hred : IsSiegelReduced β B)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    gsSq B i ≤ β ^ (j - i) * gsSq B j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; simp
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    · have hik : i ≤ k := Nat.le_of_lt_succ hlt
      have hk : k < n := Nat.lt_of_succ_lt hj
      have h1 : gsSq B i ≤ β ^ (k - i) * gsSq B k := ih hik hk
      have h2 : gsSq B k ≤ β * gsSq B (k + 1) := hred k hj
      calc gsSq B i
          ≤ β ^ (k - i) * gsSq B k := h1
        _ ≤ β ^ (k - i) * (β * gsSq B (k + 1)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ _)
        _ = β ^ (k + 1 - i) * gsSq B (k + 1) := by
            rw [← mul_assoc, ← pow_succ, Nat.succ_sub hik]

theorem sum_range_id_eq (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ m =>
        change (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1)
        ring
  omega

/-- `[LLL82]` first-vector determinant bound: `‖b_0‖^(2n) ≤ β^(n(n-1)/2) * |det B|²`. -/
theorem IsSiegelReduced.gsSq_zero_pow_le_vol {n : ℕ} {β : ℝ} {B : Basis n}
    (hB : B.det ≠ 0) (hβ : 0 ≤ β) (hred : IsSiegelReduced β B) :
    (gsSq B 0) ^ n ≤ β ^ (n * (n - 1) / 2) * vol B n := by
  rw [vol_eq_prod_gsSq hB n]
  have hprod : ∀ m ≤ n, ∏ _i ∈ Finset.range m, gsSq B 0 ≤
      ∏ i ∈ Finset.range m, (β ^ i * gsSq B i) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hk : k < n := hm
      have hnonneg : 0 ≤ ∏ _i ∈ Finset.range k, gsSq B 0 :=
        Finset.prod_nonneg fun _ _ => (gsSq_pos hB 0).le
      exact mul_le_mul (ih (Nat.le_of_lt hk))
        (by simpa using hred.gsSq_le hβ (Nat.zero_le k) hk)
        (gsSq_pos hB 0).le (by exact hnonneg.trans (ih (Nat.le_of_lt hk)))
  calc (gsSq B 0) ^ n
      = ∏ _i ∈ Finset.range n, gsSq B 0 := by simp
    _ ≤ ∏ i ∈ Finset.range n, (β ^ i * gsSq B i) := hprod n le_rfl
    _ = (∏ i ∈ Finset.range n, β ^ i) * (∏ i ∈ Finset.range n, gsSq B i) :=
        Finset.prod_mul_distrib
    _ = β ^ (∑ i ∈ Finset.range n, i) * (∏ i ∈ Finset.range n, gsSq B i) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = β ^ (n * (n - 1) / 2) * (∏ i ∈ Finset.range n, gsSq B i) := by
        rw [sum_range_id_eq]

/-- Direct `HermiteSVP.HermiteShortVector` certificate from any Siegel-reduced basis `C` of `B`:
achieves exact Hermite factor `γ = β^((n-1)/4)`. -/
theorem hermiteShortVector_of_siegelReduced {n a b : ℕ} {β : ℝ} {B C : Basis n}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hβ : 1 ≤ β) (hred : IsSiegelReduced β C)
    (hγ : β ^ (((n - 1 : ℕ) : ℝ) / 4) ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) := by
  have hC : C.det ≠ 0 := hsame.det_ne_zero hB
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hγ_pos : 0 < β ^ (((n - 1 : ℕ) : ℝ) / 4) := Real.rpow_pos_of_pos hβ_pos _
  apply hermiteShortVector_of_logVol_one hn hB hsame hγ_pos hγ
  have hpow := hred.gsSq_zero_pow_le_vol hC hβ_pos.le
  rw [gsSq_zero hn C, ← vol_one hn C] at hpow
  have hvol1_pos : 0 < vol C 1 := vol_pos hC 1
  have hvoln_eq : vol C n = vol B n := by
    rw [vol_self, vol_self]
    have hsq : C.det ^ 2 = B.det ^ 2 := hsame.det_sq_eq
    exact_mod_cast hsq
  rw [hvoln_eq] at hpow
  have hvoln_pos : 0 < vol B n := vol_pos hB n
  have hlog_pow : Real.log ((vol C 1) ^ n) ≤ Real.log (β ^ (n * (n - 1) / 2) * vol B n) :=
    Real.log_le_log (pow_pos hvol1_pos n) (by exact hpow)
  rw [Real.log_pow, Real.log_mul (pow_pos hβ_pos _).ne' hvoln_pos.ne', Real.log_pow] at hlog_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    exact_mod_cast Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)
  rw [Real.log_rpow hβ_pos]
  rw [hdiv] at hlog_pow
  have hstep : (n : ℝ) * Real.log (vol C 1) ≤
      (n : ℝ) * (2 * (((n - 1 : ℕ) : ℝ) / 4 * Real.log β) + Real.log (vol B n) / (n : ℝ)) := by
    have hring : (n : ℝ) * (2 * (((n - 1 : ℕ) : ℝ) / 4 * Real.log β) + Real.log (vol B n) / (n : ℝ)) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 * Real.log β + Real.log (vol B n) := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_left hstep hn_pos

/-- Specialized `δ = 3/4` LLL (`β = 2`) Hermite-SVP certificate: `γ = 2^((n-1)/4)`. -/
theorem hermiteShortVector_of_lll34 {n a b : ℕ} {B C : Basis n}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hred : IsSiegelReduced 2 C)
    (hγ : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 4) ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) :=
  hermiteShortVector_of_siegelReduced hn hB hsame (by norm_num) hred hγ

/-! ## Lovász Potential `D(B)` and Explicit Worst-Case LLL Swap Termination Bound -/

/-- The Lovász potential `D(B) = ∏_{t=1}^{n-1} vol(B, t)` (`[LLL82, (1.23)]`). -/
def pot {n : ℕ} (B : Basis n) : ℝ :=
  ∏ t ∈ Finset.Ico 1 n, vol B t

theorem one_le_pot {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : 1 ≤ pot B := by
  unfold pot
  induction (Finset.Ico 1 n) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (one_le_vol hB a) ih

theorem pot_pos {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : 0 < pot B :=
  lt_of_lt_of_le zero_lt_one (one_le_pot hB)

/-- Explicit upper bound on `pot B` from `Challenge.lean`'s `EntriesFit bits B`. -/
theorem pot_le_of_entriesFit {n bits : ℕ} {B : Basis n}
    (hB : B.det ≠ 0) (hfit : EntriesFit bits B) :
    pot B ≤ ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (n * (n - 1) / 2) := by
  unfold pot
  set M : ℝ := (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2
  have hM : 0 ≤ M := by positivity
  have hsum : ∑ t ∈ Finset.Ico 1 n, t = n * (n - 1) / 2 := by
    rw [← sum_range_id_eq n]
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext x; simp; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
  have hprod_le : ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ n) →
      ∏ t ∈ s, vol B t ≤ ∏ t ∈ s, M ^ t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le : a ≤ n := hs a (Finset.mem_insert_self a s)
      have hs_le : ∀ t ∈ s, t ≤ n := fun t ht => hs t (Finset.mem_insert_of_mem ht)
      exact mul_le_mul (vol_le_of_entriesFit hB hfit ha_le) (ih hs_le)
        (Finset.prod_nonneg fun t _ => (vol_pos hB t).le) (pow_nonneg hM a)
  calc ∏ t ∈ Finset.Ico 1 n, vol B t
      ≤ ∏ t ∈ Finset.Ico 1 n, M ^ t := hprod_le _ (fun t ht => (Finset.mem_Ico.mp ht).2.le)
    _ = M ^ (∑ t ∈ Finset.Ico 1 n, t) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ = M ^ (n * (n - 1) / 2) := by rw [hsum]

/-- One Lovász swap at index `k ∈ [1, n)` that leaves all `t ≠ k` leading volumes invariant
and drops `vol C' k ≤ δ * vol C k` contracts `pot C' ≤ δ * pot C`. -/
theorem pot_swap_le {n k : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hk1 : 1 ≤ k) (hkn : k < n)
    (hdrop : vol C' k ≤ δ * vol C k)
    (hrest : ∀ t ∈ Finset.Ico 1 n, t ≠ k → vol C' t = vol C t) :
    pot C' ≤ δ * pot C := by
  have hk_mem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk1, hkn⟩
  rw [pot, pot, ← Finset.mul_prod_erase _ _ hk_mem, ← Finset.mul_prod_erase _ _ hk_mem, ← mul_assoc]
  have herase : ∏ t ∈ (Finset.Ico 1 n).erase k, vol C' t =
      ∏ t ∈ (Finset.Ico 1 n).erase k, vol C t :=
    Finset.prod_congr rfl fun t ht => hrest t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
  rw [herase]
  exact mul_le_mul_of_nonneg_right hdrop (Finset.prod_nonneg fun t _ => (vol_pos hC t).le)

/-- Explicit worst-case LLL swap count bound: if `S` Lovász swaps contract `pot` by `δ ∈ (0, 1)`
per swap starting from `B₀`, then `S ≤ log (pot B₀) / log (1 / δ)`. -/
theorem lll_swaps_le_log_pot {n S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrun : pot B_S ≤ δ ^ S * pot B₀) :
    (S : ℝ) ≤ Real.log (pot B₀) / Real.log (1 / δ) := by
  have h1 : 1 ≤ δ ^ S * pot B₀ := (one_le_pot hBS).trans hrun
  have hlog : 0 ≤ Real.log (δ ^ S * pot B₀) := Real.log_nonneg h1
  rw [Real.log_mul (pow_pos hδ0 S).ne' (pot_pos hB₀).ne', Real.log_pow] at hlog
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hneg : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [le_div_iff₀ hlog_inv, hneg]
  linarith

/-- Explicit RV64IM swap count upper bound directly in terms of `EntriesFit bits B₀`. -/
theorem lll_swaps_le_of_entriesFit {n bits S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hfit : EntriesFit bits B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrun : pot B_S ≤ δ ^ S * pot B₀) :
    (S : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) *
      Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  calc (S : ℝ)
      ≤ Real.log (pot B₀) / Real.log (1 / δ) := lll_swaps_le_log_pot hB₀ hBS hδ0 hδ1 hrun
    _ ≤ Real.log (((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (n * (n - 1) / 2)) / Real.log (1 / δ) :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (pot_pos hB₀) (pot_le_of_entriesFit hB₀ hfit)) hlog_inv.le
    _ = ((n * (n - 1) / 2 : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
        rw [Real.log_pow]

end HermiteSVP.AnthropicLattice

end _mod_Submission_AnthropicLattice_LLLCore

section _mod_Submission_AnthropicLattice_BlockBridge
/-
Copyright (c) 2026 Anthropic, PBC. Adapted for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Block-unimodular invariance bridge: proves that any unimodular column transform `U`
fixing columns `< a` and `≥ a + k` while keeping columns `[a, a + k)` inside the span of `[0, a + k)`
(including arbitrary size-reduction against `[0, a)` plus any `GL_k(ℤ)` block update on `[a, a + k)`)
preserves all leading Gram volumes `vol (C * U) j = vol C j` for `j ≤ a` and `a + k ≤ j`.

Immediate corollaries:
1. `IsBlockUnimodular.blockStep`: discharges `DualBKZ.BlockStep.same` and `DualBKZ.BlockStep.outside`.
2. `vol_colUpdate_eq` / `pot_colUpdate_eq`: size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves every `vol` and `pot`.
3. `vol_colSwap_adj_ne`: adjacent LLL swap `C_{k-1} ↔ C_k` preserves `vol` at all `t ≠ k` (for `LLLCore.pot_swap_le`).
-/

namespace HermiteSVP.AnthropicLattice

open Matrix Finset Real HermiteSVP.AnthropicLattice.DualBKZ

/-- A unimodular column transform `U ∈ GL_n(ℤ)` acting on columns `[a, a + k)` (optionally
size-reducing them against columns `< a`) and acting as the identity outside `[a, a + k)`. -/
structure IsBlockUnimodular {n : ℕ} (a k : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimodular : IsUnit U.det
  fixLeft : ∀ r c : Fin n, c.val < a → U r c = if r = c then 1 else 0
  upperBlock : ∀ r c : Fin n, c.val < a + k → a + k ≤ r.val → U r c = 0
  fixRight : ∀ r c : Fin n, a + k ≤ c.val → U r c = if r = c then 1 else 0

theorem IsBlockUnimodular.vol_eq_of_le {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (hja : j ≤ a) :
    vol (C * U) j = vol C j := by
  unfold vol intVol
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceDIte]
    congr 1
    have hlead : lead (colGram (C * U)) hj = lead (colGram C) hj := by
      have hcol : ∀ (x : Fin n) (c : Fin j),
          (C * U) x (Fin.castLE hj c) = C x (Fin.castLE hj c) := by
        intro x c
        have hc : (Fin.castLE hj c).val < a := lt_of_lt_of_le c.isLt hja
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hj c)]
        · simp [hU.fixLeft _ _ hc]
        · intro y _ hy
          rw [hU.fixLeft y _ hc]
          simp [hy]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      ext p q
      change ∑ x : Fin n, (C * U) x (Fin.castLE hj p) * (C * U) x (Fin.castLE hj q) =
        ∑ x : Fin n, C x (Fin.castLE hj p) * C x (Fin.castLE hj q)
      simp only [hcol]
    rw [hlead]
  · simp [hj]

theorem IsBlockUnimodular.vol_eq_of_ge {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (haj : a + k ≤ j) :
    vol (C * U) j = vol C j := by
  unfold vol intVol
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceDIte]
    have hzero : ∀ r c : Fin n, c.val < j → j ≤ r.val → U r c = 0 := by
      intro r c hc hr
      by_cases hck : c.val < a + k
      · exact hU.upperBlock r c hck (le_trans haj hr)
      · rw [hU.fixRight r c (Nat.le_of_not_lt hck)]
        have hne : r ≠ c := fun h => by subst h; omega
        simp [hne]
    have hfix : ∀ r c : Fin n, j ≤ c.val → U r c = if r = c then 1 else 0 :=
      fun r c hc => hU.fixRight r c (le_trans haj hc)
    let Uj : Matrix (Fin j) (Fin j) ℤ := lead U hj
    have hmul_col : ∀ (x : Fin n) (c : Fin j),
        (C * U) x (Fin.castLE hj c) = ∑ y : Fin j, C x (Fin.castLE hj y) * Uj y c := by
      intro x c
      rw [Matrix.mul_apply]
      have himg : ∑ y : Fin j, C x (Fin.castLE hj y) * Uj y c =
          ∑ y ∈ Finset.univ.image (Fin.castLE hj), C x y * U y (Fin.castLE hj c) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hj h)]
        rfl
      rw [himg]
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      have hy_ge : j ≤ y.val := by
        by_contra hlt
        push Not at hlt
        exact hy (Finset.mem_image.mpr ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hzero y (Fin.castLE hj c) c.isLt hy_ge, mul_zero]
    have hlead : lead (colGram (C * U)) hj = Ujᵀ * lead (colGram C) hj * Uj := by
      ext p q
      simp only [lead, colGram, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ x : Fin n, (C * U) x (Fin.castLE hj p) * (C * U) x (Fin.castLE hj q)
          = ∑ x : Fin n,
              (∑ y : Fin j, C x (Fin.castLE hj y) * Uj y p) *
              (∑ z : Fin j, C x (Fin.castLE hj z) * Uj z q) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hmul_col x p, hmul_col x q]
        _ = ∑ x : Fin n, ∑ y : Fin j, ∑ z : Fin j,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y : Fin j, ∑ x : Fin n, ∑ z : Fin j,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q :=
              Finset.sum_comm
        _ = ∑ y : Fin j, ∑ z : Fin j, ∑ x : Fin n,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ z : Fin j, ∑ y : Fin j, ∑ x : Fin n,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q :=
              Finset.sum_comm
        _ = ∑ z : Fin j, (∑ y : Fin j, Uj y p *
              ∑ x : Fin n, C x (Fin.castLE hj y) * C x (Fin.castLE hj z)) * Uj z q := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    have hUj_det : Uj.det = U.det := by
      let e : Fin j ⊕ Fin (n - j) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hj))
      let Ublk : Matrix (Fin j ⊕ Fin (n - j)) (Fin j ⊕ Fin (n - j)) ℤ := U.submatrix e e
      have hdet_eq : U.det = Ublk.det := (Matrix.det_submatrix_equiv_self e U).symm
      have h11 : Ublk.toBlocks₁₁ = Uj := by
        ext r c
        change U (e (Sum.inl r)) (e (Sum.inl c)) = U (Fin.castLE hj r) (Fin.castLE hj c)
        congr 1
      have h21 : Ublk.toBlocks₂₁ = 0 := by
        ext r c
        change U (e (Sum.inr r)) (e (Sum.inl c)) = 0
        have hr : j ≤ (e (Sum.inr r)).val := by simp [e]
        have hc : (e (Sum.inl c)).val < j := by simp [e]
        exact hzero _ _ hc hr
      have h22 : Ublk.toBlocks₂₂ = 1 := by
        ext r c
        change U (e (Sum.inr r)) (e (Sum.inr c)) = if r = c then 1 else 0
        have hc : j ≤ (e (Sum.inr c)).val := by simp [e]
        rw [hfix _ _ hc]
        have hiff : e (Sum.inr r) = e (Sum.inr c) ↔ r = c := by
          constructor
          · intro h; exact Sum.inr.inj (e.injective h)
          · intro h; rw [h]
        simp [hiff]
      have hblk : Ublk = Matrix.fromBlocks Uj Ublk.toBlocks₁₂ 0 1 := by
        rw [← h11, ← h21, ← h22]
        exact (Matrix.fromBlocks_toBlocks Ublk).symm
      rw [hdet_eq, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have hUj_sq : Uj.det ^ 2 = 1 := by
      rw [hUj_det]
      rcases Int.isUnit_iff.mp hU.unimodular with h1 | h1 <;> rw [h1] <;> ring
    have hdet_lead : (lead (colGram (C * U)) hj).det = (lead (colGram C) hj).det := by
      rw [hlead, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc Uj.det * (lead (colGram C) hj).det * Uj.det
          = Uj.det ^ 2 * (lead (colGram C) hj).det := by ring
        _ = (lead (colGram C) hj).det := by rw [hUj_sq, one_mul]
    rw [hdet_lead]
  · simp [hj]

theorem IsBlockUnimodular.vol_eq_outside {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (hout : j ≤ a ∨ a + k ≤ j) :
    vol (C * U) j = vol C j := by
  rcases hout with hle | hge
  · exact hU.vol_eq_of_le C hle
  · exact hU.vol_eq_of_ge C hge

/-- Build a `DualBKZ.BlockStep` directly from a block-unimodular matrix `U` on `[a, a + κ + 1)`
and the local block HSVP gain inequality. -/
theorem IsBlockUnimodular.blockStep {n κ a s t u : ℕ} {h : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hgain : logVol (C * U) s ≤
      logVol C t + (2 * Real.log h + (logVol C u - logVol C t) / ((κ : ℝ) + 1))) :
    BlockStep h κ a s t u C (C * U) where
  same := ⟨U, hU.unimodular, rfl⟩
  outside := fun j _ hout => by
    unfold logVol
    have hout' : j ≤ a ∨ a + (κ + 1) ≤ j := by
      rcases hout with h1 | h2
      · exact .inl h1
      · exact .inr (by omega)
    exact le_of_eq (by rw [hU.vol_eq_outside C hout'])
  gain := hgain

/-- Elementary size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves every leading volume `vol`. -/
theorem vol_colUpdate_eq {n : ℕ} (C : Basis n) {i j : Fin n} (hji : j < i) (q : ℤ) (t : ℕ) :
    vol (colUpdate C i j q) t = vol C t := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection j i (-q)
  have hne : j ≠ i := ne_of_lt hji
  have hCU : colUpdate C i j q = C * U := by
    ext r c
    by_cases hc : c = i
    · subst hc
      simp [colUpdate, U, Matrix.mul_transvection_apply_same, sub_eq_add_neg, mul_comm]
    · simp [colUpdate, U, Matrix.mul_transvection_apply_of_ne, hc]
  have hU : IsBlockUnimodular i.val 1 U := by
    refine ⟨by simp [U, Matrix.det_transvection_of_ne j i hne], ?_, ?_, ?_⟩
    · intro r c hc
      have hci : i ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, Matrix.one_apply, hci]
    · intro r c hc hr
      have hrj : j ≠ r := fun h => by
        have hval := congrArg Fin.val h
        have hlt : j.val < i.val := hji
        omega
      have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, hrc, hrj]
    · intro r c hc
      have hci : i ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, Matrix.one_apply, hci]
  rw [hCU]
  exact hU.vol_eq_outside C (by omega)

/-- Elementary size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves the Lovász potential `pot`. -/
theorem pot_colUpdate_eq {n : ℕ} (C : Basis n) {i j : Fin n} (hji : j < i) (q : ℤ) :
    pot (colUpdate C i j q) = pot C := by
  unfold pot
  exact Finset.prod_congr rfl fun t _ => vol_colUpdate_eq C hji q t

/-- Adjacent column swap `C_{k-1} ↔ C_k` (`1 ≤ k < n`) preserves `vol` at every index `t ≠ k`,
directly discharging `LLLCore.pot_swap_le`'s `hrest`. -/
theorem vol_colSwap_adj_ne {n k t : ℕ} (C : Basis n) (hk1 : 1 ≤ k) (hkn : k < n) (htk : t ≠ k) :
    vol (colSwap C ⟨k - 1, by omega⟩ ⟨k, hkn⟩) t = vol C t := by
  let i : Fin n := ⟨k - 1, by omega⟩
  let j : Fin n := ⟨k, hkn⟩
  let U : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Equiv.swap i j)
  have hUU : U * U = 1 := by
    ext a c
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hunit : IsUnit U.det :=
    isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hUU, Matrix.det_one]⟩
  have hCU : colSwap C i j = C * U := by
    ext r c
    simp [colSwap, U, Matrix.mul_apply, Matrix.one_apply]
  have hU : IsBlockUnimodular (k - 1) 2 U := by
    refine ⟨hunit, ?_, ?_, ?_⟩
    · intro r c hc
      have hci : c ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hcj : c ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      simp [U, Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne hci hcj]
    · intro r c hc hr
      have hri : r ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hrj : r ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      have hswap_ne : r ≠ Equiv.swap i j c := by
        intro heq
        by_cases hci : c = i
        · subst hci; simp [Equiv.swap_apply_left] at heq; exact hrj heq
        · by_cases hcj : c = j
          · subst hcj; simp [Equiv.swap_apply_right] at heq; exact hri heq
          · rw [Equiv.swap_apply_of_ne_of_ne hci hcj] at heq; exact hrc heq
      simp [U, hswap_ne]
    · intro r c hc
      have hci : c ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hcj : c ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      simp [U, Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne hci hcj]
  rw [hCU]
  exact hU.vol_eq_outside C (by omega)

end HermiteSVP.AnthropicLattice

end _mod_Submission_AnthropicLattice_BlockBridge
