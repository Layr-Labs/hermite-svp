module

public import Submission.Compressor.Dual.MathCore
public import Submission.Compressor.Dual.MathSuffix
public import Submission.Compressor.Dual.MathModeB

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpened Unconditional Dual Compression Bounds (`Compressor.Dual.MathSharp`)

Formalizes the sharpened unconditional theorems aligning `Compressor.Dual.Math` 100% with
`compressor-work/dual/dual-design.md`:
1. `max_suffix_spread_tight_rising`: half-exponent rising spread
   `(r a / r b)^2 ≤ q^(t - s₀ - 1 - (a - b))` for `s₀ ≤ b < a < t`.
2. `dual_transfer_of_upperTriangular_error` & `primal_transfer_of_upperTriangular_error`:
   improved determinant transfer `(1 + η)/(1 - η_diag)` (Mode A) and `(1 + η_diag)/(1 - η)`
   (Mode B / primal) for upper-triangular `F`.
3. `compensated_round_upper_sharp_cap`: size-reduced entry cap `|Z i j| ≤ H` for integer `H`
   (saving 1 full bit over `H + k/2`).
4. `dualCap_worst_case_covolume`: exact worst-case Dual Diagonal Capping covolume loss over all
   max-covolume-suffix sequences via the 4-line bijection `π`.
5. `modeB_single_exp_convolution_bound` & `modeB_single_exp_perturbation`:
   single-exponential perturbation bound on `F_inv = diag(r_rev⁻¹) (M_rev⁻¹ R N⁻¹) diag(r_rev)`
   with base `q * (1 + c)`.
6. `self_dual_trichotomy` & `exists_self_dual_trichotomy`: exact Mode C Self-Dual Disjointness
   Trichotomy `(k_pref = k ∧ s₀ = 0) ∨ k_pref ≤ s₀`.
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Dual

@[expose] public section

-- =====================================================================
-- 1. Tight Half-Exponent Rising Spread on a Max-Covolume Suffix
-- =====================================================================

private theorem chain_step_bound {t : ℕ} (r : Fin t → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (v : ℕ) (hv : v < t) (u : ℕ) (huv : u ≤ v) :
    r ⟨u, by omega⟩ ≤ q ^ (v - u) * r ⟨v, hv⟩ := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    subst hu
    simp
  | succ v ih =>
    by_cases huv' : u ≤ v
    · calc r ⟨u, by omega⟩
          ≤ q ^ (v - u) * r ⟨v, by omega⟩ := ih (by omega) huv'
        _ ≤ q ^ (v - u) * (q * r ⟨v + 1, hv⟩) :=
            mul_le_mul_of_nonneg_left (hstep v hv) (pow_nonneg hq0 _)
        _ = q ^ (v + 1 - u) * r ⟨v + 1, hv⟩ := by
            rw [show v + 1 - u = v - u + 1 by omega, pow_succ, mul_assoc]
    · have hu : u = v + 1 := by omega
      subst hu
      simp

/-- **Tight Rising Spread Bound on a Max-Covolume Suffix:**
For any maximizer `s₀ < t` of `suffixScale r` and any `s₀ ≤ b < a < t`:
`(r a / r b)^2 ≤ q^(t - s₀ - 1 - (a - b))`
and equivalently `r a / r b ≤ q^(((t - s₀ - 1 - (a - b) : ℕ) : ℝ) / 2)`. -/
theorem max_suffix_spread_tight_rising {t : ℕ} (r : Fin t → ℝ) (hr : ∀ i, 0 < r i)
    {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hmax : ∀ s ∈ Finset.range t, suffixScale r s ≤ suffixScale r s₀)
    (a b : Fin t) (hb : s₀ ≤ b.val) (hba : b < a) :
    (r a / r b) ^ 2 ≤ q ^ (t - s₀ - 1 - (a.val - b.val)) ∧
    r a / r b ≤ q ^ (((t - s₀ - 1 - (a.val - b.val) : ℕ) : ℝ) / 2) := by
  have hq0 : 0 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hba_val : b.val < a.val := hba
  have halt : a.val < t := a.isLt
  have hscale_pos : ∀ s < t, 0 < suffixScale r s := fun s _ =>
    rootDet_pos _ (suffixProd_pos r hr s)
  have hscale_pow : ∀ s < t, (suffixScale r s) ^ (t - s) = suffixProd r s := fun s hs =>
    rootDet_pow_self (suffixProd_pos r hr s).le (by omega)
  -- Helper: 2 * ∑_{d ∈ range m} d = m * (m - 1)
  have hsum_tri : ∀ m : ℕ, 2 * (∑ d ∈ Finset.range m, d) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring
  -- Step 1: On [s₀, b] (length m₁ = b - s₀ + 1), (suffixScale r s₀)^2 ≤ q^(b - s₀) * (r b)^2
  have hb1 : b.val + 1 < t := by omega
  let m₁ := b.val - s₀ + 1
  have hm₁_nz : m₁ ≠ 0 := by omega
  have hpref_prod_ge : (suffixScale r s₀) ^ m₁ ≤
      ∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1 := by
    have hsplit : suffixProd r s₀ =
        (∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1) *
        suffixProd r (b.val + 1) := by
      unfold suffixProd
      exact (Finset.prod_Ico_consecutive _ (by omega : s₀ ≤ b.val + 1) (by omega : b.val + 1 ≤ t)).symm
    have hle1 : suffixProd r (b.val + 1) ≤ (suffixScale r s₀) ^ (t - (b.val + 1)) := by
      rw [← hscale_pow (b.val + 1) hb1]
      exact pow_le_pow_left₀ (hscale_pos (b.val + 1) hb1).le
        (hmax (b.val + 1) (Finset.mem_range.mpr hb1)) _
    have hpow_split : (suffixScale r s₀) ^ (t - s₀) =
        (suffixScale r s₀) ^ m₁ * (suffixScale r s₀) ^ (t - (b.val + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hpos_pow : 0 < (suffixScale r s₀) ^ (t - (b.val + 1)) := pow_pos (hscale_pos s₀ hs₀) _
    have hpref_nn : 0 ≤ ∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1 :=
      Finset.prod_nonneg fun i hi => by
        have hit : i < t := by have := (Finset.mem_Ico.mp hi).2; omega
        rw [dite_eq_left hit]; exact (hr _).le
    apply le_of_mul_le_mul_right _ hpos_pow
    calc (suffixScale r s₀) ^ m₁ * (suffixScale r s₀) ^ (t - (b.val + 1))
        = suffixProd r s₀ := by rw [← hpow_split, hscale_pow s₀ hs₀]
      _ = (∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1) *
            suffixProd r (b.val + 1) := hsplit
      _ ≤ (∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1) *
            (suffixScale r s₀) ^ (t - (b.val + 1)) :=
          mul_le_mul_of_nonneg_left hle1 hpref_nn
  have hpref_prod_le : (∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1) ^ 2 ≤
      (q ^ (b.val - s₀) * (r b) ^ 2) ^ m₁ := by
    have hle : (∏ i ∈ Finset.Ico s₀ (b.val + 1), if h : i < t then r ⟨i, h⟩ else 1) ≤
        ∏ i ∈ Finset.Ico s₀ (b.val + 1), q ^ (b.val - i) * r b := by
      refine Finset.prod_le_prod₀ (fun i hi => by
        have hit : i < t := by have := (Finset.mem_Ico.mp hi).2; omega
        rw [dite_eq_left hit]; exact (hr _).le) fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      have hit : i < t := by omega
      rw [dite_eq_left hit]
      exact chain_step_bound r hq0 hstep b.val b.isLt i (by omega)
    have hprod_eval : ∏ i ∈ Finset.Ico s₀ (b.val + 1), q ^ (b.val - i) * r b =
        q ^ (∑ d ∈ Finset.range m₁, d) * (r b) ^ m₁ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
        show b.val + 1 - s₀ = m₁ by omega]
      congr 1
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_bij (fun i _ => b.val - i) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        obtain ⟨_, h21⟩ := Finset.mem_Ico.mp hi₁
        obtain ⟨_, h22⟩ := Finset.mem_Ico.mp hi₂
        omega
      · intro d hd
        have hdm : d < m₁ := Finset.mem_range.mp hd
        exact ⟨b.val - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsq := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => by
      have hit : i < t := by have := (Finset.mem_Ico.mp hi).2; omega
      rw [dite_eq_left hit]; exact (hr _).le) (hle.trans_eq hprod_eval) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm (∑ d ∈ Finset.range m₁, d) 2, hsum_tri m₁,
      mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show m₁ - 1 = b.val - s₀ by omega,
      mul_comm m₁ (b.val - s₀), mul_comm 2 m₁]
  have hstep1 : (suffixScale r s₀) ^ 2 ≤ q ^ (b.val - s₀) * (r b) ^ 2 := by
    have hpow : ((suffixScale r s₀) ^ 2) ^ m₁ ≤ (q ^ (b.val - s₀) * (r b) ^ 2) ^ m₁ := by
      rw [← pow_mul, mul_comm 2 m₁, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (hscale_pos s₀ hs₀).le _) hpref_prod_ge 2).trans hpref_prod_le
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hm₁_nz).mp hpow
  -- Step 2: On [a, t) (length m_a = t - a), (r a)^2 ≤ q^(t - 1 - a) * (suffixScale r s₀)^2
  let m_a := t - a.val
  have hma_nz : m_a ≠ 0 := by omega
  have hsuf_prod_le : (r a) ^ (2 * m_a) ≤ (q ^ (t - 1 - a.val) * (suffixScale r a.val) ^ 2) ^ m_a := by
    have hle : (r a) ^ m_a ≤ q ^ (∑ d ∈ Finset.range m_a, d) * suffixProd r a.val := by
      have hterm : ∏ _i ∈ Finset.Ico a.val t, r a ≤
          ∏ i ∈ Finset.Ico a.val t, q ^ (i - a.val) * (if h : i < t then r ⟨i, h⟩ else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => (hr a).le) fun i hi => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        rw [dite_eq_left h2]
        exact chain_step_bound r hq0 hstep i h2 a.val h1
      rw [Finset.prod_const, Nat.card_Ico, Finset.prod_mul_distrib] at hterm
      refine hterm.trans_eq ?_
      congr 1
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_bij (fun i _ => i - a.val) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        obtain ⟨h11, _⟩ := Finset.mem_Ico.mp hi₁
        obtain ⟨h12, _⟩ := Finset.mem_Ico.mp hi₂
        omega
      · intro d hd
        have hdm : d < m_a := Finset.mem_range.mp hd
        exact ⟨a.val + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsq := pow_le_pow_left₀ (pow_nonneg (hr a).le _) hle 2
    rw [← pow_mul, mul_comm m_a 2] at hsq
    refine hsq.trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm (∑ d ∈ Finset.range m_a, d) 2, hsum_tri m_a,
      mul_pow, ← pow_mul, ← pow_mul, show m_a - 1 = t - 1 - a.val by omega,
      mul_comm m_a (t - 1 - a.val), mul_comm 2 m_a, show m_a = t - a.val from rfl,
      pow_mul (suffixScale r a.val), hscale_pow a.val a.isLt]
  have hstep2 : (r a) ^ 2 ≤ q ^ (t - 1 - a.val) * (suffixScale r s₀) ^ 2 := by
    have hscale_a : (suffixScale r a.val) ^ 2 ≤ (suffixScale r s₀) ^ 2 :=
      pow_le_pow_left₀ (hscale_pos a.val a.isLt).le (hmax a.val (Finset.mem_range.mpr a.isLt)) 2
    have hpow : ((r a) ^ 2) ^ m_a ≤ (q ^ (t - 1 - a.val) * (suffixScale r a.val) ^ 2) ^ m_a := by
      rwa [← pow_mul]
    have h1 := (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hma_nz).mp hpow
    exact h1.trans (mul_le_mul_of_nonneg_left hscale_a (pow_nonneg hq0 _))
  -- Step 3: Multiply Steps 1 & 2
  have hsq_bound : (r a / r b) ^ 2 ≤ q ^ (t - s₀ - 1 - (a.val - b.val)) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hr b))]
    calc (r a) ^ 2
        ≤ q ^ (t - 1 - a.val) * (suffixScale r s₀) ^ 2 := hstep2
      _ ≤ q ^ (t - 1 - a.val) * (q ^ (b.val - s₀) * (r b) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hq0 _)
      _ = q ^ (t - 1 - a.val + (b.val - s₀)) * (r b) ^ 2 := by rw [← mul_assoc, ← pow_add]
      _ = q ^ (t - s₀ - 1 - (a.val - b.val)) * (r b) ^ 2 := by
          congr 2; omega
  refine ⟨hsq_bound, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (div_pos (hr a) (hr b)).le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq0] at hsqrt
  simpa only [div_eq_mul_inv, one_mul] using hsqrt

-- =====================================================================
-- 2. Upper-Triangular Determinant Transfer (Saves 1 Full Bit)
-- =====================================================================

/-- Upper-triangular determinant bounds: if `F.IsUpperTriangular` and `∀ i, |F i i| ≤ η_diag < 1`,
then `(1 - η_diag)^k ≤ |(1 + F).det| ≤ (1 + η_diag)^k`. -/
theorem upperTriangular_perturbation_det_bounds {k : ℕ} (F : Square k)
    (hFtri : F.IsUpperTriangular) {η_diag : ℝ}
    (hdiag : ∀ i, |F i i| ≤ η_diag) (hηd : η_diag < 1) :
    (1 - η_diag) ^ k ≤ |(1 + F).det| ∧ |(1 + F).det| ≤ (1 + η_diag) ^ k := by
  have h1Ftri : (1 + F).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt (show j < i from hij)
    simp [hne, hFtri hij]
  rw [Matrix.det_of_isUpperTriangular h1Ftri, Finset.abs_prod]
  have hterm : ∀ i : Fin k, 1 - η_diag ≤ |(1 + F) i i| ∧ |(1 + F) i i| ≤ 1 + η_diag := fun i => by
    have h1 : (1 + F) i i = 1 + F i i := by simp
    rw [h1]
    have hle := hdiag i
    have hlo : 1 - η_diag ≤ 1 + F i i := by linarith [(abs_le.mp hle).1]
    have hhi : 1 + F i i ≤ 1 + η_diag := by linarith [(abs_le.mp hle).2]
    rw [abs_of_pos (by linarith : 0 < 1 + F i i)]
    exact ⟨hlo, hhi⟩
  constructor
  · calc (1 - η_diag) ^ k
        = ∏ _i : Fin k, (1 - η_diag) := by simp
      _ ≤ ∏ i : Fin k, |(1 + F) i i| :=
          Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => (hterm i).1
  · calc ∏ i : Fin k, |(1 + F) i i|
        ≤ ∏ _i : Fin k, (1 + η_diag) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hterm i).2
      _ = (1 + η_diag) ^ k := by simp

/-- **Sharpened Mode A (Dual-to-Dual) Transfer for Upper-Triangular `F`:**
Improves the transfer factor from `(1 + η)/(1 - η)` to `(1 + η)/(1 - η_diag)` where
`η_diag = max_i |F i i|` (saving 1 full bit!). -/
theorem dual_transfer_of_upperTriangular_error {k : ℕ} (hk : k ≠ 0) (A Z F : Square k)
    {s η η_diag γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hZ : Z = (1 + F) * (s • A)) (hFtri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i, |F i i| ≤ η_diag) (hηd : η_diag < 1)
    (x : Space k) (hshort : ‖action (Z⁻¹)ᵀ x‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| k) :
    Z.det ≠ 0 ∧ ‖action (A⁻¹)ᵀ x‖ ≤ ((1 + η) / (1 - η_diag)) * γ * rootDet |(A⁻¹)ᵀ.det| k := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  obtain ⟨hZd, _⟩ := dual_basis_perturbation_eq A Z F hs hA hZ hF hη
  have hlo := (dual_norm_two_sided_bounds A Z F hs hA hZ hF hη x).1
  have hdet_eq := dual_det_perturbation_eq A Z F hZ
  have hdet_lo := (upperTriangular_perturbation_det_bounds F hFtri hdiag hηd).1
  have hFroot : rootDet |(1 + F).det⁻¹| k ≤ (1 - η_diag)⁻¹ := by
    have hpos1 : 0 < (1 - η_diag) ^ k := pow_pos (by linarith) k
    have hpos2 : 0 < |(1 + F).det| := lt_of_lt_of_le hpos1 hdet_lo
    have hinv_le : |(1 + F).det⁻¹| ≤ ((1 - η_diag)⁻¹) ^ k := by
      rw [abs_inv, inv_pow]
      exact (inv_le_inv₀ hpos2 hpos1).mpr hdet_lo
    have hmono := rootDet_mono (abs_nonneg _) hinv_le (n := k)
    rwa [rootDet_pow (by positivity) hk] at hmono
  have hdet_root : rootDet |(Z⁻¹)ᵀ.det| k ≤ (1 - η_diag)⁻¹ * s⁻¹ * rootDet |(A⁻¹)ᵀ.det| k := by
    rw [hdet_eq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _),
      rootDet_mul _ _ _ (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hs.le) _))
        (abs_nonneg _),
      rootDet_mul _ _ _ (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hs.le) _),
      rootDet_pow (inv_nonneg.mpr hs.le) hk]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFroot (inv_nonneg.mpr hs.le))
      (rootDet_nonneg _ _ (abs_nonneg _))
  refine ⟨hZd, ?_⟩
  have hA_le : ‖action (A⁻¹)ᵀ x‖ ≤ (1 + η) * s * ‖action (Z⁻¹)ᵀ x‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (1 + η) * s by positivity)
    have hsimp : (1 + η) * s * ((1 / (1 + η)) * s⁻¹ * ‖action (A⁻¹)ᵀ x‖) = ‖action (A⁻¹)ᵀ x‖ := by
      field_simp [hs.ne', (show 1 + η ≠ 0 by linarith)]
    linarith
  calc ‖action (A⁻¹)ᵀ x‖
      ≤ (1 + η) * s * ‖action (Z⁻¹)ᵀ x‖ := hA_le
    _ ≤ (1 + η) * s * (γ * rootDet |(Z⁻¹)ᵀ.det| k) :=
        mul_le_mul_of_nonneg_left hshort (by positivity)
    _ ≤ (1 + η) * s * (γ * ((1 - η_diag)⁻¹ * s⁻¹ * rootDet |(A⁻¹)ᵀ.det| k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdet_root hγ) (by positivity)
    _ = ((1 + η) / (1 - η_diag)) * γ * rootDet |(A⁻¹)ᵀ.det| k := by
        field_simp [hs.ne', (show 1 - η_diag ≠ 0 by linarith)]

/-- **Sharpened Mode B / Primal Transfer for Upper-Triangular `F`:**
Improves the transfer factor from `(1 + η)/(1 - η)` to `(1 + η_diag)/(1 - η)`. -/
theorem primal_transfer_of_upperTriangular_error {k : ℕ} (hk : k ≠ 0) (A R F : Square k)
    {s η η_diag γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hR : R = (1 + F) * (s • A)) (hFtri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i, |F i i| ≤ η_diag) (hηd : η_diag < 1)
    (x : Space k) (hshort : ‖action R x‖ ≤ γ * rootDet |R.det| k) :
    R.det ≠ 0 ∧ ‖action A x‖ ≤ ((1 + η_diag) / (1 - η)) * γ * rootDet |A.det| k := by
  have hFd := perturbation_det_ne_zero F hF hη
  have hηd0 : 0 ≤ η_diag := by
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    exact (abs_nonneg _).trans (hdiag ⟨0, hk_pos⟩)
  have hd : R.det = (1 + F).det * (s ^ k * A.det) := by
    rw [hR, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
  have hFroot : rootDet |(1 + F).det| k ≤ 1 + η_diag := by
    have hhi := (upperTriangular_perturbation_det_bounds F hFtri hdiag hηd).2
    have hmono := rootDet_mono (abs_nonneg _) hhi (n := k)
    rwa [rootDet_pow (by linarith) hk] at hmono
  have hdroot : rootDet |R.det| k ≤ (1 + η_diag) * s * rootDet |A.det| k := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.le _),
      rootDet_mul _ _ _ (abs_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (abs_nonneg _)),
      rootDet_mul _ _ _ (pow_nonneg hs.le _) (abs_nonneg _), rootDet_pow hs.le hk]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hFroot (mul_nonneg hs.le (rootDet_nonneg _ _ (abs_nonneg _)))
  have hl := (perturbation_bounds F hF (action (s • A) x)).1
  rw [← action_mul_apply, ← hR, action_smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hl
  have htop := hshort.trans (mul_le_mul_of_nonneg_left hdroot hγ)
  refine ⟨by rw [hd]; exact mul_ne_zero hFd (mul_ne_zero (pow_ne_zero _ hs.ne') hA), ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (1 - η) * s by positivity)
  have h1m : (1 - η) ≠ 0 := by linarith
  calc ((1 - η) * s) * ‖action A x‖
      ≤ ‖action R x‖ := by simpa [mul_assoc] using hl
    _ ≤ γ * ((1 + η_diag) * s * rootDet |A.det| k) := htop
    _ = ((1 - η) * s) * (((1 + η_diag) / (1 - η)) * γ * rootDet |A.det| k) := by
        field_simp [h1m]

-- =====================================================================
-- 3. Sharp Size-Reduced Entry Cap (Saves 1 Full Bit: |Z i j| ≤ H)
-- =====================================================================

/-- **Sharp Size-Reduced Entry Cap:**
For upper-triangular `A` with `|A i j| ≤ μ_max * A i i` (`i < j`), integer cap `H : ℕ`,
`s * A i i ≤ H`, and `(1 - μ_max) * H ≥ (μ_max / 2) * (k - 1) + 1/2`,
compensated rounding produces `Z` with `|Z i j| ≤ H` (no `+ k/2` headroom needed!). -/
theorem compensated_round_sharp_entry_cap {k : ℕ} (A : Square k) (htri : A.IsUpperTriangular)
    (hpos : ∀ i, 0 < A i i) {s μ_max : ℝ} (hs : 0 < s) (hμ : 0 ≤ μ_max)
    (hsize : ∀ i j, i < j → |A i j| ≤ μ_max * A i i)
    {H : ℕ} (hH : ∀ i, s * A i i ≤ (H : ℝ))
    (hhead : (μ_max / 2) * ((k : ℝ) - 1) + 1 / 2 ≤ (1 - μ_max) * (H : ℝ))
    {Z : IntMat k} {F : Square k}
    (hZtri : Z.IsUpperTriangular) (hFtri : F.IsUpperTriangular)
    (hEq : castBasis Z = (1 + F) * (s • A))
    (hFbound : ∀ i j, i ≤ j → |F i j| ≤ 1 / (2 * s * A j j)) :
    ∀ i j : Fin k, |(Z i j : ℝ)| ≤ (H : ℝ) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- Strictly upper (i < j): Z i j = s * A i j + ∑_{i ≤ l < j} F i l * (s * A l j) + F i j * (s * A j j)
    have hZij : (Z i j : ℝ) = s * A i j + ∑ l : Fin k, F i l * (s * A l j) := by
      have h := congrArg (fun M : Square k => M i j) hEq
      rw [add_mul, one_mul] at h
      simp only [castBasis, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul] at h
      exact h
    have hsum_split : ∑ l : Fin k, F i l * (s * A l j) =
        F i j * (s * A j j) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j), F i l * (s * A l j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [lt_irrefl, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      by_cases hmid : i ≤ l ∧ l < j
      · simp [hmid]
      · simp only [hmid, ↓reduceIte]
        by_cases hli : l < i
        · rw [hFtri hli, zero_mul]
        · have hjlt : j < l := lt_of_le_of_ne (not_lt.mp fun hlj => hmid ⟨not_lt.mp hli, hlj⟩) hne.symm
          rw [htri hjlt, mul_zero, mul_zero]
    have h0 : |s * A i j| ≤ μ_max * (H : ℝ) := by
      rw [abs_mul, abs_of_pos hs]
      calc s * |A i j| ≤ s * (μ_max * A i i) := mul_le_mul_of_nonneg_left (hsize i j hij) hs.le
        _ = μ_max * (s * A i i) := by ring
        _ ≤ μ_max * (H : ℝ) := mul_le_mul_of_nonneg_left (hH i) hμ
    have hdiag_term : |F i j * (s * A j j)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (mul_pos hs (hpos j))]
      calc |F i j| * (s * A j j) ≤ (1 / (2 * s * A j j)) * (s * A j j) :=
            mul_le_mul_of_nonneg_right (hFbound i j hij.le) (mul_pos hs (hpos j)).le
        _ = 1 / 2 := by field_simp [hs.ne', (hpos j).ne']
    have hmid_term : ∀ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j),
        |F i l * (s * A l j)| ≤ μ_max / 2 := fun l hl => by
      obtain ⟨hil, hlj⟩ := (Finset.mem_filter.mp hl).2
      rw [abs_mul, abs_mul, abs_of_pos hs]
      calc |F i l| * (s * |A l j|)
          ≤ (1 / (2 * s * A l l)) * (s * (μ_max * A l l)) :=
            mul_le_mul (hFbound i l hil) (mul_le_mul_of_nonneg_left (hsize l j hlj) hs.le)
              (by positivity) (by positivity [hpos l])
        _ = μ_max / 2 := by field_simp [hs.ne', (hpos l).ne']
    have hcard : (Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j)).card ≤ k - 1 := by
      have hsub : Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j) ⊆ Finset.univ.erase j :=
        fun l hl => Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hl).2.2, Finset.mem_univ l⟩
      exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
    have hk1 : 1 ≤ k := by have := j.isLt; omega
    have hcardR : ((Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j)).card : ℝ) ≤ (k : ℝ) - 1 := by
      have : ((Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rwa [Nat.cast_sub hk1, Nat.cast_one] at this
    have hmid_sum : |∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j), F i l * (s * A l j)| ≤
        (μ_max / 2) * ((k : ℝ) - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hmid_term).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hcardR (by positivity)
    rw [hZij, hsum_split]
    have htri1 := abs_add_le (s * A i j)
      (F i j * (s * A j j) + ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j), F i l * (s * A l j))
    have htri2 := abs_add_le (F i j * (s * A j j))
      (∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l ∧ l < j), F i l * (s * A l j))
    linarith
  · -- Diagonal (i = j): Z i i = s * A i i + F i i * (s * A i i), with |F i i * (s * A i i)| ≤ 1/2
    -- Since Z i i and H are integers and 0 < s * A i i ≤ H, -1/2 < Z i i ≤ H + 1/2 ⇒ 0 ≤ Z i i ≤ H!
    have hZii : (Z i i : ℝ) = s * A i i + F i i * (s * A i i) := by
      have h := congrArg (fun M : Square k => M i i) hEq
      rw [add_mul, one_mul] at h
      simp only [castBasis, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul] at h
      rw [h]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro l _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hFtri hlt, zero_mul]
        · rw [htri hgt, mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hferr : |F i i * (s * A i i)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (mul_pos hs (hpos i))]
      calc |F i i| * (s * A i i) ≤ (1 / (2 * s * A i i)) * (s * A i i) :=
            mul_le_mul_of_nonneg_right (hFbound i i le_rfl) (mul_pos hs (hpos i)).le
        _ = 1 / 2 := by field_simp [hs.ne', (hpos i).ne']
    have hloR : -(1 : ℝ) < (Z i i : ℝ) := by
      have hpos_sa : 0 < s * A i i := mul_pos hs (hpos i)
      linarith [(abs_le.mp hferr).1]
    have hhiR : (Z i i : ℝ) < (H : ℝ) + 1 := by
      linarith [hH i, (abs_le.mp hferr).2]
    have hloZ : (0 : ℤ) ≤ Z i i := by
      have : (-1 : ℤ) < Z i i := by exact_mod_cast hloR
      omega
    have hhiZ : Z i i ≤ (H : ℤ) := by
      have : Z i i < (H : ℤ) + 1 := by exact_mod_cast hhiR
      omega
    rw [abs_of_nonneg (by exact_mod_cast hloZ)]
    exact_mod_cast hhiZ
  · -- Strictly lower (j < i): Z i j = 0
    rw [hZtri hji, Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg H

-- =====================================================================
-- 4. Exact Worst-Case Dual Diagonal Capping Covolume Loss (Bijection π)
-- =====================================================================

/-- **Exact Worst-Case Dual Diagonal Capping Covolume Loss:**
Over ALL max-covolume-suffix sequences `r` satisfying `r_i ≤ q * r_{i+1}` (`q ≥ 1`),
for ANY cap ratio `ρ ≥ 1` with `τ = ρ * r_min` (where `r_min = r (suffixIdx s₀ m)` is the
minimum diagonal on the suffix `[s₀, t)` of rank `k = t - s₀`):
`rootDet (∏ j, (capDiag r_suf τ j)⁻¹) k ≤ rootDet (∏ j : Fin k, max 1 (q ^ j.val / ρ)) k`. -/
theorem dualCap_worst_case_covolume {t : ℕ} (r : Fin t → ℝ) (hr : ∀ i, 0 < r i)
    {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hmax : ∀ s ∈ Finset.range t, suffixScale r s ≤ suffixScale r s₀)
    (m : Fin (t - s₀))
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    let k := t - s₀
    let r_suf : Fin k → ℝ := fun j => r (suffixIdx s₀ hs₀.le j)
    let τ := ρ * r_suf m
    rootDet (∏ j : Fin k, (capDiag r_suf τ j)⁻¹) k ≤
      rootDet (∏ j : Fin k, max 1 (q ^ j.val / ρ)) k := by
  intro k r_suf τ
  have hq0 : 0 ≤ q := by linarith
  have hρpos : 0 < ρ := by linarith
  have hr_suf_pos : ∀ j : Fin k, 0 < r_suf j := fun j => hr (suffixIdx s₀ hs₀.le j)
  have hτpos : 0 < τ := mul_pos hρpos (hr_suf_pos m)
  -- Define the bijection π : Fin k → Fin k
  let π : Fin k → Fin k := fun j =>
    if h : j.val ≤ m.val then ⟨m.val - j.val, by have := m.isLt; omega⟩
    else ⟨k + m.val - j.val, by have := j.isLt; omega⟩
  -- Key property: r_suf j ≤ q ^ (π j).val * r_suf m for every j : Fin k
  have hbound : ∀ j : Fin k, r_suf j ≤ q ^ (π j).val * r_suf m := fun j => by
    dsimp only [π]
    by_cases hjm : j.val ≤ m.val
    · rw [dite_eq_left hjm]
      have h1 := chain_step_bound r hq0 hstep (s₀ + m.val) (by have := m.isLt; omega)
        (s₀ + j.val) (by omega)
      have hsub : s₀ + m.val - (s₀ + j.val) = m.val - j.val := by omega
      dsimp only [r_suf, suffixIdx]
      simpa only [hsub] using h1
    · rw [dite_eq_right hjm]
      have hmj : m < j := by change m.val < j.val; omega
      have hlt_t : suffixIdx s₀ hs₀.le m < suffixIdx s₀ hs₀.le j := by
        change s₀ + m.val < s₀ + j.val; omega
      have htight := (max_suffix_spread_tight_rising r hr hq hstep hs₀ hmax
        (suffixIdx s₀ hs₀.le j) (suffixIdx s₀ hs₀.le m) (by change s₀ ≤ s₀ + m.val; omega) hlt_t).1
      -- (r_suf j / r_suf m)^2 ≤ q^(k - 1 - (j - m)) ≤ q^(2 * (k + m - j))
      have hexp : t - s₀ - 1 - ((suffixIdx s₀ hs₀.le j).val - (suffixIdx s₀ hs₀.le m).val) ≤
          2 * (k + m.val - j.val) := by
        change k - 1 - (s₀ + j.val - (s₀ + m.val)) ≤ 2 * (k + m.val - j.val)
        have := j.isLt
        omega
      have hsq : (r_suf j / r_suf m) ^ 2 ≤ (q ^ (k + m.val - j.val)) ^ 2 := by
        calc (r_suf j / r_suf m) ^ 2
            ≤ q ^ (t - s₀ - 1 - ((suffixIdx s₀ hs₀.le j).val - (suffixIdx s₀ hs₀.le m).val)) := htight
          _ ≤ q ^ (2 * (k + m.val - j.val)) := pow_le_pow_right₀ hq hexp
          _ = (q ^ (k + m.val - j.val)) ^ 2 := by rw [mul_comm, pow_mul]
      have hdiv : r_suf j / r_suf m ≤ q ^ (k + m.val - j.val) :=
        (sq_le_sq₀ (div_pos (hr_suf_pos j) (hr_suf_pos m)).le (pow_nonneg hq0 _)).mp hsq
      exact (div_le_iff₀ (hr_suf_pos m)).mp hdiv
  -- Apply rootDet_mono after pointwise bound + bijection reindexing
  refine rootDet_mono (Finset.prod_nonneg fun j _ => (inv_pos.mpr (capDiag_pos hr_suf_pos hτpos j)).le) ?_
  have hpoint : ∀ j : Fin k, (capDiag r_suf τ j)⁻¹ ≤ max 1 (q ^ (π j).val / ρ) := fun j => by
    unfold capDiag
    by_cases h : r_suf j ≤ τ
    · have h1 : 1 ≤ τ / r_suf j := (one_le_div (hr_suf_pos j)).mpr h
      rw [min_eq_left h1, inv_one]
      exact le_max_left _ _
    · push Not at h
      have h1 : τ / r_suf j ≤ 1 := (div_le_one (hr_suf_pos j)).mpr h.le
      rw [min_eq_right h1, inv_div]
      refine le_trans ?_ (le_max_right _ _)
      calc r_suf j / τ = r_suf j / (ρ * r_suf m) := rfl
        _ ≤ (q ^ (π j).val * r_suf m) / (ρ * r_suf m) :=
            div_le_div_of_nonneg_right (hbound j) hτpos.le
        _ = q ^ (π j).val / ρ := mul_div_mul_right _ _ (hr_suf_pos m).ne'
  calc ∏ j : Fin k, (capDiag r_suf τ j)⁻¹
      ≤ ∏ j : Fin k, max 1 (q ^ (π j).val / ρ) :=
        Finset.prod_le_prod₀ (fun j _ => (inv_pos.mpr (capDiag_pos hr_suf_pos hτpos j)).le)
          fun j _ => hpoint j
    _ = ∏ j : Fin k, max 1 (q ^ j.val / ρ) := by
        refine Finset.prod_bij (fun j _ => π j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro j₁ _ j₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp only [π] at hv
          by_cases h1 : j₁.val ≤ m.val <;> by_cases h2 : j₂.val ≤ m.val
          · rw [dite_eq_left h1, dite_eq_left h2] at hv; exact Fin.ext (by dsimp at hv; omega)
          · rw [dite_eq_left h1, dite_eq_right h2] at hv
            have := j₂.isLt; dsimp at hv; omega
          · rw [dite_eq_right h1, dite_eq_left h2] at hv
            have := j₁.isLt; dsimp at hv; omega
          · rw [dite_eq_right h1, dite_eq_right h2] at hv
            have := j₁.isLt; have := j₂.isLt; dsimp at hv; exact Fin.ext (by omega)
        · intro y _
          by_cases hy : y.val ≤ m.val
          · refine ⟨⟨m.val - y.val, by have := m.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            dsimp only [π]
            rw [dite_eq_left (by omega)]
            change m.val - (m.val - y.val) = y.val
            omega
          · refine ⟨⟨k + m.val - y.val, by have := y.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            dsimp only [π]
            rw [dite_eq_right (by have := y.isLt; omega)]
            change k + m.val - (k + m.val - y.val) = y.val
            have := y.isLt; omega

-- =====================================================================
-- 5. Mode B Single-Exponential Convolution Bound on W⁻¹ R T⁻¹
-- =====================================================================

/-- Exact triangular inverse envelope `g c 0 = 1`, `g c (m + 1) = c * (1 + c)^m`. -/
def triInvEnv (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => c * (1 + c) ^ m

theorem triInvEnv_nonneg {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : 0 ≤ triInvEnv c m := by
  cases m with
  | zero => simp [triInvEnv]
  | succ m => unfold triInvEnv; positivity

theorem triInvEnv_le_pow {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : triInvEnv c m ≤ (1 + c) ^ m := by
  cases m with
  | zero => simp [triInvEnv]
  | succ m =>
    unfold triInvEnv
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) m)

theorem unitUpperTriangular_inv_abs_le_env {k : ℕ} (T : Square k)
    (htri : T.IsUpperTriangular) (hdiag : ∀ i, T i i = 1)
    {c : ℝ} (hc : 0 ≤ c) (hoff : ∀ i j, i < j → |T i j| ≤ c)
    (i j : Fin k) (hij : i ≤ j) :
    |T⁻¹ i j| ≤ triInvEnv c (j.val - i.val) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hdiag_nz : ∀ l, T l l ≠ 0 := fun l => by rw [hdiag l]; exact one_ne_zero
    rw [(inv_isUpperTriangular_and_diag T htri hdiag_nz).2 i, hdiag i, inv_one, abs_one,
      Nat.sub_self]
    rfl
  · have hpos_diff : 1 ≤ j.val - i.val := by have : i.val < j.val := hlt; omega
    have h1 := unitUpperTriangular_inv_entry_bound T htri hdiag hc hoff i j hlt
    rw [show j.val - i.val = (j.val - i.val - 1) + 1 by omega]
    exact h1

/-- **Mode B Single-Exponential Convolution & Closed-Form Perturbation Bound:**
If `M_rev` and `N` are unit upper-triangular with off-diagonal entries bounded by `c_M, c_N ≥ 0`,
and `R` is strictly upper-triangular (`R p q = 0` for `q ≤ p`) with `|R p q| ≤ ε_R` (`0 ≤ ε_R`),
then `M_rev⁻¹ * R * N⁻¹` is strictly upper-triangular and for every `a < b` (with `d = b - a`):
1. Exact convolution bound:
   `|(M_rev⁻¹ * R * N⁻¹) a b| ≤ ε_R * ∑ m ∈ range d, ∑ i ∈ range (m + 1), triInvEnv c_M i * triInvEnv c_N (m - i)`.
2. Single-exponential closed form (with `c = max c_M c_N`):
   `|(M_rev⁻¹ * R * N⁻¹) a b| ≤ ε_R * ((d * (d + 1) : ℝ) / 2) * (1 + c)^(d - 1)`. -/
theorem modeB_single_exp_convolution_bound {k : ℕ} (M_rev N R : Square k)
    (hMtri : M_rev.IsUpperTriangular) (hMdiag : ∀ i, M_rev i i = 1)
    (hNtri : N.IsUpperTriangular) (hNdiag : ∀ i, N i i = 1)
    {c_M c_N ε_R : ℝ} (hcM : 0 ≤ c_M) (hcN : 0 ≤ c_N) (hε : 0 ≤ ε_R)
    (hMoff : ∀ i j, i < j → |M_rev i j| ≤ c_M)
    (hNoff : ∀ i j, i < j → |N i j| ≤ c_N)
    (hRstrict : ∀ p q, q ≤ p → R p q = 0)
    (hRbound : ∀ p q, p < q → |R p q| ≤ ε_R) :
    (∀ a b : Fin k, b ≤ a → (M_rev⁻¹ * R * N⁻¹) a b = 0) ∧
    (∀ a b : Fin k, a < b →
      let d := b.val - a.val
      |(M_rev⁻¹ * R * N⁻¹) a b| ≤
        ε_R * ∑ m ∈ Finset.range d, ∑ i ∈ Finset.range (m + 1),
          triInvEnv c_M i * triInvEnv c_N (m - i) ∧
      |(M_rev⁻¹ * R * N⁻¹) a b| ≤
        ε_R * (((d * (d + 1) : ℕ) : ℝ) / 2) * (1 + max c_M c_N) ^ (d - 1)) := by
  have hMinv_tri : M_rev⁻¹.IsUpperTriangular :=
    (inv_isUpperTriangular_and_diag M_rev hMtri fun i => by rw [hMdiag i]; exact one_ne_zero).1
  have hNinv_tri : N⁻¹.IsUpperTriangular :=
    (inv_isUpperTriangular_and_diag N hNtri fun i => by rw [hNdiag i]; exact one_ne_zero).1
  have hentry : ∀ a b : Fin k,
      (M_rev⁻¹ * R * N⁻¹) a b =
        ∑ p : Fin k, ∑ q : Fin k, M_rev⁻¹ a p * R p q * N⁻¹ q b := fun a b => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro a b hba
    rw [hentry]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hap : p < a
    · rw [hMinv_tri hap, zero_mul, zero_mul]
    · by_cases hqb : b < q
      · rw [hNinv_tri hqb, mul_zero]
      · have hqp : q ≤ p := by
          have : a.val ≤ p.val := not_lt.mp hap
          have : q.val ≤ b.val := not_lt.mp hqb
          have : b.val ≤ a.val := hba
          change q.val ≤ p.val; omega
        rw [hRstrict p q hqp, mul_zero, zero_mul]
  · intro a b hab d
    have hfilt : (M_rev⁻¹ * R * N⁻¹) a b =
        ∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun pq : Fin k × Fin k => a ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ b),
          M_rev⁻¹ a pq.1 * R pq.1 pq.2 * N⁻¹ pq.2 b := by
      rw [hentry, ← Finset.sum_product', Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq _ => ?_
      by_cases h : a ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ b
      · simp [h]
      · simp only [h, ↓reduceIte]
        by_cases hap : pq.1 < a
        · rw [hMinv_tri hap, zero_mul, zero_mul]
        · by_cases hqb : b < pq.2
          · rw [hNinv_tri hqb, mul_zero]
          · have hqp : pq.2 ≤ pq.1 := not_lt.mp fun hlt => h ⟨not_lt.mp hap, hlt, not_lt.mp hqb⟩
            rw [hRstrict pq.1 pq.2 hqp, mul_zero, zero_mul]
    have hconv : |(M_rev⁻¹ * R * N⁻¹) a b| ≤
        ε_R * ∑ m ∈ Finset.range d, ∑ i ∈ Finset.range (m + 1),
          triInvEnv c_M i * triInvEnv c_N (m - i) := by
      rw [hfilt]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ pq ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun pq : Fin k × Fin k => a ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ b),
          |M_rev⁻¹ a pq.1 * R pq.1 pq.2 * N⁻¹ pq.2 b| ≤
          ε_R * (triInvEnv c_M (pq.1.val - a.val) * triInvEnv c_N (b.val - pq.2.val)) := fun pq hpq => by
        obtain ⟨hap, hpq_lt, hqb⟩ := (Finset.mem_filter.mp hpq).2
        rw [abs_mul, abs_mul]
        have hM := unitUpperTriangular_inv_abs_le_env M_rev hMtri hMdiag hcM hMoff a pq.1 hap
        have hR := hRbound pq.1 pq.2 hpq_lt
        have hN := unitUpperTriangular_inv_abs_le_env N hNtri hNdiag hcN hNoff pq.2 b hqb
        have hprod1 := mul_le_mul hM hR (abs_nonneg _) (triInvEnv_nonneg hcM _)
        have hprod2 := mul_le_mul hprod1 hN (abs_nonneg _)
          (mul_nonneg (triInvEnv_nonneg hcM _) hε)
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε
      -- Bijection between { (p, q) | a ≤ p < q ≤ b } and Σ m < d, range (m + 1)
      -- via m = (p - a) + (b - q), i = p - a
      have hsig : ∑ m ∈ Finset.range d, ∑ i ∈ Finset.range (m + 1),
          triInvEnv c_M i * triInvEnv c_N (m - i) =
          ∑ s ∈ (Finset.range d).sigma (fun m => Finset.range (m + 1)),
            triInvEnv c_M s.2 * triInvEnv c_N (s.1 - s.2) :=
        (Finset.sum_sigma (Finset.range d) (fun m => Finset.range (m + 1))
          (fun s : Σ _ : ℕ, ℕ => triInvEnv c_M s.2 * triInvEnv c_N (s.1 - s.2))).symm
      rw [hsig]
      refine le_of_eq (Finset.sum_bij
        (fun pq _ => (⟨(pq.1.val - a.val) + (b.val - pq.2.val), pq.1.val - a.val⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ ?_)
      · intro pq hpq
        obtain ⟨hap, hpq_lt, hqb⟩ := (Finset.mem_filter.mp hpq).2
        have : a.val ≤ pq.1.val := hap
        have : pq.1.val < pq.2.val := hpq_lt
        have : pq.2.val ≤ b.val := hqb
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_range.mpr (by dsimp; omega)⟩
      · intro pq₁ h₁ pq₂ h₂ heq
        obtain ⟨h1a, h1lt, h1b⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨h2a, h2lt, h2b⟩ := (Finset.mem_filter.mp h₂).2
        have hm := congrArg Sigma.fst heq
        have hi := congrArg Sigma.snd heq
        dsimp at hm hi
        have : a.val ≤ pq₁.1.val := h1a; have : pq₁.1.val < pq₁.2.val := h1lt; have : pq₁.2.val ≤ b.val := h1b
        have : a.val ≤ pq₂.1.val := h2a; have : pq₂.1.val < pq₂.2.val := h2lt; have : pq₂.2.val ≤ b.val := h2b
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro s hs
        obtain ⟨hm, hi⟩ := Finset.mem_sigma.mp hs
        have hmd : s.1 < d := Finset.mem_range.mp hm
        have him : s.2 < s.1 + 1 := Finset.mem_range.mp hi
        have hblt : b.val < k := b.isLt
        have habv : a.val < b.val := hab
        refine ⟨(⟨a.val + s.2, by omega⟩, ⟨b.val - (s.1 - s.2), by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
            Fin.le_def, Fin.lt_def]
          omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
      · intro pq hpq
        obtain ⟨hap, hpq_lt, hqb⟩ := (Finset.mem_filter.mp hpq).2
        have : a.val ≤ pq.1.val := hap
        have : pq.1.val < pq.2.val := hpq_lt
        have : pq.2.val ≤ b.val := hqb
        dsimp only
        rw [show (pq.1.val - a.val) + (b.val - pq.2.val) - (pq.1.val - a.val) = b.val - pq.2.val by omega]
    refine ⟨hconv, hconv.trans ?_⟩
    set c := max c_M c_N
    have hc : 0 ≤ c := le_trans hcM (le_max_left _ _)
    have h1c : 1 ≤ 1 + c := by linarith
    have hsum_le : ∑ m ∈ Finset.range d, ∑ i ∈ Finset.range (m + 1),
        triInvEnv c_M i * triInvEnv c_N (m - i) ≤
        (((d * (d + 1) : ℕ) : ℝ) / 2) * (1 + c) ^ (d - 1) := by
      have hinner : ∀ m ∈ Finset.range d,
          ∑ i ∈ Finset.range (m + 1), triInvEnv c_M i * triInvEnv c_N (m - i) ≤
          ((m + 1 : ℕ) : ℝ) * (1 + c) ^ (d - 1) := fun m hm => by
        have hmd : m < d := Finset.mem_range.mp hm
        calc ∑ i ∈ Finset.range (m + 1), triInvEnv c_M i * triInvEnv c_N (m - i)
            ≤ ∑ _i ∈ Finset.range (m + 1), (1 + c) ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 := (triInvEnv_le_pow hcM i).trans
                (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + c_M)
                  (by linarith [le_max_left c_M c_N] : 1 + c_M ≤ 1 + c) i)
              have h2 := (triInvEnv_le_pow hcN (m - i)).trans
                (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + c_N)
                  (by linarith [le_max_right c_M c_N] : 1 + c_N ≤ 1 + c) (m - i))
              calc triInvEnv c_M i * triInvEnv c_N (m - i)
                  ≤ (1 + c) ^ i * (1 + c) ^ (m - i) :=
                    mul_le_mul h1 h2 (triInvEnv_nonneg hcN _) (pow_nonneg (by linarith) _)
                _ = (1 + c) ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
                _ ≤ (1 + c) ^ (d - 1) := pow_le_pow_right₀ h1c (by omega)
          _ = ((m + 1 : ℕ) : ℝ) * (1 + c) ^ (d - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
      have htri_nat : 2 * (∑ m ∈ Finset.range d, (m + 1)) = d * (d + 1) := by
        induction d with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have htriR : (2 : ℝ) * (∑ m ∈ Finset.range d, ((m + 1 : ℕ) : ℝ)) = ((d * (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast htri_nat
      linarith
    calc ε_R * ∑ m ∈ Finset.range d, ∑ i ∈ Finset.range (m + 1),
          triInvEnv c_M i * triInvEnv c_N (m - i)
        ≤ ε_R * ((((d * (d + 1) : ℕ) : ℝ) / 2) * (1 + c) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le hε
      _ = ε_R * (((d * (d + 1) : ℕ) : ℝ) / 2) * (1 + c) ^ (d - 1) := by ring

/-- **Non-Circular Exact Mode B Backward Perturbation (`D'_true = (1 - G_inv) * D'_hat`):**
Avoids any circularity between `N_true = M_rev⁻¹ U` and `N_hat` (whose off-diagonal entries
satisfy `|N_hat i j| ≤ 1/2` unconditionally!):
if `reversedTranspose A = M_rev * diag(r_rev)`, `M_rev * N_hat = castBasis U + R` with
`N_hat` invertible, and `D'_hat = diag(r_rev⁻¹) * N_hat`, then:
`D'_true := reversedDual A * castBasis U = (1 - G_inv) * D'_hat`
where `G_inv = diag(r_rev⁻¹) * (M_rev⁻¹ * R * N_hat⁻¹) * diag(r_rev)`.
Moreover, when `M_rev, N_hat` are unit upper-triangular and `R` is strictly upper-triangular,
`G_inv` is strictly upper-triangular, `(1 - G_inv).det = 1`, and for EVERY `x : Space k`:
`‖action D'_true x‖ ≤ (1 + ‖action G_inv‖) * ‖action D'_hat x‖`! -/
theorem modeB_exact_backward_perturbation {k : ℕ} (A M_rev N_hat R : Square k) (U : IntMat k)
    (r_rev : Fin k → ℝ) (hr : ∀ i, r_rev i ≠ 0) (hM : M_rev.det ≠ 0) (hNhat : N_hat.det ≠ 0)
    (hB : reversedTranspose A = M_rev * Matrix.diagonal r_rev)
    (hres : M_rev * N_hat = castBasis U + R) :
    let D'_true := reversedDual A * castBasis U
    let D'_hat := Matrix.diagonal (fun i => (r_rev i)⁻¹) * N_hat
    let G_inv := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N_hat⁻¹) * Matrix.diagonal r_rev
    D'_true = (1 - G_inv) * D'_hat ∧
    (∀ x : Space k, ‖action D'_true x‖ ≤ (1 + ‖action G_inv‖) * ‖action D'_hat x‖) ∧
    ((∀ a b : Fin k, b ≤ a → (M_rev⁻¹ * R * N_hat⁻¹) a b = 0) →
      (∀ a b : Fin k, b ≤ a → G_inv a b = 0) ∧ (1 - G_inv).det = 1) := by
  intro D'_true D'_hat G_inv
  have hunitM : IsUnit M_rev.det := isUnit_iff_ne_zero.mpr hM
  have hunitN : IsUnit N_hat.det := isUnit_iff_ne_zero.mpr hNhat
  have hDr_det : (Matrix.diagonal r_rev).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hBdet : (reversedTranspose A).det ≠ 0 := by
    rw [hB, Matrix.det_mul]; exact mul_ne_zero hM hDr_det
  have hAdet : A.det ≠ 0 := by
    intro h0
    apply hBdet
    unfold reversedTranspose
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul]
  have hDinv_mul : Matrix.diagonal r_rev * Matrix.diagonal (fun i => (r_rev i)⁻¹) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hr i)]
    · simp [h]
  have hB_mul : reversedTranspose A * ((1 - G_inv) * D'_hat) = castBasis U := by
    have h1 : (1 - G_inv) * D'_hat =
        Matrix.diagonal (fun i => (r_rev i)⁻¹) * (N_hat - M_rev⁻¹ * R) := by
      dsimp only [G_inv, D'_hat]
      rw [sub_mul, Matrix.one_mul, mul_sub]
      congr 1
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc (Matrix.diagonal r_rev), hDinv_mul, Matrix.one_mul,
        Matrix.nonsing_inv_mul N_hat hunitN, Matrix.mul_one]
    rw [h1, hB]
    calc (M_rev * Matrix.diagonal r_rev) *
          (Matrix.diagonal (fun i => (r_rev i)⁻¹) * (N_hat - M_rev⁻¹ * R))
        = M_rev * (Matrix.diagonal r_rev * Matrix.diagonal (fun i => (r_rev i)⁻¹)) *
            (N_hat - M_rev⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = M_rev * (N_hat - M_rev⁻¹ * R) := by rw [hDinv_mul, Matrix.mul_one]
      _ = M_rev * N_hat - (M_rev * M_rev⁻¹) * R := by rw [mul_sub, Matrix.mul_assoc]
      _ = (castBasis U + R) - R := by rw [hres, Matrix.mul_nonsing_inv M_rev hunitM, Matrix.one_mul]
      _ = castBasis U := add_sub_cancel_right _ _
  have hDtrue_eq : D'_true = (1 - G_inv) * D'_hat := by
    calc D'_true = reversedDual A * castBasis U := rfl
      _ = reversedDual A * (reversedTranspose A * ((1 - G_inv) * D'_hat)) := by rw [hB_mul]
      _ = (reversedDual A * reversedTranspose A) * ((1 - G_inv) * D'_hat) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 - G_inv) * D'_hat := by rw [reversedDual_mul_reversedTranspose A hAdet, Matrix.one_mul]
  refine ⟨hDtrue_eq, ?_, ?_⟩
  · intro x
    rw [hDtrue_eq, sub_eq_add_neg, action_mul_apply]
    have hneg : ‖action (-G_inv)‖ ≤ ‖action G_inv‖ := by
      have h : action (-G_inv) = -action G_inv := map_neg (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) G_inv
      rw [h, norm_neg]
    exact (perturbation_bounds (-G_inv) hneg (action D'_hat x)).2
  · intro hstrict
    have hGstrict : ∀ a b : Fin k, b ≤ a → G_inv a b = 0 := fun a b hba => by
      dsimp only [G_inv]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hstrict a b hba]
    refine ⟨hGstrict, ?_⟩
    have htri : (1 - G_inv).IsUpperTriangular := fun i j hij => by
      have hne : i ≠ j := ne_of_gt (show j < i from hij)
      simp [hne, hGstrict i j (show j < i from hij).le]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin k, (1 - G_inv) i i = 1 := fun i => by
      simp [hGstrict i i le_rfl]
    simp [hdiag]

-- =====================================================================
-- 6. Mode C: Exact Self-Dual Disjointness Trichotomy
-- =====================================================================

/-- Prefix product `∏_{i < j} r_i`. -/
def prefixProd {k : ℕ} (r : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, if h : i < k then r ⟨i, h⟩ else 1

/-- Prefix geometric mean `(∏_{i < j} r_i)^(1/j)`. -/
noncomputable def prefixScale {k : ℕ} (r : Fin k → ℝ) (j : ℕ) : ℝ :=
  rootDet (prefixProd r j) j

/-- Interval product `∏_{i ∈ [a, b)} r_i`. -/
def intervalProd {k : ℕ} (r : Fin k → ℝ) (a b : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico a b, if h : i < k then r ⟨i, h⟩ else 1

/-- Interval geometric mean `(∏_{i ∈ [a, b)} r_i)^(1/(b - a))`. -/
noncomputable def intervalScale {k : ℕ} (r : Fin k → ℝ) (a b : ℕ) : ℝ :=
  rootDet (intervalProd r a b) (b - a)

private theorem intervalProd_pos {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) (a b : ℕ) :
    0 < intervalProd r a b := by
  refine Finset.prod_pos fun i hi => ?_
  by_cases hik : i < k
  · rw [dite_eq_left hik]; exact hr ⟨i, hik⟩
  · rw [dite_eq_right hik]; exact zero_lt_one

private theorem geo_mean_split_lt {P₁ P₂ : ℝ} {n₁ n₂ : ℕ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    rootDet (P₁ * P₂) (n₁ + n₂) < rootDet P₁ n₁ ↔
      rootDet P₂ n₂ < rootDet (P₁ * P₂) (n₁ + n₂) := by
  set g₁ := rootDet P₁ n₁
  set g₂ := rootDet P₂ n₂
  set g₁₂ := rootDet (P₁ * P₂) (n₁ + n₂)
  have hg₁ : 0 < g₁ := rootDet_pos _ hP₁
  have hg₂ : 0 < g₂ := rootDet_pos _ hP₂
  have hg₁₂ : 0 < g₁₂ := rootDet_pos _ (mul_pos hP₁ hP₂)
  have heq : g₁₂ ^ n₁ * g₁₂ ^ n₂ = g₁ ^ n₁ * g₂ ^ n₂ := by
    rw [← pow_add, rootDet_pow_self (mul_pos hP₁ hP₂).le (by omega),
      rootDet_pow_self hP₁.le (by omega), rootDet_pow_self hP₂.le (by omega)]
  constructor
  · intro h
    have h1 : g₁₂ ^ n₁ < g₁ ^ n₁ := pow_lt_pow_left₀ h hg₁₂.le (by omega)
    have h2 : g₂ ^ n₂ < g₁₂ ^ n₂ := by
      by_contra hge
      push Not at hge
      have hmul : g₁₂ ^ n₁ * g₁₂ ^ n₂ < g₁ ^ n₁ * g₂ ^ n₂ :=
        calc g₁₂ ^ n₁ * g₁₂ ^ n₂ < g₁ ^ n₁ * g₁₂ ^ n₂ :=
              mul_lt_mul_of_pos_right h1 (pow_pos hg₁₂ _)
          _ ≤ g₁ ^ n₁ * g₂ ^ n₂ :=
              mul_le_mul_of_nonneg_left hge (pow_pos hg₁ _).le
      linarith
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ hg₁₂.le hle n₂
    linarith
  · intro h
    have h2 : g₂ ^ n₂ < g₁₂ ^ n₂ := pow_lt_pow_left₀ h hg₂.le (by omega)
    have h1 : g₁₂ ^ n₁ < g₁ ^ n₁ := by
      by_contra hge
      push Not at hge
      have hmul : g₁ ^ n₁ * g₂ ^ n₂ < g₁₂ ^ n₁ * g₁₂ ^ n₂ :=
        calc g₁ ^ n₁ * g₂ ^ n₂ ≤ g₁₂ ^ n₁ * g₂ ^ n₂ :=
              mul_le_mul_of_nonneg_right hge (pow_pos hg₂ _).le
          _ < g₁₂ ^ n₁ * g₁₂ ^ n₂ :=
              mul_lt_mul_of_pos_left h2 (pow_pos hg₁₂ _)
      linarith
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ hg₁.le hle n₁
    linarith

private theorem geo_mean_split_le {P₁ P₂ : ℝ} {n₁ n₂ : ℕ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    rootDet (P₁ * P₂) (n₁ + n₂) ≤ rootDet P₁ n₁ ↔
      rootDet P₂ n₂ ≤ rootDet (P₁ * P₂) (n₁ + n₂) := by
  set g₁ := rootDet P₁ n₁
  set g₂ := rootDet P₂ n₂
  set g₁₂ := rootDet (P₁ * P₂) (n₁ + n₂)
  have hg₁ : 0 < g₁ := rootDet_pos _ hP₁
  have hg₂ : 0 < g₂ := rootDet_pos _ hP₂
  have hg₁₂ : 0 < g₁₂ := rootDet_pos _ (mul_pos hP₁ hP₂)
  have heq : g₁₂ ^ n₁ * g₁₂ ^ n₂ = g₁ ^ n₁ * g₂ ^ n₂ := by
    rw [← pow_add, rootDet_pow_self (mul_pos hP₁ hP₂).le (by omega),
      rootDet_pow_self hP₁.le (by omega), rootDet_pow_self hP₂.le (by omega)]
  constructor
  · intro h
    have h1 : g₁₂ ^ n₁ ≤ g₁ ^ n₁ := pow_le_pow_left₀ hg₁₂.le h n₁
    have h2 : g₂ ^ n₂ ≤ g₁₂ ^ n₂ := by
      by_contra hgt
      push Not at hgt
      have hmul : g₁₂ ^ n₁ * g₁₂ ^ n₂ < g₁ ^ n₁ * g₂ ^ n₂ :=
        calc g₁₂ ^ n₁ * g₁₂ ^ n₂ ≤ g₁ ^ n₁ * g₁₂ ^ n₂ :=
              mul_le_mul_of_nonneg_right h1 (pow_pos hg₁₂ _).le
          _ < g₁ ^ n₁ * g₂ ^ n₂ :=
              mul_lt_mul_of_pos_left hgt (pow_pos hg₁ _)
      linarith
    exact (pow_le_pow_iff_left₀ hg₂.le hg₁₂.le (by omega)).mp h2
  · intro h
    have h2 : g₂ ^ n₂ ≤ g₁₂ ^ n₂ := pow_le_pow_left₀ hg₂.le h n₂
    have h1 : g₁₂ ^ n₁ ≤ g₁ ^ n₁ := by
      by_contra hgt
      push Not at hgt
      have hmul : g₁ ^ n₁ * g₂ ^ n₂ < g₁₂ ^ n₁ * g₁₂ ^ n₂ :=
        calc g₁ ^ n₁ * g₂ ^ n₂ < g₁₂ ^ n₁ * g₂ ^ n₂ :=
              mul_lt_mul_of_pos_right hgt (pow_pos hg₂ _)
          _ ≤ g₁₂ ^ n₁ * g₁₂ ^ n₂ :=
              mul_le_mul_of_nonneg_left h2 (pow_pos hg₁₂ _).le
      linarith
    exact (pow_le_pow_iff_left₀ hg₁₂.le hg₁.le (by omega)).mp h1

private theorem intervalScale_split_lt {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    intervalScale r a c < intervalScale r a b ↔ intervalScale r b c < intervalScale r a c := by
  have hprod : intervalProd r a c = intervalProd r a b * intervalProd r b c :=
    (Finset.prod_Ico_consecutive _ hab.le hbc.le).symm
  have hlen : c - a = (b - a) + (c - b) := by omega
  unfold intervalScale
  rw [hprod, hlen]
  exact geo_mean_split_lt (intervalProd_pos r hr a b) (intervalProd_pos r hr b c)
    (by omega) (by omega)

private theorem intervalScale_split_le_rev {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    intervalScale r a b ≤ intervalScale r a c → intervalScale r a c ≤ intervalScale r b c := by
  have hprod : intervalProd r a c = intervalProd r b c * intervalProd r a b := by
    rw [mul_comm]; exact (Finset.prod_Ico_consecutive _ hab.le hbc.le).symm
  have hlen : c - a = (c - b) + (b - a) := by omega
  unfold intervalScale
  rw [hprod, hlen]
  exact (geo_mean_split_le (intervalProd_pos r hr b c) (intervalProd_pos r hr a b)
    (by omega) (by omega)).mpr

/-- **Mode C Exact Self-Dual Disjointness Trichotomy:**
For ANY positive sequence `r : Fin k → ℝ` (`k ≥ 1`), if `k_pref ∈ [1, k]` is the **smallest**
minimizer of `prefixScale r` and `s₀ ∈ [0, k)` is the **largest** maximizer of `suffixScale r`,
then EITHER:
1. Full Self-Dual Regime: `k_pref = k ∧ s₀ = 0` (one basis `Z` serves both primal and dual), OR
2. Disjoint Split Regime: `k_pref ≤ s₀` (`[0, k_pref)` and `[s₀, k)` are completely disjoint!). -/
theorem self_dual_trichotomy {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    {k_pref s₀ : ℕ} (_hkp1 : 1 ≤ k_pref) (hkpk : k_pref ≤ k) (_hs₀ : s₀ < k)
    (hmin : ∀ j ∈ Finset.Icc 1 k, prefixScale r k_pref ≤ prefixScale r j)
    (hmin_strict : ∀ j, 1 ≤ j → j < k_pref → prefixScale r k_pref < prefixScale r j)
    (hmax : ∀ s ∈ Finset.range k, suffixScale r s ≤ suffixScale r s₀)
    (hmax_strict : ∀ s, s₀ < s → s < k → suffixScale r s < suffixScale r s₀) :
    (k_pref = k ∧ s₀ = 0) ∨ k_pref ≤ s₀ := by
  by_cases hdisj : k_pref ≤ s₀
  · exact Or.inr hdisj
  · push Not at hdisj -- s₀ < k_pref
    left
    have hpref_eq : ∀ j, prefixScale r j = intervalScale r 0 j := fun j => by
      unfold prefixScale prefixProd intervalScale intervalProd
      rw [Nat.sub_zero, Finset.range_eq_Ico]
    have hsuf_eq : ∀ s, suffixScale r s = intervalScale r s k := fun s => rfl
    by_contra hnot
    by_cases hs0_pos : 0 < s₀
    · -- A = [0, s₀) nonempty, B = [s₀, k_pref) nonempty
      have hAB_lt_A : intervalScale r 0 k_pref < intervalScale r 0 s₀ := by
        rw [← hpref_eq k_pref, ← hpref_eq s₀]
        exact hmin_strict s₀ hs0_pos hdisj
      have hB_lt_AB : intervalScale r s₀ k_pref < intervalScale r 0 k_pref :=
        (intervalScale_split_lt r hr hs0_pos hdisj).mp hAB_lt_A
      by_cases hkp_lt : k_pref < k
      · -- Both A and C = [k_pref, k) nonempty
        have hAB_le_ABC : intervalScale r 0 k_pref ≤ intervalScale r 0 k := by
          rw [← hpref_eq k_pref, ← hpref_eq k]
          exact hmin k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
        have hABC_le_C : intervalScale r 0 k ≤ intervalScale r k_pref k :=
          intervalScale_split_le_rev r hr (by omega) hkp_lt hAB_le_ABC
        have hC_lt_BC : intervalScale r k_pref k < intervalScale r s₀ k := by
          rw [← hsuf_eq k_pref, ← hsuf_eq s₀]
          exact hmax_strict k_pref hdisj hkp_lt
        have hBC_lt_B : intervalScale r s₀ k < intervalScale r s₀ k_pref :=
          (intervalScale_split_lt r hr hdisj hkp_lt).mpr hC_lt_BC
        linarith
      · -- C empty (k_pref = k), A nonempty (0 < s₀)
        have hkp_eq : k_pref = k := by omega
        rw [hkp_eq] at hB_lt_AB
        have hABC_le_B : intervalScale r 0 k ≤ intervalScale r s₀ k := by
          rw [← hsuf_eq 0, ← hsuf_eq s₀]
          exact hmax 0 (Finset.mem_range.mpr hk)
        linarith
    · -- A empty (s₀ = 0), so k_pref < k (C nonempty)
      have hs0_eq : s₀ = 0 := by omega
      have hkp_lt : k_pref < k := by omega
      have hB_le_BC : intervalScale r 0 k_pref ≤ intervalScale r 0 k := by
        rw [← hpref_eq k_pref, ← hpref_eq k]
        exact hmin k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
      have hC_lt_BC : intervalScale r k_pref k < intervalScale r 0 k := by
        rw [← hsuf_eq k_pref, ← hsuf_eq 0, ← hs0_eq]
        exact hmax_strict k_pref hdisj hkp_lt
      have hBC_lt_B : intervalScale r 0 k < intervalScale r 0 k_pref :=
        (intervalScale_split_lt r hr (by omega : 0 < k_pref) hkp_lt).mpr hC_lt_BC
      linarith

/-- Existence witness for `self_dual_trichotomy`: every positive `r : Fin k → ℝ` (`k ≥ 1`)
admits a smallest min-prefix `k_pref ∈ [1, k]` and largest max-suffix `s₀ ∈ [0, k)` satisfying
`(k_pref = k ∧ s₀ = 0) ∨ k_pref ≤ s₀`. -/
theorem exists_self_dual_trichotomy {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ k_pref s₀,
      1 ≤ k_pref ∧ k_pref ≤ k ∧ s₀ < k ∧
      (∀ j ∈ Finset.Icc 1 k, prefixScale r k_pref ≤ prefixScale r j) ∧
      (∀ s ∈ Finset.range k, suffixScale r s ≤ suffixScale r s₀) ∧
      ((k_pref = k ∧ s₀ = 0) ∨ k_pref ≤ s₀) := by
  classical
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 k) (prefixScale r)
    ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩
  let Smin := (Finset.Icc 1 k).filter (fun j => prefixScale r j = prefixScale r j₀)
  have hSmin_ne : Smin.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, rfl⟩⟩
  let k_pref := Smin.min' hSmin_ne
  have hkp_mem : k_pref ∈ Smin := Finset.min'_mem Smin hSmin_ne
  have hkp_icc := (Finset.mem_filter.mp hkp_mem).1
  have hkp_eq : prefixScale r k_pref = prefixScale r j₀ := (Finset.mem_filter.mp hkp_mem).2
  have hkp_min : ∀ j ∈ Finset.Icc 1 k, prefixScale r k_pref ≤ prefixScale r j := fun j hj => by
    rw [hkp_eq]; exact hj₀_min j hj
  have hkp_strict : ∀ j, 1 ≤ j → j < k_pref → prefixScale r k_pref < prefixScale r j := fun j hj1 hlt => by
    have hj_icc : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hlt.le.trans (Finset.mem_Icc.mp hkp_icc).2⟩
    have hle := hkp_min j hj_icc
    refine lt_of_le_of_ne hle fun heq => ?_
    have hj_in : j ∈ Smin := Finset.mem_filter.mpr ⟨hj_icc, heq.symm.trans hkp_eq⟩
    have hge : k_pref ≤ j := Finset.min'_le Smin j hj_in
    omega
  obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := Finset.exists_max_image (Finset.range k) (suffixScale r)
    ⟨0, Finset.mem_range.mpr hk⟩
  let Smax := (Finset.range k).filter (fun s => suffixScale r s = suffixScale r s₁)
  have hSmax_ne : Smax.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨hs₁_mem, rfl⟩⟩
  let s₀ := Smax.max' hSmax_ne
  have hs0_mem : s₀ ∈ Smax := Finset.max'_mem Smax hSmax_ne
  have hs0_rng := (Finset.mem_filter.mp hs0_mem).1
  have hs0_eq : suffixScale r s₀ = suffixScale r s₁ := (Finset.mem_filter.mp hs0_mem).2
  have hs0_max : ∀ s ∈ Finset.range k, suffixScale r s ≤ suffixScale r s₀ := fun s hs => by
    rw [hs0_eq]; exact hs₁_max s hs
  have hs0_strict : ∀ s, s₀ < s → s < k → suffixScale r s < suffixScale r s₀ := fun s hgt hsk => by
    have hs_rng : s ∈ Finset.range k := Finset.mem_range.mpr hsk
    have hle := hs0_max s hs_rng
    refine lt_of_le_of_ne hle fun heq => ?_
    have hs_in : s ∈ Smax := Finset.mem_filter.mpr ⟨hs_rng, heq.trans hs0_eq⟩
    have hle_s : s ≤ s₀ := Finset.le_max' Smax s hs_in
    omega
  have htrich := self_dual_trichotomy hk r hr (Finset.mem_Icc.mp hkp_icc).1
    (Finset.mem_Icc.mp hkp_icc).2 (Finset.mem_range.mp hs0_rng)
    hkp_min hkp_strict hs0_max hs0_strict
  exact ⟨k_pref, s₀, (Finset.mem_Icc.mp hkp_icc).1, (Finset.mem_Icc.mp hkp_icc).2,
    Finset.mem_range.mp hs0_rng, hkp_min, hs0_max, htrich⟩

end

end Compressor.Dual
