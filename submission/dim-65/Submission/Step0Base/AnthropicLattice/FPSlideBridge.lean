/-
Copyright (c) 2026 Anthropic, PBC. Adapted for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Fixed-point Cholesky / row-major basis bridge to `SlideCore` and `SlideTermination`:
connects row-vector bases `R : Fin n → Fin n → ℤ` (as used in `hermite-svp` RV64IM solvers),
mutual row-lattice equivalence `SameRowLat`, multiplicative `gsSq` block-product inequalities
(including fixed-point Cholesky relative-error slack `(1 + η) / (1 - η)`), and exact block-SVP
minimizers directly to `Slide.IsSlideReduced`, `Slide.hermiteShortVector_of_slideReduced`,
and `Slide.slide_bounded_symmetric_certificate_input`.
-/
import Submission.Step0Base.AnthropicLattice.SlideTermination

namespace HermiteSVP.AnthropicLattice.FPBridge

open Matrix Finset Real HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.Slide

/-! ## Row-Major Basis ↔ Column-Major `HermiteSVP.Basis` Conversion -/

/-- Convert a row-major integer basis `R` (rows are lattice vectors) into column-major `Basis n`. -/
def rowToCol {n : ℕ} (R : Fin n → Fin n → ℤ) : Basis n :=
  (Matrix.of R)ᵀ

/-- Row-lattice membership: `v = ∑ j, c j * R j`. -/
def InRowLat {n : ℕ} (R : Fin n → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  ∃ c : Fin n → ℤ, ∀ r : Fin n, v r = ∑ j : Fin n, c j * R j r

/-- Mutual row-lattice equivalence matching `hermite-svp`'s `SameRowLat`. -/
def SameRowLat {n : ℕ} (R₀ R : Fin n → Fin n → ℤ) : Prop :=
  (∀ i : Fin n, InRowLat R₀ (R i)) ∧ (∀ i : Fin n, InRowLat R (R₀ i))

theorem rowToCol_apply {n : ℕ} (R : Fin n → Fin n → ℤ) (i j : Fin n) :
    rowToCol R i j = R j i :=
  rfl

theorem rowToCol_col {n : ℕ} (R : Fin n → Fin n → ℤ) (j : Fin n) :
    (fun i => rowToCol R i j) = R j :=
  rfl

theorem colGram_rowToCol {n : ℕ} (R : Fin n → Fin n → ℤ) (i j : Fin n) :
    colGram (rowToCol R) i j = ∑ r : Fin n, R i r * R j r := by
  simp [colGram, rowToCol, Matrix.mul_apply]

/-- Convert mutual `SameRowLat` (between the transpose of column basis `B` and row basis `R`)
into unimodular `SameLattice B (rowToCol R)`. -/
theorem sameLattice_rowToCol_of_sameRowLat {n : ℕ} {B : Basis n} {R : Fin n → Fin n → ℤ}
    (hB : B.det ≠ 0) (hs : SameRowLat (fun i j => B j i) R) :
    SameLattice B (rowToCol R) := by
  choose U hU using hs.1
  choose V hV using hs.2
  let M_U : Matrix (Fin n) (Fin n) ℤ := Matrix.of U
  let M_V : Matrix (Fin n) (Fin n) ℤ := Matrix.of V
  have hR_eq : Matrix.of R = M_U * Bᵀ := by
    ext i r
    simpa [M_U, Matrix.mul_apply] using hU i r
  have hBT_eq : Bᵀ = M_V * Matrix.of R := by
    ext i r
    simpa [M_V, Matrix.mul_apply] using hV i r
  have hdet_BT : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hdet_eq : Bᵀ.det = M_V.det * M_U.det * Bᵀ.det := by
    conv_lhs => rw [hBT_eq, hR_eq]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
  have hVU_det : M_V.det * M_U.det = 1 := by
    have : (M_V.det * M_U.det) * Bᵀ.det = 1 * Bᵀ.det := by linarith
    exact mul_right_cancel₀ hdet_BT this
  refine ⟨M_Uᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact isUnit_iff_exists_inv.mpr ⟨M_V.det, by rw [mul_comm]; exact hVU_det⟩
  · unfold rowToCol
    rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ## Block-Product Telescoping and Multiplicative → Logarithmic Slide Bridges -/

/-- Exact telescoping product of `m` consecutive Gram-Schmidt squared norms starting at `a`:
`vol C (a + m) = vol C a * ∏ t ∈ range m, gsSq C (a + t)`. -/
theorem vol_add_eq_mul_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    vol C (a + m) = vol C a * ∏ t ∈ Finset.range m, gsSq C (a + t) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, vol_succ hC (a + r)]

/-- Ratio of leading volumes equals the product of the intervening `gsSq` values. -/
theorem vol_div_eq_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    vol C (a + m) / vol C a = ∏ t ∈ Finset.range m, gsSq C (a + t) := by
  rw [vol_add_eq_mul_prod_gsSq hC a m, mul_div_cancel_left₀ _ (vol_pos hC a).ne']

/-- Log-volume difference over `[a, a + m)` equals `log (∏ t ∈ range m, gsSq C (a + t))`. -/
theorem logVol_sub_eq_log_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    logVol C (a + m) - logVol C a = Real.log (∏ t ∈ Finset.range m, gsSq C (a + t)) := by
  unfold logVol
  rw [← Real.log_div (vol_pos hC (a + m)).ne' (vol_pos hC a).ne', vol_div_eq_prod_gsSq hC a m]

/-- Convert multiplicative primal block bounds (`gsSq (j*k)^k ≤ h^(2k) * vol((j+1)*k)/vol(j*k)`)
directly into `Slide.IsPrimalSlide k p h C`. -/
theorem isPrimalSlide_of_pow {n k p : ℕ} {h : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq C (j * k) ^ k ≤ h ^ (2 * k) * (vol C ((j + 1) * k) / vol C (j * k))) :
    IsPrimalSlide k p h C := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgs_pos : 0 < gsSq C (j * k) := gsSq_pos hC (j * k)
  have hvol_ratio_pos : 0 < vol C ((j + 1) * k) / vol C (j * k) :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log (pow_pos hgs_pos k) (hprimal j hj)
  rw [Real.log_pow, Real.log_mul (pow_pos hh _).ne' hvol_ratio_pos.ne', Real.log_pow,
    Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne'] at hlog
  have hblock : Real.log (vol C ((j + 1) * k)) - Real.log (vol C (j * k)) = blockLogVol k C j := rfl
  rw [hblock] at hlog
  refine le_of_mul_le_mul_left ?_ hk_pos
  have hrhs : (k : ℝ) * (2 * Real.log h + blockLogVol k C j / (k : ℝ)) =
      ((2 * k : ℕ) : ℝ) * Real.log h + blockLogVol k C j := by
    push_cast; field_simp
  linarith

/-- Convert multiplicative primal block bounds stated directly in terms of `gsSq` products
(matching `FPCholeskyInv`'s `gsSqQ` array) into `Slide.IsPrimalSlide k p h C`. -/
theorem isPrimalSlide_of_gsSq_prod {n k p : ℕ} {h : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq C (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) :
    IsPrimalSlide k p h C := by
  refine isPrimalSlide_of_pow hC hk hh fun j hj => ?_
  have hidx : (j + 1) * k = j * k + k := by ring
  rw [hidx, vol_div_eq_prod_gsSq hC (j * k) k]
  exact hprimal j hj

/-- Convert multiplicative dual block bounds (`vol((j+1)*k + 1)/vol(j*k + 1) ≤ h_d^(2k) * gsSq((j+1)*k)^k`)
directly into `Slide.IsDualSlide k p h_d C`. -/
theorem isDualSlide_of_pow {n k p : ℕ} {h_d : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d)
    (hdual : ∀ j : ℕ, j + 1 < p →
      vol C ((j + 1) * k + 1) / vol C (j * k + 1) ≤ h_d ^ (2 * k) * gsSq C ((j + 1) * k) ^ k) :
    IsDualSlide k p h_d C := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgs_pos : 0 < gsSq C ((j + 1) * k) := gsSq_pos hC _
  have hvol_ratio_pos : 0 < vol C ((j + 1) * k + 1) / vol C (j * k + 1) :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log hvol_ratio_pos (hdual j hj)
  rw [Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne',
    Real.log_mul (pow_pos hhd _).ne' (pow_pos hgs_pos k).ne',
    Real.log_pow, Real.log_pow] at hlog
  rw [div_le_iff₀ hk_pos]
  have hrhs : (2 * Real.log h_d + Real.log (gsSq C ((j + 1) * k))) * (k : ℝ) =
      ((2 * k : ℕ) : ℝ) * Real.log h_d + (k : ℝ) * Real.log (gsSq C ((j + 1) * k)) := by
    push_cast; ring
  unfold logVol
  linarith

/-- Convert multiplicative dual block bounds stated directly in terms of `gsSq` products
(matching `FPCholeskyInv`'s `gsSqQ` array) into `Slide.IsDualSlide k p h_d C`. -/
theorem isDualSlide_of_gsSq_prod {n k p : ℕ} {h_d : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d)
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤ h_d ^ (2 * k) * gsSq C ((j + 1) * k) ^ k) :
    IsDualSlide k p h_d C := by
  refine isDualSlide_of_pow hC hk hhd fun j hj => ?_
  have hidx : (j + 1) * k + 1 = j * k + 1 + k := by ring
  rw [hidx, vol_div_eq_prod_gsSq hC (j * k + 1) k]
  exact hdual j hj

/-! ## Fixed-Point Relative-Error Slack Absorbers (`FPCholeskyInv` `D / 2^P ≈ gsSq`) -/

/-- Absorb fixed-point relative Cholesky error `(1 - η) * gsSq ≤ approx ≤ (1 + η) * gsSq`
into an explicit primal block factor `h * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem isPrimalSlide_of_fp_approx {n k p : ℕ} {h η : ℝ} {C : Basis n} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hD_lo : ∀ t < p * k, (1 - η) * gsSq C t ≤ D t)
    (hD_hi : ∀ t < p * k, D t ≤ (1 + η) * gsSq C t)
    (hfp : ∀ j : ℕ, j < p →
      D (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, D (j * k + t)) :
    IsPrimalSlide k p (h * Real.sqrt ((1 + η) / (1 - η))) C := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine isPrimalSlide_of_gsSq_prod hC hk (mul_pos hh (Real.sqrt_pos.mpr hrat_pos)) fun j hj => ?_
  have hjk_lt : j * k < p * k := Nat.mul_lt_mul_of_pos_right hj hk
  have hlhs : ((1 - η) * gsSq C (j * k)) ^ k ≤ D (j * k) ^ k :=
    pow_le_pow_left₀ (mul_nonneg h1m.le (gsSq_pos hC _).le) (hD_lo (j * k) hjk_lt) k
  have hprod_hi : ∀ m ≤ k, ∏ t ∈ Finset.range m, D (j * k + t) ≤
      ∏ t ∈ Finset.range m, ((1 + η) * gsSq C (j * k + t)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < k := hm
      have hidx : j * k + r < p * k := by
        have : (j + 1) * k ≤ p * k := Nat.mul_le_mul_right k hj
        nlinarith
      have hDr_nn : 0 ≤ D (j * k + r) :=
        (mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ hidx)
      have hprod_nn : 0 ≤ ∏ t ∈ Finset.range r, ((1 + η) * gsSq C (j * k + t)) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg h1p.le (gsSq_pos hC _).le
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_hi _ hidx) hDr_nn hprod_nn
  have hrhs : ∏ t ∈ Finset.range k, D (j * k + t) ≤
      (1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t) := by
    calc ∏ t ∈ Finset.range k, D (j * k + t)
        ≤ ∏ t ∈ Finset.range k, ((1 + η) * gsSq C (j * k + t)) := hprod_hi k le_rfl
      _ = (∏ _t ∈ Finset.range k, (1 + η)) * ∏ t ∈ Finset.range k, gsSq C (j * k + t) :=
          Finset.prod_mul_distrib
      _ = (1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t) := by simp
  have hcomb : (1 - η) ^ k * gsSq C (j * k) ^ k ≤
      h ^ (2 * k) * ((1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) := by
    rw [← mul_pow]
    exact hlhs.trans ((hfp j hj).trans (mul_le_mul_of_nonneg_left hrhs (pow_nonneg hh.le _)))
  have hsqrt_pow : (h * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * k) =
      h ^ (2 * k) * ((1 + η) / (1 - η)) ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ k := pow_pos h1m k
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ k * (h ^ (2 * k) * ((1 + η) ^ k / (1 - η) ^ k) *
      ∏ t ∈ Finset.range k, gsSq C (j * k + t)) =
      h ^ (2 * k) * ((1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) := by
    field_simp
  linarith

/-- Symmetric dual fixed-point relative Cholesky error absorber: absorbs
`(1 - η) * gsSq ≤ D ≤ (1 + η) * gsSq` into dual block factor `h_d * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem isDualSlide_of_fp_approx {n k p : ℕ} {h_d η : ℝ} {C : Basis n} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hD_lo : ∀ t < p * k, (1 - η) * gsSq C t ≤ D t)
    (hD_hi : ∀ t < p * k, D t ≤ (1 + η) * gsSq C t)
    (hfp : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, D (j * k + 1 + t) ≤ h_d ^ (2 * k) * D ((j + 1) * k) ^ k) :
    IsDualSlide k p (h_d * Real.sqrt ((1 + η) / (1 - η))) C := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine isDualSlide_of_gsSq_prod hC hk (mul_pos hhd (Real.sqrt_pos.mpr hrat_pos)) fun j hj => ?_
  have hj1_lt : (j + 1) * k < p * k := Nat.mul_lt_mul_of_pos_right hj hk
  have hprod_lo : ∀ m ≤ k, ∏ t ∈ Finset.range m, ((1 - η) * gsSq C (j * k + 1 + t)) ≤
      ∏ t ∈ Finset.range m, D (j * k + 1 + t) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < k := hm
      have hidx : j * k + 1 + r < p * k := by
        have : (j + 1) * k < p * k := hj1_lt
        nlinarith
      have hprod_nn : 0 ≤ ∏ t ∈ Finset.range r, D (j * k + 1 + t) :=
        Finset.prod_nonneg fun t ht => by
          have ht_idx : j * k + 1 + t < p * k := by
            have := Finset.mem_range.mp ht
            nlinarith
          exact (mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ ht_idx)
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_lo _ hidx)
        (mul_nonneg h1m.le (gsSq_pos hC _).le) hprod_nn
  have hlhs : (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤
      ∏ t ∈ Finset.range k, D (j * k + 1 + t) := by
    calc (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t)
        = (∏ _t ∈ Finset.range k, (1 - η)) * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) := by simp
      _ = ∏ t ∈ Finset.range k, ((1 - η) * gsSq C (j * k + 1 + t)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ t ∈ Finset.range k, D (j * k + 1 + t) := hprod_lo k le_rfl
  have hrhs_D : D ((j + 1) * k) ^ k ≤ ((1 + η) * gsSq C ((j + 1) * k)) ^ k :=
    pow_le_pow_left₀
      ((mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ hj1_lt))
      (hD_hi _ hj1_lt) k
  have hcomb : (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤
      h_d ^ (2 * k) * ((1 + η) ^ k * gsSq C ((j + 1) * k) ^ k) := by
    rw [← mul_pow]
    exact hlhs.trans ((hfp j hj).trans (mul_le_mul_of_nonneg_left hrhs_D (pow_nonneg hhd.le _)))
  have hsqrt_pow : (h_d * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * k) =
      h_d ^ (2 * k) * ((1 + η) / (1 - η)) ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ k := pow_pos h1m k
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ k * (h_d ^ (2 * k) * ((1 + η) ^ k / (1 - η) ^ k) *
      gsSq C ((j + 1) * k) ^ k) =
      h_d ^ (2 * k) * ((1 + η) ^ k * gsSq C ((j + 1) * k) ^ k) := by
    field_simp
  linarith

/-! ## Direct End-to-End Row-Major Slide Certificates for `HermiteSVP` -/

/-- Direct `HermiteShortVector` certificate for a row-major output basis `R` satisfying
`SameRowLat (fun i j => B₀ j i) R` and multiplicative `gsSq`-product primal/dual slide bounds. -/
theorem hermiteShortVector_of_rowSlide_gsSq {n k p a b_den : ℕ} {h h_d : ℝ}
    {B₀ : Basis n} {R : Fin n → Fin n → ℤ}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hB₀ : B₀.det ≠ 0) (hsame : SameRowLat (fun i j => B₀ j i) R)
    (hh : 1 ≤ h) (hhd : 1 ≤ h_d)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq (rowToCol R) (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + t))
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + 1 + t) ≤
        h_d ^ (2 * k) * gsSq (rowToCol R) ((j + 1) * k) ^ k)
    (hγ : h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R ⟨0, by nlinarith⟩) := by
  have hlat : SameLattice B₀ (rowToCol R) := sameLattice_rowToCol_of_sameRowLat hB₀ hsame
  have hR_det : (rowToCol R).det ≠ 0 := hlat.det_ne_zero hB₀
  have hslide : IsSlideReduced k p h h_d (rowToCol R) :=
    ⟨isPrimalSlide_of_gsSq_prod hR_det (by omega) (lt_of_lt_of_le zero_lt_one hh) hprimal,
     isDualSlide_of_gsSq_prod hR_det (by omega) (lt_of_lt_of_le zero_lt_one hhd) hdual⟩
  exact hermiteShortVector_of_slideReduced hnp hk hp hB₀ hlat hh hhd hslide hγ

/-- End-to-end bounded-step symmetric (`h_d = h`) row-major Slide Reduction certificate
directly taking `RiscvDimensionInput d B₀` and yielding `γ = h^((n-1)/(k-1))` plus the
explicit worst-case step bound. -/
theorem rowSlide_bounded_symmetric_certificate_input {d n k p S a b_den : ℕ} {h δ : ℝ}
    {B₀ : Basis n} {R : Fin n → Fin n → ℤ}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hin : RiscvDimensionInput d B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h)
    (hrun : SlideRun k p δ S B₀ (rowToCol R))
    (hprimal : ∀ j : ℕ, j < p →
      gsSq (rowToCol R) (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + t))
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + 1 + t) ≤
        h ^ (2 * k) * gsSq (rowToCol R) ((j + 1) * k) ^ k)
    (hγ : h ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R ⟨0, by nlinarith⟩) ∧
      (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) / Real.log (1 / δ) := by
  have hR_det : (rowToCol R).det ≠ 0 := hrun.sameLattice.det_ne_zero hin.1
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hslide : IsSlideReduced k p h h (rowToCol R) :=
    ⟨isPrimalSlide_of_gsSq_prod hR_det (by omega) hh_pos hprimal,
     isDualSlide_of_gsSq_prod hR_det (by omega) hh_pos hdual⟩
  exact slide_bounded_symmetric_certificate_input hnp hk hp hin hδ0 hδ1 hh hrun hslide hγ

end HermiteSVP.AnthropicLattice.FPBridge
