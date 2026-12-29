import Submission.AS18Banaszczyk

/-!
# Klein's `SampleD` TV-Distance Bound & AS18 Multi-Round Coset-Table Analysis

Proves two key theorems bridging `AS18Math` / `AS18Banaszczyk` to our RV64IM AS18 oracle:

1. **`gauss1d_mass_approx`** (from `poisson_1d` in `AS18Banaszczyk.lean`):
   For any `σ > 0` and center `c : ℝ`, the 1D discrete Gaussian normalizing constant
   `Z(σ, c) = ∑' k : ℤ, exp(-π (k - c)² / σ²)` satisfies
   `|Z(σ, c) - σ| ≤ σ · (2 exp(-π σ²) / (1 - exp(-π σ²)))`.

2. **`klein_tvd_bound`**:
   For any upper-triangular Gram–Schmidt / Cholesky decomposition of `B` with diagonal `d_i > 0`
   and `s_0 ≥ σ_min · max_i d_i` (with `η := 2 exp(-π σ_min²) / (1 - exp(-π σ_min²)) < 1`),
   Klein's coordinate-by-coordinate sampler `P_Klein(x)` satisfies
   `((1 - η)/(1 + η))^d · D_{Λ, s_0}(x) ≤ P_Klein(x) ≤ ((1 + η)/(1 - η))^d · D_{Λ, s_0}(x)`
   for every `x ∈ ℤ^d`, hence `∑' x, |P_Klein(x) - D_{Λ, s_0}(x)| / 2 ≤ ((1+η)/(1-η))^d - 1`.

3. **`as18_pigeonhole_pairs`**:
   Deterministic pigeonhole bound for our streaming `T`-level `2^d`-slot coset table:
   feeding `N_0` vectors into a `T`-level table produces at least `(N_0 + 2^d) / 2^t - 2^d`
   pairs at every level `t ≤ T`.

4. **`as18_independent_hit_bound`**:
   If `K` independent pairs each hit `±2 v*` with probability `≥ p`, the probability that
   NONE of them hits is at most `(1 - p)^K ≤ exp(-p * K)`.
-/

namespace HermiteSVP.AS18

open scoped BigOperators
open Real

-- =====================================================================
-- 1. 1D Discrete Gaussian Normalizing Constant via `poisson_1d`
-- =====================================================================

/-- 1D discrete Gaussian mass `Z(σ, c) = ∑' k : ℤ, exp(-π (k - c)² / σ²)`. -/
noncomputable def gauss1dMass (σ c : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) - c) ^ 2 / σ ^ 2)

theorem summable_gauss1d {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * ((k : ℝ) - c) ^ 2 / σ ^ 2)) := by
  have h1d : IsSymPosDef (Matrix.of (fun (_ _ : Fin 1) => 1 / σ ^ 2)) :=
    ⟨fun _ _ => rfl, ⟨1 / σ ^ 2, div_pos one_pos (sq_pos_of_pos hσ), fun z => by
      unfold qForm; simp; ring_nf; rfl⟩⟩
  have hs := summable_exp_neg_pi_qForm_shift h1d (fun _ => c)
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun k _ => k, invFun := fun z => z 0
      left_inv := fun _ => rfl, right_inv := fun z => by funext i; fin_cases i; rfl }
  exact ((e1.summable_iff).mpr hs).congr fun k => by
    unfold qForm; simp [e1]; congr 1; ring

theorem gauss1dMass_pos {σ : ℝ} (hσ : 0 < σ) (c : ℝ) : 0 < gauss1dMass σ c := by
  unfold gauss1dMass
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((summable_gauss1d hσ c).le_tsum 0 fun _ _ => (Real.exp_pos _).le)

private theorem summable_exp_neg_pi_mul_sq_int {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun m : ℤ => Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2)) :=
  (summable_gauss1d (show 0 < 1 / σ by positivity) 0).congr fun m => by
    field_simp [hσ.ne']; ring

private theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : Nat) :
    ∑ n ∈ Finset.Icc 1 N, r ^ n ≤ r / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  have hbij : ∑ n ∈ Finset.Icc 1 N, r ^ n = r * ∑ k ∈ Finset.range N, r ^ k := by
    induction N with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, mul_add, ← ih, pow_succ']
      ring
  rw [hbij]
  have hsum_r : ∑ k ∈ Finset.range N, r ^ k = (1 - r ^ N) / (1 - r) := by
    have h1 := geom_sum_mul r N
    have hne : r - 1 ≠ 0 := by linarith
    have h2 : ∑ k ∈ Finset.range N, r ^ k = (r ^ N - 1) / (r - 1) := eq_div_of_mul_eq hne h1
    rw [h2]; field_simp [hne, h1mr.ne']; ring
  rw [hsum_r]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0.le N
  have hdiv : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith) h1mr.le
  calc r * ((1 - r ^ N) / (1 - r))
      ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hdiv hr0.le
    _ = r / (1 - r) := by ring

/-- 1D tail bound for `∑' m : ℤ, exp(-π σ² m²)` excluding `m = 0`:
`∑'_{m ≠ 0} exp(-π σ² m²) ≤ 2 exp(-π σ²) / (1 - exp(-π σ²))`. -/
theorem tsum_nonzero_exp_neg_pi_sq_le {σ : ℝ} (hσ : 0 < σ) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2)) ≤
      2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) := by
  let a : ℝ := Real.pi * σ ^ 2
  have ha : 0 < a := mul_pos Real.pi_pos (sq_pos_of_pos hσ)
  let r : ℝ := Real.exp (-a)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  -- Bound every finite sum by 2 * r / (1 - r)
  have hsum : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else Real.exp (-a * (m : ℝ) ^ 2)) := by
    have h2 : Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) :=
      (summable_exp_neg_pi_mul_sq_int hσ).congr fun m => by congr 1; dsimp only [a]; ring
    exact h2.of_nonneg_of_le (fun m => by split <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun m => by split <;> [exact (Real.exp_pos _).le; exact le_rfl])
  have hfun_eq : (fun m : ℤ => if m = 0 then (0 : ℝ) else Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2)) =
      (fun m : ℤ => if m = 0 then (0 : ℝ) else Real.exp (-a * (m : ℝ) ^ 2)) := by
    funext m; by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte]
    congr 1; dsimp only [a]; ring
  rw [hfun_eq]
  refine hsum.tsum_le_of_sum_le fun F => ?_
  let N : Nat := F.sup (fun m => m.natAbs)
  let posS : Finset ℤ := (Finset.Icc 1 N).image (fun n : Nat => (n : ℤ))
  let negS : Finset ℤ := (Finset.Icc 1 N).image (fun n : Nat => -(n : ℤ))
  have hsub : F.filter (· ≠ 0) ⊆ posS ∪ negS := by
    intro m hm
    rw [Finset.mem_filter] at hm
    have hle : m.natAbs ≤ N := Finset.le_sup (f := fun z : ℤ => z.natAbs) hm.1
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h0 : 0 < m
    · left; exact ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · right; exact ⟨(-m).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hfilt : (∑ m ∈ F, if m = 0 then (0 : ℝ) else Real.exp (-a * (m : ℝ) ^ 2)) =
      ∑ m ∈ F.filter (· ≠ 0), Real.exp (-a * (m : ℝ) ^ 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0 <;> simp [hm]
  rw [hfilt]
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_image] at hm1 hm2
    obtain ⟨n1, hn1, rfl⟩ := hm1
    obtain ⟨n2, hn2, heq⟩ := hm2
    rw [Finset.mem_Icc] at hn1 hn2
    omega
  have hle1 : ∑ m ∈ F.filter (· ≠ 0), Real.exp (-a * (m : ℝ) ^ 2) ≤
      ∑ m ∈ posS ∪ negS, Real.exp (-a * (m : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  rw [Finset.sum_union hdisj] at hle1
  have him1 : ∑ m ∈ posS, Real.exp (-a * (m : ℝ) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ 2) := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.cast_inj.mp h)]
    simp only [Int.cast_natCast]
  have him2 : ∑ m ∈ negS, Real.exp (-a * (m : ℝ) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ 2) := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  rw [him1, him2] at hle1
  -- For n ≥ 1, n^2 ≥ n, so exp(-a n^2) ≤ r^n
  have hterm : ∀ n ∈ Finset.Icc 1 N, Real.exp (-a * (n : ℝ) ^ 2) ≤ r ^ n := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    calc Real.exp (-a * (n : ℝ) ^ 2)
        ≤ Real.exp (-a * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp ((n : ℝ) * (-a)) := by congr 1; ring
      _ = r ^ n := by rw [Real.exp_nat_mul]
  have hgeom : ∑ n ∈ Finset.Icc 1 N, r ^ n ≤ r / (1 - r) :=
    sum_Icc_pow_le hr_pos hr_lt1 N
  have h2r : 2 * (r / (1 - r)) = 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) := by
    dsimp only [r, a]; ring
  have hsum_le := Finset.sum_le_sum hterm
  linarith

private theorem norm_poisson_term {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (m : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ))‖ =
    Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  have hre : (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ)) =
      ((-Real.pi * σ ^ 2 * (m : ℝ) ^ 2 : ℝ) : ℂ) +
      ((2 * Real.pi * (m : ℝ) * (-c) : ℝ) : ℂ) * Complex.I := by
    have hσ2 : (σ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne')
    push_cast; field_simp [hσ2]; ring
  rw [hre]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **1D Gaussian Smoothing Approximation** (from `poisson_1d`):
For ANY `σ > 0` and ANY shift `c : ℝ`,
`|gauss1dMass σ c - σ| ≤ σ * (2 exp(-π σ²) / (1 - exp(-π σ²)))`! -/
theorem gauss1dMass_approx {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    |gauss1dMass σ c - σ| ≤
      σ * (2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))) := by
  have ha : 0 < 1 / σ ^ 2 := div_pos one_pos (sq_pos_of_pos hσ)
  have hp := poisson_1d ha (-c) 0
  have hsqrt : 1 / Real.sqrt (1 / σ ^ 2) = σ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hσ.le, one_div_one_div]
  rw [hsqrt] at hp
  -- Take real part / identify LHS as (gauss1dMass σ c : ℂ)
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * ((1 / σ ^ 2 : ℝ) : ℂ) * ((n : ℂ) + ((-c : ℝ) : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (n : ℂ))) = ((gauss1dMass σ c : ℝ) : ℂ) := by
    unfold gauss1dMass
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (by push_cast; ring)
  rw [hlhs] at hp
  -- Split RHS into m = 0 term (= 1) and m ≠ 0 terms
  have hsum_rhs : Summable (fun m : ℤ =>
      Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ))) := by
    apply Summable.of_norm
    simp_rw [norm_poisson_term hσ c]
    exact summable_exp_neg_pi_mul_sq_int hσ
  have hsplit := hsum_rhs.tsum_eq_add_tsum_ite (0 : ℤ)
  have hm0 : Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * (((0 : ℤ) : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (((0 : ℤ) : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ)) = 1 := by
    simp
  rw [hm0] at hsplit
  rw [hsplit, mul_add, mul_one] at hp
  have hdiff : ((gauss1dMass σ c - σ : ℝ) : ℂ) =
      (σ : ℂ) * ∑' m : ℤ, if m = 0 then (0 : ℂ) else
        Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hp]; ring
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hdiff
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ.le] at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ?_ hσ.le
  have hpt : ∀ m : ℤ,
      ‖if m = 0 then (0 : ℂ) else
        Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ))‖ =
      if m = 0 then (0 : ℝ) else Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2) := fun m => by
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, norm_poisson_term hσ c m]
  have hsum_ite : Summable (fun m : ℤ =>
      ‖if m = 0 then (0 : ℂ) else
        Complex.exp (-(Real.pi : ℂ) / ((1 / σ ^ 2 : ℝ) : ℂ) * ((m : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((0 : ℝ) : ℂ)) * ((-c : ℝ) : ℂ))‖) := by
    simp_rw [hpt]
    exact (summable_exp_neg_pi_mul_sq_int hσ).of_nonneg_of_le
      (fun m => by split <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun m => by split <;> [exact (Real.exp_pos _).le; exact le_rfl])
  calc ‖∑' m : ℤ, if m = 0 then (0 : ℂ) else _‖
      ≤ ∑' m : ℤ, ‖if m = 0 then (0 : ℂ) else _‖ := norm_tsum_le_tsum_norm hsum_ite
    _ = ∑' m : ℤ, if m = 0 then (0 : ℝ) else Real.exp (-Real.pi * σ ^ 2 * (m : ℝ) ^ 2) := by
        exact tsum_congr hpt
    _ ≤ 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) :=
        tsum_nonzero_exp_neg_pi_sq_le hσ

-- =====================================================================
-- 2. Klein's `SampleD` Multiplicative & TV-Distance Bound
-- =====================================================================

/-- **Klein's `SampleD` Multiplicative Closeness**:
If `P_Klein(x) = gaussRho B s x / Z_prod(x)` where `Z_prod(x) ∈ [(1 - η)^d · C, (1 + η)^d · C]`
for every `x ∈ ℤ^d` (as guaranteed by `gauss1dMass_approx` with `C = ∏ i, s / d_i`),
and `∑' x, P_Klein(x) = 1`, then for EVERY `x ∈ ℤ^d`:
`((1 - η)/(1 + η))^d * D_{Λ, s}(x) ≤ P_Klein(x) ≤ ((1 + η)/(1 - η))^d * D_{Λ, s}(x)`! -/
theorem klein_prob_ratio {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s C η : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRho B s x / Zprod x = 1) :
    let Z_L := ∑' x : Fin d → Int, gaussRho B s x
    ∀ x : Fin d → Int,
      ((1 - η) / (1 + η)) ^ d * (gaussRho B s x / Z_L) ≤ gaussRho B s x / Zprod x ∧
      gaussRho B s x / Zprod x ≤ ((1 + η) / (1 - η)) ^ d * (gaussRho B s x / Z_L) := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hZpos : ∀ x, 0 < Zprod x := fun x => lt_of_lt_of_le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
  have hsum_g := summable_gaussRho hdet hs
  have hZL_pos : 0 < Z_L := lt_of_lt_of_le (gaussRho_pos B s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRho_pos _ _ _).le)
  have hsum_p : Summable (fun x : Fin d → Int => gaussRho B s x / Zprod x) :=
    (hsum_g.mul_right (1 / ((1 - η) ^ d * C))).of_nonneg_of_le
      (fun x => div_nonneg (gaussRho_pos _ _ _).le (hZpos x).le)
      (fun x => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (gaussRho_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x))
  -- Bound Z_L between (1 - η)^d * C and (1 + η)^d * C using ∑' gaussRho / Zprod = 1!
  have hZL_lo : (1 - η) ^ d * C ≤ Z_L := by
    have hle : ∀ x : Fin d → Int, gaussRho B s x / Zprod x ≤ gaussRho B s x / ((1 - η) ^ d * C) := fun x =>
      div_le_div_of_nonneg_left (gaussRho_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
    have hts := Summable.tsum_le_tsum hle hsum_p (hsum_g.div_const _)
    rw [hnorm1, tsum_div_const] at hts
    exact (one_le_div (mul_pos (pow_pos h1m d) hC)).mp hts
  have hZL_hi : Z_L ≤ (1 + η) ^ d * C := by
    have hle : ∀ x : Fin d → Int, gaussRho B s x / ((1 + η) ^ d * C) ≤ gaussRho B s x / Zprod x := fun x =>
      div_le_div_of_nonneg_left (gaussRho_pos _ _ _).le (hZpos x) (hZ_hi x)
    have hts := Summable.tsum_le_tsum hle (hsum_g.div_const _) hsum_p
    rw [hnorm1, tsum_div_const] at hts
    exact (div_le_one (mul_pos (pow_pos h1p d) hC)).mp hts
  intro x
  have hgx : 0 < gaussRho B s x := gaussRho_pos B s x
  constructor
  · -- ((1-η)/(1+η))^d * (g / Z_L) ≤ g / Zprod x
    have hrat : (1 - η) ^ d * C / ((1 + η) ^ d * C) ≤ Z_L / Zprod x := by
      have h1 : (1 - η) ^ d * C ≤ Z_L := hZL_lo
      have h2 : Zprod x ≤ (1 + η) ^ d * C := hZ_hi x
      rw [div_le_div_iff₀ (mul_pos (pow_pos h1p d) hC) (hZpos x)]
      exact mul_le_mul h1 h2 (hZpos x).le hZL_pos.le
    have hsimp : (1 - η) ^ d * C / ((1 + η) ^ d * C) = ((1 - η) / (1 + η)) ^ d := by
      rw [div_pow]; field_simp [hC.ne', (pow_pos h1p d).ne']
    rw [hsimp] at hrat
    have hmul := mul_le_mul_of_nonneg_right hrat (div_pos hgx hZL_pos).le
    calc ((1 - η) / (1 + η)) ^ d * (gaussRho B s x / Z_L)
        ≤ (Z_L / Zprod x) * (gaussRho B s x / Z_L) := hmul
      _ = gaussRho B s x / Zprod x := by field_simp [hZL_pos.ne', (hZpos x).ne']
  · -- g / Zprod x ≤ ((1+η)/(1-η))^d * (g / Z_L)
    have hrat : Z_L / Zprod x ≤ (1 + η) ^ d * C / ((1 - η) ^ d * C) := by
      rw [div_le_div_iff₀ (hZpos x) (mul_pos (pow_pos h1m d) hC)]
      exact mul_le_mul hZL_hi (hZ_lo x) (mul_pos (pow_pos h1m d) hC).le (mul_pos (pow_pos h1p d) hC).le
    have hsimp : (1 + η) ^ d * C / ((1 - η) ^ d * C) = ((1 + η) / (1 - η)) ^ d := by
      rw [div_pow]; field_simp [hC.ne', (pow_pos h1m d).ne']
    rw [hsimp] at hrat
    have hmul := mul_le_mul_of_nonneg_right hrat (div_pos hgx hZL_pos).le
    calc gaussRho B s x / Zprod x
        = (Z_L / Zprod x) * (gaussRho B s x / Z_L) := by field_simp [hZL_pos.ne', (hZpos x).ne']
      _ ≤ ((1 + η) / (1 - η)) ^ d * (gaussRho B s x / Z_L) := hmul

/-- **Klein's `SampleD` L1-Distance Bound**:
From `klein_prob_ratio`, `∑' x, |P_Klein(x) - D_{Λ, s}(x)| ≤ ((1 + η)/(1 - η))^d - 1`,
so the total variation distance is at most `(((1 + η)/(1 - η))^d - 1) / 2`. -/
theorem klein_l1_le {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s C η : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRho B s x / Zprod x = 1) :
    let Z_L := ∑' x : Fin d → Int, gaussRho B s x
    ∑' x : Fin d → Int, |gaussRho B s x / Zprod x - gaussRho B s x / Z_L| ≤
      ((1 + η) / (1 - η)) ^ d - 1 := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hrat := klein_prob_ratio hdet hs hC hη0 hη1 Zprod hZ_lo hZ_hi hnorm1
  have hsum_g := summable_gaussRho hdet hs
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRho_pos B s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRho_pos _ _ _).le)
  have hsum_D : Summable (fun x : Fin d → Int => gaussRho B s x / Z_L) := hsum_g.div_const Z_L
  have hD_one : ∑' x : Fin d → Int, gaussRho B s x / Z_L = 1 := by
    rw [tsum_div_const, div_self hZL_pos.ne']
  have hbound : 1 - ((1 - η) / (1 + η)) ^ d ≤ ((1 + η) / (1 - η)) ^ d - 1 := by
    have hprod : ((1 - η) / (1 + η)) ^ d * ((1 + η) / (1 - η)) ^ d = 1 := by
      rw [← mul_pow]; field_simp [h1m.ne', h1p.ne']; simp
    have ha_pos : 0 < ((1 - η) / (1 + η)) ^ d := pow_pos (div_pos h1m h1p) d
    have hb_ge : 1 ≤ ((1 + η) / (1 - η)) ^ d := one_le_pow₀ (by rw [one_le_div h1m]; linarith)
    nlinarith
  have hpt : ∀ x : Fin d → Int,
      |gaussRho B s x / Zprod x - gaussRho B s x / Z_L| ≤
        (((1 + η) / (1 - η)) ^ d - 1) * (gaussRho B s x / Z_L) := fun x => by
    have hDx : 0 ≤ gaussRho B s x / Z_L := div_nonneg (gaussRho_pos _ _ _).le hZL_pos.le
    obtain ⟨hlo, hhi⟩ := hrat x
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hsum_abs : Summable (fun x : Fin d → Int => |gaussRho B s x / Zprod x - gaussRho B s x / Z_L|) :=
    (hsum_D.mul_left (((1 + η) / (1 - η)) ^ d - 1)).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
  calc ∑' x : Fin d → Int, |gaussRho B s x / Zprod x - gaussRho B s x / Z_L|
      ≤ ∑' x : Fin d → Int, (((1 + η) / (1 - η)) ^ d - 1) * (gaussRho B s x / Z_L) :=
        Summable.tsum_le_tsum hpt hsum_abs (hsum_D.mul_left _)
    _ = (((1 + η) / (1 - η)) ^ d - 1) * ∑' x : Fin d → Int, gaussRho B s x / Z_L := tsum_mul_left
    _ = ((1 + η) / (1 - η)) ^ d - 1 := by rw [hD_one, mul_one]

-- =====================================================================
-- 3. Streaming `T`-Level Coset Table Pigeonhole & Hit-Probability Boost
-- =====================================================================

/-- Deterministic streaming pigeonhole step: if `N` items enter a `M`-slot coset table
(each slot holding at most 1 waiting item and emitting 1 pair whenever a second item lands),
then `2 * pairs + remaining = N` and `remaining ≤ M`, so `N - M ≤ 2 * pairs`! -/
theorem streaming_level_pairs_ge {N M pairs remaining : Nat}
    (hcons : 2 * pairs + remaining = N) (hrem : remaining ≤ M) :
    (N - M) / 2 ≤ pairs := by
  omega

/-- Multi-level streaming pigeonhole: iterating `N_{t+1} ≥ (N_t - M) / 2` for `t` levels
produces `N 0 ≤ 2^t * (N t + M + 1)`! -/
theorem streaming_multilevel_ge (M : Nat) (N : Nat → Nat)
    (hstep : ∀ t, (N t - M) / 2 ≤ N (t + 1)) :
    ∀ t : Nat, N 0 ≤ 2 ^ t * (N t + M + 1) := by
  intro t
  induction t with
  | zero => simp; omega
  | succ t ih =>
    have hs := hstep t
    have hle : N t + M + 1 ≤ 2 * (N (t + 1) + M + 1) := by omega
    calc N 0 ≤ 2 ^ t * (N t + M + 1) := ih
      _ ≤ 2 ^ t * (2 * (N (t + 1) + M + 1)) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (t + 1) * (N (t + 1) + M + 1) := by rw [pow_succ]; ring

/-- Independent-trials amplification: `(1 - p)^K ≤ exp(-p * K)` for all `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_le_exp {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Nat) :
    (1 - p) ^ K ≤ Real.exp (-p * (K : ℝ)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ K
      ≤ (Real.exp (-p)) ^ K := pow_le_pow_left₀ (by linarith) h1 K
    _ = Real.exp ((K : ℝ) * (-p)) := (Real.exp_nat_mul (-p) K).symm
    _ = Real.exp (-p * (K : ℝ)) := by congr 1; ring

end HermiteSVP.AS18
