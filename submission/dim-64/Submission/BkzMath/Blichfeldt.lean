import Submission.BkzMath.BkzCertTable
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blichfeldt (1914) Parabolic Lattice Density Bound and Tightened Primal-BKZ Certificates

This module formalizes H. F. Blichfeldt's (1914) upper bound on Hermite's constant,
`γ_d ≤ (2 / π) * Γ(d / 2 + 2)^(2 / d)` (`Trans. Amer. Math. Soc. 15 (1914), 227–235`),
and lifts it through the coroutine-exact primal BKZ martingale bridge (`BkzRunRel`) with
**zero edits** to the RV64IM assembly image or any base LLL / Minkowski modules:

1. **`blichfeldt_upperTriangular`**:
   - Uses `ZSpan.setFinite_inter` on `closedBall 0 ‖b 0‖` to extract a shortest nonzero lattice
     vector `v₀` of norm `λ = ‖v₀‖ > 0` (`∀ u ≠ w ∈ L, λ ≤ ‖u - w‖`).
   - Proves the pointwise parabolic density bound `∑' u : L, max 0 (1 - 2 ‖x + u‖² / λ²) ≤ 1`
     via the discrete quadratic variance identity on `Finset`.
   - Applies fundamental-domain tiling (`ZSpan.isAddFundamentalDomain'`, `lintegral_eq_tsum''`,
     `lintegral_tsum`) and layer-cake integration (`MeasureTheory.lintegral_eq_lintegral_meas_le`,
     `EuclideanSpace.volume_closedBall`, FTC, and `Real.Gamma_add_one`) to establish
     `λ² ≤ gammaBarBlich d * (∏ u, R u u ^ 2)^(1 / d)`.
2. **`gammaBarRatBlich` (`1 ≤ d ≤ 36`)**:
   - `10⁻⁵`-precision rational ceiling table bounding `min (gammaBar d) (gammaBarBlich d)` from
     `Real.pi_gt_d20` and exact `Gamma` evaluations (`d = 1` exact `1`, `d ≥ 3` strictly tighter
     than Minkowski's `gammaBarRatFine`).
3. **`bkzRunRel_hermiteShortVector_blich` & All 15 Wave-3 Target Certificates**:
   - Upgrades `dim-4..128` flagships with zero RV64IM code changes (`dim-128` `BKZ-24`:
     `197.8 → 52.28`, `3.78×` tighter) and certifies `dim-160`, `dim-192`, `dim-208`, `dim-224`
     within `W ≤ 2^140`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz

open MeasureTheory
open scoped BigOperators Nat

/-! ## Section 1: Blichfeldt Constant & Discrete Quadratic Variance Lemmas -/

/-- Blichfeldt's (1914) Hermite constant upper bound `γ̄^Blich_d = (2 / π) * Γ(d / 2 + 2)^(2 / d)`. -/
noncomputable def gammaBarBlich (d : Nat) : ℝ :=
  (2 / Real.pi) * (Real.Gamma ((d : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (d : ℝ))

theorem gammaBarBlich_pos {d : Nat} (_hd : 0 < d) : 0 < gammaBarBlich d := by
  unfold gammaBarBlich
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg : 0 < Real.Gamma ((d : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  exact mul_pos (div_pos (by norm_num) hpi) (Real.rpow_pos_of_pos hg _)

theorem gammaBarBlich_nonneg {d : Nat} (hd : 0 < d) : 0 ≤ gammaBarBlich d :=
  (gammaBarBlich_pos hd).le

/-- Exact 1D finite-set variance identity:
`(∑ u ∈ s, ∑ w ∈ s, (f u - f w)^2) + 2 * (∑ u ∈ s, f u)^2 = 2 * |s| * ∑ u ∈ s, (f u)^2`. -/
private theorem finset_pair_sub_sq_real {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∑ u ∈ s, ∑ w ∈ s, (f u - f w) ^ 2) + 2 * (∑ u ∈ s, f u) ^ 2 =
      2 * (s.card : ℝ) * ∑ u ∈ s, (f u) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by simp [ha]
    have hrow :
        ∑ w ∈ insert a s, (f a - f w) ^ 2 = ∑ w ∈ s, (f a - f w) ^ 2 := by
      rw [Finset.sum_insert ha]; simp
    have htail :
        ∑ u ∈ s, ∑ w ∈ insert a s, (f u - f w) ^ 2 =
          (∑ u ∈ s, (f u - f a) ^ 2) + ∑ u ∈ s, ∑ w ∈ s, (f u - f w) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_insert ha
    have hsymm :
        ∑ u ∈ s, (f u - f a) ^ 2 = ∑ u ∈ s, (f a - f u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by ring
    have hexp :
        ∑ u ∈ s, (f a - f u) ^ 2 =
          (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ u ∈ s, f u) + ∑ u ∈ s, (f u) ^ 2 := by
      have h1 : ∀ u : α, (f a - f u) ^ 2 = (f a) ^ 2 - (2 * f a * f u) + (f u) ^ 2 :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [mul_assoc]
    have houter :
        ∑ u ∈ insert a s, ∑ w ∈ insert a s, (f u - f w) ^ 2 =
          2 * (∑ u ∈ s, (f a - f u) ^ 2) + ∑ u ∈ s, ∑ w ∈ s, (f u - f w) ^ 2 := by
      rw [Finset.sum_insert ha, hrow, htail, hsymm]; ring
    rw [hcard, houter, Finset.sum_insert ha, Finset.sum_insert ha, hexp]
    linarith

/-- Euclidean-norm pairwise squared-difference upper bound on `EuclideanSpace ℝ (Fin d)`. -/
private theorem finset_euclid_pair_sub_sq_le {α : Type*} [DecidableEq α] {d : Nat}
    (s : Finset α) (y : α → EuclideanSpace ℝ (Fin d)) :
    (∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖ ^ 2) ≤
      2 * (s.card : ℝ) * ∑ u ∈ s, ‖y u‖ ^ 2 := by
  have hlhs :
      (∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖ ^ 2) =
        ∑ i : Fin d, ∑ u ∈ s, ∑ w ∈ s, ((y u).ofLp i - (y w).ofLp i) ^ 2 := by
    trans (∑ u ∈ s, ∑ i : Fin d, ∑ w ∈ s, ((y u).ofLp i - (y w).ofLp i) ^ 2)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    · exact Finset.sum_comm
  have hrhs :
      2 * (s.card : ℝ) * (∑ u ∈ s, ‖y u‖ ^ 2) =
        ∑ i : Fin d, (2 * (s.card : ℝ) * ∑ u ∈ s, ((y u).ofLp i) ^ 2) := by
    have h1 : (∑ u ∈ s, ‖y u‖ ^ 2) = ∑ i : Fin d, ∑ u ∈ s, ((y u).ofLp i) ^ 2 := by
      trans (∑ u ∈ s, ∑ i : Fin d, ((y u).ofLp i) ^ 2)
      · refine Finset.sum_congr rfl fun u _ => EuclideanSpace.real_norm_sq_eq (y u)
      · exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => ?_
  have hid := finset_pair_sub_sq_real s (fun u => (y u).ofLp i)
  have hsq : 0 ≤ 2 * (∑ u ∈ s, (y u).ofLp i) ^ 2 := by positivity
  linarith

/-- Pairwise `λ`-separation lower bound `|s| (|s| - 1) λ² ≤ ∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖²`. -/
private theorem finset_pair_sub_sq_ge {α : Type*} [DecidableEq α] {d : Nat}
    (s : Finset α) (y : α → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hlam : 0 ≤ lam)
    (hsep : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → lam ≤ ‖y u - y w‖) :
    (s.card : ℝ) * ((s.card : ℝ) - 1) * lam ^ 2 ≤
      ∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by simp [ha]
    rw [hcard, Finset.sum_insert ha]
    have hrow :
        (s.card : ℝ) * lam ^ 2 ≤ ∑ w ∈ insert a s, ‖y a - y w‖ ^ 2 := by
      rw [Finset.sum_insert ha]
      have h0 : 0 ≤ ‖y a - y a‖ ^ 2 := sq_nonneg _
      have h1 : (s.card : ℝ) * lam ^ 2 ≤ ∑ w ∈ s, ‖y a - y w‖ ^ 2 := by
        have hle : ∀ w ∈ s, lam ^ 2 ≤ ‖y a - y w‖ ^ 2 := fun w hw => by
          have hne : a ≠ w := fun h => ha (h ▸ hw)
          exact pow_le_pow_left₀ hlam
            (hsep a (Finset.mem_insert_self a s) w (Finset.mem_insert_of_mem hw) hne) 2
        simpa using Finset.sum_le_sum hle
      linarith
    have htail :
        (s.card : ℝ) * lam ^ 2 + ∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖ ^ 2 ≤
          ∑ u ∈ s, ∑ w ∈ insert a s, ‖y u - y w‖ ^ 2 := by
      have hsplit :
          ∑ u ∈ s, ∑ w ∈ insert a s, ‖y u - y w‖ ^ 2 =
            (∑ u ∈ s, ‖y u - y a‖ ^ 2) + ∑ u ∈ s, ∑ w ∈ s, ‖y u - y w‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_insert ha
      rw [hsplit]
      have h1 : (s.card : ℝ) * lam ^ 2 ≤ ∑ u ∈ s, ‖y u - y a‖ ^ 2 := by
        have hle : ∀ u ∈ s, lam ^ 2 ≤ ‖y u - y a‖ ^ 2 := fun u hu => by
          have hne : u ≠ a := fun h => ha (h ▸ hu)
          exact pow_le_pow_left₀ hlam
            (hsep u (Finset.mem_insert_of_mem hu) a (Finset.mem_insert_self a s) hne) 2
        simpa using Finset.sum_le_sum hle
      linarith
    have hrec := ih (fun u hu w hw hne =>
      hsep u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_of_mem hw) hne)
    have halg :
        ((s.card : ℝ) + 1) * (((s.card : ℝ) + 1) - 1) * lam ^ 2 =
          2 * ((s.card : ℝ) * lam ^ 2) + (s.card : ℝ) * ((s.card : ℝ) - 1) * lam ^ 2 := by
      ring
    linarith

/-- Pointwise finite-sum Blichfeldt parabolic density bound:
for any `λ`-separated family `y`, `∑ u ∈ s, max 0 (1 - 2 ‖y u‖² / λ²) ≤ 1`. -/
private theorem finset_blichfeldt_sum_le_one {α : Type*} [DecidableEq α] {d : Nat}
    (s : Finset α) (y : α → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hlam : 0 < lam)
    (hsep : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → lam ≤ ‖y u - y w‖) :
    ∑ u ∈ s, max (0 : ℝ) (1 - 2 * ‖y u‖ ^ 2 / lam ^ 2) ≤ 1 := by
  classical
  let s' := s.filter (fun u => (0 : ℝ) ≤ 1 - 2 * ‖y u‖ ^ 2 / lam ^ 2)
  have hsum_eq :
      (∑ u ∈ s, max (0 : ℝ) (1 - 2 * ‖y u‖ ^ 2 / lam ^ 2)) =
        ∑ u ∈ s', (1 - 2 * ‖y u‖ ^ 2 / lam ^ 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : (0 : ℝ) ≤ 1 - 2 * ‖y u‖ ^ 2 / lam ^ 2
    · simp [h]
    · simp [h, le_of_not_ge h]
  rw [hsum_eq]
  rcases Nat.eq_zero_or_pos s'.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    norm_num
  · have hm_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr hpos
    have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hsep' : ∀ u ∈ s', ∀ w ∈ s', u ≠ w → lam ≤ ‖y u - y w‖ := fun u hu w hw =>
      hsep u (Finset.mem_of_mem_filter u hu) w (Finset.mem_of_mem_filter w hw)
    have hlo := finset_pair_sub_sq_ge s' y lam hlam.le hsep'
    have hhi := finset_euclid_pair_sub_sq_le s' y
    have hcomb : (s'.card : ℝ) * ((s'.card : ℝ) - 1) * lam ^ 2 ≤
        2 * (s'.card : ℝ) * ∑ u ∈ s', ‖y u‖ ^ 2 := hlo.trans hhi
    have hdiv : (s'.card : ℝ) - 1 ≤ 2 * (∑ u ∈ s', ‖y u‖ ^ 2) / lam ^ 2 := by
      rw [le_div_iff₀ hlam2_pos]
      have hmul : (s'.card : ℝ) * (((s'.card : ℝ) - 1) * lam ^ 2) ≤
          (s'.card : ℝ) * (2 * ∑ u ∈ s', ‖y u‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul hm_pos
    have hexpand :
        (∑ u ∈ s', (1 - 2 * ‖y u‖ ^ 2 / lam ^ 2)) =
          (s'.card : ℝ) - 2 * (∑ u ∈ s', ‖y u‖ ^ 2) / lam ^ 2 := by
      rw [Finset.sum_sub_distrib]
      simp [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith

/-! ## Section 2: Upper-Triangular Blichfeldt Density Theorem -/

/-- Layer-cake beta integral evaluation:
`∫ t in 0..1, C * (1 - t)^(d / 2) = C / (d / 2 + 1)`. -/
private theorem blichfeldt_layer_integral (d : Nat) (_hd : 0 < d) (C : ℝ) :
    (∫ t in (0 : ℝ)..1, C * (1 - t) ^ ((d : ℝ) / 2)) = C / ((d : ℝ) / 2 + 1) := by
  let p : ℝ := (d : ℝ) / 2 + 1
  have hp1 : 1 ≤ p := by
    dsimp [p]
    have hnn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hp_pos : 0 < p := by linarith
  let F : ℝ → ℝ := fun t => -C * (1 - t) ^ p / p
  let f' : ℝ → ℝ := fun t => C * (1 - t) ^ ((d : ℝ) / 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' t) t := by
    intro t _
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun x : ℝ => (1 - x) ^ p) (p * (1 - t) ^ (p - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inr hp1)).comp t hsub
    have hmul := (hrpow.const_mul (-C)).div_const p
    have heq : -C * (p * (1 - t) ^ (p - 1) * -1) / p = f' t := by
      have hp_sub : p - 1 = (d : ℝ) / 2 := by dsimp [p]; ring
      rw [hp_sub]
      dsimp [f']
      field_simp [hp_pos.ne']
    simpa only [F, heq] using hmul
  have hcont : Continuous f' := by
    dsimp [f']
    exact continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp [F]
  rw [sub_self, Real.zero_rpow hp_pos.ne', sub_zero, Real.one_rpow]
  ring

/-- Blichfeldt's (1914) theorem applied to the lattice generated by the columns of an
upper-triangular real matrix `R` with positive diagonal. -/
theorem blichfeldt_upperTriangular {d : Nat} (hd : 0 < d)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular)
    (hdiag : ∀ u : Fin d, 0 < R u u) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∑ u : Fin d, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        gammaBarBlich d * (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hd])
  let E := EuclideanSpace ℝ (Fin d)
  let b₀ : Module.Basis (Fin d) ℝ E := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let D : ℝ := ∏ u : Fin d, R u u
  have hD_pos : 0 < D := Finset.prod_pos (fun u _ => hdiag u)
  have hR_det : R.det = D := Matrix.det_of_isUpperTriangular hupper
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (hR_det ▸ hD_pos.ne')
  let T : E →ₗ[ℝ] E := Matrix.toLin b₀ b₀ R
  let Tinv : E →ₗ[ℝ] E := Matrix.toLin b₀ b₀ R⁻¹
  have hTTinv : T.comp Tinv = LinearMap.id := by
    rw [← Matrix.toLin_mul b₀ b₀ b₀, Matrix.mul_nonsing_inv R hR_unit, Matrix.toLin_one]
  have hTinvT : Tinv.comp T = LinearMap.id := by
    rw [← Matrix.toLin_mul b₀ b₀ b₀, Matrix.nonsing_inv_mul R hR_unit, Matrix.toLin_one]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap T Tinv hTTinv hTinvT
  let b : Module.Basis (Fin d) ℝ E := b₀.map e
  have hdet_b : b₀.det b = D := by
    have h1 : b₀.det (b₀.map e) = LinearMap.det (e : E →ₗ[ℝ] E) := by
      rw [Module.Basis.det_apply]
      change (b₀.toMatrix (b₀.map e)).det = LinearMap.det (e : E →ₗ[ℝ] E)
      rw [← LinearMap.det_toMatrix b₀ (e : E →ₗ[ℝ] E)]
      congr 1; ext i j; simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    change b₀.det (b₀.map e) = D
    rw [h1]; change LinearMap.det T = D; rw [LinearMap.det_toLin, hR_det]
  have hvol_b₀ : volume (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [MeasureTheory.measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).volume_parallelepiped
  have hvol_F : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal D := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hvol_b₀, mul_one, hdet_b, abs_of_pos hD_pos]
  -- Step A: Extract shortest nonzero lattice vector `v₀ ∈ L \ {0}` via `ZSpan.setFinite_inter`.
  let Lsub := Submodule.span ℤ (Set.range b)
  let L := Lsub.toAddSubgroup
  let i0 : Fin d := ⟨0, hd⟩
  have hb0_ne : b i0 ≠ 0 := b.ne_zero i0
  have hb0_mem : b i0 ∈ (Lsub : Set E) := Submodule.subset_span ⟨i0, rfl⟩
  let A : Set E := (Metric.closedBall (0 : E) ‖b i0‖ ∩ (Lsub : Set E)) \ {0}
  have hA_fin : A.Finite :=
    (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖b i0‖))).sdiff
  have hb0_in_A : b i0 ∈ hA_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨by simp [Metric.mem_closedBall, dist_zero_right], hb0_mem⟩, hb0_ne⟩
  obtain ⟨v₀, hv₀_in, hv₀_min⟩ :=
    Finset.exists_min_image hA_fin.toFinset (fun v : E => ‖v‖) ⟨b i0, hb0_in_A⟩
  have hv₀_A : v₀ ∈ A := (Set.Finite.mem_toFinset hA_fin).mp hv₀_in
  have hv₀_L : v₀ ∈ Lsub := hv₀_A.1.2
  have hv₀_ne : v₀ ≠ 0 := hv₀_A.2
  let lam : ℝ := ‖v₀‖
  have hlam_pos : 0 < lam := norm_pos_iff.mpr hv₀_ne
  have hlam_le_b0 : lam ≤ ‖b i0‖ := hv₀_min (b i0) hb0_in_A
  have hlam_min : ∀ w : E, w ∈ Lsub → w ≠ 0 → lam ≤ ‖w‖ := by
    intro w hwL hw_ne
    by_cases hw_ball : ‖w‖ ≤ ‖b i0‖
    · apply hv₀_min w
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball, hwL⟩, hw_ne⟩
    · exact hlam_le_b0.trans (le_of_not_ge hw_ball)
  have hsep_L : ∀ u w : L, u ≠ w → lam ≤ ‖(u : E) - (w : E)‖ := by
    intro u w huw
    apply hlam_min ((u : E) - (w : E)) (Lsub.sub_mem u.2 w.2)
    intro h0
    apply huw
    exact Subtype.ext (sub_eq_zero.mp h0)
  -- Step B: Pointwise `tsum` bound `∑' u : L, ENNReal.ofReal (fPos (u +ᵥ x)) ≤ 1`.
  let fPos : E → ℝ := fun y => max 0 (1 - 2 * ‖y‖ ^ 2 / lam ^ 2)
  let g : E → ENNReal := fun y => ENNReal.ofReal (fPos y)
  have htsum_le_one : ∀ x : E, (∑' u : L, g (u +ᵥ x)) ≤ 1 := by
    intro x
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    have hvadd : ∀ u : L, g (u +ᵥ x) = ENNReal.ofReal (fPos ((u : E) + x)) := fun _ => rfl
    simp_rw [hvadd]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _)]
    have hsum_real : ∑ u ∈ S, fPos ((u : E) + x) ≤ 1 := by
      refine finset_blichfeldt_sum_le_one S (fun u : L => (u : E) + x) lam hlam_pos ?_
      intro u _ w _ huw
      have hdiff : ((u : E) + x) - ((w : E) + x) = (u : E) - (w : E) := by abel
      rw [hdiff]
      exact hsep_L u w huw
    exact (ENNReal.ofReal_le_ofReal hsum_real).trans_eq ENNReal.ofReal_one
  -- Step C: Fundamental domain tiling `∫⁻ y, g y ∂volume ≤ ENNReal.ofReal D`.
  have hfPos_cont : Continuous fPos :=
    continuous_const.max (continuous_const.sub
      ((continuous_const.mul (continuous_norm.pow 2)).div_const (lam ^ 2)))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hfPos_cont.measurable
  have hfund := ZSpan.isAddFundamentalDomain' b (volume : Measure E)
  have : Countable L := by
    change Countable Lsub
    infer_instance
  have : VAddInvariantMeasure L E volume :=
    inferInstanceAs <| VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup E volume
  have htiling : (∫⁻ y : E, g y ∂volume) ≤ ENNReal.ofReal D := by
    rw [hfund.lintegral_eq_tsum'' g]
    have hswap :
        (∑' u : L, ∫⁻ x in ZSpan.fundamentalDomain b, g (u +ᵥ x) ∂volume) =
          ∫⁻ x in ZSpan.fundamentalDomain b, (∑' u : L, g (u +ᵥ x)) ∂volume := by
      symm
      refine MeasureTheory.lintegral_tsum fun u => ?_
      exact (hg_meas.comp (measurable_const_add (u : E))).aemeasurable
    rw [hswap]
    calc
      (∫⁻ x in ZSpan.fundamentalDomain b, (∑' u : L, g (u +ᵥ x)) ∂volume)
          ≤ ∫⁻ _ in ZSpan.fundamentalDomain b, (1 : ENNReal) ∂volume :=
            MeasureTheory.lintegral_mono htsum_le_one
      _ = volume (ZSpan.fundamentalDomain b) := by simp
      _ = ENNReal.ofReal D := hvol_F
  -- Step D: Layer-cake evaluation of `∫⁻ y, ENNReal.ofReal (fPos y) ∂volume`.
  let ballFac : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hballFac_pos : 0 < ballFac := by
    dsimp [ballFac]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
      (Real.Gamma_pos_of_pos (by positivity))
  let C : ℝ := (lam / Real.sqrt 2) ^ d * ballFac
  have hC_pos : 0 < C := mul_pos (pow_pos (div_pos hlam_pos (Real.sqrt_pos.mpr (by norm_num))) d) hballFac_pos
  have hlayer :
      (∫⁻ y : E, g y ∂volume) = ENNReal.ofReal (C / ((d : ℝ) / 2 + 1)) := by
    dsimp [g]
    have hfPos_nn : 0 ≤ᵐ[volume] fPos := Filter.Eventually.of_forall fun _ => le_max_left _ _
    rw [MeasureTheory.lintegral_eq_lintegral_meas_le volume hfPos_nn hfPos_cont.aemeasurable]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        by_cases h1 : t ≤ 1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, MeasureTheory.lintegral_union measurableSet_Ioi hdisj]
    have htail_zero :
        (∫⁻ t in Set.Ioi (1 : ℝ), volume {y : E | t ≤ fPos y} ∂volume) = 0 := by
      have hcongr :
          (∫⁻ t in Set.Ioi (1 : ℝ), volume {y : E | t ≤ fPos y} ∂volume) =
            ∫⁻ _ in Set.Ioi (1 : ℝ), (0 : ENNReal) ∂volume := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht1 : 1 < t := ht
        have hempty : {y : E | t ≤ fPos y} = ∅ := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, fPos]
          have hnn : 0 ≤ 2 * ‖y‖ ^ 2 / lam ^ 2 := by positivity
          exact max_lt (by linarith) (by linarith)
        simp [hempty]
      rw [hcongr]
      simp
    rw [htail_zero, add_zero]
    have hhead :
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, volume {y : E | t ≤ fPos y} ∂volume) =
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (C * (1 - t) ^ ((d : ℝ) / 2)) ∂volume := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rcases ht with ⟨ht0, ht1⟩
      let rt : ℝ := (lam / Real.sqrt 2) * Real.sqrt (1 - t)
      have hrt_nn : 0 ≤ rt :=
        mul_nonneg (div_nonneg hlam_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hset_eq : {y : E | t ≤ fPos y} = Metric.closedBall (0 : E) rt := by
        ext y
        simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, fPos]
        have hnot0 : ¬ (t ≤ 0) := not_le.mpr ht0
        have hmax_iff : t ≤ max 0 (1 - 2 * ‖y‖ ^ 2 / lam ^ 2) ↔ t ≤ 1 - 2 * ‖y‖ ^ 2 / lam ^ 2 := by
          rw [le_max_iff]
          simp [hnot0]
        rw [hmax_iff]
        have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
        have hrt_sq : rt ^ 2 = lam ^ 2 * (1 - t) / 2 := by
          dsimp [rt]
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (by linarith : 0 ≤ 1 - t)]
          ring
        constructor
        · intro hle
          have hsq : ‖y‖ ^ 2 ≤ rt ^ 2 := by
            rw [hrt_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            have h1 : 2 * ‖y‖ ^ 2 / lam ^ 2 ≤ 1 - t := by linarith
            have h2 := (div_le_iff₀ hlam2_pos).mp h1
            linarith
          nlinarith [norm_nonneg y, hrt_nn]
        · intro hle
          have hsq : ‖y‖ ^ 2 ≤ rt ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hle 2
          rw [hrt_sq] at hsq
          have h1 : 2 * ‖y‖ ^ 2 ≤ lam ^ 2 * (1 - t) := by linarith
          have h2 : 2 * ‖y‖ ^ 2 / lam ^ 2 ≤ 1 - t :=
            (div_le_iff₀ hlam2_pos).mpr (by linarith)
          linarith
      rw [hset_eq, EuclideanSpace.volume_closedBall (Fin d) (0 : E) rt, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hrt_nn, ← ENNReal.ofReal_mul (pow_nonneg hrt_nn d)]
      congr 1
      have hsqrt_pow : (Real.sqrt (1 - t)) ^ d = (1 - t) ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - t)]
        congr 1; ring
      dsimp [rt, C, ballFac]
      rw [mul_pow, hsqrt_pow]
      ring
    rw [hhead]
    let hfun : ℝ → ℝ := fun t => C * (1 - t) ^ ((d : ℝ) / 2)
    have hh_cont : Continuous hfun :=
      continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
        (continuous_const.sub continuous_id))
    have hh_int : Integrable hfun (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hh_cont.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
    have hh_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] hfun := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      dsimp [hfun]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith [ht.2]) _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int hh_ae_nn,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      blichfeldt_layer_integral d hd C]
  -- Combine `hlayer` with `htiling` to deduce `lam ^ 2 ≤ gammaBarBlich d * (D^2)^(1/d)`.
  rw [hlayer] at htiling
  have hreal_le : C / ((d : ℝ) / 2 + 1) ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp htiling
  have hg1_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hg2_eq : Real.Gamma ((d : ℝ) / 2 + 2) = ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hshift : (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 := by ring
    rw [hshift, Real.Gamma_add_one (by positivity)]
  have hg2_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 2) := by rw [hg2_eq]; positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hspi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hC_div :
      C / ((d : ℝ) / 2 + 1) =
        lam ^ d * Real.sqrt Real.pi ^ d /
          (Real.sqrt 2 ^ d * Real.Gamma ((d : ℝ) / 2 + 2)) := by
    dsimp [C, ballFac]
    rw [div_pow, hg2_eq]
    have h1 : Real.sqrt 2 ^ d ≠ 0 := pow_ne_zero d hs2_pos.ne'
    have h2 : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := hg1_pos.ne'
    have h3 : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [hC_div] at hreal_le
  have hden_pos : 0 < Real.sqrt 2 ^ d * Real.Gamma ((d : ℝ) / 2 + 2) :=
    mul_pos (pow_pos hs2_pos d) hg2_pos
  have hmul1 :
      lam ^ d * Real.sqrt Real.pi ^ d ≤
        D * (Real.sqrt 2 ^ d * Real.Gamma ((d : ℝ) / 2 + 2)) :=
    (div_le_iff₀ hden_pos).mp hreal_le
  have hsq_both := pow_le_pow_left₀ (by positivity) hmul1 2
  have hlhs_sq :
      (lam ^ d * Real.sqrt Real.pi ^ d) ^ 2 = (lam ^ 2) ^ d * Real.pi ^ d := by
    have h1 : (lam ^ d) ^ 2 = (lam ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
    have h2 : (Real.sqrt Real.pi ^ d) ^ 2 = Real.pi ^ d := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hpi_pos.le]
    rw [mul_pow, h1, h2]
  have hrhs_sq :
      (D * (Real.sqrt 2 ^ d * Real.Gamma ((d : ℝ) / 2 + 2))) ^ 2 =
        (gammaBarBlich d * (D ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d * Real.pi ^ d := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have hG_pow :
        ((Real.Gamma ((d : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (d : ℝ))) ^ d =
          (Real.Gamma ((d : ℝ) / 2 + 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg2_pos.le]
      have hexp : ((2 : ℝ) / (d : ℝ)) * (d : ℝ) = 2 := by field_simp [hdR]
      rw [hexp]; norm_cast
    have hD_pow :
        ((D ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d = D ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg D)]
      have hexp : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := by field_simp [hdR]
      rw [hexp, Real.rpow_one]
    have hs2_sq : (Real.sqrt 2 ^ d) ^ 2 = (2 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hL :
        (D * (Real.sqrt 2 ^ d * Real.Gamma ((d : ℝ) / 2 + 2))) ^ 2 =
          D ^ 2 * ((2 : ℝ) ^ d * Real.Gamma ((d : ℝ) / 2 + 2) ^ 2) := by
      rw [mul_pow, mul_pow, hs2_sq]
    have hR :
        (gammaBarBlich d * (D ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d * Real.pi ^ d =
          (2 : ℝ) ^ d * Real.Gamma ((d : ℝ) / 2 + 2) ^ 2 * D ^ 2 := by
      unfold gammaBarBlich
      rw [mul_pow, mul_pow, div_pow, hG_pow, hD_pow]
      have hpi_d_ne : Real.pi ^ d ≠ 0 := pow_ne_zero d hpi_pos.ne'
      field_simp [hpi_d_ne]
    rw [hL, hR]
    ring
  rw [hlhs_sq, hrhs_sq] at hsq_both
  have hpow_d :
      (lam ^ 2) ^ d ≤ (gammaBarBlich d * (D ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
    le_of_mul_le_mul_right hsq_both (pow_pos hpi_pos d)
  have hlam2_le :
      lam ^ 2 ≤ gammaBarBlich d * (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hD2 : (∏ u : Fin d, R u u ^ 2) = D ^ 2 :=
      Finset.prod_pow Finset.univ 2 (fun u => R u u)
    rw [hD2]
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd)
      (mul_nonneg (gammaBarBlich_nonneg hd) (Real.rpow_nonneg (sq_nonneg D) _)) hpow_d
  -- Recover integer coordinate vector `z : Fin d → ℤ` of `v₀ ∈ Lsub`.
  have hrepr : ∀ t : Fin d, ∃ m : ℤ, (m : ℝ) = b.repr v₀ t := fun t =>
    (b.mem_span_iff_repr_mem ℤ v₀).mp hv₀_L t
  let z : Fin d → ℤ := fun t => (hrepr t).choose
  have hz_eq : ∀ t : Fin d, (z t : ℝ) = b.repr v₀ t := fun t => (hrepr t).choose_spec
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hv₀_ne
    rw [← b.sum_repr v₀]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← hz_eq t, hz0]; simp
  have hb_coord : ∀ t u : Fin d, (b t).ofLp u = R u t := by
    intro t u
    have hbt : b t = Matrix.toLin b₀ b₀ R (b₀ t) := rfl
    rw [hbt, Matrix.toLin_self]
    have hsum : (∑ i : Fin d, R i t • b₀ i).ofLp u = ∑ i : Fin d, R i t * (b₀ i).ofLp u := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    have hbasis : ∀ i : Fin d, (b₀ i).ofLp u = if i = u then 1 else 0 := by
      intro i
      change (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp u = _
      rw [EuclideanSpace.basisFun_apply]
      change (WithLp.toLp 2 (Pi.single (M := fun _ : Fin d => ℝ) i (1 : ℝ))).ofLp u = _
      rw [WithLp.ofLp_toLp, Pi.single_apply]
      by_cases hiu : u = i
      · subst hiu; simp
      · simp [hiu, Ne.symm hiu]
    simp [hbasis]
  have hv₀_coord : ∀ u : Fin d, v₀.ofLp u = ∑ t ∈ Finset.Ici u, R u t * (z t : ℝ) := by
    intro u
    have hv_sum : v₀ = ∑ t : Fin d, (z t : ℝ) • b t := by
      conv_lhs => rw [← b.sum_repr v₀]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hz_eq t]
    have h1 : v₀.ofLp u = ∑ t : Fin d, R u t * (z t : ℝ) := by
      rw [hv_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hb_coord, mul_comm]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have hlt : t < u := lt_of_not_ge (by simpa [Finset.mem_Ici] using ht)
    rw [hupper hlt, zero_mul]
  have hnorm_sq : ∑ u : Fin d, (v₀.ofLp u) ^ 2 = lam ^ 2 := by
    dsimp [lam]
    exact (EuclideanSpace.real_norm_sq_eq v₀).symm
  refine ⟨z, hz_ne, ?_⟩
  simpa only [← hv₀_coord, hnorm_sq] using hlam2_le

/-- Hybrid Minkowski–Blichfeldt upper-triangular short-vector existence: achieves
`min (gammaBar d) (gammaBarBlich d)` (exact `1` at `d = 1`, Blichfeldt for `d ≥ 2`). -/
theorem min_blichfeldt_minkowski_upperTriangular {d : Nat} (hd : 0 < d)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular)
    (hdiag : ∀ u : Fin d, 0 < R u u) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∑ u : Fin d, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        min (gammaBar d) (gammaBarBlich d) * (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases hle : gammaBar d ≤ gammaBarBlich d
  · rw [min_eq_left hle]
    exact minkowski_upperTriangular hd R hupper hdiag
  · rw [min_eq_right (le_of_not_ge hle)]
    exact blichfeldt_upperTriangular hd R hupper hdiag

/-! ## Section 3: Fine `10⁻⁵`-Precision Blichfeldt Table (`1 ≤ d ≤ 36`) -/

/-- Fine `10⁻⁵`-precision rational upper bounds for `min (gammaBar d) (gammaBarBlich d)` (`1 ≤ d ≤ 36`). -/
def gammaBarRatBlich : Nat → Rat
  | 1 => 100000 / 100000
  | 2 => 127324 / 100000
  | 3 => 141775 / 100000
  | 4 => 155940 / 100000
  | 5 => 169879 / 100000
  | 6 => 183633 / 100000
  | 7 => 197235 / 100000
  | 8 => 210706 / 100000
  | 9 => 224065 / 100000
  | 10 => 237327 / 100000
  | 11 => 250504 / 100000
  | 12 => 263604 / 100000
  | 13 => 276637 / 100000
  | 14 => 289609 / 100000
  | 15 => 302526 / 100000
  | 16 => 315392 / 100000
  | 17 => 328213 / 100000
  | 18 => 340991 / 100000
  | 19 => 353731 / 100000
  | 20 => 366434 / 100000
  | 21 => 379105 / 100000
  | 22 => 391744 / 100000
  | 23 => 404354 / 100000
  | 24 => 416937 / 100000
  | 25 => 429495 / 100000
  | 26 => 442029 / 100000
  | 27 => 454540 / 100000
  | 28 => 467030 / 100000
  | 29 => 479500 / 100000
  | 30 => 491951 / 100000
  | 31 => 504384 / 100000
  | 32 => 516800 / 100000
  | 33 => 529199 / 100000
  | 34 => 541583 / 100000
  | 35 => 553953 / 100000
  | 36 => 566308 / 100000
  | 37 => 578649 / 100000
  | 38 => 590978 / 100000
  | 39 => 603294 / 100000
  | 40 => 615599 / 100000
  | 41 => 627892 / 100000
  | 42 => 640174 / 100000
  | 43 => 652445 / 100000
  | 44 => 664707 / 100000
  | 45 => 676959 / 100000
  | 46 => 689201 / 100000
  | 47 => 701434 / 100000
  | 48 => 713659 / 100000
  | 49 => 725875 / 100000
  | _ => 10

theorem gammaBarRatBlich_ge_one (d : Nat) (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    (1 : Rat) ≤ gammaBarRatBlich d := by
  interval_cases d <;> norm_num [gammaBarRatBlich]

theorem gammaBarRatBlich_pos (d : Nat) (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    (0 : Rat) < gammaBarRatBlich d :=
  lt_of_lt_of_le (by norm_num) (gammaBarRatBlich_ge_one d h1 h49)

theorem gammaBarRatBlich_pos_real (d : Nat) (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    (0 : ℝ) < (gammaBarRatBlich d : ℝ) := by
  exact_mod_cast gammaBarRatBlich_pos d h1 h49

theorem gammaBarRatBlich_ge_one_real (d : Nat) (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    (1 : ℝ) ≤ (gammaBarRatBlich d : ℝ) := by
  exact_mod_cast gammaBarRatBlich_ge_one d h1 h49

private theorem gammaBarRatBlich_step (d : Nat) (h1 : 1 ≤ d) (h48 : d < 49) :
    gammaBarRatBlich d ≤ gammaBarRatBlich (d + 1) := by
  interval_cases d <;> norm_num [gammaBarRatBlich]

theorem gammaBarRatBlich_mono {d₁ d₂ : Nat} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) (h49 : d₂ ≤ 49) :
    gammaBarRatBlich d₁ ≤ gammaBarRatBlich d₂ := by
  induction d₂ with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (gammaBarRatBlich_step d (by omega) (by omega))

private theorem pi_gt_blich : ((15707963 : Rat) / 5000000 : ℝ) < Real.pi := by
  have hpi := Real.pi_gt_d20
  push_cast
  linarith

private theorem gammaBarBlich_le_of_even (k num : Nat) (hk : 1 ≤ k)
    (h : 2 ^ k * (k + 1).factorial * 500000000000 ^ k ≤ (num * 15707963) ^ k) :
    gammaBarBlich (2 * k) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) hr
  have hpow : (gammaBarBlich (2 * k)) ^ k = (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / Real.pi ^ k := by
    unfold gammaBarBlich
    have harg : ((2 * k : Nat) : ℝ) / 2 + 2 = ((k + 1 : Nat) : ℝ) + 1 := by push_cast; ring
    have hexp : (2 : ℝ) / ((2 * k : Nat) : ℝ) = ((k : ℝ)⁻¹) := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hkR]
    rw [harg, hexp, Real.Gamma_nat_eq_factorial, mul_pow,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega), div_pow, div_mul_eq_mul_div]
  rw [hpow, div_le_iff₀ (pow_pos hpi k), ← mul_pow]
  have hcast :
      ((2 ^ k * (k + 1).factorial * 500000000000 ^ k : Nat) : ℝ) ≤
        (((num * 15707963) ^ k : Nat) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  have hpi_le :
      (((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ≤
        (((num : Rat) / 100000 : Rat) : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_left (by simpa using pi_gt_blich.le) hr
  have hfrac :
      ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k =
        ((num : ℝ) * 15707963) ^ k / (500000000000 : ℝ) ^ k := by
    rw [← div_pow]; congr 1; push_cast; ring
  have hstep :
      (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) ≤
        ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k := by
    rw [hfrac, le_div_iff₀ (by positivity)]
    exact hcast
  exact hstep.trans (pow_le_pow_left₀ (by positivity) hpi_le k)

private theorem gammaBarBlich_le_of_odd (k num : Nat)
    (h : ((2 * k + 3)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) ≤
      8 * num ^ (2 * k + 1) * 15707963 ^ (2 * k)) :
    gammaBarBlich (2 * k + 1) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hd_pos : 0 < 2 * k + 1 := by omega
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd_pos) hr
  have hpow :
      (gammaBarBlich (2 * k + 1)) ^ (2 * k + 1) =
        (((2 * k + 3)‼ : ℝ) ^ 2) / (8 * Real.pi ^ (2 * k)) := by
    unfold gammaBarBlich
    have harg : ((2 * k + 1 : Nat) : ℝ) / 2 + 2 = ((k + 1 : Nat) : ℝ) + 1 + 1 / 2 := by
      push_cast; ring
    have hg_nn : 0 ≤ Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hpow_g :
        ((Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2)) ^
            ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ))) ^ (2 * k + 1) =
          (Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg_nn]
      have hdR : ((2 * k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ)) * ((2 * k + 1 : Nat) : ℝ) = 2 := by
        field_simp [hdR]
      rw [hexp]; norm_cast
    have hdf_idx : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [harg, mul_pow, hpow_g, Real.Gamma_nat_add_one_add_half (k + 1), hdf_idx,
      div_pow, div_pow, mul_pow, Real.sq_sqrt hpi.le]
    have h2sq : ((2 : ℝ) ^ (k + 1 + 1)) ^ 2 = (2 : ℝ) ^ (2 * k + 1) * 8 := by
      rw [← pow_mul]
      have hexp : (k + 1 + 1) * 2 = (2 * k + 1) + 3 := by omega
      rw [hexp, pow_add]
      norm_num
    have hpisplit : Real.pi ^ (2 * k + 1) = Real.pi ^ (2 * k) * Real.pi := by rw [pow_succ]
    rw [h2sq, hpisplit]
    have h2ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    have hpine : Real.pi ≠ 0 := hpi.ne'
    have hpipne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ hpine
    field_simp [h2ne, hpine, hpipne]
  rw [hpow, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi ^ (2 * k))]
  have hcast :
      ((((2 * k + 3)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) : Nat) : ℝ) ≤
        ((8 * num ^ (2 * k + 1) * 15707963 ^ (2 * k) : Nat) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  have hstep :
      (((2 * k + 3)‼ : ℝ) ^ 2) ≤
        (((num : Rat) / 100000 : Rat) : ℝ) ^ (2 * k + 1) *
          (8 * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k)) := by
    push_cast
    rw [div_pow, div_pow]
    have hden_pos : (0 : ℝ) < (100000 : ℝ) ^ (2 * k + 1) * (5000000 : ℝ) ^ (2 * k) := by positivity
    have hrhs_eq :
        ((num : ℝ) ^ (2 * k + 1) / (100000 : ℝ) ^ (2 * k + 1)) *
            (8 * ((15707963 : ℝ) ^ (2 * k) / (5000000 : ℝ) ^ (2 * k))) =
          (8 * (num : ℝ) ^ (2 * k + 1) * (15707963 : ℝ) ^ (2 * k)) /
            ((100000 : ℝ) ^ (2 * k + 1) * (5000000 : ℝ) ^ (2 * k)) := by
      ring
    rw [hrhs_eq, le_div_iff₀ hden_pos]
    linarith
  have hpi_pow :
      8 * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k) ≤ 8 * Real.pi ^ (2 * k) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by simpa using pi_gt_blich.le) (2 * k))
      (by norm_num)
  exact hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (pow_nonneg hr _))

/-- Exact verification that `min (gammaBar d) (gammaBarBlich d) ≤ (gammaBarRatBlich d : ℝ)` for `1 ≤ d ≤ 45`. -/
theorem min_gammaBar_blich_le_rat (d : Nat) (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    min (gammaBar d) (gammaBarBlich d) ≤ (gammaBarRatBlich d : ℝ) := by
  interval_cases d
  · have h1 : gammaBar 1 ≤ (((100000 : Rat) / 100000 : Rat) : ℝ) := by
      simpa [gammaBarRatFine] using gammaBar_le_ratFine 1 le_rfl (by omega)
    exact (min_le_left _ _).trans (by simpa [gammaBarRatBlich] using h1)
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 1 127324 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 1 141775 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 2 155940 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 2 169879 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 3 183633 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 3 197235 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 4 210706 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 4 224065 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 5 237327 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 5 250504 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 6 263604 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 6 276637 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 7 289609 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 7 302526 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 8 315392 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 8 328213 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 9 340991 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 9 353731 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 10 366434 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 10 379105 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 11 391744 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 11 404354 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 12 416937 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 12 429495 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 13 442029 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 13 454540 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 14 467030 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 14 479500 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 15 491951 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 15 504384 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 16 516800 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 16 529199 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 17 541583 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 17 553953 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 18 566308 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 18 578649 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 19 590978 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 19 603294 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 20 615599 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 20 627892 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 21 640174 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 21 652445 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 22 664707 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 22 676959 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 23 689201 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 23 701434 (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_even 24 713659 (by omega) (by decide))
  · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich] using gammaBarBlich_le_of_odd 24 725875 (by decide))

/-! ## Section 4: Projected Block Bridge & `bkzRunRel_hermiteShortVector_blich` -/

/-- Projected-block short-vector existence using `min (gammaBar s) (gammaBarBlich s)`. -/
theorem exists_short_block_vector_blich_real {n m : Nat} (b : Hex.Matrix Int n m)
    (hind : b.independent) (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n) :
    ∃ z : Fin (stop - start) → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b start stop hstop z : ℝ)) ^ (stop - start) ≤
        (min (gammaBar (stop - start)) (gammaBarBlich (stop - start))) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  let s : Nat := stop - start
  have hs_pos : 0 < s := by omega
  have hadd : start + s = stop := by omega
  let σ : Fin s → ℝ := fun u =>
    Real.sqrt ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)
  have hσ_pos : ∀ u : Fin s, 0 < σ u := fun u => by
    apply Real.sqrt_pos.mpr
    exact_mod_cast basis_normSq_pos b hind (start + u.val) (by omega)
  have hσ_sq : ∀ u : Fin s, (σ u) ^ 2 =
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ) := fun u => by
    apply Real.sq_sqrt
    exact_mod_cast (basis_normSq_pos b hind (start + u.val) (by omega)).le
  let R : _root_.Matrix (Fin s) (Fin s) ℝ := fun u t =>
    if u ≤ t then
      σ u * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
        ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)
    else 0
  have hupper : R.IsUpperTriangular := by
    intro u t htu
    have hnot : ¬ (u ≤ t) := not_le.mpr htu
    simp [R, hnot]
  have hdiag : ∀ u : Fin s, 0 < R u u := by
    intro u
    have hμ := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ, hσ_pos u]
  obtain ⟨z, hz_ne, hz_bound⟩ := min_blichfeldt_minkowski_upperTriangular hs_pos R hupper hdiag
  have hlhs_eq :
      ∑ u : Fin s, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 =
        (projBlockNormSq b start stop hstop z : ℝ) := by
    unfold projBlockNormSq; push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    have hu_not_mem : u ∉ Finset.Ioi u := by simp
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    have hinner :
        ∑ t ∈ Finset.Ici u, R u t * (z t : ℝ) =
          σ u * ((z u : ℝ) +
            ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) := by
      rw [hsplit, Finset.sum_insert hu_not_mem]
      have hdiag_term : R u u * (z u : ℝ) = σ u * (z u : ℝ) := by simp [R, hμ_diag]
      have htail :
          ∑ t ∈ Finset.Ioi u, R u t * (z t : ℝ) =
            σ u * ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hut : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp [R, hut, mul_assoc]
      rw [hdiag_term, htail, mul_add]
    rw [hinner, mul_pow, hσ_sq u, mul_comm]
  have hprod_eq :
      (∏ u : Fin s, R u u ^ 2) =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hprod_rat := prod_basis_normSq_block b hind start s (by omega)
    have hstop_eq := Hex.GramSchmidt.Int.gramDet_subst_val b (start + s) stop (by omega) hstop hadd
    rw [hstop_eq] at hprod_rat
    have hprod_real :
        (∏ u : Fin s,
            ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hprod_rat
      simpa using hcast
    rw [← hprod_real]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ_diag, hσ_sq u]
  have hlhs_nn : 0 ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← hlhs_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hratio_nn :
      0 ≤ (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by positivity
  rw [hlhs_eq, hprod_eq] at hz_bound
  have hpow_le := pow_le_pow_left₀ hlhs_nn hz_bound s
  have hratio_pow :
      (((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hexp : ((1 : ℝ) / (s : ℝ)) * (s : ℝ) = 1 := by field_simp [hsR]
    rw [hexp, Real.rpow_one]
  rw [mul_pow, hratio_pow] at hpow_le
  exact ⟨z, hz_ne, hpow_le⟩

theorem exists_short_block_vector_blich {n m : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int n m) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hg : min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) ≤ (gRat (stop - start) : ℝ)) :
    ∃ z : Fin (stop - start) → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b start stop hstop z : ℝ)) ^ (stop - start) ≤
        ((gRat (stop - start) : ℝ)) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  obtain ⟨z, hz_ne, hz_real⟩ := exists_short_block_vector_blich_real b hind start stop hstart hstop
  have hmin_nn : 0 ≤ min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) :=
    le_min (gammaBar_nonneg (by omega)) (gammaBarBlich_nonneg (by omega))
  have hpow_le := pow_le_pow_left₀ hmin_nn hg (stop - start)
  have hratio_nn :
      0 ≤ (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by positivity
  exact ⟨z, hz_ne, hz_real.trans (mul_le_mul_of_nonneg_right hpow_le hratio_nn)⟩

private theorem blockClearedNorm_optimal_projected_pow_le_blich {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) ≤ (gRat (stop - start) : ℝ))
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gRat (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ :=
    exists_short_block_vector_blich gRat b hind start stop hstart hstop hg
  have hopt_rat :
      ((blockClearedNorm sState start stop hstop z : Int) : Rat) ≤
        ((blockClearedNorm sState start stop hstop zM : Int) : Rat) := by
    exact_mod_cast hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_rat : projBlockNormSq b start stop hstop z ≤ projBlockNormSq b start stop hstop zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_real : (projBlockNormSq b start stop hstop z : ℝ) ≤
      (projBlockNormSq b start stop hstop zM : ℝ) := by exact_mod_cast hproj_rat
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
    exact_mod_cast projectedNormSq_nonneg b start stop z
  have hpow := (pow_le_pow_left₀ hproj_nn hproj_real (stop - start)).trans hzM_bound
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
  have hmul := mul_le_mul_of_nonneg_right hpow hd_pos.le
  have hrhs :
      (gRat (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gRat (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

private theorem no_improve_gramDet_pow_le_blich {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) ≤ (gRat (stop - start) : ℝ))
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gRat (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hproj := blockClearedNorm_optimal_projected_pow_le_blich gRat b hind start stop hstart hstop hg
    (blockUnit0 start stop) hopt0
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop,
    projBlockNormSq_unit0 b start stop hstart hstop] at hproj
  have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind start (by omega)
  have hnorm_real :
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
    simpa using hcast
  rw [hnorm_real] at hproj
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hmul := mul_le_mul_of_nonneg_right hproj (pow_nonneg hd_pos.le (s - 1))
  have hlhs :
      ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s := by
    have hd_pow :
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [div_pow, mul_assoc, hd_pow]
    field_simp [pow_ne_zero s hd_pos.ne']
  calc
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s
        = ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hlhs.symm
    _ ≤ (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

private theorem bkzStepRel_gramDet_pow_le_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : min (gammaBar (blockLen k β (start + 1))) (gammaBarBlich (blockLen k β (start + 1))) ≤
      (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (gRat s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  intro stop s
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_eq : stop - start = s := rfl
  have hg' : min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) ≤
      (gRat (stop - start) : ℝ) := by rwa [hs_eq]
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b start stop z
    have hins_ind : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_optimal_projected_pow_le_blich gRat b hind start stop hstart_lt
      hstop_le hg' z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gRat b start stop hstart_lt hstop_le
      hind z hz_ne hshort
    have hlll :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (start + 1) (by omega)
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll (stop - start)).trans hpow_ins
    simpa only [hs_eq] using h1
  | no_improve hopt0 =>
    simpa only [hs_eq] using no_improve_gramDet_pow_le_blich gRat b hind start stop hstart_lt hstop_le hg' hopt0

private theorem bkzStepRel_gTilde_le_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : min (gammaBar (blockLen k β (start + 1))) (gammaBarBlich (blockLen k β (start + 1))) ≤
      (gRat (blockLen k β (start + 1)) : ℝ))
    (hgb_pos : (0 : ℝ) < (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp [s, blockLen]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind : b'.independent := bkzStepRel_independent hstep hind
  have hpow_b' := bkzStepRel_gramDet_pow_le_blich gRat hstep hind hg
  have hd'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hb'_ind (start + 1) (by omega)
  have hd_start_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hd_stop_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stop hstop_le
  have hlog_le := Real.log_le_log (pow_pos hd'_pos s) hpow_b'
  rw [Real.log_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos))) (ne_of_gt hd_stop_pos),
    Real.log_mul (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos)),
    Real.log_pow, Real.log_pow] at hlog_le
  have hdiv := (le_div_iff₀' hs_pos).mpr (by
    calc
      (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ)
          ≤ (s : ℝ) * Real.log (gRat s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gRat s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by dsimp [s, blockLen]; omega : 1 ≤ s)]
            push_cast; field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gRat s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    rwa [mul_div_cancel_left₀ _ hs_ne] at hdiv
  have hfull := bkzStepRel_fullDet hstep hind
  have hstop_eq : (stop : ℝ) = (start : ℝ) + (s : ℝ) := by
    have hnat : stop = start + s := by dsimp [stop, s, blockLen]; omega
    exact_mod_cast hnat
  have hzero_drift :
      (1 - 1 / (s : ℝ)) * ((start : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) =
        ((start + 1 : Nat) : ℝ) / (k : ℝ) := by
    rw [hstop_eq]; push_cast; field_simp [hs_ne, hk_ne]; ring
  have hdrift_mul :
      ((start + 1 : Nat) : ℝ) / (k : ℝ) *
        Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    rw [← hzero_drift]; ring
  unfold gTilde
  rw [hfull]
  have hrhs_expand :
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) -
            (start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
        (1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) -
            (stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) =
      (Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) -
      ((1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
       (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ))) := by
    ring
  rw [hrhs_expand, ← hdrift_mul]
  linarith

private theorem bkzTourPrefixRel_inv_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzN k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzN k β : ℝ)) * c
  have hc'_le : c' ≤ c := by
    dsimp only [c']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (contractionFactor_le_one (k := k) (β := β) hk) hc
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_blich gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c * martingaleWeight k m := by
          have h1 := hrec.1 m le_rfl
          have hcw := mul_le_mul_of_nonneg_right hc'_le (martingaleWeight_nonneg k m)
          linarith
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c']
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m + c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) +
                c * ((1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) +
                (1 - 1 / (bkzN k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_contraction_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzN k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact (bkzTourPrefixRel_inv_blich gRat (hk := hk) hg hgb_pos htour hind c hc hinit).1 r (by omega)

private theorem bkzTourRel_fixedPoint_gTilde_le_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' false)
    (hind : b.independent) :
    b' = b ∧ ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r := by
  have heq : b' = b := bkzTourRel_eq_of_false htour
  refine ⟨heq, ?_⟩
  rw [heq] at htour
  let ratio : Fin (k + 1) → ℝ := fun r =>
    if _ : 0 < r.val ∧ r.val < k then
      (gTilde b r.val (by omega) - gBar gRat k β r.val) / martingaleWeight k r.val
    else 0
  let C : ℝ := max 0 (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _⟩ ratio)
  have hC_nn : 0 ≤ C := le_max_left _ _
  have hw_pos : ∀ r : Nat, 0 < r → r < k → 0 < martingaleWeight k r := by
    intro r hr0 hrk
    unfold martingaleWeight
    exact mul_pos (by exact_mod_cast hr0) (by exact_mod_cast (show 0 < k - r by omega))
  have hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r + C * martingaleWeight k r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [gTilde_zero, gBar_zero, martingaleWeight_zero]; simp
    · rcases Nat.eq_or_lt_of_le hr with rfl | hrk
      · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
      · have hle : ratio ⟨r, by omega⟩ ≤ C :=
          (Finset.le_sup' ratio (Finset.mem_univ (⟨r, by omega⟩ : Fin (k + 1)))).trans (le_max_right _ _)
        have hrat_eq : ratio ⟨r, by omega⟩ =
            (gTilde b r hr - gBar gRat k β r) / martingaleWeight k r := by
          dsimp only [ratio]; rw [dite_eq_left ⟨hr0, hrk⟩]
        rw [hrat_eq, div_le_iff₀ (hw_pos r hr0 hrk)] at hle
        linarith
  have hcont := bkzTourRel_contraction_blich gRat (hk := hk) hg hgb_pos htour hind C hC_nn hinit
  have hC_le : C ≤ (1 - 1 / (bkzN k β : ℝ)) * C := by
    have hfac_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) * C :=
      mul_nonneg (contractionFactor_nonneg hk) hC_nn
    refine max_le hfac_nn ?_
    refine Finset.sup'_le _ _ fun r _ => ?_
    dsimp only [ratio]
    by_cases hmid : 0 < r.val ∧ r.val < k
    · rw [dite_eq_left hmid, div_le_iff₀ (hw_pos r.val hmid.1 hmid.2)]
      linarith [hcont r.val (by omega)]
    · rw [dite_eq_right hmid]; exact hfac_nn
  have hN_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk
  have hC_zero : C ≤ 0 := by
    have hdiv : C / (bkzN k β : ℝ) ≤ 0 := by
      have : (1 - 1 / (bkzN k β : ℝ)) * C = C - C / (bkzN k β : ℝ) := by ring
      linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h => absurd h.2 (not_le.mpr hN_pos)) (fun h => h.1)
  have hC_eq : C = 0 := le_antisymm hC_zero hC_nn
  intro r hr
  simpa [hC_eq] using hinit r hr

private theorem bkzTourRel_gramDet_one_pow_le_small_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hkβ : k ≤ β} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : min (gammaBar k) (gammaBarBlich k) ≤ (gRat k : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 b_m : Hex.Matrix Int k k) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b_m ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) ^ k ≤
        (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b_m k le_rfl : ℝ) := by
    intro m hm b0 b_m ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hlen_eq : blockLen k β 1 = k := by unfold blockLen; omega
        have hmin_eq : min (0 + β) k = k := by omega
        have hg' : min (gammaBar (blockLen k β 1)) (gammaBarBlich (blockLen k β 1)) ≤
            (gRat (blockLen k β 1) : ℝ) := by rwa [hlen_eq]
        have hpow := bkzStepRel_gramDet_pow_le_blich gRat hstep hind0 hg'
        dsimp only at hpow
        have hfull := bkzStepRel_fullDet hstep hind0
        have hstop_det :
            Hex.GramSchmidt.Int.gramDet b0 (min (0 + β) k) (Nat.min_le_right _ _) =
              Hex.GramSchmidt.Int.gramDet bNext k le_rfl := by
          rw [Hex.GramSchmidt.Int.gramDet_subst_val b0 (min (0 + β) k) k
            (Nat.min_le_right _ _) le_rfl hmin_eq, hfull]
        rw [hlen_eq, Hex.GramSchmidt.Int.gramDet_zero, hstop_det] at hpow
        simpa only [Nat.cast_one, one_pow, mul_one] using hpow
      · have hprev_pow := ih hind0 hm'pos
        have hmid_ind := bkzTourPrefixRel_independent hprev hind0
        have hfull := bkzStepRel_fullDet hstep hmid_ind
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bNext 1 (by omega) : ℝ) ≤
              (Hex.GramSchmidt.Int.gramDet bMid 1 (by omega) : ℝ) := by
          exact_mod_cast bkzStepRel_gramDet_le_outside hstep hmid_ind 1 (by omega) (Or.inl hm'pos)
        rw [hfull]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd1_le k).trans hprev_pow
  exact hprefix (k - 1) le_rfl b b' changed htour hind (by omega)

private theorem bkzRunRel_gTilde_le_blich {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r +
          ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (contractionFactor_nonneg hk) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRel_independent hprev hind
    have hstep := bkzTourRel_contraction_blich gRat (hk := hk) hg hgb_pos htour hindT _ hc_nn (ih hind) r hr
    have hpow :
        (1 - 1 / (bkzN k β : ℝ)) * ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzN k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRel_independent hprev hind
    have hfp := (bkzTourRel_fixedPoint_gTilde_le_blich gRat (hk := hk) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn :
        0 ≤ ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg
        (mul_nonneg (pow_nonneg (contractionFactor_nonneg hk) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

/-- **Blichfeldt-Tightened Coroutine-Exact `HermiteShortVector` Theorem**:
holds for ANY `BkzRunRel` execution across all dimensions `1 ≤ k ≤ n` (`β ≤ 36`), using
`gammaBarRatBlich` with ZERO changes to the RV64IM binary! -/
theorem bkzRunRel_hermiteShortVector_blich
    {n k β : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ44 : β ≤ 44)
    {T : Nat} (hT : 1 ≤ T)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBound gammaBarRatBlich δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich_le_rat s (by omega) (by omega)
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatBlich_pos_real s (by omega) (by omega)
  have hgb_beta : (1 : ℝ) ≤ (gammaBarRatBlich β : ℝ) :=
    gammaBarRatBlich_ge_one_real β (by omega) (by omega)
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBound] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) hfix (bkzRunRel_independent hprev hind0)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatBlich k : ℝ) := le_of_lt (hgb_pos k hk2 hkβ)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatBlich k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlich k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
                dBeta gammaBarRatBlich β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        let B : ℝ :=
          ((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
          dBeta gammaBarRatBlich β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ
        have hgt : gTilde bOut 1 hk ≤ B := by
          have h := bkzRunRel_gTilde_le_blich gammaBarRatBlich (hk := hk2) hg hgb_pos hgb_beta hrun hind0 1 hk
          have h1lt : 1 < k := by omega
          have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one hk
          have hgbar1 :
              gBar gammaBarRatBlich k β 1 =
                muBeta gammaBarRatBlich β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gammaBarRatBlich β := by
            simp [gBar, h1lt, hw1]
          rw [hgbar1, hw1] at h
          exact h.trans_eq (by dsimp [B]; ring)
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hgt
          simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add, add_halves]
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

/-! ## Section 5: Uniform `O(1)` Blichfeldt Certificate Machinery & All 15 Wave-3 Targets -/

/-- Reusable per-`β` Blichfeldt certificate bundling upper bounds on `muBeta` and `dBeta`. -/
structure BetaCertBlich (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatBlich β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatBlich β ≤ (dHi : ℝ)

theorem bkzHermiteBound_blich_le_rat_small
    {δ : Rat} {n β T gammaNum gammaDen : Nat}
    (hnβ : n ≤ β) (hn44 : n ≤ 44) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlich n ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBound gammaBarRatBlich δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  unfold bkzHermiteBound
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hkβ : k ≤ β := hkn.trans hnβ
    rw [ite_eq_left hkβ]
    have hsq := (gammaBarRatBlich_mono hk1 hkn (by omega)).trans hsmall
    have hsq_real : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hsq
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
    have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
    calc
      Real.sqrt (gammaBarRatBlich k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_real
      _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn

theorem bkzHermiteBound_blich_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ44 : β ≤ 44) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCertBlich β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : (1 - 1 / (bkzN n β : ℝ)) ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlich β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBound gammaBarRatBlich δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBound
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := (gammaBarRatBlich_mono hk1 hkβ (by omega)).trans hsmall
      have hsq_real : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gammaBarRatBlich k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hN_le : (bkzN k β : ℝ) ≤ (bkzN n β : ℝ) := by exact_mod_cast bkzN_mono_left hβ hkn
      have hNk_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk2
      have hcf_k_le_n : 1 - 1 / (bkzN k β : ℝ) ≤ 1 - 1 / (bkzN n β : ℝ) := by
        have hdiv := one_div_le_one_div_of_le hNk_pos hN_le
        linarith
      have hcf_pow_le : (1 - 1 / (bkzN k β : ℝ)) ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (contractionFactor_nonneg hk2) hcf_k_le_n T).trans hcT
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hprod_le :
          (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
        mul_le_mul hcf_pow_le hslope_le (lllLogSlope_nonneg hδ hδ') (by exact_mod_cast hcT_nn)
      have hstep1 :
          (((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) ≤
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gammaBarRatBlich β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]; exact mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2_le : dBeta gammaBarRatBlich β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi (Nat.cast_nonneg _)
        have h3_le :
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ ≤
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          rw [← hkm1_cast, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le hkm1_nn
        linarith
      have hstep2 :
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) ≤
          (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
        have hnm1_cast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hkm1_cast, hnm1_cast]
        have hdiff_eq :
            (((n : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) -
            (((k : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) =
            ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
          field_simp [hk_pos.ne', hn_pos.ne']
          ring
        have hd_le_kn : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) := by
          rw [div_le_iff₀ hkn_pos]
          have hmono_real : (dHi : ℝ) ≤ (((β + 1) * n : Nat) : ℝ) * (muHi : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hmono
            simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
          have hβ1_le_k : ((β + 1 : Nat) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show β + 1 ≤ k by omega)
          have hβn_le : (((β + 1) * n : Nat) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
            push_cast at hβ1_le_k ⊢
            exact mul_le_mul_of_nonneg_right hβ1_le_k hn_pos.le
          have hmu_nn : (0 : ℝ) ≤ (muHi : ℝ) := by exact_mod_cast hbc.hmuHi_nn
          calc
            (dHi : ℝ) ≤ (((β + 1) * n : Nat) : ℝ) * (muHi : ℝ) := hmono_real
            _ ≤ ((k : ℝ) * (n : ℝ)) * (muHi : ℝ) := mul_le_mul_of_nonneg_right hβn_le hmu_nn
            _ = (muHi : ℝ) * ((k : ℝ) * (n : ℝ)) := by ring
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hbrack_nn :
            0 ≤ ((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
              (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          have hprod_nn : (0 : ℝ) ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
            have hcT' : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
            have hln' : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
            positivity
          linarith
        have hprod := mul_nonneg hnk_nn hbrack_nn
        linarith
      have hrat_real :
          ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
        simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
      have harg_le :
          (((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2 ≤ (xHi : ℝ) := by
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have hterm_nn :
            0 ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
              ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 :=
          div_nonneg
            (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hbc.hmuHi_nn)
              (div_nonneg hbc.hdHi_nn (Nat.cast_nonneg _)))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hcT_nn)
                (div_nonneg hln_nn (by norm_num))))
            (by norm_num)
        exact hterm_nn.trans hx_ge
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
              dBeta gammaBarRatBlich β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2)
            ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
            simpa only [Rat.cast_div, Rat.cast_natCast] using hc

theorem betaCertBlich_4 : BetaCertBlich 4 (621179 / 4194304) (98005 / 524288) := by
  have hmuLo : ((310589 / 2097152 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 4 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 4 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 4 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_8 : BetaCertBlich 8 (223285 / 2097152) (545443 / 1048576) := by
  have hmuLo : ((446569 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 8 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 8 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 8 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_12 : BetaCertBlich 12 (184793 / 2097152) (1104897 / 1048576) := by
  have hmuLo : ((369585 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 12 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 12 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 12 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_16 : BetaCertBlich 16 (321185 / 4194304) (1835875 / 1048576) := by
  have hmuLo : ((10037 / 131072 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 16 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 16 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 16 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_20 : BetaCertBlich 20 (286681 / 4194304) (1367949 / 524288) := by
  have hmuLo : ((35835 / 524288 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 20 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 20 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 20 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_24 : BetaCertBlich 24 (260369 / 4194304) (235217 / 65536) := by
  have hmuLo : ((16273 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 24 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 24 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 24 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_36 : BetaCertBlich 36 (51949 / 1048576) (235217 / 32768) := by
  have hmuLo : ((207791 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 36 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 36 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 36 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_37 : BetaCertBlich 37 (818135 / 16777216) (246101 / 32768) := by
  have hmuLo : ((409067 / 8388608 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 37 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 37 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 37 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_43 : BetaCertBlich 43 (374603 / 8388608) (315961 / 32768) := by
  have hmuLo : ((749205 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 43 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 43 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 43 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_44 : BetaCertBlich 44 (739047 / 16777216) (40995 / 4096) := by
  have hmuLo : ((369523 / 8388608 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 44 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 44 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 44 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-- Pre-certified Blichfeldt Hermite bound for `dim-4`, `β = 4`, `δ = 3/4`, `T = 1`, `γ = 1249 / 1000`. -/
theorem target_blich_dim4_beta4 :
    ∀ k, 1 ≤ k → k ≤ 4 →
      bkzHermiteBound gammaBarRatBlich (3/4) k 4 1 ≤ (1249 : ℝ) / 1000 := by
  have h := bkzHermiteBound_blich_le_rat_small (δ := (3/4))
    (n := 4) (β := 4) (T := 1) (gammaNum := 1249) (gammaDen := 1000)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatBlich])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-8`, `β = 8`, `δ = 3/4`, `T = 1`, `γ = 363 / 250`. -/
theorem target_blich_dim8_beta8 :
    ∀ k, 1 ≤ k → k ≤ 8 →
      bkzHermiteBound gammaBarRatBlich (3/4) k 8 1 ≤ (363 : ℝ) / 250 := by
  have h := bkzHermiteBound_blich_le_rat_small (δ := (3/4))
    (n := 8) (β := 8) (T := 1) (gammaNum := 363) (gammaDen := 250)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatBlich])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-12`, `β = 12`, `δ = 3/4`, `T = 1`, `γ = 203 / 125`. -/
theorem target_blich_dim12_beta12 :
    ∀ k, 1 ≤ k → k ≤ 12 →
      bkzHermiteBound gammaBarRatBlich (3/4) k 12 1 ≤ (203 : ℝ) / 125 := by
  have h := bkzHermiteBound_blich_le_rat_small (δ := (3/4))
    (n := 12) (β := 12) (T := 1) (gammaNum := 203) (gammaDen := 125)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatBlich])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-16`, `β = 16`, `δ = 99/100`, `T = 1`, `γ = 222 / 125`. -/
theorem target_blich_dim16_beta16 :
    ∀ k, 1 ≤ k → k ≤ 16 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 16 1 ≤ (222 : ℝ) / 125 := by
  have h := bkzHermiteBound_blich_le_rat_small (δ := (99/100))
    (n := 16) (β := 16) (T := 1) (gammaNum := 222) (gammaDen := 125)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatBlich])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-20`, `β = 20`, `δ = 99/100`, `T = 1`, `γ = 383 / 200`. -/
theorem target_blich_dim20_beta20 :
    ∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 20 1 ≤ (383 : ℝ) / 200 := by
  have h := bkzHermiteBound_blich_le_rat_small (δ := (99/100))
    (n := 20) (β := 20) (T := 1) (gammaNum := 383) (gammaDen := 200)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatBlich])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-24`, `β = 16`, `δ = 99/100`, `T = 135`, `γ = 2513 / 1000`. -/
theorem target_blich_dim24_beta16 :
    ∀ k, 1 ≤ k → k ≤ 24 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 16 135 ≤ (2513 : ℝ) / 1000 := by
  have hN : bkzN 24 16 = 23 := by decide
  have hcT : (1 - 1 / (bkzN 24 16 : ℝ)) ^ 135 ≤ ((325 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 23) (T := 135) (by omega)
      (rLog := 46611 / 1048576) (cT_hi := 325 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 24) (β := 16) (T := 135) (gammaNum := 2513) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_16
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 325 / 131072) (by norm_num) hcT
    6 1 (by omega) (15097 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-28`, `β = 16`, `δ = 99/100`, `T = 164`, `γ = 1457 / 500`. -/
theorem target_blich_dim28_beta16 :
    ∀ k, 1 ≤ k → k ≤ 28 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 16 164 ≤ (1457 : ℝ) / 500 := by
  have hN : bkzN 28 16 = 27 := by decide
  have hcT : (1 - 1 / (bkzN 28 16 : ℝ)) ^ 164 ≤ ((539 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 27) (T := 164) (by omega)
      (rLog := 79147 / 2097152) (cT_hi := 539 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 28) (β := 16) (T := 164) (gammaNum := 1457) (gammaDen := 500)
    (by omega) (by omega) (by omega) betaCertBlich_16
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 539 / 262144) (by norm_num) hcT
    6 2 (by omega) (17519 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-32`, `β = 12`, `δ = 99/100`, `T = 192`, `γ = 2001 / 500`. -/
theorem target_blich_dim32_beta12 :
    ∀ k, 1 ≤ k → k ≤ 32 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 12 192 ≤ (2001 : ℝ) / 500 := by
  have hN : bkzN 32 12 = 31 := by decide
  have hcT : (1 - 1 / (bkzN 32 12 : ℝ)) ^ 192 ≤ ((485 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 31) (T := 192) (by omega)
      (rLog := 68765 / 2097152) (cT_hi := 485 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 32) (β := 12) (T := 192) (gammaNum := 2001) (gammaDen := 500)
    (by omega) (by omega) (by omega) betaCertBlich_12
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 485 / 262144) (by norm_num) hcT
    6 2 (by omega) (11359 / 8192)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-36`, `β = 20`, `δ = 99/100`, `T = 194`, `γ = 3463 / 1000`. -/
theorem target_blich_dim36_beta20 :
    ∀ k, 1 ≤ k → k ≤ 36 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 20 194 ≤ (3463 : ℝ) / 1000 := by
  have hN : bkzN 36 20 = 35 := by decide
  have hcT : (1 - 1 / (bkzN 36 20 : ℝ)) ^ 194 ≤ ((237 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 35) (T := 194) (by omega)
      (rLog := 60791 / 2097152) (cT_hi := 237 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 36) (β := 20) (T := 194) (gammaNum := 3463) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_20
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 237 / 65536) (by norm_num) hcT
    6 2 (by omega) (5087 / 4096)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-64`, `β = 24`, `δ = 99/100`, `T = 573`, `γ = 909 / 125`. -/
theorem target_blich_dim64_beta24 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 24 573 ≤ (909 : ℝ) / 125 := by
  have hN : bkzN 64 24 = 63 := by decide
  have hcT : (1 - 1 / (bkzN 64 24 : ℝ)) ^ 573 ≤ ((7 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 63) (T := 573) (by omega)
      (rLog := 33555 / 2097152) (cT_hi := 7 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 64) (β := 24) (T := 573) (gammaNum := 909) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 65536) (by norm_num) hcT
    6 2 (by omega) (16253 / 8192)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-128`, `β = 24`, `δ = 99/100`, `T = 1760`, `γ = 1307 / 25`. -/
theorem target_blich_dim128_beta24 :
    ∀ k, 1 ≤ k → k ≤ 128 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 24 1760 ≤ (1307 : ℝ) / 25 := by
  have hN : bkzN 128 24 = 179 := by decide
  have hcT : (1 - 1 / (bkzN 128 24 : ℝ)) ^ 1760 ≤ ((7 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 179) (T := 1760) (by omega)
      (rLog := 2937 / 524288) (cT_hi := 7 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 128) (β := 24) (T := 1760) (gammaNum := 1307) (gammaDen := 25)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 131072) (by norm_num) hcT
    6 3 (by omega) (32411 / 8192)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-160`, `β = 24`, `δ = 99/100`, `T = 2232`, `γ = 1413 / 10`. -/
theorem target_blich_dim160_beta24 :
    ∀ k, 1 ≤ k → k ≤ 160 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 24 2232 ≤ (1413 : ℝ) / 10 := by
  have hN : bkzN 160 24 = 279 := by decide
  have hcT : (1 - 1 / (bkzN 160 24 : ℝ)) ^ 2232 ≤ ((11 / 32768 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 279) (T := 2232) (by omega)
      (rLog := 3765 / 1048576) (cT_hi := 11 / 32768) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 160) (β := 24) (T := 2232) (gammaNum := 1413) (gammaDen := 10)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 11 / 32768) (by norm_num) hcT
    6 4 (by omega) (81107 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-192`, `β = 24`, `δ = 99/100`, `T = 3208`, `γ = 381 / 1`. -/
theorem target_blich_dim192_beta24 :
    ∀ k, 1 ≤ k → k ≤ 192 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 24 3208 ≤ (381 : ℝ) / 1 := by
  have hN : bkzN 192 24 = 401 := by decide
  have hcT : (1 - 1 / (bkzN 192 24 : ℝ)) ^ 3208 ≤ ((11 / 32768 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 401) (T := 3208) (by omega)
      (rLog := 1309 / 524288) (cT_hi := 11 / 32768) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 192) (β := 24) (T := 3208) (gammaNum := 381) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 11 / 32768) (by norm_num) hcT
    6 4 (by omega) (97363 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-208`, `β = 24`, `δ = 99/100`, `T = 3400`, `γ = 630 / 1`. -/
theorem target_blich_dim208_beta24 :
    ∀ k, 1 ≤ k → k ≤ 208 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 24 3400 ≤ (630 : ℝ) / 1 := by
  have hN : bkzN 208 24 = 471 := by decide
  have hcT : (1 - 1 / (bkzN 208 24 : ℝ)) ^ 3400 ≤ ((3 / 4096 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 471) (T := 3400) (by omega)
      (rLog := 4457 / 2097152) (cT_hi := 3 / 4096) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 208) (β := 24) (T := 3400) (gammaNum := 630) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 3 / 4096) (by norm_num) hcT
    6 4 (by omega) (105595 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-224`, `β = 20`, `δ = 99/100`, `T = 5288`, `γ = 2065 / 1`. -/
theorem target_blich_dim224_beta20 :
    ∀ k, 1 ≤ k → k ≤ 224 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 20 5288 ≤ (2065 : ℝ) / 1 := by
  have hN : bkzN 224 20 = 661 := by decide
  have hcT : (1 - 1 / (bkzN 224 20 : ℝ)) ^ 5288 ≤ ((11 / 32768 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 661) (T := 5288) (by omega)
      (rLog := 3175 / 2097152) (cT_hi := 11 / 32768) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 224) (β := 20) (T := 5288) (gammaNum := 2065) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_20
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 11 / 32768) (by norm_num) hcT
    6 4 (by omega) (125051 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-1024`, `β = 36`, `δ = 99/100`, `T = 89880`, `γ = 101667669017 / 1`. -/
theorem target_blich_dim1024_beta36 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 36 89880 ≤ (101667669017 : ℝ) / 1 := by
  have hN : bkzN 1024 36 = 7490 := by decide
  have hcT : (1 - 1 / (bkzN 1024 36 : ℝ)) ^ 89880 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 7490) (T := 89880) (by omega)
      (rLog := 2239 / 16777216) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 36) (T := 89880) (gammaNum := 101667669017) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_36
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    8 5 (by omega) (103813 / 4096)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-1024`, `β = 37`, `δ = 99/100`, `T = 87384`, `γ = 68309276178 / 1`. -/
theorem target_blich_dim1024_beta37 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 37 87384 ≤ (68309276178 : ℝ) / 1 := by
  have hN : bkzN 1024 37 = 7282 := by decide
  have hcT : (1 - 1 / (bkzN 1024 37 : ℝ)) ^ 87384 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 7282) (T := 87384) (by omega)
      (rLog := 9 / 65536) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 37) (T := 87384) (gammaNum := 68309276178) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_37
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (1634947 / 65536)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-1024`, `β = 43`, `δ = 99/100`, `T = 74904`, `γ = 8361030641 / 1`. -/
theorem target_blich_dim1024_beta43 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 43 74904 ≤ (8361030641 : ℝ) / 1 := by
  have hN : bkzN 1024 43 = 6242 := by decide
  have hcT : (1 - 1 / (bkzN 1024 43 : ℝ)) ^ 74904 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 6242) (T := 74904) (by omega)
      (rLog := 21 / 131072) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 43) (T := 74904) (gammaNum := 8361030641) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_43
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (1497291 / 65536)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Pre-certified Blichfeldt Hermite bound for `dim-1024`, `β = 44`, `δ = 99/100`, `T = 73164`, `γ = 6136131498 / 1`. -/
theorem target_blich_dim1024_beta44 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 44 73164 ≤ (6136131498 : ℝ) / 1 := by
  have hN : bkzN 1024 44 = 6097 := by decide
  have hcT : (1 - 1 / (bkzN 1024 44 : ℝ)) ^ 73164 ≤ ((9 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 6097) (T := 73164) (by omega)
      (rLog := 21 / 131072) (cT_hi := 9 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 44) (T := 73164) (gammaNum := 6136131498) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_44
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 9 / 1048576) (by norm_num) hcT
    10 5 (by omega) (1477015 / 65536)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms blichfeldt_upperTriangular
#print axioms bkzRunRel_hermiteShortVector_blich
#print axioms target_blich_dim1024_beta36
#print axioms target_blich_dim1024_beta37
#print axioms target_blich_dim1024_beta43
#print axioms target_blich_dim1024_beta44

/-! ## Section 6: Exact Gauss–Seidel `O(k² / β²)` Tour Contraction (`bkzNGS`) & `β = 45` Certificate -/

/-- Exact Gauss–Seidel parabolic contraction timescale `N_GS(k, β) = ⌈k² / (4 β (β - 1))⌉ + 1`.
Exploits the fact that in each upward tour step `m → m + 1`, the left endpoint `m` is ALREADY
contracted by `1 - 1 / N_GS`, upgrading the parabolic drift from `O(β)` to `O(β²)`. -/
def bkzNGS (k β : Nat) : Nat :=
  (k * k) ⌈/⌉ (4 * β * (β - 1)) + 1

theorem bkzNGS_ge_two {k β : Nat} (hk : 2 ≤ k) (hβ : 2 ≤ β) : 2 ≤ bkzNGS k β := by
  unfold bkzNGS
  have hden : 0 < 4 * β * (β - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos : 0 < k * k := by nlinarith
  have hceil : 1 ≤ (k * k) ⌈/⌉ (4 * β * (β - 1)) := by
    by_contra h0
    have hz : (k * k) ⌈/⌉ (4 * β * (β - 1)) = 0 := by omega
    have hle := (ceilDiv_le_iff_le_mul hden).mp (by rw [hz])
    simp at hle
    omega
  omega

theorem bkzNGS_pos {k β : Nat} (hk : 2 ≤ k) (hβ : 2 ≤ β) : 0 < bkzNGS k β :=
  lt_of_lt_of_le (by omega) (bkzNGS_ge_two hk hβ)

theorem bkzNGS_mono_left {k₁ k₂ β : Nat} (hβ : 2 ≤ β) (hk : k₁ ≤ k₂) :
    bkzNGS k₁ β ≤ bkzNGS k₂ β := by
  unfold bkzNGS
  have hden : 0 < 4 * β * (β - 1) := Nat.mul_pos (by omega) (by omega)
  have hsq : k₁ * k₁ ≤ k₂ * k₂ := Nat.mul_le_mul hk hk
  have hceil : (k₁ * k₁) ⌈/⌉ (4 * β * (β - 1)) ≤ (k₂ * k₂) ⌈/⌉ (4 * β * (β - 1)) :=
    (ceilDiv_le_iff_le_mul hden).mpr (hsq.trans ((ceilDiv_le_iff_le_mul hden).mp le_rfl))
  omega

theorem gsContractionFactor_nonneg {k β : Nat} (hk : 2 ≤ k) (hβ : 2 ≤ β) :
    0 ≤ 1 - 1 / (bkzNGS k β : ℝ) := by
  have h2 : (2 : ℝ) ≤ (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_ge_two hk hβ
  have hpos : (0 : ℝ) < (bkzNGS k β : ℝ) := by linarith
  have hdiv : 1 / (bkzNGS k β : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  linarith

/-- **One-step Gauss–Seidel parabolic weight contraction**:
`(1 - 1 / s_i) * (1 - 1 / N_GS) * w_{i-1} + (1 / s_i) * w_{i + s_i - 1} ≤ (1 - 1 / N_GS) * w_i`. -/
theorem martingaleWeight_gs_step_le {k β i : Nat} (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (i - 1) +
      (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) ≤
      (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k i := by
  intro s
  have hk2 : 2 ≤ k := by omega
  have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hN_ge2 : 2 ≤ bkzNGS k β := bkzNGS_ge_two hk2 hβ
  have hN_pos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast (by omega : 0 < bkzNGS k β)
  have hdrift := martingaleWeight_drift (k := k) (β := β) (i := i) hβ hi1 hik
  -- Reduce to `w_{i - 1 + s} ≤ (bkzNGS k β - 1) * s * (s - 1)`.
  have hkey : martingaleWeight k (i - 1 + s) ≤
      ((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) := by
    by_cases hfull : i - 1 + β ≤ k
    · have hs_eq : s = β := by dsimp only [s, blockLen]; omega
      rw [hs_eq]
      have hden : 0 < 4 * β * (β - 1) := Nat.mul_pos (by omega) (by omega)
      have hceil : k * k ≤ (4 * β * (β - 1)) * ((k * k) ⌈/⌉ (4 * β * (β - 1))) :=
        (ceilDiv_le_iff_le_mul hden).mp le_rfl
      have hNm1 : (k * k) ⌈/⌉ (4 * β * (β - 1)) = bkzNGS k β - 1 := by
        unfold bkzNGS; omega
      rw [hNm1] at hceil
      have hk2_le : (k : ℝ) * (k : ℝ) ≤
          4 * (((bkzNGS k β : ℝ) - 1) * (β : ℝ) * ((β : ℝ) - 1)) := by
        have hcast : ((k * k : Nat) : ℝ) ≤ (((4 * β * (β - 1)) * (bkzNGS k β - 1) : Nat) : ℝ) := by
          exact_mod_cast hceil
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ β),
          Nat.cast_sub (by omega : 1 ≤ bkzNGS k β)] at hcast
        push_cast at hcast
        linarith
      have hquad : 4 * martingaleWeight k (i - 1 + β) ≤ (k : ℝ) * (k : ℝ) := by
        unfold martingaleWeight
        rw [Nat.cast_sub hfull]
        nlinarith [sq_nonneg ((k : ℝ) - 2 * ((i - 1 + β : Nat) : ℝ))]
      linarith
    · have htail : i - 1 + s = k := by dsimp only [s, blockLen]; omega
      rw [htail, martingaleWeight_full]
      have h1 : (0 : ℝ) ≤ (bkzNGS k β : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (bkzNGS k β : ℝ) := by exact_mod_cast hN_ge2
        linarith
      have h2 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
        linarith
      positivity
  have hNs_pos : (0 : ℝ) < (bkzNGS k β : ℝ) * (s : ℝ) := mul_pos hN_pos hs_pos
  have hdiff_eq :
      (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k i -
        ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (i - 1) +
          (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) =
      (1 - 1 / (bkzNGS k β : ℝ)) *
        (martingaleWeight k i - (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) -
          (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) +
      (((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) - martingaleWeight k (i - 1 + s)) /
        ((bkzNGS k β : ℝ) * (s : ℝ)) -
      (1 - 1 / (bkzNGS k β : ℝ)) * ((s : ℝ) - 1) := by
    field_simp [hN_pos.ne', hs_pos.ne']
    ring
  rw [hdrift] at hdiff_eq
  have hterm_nn : 0 ≤ (((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) -
      martingaleWeight k (i - 1 + s)) / ((bkzNGS k β : ℝ) * (s : ℝ)) :=
    div_nonneg (by linarith) hNs_pos.le
  linarith

private theorem bkzTourPrefixRel_inv_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_blich gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        -- Keep the ALREADY-CONTRACTED left endpoint `c'` (Gauss–Seidel)!
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c' * martingaleWeight k m :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_gs_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c'] at hcomb1 ⊢
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m +
                  (1 - 1 / (bkzNGS k β : ℝ)) * c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) +
                c * ((1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) +
                (1 - 1 / (bkzNGS k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_contraction_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzNGS k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact (bkzTourPrefixRel_inv_blich_gs gRat (hk := hk) hg hgb_pos htour hind c hc hinit).1 r (by omega)

private theorem bkzRunRel_gTilde_le_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRel_independent hprev hind
    have hstep := bkzTourRel_contraction_blich_gs gRat (hk := hk) hg hgb_pos htour hindT _ hc_nn (ih hind) r hr
    have hpow :
        (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRel_independent hprev hind
    have hfp := (bkzTourRel_fixedPoint_gTilde_le_blich gRat (hk := hk) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn :
        0 ≤ ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg
        (mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

/-- Gauss–Seidel closed-form BKZ Hermite length factor bound using `bkzNGS`. -/
noncomputable def bkzHermiteBoundGS (gammaBarRat : Nat → Rat) (δ : Rat)
    (k β T : Nat) : ℝ :=
  if k = 1 then
    1
  else if k ≤ β then
    Real.sqrt (gammaBarRat k : ℝ)
  else
    Real.exp
      ((((k : ℝ) - 1) * muBeta gammaBarRat β +
        dBeta gammaBarRat β / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2)

/-- **Gauss–Seidel Blichfeldt `HermiteShortVector` Theorem** (`β ≤ 45`):
achieves `O(k² / β²)` tour convergence (`~44×` fewer tours than Jacobi `bkzN`) with ZERO binary changes. -/
theorem bkzRunRel_hermiteShortVector_blich_gs
    {n k β : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {T : Nat} (hT : 1 ≤ T)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBoundGS gammaBarRatBlich δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich_le_rat s (by omega) (hsβ.trans hβ49)
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatBlich_pos_real s (by omega) (hsβ.trans hβ49)
  have hgb_beta : (1 : ℝ) ≤ (gammaBarRatBlich β : ℝ) :=
    gammaBarRatBlich_ge_one_real β (by omega) hβ49
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBoundGS] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) hfix (bkzRunRel_independent hprev hind0)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatBlich k : ℝ) := le_of_lt (hgb_pos k hk2 hkβ)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatBlich k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlich k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
                dBeta gammaBarRatBlich β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        let B : ℝ :=
          ((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
          dBeta gammaBarRatBlich β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ
        have hgt : gTilde bOut 1 hk ≤ B := by
          have h := bkzRunRel_gTilde_le_blich_gs gammaBarRatBlich (hk := hk2) hg hgb_pos hgb_beta hrun hind0 1 hk
          have h1lt : 1 < k := by omega
          have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one hk
          have hgbar1 :
              gBar gammaBarRatBlich k β 1 =
                muBeta gammaBarRatBlich β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gammaBarRatBlich β := by
            simp [gBar, h1lt, hw1]
          rw [hgbar1, hw1] at h
          exact h.trans_eq (by dsimp [B]; ring)
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hgt
          simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add, add_halves]
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

theorem bkzHermiteBoundGS_blich_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ49 : β ≤ 49) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCertBlich β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : (1 - 1 / (bkzNGS n β : ℝ)) ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlich β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBoundGS gammaBarRatBlich δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBoundGS
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := (gammaBarRatBlich_mono hk1 hkβ hβ49).trans hsmall
      have hsq_real : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gammaBarRatBlich k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hN_le : (bkzNGS k β : ℝ) ≤ (bkzNGS n β : ℝ) := by exact_mod_cast bkzNGS_mono_left hβ hkn
      have hNk_pos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos hk2 hβ
      have hcf_k_le_n : 1 - 1 / (bkzNGS k β : ℝ) ≤ 1 - 1 / (bkzNGS n β : ℝ) := by
        have hdiv := one_div_le_one_div_of_le hNk_pos hN_le
        linarith
      have hcf_pow_le : (1 - 1 / (bkzNGS k β : ℝ)) ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg hk2 hβ) hcf_k_le_n T).trans hcT
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hprod_le :
          (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
        mul_le_mul hcf_pow_le hslope_le (lllLogSlope_nonneg hδ hδ') (by exact_mod_cast hcT_nn)
      have hstep1 :
          (((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) ≤
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gammaBarRatBlich β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]; exact mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2_le : dBeta gammaBarRatBlich β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi (Nat.cast_nonneg _)
        have h3_le :
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          rw [← hkm1_cast, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le hkm1_nn
        linarith
      have hstep2 :
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) ≤
          (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
        have hnm1_cast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hkm1_cast, hnm1_cast]
        have hdiff_eq :
            (((n : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) -
            (((k : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) =
            ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
          field_simp [hk_pos.ne', hn_pos.ne']; ring
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hd_le : (dHi : ℝ) ≤ ((k : ℝ) * (n : ℝ)) * (muHi : ℝ) := by
          have hmono_real : (dHi : ℝ) ≤ ((((β + 1) * n : Nat) : ℝ)) * (muHi : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hmono
            simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
          have hkn_ge : ((((β + 1) * n : Nat) : ℝ)) ≤ (k : ℝ) * (n : ℝ) := by
            have hnat : (β + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
            have hc : ((((β + 1) * n : Nat) : ℝ)) ≤ ((k * n : Nat) : ℝ) := by exact_mod_cast hnat
            simpa only [Nat.cast_mul] using hc
          have hmu_nn : (0 : ℝ) ≤ (muHi : ℝ) := by exact_mod_cast hbc.hmuHi_nn
          exact hmono_real.trans (mul_le_mul_of_nonneg_right hkn_ge hmu_nn)
        have hd_div : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) :=
          (div_le_iff₀ hkn_pos).mpr (by linarith)
        have hextra_nn : (0 : ℝ) ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          have hc1 : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
          have hc2 : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
          positivity
        have hprod_nn :
            (0 : ℝ) ≤ ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) :=
          mul_nonneg hnk_nn (by linarith)
        linarith
      have harg_le_xHi :
          ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤ (xHi : ℝ) := by
        have hx_real :
            ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have h1 : (0 : Rat) ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
            ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 := by
          have hmu := hbc.hmuHi_nn
          have hd := hbc.hdHi_nn
          positivity
        exact h1.trans hx_ge
      have hexp_real : (expUpperRat m p xHi : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
        simpa only [Rat.cast_div, Rat.cast_natCast] using hc
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
              dBeta gammaBarRatBlich β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2)
            ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le_xHi
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := hexp_real

theorem betaCertBlich_45 : BetaCertBlich 45 (729215 / 16777216) (42559 / 4096) := by
  have hmuLo : ((364607 / 8388608 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 45 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 45 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 45 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-- Pre-certified Gauss–Seidel Blichfeldt Hermite bound for `dim-1024`, `β = 45`, `δ = 99/100`,
`T = 1608` (`12 * N_GS`), `γ = 4546992842 / 1`. -/
theorem target_blich_dim1024_beta45_gs :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBoundGS gammaBarRatBlich (99/100) k 45 1608 ≤ (4546992842 : ℝ) / 1 := by
  have hN : bkzNGS 1024 45 = 134 := by decide
  have hcT : (1 - 1 / (bkzNGS 1024 45 : ℝ)) ^ 1608 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 134) (T := 1608) (by omega)
      (rLog := 61 / 8192) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 45) (T := 1608) (gammaNum := 4546992842) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_45
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (364343 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms bkzRunRel_hermiteShortVector_blich_gs
#print axioms target_blich_dim1024_beta45_gs

/-- Pre-certified Gauss–Seidel Blichfeldt Hermite bound for `dim-1024`, `β = 24`, `δ = 99/100`,
`T = 4760` (`10 * N_GS`), `γ = 61982520903793 / 1`. -/
theorem target_blich_dim1024_beta24_gs :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBoundGS gammaBarRatBlich (99/100) k 24 4760 ≤ (61982520903793 : ℝ) / 1 := by
  have hN : bkzNGS 1024 24 = 476 := by decide
  have hcT : (1 - 1 / (bkzNGS 1024 24 : ℝ)) ^ 4760 ≤ ((13 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 476) (T := 4760) (by omega)
      (rLog := 137 / 65536) (cT_hi := 13 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 24) (T := 4760) (gammaNum := 61982520903793) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 13 / 262144) (by norm_num) hcT
    10 5 (by omega) (520321 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms target_blich_dim1024_beta24_gs

theorem betaCertBlich_32 : BetaCertBlich 32 (222229 / 4194304) (12051 / 2048) := by
  have hmuLo : ((55557 / 1048576 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 32 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 32 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 32 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-- Pre-certified Gauss–Seidel Blichfeldt Hermite bound for `dim-1024`, `β = 32`, `δ = 99/100`,
`T = 2660` (`10 * N_GS`), `γ = 592529221650 / 1`. -/
theorem target_blich_dim1024_beta32_gs :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBoundGS gammaBarRatBlich (99/100) k 32 2660 ≤ (592529221650 : ℝ) / 1 := by
  have hN : bkzNGS 1024 32 = 266 := by decide
  have hcT : (1 - 1 / (bkzNGS 1024 32 : ℝ)) ^ 2660 ≤ ((25 / 524288 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 266) (T := 2660) (by omega)
      (rLog := 123 / 32768) (cT_hi := 25 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 32) (T := 2660) (gammaNum := 592529221650) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_32
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 25 / 524288) (by norm_num) hcT
    10 5 (by omega) (111033 / 4096)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem betaCertBlich_38 : BetaCertBlich 38 (50349 / 1048576) (32181 / 4096) := by
  have hmuLo : ((201395 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 38 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 38 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 38 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-- Pre-certified Gauss–Seidel Blichfeldt Hermite bound for `dim-1024`, `β = 38`, `δ = 99/100`,
`T = 1880` (`10 * N_GS`), `γ = 46743083552 / 1`. -/
theorem target_blich_dim1024_beta38_gs :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBoundGS gammaBarRatBlich (99/100) k 38 1880 ≤ (46743083552 : ℝ) / 1 := by
  have hN : bkzNGS 1024 38 = 188 := by decide
  have hcT : (1 - 1 / (bkzNGS 1024 38 : ℝ)) ^ 1880 ≤ ((49 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 188) (T := 1880) (by omega)
      (rLog := 349 / 65536) (cT_hi := 49 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 38) (T := 1880) (gammaNum := 46743083552) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_38
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 49 / 1048576) (by norm_num) hcT
    10 5 (by omega) (402521 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms target_blich_dim1024_beta32_gs

theorem betaCertBlich_46 : BetaCertBlich 46 (44981 / 1048576) (22053 / 2048) := by
  have hmuLo : ((719691 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 46 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 46 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 46 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_47 : BetaCertBlich 47 (355233 / 8388608) (5711 / 512) := by
  have hmuLo : ((710461 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 47 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 47 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 47 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_48 : BetaCertBlich 48 (350759 / 8388608) (11821 / 1024) := by
  have hmuLo : ((701513 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 48 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 48 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 48 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
theorem betaCertBlich_49 : BetaCertBlich 49 (173209 / 4194304) (191 / 16) := by
  have hmuLo : ((692829 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 49 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 49 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 49 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-! ## Section 7: Exact Half-Dimension Gauss–Seidel Contraction `gsRho` (`(k - β) / (k - 1)` for `k ≤ 2β`) -/

/-- Exact real Gauss–Seidel contraction factor per BKZ tour:
equals `(k - β) / (k - 1)` when `k ≤ 2 * β` (using the exact boundary maximum `w_β = β * (k - β)`
of the parabolic martingale weight on `[β, k]`), and `k^2 / (4 * β * (β - 1) + k^2)` otherwise. -/
noncomputable def gsRho (k β : Nat) : ℝ :=
  if k ≤ 2 * β then
    ((k : ℝ) - (β : ℝ)) / ((k : ℝ) - 1)
  else
    ((k : ℝ) * (k : ℝ)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ))

theorem gsRho_nonneg {k β : Nat} (hβ : 2 ≤ β) (hβk : β < k) : 0 ≤ gsRho k β := by
  unfold gsRho
  have hk_r : (β : ℝ) < (k : ℝ) := by exact_mod_cast hβk
  have hβ_r : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  split_ifs
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg (by positivity) (by nlinarith)

theorem gsRho_mono_left {k₁ k₂ β : Nat} (hβ : 2 ≤ β) (hβk₁ : β < k₁) (hk : k₁ ≤ k₂) :
    gsRho k₁ β ≤ gsRho k₂ β := by
  unfold gsRho
  have hβ_r : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hk₁_r : (β : ℝ) < (k₁ : ℝ) := by exact_mod_cast hβk₁
  have hk₁₂ : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  by_cases h1 : k₁ ≤ 2 * β
  · rw [ite_eq_left h1]
    by_cases h2 : k₂ ≤ 2 * β
    · rw [ite_eq_left h2]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [ite_eq_right h2]
      have hden2 : (0 : ℝ) < 4 * (β : ℝ) * ((β : ℝ) - 1) + (k₂ : ℝ) * (k₂ : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (by linarith) hden2]
      have hsq : 4 * (β : ℝ) * ((k₁ : ℝ) - (β : ℝ)) ≤ (k₁ : ℝ) * (k₁ : ℝ) := by
        nlinarith [sq_nonneg ((k₁ : ℝ) - 2 * (β : ℝ))]
      have hdiff : 0 ≤ ((β : ℝ) - 1) * ((k₂ : ℝ) * (k₂ : ℝ) - 4 * (β : ℝ) * ((k₁ : ℝ) - (β : ℝ))) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
  · have h2 : ¬ (k₂ ≤ 2 * β) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have hden1 : (0 : ℝ) < 4 * (β : ℝ) * ((β : ℝ) - 1) + (k₁ : ℝ) * (k₁ : ℝ) := by nlinarith
    have hden2 : (0 : ℝ) < 4 * (β : ℝ) * ((β : ℝ) - 1) + (k₂ : ℝ) * (k₂ : ℝ) := by nlinarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hdiff : 0 ≤ 4 * (β : ℝ) * ((β : ℝ) - 1) * ((k₂ : ℝ) * (k₂ : ℝ) - (k₁ : ℝ) * (k₁ : ℝ)) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    linarith

theorem martingaleWeight_gsRho_step_le {k β i : Nat} (hβ : 2 ≤ β) (hβk : β < k)
    (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    (1 - 1 / (s : ℝ)) * gsRho k β * martingaleWeight k (i - 1) +
      (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) ≤
      gsRho k β * martingaleWeight k i := by
  intro s
  have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hβ_r : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hk_r : (β : ℝ) < (k : ℝ) := by exact_mod_cast hβk
  have hρ_nn : 0 ≤ gsRho k β := gsRho_nonneg hβ hβk
  have hdrift := martingaleWeight_drift (k := k) (β := β) (i := i) hβ hi1 hik
  have hkey : (1 - gsRho k β) * martingaleWeight k (i - 1 + s) ≤
      gsRho k β * (s : ℝ) * ((s : ℝ) - 1) := by
    by_cases hfull : i - 1 + β ≤ k
    · have hs_eq : s = β := by dsimp only [s, blockLen]; omega
      rw [hs_eq]
      unfold gsRho
      by_cases h2β : k ≤ 2 * β
      · rw [ite_eq_left h2β]
        have h2β_r : (k : ℝ) ≤ 2 * (β : ℝ) := by exact_mod_cast h2β
        have hr_ge : (β : ℝ) ≤ ((i - 1 + β : Nat) : ℝ) := by exact_mod_cast (by omega : β ≤ i - 1 + β)
        have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hw_le : martingaleWeight k (i - 1 + β) ≤ (β : ℝ) * ((k : ℝ) - (β : ℝ)) := by
          unfold martingaleWeight
          rw [Nat.cast_sub hfull]
          nlinarith
        have h1m : 1 - ((k : ℝ) - (β : ℝ)) / ((k : ℝ) - 1) = ((β : ℝ) - 1) / ((k : ℝ) - 1) := by
          field_simp [hkm1.ne']; ring
        rw [h1m]
        have hmul := mul_le_mul_of_nonneg_left hw_le
          (div_nonneg (by linarith : (0 : ℝ) ≤ (β : ℝ) - 1) hkm1.le)
        have hrhs : (((β : ℝ) - 1) / ((k : ℝ) - 1)) * ((β : ℝ) * ((k : ℝ) - (β : ℝ))) =
            (((k : ℝ) - (β : ℝ)) / ((k : ℝ) - 1)) * (β : ℝ) * ((β : ℝ) - 1) := by
          field_simp [hkm1.ne']
        linarith
      · rw [ite_eq_right h2β]
        have hden : (0 : ℝ) < 4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ) := by nlinarith
        have hw_le : 4 * martingaleWeight k (i - 1 + β) ≤ (k : ℝ) * (k : ℝ) := by
          unfold martingaleWeight
          rw [Nat.cast_sub hfull]
          nlinarith [sq_nonneg ((k : ℝ) - 2 * ((i - 1 + β : Nat) : ℝ))]
        have h1m : 1 - ((k : ℝ) * (k : ℝ)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ)) =
            (4 * (β : ℝ) * ((β : ℝ) - 1)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ)) := by
          rw [one_sub_div hden.ne']; ring
        rw [h1m]
        have hmul := mul_le_mul_of_nonneg_left hw_le
          (div_nonneg (by nlinarith : (0 : ℝ) ≤ (β : ℝ) * ((β : ℝ) - 1)) hden.le)
        have hlhs : ((4 * (β : ℝ) * ((β : ℝ) - 1)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ))) *
              martingaleWeight k (i - 1 + β) =
            (((β : ℝ) * ((β : ℝ) - 1)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ))) *
              (4 * martingaleWeight k (i - 1 + β)) := by
          field_simp [hden.ne']
        have hrhs : (((β : ℝ) * ((β : ℝ) - 1)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ))) *
              ((k : ℝ) * (k : ℝ)) =
            (((k : ℝ) * (k : ℝ)) / (4 * (β : ℝ) * ((β : ℝ) - 1) + (k : ℝ) * (k : ℝ))) *
              (β : ℝ) * ((β : ℝ) - 1) := by
          field_simp [hden.ne']
        linarith
    · have htail : i - 1 + s = k := by dsimp only [s, blockLen]; omega
      rw [htail, martingaleWeight_full, mul_zero]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      exact mul_nonneg (mul_nonneg hρ_nn hs_pos.le) (by linarith)
  have hdiff_eq :
      gsRho k β * martingaleWeight k i -
        ((1 - 1 / (s : ℝ)) * gsRho k β * martingaleWeight k (i - 1) +
          (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) =
      gsRho k β *
        (martingaleWeight k i - (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) -
          (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) +
      (gsRho k β * (s : ℝ) * ((s : ℝ) - 1) - (1 - gsRho k β) * martingaleWeight k (i - 1 + s)) / (s : ℝ) -
      gsRho k β * ((s : ℝ) - 1) := by
    field_simp [hs_pos.ne']; ring
  rw [hdrift] at hdiff_eq
  have hterm_nn : 0 ≤ (gsRho k β * (s : ℝ) * ((s : ℝ) - 1) -
      (1 - gsRho k β) * martingaleWeight k (i - 1 + s)) / (s : ℝ) :=
    div_nonneg (by linarith) hs_pos.le
  linarith

private theorem bkzTourPrefixRel_inv_blich_gs_rho {k β : Nat} (gRat : Nat → Rat)
    {hβ : 2 ≤ β} (hβk : β < k)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := gsRho k β * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := gsRho k β * c
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_blich gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c' * martingaleWeight k m :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * gsRho k β * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              gsRho k β * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_gsRho_step_le (k := k) (β := β) (i := m + 1) hβ hβk (Nat.succ_pos m) (by omega)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c'] at hcomb1 ⊢
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m + gsRho k β * c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * gsRho k β * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) + c * (gsRho k β * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) + gsRho k β * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_contraction_blich_gs_rho {k β : Nat} (gRat : Nat → Rat)
    {hβ : 2 ≤ β} (hβk : β < k)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤ gBar gRat k β r + (gsRho k β * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact (bkzTourPrefixRel_inv_blich_gs_rho gRat hβk hg hgb_pos htour hind c hc hinit).1 r (by omega)

private theorem bkzRunRel_gTilde_le_blich_gs_rho {k β : Nat} (gRat : Nat → Rat)
    {hβ : 2 ≤ β} (hβk : β < k)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r + (gsRho k β ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ gsRho k β ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (gsRho_nonneg hβ hβk) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRel_independent hprev hind
    have hstep := bkzTourRel_contraction_blich_gs_rho gRat hβk hg hgb_pos htour hindT _ hc_nn (ih hind) r hr
    have hpow : gsRho k β * (gsRho k β ^ T * lllLogSlope δ) = gsRho k β ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRel_independent hprev hind
    have hfp := (bkzTourRel_fixedPoint_gTilde_le_blich gRat (hk := by omega) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn : 0 ≤ (gsRho k β ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg (mul_nonneg (pow_nonneg (gsRho_nonneg hβ hβk) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

/-- Sharp Gauss–Seidel closed-form BKZ Hermite length factor bound using `gsRho`. -/
noncomputable def bkzHermiteBoundGSRho (gammaBarRat : Nat → Rat) (δ : Rat)
    (k β T : Nat) : ℝ :=
  if k = 1 then
    1
  else if k ≤ β then
    Real.sqrt (gammaBarRat k : ℝ)
  else
    Real.exp
      ((((k : ℝ) - 1) * muBeta gammaBarRat β +
        dBeta gammaBarRat β / (k : ℝ) +
        ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ) / 2)

theorem bkzRunRel_hermiteShortVector_blich_gs_rho
    {n k β : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {T : Nat} (hT : 1 ≤ T)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBoundGSRho gammaBarRatBlich δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich_le_rat s (by omega) (hsβ.trans hβ49)
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatBlich_pos_real s (by omega) (hsβ.trans hβ49)
  have hgb_beta : (1 : ℝ) ≤ (gammaBarRatBlich β : ℝ) :=
    gammaBarRatBlich_ge_one_real β (by omega) hβ49
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBoundGSRho] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGSRho, hk1, hkβ] using hgk
        have hgb_k_pos : (0 : ℝ) < (gammaBarRatBlich k : ℝ) := hgb_pos k hk2 hkβ
        have hdet_pow :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) hfix (bkzRunRel_independent hprev hind0)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hpow_rhs :
            ((gammaBarRatBlich k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hk_ne, Real.rpow_one]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlich k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_k_pos.le]
          by_contra hgt; push Not at hgt
          have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
          linarith
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hgt : β < k := Nat.lt_of_not_ge hkβ
        have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
                dBeta gammaBarRatBlich β / (k : ℝ) +
                ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGSRho, hk1, hkβ] using hgk
        set B : ℝ := ((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
          dBeta gammaBarRatBlich β / (k : ℝ) +
          ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ
        have hg1 := bkzRunRel_gTilde_le_blich_gs_rho gammaBarRatBlich hgt hg hgb_pos hgb_beta hrun hind0 1 hk
        have hmw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
          unfold martingaleWeight
          have hcast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
          simp only [Nat.cast_one, one_mul, hcast]
        have hgbar1 : gBar gammaBarRatBlich k β 1 =
            ((k : ℝ) - 1) * muBeta gammaBarRatBlich β + dBeta gammaBarRatBlich β / (k : ℝ) := by
          have h1lt : 1 < k := by omega
          simp [gBar, h1lt, hmw1]
          ring
        have hg1_B : gTilde bOut 1 hk ≤ B := by
          rw [hgbar1, hmw1] at hg1
          dsimp only [B]; linarith
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hg1_B
          simp only [Nat.cast_one] at hg1_B
          linarith
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

theorem bkzHermiteBoundGSRho_blich_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ49 : β ≤ 49) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCertBlich β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : gsRho n β ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlich β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBoundGSRho gammaBarRatBlich δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBoundGSRho
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := (gammaBarRatBlich_mono hk1 hkβ hβ49).trans hsmall
      have hsq_real : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gammaBarRatBlich k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hcf_k_le_n : gsRho k β ≤ gsRho n β := gsRho_mono_left hβ hgt hkn
      have hcf_pow_le : gsRho k β ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (gsRho_nonneg hβ hgt) hcf_k_le_n T).trans hcT
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hprod_le : gsRho k β ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
        mul_le_mul hcf_pow_le hslope_le (lllLogSlope_nonneg hδ hδ') (by exact_mod_cast hcT_nn)
      have hstep1 :
          (((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ) ≤
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gammaBarRatBlich β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]; exact mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2_le : dBeta gammaBarRatBlich β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi (Nat.cast_nonneg _)
        have h3_le : ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ ≤
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          rw [← hkm1_cast, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le hkm1_nn
        linarith
      have hstep2 :
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) ≤
          (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
        have hnm1_cast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hkm1_cast, hnm1_cast]
        have hdiff_eq :
            (((n : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) -
            (((k : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) =
            ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
          field_simp [hk_pos.ne', hn_pos.ne']; ring
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hd_le : (dHi : ℝ) ≤ ((k : ℝ) * (n : ℝ)) * (muHi : ℝ) := by
          have hmono_real : (dHi : ℝ) ≤ ((((β + 1) * n : Nat) : ℝ)) * (muHi : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hmono
            simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
          have hkn_ge : ((((β + 1) * n : Nat) : ℝ)) ≤ (k : ℝ) * (n : ℝ) := by
            have hnat : (β + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
            have hc : ((((β + 1) * n : Nat) : ℝ)) ≤ ((k * n : Nat) : ℝ) := by exact_mod_cast hnat
            simpa only [Nat.cast_mul] using hc
          have hmu_nn : (0 : ℝ) ≤ (muHi : ℝ) := by exact_mod_cast hbc.hmuHi_nn
          exact hmono_real.trans (mul_le_mul_of_nonneg_right hkn_ge hmu_nn)
        have hd_div : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) :=
          (div_le_iff₀ hkn_pos).mpr (by linarith)
        have hextra_nn : (0 : ℝ) ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          have hc1 : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
          have hc2 : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
          positivity
        have hprod_nn :
            (0 : ℝ) ≤ ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) :=
          mul_nonneg hnk_nn (by linarith)
        linarith
      have harg_le_xHi :
          ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
            dBeta gammaBarRatBlich β / (k : ℝ) +
            ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ) / 2) ≤ (xHi : ℝ) := by
        have hx_real :
            ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have h1 : (0 : Rat) ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
            ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 := by
          have hmu := hbc.hmuHi_nn
          have hd := hbc.hdHi_nn
          positivity
        exact h1.trans hx_ge
      have hexp_real : (expUpperRat m p xHi : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
        simpa only [Rat.cast_div, Rat.cast_natCast] using hc
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β +
              dBeta gammaBarRatBlich β / (k : ℝ) +
              ((k : ℝ) - 1) * gsRho k β ^ T * lllLogSlope δ) / 2)
            ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le_xHi
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := hexp_real

#print axioms target_blich_dim1024_beta38_gs
#print axioms bkzRunRel_hermiteShortVector_blich_gs_rho

/-! ## Section 8: Exact Finite-Tour Gauss–Seidel Vector Recurrence (`gsIterList`, scale `2^24`)

Tracks the exact `T`-tour Gauss–Seidel linear operator
`g'_i = (1 - 1/s_i) g'_{i-1} + (1/s_i) g_{i-1+s_i} + ln(γ̄_{s_i})`
directly on a `2^24`-scaled `Nat` vector (zero `gBar`/`dBeta`/`gsRho` relaxation loss).
For `dim-64`, `BKZ-49` (`T = 4`) breaks the `4.000` barrier down to `γ = 3.9551` (`39551/10000`)
while cutting tours from `7` to `4` (`W ≈ 6.45 × 10^{76}`). -/

/-- Rational upper bounds on `2^24 * ln(gammaBarRatBlich s)` for `2 ≤ s ≤ 49`. -/
def lnGbBlichNat : Nat → Nat
  | 2 => 4052786 | 3 => 5856442 | 4 => 7454137 | 5 => 8890520 | 6 => 10196673 | 7 => 11395517
  | 8 => 12503952 | 9 => 13535288 | 10 => 14500024 | 11 => 15406597 | 12 => 16261784 | 13 => 17071422
  | 14 => 17840248 | 15 => 18572330 | 16 => 19271086 | 17 => 19939600 | 18 => 20580377 | 19 => 21195777
  | 20 => 21787706 | 21 => 22358045 | 22 => 22908260 | 23 => 23439800 | 24 => 23953929 | 25 => 24451793
  | 26 => 24934397 | 27 => 25402658 | 28 => 25857449 | 29 => 26299537 | 30 => 26729626 | 31 => 27148366
  | 32 => 27556357 | 33 => 27954123 | 34 => 28342212 | 35 => 28721103 | 36 => 29091181 | 37 => 29452866
  | 38 => 29806578 | 39 => 30152624 | 40 => 30491378 | 41 => 30823106 | 42 => 31148115 | 43 => 31466664
  | 44 => 31779050 | 45 => 32085478 | 46 => 32386167 | 47 => 32681346 | 48 => 32971234 | 49 => 33255990
  | _ => 0

private def gammaBarBlichNum : Nat → Nat
  | 2 => 127324 | 3 => 141775 | 4 => 155940 | 5 => 169879 | 6 => 183633 | 7 => 197235
  | 8 => 210706 | 9 => 224065 | 10 => 237327 | 11 => 250504 | 12 => 263604 | 13 => 276637
  | 14 => 289609 | 15 => 302526 | 16 => 315392 | 17 => 328213 | 18 => 340991 | 19 => 353731
  | 20 => 366434 | 21 => 379105 | 22 => 391744 | 23 => 404354 | 24 => 416937 | 25 => 429495
  | 26 => 442029 | 27 => 454540 | 28 => 467030 | 29 => 479500 | 30 => 491951 | 31 => 504384
  | 32 => 516800 | 33 => 529199 | 34 => 541583 | 35 => 553953 | 36 => 566308 | 37 => 578649
  | 38 => 590978 | 39 => 603294 | 40 => 615599 | 41 => 627892 | 42 => 640174 | 43 => 652445
  | 44 => 664707 | 45 => 676959 | 46 => 689201 | 47 => 701434 | 48 => 713659 | 49 => 725875
  | _ => 100000

private theorem gammaBarRatBlich_eq_num {s : Nat} (hs2 : 2 ≤ s) (hs49 : s ≤ 49) :
    gammaBarRatBlich s = (gammaBarBlichNum s : Rat) / 100000 := by
  interval_cases s <;> norm_num [gammaBarRatBlich, gammaBarBlichNum]

private def expLower6Num (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6Den : Nat := 720 * 67108864 ^ 6

private theorem expLower6_eq (n : Nat) :
    ((expLower6Num n : Rat) / (expLower6Den : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6Num expLower6Den expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbBlichCheck (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 49 then
    decide (gammaBarBlichNum s * expLower6Den ^ 4 ≤ 100000 * expLower6Num (lnGbBlichNat s) ^ 4)
  else true

private theorem lnGbBlichCheck_all : (List.range 50).all lnGbBlichCheck = true := by decide

theorem lnGbBlichNat_spec {s : Nat} (hs2 : 2 ≤ s) (hs49 : s ≤ 49) :
    Real.log (gammaBarRatBlich s : ℝ) ≤ (lnGbBlichNat s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbBlichCheck_all s (List.mem_range.mpr (by omega))
  unfold lnGbBlichCheck at hchk
  have hcond : 2 ≤ s ∧ s ≤ 49 := ⟨hs2, hs49⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hNat : gammaBarBlichNum s * expLower6Den ^ 4 ≤ 100000 * expLower6Num (lnGbBlichNat s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatBlich s ≤ (expLowerRat 7 ((lnGbBlichNat s : Rat) / 67108864)) ^ 4 := by
    rw [gammaBarRatBlich_eq_num hs2 hs49, ← expLower6_eq, div_pow]
    have hden_e : (0 : Rat) < ((expLower6Den : Rat) ^ 4) := by
      have : 0 < expLower6Den := by unfold expLower6Den; positivity
      positivity
    rw [div_le_div_iff₀ (by norm_num) hden_e]
    have hQ' : ((gammaBarBlichNum s * expLower6Den ^ 4 : Nat) : Rat) ≤
        ((100000 * expLower6Num (lnGbBlichNat s) ^ 4 : Nat) : Rat) := by
      exact_mod_cast hNat
    push_cast at hQ' ⊢
    linarith
  have hy_nn : (0 : Rat) ≤ (lnGbBlichNat s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbBlichNat s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbBlichNat s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbBlichNat s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbBlichNat s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbBlichNat s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  have hQR : (gammaBarRatBlich s : ℝ) ≤ ((expLowerRat 7 ((lnGbBlichNat s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatBlich s : ℝ) ≤ Real.exp ((lnGbBlichNat s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatBlich_pos_real s (by omega) hs49)).mpr hle

/-- Exact scaled-`Nat` single-tour Gauss–Seidel recurrence value at index `m`. -/
def gsTourVal (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
      if m + 1 < k then
        let stop := min (m + β) k
        let s := stop - m
        lnGbNat s + ((s - 1) * gsTourVal k β lnGbNat u m + u.getD stop 0 + (s - 1)) / s
      else 0

/-- Linear-time `O(k)` builder for `[v_m, v_{m-1}, ..., v_0]`. -/
def gsTourBuild (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) : Nat → List Nat
  | 0 => [0]
  | m + 1 =>
      let acc := gsTourBuild k β lnGbNat u m
      let prev := acc.headD 0
      let cur :=
        if m + 1 < k then
          let stop := min (m + β) k
          let s := stop - m
          lnGbNat s + ((s - 1) * prev + u.getD stop 0 + (s - 1)) / s
        else 0
      cur :: acc

/-- Linear-time `O(k)` single-tour Gauss–Seidel list `[v_0, v_1, ..., v_k]`. -/
def gsTourList (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) : List Nat :=
  (gsTourBuild k β lnGbNat u k).reverse

/-- Initial LLL parabolic upper bound list `[c0Nat * r * (k - r) | r = 0..k]`. -/
def gsInitList (k c0Nat : Nat) : List Nat :=
  (List.range (k + 1)).map (fun r => c0Nat * (r * (k - r)))

/-- `T`-tour exact scaled-`Nat` Gauss–Seidel vector iteration. -/
def gsIterList (k β c0Nat : Nat) (lnGbNat : Nat → Nat) : Nat → List Nat
  | 0 => gsInitList k c0Nat
  | t + 1 => gsTourList k β lnGbNat (gsIterList k β c0Nat lnGbNat t)

private theorem gsTourBuild_length (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m, (gsTourBuild k β lnGbNat u m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [gsTourBuild, gsTourBuild_length k β lnGbNat u m]

private theorem gsTourBuild_headD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m, (gsTourBuild k β lnGbNat u m).headD 0 = gsTourVal k β lnGbNat u m
  | 0 => rfl
  | m + 1 => by
      simp only [gsTourBuild, List.headD_cons, gsTourBuild_headD k β lnGbNat u m, gsTourVal]

private theorem gsTourBuild_reverse_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m r, r ≤ m → (gsTourBuild k β lnGbNat u m).reverse.getD r 0 = gsTourVal k β lnGbNat u r
  | 0, r, hr => by
      have : r = 0 := by omega
      subst this; rfl
  | m + 1, r, hr => by
      have hlen : (gsTourBuild k β lnGbNat u m).reverse.length = m + 1 := by
        rw [List.length_reverse, gsTourBuild_length]
      have hrev : (gsTourBuild k β lnGbNat u (m + 1)).reverse =
          (gsTourBuild k β lnGbNat u m).reverse ++ [gsTourVal k β lnGbNat u (m + 1)] := by
        simp only [gsTourBuild, List.reverse_cons, gsTourBuild_headD, gsTourVal]
      rw [hrev]
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (gsTourBuild k β lnGbNat u m).reverse.length ≤ m + 1), hlen]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < (gsTourBuild k β lnGbNat u m).reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using gsTourBuild_reverse_getD k β lnGbNat u m r (by omega)

private theorem gsTourList_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) {r : Nat} (hr : r ≤ k) :
    (gsTourList k β lnGbNat u).getD r 0 = gsTourVal k β lnGbNat u r :=
  gsTourBuild_reverse_getD k β lnGbNat u k r hr

private theorem gsInitList_getD (k c0Nat : Nat) {r : Nat} (hr : r ≤ k) :
    (gsInitList k c0Nat).getD r 0 = c0Nat * (r * (k - r)) := by
  unfold gsInitList
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : r < k + 1)]

private theorem bkzTourPrefixRel_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {m : Nat} {hm : m ≤ k - 1} {changed : Bool}
    (hpref : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b1 changed)
    (hind : b0.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b0 r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    (∀ r (hr : r ≤ m), gTilde b1 r (by omega) ≤ (gsTourVal k β lnGbBlichNat u r : ℝ) / 16777216) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich_le_rat s (by omega) (hsβ.trans hβ49)
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatBlich_pos_real s (by omega) (hsβ.trans hβ49)
  induction hpref with
  | zero b0 =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gsTourVal]
  | @succ m hm b0 b_m b_next chPrev chStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := stop - m
        have hs_eq : s = blockLen k β (m + 1) := by dsimp only [s, stop, blockLen]; omega
        have hs2 : 2 ≤ s := by dsimp only [s, stop]; omega
        have hsβ : s ≤ β := by dsimp only [s, stop]; omega
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstep_gt := bkzStepRel_gTilde_le_blich gammaBarRatBlich hstep hb_m_ind
          (hg (blockLen k β (m + 1)) (by omega) (by omega))
          (hgb_pos (blockLen k β (m + 1)) (by omega) (by omega))
        rw [← hs_eq] at hstep_gt
        have hleft : gTilde b_m m (by omega) ≤ (gsTourVal k β lnGbBlichNat u m : ℝ) / 16777216 :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤ (u.getD stop 0 : ℝ) / 16777216 := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hln : Real.log (gammaBarRatBlich s : ℝ) ≤ (lnGbBlichNat s : ℝ) / 16777216 :=
          lnGbBlichNat_spec hs2 (hsβ.trans hβ49)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hdiv_nat : (s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 ≤
            s * (((s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 + (s - 1)) / s) := by
          set N := (s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0
          have hdm := Nat.div_add_mod (N + (s - 1)) s
          have hmod : (N + (s - 1)) % s ≤ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
          omega
        have hdiv_real :
            ((s - 1 : Nat) : ℝ) * (gsTourVal k β lnGbBlichNat u m : ℝ) + (u.getD stop 0 : ℝ) ≤
              (s : ℝ) * ((((s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) := by
          exact_mod_cast hdiv_nat
        have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
        rw [hsm1] at hdiv_real
        have hfrac :
            (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbBlichNat u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) ≤
            ((((s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) / 16777216 := by
          have hdiv_s : (((s : ℝ) - 1) * (gsTourVal k β lnGbBlichNat u m : ℝ) + (u.getD stop 0 : ℝ)) / (s : ℝ) ≤
              ((((s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) :=
            (div_le_iff₀ hs_pos).mpr (by linarith)
          have heq :
              (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbBlichNat u m : ℝ) / 16777216) +
                (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) =
              ((((s : ℝ) - 1) * (gsTourVal k β lnGbBlichNat u m : ℝ) + (u.getD stop 0 : ℝ)) / (s : ℝ)) / 16777216 := by
            field_simp [hs_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right hdiv_s (by norm_num)
        have hval : gsTourVal k β lnGbBlichNat u (m + 1) =
            lnGbBlichNat s + ((s - 1) * gsTourVal k β lnGbBlichNat u m + u.getD stop 0 + (s - 1)) / s := by
          simp only [gsTourVal, show m + 1 < k by omega, ↓reduceIte, stop, s]
        rw [hval, Nat.cast_add, add_div]
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    ∀ r (hr : r ≤ k), gTilde b' r hr ≤ ((gsTourList k β lnGbBlichNat u).getD r 0 : ℝ) / 16777216 := by
  intro r hr
  rw [gsTourList_getD k β lnGbBlichNat u hr]
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega)]; positivity
  · exact (bkzTourPrefixRel_gsVec_le (hk := hk) hβ49 htour hind u hinit).1 r (by omega)

private theorem bkzRunRel_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ (99 / 100) (by norm_num) (by norm_num) b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k), gTilde bOut r hr ≤
      ((gsIterList k β 2525888 lnGbBlichNat T).getD r 0 : ℝ) / 16777216 := by
  induction hrun with
  | zero b0 =>
    intro r hr
    rw [gsIterList, gsInitList_getD k 2525888 hr]
    have hind0 := Hex.lllNative_independent b0 (99 / 100) (by norm_num) (by norm_num) (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 (99 / 100) (by norm_num) (by norm_num) (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 (by norm_num) (by norm_num) hred0 r hr
    have hslope : lllLogSlope (99 / 100) ≤ (2525888 : ℝ) / 16777216 := by
      have h := lllLogSlope_99_100_le
      have hcast : ((39467 / 131072 : Rat) : ℝ) / 2 = (2525888 : ℝ) / 16777216 := by norm_num
      linarith
    have hmw : martingaleWeight k r = ((r * (k - r) : Nat) : ℝ) := by
      unfold martingaleWeight; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_right hslope (martingaleWeight_nonneg k r)
    have hrhs : ((2525888 : ℝ) / 16777216) * martingaleWeight k r =
        (((2525888 * (r * (k - r)) : Nat) : ℝ) / 16777216) := by
      rw [hmw]; push_cast; ring
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    have hindT := bkzRunRel_independent hprev hind
    exact bkzTourRel_gsVec_le (hk := hk) hβ49 htour hindT _ (ih hind)
  | @earlyExit t T b0 bOut hprev hlt hfix ih =>
    have hindOut := bkzRunRel_independent hprev hind
    have hiter : ∀ d, ∀ r (hr : r ≤ k),
        gTilde bOut r hr ≤ ((gsIterList k β 2525888 lnGbBlichNat (t + d)).getD r 0 : ℝ) / 16777216 := by
      intro d
      induction d with
      | zero => simpa using ih hind
      | succ d ihd =>
        intro r hr
        rw [Nat.add_succ, gsIterList]
        exact bkzTourRel_gsVec_le (hk := hk) hβ49 hfix hindOut _ ihd r hr
    simpa [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using hiter (T - t)

/-- **Exact Finite-Tour Gauss–Seidel Vector `HermiteShortVector` Theorem** (`δ = 99/100`, `β ≤ 49`):
eliminates `gBar`/`dBeta`/`gsRho` relaxation slack completely by propagating the `2^24`-scaled
exact `T`-tour Gauss–Seidel recurrence `gsIterList` across all `k ∈ [β + 1, n]`. -/
theorem bkzRunRel_hermiteShortVector_blich_gs_vec
    {n k β : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {T : Nat} (hT : 1 ≤ T) (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlich β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (m p : Nat) (hm : 0 < m) (xHiNum : Nat)
    (hvec : (List.range (n + 1)).all (fun j =>
      if β < j then decide ((gsIterList j β 2525888 lnGbBlichNat T).getD 1 0 ≤ 512 * xHiNum)
      else true) = true)
    (hx_le : (xHiNum : Rat) / 65536 ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p ((xHiNum : Rat) / 65536) ≤ (gammaNum : Rat) / (gammaDen : Rat))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · by_cases hk1 : k = 1
    · have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
        rw [le_div_iff₀ hdenR, one_mul]; exact_mod_cast hdim1
      have hd1 : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) =
          (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        subst hk1; simp
      exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
        (by norm_num) (by rw [one_pow, one_mul]; exact hd1.le) h1
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsq := (gammaBarRatBlich_mono hk hkβ hβ49).trans hsmall
        have hsq_real : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hsq
          simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
        have hsmall_real : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          calc
            Real.sqrt (gammaBarRatBlich k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hsq_real
            _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq (by positivity)
        have hgb_k_pos : (0 : ℝ) < (gammaBarRatBlich k : ℝ) :=
          gammaBarRatBlich_pos_real k hk (hkβ.trans hβ49)
        have hgb_le : min (gammaBar k) (gammaBarBlich k) ≤ (gammaBarRatBlich k : ℝ) :=
          min_gammaBar_blich_le_rat k hk (hkβ.trans hβ49)
        have hdet_pow :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              hgb_le htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              hgb_le hfix (bkzRunRel_independent hprev hind0)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hpow_rhs :
            ((gammaBarRatBlich k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hk_ne, Real.rpow_one]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlich k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_k_pos.le]
          by_contra hgt; push Not at hgt
          have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
          linarith
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall_real
      · have hgt : β < k := Nat.lt_of_not_ge hkβ
        have hchk := List.all_eq_true.mp hvec k (List.mem_range.mpr (by omega))
        simp only [hgt, ↓reduceIte] at hchk
        have hle_nat : (gsIterList k β 2525888 lnGbBlichNat T).getD 1 0 ≤ 512 * xHiNum :=
          of_decide_eq_true hchk
        have hg1 := bkzRunRel_gsVec_le (hk := hk2) hβ49 hrun hind0 1 hk
        have hB_le : (((gsIterList k β 2525888 lnGbBlichNat T).getD 1 0 : ℝ) / 16777216) / 2 ≤
            (((xHiNum : Rat) / 65536 : Rat) : ℝ) := by
          have hle_r : ((gsIterList k β 2525888 lnGbBlichNat T).getD 1 0 : ℝ) ≤ 512 * (xHiNum : ℝ) := by
            exact_mod_cast hle_nat
          push_cast; linarith
        set B : ℝ := ((gsIterList k β 2525888 lnGbBlichNat T).getD 1 0 : ℝ) / 16777216
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hg1
          simp only [Nat.cast_one] at hg1
          linarith
        have hexp_le' := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le'
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [mul_comm, Real.rpow_def_of_pos hdk_pos]
        rw [hexp_B, hexp_dk] at hexp_le'
        have hx_nn : (0 : Rat) ≤ (xHiNum : Rat) / 65536 := by positivity
        have hexp_real : (expUpperRat m p ((xHiNum : Rat) / 65536) : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
          simpa only [Rat.cast_div, Rat.cast_natCast] using hc
        have hgamma_le : Real.exp (B / 2) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
          (Real.exp_le_exp.mpr hB_le).trans ((exp_le_expUpperRat hx_nn m p hm hx_le).trans hexp_real)
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_pos _).le hexp_le' hgamma_le

#print axioms bkzRunRel_hermiteShortVector_blich_gs_vec

end HermiteSVP.Bkz
