/-
SPDX-License-Identifier: Apache-2.0

Self-contained pure-Mathlib (Lean v4.36.0) Cohn-Elkies linear programming bound for Hermite-SVP,
bridged directly to `HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`), together with a
Bessel-free proof of the Laguerre-Gaussian Fourier eigenfunction theorem via the Schwartz Laplacian
and explicit certified witnesses in all dimensions (`deg1`), dimension 4 (`123/100`), and
dimension 8 (`29/20`), both strictly beating the Blichfeldt bound.

Lattice Poisson summation, Fourier change of variables, and Gaussian/radial polynomial-Gaussian
Schwartz constructions are adapted from `TauCetiProject/TauCeti` (Apache 2.0, Copyright (c) 2026
The Tau Ceti contributors) and `google-deepmind/formal-papers`
(`PaperLib/Geometry/CohnElkies/PoissonBound.lean` and `RadialLaguerre.lean`, Apache 2.0),
rewritten to depend only on `AnthropicLattice.GramCore` and Mathlib v4.36.0.
-/
import Submission.AnthropicLattice.GramCore
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace HermiteSVP.AnthropicLattice.CohnElkies

open Complex Filter Finset MeasureTheory Module Set Topology UnitAddTorus
open scoped ContDiff FourierTransform LineDeriv Nat Polynomial Real RealInnerProductSpace SchwartzMap

/-! ## Section 1: Real-to-Complex Schwartz Embedding and Linear Fourier Change of Variables -/

section RealEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embed a real-valued Schwartz function into complex Schwartz space via `Complex.ofRealCLM`. -/
noncomputable def ofRealSchwartz (h : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  h.postcompCLM Complex.ofRealCLM

@[simp]
theorem ofRealSchwartz_apply (h : 𝓢(E, ℝ)) (x : E) :
    ofRealSchwartz h x = (h x : ℂ) := rfl

end RealEmbedding

section FourierChangeOfVariables

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real continuous linear automorphism `A : E ≃L[ℝ] E`. -/
theorem fourier_comp_equiv (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner : ∀ x : E,
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := fun x => by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have hcov := integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv
    (fun x : E => 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [← hcov]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    A.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hmap, integral_smul_measure]
  simp [abs_inv]

end FourierChangeOfVariables

/-! ## Section 2: Pure-Mathlib Lattice Poisson Summation on `EuclideanSpace ℝ (Fin n)` -/

section PoissonSummation

/-- Embed an integer vector `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

@[simp]
theorem intVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : intVec z i = (z i : ℝ) := rfl

@[simp]
theorem intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by
  ext i; simp [intVec]

theorem intVec_add {n : ℕ} (z w : Fin n → ℤ) : intVec (z + w) = intVec z + intVec w := by
  ext i; simp [intVec]

theorem intVec_neg {n : ℕ} (z : Fin n → ℤ) : intVec (-z) = -intVec z := by
  ext i; simp [intVec]

theorem intVec_injective {n : ℕ} : Function.Injective (intVec (n := n)) := by
  intro z w h
  ext i
  have hi : (z i : ℝ) = (w i : ℝ) := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact_mod_cast hi

theorem norm_sq_intVec {n : ℕ} (z : Fin n → ℤ) :
    ‖intVec z‖ ^ 2 = (squaredNorm z : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [squaredNorm, intVec]

theorem inner_intVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    ⟪x, intVec z⟫ = ∑ i : Fin n, x i * (z i : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, intVec, mul_comm]

private theorem summable_int_one_add_abs_sq_inv :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ 2)⁻¹) := by
    have hp : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun m => ?_
    push_cast
    ring_nf
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

private theorem summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  (summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))).2
    ⟨fun x => hg.mul_left (f x), by
      simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)⟩

private theorem summable_fin_prod (f : ℤ → ℝ) (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k) :
    ∀ n : ℕ, Summable (fun z : Fin n → ℤ => ∏ i : Fin n, f (z i))
  | 0 => (hasSum_single (0 : Fin 0 → ℤ) fun z hz => absurd (Subsingleton.elim z 0) hz).summable
  | n + 1 => by
    have ih := summable_fin_prod f hf hf0 n
    have hprod := summable_prod_mul_nonneg hf ih hf0 (fun z => Finset.prod_nonneg fun i _ => hf0 (z i))
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        invFun := fun z => (z 0, fun i => z i.succ)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun z => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have heq : (fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i : Fin n, f (p.2 i)) =
        ((fun z : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f (z i)) ∘ e) := by
      funext ⟨a, b⟩
      change f a * ∏ i : Fin n, f (b i) = ∏ i : Fin (n + 1), f (Fin.cons (α := fun _ => ℤ) a b i)
      rw [Fin.prod_univ_succ]
      simp
    rw [heq] at hprod
    exact e.summable_iff.mp hprod

private theorem summable_pi_prod_inv (n : ℕ) :
    Summable (fun z : Fin n → ℤ => ∏ i : Fin n, ((1 + |(z i : ℝ)|) ^ 2)⁻¹) :=
  summable_fin_prod (fun k => ((1 + |(k : ℝ)|) ^ 2)⁻¹) summable_int_one_add_abs_sq_inv
    (fun _ => by positivity) n

private theorem summable_one_add_norm_intVec_pow_inv (n : ℕ) :
    Summable (fun z : Fin n → ℤ => ((1 + ‖intVec z‖) ^ (2 * n))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) (summable_pi_prod_inv n)
  have hle : ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2 ≤ (1 + ‖intVec z‖) ^ (2 * n) := by
    calc ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2
        ≤ ∏ _i : Fin n, (1 + ‖intVec z‖) ^ 2 := by
          gcongr with i
          simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      _ = ((1 + ‖intVec z‖) ^ 2) ^ n := by simp
      _ = (1 + ‖intVec z‖) ^ (2 * n) := by rw [← pow_mul]
  have hpos : 0 < ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2 :=
    Finset.prod_pos fun _ _ => by positivity
  calc ((1 + ‖intVec z‖) ^ (2 * n))⁻¹
      ≤ (∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2)⁻¹ := inv_anti₀ hpos hle
    _ = ∏ i : Fin n, ((1 + |(z i : ℝ)|) ^ 2)⁻¹ :=
        (Finset.prod_inv_distrib (s := Finset.univ) (f := fun i : Fin n => (1 + |(z i : ℝ)|) ^ 2)).symm

/-- Uniform summable domination of translates `z ↦ f (x + intVec z)` on a closed ball. -/
theorem exists_summable_forall_norm_intVec_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (R : ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧
      ∀ z : Fin n → ℤ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖f (x + intVec z)‖ ≤ u z := by
  set k := 2 * n
  obtain ⟨C, hC⟩ : ∃ C, ∀ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ k * ‖f y‖ ≤ C :=
    ⟨_, fun y => by
      simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  have hsum := summable_one_add_norm_intVec_pow_inv n
  refine ⟨fun z => C * (1 + max R 0) ^ k * ((1 + ‖intVec z‖) ^ k)⁻¹, hsum.mul_left _, ?_⟩
  intro z x hx
  rw [mem_closedBall_zero_iff] at hx
  have hR' : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
  have hpeetre : 1 + ‖intVec z‖ ≤ (1 + max R 0) * (1 + ‖x + intVec z‖) := by
    have htri := norm_sub_le (x + intVec z) x
    rw [add_sub_cancel_left] at htri
    nlinarith [norm_nonneg x, norm_nonneg (x + intVec z), le_max_right R 0]
  have hpos : 0 < (1 + ‖intVec z‖) ^ k := by positivity
  have hRk : 0 ≤ (1 + max R 0) ^ k := by positivity
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f (x + intVec z)‖ * (1 + ‖intVec z‖) ^ k
      ≤ ‖f (x + intVec z)‖ * ((1 + max R 0) ^ k * (1 + ‖x + intVec z‖) ^ k) := by
        rw [← mul_pow]; gcongr
    _ = (1 + max R 0) ^ k * ((1 + ‖x + intVec z‖) ^ k * ‖f (x + intVec z)‖) := by ring
    _ ≤ (1 + max R 0) ^ k * C := by gcongr; exact hC (x + intVec z)
    _ = C * (1 + max R 0) ^ k := mul_comm _ _

theorem summable_norm_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (v : EuclideanSpace ℝ (Fin n)) :
    Summable (fun z : Fin n → ℤ => ‖f (v + intVec z)‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f ‖v‖
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => hle z v (mem_closedBall_zero_iff.mpr le_rfl)) hu

theorem summable_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (v : EuclideanSpace ℝ (Fin n)) :
    Summable (fun z : Fin n → ℤ => f (v + intVec z)) :=
  (summable_norm_intVec f v).of_norm

theorem continuous_tsum_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => ∑' z : Fin n → ℤ, f (x + intVec z)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f (‖x₀‖ + 1)
  have hcontOn : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) => ∑' z : Fin n → ℤ, f (x + intVec z))
      (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun z => (f.continuous.comp (continuous_add_const _)).continuousOn) hu
      fun z x hx => hle z x <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- Coordinate reduction `ℝ^n → (ℝ/ℤ)^n = UnitAddTorus (Fin n)`. -/
private noncomputable def toTorus {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

private theorem isQuotientMap_toTorus (n : ℕ) : Topology.IsQuotientMap (toTorus (n := n)) := by
  have hpi : IsOpenQuotientMap (fun x : Fin n → ℝ => (fun i => (x i : UnitAddCircle) : UnitAddTorus (Fin n))) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact hpi.isQuotientMap.comp (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isQuotientMap

private theorem toTorus_eq_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    toTorus x = toTorus y ↔ ∃ z : Fin n → ℤ, x = y + intVec z := by
  constructor
  · intro h
    choose z hz using fun i => AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h i))
    refine ⟨z, ?_⟩
    ext i
    have hi := hz i
    simp only [zsmul_eq_mul, mul_one] at hi
    simp only [PiLp.add_apply, intVec_apply]
    linarith
  · rintro ⟨z, rfl⟩
    ext i
    simp [toTorus, intVec]

private theorem toTorus_add_intVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    toTorus (x + intVec z) = toTorus x :=
  toTorus_eq_iff.2 ⟨z, rfl⟩

private theorem mFourier_toTorus {n : ℕ} (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mFourier m (toTorus x) = 𝐞 ⟪x, intVec m⟫ := by
  rw [inner_intVec, mFourier, ContinuousMap.coe_mk, Real.fourierChar_apply]
  have hprod : ∏ i : Fin n, fourier (m i) (toTorus x i) =
      ∏ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [toTorus, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [hprod, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem mFourier_neg_toTorus {n : ℕ} (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mFourier (-m) (toTorus x) = 𝐞 (-⟪x, intVec m⟫) := by
  rw [mFourier_toTorus, intVec_neg, inner_neg_right]

private noncomputable def stdPeriodizationAux {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    C(EuclideanSpace ℝ (Fin n), ℂ) :=
  ⟨fun x => ∑' z : Fin n → ℤ, f (x + intVec z), continuous_tsum_intVec f⟩

private theorem factorsThrough_stdPeriodizationAux {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Function.FactorsThrough (stdPeriodizationAux f) (toTorus (n := n)) := fun x y h => by
  obtain ⟨z₀, rfl⟩ := toTorus_eq_iff.1 h
  dsimp only [stdPeriodizationAux, ContinuousMap.coe_mk]
  have heq : (fun z : Fin n → ℤ => f (y + intVec z₀ + intVec z)) =
      (fun z : Fin n → ℤ => f (y + intVec (z₀ + z))) := by
    ext z; rw [add_assoc, intVec_add]
  rw [heq]
  exact (Equiv.addLeft z₀).tsum_eq fun z => f (y + intVec z)

private noncomputable def stdPeriodization {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    C(UnitAddTorus (Fin n), ℂ) :=
  (isQuotientMap_toTorus n).lift
    (f := ⟨toTorus, (isQuotientMap_toTorus n).continuous⟩)
    (stdPeriodizationAux f) (factorsThrough_stdPeriodizationAux f)

private theorem stdPeriodization_toTorus {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    stdPeriodization f (toTorus x) = ∑' z : Fin n → ℤ, f (x + intVec z) :=
  DFunLike.congr_fun ((isQuotientMap_toTorus n).lift_comp
    (f := ⟨toTorus, (isQuotientMap_toTorus n).continuous⟩)
    (stdPeriodizationAux f) (factorsThrough_stdPeriodizationAux f)) x

private theorem mFourierCoeff_stdPeriodization {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (m : Fin n → ℤ) :
    mFourierCoeff (stdPeriodization f) m = 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m) := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let D := ZSpan.fundamentalDomain o.toBasis
  let coords : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving coords :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : coords ⁻¹' {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =ᵐ[volume] D := by
    have hcube : {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =ᵐ[volume]
        Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 := by
      have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
      simpa [Set.pi, volume_pi] using this
    have hset : coords ⁻¹' (Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1) = D := by
      ext x
      simp [coords, D, ZSpan.mem_fundamentalDomain, o]
    rw [← hset]
    exact hmp.quasiMeasurePreserving.preimage_ae_eq hcube
  -- Step 1: rewrite `mFourierCoeff` as a set integral over `D`.
  have hstep1 : mFourierCoeff (stdPeriodization f) m =
      ∫ x in D, mFourier (-m) (toTorus x) * ∑' z : Fin n → ℤ, f (x + intVec z) := by
    rw [mFourierCoeff_eq_integral _ m 0,
      ← hmp.setIntegral_preimage_emb coords.measurableEmbedding,
      setIntegral_congr_set hpre]
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ => ?_
    simp only [coords, MeasurableEquiv.toLp_symm_apply, smul_eq_mul]
    change mFourier (-m) (toTorus x) * stdPeriodization f (toTorus x) = _
    rw [stdPeriodization_toTorus]
  -- Step 2: swap integral over bounded `D` and `tsum`.
  have hD_bdd : Bornology.IsBounded D := ZSpan.fundamentalDomain_isBounded o.toBasis
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f R
  have hχ : Continuous fun x : EuclideanSpace ℝ (Fin n) => mFourier (-m) (toTorus x) :=
    (mFourier (-m)).continuous.comp (isQuotientMap_toTorus n).continuous
  have hint : ∀ z : Fin n → ℤ,
      Integrable (fun x => mFourier (-m) (toTorus x) * f (x + intVec z)) (volume.restrict D) :=
    fun z => ((hχ.mul (f.continuous.comp (continuous_add_const _))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hR
  have hsum_int : Summable fun z : Fin n → ℤ =>
      ∫ x in D, ‖mFourier (-m) (toTorus x) * f (x + intVec z)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun z => ?_) (hu.mul_right (volume.real D))
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
      (f := fun x => ‖mFourier (-m) (toTorus x) * f (x + intVec z)‖) (C := u z)
      hD_bdd.measure_lt_top fun x hx => by
        simpa [mFourier_neg_toTorus] using hle z x (hR hx)
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hbd
  have hstep2 : ∫ x in D, mFourier (-m) (toTorus x) * ∑' z : Fin n → ℤ, f (x + intVec z) =
      ∑' z : Fin n → ℤ, ∫ x in D, mFourier (-m) (toTorus x) * f (x + intVec z) := by
    simp_rw [← tsum_mul_left]
    exact (integral_tsum_of_summable_integral_norm hint hsum_int).symm
  -- Step 3: reassemble translates of `D` over `span ℤ (range o.toBasis)` into the full integral.
  let eL : (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range o.toBasis) :=
    ((o.toBasis.restrictScalars ℤ).equivFun.symm).toEquiv
  have heL_coe : ∀ z : Fin n → ℤ, ((eL z : Submodule.span ℤ (Set.range o.toBasis)) : EuclideanSpace ℝ (Fin n)) = intVec z := by
    intro z
    ext i
    have hrepr : o.repr ((eL z : Submodule.span ℤ (Set.range o.toBasis)) : EuclideanSpace ℝ (Fin n)) i = (z i : ℝ) := by
      rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
        ← Module.Basis.equivFun_apply]
      change ((o.toBasis.restrictScalars ℤ).equivFun
        ((o.toBasis.restrictScalars ℤ).equivFun.symm z) i : ℝ) = (z i : ℝ)
      rw [LinearEquiv.apply_symm_apply]
    simpa [o, intVec] using hrepr
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range o.toBasis)) (EuclideanSpace ℝ (Fin n)) volume :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (Set.range o.toBasis)).toAddSubgroup
      (EuclideanSpace ℝ (Fin n)) volume)
  rw [hstep1, hstep2, Real.fourier_eq,
    (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _
      ((Real.fourierIntegral_convergent_iff _).2 f.integrable),
    ← eL.tsum_eq]
  refine tsum_congr fun z => ?_
  refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ => ?_
  simp only [Submodule.vadd_def, vadd_eq_add, heL_coe, Circle.smul_def, smul_eq_mul,
    add_comm (intVec z) x]
  rw [← mFourier_neg_toTorus, toTorus_add_intVec]

/-- **Multidimensional Poisson summation formula on `ℤ^n`** for a complex-valued Schwartz function. -/
theorem poisson_summation_int {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑' z : Fin n → ℤ, f (v + intVec z) =
      ∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪v, intVec m⟫) := by
  have hcoeff : Summable (mFourierCoeff (stdPeriodization f)) := by
    have hsum : Summable (fun m : Fin n → ℤ => 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
      simpa [SchwartzMap.fourier_coe] using summable_intVec (𝓕 f) 0
    exact hsum.congr fun m => (mFourierCoeff_stdPeriodization f m).symm
  have h := hasSum_mFourier_series_apply_of_summable hcoeff (toTorus v)
  rw [stdPeriodization_toTorus] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [mFourierCoeff_stdPeriodization, mFourier_toTorus, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

/-- **Real-part lattice Poisson summation** for any real-valued Schwartz function `h` and any
real continuous linear automorphism `A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`:
`∑' z, h (A (intVec z)) = |det A|⁻¹ * ∑' m, (𝓕 h.ofRealSchwartz (A.symm† (intVec m))).re`. -/
theorem poisson_summation_linearEquiv {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∑' z : Fin n → ℤ, h (A (intVec z))) =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        ∑' m : Fin n → ℤ,
          (𝓕 (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ)
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re := by
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (ofRealSchwartz h)
  have hleft : Summable (fun z : Fin n → ℤ => g (intVec z)) := by
    simpa [zero_add] using summable_intVec g 0
  have hright : Summable (fun m : Fin n → ℤ => 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
    simpa [zero_add, SchwartzMap.fourier_coe] using summable_intVec (𝓕 g) 0
  have hpois := poisson_summation_int g 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpois
  have hre := congrArg Complex.reCLM hpois
  rw [Complex.reCLM.map_tsum hleft, Complex.reCLM.map_tsum hright] at hre
  have hlhs : (∑' z : Fin n → ℤ, Complex.reCLM (g (intVec z))) =
      ∑' z : Fin n → ℤ, h (A (intVec z)) := by
    refine tsum_congr fun z => ?_
    simp [g]
  have hrhs : (∑' m : Fin n → ℤ, Complex.reCLM (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m))) =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        ∑' m : Fin n → ℤ,
          (𝓕 (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ)
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hcomp : (g : EuclideanSpace ℝ (Fin n) → ℂ) =
        (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ) ∘ A := rfl
    rw [hcomp, fourier_comp_equiv A (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hlhs, ← hrhs]
  exact hre

end PoissonSummation

/-! ## Section 3: Cohn-Elkies LP Bound and `Challenge.lean` Bridge -/

section CohnElkiesBound

/-- A Cohn-Elkies LP test function witness in dimension `n`.
No normalization `fn 0 = (𝓕 fn 0).re` is required; the effective Hermite factor is
`radius * (fn 0 / (𝓕 fn 0).re)^(1/n)`, which collapses to `radius` whenever `fn 0 = (𝓕 fn 0).re`. -/
structure CohnElkiesWitness (n : ℕ) where
  fn : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  fourier_re_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
    0 ≤ (𝓕 (ofRealSchwartz fn : EuclideanSpace ℝ (Fin n) → ℂ) y).re
  fourier_zero_re_pos :
    0 < (𝓕 (ofRealSchwartz fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re
  fn_nonpos_of_norm_ge : ∀ x : EuclideanSpace ℝ (Fin n), radius ≤ ‖x‖ → fn x ≤ 0

/-- Core Cohn-Elkies determinant inequality: if every nonzero lattice vector `A (intVec z)` has
norm at least `w.radius`, then `|det A|⁻¹ * (𝓕 w.fn 0).re ≤ w.fn 0`. -/
theorem CohnElkiesWitness.det_inv_mul_fourier_zero_le {n : ℕ} (w : CohnElkiesWitness n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hmin : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖) :
    |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤ w.fn 0 := by
  let gR : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A w.fn
  let gC : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (ofRealSchwartz w.fn)
  have hsum_left : Summable (fun z : Fin n → ℤ => w.fn (A (intVec z))) := by
    simpa [gR, zero_add] using summable_intVec gR 0
  have hsum_right : Summable (fun m : Fin n → ℤ =>
      (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ)
        (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re) := by
    have hC : Summable (fun m : Fin n → ℤ => 𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
      simpa [zero_add, SchwartzMap.fourier_coe] using summable_intVec (𝓕 gC) 0
    have hdet_ne : |A.toLinearEquiv.toLinearMap.det| ≠ 0 :=
      abs_ne_zero.mpr A.toLinearEquiv.isUnit_det'.ne_zero
    have hre := (Complex.reCLM.summable hC).mul_left |A.toLinearEquiv.toLinearMap.det|
    refine hre.congr fun m => ?_
    have hcomp : (gC : EuclideanSpace ℝ (Fin n) → ℂ) =
        (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) ∘ A := rfl
    rw [hcomp, fourier_comp_equiv A (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
  have hpois := poisson_summation_linearEquiv w.fn A
  have hlower : |A.toLinearEquiv.toLinearMap.det|⁻¹ *
      (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤
      ∑' z : Fin n → ℤ, w.fn (A (intVec z)) := by
    rw [hpois]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
    have h0 := hsum_right.le_tsum (0 : Fin n → ℤ) (fun m _ => w.fourier_re_nonneg _)
    simpa only [intVec_zero, map_zero] using h0
  have hsplit : (∑' z : Fin n → ℤ, w.fn (A (intVec z))) =
      w.fn 0 + ∑' z : {z : Fin n → ℤ // z ≠ 0}, w.fn (A (intVec z.1)) := by
    classical
    rw [hsum_left.tsum_eq_add_tsum_ite (0 : Fin n → ℤ), intVec_zero, map_zero]
    congr 1
    have hsub := tsum_subtype {z : Fin n → ℤ | z ≠ 0} (fun z => w.fn (A (intVec z)))
    refine Eq.trans ?_ hsub.symm
    refine tsum_congr fun z => ?_
    by_cases hz : z = 0 <;> simp [Set.indicator, hz]
  have htail : (∑' z : {z : Fin n → ℤ // z ≠ 0}, w.fn (A (intVec z.1))) ≤ 0 :=
    tsum_nonpos fun z => w.fn_nonpos_of_norm_ge _ (hmin z.1 z.2)
  linarith

/-- Any Cohn-Elkies witness necessarily satisfies `0 < w.fn 0`. -/
theorem CohnElkiesWitness.fn_zero_pos {n : ℕ} (w : CohnElkiesWitness n) : 0 < w.fn 0 := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) w.radius w.radius_pos.ne').toContinuousLinearEquiv
  have hmin : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖ := by
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have h1 : (1 : ℝ) ≤ ‖intVec z‖ := by
      have hcoord : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      have hzi : (1 : ℝ) ≤ |(z i : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hi
      exact hzi.trans hcoord
    have hA : A (intVec z) = w.radius • intVec z := rfl
    rw [hA, norm_smul, Real.norm_of_nonneg w.radius_pos.le]
    nlinarith [w.radius_pos]
  have hle := w.det_inv_mul_fourier_zero_le A hmin
  have hdet_pos : 0 < |A.toLinearEquiv.toLinearMap.det| :=
    abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hdet_pos) w.fourier_zero_re_pos) hle

/-- Effective Hermite factor `r * (fn 0 / (𝓕 fn 0).re)^(1/n)` certified by a Cohn-Elkies witness. -/
noncomputable def CohnElkiesWitness.hermiteFactor {n : ℕ} (w : CohnElkiesWitness n) : ℝ :=
  w.radius * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) ^ ((n : ℝ)⁻¹)

theorem CohnElkiesWitness.hermiteFactor_pos {n : ℕ} (w : CohnElkiesWitness n) :
    0 < w.hermiteFactor :=
  mul_pos w.radius_pos (Real.rpow_pos_of_pos (div_pos w.fn_zero_pos w.fourier_zero_re_pos) _)

theorem CohnElkiesWitness.hermiteFactor_le_radius {n : ℕ} (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) :
    w.hermiteFactor ≤ w.radius := by
  unfold hermiteFactor
  have hrat : w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤ 1 :=
    (div_le_one w.fourier_zero_re_pos).mpr hnorm
  have hpow : (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) ^ ((n : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one (div_pos w.fn_zero_pos w.fourier_zero_re_pos).le hrat (by positivity)
  nlinarith [w.radius_pos]

/-- Build the invertible continuous linear automorphism `x ↦ c • (realM B *ᵥ x)` on
`EuclideanSpace ℝ (Fin n)` for a full-rank `B : Basis n` and nonzero scale `c : ℝ`. -/
noncomputable def scaledBasisEquiv {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let M : Matrix (Fin n) (Fin n) ℝ := realM B
  have hdetM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let L_M : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdetM, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdetM, Matrix.one_mulVec])
  let A_B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (L_M.trans e.symm)
  let S_c : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) c hc
  (A_B.trans S_c).toContinuousLinearEquiv

theorem scaledBasisEquiv_apply_intVec {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (z : Fin n → ℤ) :
    scaledBasisEquiv hB hc (intVec z) = c • intVec (fun i => ∑ j, B i j * z j) := by
  ext i
  simp [scaledBasisEquiv, realM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, intVec]

theorem det_scaledBasisEquiv {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (scaledBasisEquiv hB hc).toLinearEquiv.toLinearMap.det = c ^ n * (B.det : ℝ) := by
  let M : Matrix (Fin n) (Fin n) ℝ := realM B
  have hdetM : M.det = (B.det : ℝ) := by
    simpa [M, realM] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hB_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let L_M : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hB_unit, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hB_unit, Matrix.one_mulVec])
  let A_B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (L_M.trans e.symm)
  have hdetAB : A_B.toLinearMap.det = (B.det : ℝ) := by
    have hconj : A_B.toLinearMap =
        e.symm.toLinearMap.comp (L_M.toLinearMap.comp e.symm.symm.toLinearMap) := rfl
    rw [hconj, LinearMap.det_conj L_M.toLinearMap e.symm]
    have hLM : L_M.toLinearMap = Matrix.toLin' M := rfl
    rw [hLM, LinearMap.det_toLin', hdetM]
  have hcomp : (scaledBasisEquiv hB hc).toLinearEquiv.toLinearMap =
      (c • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).comp
        A_B.toLinearMap := by
    ext x i
    simp [scaledBasisEquiv, A_B, L_M, M, e]
  rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin, hdetAB]

theorem squaredNorm_pos_of_ne_zero {n : ℕ} {v : Vector n} (hv : v ≠ 0) :
    0 < squaredNorm v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Every full-rank integer basis `B : Basis n` (`0 < n`) attains a shortest nonzero lattice vector. -/
theorem exists_shortest_inLattice {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u := by
  classical
  let P : ℕ → Prop := fun k => ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧ squaredNorm v = (k : ℤ)
  have hex : ∃ k : ℕ, P k := by
    let v0 : Vector n := fun i => B i ⟨0, hn⟩
    have hv0_ne : v0 ≠ 0 := (SameLattice.refl B).col_ne_zero hB ⟨0, hn⟩
    have hv0_in : InLattice B v0 := (SameLattice.refl B).col_inLattice ⟨0, hn⟩
    have hv0_pos : 0 ≤ squaredNorm v0 := (squaredNorm_pos_of_ne_zero hv0_ne).le
    refine ⟨(squaredNorm v0).toNat, v0, hv0_ne, hv0_in, (Int.toNat_of_nonneg hv0_pos).symm⟩
  let k0 := Nat.find hex
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ := Nat.find_spec hex
  refine ⟨v, hv_ne, hv_in, fun u hu_ne hu_in => ?_⟩
  have hu_nonneg : 0 ≤ squaredNorm u := (squaredNorm_pos_of_ne_zero hu_ne).le
  have hk_le : k0 ≤ (squaredNorm u).toNat :=
    Nat.find_min' hex ⟨u, hu_ne, hu_in, (Int.toNat_of_nonneg hu_nonneg).symm⟩
  rw [hv_sq, ← Int.toNat_of_nonneg hu_nonneg]
  exact_mod_cast hk_le

/-- **Cohn-Elkies Shortest-Vector Bound**: any shortest nonzero lattice vector `v` of a full-rank
integer basis `B : Basis n` (`0 < n`) satisfies `√(‖v‖²) ≤ w.hermiteFactor * |B.det|^(1/n)`. -/
theorem shortest_vector_le_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) {v : Vector n} (hv_ne : v ≠ 0)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    Real.sqrt (squaredNorm v : ℝ) ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  set lam1 : ℝ := Real.sqrt (squaredNorm v : ℝ)
  have hsq_pos : (0 : ℝ) < (squaredNorm v : ℝ) := by
    exact_mod_cast squaredNorm_pos_of_ne_zero hv_ne
  have hlam1_pos : 0 < lam1 := Real.sqrt_pos.mpr hsq_pos
  set c : ℝ := w.radius / lam1
  have hc_pos : 0 < c := div_pos w.radius_pos hlam1_pos
  let A := scaledBasisEquiv hB hc_pos.ne'
  have hminA : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖ := by
    intro z hz
    rw [scaledBasisEquiv_apply_intVec, norm_smul, Real.norm_of_nonneg hc_pos.le]
    let u : Vector n := fun i => ∑ j, B i j * z j
    have hu_in : InLattice B u := ⟨z, fun _ => rfl⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      have hdet : IsUnit (realM B).det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
      have hmv : (realM B).mulVec (fun j => (z j : ℝ)) = 0 := by
        ext i
        have hi : (u i : ℝ) = 0 := by rw [congrFun h0 i]; simp
        simpa [u, realM, Matrix.mulVec, dotProduct] using hi
      have hinv := congrArg (realM B)⁻¹.mulVec hmv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hz (funext fun j => by
        have hj : (z j : ℝ) = 0 := congrFun hinv j
        exact_mod_cast hj)
    have hle_sq : (squaredNorm v : ℝ) ≤ (squaredNorm u : ℝ) := by
      exact_mod_cast hv_min u hu_ne hu_in
    have hnorm_u : ‖intVec u‖ = Real.sqrt (squaredNorm u : ℝ) := by
      have hsq : ‖intVec u‖ ^ 2 = (squaredNorm u : ℝ) := norm_sq_intVec u
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hlam1_le : lam1 ≤ ‖intVec u‖ := by
      rw [hnorm_u]
      exact Real.sqrt_le_sqrt hle_sq
    calc w.radius = c * lam1 := by simp [c, div_mul_cancel₀ _ hlam1_pos.ne']
      _ ≤ c * ‖intVec u‖ := mul_le_mul_of_nonneg_left hlam1_le hc_pos.le
  have hbound := w.det_inv_mul_fourier_zero_le A hminA
  have hdetA : |A.toLinearEquiv.toLinearMap.det| = c ^ n * |(B.det : ℝ)| := by
    rw [det_scaledBasisEquiv, abs_mul, abs_of_pos (pow_pos hc_pos n)]
  have hdetB_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have hdetA_pos : 0 < |A.toLinearEquiv.toLinearMap.det| := by
    rw [hdetA]; positivity
  have hmul : (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤
      w.fn 0 * (c ^ n * |(B.det : ℝ)|) := by
    rw [← hdetA]
    have := mul_le_mul_of_nonneg_left hbound hdetA_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hdetA_pos.ne', one_mul, mul_comm] at this
  have hpow_le : lam1 ^ n ≤
      w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
        |(B.det : ℝ)| := by
    have hcn : c ^ n = w.radius ^ n / lam1 ^ n := div_pow w.radius lam1 n
    rw [hcn] at hmul
    have h1 : (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re * lam1 ^ n ≤
        w.fn 0 * w.radius ^ n * |(B.det : ℝ)| := by
      have hmul' := mul_le_mul_of_nonneg_right hmul (pow_pos hlam1_pos n).le
      have hcancel : w.fn 0 * (w.radius ^ n / lam1 ^ n * |(B.det : ℝ)|) * lam1 ^ n =
          w.fn 0 * w.radius ^ n * |(B.det : ℝ)| := by
        field_simp
      linarith
    have h2 := (le_div_iff₀' w.fourier_zero_re_pos).mpr h1
    calc lam1 ^ n ≤ w.fn 0 * w.radius ^ n * |(B.det : ℝ)| /
            (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := h2
      _ = w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
            |(B.det : ℝ)| := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrhs_eq :
      (w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
        |(B.det : ℝ)|) ^ ((n : ℝ)⁻¹) =
      w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
    have hrat_pos : 0 < w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re :=
      div_pos w.fn_zero_pos w.fourier_zero_re_pos
    have hrad_pow : 0 ≤ w.radius ^ n := pow_nonneg w.radius_pos.le n
    rw [Real.mul_rpow (mul_nonneg hrad_pow hrat_pos.le) hdetB_pos.le,
      Real.mul_rpow hrad_pow hrat_pos.le,
      ← Real.rpow_natCast w.radius n, ← Real.rpow_mul w.radius_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rfl
  have hlhs_eq : (lam1 ^ n) ^ ((n : ℝ)⁻¹) = lam1 := by
    rw [← Real.rpow_natCast lam1 n, ← Real.rpow_mul hlam1_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  calc lam1 = (lam1 ^ n) ^ ((n : ℝ)⁻¹) := hlhs_eq.symm
    _ ≤ (w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
          |(B.det : ℝ)|) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    _ = w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := hrhs_eq

/-- **Finite-Dimension Cohn-Elkies LP Theorem**: for any `0 < n`, any full-rank `B : Basis n`,
and any Cohn-Elkies witness `w`, there exists a nonzero lattice vector `v` of `B` with
`√(‖v‖²) ≤ w.hermiteFactor * |B.det|^(1/n)`. -/
theorem exists_short_vector_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      Real.sqrt (squaredNorm v : ℝ) ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨v, hv_ne, hv_in, hv_min⟩ := exists_shortest_inLattice hn hB
  exact ⟨v, hv_ne, hv_in, shortest_vector_le_of_cohnElkies hn hB w hv_ne hv_min⟩

/-- Squared-norm form of `exists_short_vector_of_cohnElkies`. -/
theorem exists_short_vector_sq_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ w.hermiteFactor ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ)) := by
  obtain ⟨v, hv_ne, hv_in, hle⟩ := exists_short_vector_of_cohnElkies hn hB w
  refine ⟨v, hv_ne, hv_in, ?_⟩
  have hdet_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hB
  have hsq_nonneg : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (squaredNorm_pos_of_ne_zero hv_ne).le
  have hle' : Real.sqrt (squaredNorm v : ℝ) ≤
      w.hermiteFactor * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) := by
    simpa [Int.cast_abs] using hle
  have hsq := (Real.sqrt_le_iff.mp hle').2
  calc (squaredNorm v : ℝ)
      ≤ (w.hermiteFactor * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹)) ^ 2 := hsq
    _ = w.hermiteFactor ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hdet_pos.le]
        congr 2; ring

/-- Normalized Cohn-Elkies theorem: when `w.fn 0 ≤ (𝓕 w.fn 0).re` (in particular when
`w.fn 0 = (𝓕 w.fn 0).re`), the bound holds directly with radius `w.radius`. -/
theorem exists_short_vector_of_cohnElkies_normalized {n : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      Real.sqrt (squaredNorm v : ℝ) ≤ w.radius * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨v, hv_ne, hv_in, hle⟩ := exists_short_vector_of_cohnElkies hn hB w
  refine ⟨v, hv_ne, hv_in, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (w.hermiteFactor_le_radius hnorm) (by positivity)

/-- **Direct `Challenge.lean` bridge**: given a Cohn-Elkies witness `w` with effective Hermite
factor `≤ a / b`, any exact shortest nonzero lattice vector `v` of `B` satisfies
`HermiteSVP.HermiteShortVector a b B v`. -/
theorem hermiteShortVector_of_cohnElkies {n a b : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) {v : Vector n} (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u)
    (hfac : w.hermiteFactor ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B v := by
  refine ⟨hv_ne, hv_in, ?_⟩
  unfold HermiteLengthBound
  calc Real.sqrt (squaredNorm v : ℝ)
      ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) :=
        shortest_vector_le_of_cohnElkies hn hB w hv_ne hv_min
    _ ≤ (a : ℝ) / (b : ℝ) * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)

/-- Normalized `Challenge.lean` bridge when `w.fn 0 ≤ (𝓕 w.fn 0).re` and `w.radius ≤ a / b`. -/
theorem hermiteShortVector_of_cohnElkies_normalized {n a b : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    {v : Vector n} (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u)
    (hr : w.radius ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B v :=
  hermiteShortVector_of_cohnElkies hn hB w hv_ne hv_in hv_min
    ((w.hermiteFactor_le_radius hnorm).trans hr)

/-- Existence form of the `Challenge.lean` bridge. -/
theorem exists_hermiteShortVector_of_cohnElkies {n a b : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n) (hfac : w.hermiteFactor ≤ (a : ℝ) / (b : ℝ)) :
    ∃ v : Vector n, HermiteShortVector a b B v := by
  obtain ⟨v, hv_ne, hv_in, hv_min⟩ := exists_shortest_inLattice hn hB
  exact ⟨v, hermiteShortVector_of_cohnElkies hn hB w hv_ne hv_in hv_min hfac⟩

end CohnElkiesBound

/-! ## Section 4: Pure-Mathlib Gaussian and Radial Polynomial-Gaussian Schwartz Functions -/

section RadialPolyGaussian

private theorem norm_iteratedFDeriv_real_cexp (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← ((Complex.contDiff_exp (𝕜 := ℂ) (n := n)).contDiffAt).restrictScalars_iteratedFDeriv
      (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

private theorem one_add_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ} :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
  set u := 1 + r
  rcases lt_or_ge |u| 1 with hu | hu
  · have h := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) m
    rw [div_le_iff₀ (by positivity)] at h
    have hC : 1 ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc (a / 2) ^ m ≤ Real.exp (a / 2) * (m ! : ℝ) := h
        _ ≤ Real.exp a * (m ! : ℝ) := by gcongr; linarith
        _ = (m ! : ℝ) * Real.exp a := mul_comm _ _
    refine le_trans ?_ hC
    calc u ^ m * Real.exp (-a * r ^ 2) ≤ |u| ^ m * Real.exp (-a * r ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow u m))
            (Real.exp_pos _).le
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg u) hu.le)
          (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · have hexp : Real.exp (-a * r ^ 2) ≤ Real.exp a * Real.exp (-(a / 2 * u ^ 2)) := by
      rw [← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg (r - 1)]
    have hpow : u ^ m ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (x := a / 2 * u ^ 2) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      calc u ^ m ≤ |u| ^ m := (le_abs_self _).trans_eq (abs_pow u m)
        _ ≤ (|u| ^ 2) ^ m := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hu (by omega)
        _ = (u ^ 2) ^ m := by rw [sq_abs]
        _ = (a / 2) ^ m * (u ^ 2) ^ m / (a / 2) ^ m := by field_simp
        _ ≤ Real.exp (a / 2 * u ^ 2) * (m ! : ℝ) / (a / 2) ^ m := by gcongr
        _ = (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by ring
    calc u ^ m * Real.exp (-a * r ^ 2)
        ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) *
            (Real.exp a * Real.exp (-(a / 2 * u ^ 2))) := by gcongr
      _ = (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
        rw [mul_assoc, mul_left_comm (Real.exp (a / 2 * u ^ 2)), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex Gaussian `x ↦ exp (-b * ‖x‖ ^ 2)` as a Schwartz function (`0 < b.re`). -/
noncomputable def gaussianSchwartz {b : ℂ} (hb : 0 < b.re) : 𝓢(E, ℂ) where
  toFun x := Complex.exp (-b * (‖x‖ : ℂ) ^ 2)
  smooth' := by
    have h : ContDiff ℝ ∞ fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    simp only [Complex.ofReal_pow] at h
    exact Complex.contDiff_exp.comp (contDiff_const.mul h)
  decay' k n := by
    set f : E → ℂ := fun x => -b * (‖x‖ : ℂ) ^ 2
    have hf : f.HasTemperateGrowth := by
      have : f = fun x => (-b) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by ext; simp [f]
      rw [this]
      exact (Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E))
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    set m := k + k₁ * n
    refine ⟨(n ! : ℝ) * (1 + C₁) ^ n * ((m ! : ℝ) / (b.re / 2) ^ m * Real.exp b.re), fun x => ?_⟩
    have hfx : ‖Complex.exp (f x)‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [f, ← Complex.ofReal_pow]
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := by
      intro i hi hin
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp [hC₁])
            (one_le_pow₀ (by simp))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ => (norm_iteratedFDeriv_real_cexp i (f x)).le) hD
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k *
            ((n ! : ℝ) * Real.exp (-b.re * ‖x‖ ^ 2) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by
          rw [← hfx]
          gcongr
          · simp
          · exact hcomp
      _ = (n ! : ℝ) * (1 + C₁) ^ n * ((1 + ‖x‖) ^ m * Real.exp (-b.re * ‖x‖ ^ 2)) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_pow_mul_exp_neg_mul_sq_le hb m) (by positivity)

@[simp]
theorem gaussianSchwartz_apply {b : ℂ} (hb : 0 < b.re) (x : E) :
    gaussianSchwartz hb x = Complex.exp (-b * (‖x‖ : ℂ) ^ 2) := rfl

/-- Real Gaussian `x ↦ exp (-a * ‖x‖ ^ 2)` as a real-valued Schwartz function (`0 < a`). -/
noncomputable def realGaussian {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) :=
  (gaussianSchwartz (E := E) (b := (a : ℂ)) (by simpa using ha)).postcompCLM Complex.reCLM

@[simp]
theorem realGaussian_apply {a : ℝ} (ha : 0 < a) (x : E) :
    realGaussian ha x = Real.exp (-a * ‖x‖ ^ 2) := by
  simp only [realGaussian, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    gaussianSchwartz_apply]
  have hexp : -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma hasTemperateGrowth_eval_mul_norm_sq (p : ℝ[X]) (c : ℝ) :
    Function.HasTemperateGrowth (fun x : E => p.eval (c * ‖x‖ ^ 2)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr
    simp_rw [Polynomial.eval_add]
    exact hq.add hr
  · intro m b
    simp_rw [Polynomial.eval_monomial]
    exact (Function.HasTemperateGrowth.const b).mul
      (((Function.HasTemperateGrowth.const c).mul (Function.hasTemperateGrowth_norm_sq E)).pow m)

/-- Radial polynomial-Gaussian Schwartz function `x ↦ p.eval (c * ‖x‖ ^ 2) * exp (-a * ‖x‖ ^ 2)`. -/
noncomputable def radialPolyGaussian (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : E => p.eval (c * ‖x‖ ^ 2)) (realGaussian (E := E) ha)

@[simp]
theorem radialPolyGaussian_apply (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    radialPolyGaussian p c ha x = p.eval (c * ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2) := by
  rw [radialPolyGaussian, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_mul_norm_sq p c)]
  simp only [realGaussian, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    gaussianSchwartz_apply, smul_eq_mul]
  congr 1
  have hexp : -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem radialPolyGaussian_add (p q : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (p + q) c ha =
      radialPolyGaussian p c ha + radialPolyGaussian q c ha := by
  ext x; simp [add_mul]

theorem radialPolyGaussian_sub (p q : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (p - q) c ha =
      radialPolyGaussian p c ha - radialPolyGaussian q c ha := by
  ext x; simp [sub_mul]

theorem radialPolyGaussian_C_mul (r : ℝ) (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (Polynomial.C r * p) c ha = r • radialPolyGaussian p c ha := by
  ext x; simp [mul_assoc]

theorem radialPolyGaussian_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (c : ℝ) {a : ℝ}
    (ha : 0 < a) :
    radialPolyGaussian (E := E) (∑ i ∈ s, f i) c ha =
      ∑ i ∈ s, radialPolyGaussian (f i) c ha := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, radialPolyGaussian_add, ih, Finset.sum_insert hi]

end RadialPolyGaussian

/-! ## Section 5: Bessel-Free Laguerre-Gaussian Fourier Eigenfunction Theorem via Laplacian -/

section LaguerreFourier

/-- Standard unit coordinate vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def eVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private theorem inner_eVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, eVec i⟫ = x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [eVec, dotProduct]

/-- Schwartz Laplacian `Δ f = ∑_i ∂_{e_i} (∂_{e_i} f)` on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def schwartzLaplacian {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ i : Fin n, ∂_{eVec i} (∂_{eVec i} f)

private theorem fourier_schwartzLaplacian {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (schwartzLaplacian f : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((-(4 * Real.pi ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by
  have hsum : 𝓕 (schwartzLaplacian f) = ∑ i : Fin n, 𝓕 (∂_{eVec i} (∂_{eVec i} f)) := by
    unfold schwartzLaplacian
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
    simp
  have hval : 𝓕 (schwartzLaplacian f : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ∑ i : Fin n, (𝓕 (∂_{eVec i} (∂_{eVec i} f)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) y := by
    rw [← SchwartzMap.fourier_coe, hsum]
    simp
  rw [hval]
  have hterm : ∀ i : Fin n,
      (𝓕 (∂_{eVec i} (∂_{eVec i} f)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) y =
        ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by
    intro i
    rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    have htg : (inner ℝ · (eVec i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg, inner_eVec_right, SchwartzMap.fourier_coe]
    simp only [smul_eq_mul, Complex.real_smul]
    have hI : (2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ)) =
        ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((y i : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * ((y i : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y)))
        = ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ))) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by ring
      _ = ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by rw [hI]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Helper: compute `∂_m f x` from a 1D `HasDerivAt` along `s ↦ f (x + s • m)`. -/
private theorem lineDerivOp_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E, F)) (m x : E) (v : F)
    (hv : HasDerivAt (fun s : ℝ => f (x + s • m)) v 0) :
    (∂_{m} f : 𝓢(E, F)) x = v := by
  rw [SchwartzMap.lineDerivOp_apply]
  exact hv.deriv

/-- Complex radial polynomial-Gaussian `φ p x = p(2π‖x‖²) * exp(-π‖x‖²)`. -/
private noncomputable def phiC {n : ℕ} (p : ℝ[X]) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ofRealSchwartz (radialPolyGaussian p (2 * Real.pi) Real.pi_pos)

private theorem phiC_apply {n : ℕ} (p : ℝ[X]) (x : EuclideanSpace ℝ (Fin n)) :
    phiC p x = ((p.eval (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  simp [phiC]

private theorem norm_sq_add_smul_eVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    ‖x + s • eVec i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * s + s ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, inner_eVec_right]
  have he : ‖eVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [eVec]
  rw [he, mul_one, sq_abs]
  ring

private theorem hasDerivAt_poly_mul_exp (P Q : ℝ[X]) (s : ℝ) :
    HasDerivAt (fun u : ℝ => P.eval u * Real.exp (Q.eval u))
      ((P.derivative.eval s + P.eval s * Q.derivative.eval s) * Real.exp (Q.eval s)) s := by
  have hP : HasDerivAt (fun u : ℝ => P.eval u) (P.derivative.eval s) s := P.hasDerivAt s
  have hQ : HasDerivAt (fun u : ℝ => Real.exp (Q.eval u))
      (Real.exp (Q.eval s) * Q.derivative.eval s) s := (Q.hasDerivAt s).exp
  have hmul := hP.mul hQ
  have hval : P.derivative.eval s * Real.exp (Q.eval s) +
      P.eval s * (Real.exp (Q.eval s) * Q.derivative.eval s) =
      (P.derivative.eval s + P.eval s * Q.derivative.eval s) * Real.exp (Q.eval s) := by ring
  rw [hval] at hmul
  exact hmul

private noncomputable def tLinePoly {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ[X] :=
  Polynomial.C (2 * Real.pi * ‖x‖ ^ 2) +
    Polynomial.C (4 * Real.pi * x i) * Polynomial.X +
    Polynomial.C (2 * Real.pi) * Polynomial.X ^ 2

private theorem eval_tLinePoly {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    (tLinePoly x i).eval s = 2 * Real.pi * ‖x + s • eVec i‖ ^ 2 := by
  rw [norm_sq_add_smul_eVec]
  simp only [tLinePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

private theorem eval_tLinePoly_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tLinePoly x i).eval 0 = 2 * Real.pi * ‖x‖ ^ 2 := by
  rw [eval_tLinePoly, zero_smul, add_zero]

private theorem eval_deriv_tLinePoly_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tLinePoly x i).derivative.eval 0 = 4 * Real.pi * x i := by
  simp only [tLinePoly, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_pow]
  ring

private theorem lineDeriv_phiC {n : ℕ} (p : ℝ[X]) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{eVec i} (phiC (n := n) p) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      ((4 * Real.pi * x i *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  refine lineDerivOp_eq_of_hasDerivAt (phiC (n := n) p) (eVec i) x _ ?_
  set P : ℝ[X] := p.comp (tLinePoly x i)
  set Q : ℝ[X] := Polynomial.C (-(1 / 2 : ℝ)) * tLinePoly x i
  have heq : (fun s : ℝ => phiC (n := n) p (x + s • eVec i)) =
      (fun s : ℝ => ((P.eval s * Real.exp (Q.eval s) : ℝ) : ℂ)) := by
    funext s
    rw [phiC_apply]
    simp only [P, Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, eval_tLinePoly]
    congr 2
    ring
  rw [heq]
  have hd := (hasDerivAt_poly_mul_exp P Q 0).ofReal_comp
  have hval : (P.derivative.eval 0 + P.eval 0 * Q.derivative.eval 0) * Real.exp (Q.eval 0) =
      4 * Real.pi * x i *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
    simp only [P, Q, Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_sub, eval_tLinePoly_zero, eval_deriv_tLinePoly_zero]
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 := by ring
    rw [hexp]
    ring
  rw [hval] at hd
  exact hd

private theorem lineDeriv_lineDeriv_phiC {n : ℕ} (p : ℝ[X]) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{eVec i} (∂_{eVec i} (phiC (n := n) p)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      ((4 * Real.pi *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
          4 * Real.pi * (x i) ^ 2 *
            ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
              (2 * Real.pi * ‖x‖ ^ 2))) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  set q : ℝ[X] := p.derivative - Polynomial.C (1 / 2) * p
  set lin : ℝ[X] := Polynomial.C (4 * Real.pi * x i) + Polynomial.C (4 * Real.pi) * Polynomial.X
  set P : ℝ[X] := lin * q.comp (tLinePoly x i)
  set Q : ℝ[X] := Polynomial.C (-(1 / 2 : ℝ)) * tLinePoly x i
  refine lineDerivOp_eq_of_hasDerivAt (∂_{eVec i} (phiC (n := n) p)) (eVec i) x _ ?_
  have heq : (fun s : ℝ => (∂_{eVec i} (phiC (n := n) p) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x + s • eVec i)) =
      (fun s : ℝ => ((P.eval s * Real.exp (Q.eval s) : ℝ) : ℂ)) := by
    funext s
    rw [lineDeriv_phiC]
    have hcoord : (x + s • eVec i) i = x i + s := by simp [eVec]
    rw [hcoord]
    simp only [P, Q, lin, q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, eval_tLinePoly]
    congr 1
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x + s • eVec i‖ ^ 2) =
        -Real.pi * ‖x + s • eVec i‖ ^ 2 := by ring
    rw [hexp]
    ring
  rw [heq]
  have hd := (hasDerivAt_poly_mul_exp P Q 0).ofReal_comp
  have hlin0 : lin.eval 0 = 4 * Real.pi * x i := by
    simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hlin'0 : lin.derivative.eval 0 = 4 * Real.pi := by
    simp only [lin, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, Polynomial.eval_one]
    ring
  have hval : (P.derivative.eval 0 + P.eval 0 * Q.derivative.eval 0) * Real.exp (Q.eval 0) =
      4 * Real.pi *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
          4 * Real.pi * (x i) ^ 2 *
            ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
              (2 * Real.pi * ‖x‖ ^ 2))) *
        Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    simp only [P, Q, Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, hlin0, hlin'0, eval_tLinePoly_zero, eval_deriv_tLinePoly_zero]
    have hqd : q.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) =
        p.derivative.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) -
          (1 / 2 : ℝ) * p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) := by
      simp only [q, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hq0 : q.eval (2 * Real.pi * ‖x‖ ^ 2) =
        p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) -
          (1 / 2 : ℝ) * p.eval (2 * Real.pi * ‖x‖ ^ 2) := by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 := by ring
    rw [hqd, hq0, hexp]
    simp only [Polynomial.eval_sub]
    ring
  rw [hval] at hd
  exact hd

private theorem schwartzLaplacian_phiC {n : ℕ} (p : ℝ[X]) (x : EuclideanSpace ℝ (Fin n)) :
    schwartzLaplacian (phiC p) x =
      ((4 * Real.pi *
        (2 * (2 * Real.pi * ‖x‖ ^ 2) * p.derivative.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) +
          ((n : ℝ) - 2 * (2 * Real.pi * ‖x‖ ^ 2)) * p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) +
          ((2 * Real.pi * ‖x‖ ^ 2) / 2 - (n : ℝ) / 2) * p.eval (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  unfold schwartzLaplacian
  rw [sum_apply]
  have hsum_eq : (∑ i : Fin n, (∂_{eVec i} (∂_{eVec i} (phiC p)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x) =
      ∑ i : Fin n,
        ((4 * Real.pi *
          ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
            4 * Real.pi * (x i) ^ 2 *
              ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
                (2 * Real.pi * ‖x‖ ^ 2))) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ => lineDeriv_lineDeriv_phiC p i x
  rw [hsum_eq, ← Complex.ofReal_sum]
  congr 1
  set t : ℝ := 2 * Real.pi * ‖x‖ ^ 2
  set A : ℝ := (p.derivative - Polynomial.C (1 / 2) * p).eval t
  set B : ℝ := (p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval t
  set E : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)
  have hsum_sq : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrew : (∑ i : Fin n, 4 * Real.pi * (A + 4 * Real.pi * (x i) ^ 2 * B) * E) =
      ∑ i : Fin n, (4 * Real.pi * A * E + (16 * Real.pi ^ 2 * B * E) * (x i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsum_sq]
  simp only [A, B, t, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-! ### Generalized Laguerre Polynomials `L_k^{(α)}(X)` -/

/-- Descending Pochhammer product `x (x - 1) ... (x - m + 1)`. -/
noncomputable def descPoch (x : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (x - (i : ℝ))

private theorem descPoch_zero (x : ℝ) : descPoch x 0 = 1 := by simp [descPoch]

private theorem descPoch_succ (x : ℝ) (m : ℕ) :
    descPoch x (m + 1) = descPoch x m * (x - (m : ℝ)) := by
  simp [descPoch, Finset.prod_range_succ]

private theorem descPoch_succ_left (x : ℝ) (m : ℕ) :
    descPoch (x + 1) (m + 1) = (x + 1) * descPoch x m := by
  induction m with
  | zero => simp [descPoch]
  | succ m ih =>
    rw [descPoch_succ, ih, descPoch_succ]
    push_cast
    ring

/-- `j`-th coefficient of the generalized Laguerre polynomial `L_k^{(α)}(X)`. -/
noncomputable def genLaguerreCoeff (α : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then
    (-1 : ℝ) ^ j * descPoch (α + (k : ℝ)) (k - j) /
      (((k - j).factorial * j.factorial : ℕ) : ℝ)
  else 0

/-- Generalized Laguerre polynomial `L_k^{(α)}(X)`. -/
noncomputable def genLaguerre (α : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (genLaguerreCoeff α k j) * Polynomial.X ^ j

theorem coeff_genLaguerre (α : ℝ) (k j : ℕ) :
    (genLaguerre α k).coeff j = genLaguerreCoeff α k j := by
  unfold genLaguerre
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ k
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · simp [genLaguerreCoeff, hj]
    · intro b hb
      have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hne : j ≠ b := fun h => hj (h ▸ hb')
      simp [hne]

theorem genLaguerre_zero (α : ℝ) : genLaguerre α 0 = 1 := by
  ext j
  rw [coeff_genLaguerre]
  rcases j with _ | j
  · simp [genLaguerreCoeff, descPoch_zero]
  · simp [genLaguerreCoeff, Polynomial.coeff_one]

theorem genLaguerre_one (α : ℝ) : genLaguerre α 1 = Polynomial.C (α + 1) - Polynomial.X := by
  ext j
  rw [coeff_genLaguerre, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X]
  match j with
  | 0 => simp [genLaguerreCoeff, descPoch]
  | 1 => simp [genLaguerreCoeff, descPoch_zero]
  | j + 2 => simp [genLaguerreCoeff]

/-- Laguerre differential equation: `X L_k'' + (α + 1 - X) L_k' + k L_k = 0`. -/
theorem genLaguerre_ode (α : ℝ) (k : ℕ) :
    Polynomial.X * (genLaguerre α k).derivative.derivative +
      (Polynomial.C (α + 1) - Polynomial.X) * (genLaguerre α k).derivative +
      Polynomial.C (k : ℝ) * genLaguerre α k = 0 := by
  ext j
  have hstep : ((j + 1 : ℕ) : ℝ) * (α + ((j + 1 : ℕ) : ℝ)) * genLaguerreCoeff α k (j + 1) =
      -((k : ℝ) - (j : ℝ)) * genLaguerreCoeff α k j := by
    by_cases hjk : j + 1 ≤ k
    · have hjk0 : j ≤ k := by omega
      simp only [genLaguerreCoeff, hjk, hjk0, ↓reduceIte]
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hdp : descPoch (α + (k : ℝ)) (k - j) =
          descPoch (α + (k : ℝ)) (k - (j + 1)) * (α + ((j + 1 : ℕ) : ℝ)) := by
        rw [hsub, descPoch_succ]
        have hnat : ((k - (j + 1) : ℕ) : ℝ) = (k : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hjk]
        rw [hnat]
        ring
      have hfac1 : ((k - j).factorial : ℝ) =
          ((k : ℝ) - (j : ℝ)) * ((k - (j + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
        have : ((k - (j + 1) + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          have h1 : k - (j + 1) + 1 = k - j := by omega
          rw [h1, Nat.cast_sub hjk0]
        rw [this]
      have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfk_ne : ((k - (j + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfj_ne : (j.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkj_ne : (k : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (k : ℝ) := by exact_mod_cast (show j < k by omega)
        linarith
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hdp, Nat.cast_mul, Nat.cast_mul, hfac1, hfac2, pow_succ]
      field_simp
    · by_cases hjeq : j = k
      · subst hjeq
        simp [genLaguerreCoeff]
      · have hgt : ¬ j ≤ k := by omega
        simp [genLaguerreCoeff, hjk, hgt]
  rcases j with _ | j
  · simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul_zero,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      coeff_genLaguerre, Nat.cast_zero, zero_add] at hstep ⊢
    push_cast at hstep ⊢
    linarith
  · simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      coeff_genLaguerre]
    push_cast at hstep ⊢
    linarith

/-- Generalized Laguerre 3-term recurrence:
`(k + 2) L_{k+2} = (2k + α + 3 - X) L_{k+1} - (k + α + 1) L_k`. -/
theorem genLaguerre_succ_succ (α : ℝ) (k : ℕ) :
    Polynomial.C ((k + 2 : ℕ) : ℝ) * genLaguerre α (k + 2) =
      (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ) + α + 1) - Polynomial.X) * genLaguerre α (k + 1) -
        Polynomial.C (((k + 1 : ℕ) : ℝ) + α) * genLaguerre α k := by
  ext j
  rcases j with _ | j
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_X_mul_zero,
      coeff_genLaguerre, genLaguerreCoeff, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
      Nat.sub_zero, Nat.factorial_zero, mul_one, sub_zero]
    have hdp2 : descPoch (α + ((k + 2 : ℕ) : ℝ)) (k + 2) =
        (α + ((k + 2 : ℕ) : ℝ)) * descPoch (α + ((k + 1 : ℕ) : ℝ)) (k + 1) := by
      have h := descPoch_succ_left (α + ((k + 1 : ℕ) : ℝ)) (k + 1)
      have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hdp1 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        (α + ((k + 1 : ℕ) : ℝ)) * descPoch (α + (k : ℝ)) k := by
      have h := descPoch_succ_left (α + (k : ℝ)) k
      have heq : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hf2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    rw [hdp2, hdp1, hf2, hf1]
    field_simp
    push_cast
    ring
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_X_mul,
      coeff_genLaguerre]
    by_cases hj : j + 1 ≤ k + 2
    · by_cases htop : j = k + 1
      · subst j
        have h1 : ¬ k + 2 ≤ k + 1 := by omega
        have h2 : ¬ k + 2 ≤ k := by omega
        simp only [genLaguerreCoeff, le_refl, h1, h2, ↓reduceIte, Nat.sub_self, descPoch_zero,
          Nat.factorial_zero, one_mul, mul_zero, zero_sub, sub_zero]
        have hf : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hf1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hf, pow_succ]
        field_simp
      · by_cases hmid : j = k
        · subst j
          have h2 : ¬ k + 1 ≤ k := by omega
          have h0 : k + 1 ≤ k + 2 := by omega
          have h1 : k + 1 ≤ k + 1 := le_rfl
          have h3 : k ≤ k + 1 := by omega
          simp only [genLaguerreCoeff, h0, h1, h2, h3, ↓reduceIte, Nat.sub_self, descPoch_zero,
            Nat.factorial_zero, one_mul, mul_zero, sub_zero]
          have hsub1 : k + 2 - (k + 1) = 1 := by omega
          have hsub2 : k + 1 - k = 1 := by omega
          rw [hsub1, hsub2]
          simp only [descPoch, Finset.prod_range_one, Nat.cast_zero, sub_zero, Nat.factorial_one,
            one_mul]
          have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [hf1, pow_succ]
          field_simp
          push_cast
          ring
        · have hle0 : j + 1 ≤ k := by omega
          have hle1 : j + 1 ≤ k + 1 := by omega
          have hle2 : j + 1 ≤ k + 2 := by omega
          have hle3 : j ≤ k + 1 := by omega
          simp only [genLaguerreCoeff, hle0, hle1, hle2, hle3, ↓reduceIte]
          set m : ℕ := k - (j + 1)
          have hm1 : k + 1 - (j + 1) = m + 1 := by omega
          have hm2 : k + 2 - (j + 1) = m + 2 := by omega
          have hm3 : k + 1 - j = m + 2 := by omega
          rw [hm1, hm2, hm3]
          have hdp1 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) =
              (α + ((k + 1 : ℕ) : ℝ)) * descPoch (α + (k : ℝ)) m := by
            have h := descPoch_succ_left (α + (k : ℝ)) m
            have heq : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            rwa [heq] at h
          have hdp2 : descPoch (α + ((k + 2 : ℕ) : ℝ)) (m + 2) =
              (α + ((k + 2 : ℕ) : ℝ)) * descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) := by
            have h := descPoch_succ_left (α + ((k + 1 : ℕ) : ℝ)) (m + 1)
            have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
            rwa [heq] at h
          have hdp3 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 2) =
              descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) * (α + ((j + 1 : ℕ) : ℝ)) := by
            rw [descPoch_succ]
            have hmval : ((m + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) := by
              rw [← hm1, Nat.cast_sub hle1]
            rw [hmval]
            ring
          have hfm2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfj1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hfj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hm_eq : (m : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
            have : m + j + 1 = k := by omega
            have hcast : ((m + j + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
            push_cast at hcast
            linarith
          rw [hdp2, hdp3, hdp1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            hfm2, hfm1, hfj1, pow_succ]
          field_simp
          push_cast
          rw [hm_eq]
          ring
    · have h0 : ¬ j + 1 ≤ k + 2 := hj
      have h1 : ¬ j + 1 ≤ k + 1 := by omega
      have h2 : ¬ j + 1 ≤ k := by omega
      have h3 : ¬ j ≤ k + 1 := by omega
      simp [genLaguerreCoeff, h0, h1, h2, h3]

private theorem fourier_phiC_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (phiC (n := n) 1 : EuclideanSpace ℝ (Fin n) → ℂ) y = phiC (n := n) 1 y := by
  have hpi : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hcoe : (phiC (n := n) 1 : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x => Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    rw [phiC_apply]
    simp only [Polynomial.eval_one, one_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  conv_lhs => rw [hcoe]
  rw [fourier_gaussian_innerProductSpace hpi y, phiC_apply]
  simp only [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul,
    Polynomial.eval_one, Complex.ofReal_exp]
  congr 1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]
  push_cast
  ring

private theorem schwartzLaplacian_genLaguerre {n : ℕ} (k : ℕ) :
    schwartzLaplacian (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k)) =
      phiC (n := n) ((Polynomial.C (2 * Real.pi) * Polynomial.X -
        Polynomial.C (2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)))) *
          genLaguerre ((n : ℝ) / 2 - 1) k) := by
  set p := genLaguerre ((n : ℝ) / 2 - 1) k
  have hode := genLaguerre_ode ((n : ℝ) / 2 - 1) k
  ext x
  rw [schwartzLaplacian_phiC, phiC_apply]
  congr 1
  set t : ℝ := 2 * Real.pi * ‖x‖ ^ 2
  have hode_eval := congrArg (fun q : ℝ[X] => q.eval t) hode
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at hode_eval
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have h2ode : 2 * t * p.derivative.derivative.eval t +
      ((n : ℝ) - 2 * t) * p.derivative.eval t = -2 * (k : ℝ) * p.eval t := by
    linarith
  rw [h2ode]
  ring

private theorem fourier_X_mul_genLaguerre {n : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) k) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((4 * (k : ℝ) + (n : ℝ) - 2 * Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ)) *
        𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) :
          EuclideanSpace ℝ (Fin n) → ℂ) y := by
  set p := genLaguerre ((n : ℝ) / 2 - 1) k
  have hlap := schwartzLaplacian_genLaguerre (n := n) k
  have hlin : schwartzLaplacian (phiC (n := n) p) =
      ((2 * Real.pi : ℝ) : ℂ) • phiC (n := n) (Polynomial.X * p) -
        ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) • phiC (n := n) p := by
    rw [hlap]
    ext x
    simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  have hf := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) =>
    𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) y) hlin
  rw [fourier_schwartzLaplacian] at hf
  have hsub : 𝓕 (((((2 * Real.pi : ℝ) : ℂ) • phiC (n := n) (Polynomial.X * p) -
        ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) • phiC (n := n) p :
          𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ)) y =
      ((2 * Real.pi : ℝ) : ℂ) *
        𝓕 (phiC (n := n) (Polynomial.X * p) : EuclideanSpace ℝ (Fin n) → ℂ) y -
      ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) *
        𝓕 (phiC (n := n) p : EuclideanSpace ℝ (Fin n) → ℂ) y := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
      map_smul, map_smul]
    simp [SchwartzMap.fourier_coe]
  rw [hsub] at hf
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ h2pi_ne
  push_cast at hf ⊢
  linear_combination -hf

/-- **Cohn-Elkies Laguerre-Gaussian Fourier Eigenfunction Theorem** (proved without Bessel
functions, purely via the Laplacian-Fourier identity and Laguerre ODE / 3-term recurrence):
for every dimension `n : ℕ` and degree `k : ℕ`,
`𝓕 (x ↦ L_k^{(n/2 - 1)}(2π‖x‖²) exp(-π‖x‖²))(y) = (-1)^k L_k^{(n/2 - 1)}(2π‖y‖²) exp(-π‖y‖²)`. -/
theorem fourier_radialLaguerre {n : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (ofRealSchwartz (radialPolyGaussian (genLaguerre ((n : ℝ) / 2 - 1) k)
        (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) *
        ((radialPolyGaussian (genLaguerre ((n : ℝ) / 2 - 1) k)
          (2 * Real.pi) Real.pi_pos y : ℝ) : ℂ) := by
  change 𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) : EuclideanSpace ℝ (Fin n) → ℂ) y =
    (((-1 : ℝ) ^ k : ℝ) : ℂ) * phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) y
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [genLaguerre_zero, pow_zero, Complex.ofReal_one, one_mul]
      exact fourier_phiC_one y
    | 1 =>
      have h1 : genLaguerre ((n : ℝ) / 2 - 1) 1 =
          Polynomial.C ((n : ℝ) / 2) - Polynomial.X := by
        rw [genLaguerre_one]
        congr 1; ring
      have hphi1 : phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) 1) =
          (((n : ℝ) / 2 : ℝ) : ℂ) • phiC (n := n) 1 -
            phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) 0) := by
        rw [h1, genLaguerre_zero, mul_one]
        ext x
        simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        push_cast; ring
      rw [hphi1, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
        map_smul]
      simp only [sub_apply, smul_apply, smul_eq_mul,
        SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      rw [fourier_phiC_one y, fourier_X_mul_genLaguerre 0 y, genLaguerre_zero,
        fourier_phiC_one y]
      simp only [phiC_apply, Polynomial.eval_X, Polynomial.eval_one,
        mul_one, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add]
      push_cast; ring
    | k + 2 =>
      have hih0 := ih k (by omega)
      have hih1 := ih (k + 1) (by omega)
      have hrec := genLaguerre_succ_succ ((n : ℝ) / 2 - 1) k
      have hphi_rec : (((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) =
          ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) := by
        ext x
        have hev := congrArg (fun q : ℝ[X] => q.eval (2 * Real.pi * ‖x‖ ^ 2)) hrec
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X] at hev
        simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
          Polynomial.eval_mul, Polynomial.eval_X]
        have hcast := congrArg (fun r : ℝ => (r : ℂ) * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)) hev
        push_cast at hcast ⊢
        linear_combination hcast
      have hf := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) =>
        𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) y) hphi_rec
      have hlhs : 𝓕 (((((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) y =
          (((k + 2 : ℕ) : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y := by
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul]
        simp [SchwartzMap.fourier_coe]
      let gRHS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k)
      have hrhs : 𝓕 (gRHS : EuclideanSpace ℝ (Fin n) → ℂ) y =
          ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y -
          𝓕 (phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) :
              EuclideanSpace ℝ (Fin n) → ℂ) y := by
        dsimp only [gRHS]
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
          map_sub, map_smul, map_smul]
        simp [SchwartzMap.fourier_coe]
      change 𝓕 (((((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) y =
        𝓕 (gRHS : EuclideanSpace ℝ (Fin n) → ℂ) y at hf
      rw [hlhs, hrhs, fourier_X_mul_genLaguerre (k + 1) y, hih1, hih0] at hf
      have hk2_ne : (((k + 2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1)))
      apply mul_left_cancel₀ hk2_ne
      have hevy := congrArg (fun q : ℝ[X] => q.eval (2 * Real.pi * ‖y‖ ^ 2)) hrec
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X] at hevy
      have hcasty := congrArg (fun r : ℝ =>
        (((-1 : ℝ) ^ (k + 2) : ℝ) : ℂ) * (r : ℂ) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) hevy
      rw [hf]
      simp only [phiC_apply] at hcasty ⊢
      push_cast at hcasty ⊢
      rw [pow_succ (-1 : ℂ), pow_succ (-1 : ℂ)] at hcasty ⊢
      linear_combination -hcasty

/-- Linear combination of Laguerre polynomials `∑_{k=0}^M c_k L_k^{(α)}(X)`. -/
noncomputable def laguerreCombo (α : ℝ) (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (M + 1), Polynomial.C (c k) * genLaguerre α k

/-- Sign-twisted dual combination `∑_{k=0}^M (-1)^k c_k L_k^{(α)}(X)`. -/
noncomputable def laguerreDualCombo (α : ℝ) (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (M + 1), Polynomial.C ((-1 : ℝ) ^ (k : ℕ) * c k) * genLaguerre α k

/-- Fourier transform of a Laguerre-Gaussian linear combination flips the sign of odd terms. -/
theorem fourier_radialLaguerreCombo {n M : ℕ} (c : Fin (M + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo ((n : ℝ) / 2 - 1) M c)
        (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((radialPolyGaussian (laguerreDualCombo ((n : ℝ) / 2 - 1) M c)
        (2 * Real.pi) Real.pi_pos y : ℝ) : ℂ) := by
  have hlin : ofRealSchwartz (radialPolyGaussian (E := EuclideanSpace ℝ (Fin n))
        (laguerreCombo ((n : ℝ) / 2 - 1) M c) (2 * Real.pi) Real.pi_pos) =
      ∑ k : Fin (M + 1), (c k : ℂ) •
        ofRealSchwartz (radialPolyGaussian (E := EuclideanSpace ℝ (Fin n))
          (genLaguerre ((n : ℝ) / 2 - 1) k) (2 * Real.pi) Real.pi_pos) := by
    ext x
    simp only [laguerreCombo, radialPolyGaussian_apply, ofRealSchwartz_apply,
      sum_apply, smul_apply, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlin, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
  simp only [map_smul, sum_apply, smul_apply, smul_eq_mul,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  simp_rw [fourier_radialLaguerre]
  simp only [laguerreDualCombo, radialPolyGaussian_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring

end LaguerreFourier

/-! ## Section 6: Concrete Verified Cohn-Elkies Witnesses and `HermiteShortVector` Certificates -/

section ConcreteWitnesses

/-- Helper: construct a `CohnElkiesWitness n` from a Laguerre coefficient vector `c` once we
verify polynomial evaluations `P(t) ≤ 0` for `t ≥ t₀`, `P̂(t) ≥ 0` for `t ≥ 0`, and `P̂(0) > 0`. -/
noncomputable def mkLaguerreWitness {n M : ℕ} (c : Fin (M + 1) → ℝ) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hhat_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo ((n : ℝ) / 2 - 1) M c).eval t)
    (hhat_zero : 0 < (laguerreDualCombo ((n : ℝ) / 2 - 1) M c).eval 0)
    (hfn_nonpos : ∀ t : ℝ, t₀ ≤ t → (laguerreCombo ((n : ℝ) / 2 - 1) M c).eval t ≤ 0) :
    CohnElkiesWitness n where
  fn := radialPolyGaussian (laguerreCombo ((n : ℝ) / 2 - 1) M c) (2 * Real.pi) Real.pi_pos
  radius := Real.sqrt (t₀ / (2 * Real.pi))
  radius_pos := Real.sqrt_pos.mpr (div_pos ht₀ (by positivity))
  fourier_re_nonneg y := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    exact mul_nonneg (hhat_nonneg (2 * Real.pi * ‖y‖ ^ 2) (by positivity)) (Real.exp_pos _).le
  fourier_zero_re_pos := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simpa using hhat_zero
  fn_nonpos_of_norm_ge x hx := by
    rw [radialPolyGaussian_apply]
    have ht : t₀ ≤ 2 * Real.pi * ‖x‖ ^ 2 := by
      have hsq : t₀ / (2 * Real.pi) ≤ ‖x‖ ^ 2 := by
        have hle := Real.sqrt_le_iff.mp hx
        have h2 : Real.sqrt (t₀ / (2 * Real.pi)) ^ 2 ≤ ‖x‖ ^ 2 := by
          nlinarith [Real.sqrt_nonneg (t₀ / (2 * Real.pi)), norm_nonneg x]
        rwa [Real.sq_sqrt (div_pos ht₀ (by positivity)).le] at h2
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      rwa [mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)] at this
    exact mul_nonpos_of_nonpos_of_nonneg (hfn_nonpos _ ht) (Real.exp_pos _).le

/-- Universal degree-1 Laguerre-Gaussian witness in every dimension `n ≥ 1`:
`P(t) = (n + 2) - t`, `P̂(t) = 2 + t`, radius `√((n + 2) / (2π))`, ratio `(n + 2) / 2`. -/
noncomputable def cohnElkiesWitness_deg1 (n : ℕ) : CohnElkiesWitness n :=
  let c : Fin 2 → ℝ := ![(n : ℝ) / 2 + 2, 1]
  mkLaguerreWitness c ((n : ℝ) + 2) (by positivity)
    (fun t ht => by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)
    (by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)
    (fun t ht => by
      rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)

theorem hermiteFactor_deg1 (n : ℕ) :
    (cohnElkiesWitness_deg1 n).hermiteFactor =
      Real.sqrt (((n : ℝ) + 2) / (2 * Real.pi)) * (((n : ℝ) + 2) / 2) ^ ((n : ℝ)⁻¹) := by
  unfold CohnElkiesWitness.hermiteFactor cohnElkiesWitness_deg1 mkLaguerreWitness
  dsimp only
  rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
    radialPolyGaussian_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  rw [laguerreCombo, laguerreDualCombo, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  ring

/-! ### Dimension 4 Explicit Integer Cubic Witness (Beats Blichfeldt and Minkowski) -/

private theorem eval_genLaguerre_dim4_0 (t : ℝ) :
    (genLaguerre (1 : ℝ) 0).eval t = 1 := by
  rw [genLaguerre_zero]; simp

private theorem eval_genLaguerre_dim4_1 (t : ℝ) :
    (genLaguerre (1 : ℝ) 1).eval t = 2 - t := by
  rw [genLaguerre_one]; simp; ring

private theorem eval_genLaguerre_dim4_2 (t : ℝ) :
    (genLaguerre (1 : ℝ) 2).eval t = 3 - 3 * t + t ^ 2 / 2 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (1 : ℝ) 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim4_3 (t : ℝ) :
    (genLaguerre (1 : ℝ) 3).eval t = 4 - 6 * t + 2 * t ^ 2 - t ^ 3 / 6 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (1 : ℝ) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2] at h
  norm_num at h
  linarith

private def dim4Coeffs : Fin 4 → ℝ := ![236, -12, -12, 6]

private theorem eval_dim4_primal (t : ℝ) :
    (laguerreCombo (1 : ℝ) 3 dim4Coeffs).eval t =
      200 + 12 * t + 6 * t ^ 2 - t ^ 3 := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_four]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim4Coeffs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change 236 * (genLaguerre (1 : ℝ) 0).eval t +
      -12 * (genLaguerre (1 : ℝ) 1).eval t +
      -12 * (genLaguerre (1 : ℝ) 2).eval t +
      6 * (genLaguerre (1 : ℝ) 3).eval t = _
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2,
    eval_genLaguerre_dim4_3]
  ring

private theorem eval_dim4_dual (t : ℝ) :
    (laguerreDualCombo (1 : ℝ) 3 dim4Coeffs).eval t =
      (t - 10) ^ 2 * (t + 2) := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_four]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim4Coeffs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change (-1) ^ 0 * 236 * (genLaguerre (1 : ℝ) 0).eval t +
      (-1) ^ 1 * -12 * (genLaguerre (1 : ℝ) 1).eval t +
      (-1) ^ 2 * -12 * (genLaguerre (1 : ℝ) 2).eval t +
      (-1) ^ 3 * 6 * (genLaguerre (1 : ℝ) 3).eval t = _
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2,
    eval_genLaguerre_dim4_3]
  ring

/-- Concrete normalized Cohn-Elkies witness in dimension 4:
`P(t) = 200 + 12t + 6t^2 - t^3`, `P̂(t) = (t - 10)^2 (t + 2)`, `P(0) = P̂(0) = 200`,
radius `r = √(19 / (4π)) ≈ 1.2296 < 123/100` (strictly beating Blichfeldt `1.2488`). -/
noncomputable def cohnElkiesWitness_dim4 : CohnElkiesWitness 4 :=
  have hα : ((4 : ℕ) : ℝ) / 2 - 1 = 1 := by norm_num
  mkLaguerreWitness dim4Coeffs (19 / 2) (by norm_num)
    (fun t ht => by
      rw [hα, eval_dim4_dual]
      exact mul_nonneg (sq_nonneg _) (by linarith))
    (by
      rw [hα, eval_dim4_dual]; norm_num)
    (fun t ht => by
      rw [hα, eval_dim4_primal]
      set s : ℝ := t - 19 / 2
      have hs : 0 ≤ s := sub_nonneg.mpr ht
      have ht_eq : t = 19 / 2 + s := by ring
      rw [ht_eq]
      have hid : 200 + 12 * (19 / 2 + s) + 6 * (19 / 2 + s) ^ 2 - (19 / 2 + s) ^ 3 =
          -(15 / 8 + 579 / 4 * s + 45 / 2 * s ^ 2 + s ^ 3) := by ring
      rw [hid]
      nlinarith [sq_nonneg s, pow_nonneg hs 3])

theorem hermiteFactor_dim4_le :
    cohnElkiesWitness_dim4.hermiteFactor ≤ (123 : ℝ) / 100 := by
  have hα : ((4 : ℕ) : ℝ) / 2 - 1 = 1 := by norm_num
  have hnorm : cohnElkiesWitness_dim4.fn 0 ≤
      (𝓕 (ofRealSchwartz cohnElkiesWitness_dim4.fn :
        EuclideanSpace ℝ (Fin 4) → ℂ) 0).re := by
    unfold cohnElkiesWitness_dim4 mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
      radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα, eval_dim4_primal, eval_dim4_dual]
    norm_num
  refine (cohnElkiesWitness_dim4.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt ((19 / 2 : ℝ) / (2 * Real.pi)) ≤ (123 : ℝ) / 100
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Dimension 4 Certified Cohn-Elkies Bound (`123/100 = 1.23`, beats Blichfeldt `1.2488`)**:
every shortest nonzero vector of a full-rank 4D integer basis satisfies `HermiteShortVector 123 100`. -/
theorem hermiteShortVector_dim4_cohnElkies {B : Basis 4} (hB : B.det ≠ 0) {v : Vector 4}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 4, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 123 100 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim4 hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim4_le)

theorem exists_hermiteShortVector_dim4_cohnElkies {B : Basis 4} (hB : B.det ≠ 0) :
    ∃ v : Vector 4, HermiteShortVector 123 100 B v :=
  exists_hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim4
    (by simpa using hermiteFactor_dim4_le)

/-! ### Dimension 8 Explicit Integer Quintic Witness (Beats Blichfeldt and Minkowski) -/

private theorem eval_genLaguerre_dim8_0 (t : ℝ) :
    (genLaguerre (3 : ℝ) 0).eval t = 1 := by
  rw [genLaguerre_zero]; simp

private theorem eval_genLaguerre_dim8_1 (t : ℝ) :
    (genLaguerre (3 : ℝ) 1).eval t = 4 - t := by
  rw [genLaguerre_one]; simp; ring

private theorem eval_genLaguerre_dim8_2 (t : ℝ) :
    (genLaguerre (3 : ℝ) 2).eval t = 10 - 5 * t + t ^ 2 / 2 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_3 (t : ℝ) :
    (genLaguerre (3 : ℝ) 3).eval t = 20 - 15 * t + 3 * t ^ 2 - t ^ 3 / 6 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_4 (t : ℝ) :
    (genLaguerre (3 : ℝ) 4).eval t =
      35 - 35 * t + 21 / 2 * t ^ 2 - 7 / 6 * t ^ 3 + t ^ 4 / 24 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 2)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_2, eval_genLaguerre_dim8_3] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_5 (t : ℝ) :
    (genLaguerre (3 : ℝ) 5).eval t =
      56 - 70 * t + 28 * t ^ 2 - 14 / 3 * t ^ 3 + 1 / 3 * t ^ 4 - t ^ 5 / 120 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 3)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4] at h
  norm_num at h
  linarith

private def dim8Coeffs : Fin 6 → ℝ := ![69680, -14720, 1264, 960, -528, 120]

private theorem eval_dim8_primal (t : ℝ) :
    (laguerreCombo (3 : ℝ) 5 dim8Coeffs).eval t =
      30880 + 4080 * t + 1328 * t ^ 2 - 104 * t ^ 3 + 18 * t ^ 4 - t ^ 5 := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_six]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim8Coeffs]
  change 69680 * (genLaguerre (3 : ℝ) 0).eval t +
      -14720 * (genLaguerre (3 : ℝ) 1).eval t +
      1264 * (genLaguerre (3 : ℝ) 2).eval t +
      960 * (genLaguerre (3 : ℝ) 3).eval t +
      -528 * (genLaguerre (3 : ℝ) 4).eval t +
      120 * (genLaguerre (3 : ℝ) 5).eval t = _
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2,
    eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4, eval_genLaguerre_dim8_5]
  ring

private theorem eval_dim8_dual (t : ℝ) :
    (laguerreDualCombo (3 : ℝ) 5 dim8Coeffs).eval t =
      (t - 10) ^ 2 * (t - 22) ^ 2 * (t + 2) := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_six]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim8Coeffs]
  change (-1) ^ 0 * 69680 * (genLaguerre (3 : ℝ) 0).eval t +
      (-1) ^ 1 * -14720 * (genLaguerre (3 : ℝ) 1).eval t +
      (-1) ^ 2 * 1264 * (genLaguerre (3 : ℝ) 2).eval t +
      (-1) ^ 3 * 960 * (genLaguerre (3 : ℝ) 3).eval t +
      (-1) ^ 4 * -528 * (genLaguerre (3 : ℝ) 4).eval t +
      (-1) ^ 5 * 120 * (genLaguerre (3 : ℝ) 5).eval t = _
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2,
    eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4, eval_genLaguerre_dim8_5]
  ring

/-- Concrete Cohn-Elkies quintic witness in dimension 8:
`P̂(t) = (t - 10)^2 (t - 22)^2 (t + 2)`, `t₀ = 35/2`, effective Hermite factor
`√(35 / (4π)) * (193 / 605)^(1/8) ≈ 1.4468 < 29/20 = 1.45` (strictly beating Blichfeldt `1.4516`). -/
noncomputable def cohnElkiesWitness_dim8 : CohnElkiesWitness 8 :=
  have hα : ((8 : ℕ) : ℝ) / 2 - 1 = 3 := by norm_num
  mkLaguerreWitness dim8Coeffs (35 / 2) (by norm_num)
    (fun t ht => by
      rw [hα, eval_dim8_dual]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))
    (by
      rw [hα, eval_dim8_dual]; norm_num)
    (fun t ht => by
      rw [hα, eval_dim8_primal]
      set s : ℝ := t - 35 / 2
      have hs : 0 ≤ s := sub_nonneg.mpr ht
      have ht_eq : t = 35 / 2 + s := by ring
      rw [ht_eq]
      have hid : 30880 + 4080 * (35 / 2 + s) + 1328 * (35 / 2 + s) ^ 2 -
          104 * (35 / 2 + s) ^ 3 + 18 * (35 / 2 + s) ^ 4 - (35 / 2 + s) ^ 5 =
          -(48015 / 32 + 2048965 / 16 * s + 98603 / 4 * s ^ 2 +
            3813 / 2 * s ^ 3 + 139 / 2 * s ^ 4 + s ^ 5) := by ring
      rw [hid]
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      have h3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
      have h4 : 0 ≤ s ^ 4 := pow_nonneg hs 4
      have h5 : 0 ≤ s ^ 5 := pow_nonneg hs 5
      linarith)

theorem hermiteFactor_dim8_le :
    cohnElkiesWitness_dim8.hermiteFactor ≤ (29 : ℝ) / 20 := by
  have hα : ((8 : ℕ) : ℝ) / 2 - 1 = 3 := by norm_num
  have hfac_eq : cohnElkiesWitness_dim8.hermiteFactor =
      Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) * ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹) := by
    unfold CohnElkiesWitness.hermiteFactor cohnElkiesWitness_dim8 mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
      radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα, eval_dim8_primal, eval_dim8_dual]
    norm_num
  rw [hfac_eq]
  have hpow8 : (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) *
      ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 ≤ ((29 : ℝ) / 20) ^ 8 := by
    have hsqrt8 : (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 8 =
        ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 := by
      have hnn : 0 ≤ (35 / 2 : ℝ) / (2 * Real.pi) := by positivity
      calc (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 8
          = ((Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 2) ^ 4 := by ring
        _ = ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 := by rw [Real.sq_sqrt hnn]
    have hrat8 : (((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 = (193 : ℝ) / 605 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, hsqrt8, hrat8]
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hfrac : (35 / 2 : ℝ) / (2 * Real.pi) ≤ (35 / 2 : ℝ) / (2 * 3.1415) := by
      gcongr
    calc ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 * (193 / 605)
        ≤ ((35 / 2 : ℝ) / (2 * 3.1415)) ^ 4 * (193 / 605) := by gcongr
      _ ≤ ((29 : ℝ) / 20) ^ 8 := by norm_num
  by_contra hlt
  push Not at hlt
  have hpow_gt : ((29 : ℝ) / 20) ^ 8 <
      (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) * ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

/-- **Dimension 8 Certified Cohn-Elkies Bound (`29/20 = 1.45`, beats Blichfeldt `1.4516`)**:
every shortest nonzero vector of a full-rank 8D integer basis satisfies `HermiteShortVector 29 20`. -/
theorem hermiteShortVector_dim8_cohnElkies {B : Basis 8} (hB : B.det ≠ 0) {v : Vector 8}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 8, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 29 20 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8 hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim8_le)

theorem exists_hermiteShortVector_dim8_cohnElkies {B : Basis 8} (hB : B.det ≠ 0) :
    ∃ v : Vector 8, HermiteShortVector 29 20 B v :=
  exists_hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8
    (by simpa using hermiteFactor_dim8_le)

end ConcreteWitnesses

end HermiteSVP.AnthropicLattice.CohnElkies
