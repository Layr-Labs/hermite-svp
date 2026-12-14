import PrefixCertificate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Determinant and lattice transfer for bounded-precision rounding

The supporting lemmas compare prefix scales exactly, bound the change in
determinant-relative length under a small deformation, and recover and lift
integer lattice coefficients. The construction meeting the actual bit cap
is in SvpTriangularRounding.lean.
-/

open Matrix MeasureTheory
open scoped ENNReal Matrix

namespace HermiteSVP.Precision

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The determinant-relative scale of a positive-rank basis or sublattice. -/
noncomputable def rootDet (d : ℝ) (n : ℕ) : ℝ := d ^ ((n : ℝ)⁻¹)

theorem rootDet_nonneg (d : ℝ) (n : ℕ) (h : 0 ≤ d) : 0 ≤ rootDet d n :=
  Real.rpow_nonneg h _

/-- Put a column in Euclidean space with the usual 2-norm. -/
def column {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (i : Fin k) : Space n :=
  WithLp.toLp 2 (B.col i)

/-- For nonnegative Gram determinants, compare normalized scales by integer powers,
without computing an approximate root. -/
theorem gram_scale_le_iff {a b : ℝ} {i j : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : i ≠ 0) (hj : j ≠ 0) :
    rootDet (Real.sqrt a) i ≤ rootDet (Real.sqrt b) j ↔ a ^ j ≤ b ^ i := by
  have hia : 0 ≤ rootDet (Real.sqrt a) i := rootDet_nonneg _ _ (Real.sqrt_nonneg _)
  have hjb : 0 ≤ rootDet (Real.sqrt b) j := rootDet_nonneg _ _ (Real.sqrt_nonneg _)
  have hpowA : (rootDet (Real.sqrt a) i) ^ i = Real.sqrt a :=
    Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) hi
  have hpowB : (rootDet (Real.sqrt b) j) ^ j = Real.sqrt b :=
    Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) hj
  have hq : i * j * 2 ≠ 0 := by positivity
  have hEqA : (rootDet (√a) i) ^ (i * j * 2) = a ^ j := by
    rw [show i * j * 2 = i * 2 * j by ac_rfl, pow_mul, pow_mul, hpowA,
      Real.sq_sqrt ha]
  have hEqB : (rootDet (√b) j) ^ (i * j * 2) = b ^ i := by
    rw [show i * j * 2 = j * 2 * i by ac_rfl, pow_mul, pow_mul, hpowB,
      Real.sq_sqrt hb]
  rw [← hEqA, ← hEqB]
  exact (pow_le_pow_iff_left₀ hia hjb hq).symm

noncomputable abbrev action {n : ℕ} (A : Square n) : Space n →L[ℝ] Space n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

theorem action_det {n : ℕ} (A : Square n) :
    LinearMap.det (action A : Space n →ₗ[ℝ] Space n) = A.det := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- Bound the determinant by enclosing the image of the unit ball in the radius-`c` ball. -/
theorem abs_det_le_of_bound {n : ℕ} (A : Square n) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, ‖action A x‖ ≤ c * ‖x‖) : |A.det| ≤ c ^ n := by
  let μ : Measure (Space n) := volume
  let U : Set (Space n) := Metric.ball 0 1
  have hsub : (action A : Space n →ₗ[ℝ] Space n) '' U ⊆ Metric.ball 0 c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    exact (h x).trans_lt (by simpa using mul_lt_mul_of_pos_left hx hc)
  have hm := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_image_linearMap, action_det,
    Measure.addHaar_ball_of_pos μ 0 hc] at hm
  have finrank_eq : Module.finrank ℝ (Space n) = n := by simp
  rw [finrank_eq] at hm
  have hU0 : μ U ≠ 0 := (Metric.measure_ball_pos μ (0 : Space n) zero_lt_one).ne'
  have hUtop : μ U ≠ ⊤ := measure_ball_lt_top.ne
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.mul_le_mul_iff_right hU0 hUtop).mp (by simpa only [mul_comm] using hm))

def castBasis {n : ℕ} (Z : Basis n) : Square n :=
  Z.map (fun z : ℤ => (z : ℝ))

theorem castBasis_det {n : ℕ} (Z : Basis n) : (castBasis Z).det = (Z.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Z).symm

private theorem action_mul_apply {n : ℕ} (A B : Square n) (x : Space n) :
    action (A * B) x = action A (action B x) := by
  exact DFunLike.congr_fun (map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B) x

private theorem action_add_one {n : ℕ} (E : Square n) (x : Space n) :
    action (1 + E) x = x + action E x := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  change f (1 + E) x = x + f E x
  rw [map_add, map_one]
  rfl

private theorem action_smul_apply {n : ℕ} (s : ℝ) (A : Square n) (x : Space n) :
    action (s • A) x = s • action A x := by
  exact DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) s A) x

theorem perturbation_bounds {n : ℕ} (F : Square n) {η : ℝ}
    (hF : ‖action F‖ ≤ η) (x : Space n) :
    (1 - η) * ‖x‖ ≤ ‖action (1 + F) x‖ ∧
    ‖action (1 + F) x‖ ≤ (1 + η) * ‖x‖ := by
  have hx := (action F).le_opNorm x
  have hFx : ‖action F x‖ ≤ η * ‖x‖ :=
    hx.trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  rw [action_add_one]
  constructor
  · have ht := norm_sub_le (x + action F x) (action F x)
    rw [add_sub_cancel_right] at ht
    linarith
  · exact (norm_add_le _ _).trans (by linarith)

theorem perturbation_det_ne_zero {n : ℕ} (F : Square n) {η : ℝ}
    (hF : ‖action F‖ ≤ η) (hη : η < 1) :
    (1 + F).det ≠ 0 := by
  have hinj : Function.Injective (action (1 + F)) := by
    intro x y hxy
    have hz : action (1 + F) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h := (perturbation_bounds F hF (x - y)).1
    rw [hz, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h (by linarith)) (norm_nonneg _)))
  have hdet : LinearMap.det (action (1 + F) : Space n →ₗ[ℝ] Space n) ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr hinj
  simpa only [action_det] using hdet

theorem rootDet_mul (a b : ℝ) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootDet (a * b) n = rootDet a n * rootDet b n := by
  simp only [rootDet, Real.mul_rpow ha hb]

theorem rootDet_pow {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0) :
    rootDet (a ^ n) n = a := Real.pow_rpow_inv_natCast ha hn

/-- Rounding expressed as a small relative deformation. This form proves the
loss for every short oracle answer, rather than just for a shortest vector. -/
theorem transfer_of_relative_error {n : ℕ} (hn : n ≠ 0) (A R F : Square n)
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hR : R = (1 + F) * (s • A)) (hF : ‖action F‖ ≤ 1 / 201)
    (x : Space n) (hshort : ‖action R x‖ ≤ γ * rootDet |R.det| n) :
    R.det ≠ 0 ∧ ‖action A x‖ ≤ (101 / 100) * γ * rootDet |A.det| n := by
  have hFd := perturbation_det_ne_zero F hF (by norm_num)
  have hFR : |(1 + F).det| ≤ (1 + (1 : ℝ) / 201) ^ n :=
    abs_det_le_of_bound (1 + F) (by norm_num) fun y => (perturbation_bounds F hF y).2
  have hd : R.det = (1 + F).det * (s ^ n * A.det) := by
    rw [hR, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
  have hdroot :
      rootDet |R.det| n ≤ (1 + (1 : ℝ) / 201) * s * rootDet |A.det| n := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.le _), rootDet_mul _ _ _
      (abs_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (abs_nonneg _)),
      rootDet_mul _ _ _ (pow_nonneg hs.le _) (abs_nonneg _), rootDet_pow hs.le hn]
    have hh : rootDet |(1 + F).det| n ≤ 1 + (1 : ℝ) / 201 := by
      have hmono := Real.rpow_le_rpow (abs_nonneg _) hFR
        (show 0 ≤ ((n : ℝ)⁻¹) by positivity)
      rwa [← rootDet, ← rootDet, rootDet_pow (by norm_num) hn] at hmono
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le (rootDet_nonneg _ _ (abs_nonneg _)))
  have hl := (perturbation_bounds F hF (action (s • A) x)).1
  rw [← action_mul_apply, ← hR, action_smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hl
  have htop := hshort.trans (mul_le_mul_of_nonneg_left hdroot hγ)
  refine ⟨by rw [hd]; exact mul_ne_zero hFd (mul_ne_zero (pow_ne_zero _ hs.ne') hA), ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (1 - (1 : ℝ) / 201) * s by positivity)
  calc
    ((1 - (1 : ℝ) / 201) * s) * ‖action A x‖ ≤ ‖action R x‖ := by simpa [mul_assoc] using hl
    _ ≤ γ * ((1 + (1 : ℝ) / 201) * s * rootDet |A.det| n) := htop
    _ = ((1 - (1 : ℝ) / 201) * s) * ((101 / 100) * γ * rootDet |A.det| n) := by ring

/-- Entrywise bounds imply the Euclidean operator-norm bound `n * c`. -/
theorem opNorm_le_of_entry_bound {n : ℕ} (E : Square n) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ i j, |E i j| ≤ c) : ‖action E‖ ≤ n * c := by
  refine (action E).opNorm_le_bound (by positivity) fun x => ?_
  have hcs : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)
    simpa [EuclideanSpace.real_norm_sq_eq] using h
  have hcoord (i : Fin n) : |action E x i| ≤ c * ∑ j, |x j| := by
    change |∑ j, E i j * x j| ≤ _
    calc
      |∑ j, E i j * x j| ≤ ∑ j, |E i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * |x j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖action E x‖ ^ 2 = ∑ i, (action E x i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ _i : Fin n, (c * ∑ j, |x j|) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (action E x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
    _ = (n : ℝ) * c ^ 2 * (∑ j, |x j|) ^ 2 := by simp [mul_pow, mul_assoc]
    _ ≤ (n : ℝ) * c ^ 2 * ((n : ℝ) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((n : ℝ) * c * ‖x‖) ^ 2 := by ring

/-- Embed the integer coefficient vector without changing the coefficients. -/
def intCoords {n : ℕ} (v : Vector n) : Space n :=
  WithLp.toLp 2 fun i => (v i : ℝ)

theorem intCoords_injective {n : ℕ} : Function.Injective (@intCoords n) := by
  intro v w h
  funext i
  exact_mod_cast (show (v i : ℝ) = (w i : ℝ) from congrArg (fun x : Space n => x i) h)

@[simp] theorem intCoords_zero {n : ℕ} : intCoords (0 : Vector n) = 0 := rfl

theorem action_of_inLattice_coeff {n : ℕ} (Z : Basis n) (v z : Vector n)
    (hz : ∀ i, v i = ∑ j, Z i j * z j) :
    action (castBasis Z) (intCoords z) = intCoords v := by
  ext i
  change ∑ j, (Z i j : ℝ) * (z j : ℝ) = (v i : ℝ)
  rw [hz i]
  push_cast
  rfl

theorem norm_intCoords {n : ℕ} (v : Vector n) :
    ‖intCoords v‖ = Real.sqrt (squaredNorm v : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp [intCoords, squaredNorm, sq_abs]

theorem action_injective_of_det_ne_zero {n : ℕ} (A : Square n) (hA : A.det ≠ 0) :
    Function.Injective (action A) := by
  intro x y h
  have hz := congrArg (action A⁻¹) h
  rw [← action_mul_apply, ← action_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)] at hz
  have h1 (z : Space n) : action (1 : Square n) z = z := by
    exact DFunLike.congr_fun (map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))) z
  simpa only [h1] using hz

/-- The integer lattice generated by the original real columns. -/
def realColumnLattice {n : ℕ} (B : Square n) : Submodule ℤ (Space n) :=
  Submodule.span ℤ (Set.range (column B))

theorem action_as_columns {n : ℕ} (A : Square n) (x : Fin n → ℝ) :
    action A (WithLp.toLp 2 x) = ∑ i, x i • column A i := by
  ext i
  simp [action, column, Matrix.mulVec, dotProduct, mul_comm]

/--
info: 'HermiteSVP.Precision.gram_scale_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gram_scale_le_iff

end HermiteSVP.Precision
