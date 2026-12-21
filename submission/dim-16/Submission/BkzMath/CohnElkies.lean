import Submission.BkzMath.Blichfeldt
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Analytic.Binomial

/-!
# Cohn–Elkies Linear Programming Bound for Upper-Triangular Lattices

Formalizes the Cohn–Elkies (2003) linear programming upper bound on Hermite's constant
(`Ann. of Math. 157 (2003), 689–714`) via:
1. 1D shifted complex Gaussian Poisson summation (from Mathlib's `Complex.tsum_exp_neg_quadratic`).
2. `d`-dimensional upper-triangular lattice Gaussian Poisson summation by induction on `d`.
3. Generalized Laguerre eigenfunction Poisson summation via the generating function
   `(1 - s)^(-d/2) exp(-u s / (1 - s)) = ∑' j, L_j^(d/2 - 1)(u) s^j` and `tsum_comm'`.
4. Exact integer-scaled factored + nonnegative-residual polynomial positivity certificates.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.CohnElkies

open scoped BigOperators Nat Matrix

/-! ## Section 1: 1D Shifted Gaussian Summability & Poisson Summation -/

lemma complex_tsum_mul_left {α : Type*} (c : ℂ) (f : α → ℂ) :
    (∑' x, c * f x) = c * ∑' x, f x :=
  tsum_mul_left

lemma complex_tsum_comm {α β : Type*} {G : α → β → ℂ} (hG : Summable (Function.uncurry G)) :
    (∑' a, ∑' b, G a b) = ∑' b, ∑' a, G a b := by
  have hrow : ∀ a, Summable (fun b => G a b) := fun a =>
    hG.comp_injective (show Function.Injective (fun b : β => (a, b)) from fun _ _ h => (Prod.mk.inj h).2)
  have hcol : ∀ b, Summable (fun a => G a b) := fun b =>
    hG.comp_injective (show Function.Injective (fun a : α => (a, b)) from fun _ _ h => (Prod.mk.inj h).1)
  exact (hG.tsum_comm' hrow hcol).symm

lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))).mpr ⟨fun a => ?_, ?_⟩
  · exact hg.mul_left (f a)
  · simp_rw [tsum_mul_left]
    exact hf.mul_right _

lemma norm_cexp_real_add_imag (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ))‖ = Real.exp x := by
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re]

lemma nat_le_sq_real (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
  rcases k with _ | k'
  · simp
  · have : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
    nlinarith

lemma summable_exp_neg_mul_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk := nat_le_sq_real k
  nlinarith

lemma tsum_exp_neg_mul_int_shift_le {c : ℝ} (hc : 0 < c) (σ : ℝ) :
    Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) + σ) ^ 2)) ∧
      (∑' n : ℤ, Real.exp (-c * ((n : ℝ) + σ) ^ 2)) ≤ 2 / (1 - Real.exp (-c)) := by
  let m : ℤ := ⌊σ⌋
  let f : ℝ := σ - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le σ)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one σ)
  have hshift : ∀ n : ℤ, ((n - m : ℤ) : ℝ) + σ = (n : ℝ) + f := by
    intro n; dsimp [f]; push_cast; ring
  let g : ℤ → ℝ := fun n => Real.exp (-c * ((n : ℝ) + f) ^ 2)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hpos_le : ∀ k : ℕ, g (k : ℤ) ≤ (Real.exp (-c)) ^ k := by
    intro k
    dsimp [g]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ ((k : ℝ) + f) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 := nat_le_sq_real k
      nlinarith
    push_cast
    nlinarith
  have hneg_le : ∀ k : ℕ, g (-(k + 1 : ℕ) : ℤ) ≤ (Real.exp (-c)) ^ k := by
    intro k
    dsimp [g]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1f : 0 < 1 - f := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 := nat_le_sq_real k
    have hsq : (((-(k + 1 : ℕ) : ℤ) : ℝ) + f) ^ 2 = ((k : ℝ) + (1 - f)) ^ 2 := by push_cast; ring
    have hcast : (( -(↑k + 1 : ℤ) : ℤ) : ℝ) = ((-(k + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
    have hk : (k : ℝ) ≤ ((k : ℝ) + (1 - f)) ^ 2 := by nlinarith
    rw [hcast, hsq]
    nlinarith
  have hsum_pos : Summable (fun k : ℕ => g (k : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hpos_le hgeom
  have hsum_neg : Summable (fun k : ℕ => g (-(k + 1 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hneg_le hgeom
  -- Reindex `ℤ ≃ ℕ ⊕ ℕ` via `n ≥ 0 ↦ inl n.toNat`, `n < 0 ↦ inr (-n - 1).toNat`
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun s => match s with | .inl k => (k : ℤ) | .inr k => -(k + 1 : ℕ)
      invFun := fun n => if 0 ≤ n then .inl n.toNat else .inr (-n - 1).toNat
      left_inv := fun s => by
        cases s with
        | inl k => simp
        | inr k =>
          have hlt : ¬ (0 ≤ (-(k + 1 : ℕ) : ℤ)) := by omega
          simp only [hlt, ↓reduceIte]
          congr 1; omega
      right_inv := fun n => by
        by_cases hn : 0 ≤ n
        · simp [hn, Int.toNat_of_nonneg hn]
        · simp only [hn, ↓reduceIte]
          omega }
  have hhas_e : HasSum (g ∘ e) ((∑' k : ℕ, g (k : ℤ)) + ∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ)) :=
    HasSum.sum (f := g ∘ e) hsum_pos.hasSum hsum_neg.hasSum
  have hsum_e : Summable (g ∘ e) := hhas_e.summable
  have hsum_g : Summable g := (Equiv.summable_iff e).mp hsum_e
  have htsum_g : ∑' n : ℤ, g n ≤ 2 / (1 - Real.exp (-c)) := by
    rw [← e.tsum_eq g]
    change ∑' s : ℕ ⊕ ℕ, (g ∘ e) s ≤ _
    rw [hhas_e.tsum_eq]
    have h1 := hsum_pos.tsum_le_tsum hpos_le hgeom
    have h2 := hsum_neg.tsum_le_tsum hneg_le hgeom
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))] at h1 h2
    rw [div_eq_mul_inv]
    linarith
  have hsum_orig : Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) + σ) ^ 2)) := by
    rw [← (Equiv.subRight m).summable_iff]
    simpa only [Function.comp_def, Equiv.subRight_apply, hshift] using hsum_g
  refine ⟨hsum_orig, ?_⟩
  rw [← (Equiv.subRight m).tsum_eq]
  simpa only [Equiv.subRight_apply, hshift] using htsum_g

lemma tsum_gaussian_1d (r : ℝ) (hr : 0 < r) (σ y : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (r : ℂ) ^ 2 * ((n : ℂ) + (σ : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (n : ℂ))) =
    ((1 / r : ℝ) : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (σ : ℂ)) *
      ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (r : ℂ) ^ 2 * ((m : ℂ) - (y : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (σ : ℂ) * (m : ℂ)) := by
  let a : ℂ := ((r ^ 2 : ℝ) : ℂ)
  have ha : 0 < a.re := by
    change 0 < ((r ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hr
  let b : ℂ := -(r : ℂ) ^ 2 * (σ : ℂ) + Complex.I * (y : ℂ)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ha_sqrt : a ^ (1 / 2 : ℂ) = (r : ℂ) := by
    dsimp [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg r)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
  have hlhs_term : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (r : ℂ) ^ 2 * ((n : ℂ) + (σ : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (n : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (r : ℂ) ^ 2 * (σ : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    dsimp [a, b]
    push_cast
    ring
  have hrhs_term : ∀ m : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (r : ℂ) ^ 2 * (σ : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) / a * ((m : ℂ) + Complex.I * b) ^ 2) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (σ : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) / (r : ℂ) ^ 2 * ((m : ℂ) - (y : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (σ : ℂ) * (m : ℂ)) := by
    intro m
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [a, b]
    push_cast
    have hstep : (m : ℂ) + Complex.I * (-(r : ℂ) ^ 2 * (σ : ℂ) + Complex.I * (y : ℂ)) =
        ((m : ℂ) - (y : ℂ)) - Complex.I * (r : ℂ) ^ 2 * (σ : ℂ) := by
      linear_combination (y : ℂ) * Complex.I_sq
    rw [hstep]
    field_simp [hr_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hlhs_term]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic ha b, ha_sqrt]
  rw [show ((1 / r : ℝ) : ℂ) = 1 / (r : ℂ) by push_cast; rfl]
  rw [← mul_assoc, mul_comm (Complex.exp _) (1 / (r : ℂ)), mul_assoc, ← tsum_mul_left]
  simp_rw [hrhs_term]
  rw [tsum_mul_left, ← mul_assoc]

/-! ## Section 2: `d`-Dimensional Upper-Triangular Lattice Gaussian Poisson Summation -/

def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Tail submatrix of an upper-triangular `(d + 1) × (d + 1)` matrix. -/
def tailMat {d : ℕ} (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => R i.succ j.succ

lemma tailMat_isUpperTriangular {d : ℕ} {R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hupper : R.IsUpperTriangular) : (tailMat R).IsUpperTriangular := by
  intro i j hij
  exact hupper (Fin.succ_lt_succ_iff.mpr hij)

lemma tailMat_diag_pos {d : ℕ} {R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hdiag : ∀ u : Fin (d + 1), 0 < R u u) : ∀ u : Fin d, 0 < tailMat R u u :=
  fun u => hdiag u.succ

lemma upperTriangular_isUnit_det {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) : IsUnit R.det := by
  rw [Matrix.det_of_isUpperTriangular hupper]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_pos (fun u _ => hdiag u)).ne'

lemma upperTriangular_transpose_mul_inv_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) :
    Rᵀ * R⁻¹ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul R (upperTriangular_isUnit_det R hupper hdiag),
    Matrix.transpose_one]

/-- Explicit block decomposition of `R⁻¹ᵀ` for an upper-triangular `(d + 1) × (d + 1)` matrix `R`. -/
lemma upperTriangular_invT_mulVec_succ {d : ℕ}
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin (d + 1), 0 < R u u)
    (w : Fin (d + 1) → ℝ) :
    let a := R 0 0
    let v : Fin d → ℝ := fun j => R 0 j.succ
    let R' := tailMat R
    R⁻¹ᵀ.mulVec w 0 = w 0 / a ∧
    ∀ i : Fin d,
      R⁻¹ᵀ.mulVec w i.succ =
        (R'⁻¹ᵀ).mulVec (fun j => w j.succ - (w 0 / a) * v j) i := by
  intro a v R'
  have ha_pos : 0 < a := hdiag 0
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hR'_upper := tailMat_isUpperTriangular hupper
  have hR'_diag := tailMat_diag_pos hdiag
  let M' : Matrix (Fin d) (Fin d) ℝ := R'⁻¹ᵀ
  have hR'M' : R'ᵀ * M' = 1 := upperTriangular_transpose_mul_inv_transpose R' hR'_upper hR'_diag
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Fin.cases
      (Fin.cases a⁻¹ (fun _ => 0))
      (fun i => Fin.cases (-a⁻¹ * M'.mulVec v i) (fun j => M' i j))
  have hRM : Rᵀ * M = 1 := by
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
    · -- (0, 0)
      have htail0 : ∀ k : Fin d, R k.succ 0 = 0 := fun k => hupper (Fin.succ_pos k)
      simp [M, Matrix.transpose_apply, htail0, a, mul_inv_cancel₀ ha_ne]
    · -- (0, j.succ)
      have htail0 : ∀ k : Fin d, R k.succ 0 = 0 := fun k => hupper (Fin.succ_pos k)
      simp [M, Matrix.transpose_apply, htail0, (Fin.succ_ne_zero j).symm]
    · -- (i.succ, 0)
      have hsum : ∑ k : Fin d, Rᵀ i.succ k.succ * (-a⁻¹ * M'.mulVec v k) =
          -a⁻¹ * (R'ᵀ * M').mulVec v i := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, R', tailMat]
        ring
      simp only [M, Fin.cases_succ, Fin.cases_zero, Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte]
      rw [hsum, hR'M', Matrix.one_mulVec]
      simp only [Matrix.transpose_apply, v]
      ring
    · -- (i.succ, j.succ)
      have hsum : ∑ k : Fin d, Rᵀ i.succ k.succ * M' k j = (R'ᵀ * M') i j := by
        rw [Matrix.mul_apply]
        rfl
      simp only [M, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
      rw [hsum, hR'M']
      simp [Matrix.one_apply]
  have hM_eq : R⁻¹ᵀ = M := by
    have hunit : IsUnit Rᵀ.det := by
      rw [Matrix.det_transpose]; exact upperTriangular_isUnit_det R hupper hdiag
    have hmul : (Rᵀ)⁻¹ * (Rᵀ * M) = M := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Rᵀ hunit, Matrix.one_mul]
    rw [hRM, Matrix.mul_one, ← Matrix.transpose_nonsing_inv] at hmul
    exact hmul
  rw [hM_eq]
  constructor
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [M, div_eq_mul_inv, mul_comm]
  · intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [M, Fin.cases_succ, Fin.cases_zero]
    rw [show M'.mulVec (fun j => w j.succ - w 0 / a * v j) i =
        M'.mulVec (fun j => w j.succ) i - (w 0 / a) * M'.mulVec v i by
      rw [show (fun j => w j.succ - w 0 / a * v j) =
          (fun j => w j.succ) - (w 0 / a) • v from rfl,
        Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]]
    simp only [Matrix.mulVec, dotProduct, div_eq_mul_inv]
    ring

lemma summable_upperTriangular_gaussian : ∀ (d : ℕ)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (_hupper : R.IsUpperTriangular) (_hdiag : ∀ u : Fin d, 0 < R u u)
    (s : Fin d → ℝ),
    Summable (fun z : Fin d → ℤ =>
      Real.exp (-Real.pi * normSq (R.mulVec (fun j => (z j : ℝ) + s j))))
  | 0, _, _, _, _ => by
    have : Finite (Fin 0 → ℤ) := inferInstance
    exact Summable.of_finite
  | d + 1, R, hupper, hdiag, s => by
    let a := R 0 0
    have ha_pos : 0 < a := hdiag 0
    have ha_ne : a ≠ 0 := ha_pos.ne'
    let v : Fin d → ℝ := fun j => R 0 j.succ
    let R' := tailMat R
    let s' : Fin d → ℝ := fun j => s j.succ
    let e : ((Fin d → ℤ) × ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.2 p.1
        invFun := fun z => (fun j => z j.succ, z 0)
        left_inv := fun ⟨z', z0⟩ => by ext <;> simp
        right_inv := fun z => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    rw [← e.summable_iff]
    let σ : (Fin d → ℤ) → ℝ := fun z' =>
      s 0 + a⁻¹ * ∑ j : Fin d, v j * ((z' j : ℝ) + s' j)
    have hsplit : ∀ p : (Fin d → ℤ) × ℤ,
        Real.exp (-Real.pi * normSq (R.mulVec (fun j => (e p j : ℝ) + s j))) =
        Real.exp (-Real.pi * normSq (R'.mulVec (fun j => (p.1 j : ℝ) + s' j))) *
          Real.exp (-(Real.pi * a ^ 2) * ((p.2 : ℝ) + σ p.1) ^ 2) := by
      intro ⟨z', z0⟩
      rw [← Real.exp_add]
      congr 1
      unfold normSq
      rw [Fin.sum_univ_succ]
      have h0 : R.mulVec (fun j => (e (z', z0) j : ℝ) + s j) 0 = a * ((z0 : ℝ) + σ z') := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        have hR00 : R 0 0 ≠ 0 := ha_ne
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, σ, a, v, s']
        field_simp [hR00]
        ring
      have hsucc : ∀ i : Fin d,
          R.mulVec (fun j => (e (z', z0) j : ℝ) + s j) i.succ =
            R'.mulVec (fun j => (z' j : ℝ) + s' j) i := by
        intro i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
        have hzero : R i.succ 0 = 0 := hupper (Fin.succ_pos i)
        simp [hzero, e, R', tailMat, s']
      rw [h0]
      simp_rw [hsucc]
      ring
    simp_rw [Function.comp_def, hsplit]
    have hc_pos : 0 < Real.pi * a ^ 2 := by positivity
    let C : ℝ := 2 / (1 - Real.exp (-(Real.pi * a ^ 2)))
    have hih := summable_upperTriangular_gaussian d R'
      (tailMat_isUpperTriangular hupper) (tailMat_diag_pos hdiag) s'
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨fun z' => ?_, ?_⟩
    · dsimp only
      exact (tsum_exp_neg_mul_int_shift_le hc_pos (σ z')).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun z' => ?_)
        (hih.mul_right C)
      dsimp only
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_int_shift_le hc_pos (σ z')).2 (Real.exp_pos _).le

lemma summable_upperTriangular_invT_gaussian : ∀ (d : ℕ)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (_hupper : R.IsUpperTriangular) (_hdiag : ∀ u : Fin d, 0 < R u u)
    (y : Fin d → ℝ),
    Summable (fun w : Fin d → ℤ =>
      Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - y j)))) ∧
    (∑' w : Fin d → ℤ,
      Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - y j)))) ≤
      ∏ u : Fin d, (2 / (1 - Real.exp (-(Real.pi / (R u u) ^ 2))))
  | 0, _, _, _, _ => by
    have : Unique (Fin 0 → ℤ) := inferInstance
    refine ⟨Summable.of_finite, ?_⟩
    simp [normSq]
  | d + 1, R, hupper, hdiag, y => by
    let a := R 0 0
    have ha_pos : 0 < a := hdiag 0
    let v : Fin d → ℝ := fun j => R 0 j.succ
    let R' := tailMat R
    have hR'_upper := tailMat_isUpperTriangular hupper
    have hR'_diag := tailMat_diag_pos hdiag
    let y' : Fin d → ℝ := fun j => y j.succ
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun j => w j.succ)
        left_inv := fun ⟨w0, w'⟩ => by ext <;> simp
        right_inv := fun w => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let yEff : ℤ → Fin d → ℝ := fun w0 j => y' j + ((w0 : ℝ) - y 0) / a * v j
    have hsplit : ∀ p : ℤ × (Fin d → ℤ),
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j))) =
        Real.exp (-(Real.pi / a ^ 2) * ((p.1 : ℝ) + (-y 0)) ^ 2) *
          Real.exp (-Real.pi * normSq (R'⁻¹ᵀ.mulVec (fun j => (p.2 j : ℝ) - yEff p.1 j))) := by
      intro ⟨w0, w'⟩
      rw [← Real.exp_add]
      congr 1
      have hinv := upperTriangular_invT_mulVec_succ R hupper hdiag
        (fun j => (e (w0, w') j : ℝ) - y j)
      unfold normSq
      rw [Fin.sum_univ_succ, hinv.1]
      have htail :
          ∑ i : Fin d, (R⁻¹ᵀ.mulVec (fun j => (e (w0, w') j : ℝ) - y j) i.succ) ^ 2 =
          ∑ i : Fin d, (R'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ) - yEff w0 j) i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hinv.2 i]
        congr 2
        ext j
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, yEff, y', v]
        ring
      rw [htail]
      simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, a]
      ring
    have hc_pos : 0 < Real.pi / a ^ 2 := by positivity
    let C0 : ℝ := 2 / (1 - Real.exp (-(Real.pi / a ^ 2)))
    let C' : ℝ := ∏ u : Fin d, (2 / (1 - Real.exp (-(Real.pi / (R' u u) ^ 2))))
    have hC'_nn : 0 ≤ C' := Finset.prod_nonneg fun u _ => by
      have hpos : 0 < Real.pi / (R' u u) ^ 2 := by have := hR'_diag u; positivity
      have hlt : Real.exp (-(Real.pi / (R' u u) ^ 2)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
      exact div_nonneg (by norm_num) (by linarith)
    have hprod_sum : Summable (fun p : ℤ × (Fin d → ℤ) =>
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j)))) := by
      simp_rw [hsplit]
      refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨fun w0 => ?_, ?_⟩
      · dsimp only
        exact (summable_upperTriangular_invT_gaussian d R' hR'_upper hR'_diag (yEff w0)).1.mul_left _
      · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun w0 => ?_)
          ((tsum_exp_neg_mul_int_shift_le hc_pos (-y 0)).1.mul_right C')
        dsimp only
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left
          (summable_upperTriangular_invT_gaussian d R' hR'_upper hR'_diag (yEff w0)).2
          (Real.exp_pos _).le
    have hsum_orig : Summable (fun w : Fin (d + 1) → ℤ =>
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - y j)))) :=
      (e.summable_iff).mp hprod_sum
    refine ⟨hsum_orig, ?_⟩
    rw [← e.tsum_eq, hprod_sum.tsum_prod' (fun w0 => hprod_sum.prod_factor w0)]
    simp_rw [hsplit, tsum_mul_left]
    have hle1 :
        ∑' w0 : ℤ, Real.exp (-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2) *
          ∑' w' : Fin d → ℤ, Real.exp (-Real.pi * normSq (R'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ) - yEff w0 j))) ≤
        ∑' w0 : ℤ, Real.exp (-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2) * C' := by
      refine Summable.tsum_le_tsum (fun w0 => mul_le_mul_of_nonneg_left
        (summable_upperTriangular_invT_gaussian d R' hR'_upper hR'_diag (yEff w0)).2
        (Real.exp_pos _).le) ?_ ((tsum_exp_neg_mul_int_shift_le hc_pos (-y 0)).1.mul_right C')
      have hfact := hprod_sum.prod_factor
      have hts := (summable_prod_of_nonneg (f := fun p : ℤ × (Fin d → ℤ) =>
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j))))
        (fun _ => (Real.exp_pos _).le)).mp hprod_sum
      simpa only [hsplit, tsum_mul_left] using hts.2
    rw [tsum_mul_right] at hle1
    calc
      _ ≤ (∑' w0 : ℤ, Real.exp (-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2)) * C' := hle1
      _ ≤ C0 * C' := mul_le_mul_of_nonneg_right (tsum_exp_neg_mul_int_shift_le hc_pos (-y 0)).2 hC'_nn
      _ = ∏ u : Fin (d + 1), (2 / (1 - Real.exp (-(Real.pi / (R u u) ^ 2)))) := by
        rw [Fin.prod_univ_succ]; rfl

theorem upperTriangular_gaussian_poisson : ∀ (d : ℕ)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (_hupper : R.IsUpperTriangular) (_hdiag : ∀ u : Fin d, 0 < R u u)
    (s y : Fin d → ℝ),
    (∑' z : Fin d → ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((normSq (R.mulVec (fun j => (z j : ℝ) + s j)) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, y j * (z j : ℝ) : ℝ) : ℂ))) =
    ((1 / (∏ u : Fin d, R u u) : ℝ) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, y j * s j : ℝ) : ℂ)) *
      ∑' w : Fin d → ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - y j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, s j * (w j : ℝ) : ℝ) : ℂ))
  | 0, _, _, _, _, _ => by
    have : Unique (Fin 0 → ℤ) := inferInstance
    simp [normSq]
  | d + 1, R, hupper, hdiag, s, y => by
    let a := R 0 0
    have ha_pos : 0 < a := hdiag 0
    have ha_ne : a ≠ 0 := ha_pos.ne'
    let v : Fin d → ℝ := fun j => R 0 j.succ
    let R' := tailMat R
    have hR'_upper := tailMat_isUpperTriangular hupper
    have hR'_diag := tailMat_diag_pos hdiag
    let s' : Fin d → ℝ := fun j => s j.succ
    let y' : Fin d → ℝ := fun j => y j.succ
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, fun j => z j.succ)
        left_inv := fun ⟨z0, z'⟩ => by ext <;> simp
        right_inv := fun z => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let σ : (Fin d → ℤ) → ℝ := fun z' =>
      s 0 + a⁻¹ * ∑ j : Fin d, v j * ((z' j : ℝ) + s' j)
    -- Step 1: Split LHS over `(z', z0)` using `summable_upperTriangular_gaussian`
    let eL : ((Fin d → ℤ) × ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.2 p.1
        invFun := fun z => (fun j => z j.succ, z 0)
        left_inv := fun ⟨z', z0⟩ => by ext <;> simp
        right_inv := fun z => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    have hlhs_summable_prod : Summable (fun p : (Fin d → ℤ) × ℤ =>
        Complex.exp (-(Real.pi : ℂ) *
          ((normSq (R.mulVec (fun j => (eL p j : ℝ) + s j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin (d + 1), y j * (eL p j : ℝ) : ℝ) : ℂ))) := by
      have hreal := summable_upperTriangular_gaussian (d + 1) R hupper hdiag s
      have hreal' : Summable (fun p : (Fin d → ℤ) × ℤ =>
          Real.exp (-Real.pi * normSq (R.mulVec (fun j => (eL p j : ℝ) + s j)))) :=
        eL.summable_iff.mpr hreal
      refine Summable.of_norm_bounded hreal' fun p => ?_
      have harg :
          -(Real.pi : ℂ) * ((normSq (R.mulVec (fun j => (eL p j : ℝ) + s j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin (d + 1), y j * (eL p j : ℝ) : ℝ) : ℂ) =
          ((-Real.pi * normSq (R.mulVec (fun j => (eL p j : ℝ) + s j)) : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * ∑ j : Fin (d + 1), y j * (eL p j : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, norm_cexp_real_add_imag]
    have hlhs_eq1 :
        (∑' z : Fin (d + 1) → ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((normSq (R.mulVec (fun j => (z j : ℝ) + s j)) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin (d + 1), y j * (z j : ℝ) : ℝ) : ℂ))) =
        ∑' z' : Fin d → ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, y' j * (z' j : ℝ) : ℝ) : ℂ)) *
          ∑' z0 : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (a : ℂ) ^ 2 * ((z0 : ℂ) + (σ z' : ℂ)) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (z0 : ℂ)) := by
      rw [← eL.tsum_eq]
      rw [hlhs_summable_prod.tsum_prod' (fun z' => hlhs_summable_prod.prod_factor z')]
      refine tsum_congr fun z' => ?_
      rw [← complex_tsum_mul_left]
      refine tsum_congr fun z0 => ?_
      rw [← Complex.exp_add]
      congr 1
      unfold normSq
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : R.mulVec (fun j => (eL (z', z0) j : ℝ) + s j) 0 = a * ((z0 : ℝ) + σ z') := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        have hR00 : R 0 0 ≠ 0 := ha_ne
        simp only [eL, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, σ, a, v, s']
        field_simp [hR00]
        ring
      have hsucc : ∀ i : Fin d,
          R.mulVec (fun j => (eL (z', z0) j : ℝ) + s j) i.succ =
            R'.mulVec (fun j => (z' j : ℝ) + s' j) i := by
        intro i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
        have hzero : R i.succ 0 = 0 := hupper (Fin.succ_pos i)
        simp [hzero, eL, R', tailMat, s']
      rw [h0]
      simp_rw [hsucc]
      simp only [eL, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, y']
      push_cast
      ring
    -- Step 2: Apply 1D Gaussian Poisson summation to the inner `z0` sum
    let F : (Fin d → ℤ) → ℤ → ℂ := fun z' w0 =>
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) ^ 2 * ((w0 : ℂ) - (y 0 : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s 0 : ℂ) * (w0 : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (s 0 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (((w0 : ℝ) - y 0) / a : ℂ) *
          ((∑ j : Fin d, v j * s' j : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((∑ j : Fin d, (y' j + ((w0 : ℝ) - y 0) / a * v j) * (z' j : ℝ) : ℝ) : ℂ))
    have hF_summable : Summable (Function.uncurry F) := by
      have h1 : Summable (fun z' : Fin d → ℤ =>
          Real.exp (-Real.pi * normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)))) :=
        summable_upperTriangular_gaussian d R' hR'_upper hR'_diag s'
      have h2 : Summable (fun w0 : ℤ =>
          Real.exp (-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2)) :=
        (tsum_exp_neg_mul_int_shift_le (by positivity : 0 < Real.pi / a ^ 2) (-y 0)).1
      have hprod : Summable (fun p : (Fin d → ℤ) × ℤ =>
          Real.exp (-Real.pi * normSq (R'.mulVec (fun j => (p.1 j : ℝ) + s' j))) *
          Real.exp (-(Real.pi / a ^ 2) * ((p.2 : ℝ) + (-y 0)) ^ 2)) :=
        summable_prod_mul h1 h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      refine Summable.of_norm_bounded hprod fun ⟨z', w0⟩ => ?_
      dsimp only [Function.uncurry, F]
      rw [norm_mul, mul_comm]
      have hnorm1 : ‖Complex.exp (-(Real.pi : ℂ) / (a : ℂ) ^ 2 * ((w0 : ℂ) - (y 0 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (s 0 : ℂ) * (w0 : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (s 0 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (((w0 : ℝ) - y 0) / a : ℂ) *
            ((∑ j : Fin d, v j * s' j : ℝ) : ℂ))‖ =
          Real.exp (-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2) := by
        have harg :
            -(Real.pi : ℂ) / (a : ℂ) ^ 2 * ((w0 : ℂ) - (y 0 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (s 0 : ℂ) * (w0 : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (s 0 : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (((w0 : ℝ) - y 0) / a : ℂ) *
              ((∑ j : Fin d, v j * s' j : ℝ) : ℂ) =
            ((-(Real.pi / a ^ 2) * ((w0 : ℝ) + (-y 0)) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * s 0 * (w0 : ℝ) - 2 * Real.pi * y 0 * s 0 +
              2 * Real.pi * (((w0 : ℝ) - y 0) / a) * (∑ j : Fin d, v j * s' j) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_cexp_real_add_imag]
      have hnorm2 : ‖Complex.exp (-(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin d, (y' j + ((w0 : ℝ) - y 0) / a * v j) * (z' j : ℝ) : ℝ) : ℂ))‖ =
          Real.exp (-Real.pi * normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j))) := by
        have harg :
            -(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((∑ j : Fin d, (y' j + ((w0 : ℝ) - y 0) / a * v j) * (z' j : ℝ) : ℝ) : ℂ) =
            ((-Real.pi * normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi *
              (∑ j : Fin d, (y' j + ((w0 : ℝ) - y 0) / a * v j) * (z' j : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_cexp_real_add_imag]
      rw [hnorm1, hnorm2]
    have hlhs_eq2 :
        (∑' z' : Fin d → ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, y' j * (z' j : ℝ) : ℝ) : ℂ)) *
          ∑' z0 : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (a : ℂ) ^ 2 * ((z0 : ℂ) + (σ z' : ℂ)) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (z0 : ℂ))) =
        ((1 / a : ℝ) : ℂ) * ∑' w0 : ℤ, ∑' z' : Fin d → ℤ, F z' w0 := by
      have hstep : ∀ z' : Fin d → ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, y' j * (z' j : ℝ) : ℝ) : ℂ)) *
          ∑' z0 : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (a : ℂ) ^ 2 * ((z0 : ℂ) + (σ z' : ℂ)) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * (z0 : ℂ)) =
          ((1 / a : ℝ) : ℂ) * ∑' w0 : ℤ, F z' w0 := by
        intro z'
        rw [tsum_gaussian_1d a ha_pos (σ z') (y 0)]
        have hrearr : ∀ (x c y z : ℂ), x * (c * y * z) = c * ((x * y) * z) := fun _ _ _ _ => by ring
        rw [hrearr]
        apply congrArg (HMul.hMul _)
        rw [← complex_tsum_mul_left]
        refine tsum_congr fun w0 => ?_
        dsimp only [F]
        have hexp3 : ∀ (u v w : ℂ), Complex.exp u * Complex.exp v * Complex.exp w =
            Complex.exp (u + v + w) := fun u v w => by rw [← Complex.exp_add, ← Complex.exp_add]
        rw [hexp3, ← Complex.exp_add]
        congr 1
        have hsum_split :
            (∑ j : Fin d, (y' j + ((w0 : ℝ) - y 0) / a * v j) * (z' j : ℝ)) =
            (∑ j : Fin d, y' j * (z' j : ℝ)) +
              (((w0 : ℝ) - y 0) / a) * (∑ j : Fin d, v j * (z' j : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hσ_expand :
            σ z' = s 0 + a⁻¹ * (∑ j : Fin d, v j * (z' j : ℝ)) +
              a⁻¹ * (∑ j : Fin d, v j * s' j) := by
          dsimp only [σ]
          rw [show (∑ j : Fin d, v j * ((z' j : ℝ) + s' j)) =
              (∑ j : Fin d, v j * (z' j : ℝ)) + (∑ j : Fin d, v j * s' j) by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring]
          ring
        rw [hsum_split, hσ_expand]
        generalize normSq (R'.mulVec (fun j => (z' j : ℝ) + s' j)) = N
        generalize (∑ j : Fin d, y' j * (z' j : ℝ)) = Yz
        generalize (∑ j : Fin d, v j * (z' j : ℝ)) = Vz
        generalize (∑ j : Fin d, v j * s' j) = Vs
        push_cast
        have ha_neC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
        field_simp [ha_neC]
        ring
      rw [tsum_congr hstep, complex_tsum_mul_left]
      exact congrArg (HMul.hMul _) (complex_tsum_comm hF_summable)
    -- Step 3: Apply IH to inner `z'` sum for each `w0`
    have hlhs_eq3 :
        ((1 / a : ℝ) : ℂ) * ∑' w0 : ℤ, ∑' z' : Fin d → ℤ, F z' w0 =
        ((1 / (∏ u : Fin (d + 1), R u u) : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin (d + 1), y j * s j : ℝ) : ℂ)) *
          ∑' w0 : ℤ, ∑' w' : Fin d → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              ((normSq (R⁻¹ᵀ.mulVec (fun j => (e (w0, w') j : ℝ) - y j)) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((∑ j : Fin (d + 1), s j * (e (w0, w') j : ℝ) : ℝ) : ℂ)) := by
      have hprod_det : (∏ u : Fin (d + 1), R u u) = a * (∏ u : Fin d, R' u u) := by
        rw [Fin.prod_univ_succ]; rfl
      have hinner : ∀ w0 : ℤ,
          ∑' z' : Fin d → ℤ, F z' w0 =
          ((1 / (∏ u : Fin d, R' u u) : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin (d + 1), y j * s j : ℝ) : ℂ)) *
            ∑' w' : Fin d → ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                ((normSq (R⁻¹ᵀ.mulVec (fun j => (e (w0, w') j : ℝ) - y j)) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((∑ j : Fin (d + 1), s j * (e (w0, w') j : ℝ) : ℝ) : ℂ)) := by
        intro w0
        dsimp only [F]
        rw [complex_tsum_mul_left]
        let yEff : Fin d → ℝ := fun j => y' j + ((w0 : ℝ) - y 0) / a * v j
        rw [upperTriangular_gaussian_poisson d R' hR'_upper hR'_diag s' yEff]
        have hrearr : ∀ (x c y z : ℂ), x * (c * y * z) = c * ((x * y) * z) := fun _ _ _ _ => by ring
        rw [hrearr, mul_assoc ((1 / (∏ u : Fin d, R' u u) : ℝ) : ℂ)]
        apply congrArg (HMul.hMul _)
        rw [← complex_tsum_mul_left, ← complex_tsum_mul_left]
        refine tsum_congr fun w' => ?_
        have hexp3 : ∀ (u v w : ℂ), Complex.exp u * Complex.exp v * Complex.exp w =
            Complex.exp (u + v + w) := fun u v w => by rw [← Complex.exp_add, ← Complex.exp_add]
        rw [hexp3, ← Complex.exp_add]
        apply congrArg Complex.exp
        have hinv := upperTriangular_invT_mulVec_succ R hupper hdiag
          (fun j => (e (w0, w') j : ℝ) - y j)
        have hnorm_eq :
            normSq (R⁻¹ᵀ.mulVec (fun j => (e (w0, w') j : ℝ) - y j)) =
            (((w0 : ℝ) - y 0) / a) ^ 2 +
              normSq (R'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ) - yEff j)) := by
          unfold normSq
          rw [Fin.sum_univ_succ, hinv.1]
          have htail :
              ∑ i : Fin d, (R⁻¹ᵀ.mulVec (fun j => (e (w0, w') j : ℝ) - y j) i.succ) ^ 2 =
              ∑ i : Fin d, (R'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ) - yEff j) i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hinv.2 i]
            congr 2
            ext j
            simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, yEff, y', v]
            ring
          rw [htail]
          simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, a]
        have hyEff_dot :
            (∑ j : Fin d, yEff j * s' j) =
            (∑ j : Fin d, y' j * s' j) + (((w0 : ℝ) - y 0) / a) * (∑ j : Fin d, v j * s' j) := by
          dsimp [yEff]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hnorm_eq, hyEff_dot, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, y', s']
        generalize normSq (R'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ) - yEff j)) = N'
        generalize (∑ j : Fin d, y j.succ * s j.succ) = Ys
        generalize (∑ j : Fin d, v j * s j.succ) = Vs
        generalize (∑ j : Fin d, s j.succ * (w' j : ℝ)) = Sw
        push_cast
        have ha_neC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
        field_simp [ha_neC]
        ring
      rw [tsum_congr hinner, complex_tsum_mul_left]
      rw [← mul_assoc, ← mul_assoc]
      refine congrArg (· * _) (congrArg (· * _) ?_)
      rw [hprod_det]
      push_cast
      ring
    -- Step 4: Recombine `∑' w0, ∑' w'` into `∑' w : Fin (d + 1) → ℤ`
    have hrhs_summable_prod : Summable (fun p : ℤ × (Fin d → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) *
          ((normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin (d + 1), s j * (e p j : ℝ) : ℝ) : ℂ))) := by
      have hreal := (summable_upperTriangular_invT_gaussian (d + 1) R hupper hdiag y).1
      have hreal' : Summable (fun p : ℤ × (Fin d → ℤ) =>
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j)))) :=
        e.summable_iff.mpr hreal
      refine Summable.of_norm_bounded hreal' fun p => ?_
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) *
          ((normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j)) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin (d + 1), s j * (e p j : ℝ) : ℝ) : ℂ)).re =
          -Real.pi * normSq (R⁻¹ᵀ.mulVec (fun j => (e p j : ℝ) - y j)) := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
    rw [hlhs_eq1, hlhs_eq2, hlhs_eq3]
    apply congrArg (HMul.hMul _)
    rw [← e.tsum_eq, hrhs_summable_prod.tsum_prod' (fun w0 => hrhs_summable_prod.prod_factor w0)]

/-! ## Section 3: Real Theta Identity, Laguerre Generating Function & Laguerre Poisson Summation -/

lemma real_tsum_comm {α β : Type*} {G : α → β → ℝ} (hG : Summable (Function.uncurry G)) :
    (∑' a, ∑' b, G a b) = ∑' b, ∑' a, G a b := by
  have hrow : ∀ a, Summable (fun b => G a b) := fun a =>
    hG.comp_injective (show Function.Injective (fun b : β => (a, b)) from fun _ _ h => (Prod.mk.inj h).2)
  have hcol : ∀ b, Summable (fun a => G a b) := fun b =>
    hG.comp_injective (show Function.Injective (fun a : α => (a, b)) from fun _ _ h => (Prod.mk.inj h).1)
  exact (hG.tsum_comm' hrow hcol).symm

lemma summable_tsum_fst_of_nonneg {α β : Type*} {f : α × β → ℝ}
    (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) :
    Summable (fun b : β => ∑' a : α, f (a, b)) := by
  have hsw : Summable (fun p : β × α => f (p.2, p.1)) :=
    (Equiv.prodComm β α).summable_iff.mpr hf
  exact ((summable_prod_of_nonneg (fun p => hf0 (p.2, p.1))).mp hsw).2

lemma abs_tsum_le_tsum_abs {α : Type*} {f : α → ℝ} (hf : Summable (fun a => |f a|)) :
    |∑' a, f a| ≤ ∑' a, |f a| := by
  have h : Summable (fun a => ‖f a‖) := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h

lemma real_tsum_mul_left {α : Type*} (c : ℝ) (f : α → ℝ) :
    (∑' x, c * f x) = c * ∑' x, f x :=
  tsum_mul_left

lemma real_tsum_mul_right {α : Type*} (f : α → ℝ) (c : ℝ) :
    (∑' x, f x * c) = (∑' x, f x) * c :=
  tsum_mul_right

lemma normSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma upperTriangular_smul_invT {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) {c : ℝ} (hc : c ≠ 0) :
    (c • R)⁻¹ᵀ = c⁻¹ • R⁻¹ᵀ := by
  have hR_unit : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose]; exact upperTriangular_isUnit_det R hupper hdiag
  have hcR_unit : IsUnit (c • R)ᵀ.det := by
    rw [Matrix.det_transpose, Matrix.det_of_isUpperTriangular (fun i j hij => by
      simp [Matrix.smul_apply, hupper hij])]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ => by
      simp [Matrix.smul_apply, hc, (hdiag u).ne'])
  have hmul : (c • R)ᵀ * (c⁻¹ • R⁻¹ᵀ) = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul, upperTriangular_transpose_mul_inv_transpose R hupper hdiag]
  have h1 : ((c • R)ᵀ)⁻¹ * ((c • R)ᵀ * (c⁻¹ • R⁻¹ᵀ)) = c⁻¹ • R⁻¹ᵀ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (c • R)ᵀ hcR_unit, Matrix.one_mul]
  rw [hmul, Matrix.mul_one, ← Matrix.transpose_nonsing_inv] at h1
  exact h1

/-- Real-valued lattice theta functional equation for any upper-triangular `R` and `t > 0`. -/
theorem upperTriangular_theta_identity {d : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u)
    {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin d → ℤ, Real.exp (-Real.pi * t * normSq (R.mulVec (fun j => (z j : ℝ))))) =
    (t ^ (-(d : ℝ) / 2) / (∏ u : Fin d, R u u)) *
      ∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ)))) := by
  let c : ℝ := Real.sqrt t
  have hc_pos : 0 < c := Real.sqrt_pos.mpr ht
  have hc_sq : c ^ 2 = t := Real.sq_sqrt ht.le
  let Rc : Matrix (Fin d) (Fin d) ℝ := c • R
  have hRc_upper : Rc.IsUpperTriangular := fun i j hij => by
    simp [Rc, Matrix.smul_apply, hupper hij]
  have hRc_diag : ∀ u : Fin d, 0 < Rc u u := fun u => by
    simp [Rc, Matrix.smul_apply]; exact mul_pos hc_pos (hdiag u)
  have hpoi := upperTriangular_gaussian_poisson d Rc hRc_upper hRc_diag 0 0
  have hlhs : ∀ z : Fin d → ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((normSq (Rc.mulVec (fun j => (z j : ℝ) + (0 : Fin d → ℝ) j)) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, (0 : Fin d → ℝ) j * (z j : ℝ) : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi * t * normSq (R.mulVec (fun j => (z j : ℝ)))) : ℝ) : ℂ) := by
    intro z
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    have hn : normSq (Rc.mulVec (fun j => (z j : ℝ) + 0)) = t * normSq (R.mulVec (fun j => (z j : ℝ))) := by
      simp only [add_zero, Rc, Matrix.smul_mulVec, normSq_smul, hc_sq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [hn]
    push_cast; ring
  have hrhs : ∀ w : Fin d → ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((normSq (Rc⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - (0 : Fin d → ℝ) j)) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin d, (0 : Fin d → ℝ) j * (w j : ℝ) : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi / t * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ)))) : ℝ) : ℂ) := by
    intro w
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    have hn : normSq (Rc⁻¹ᵀ.mulVec (fun j => (w j : ℝ) - 0)) =
        t⁻¹ * normSq (R⁻¹ᵀ.mulVec (fun j => (w j : ℝ))) := by
      simp only [sub_zero, Rc, upperTriangular_smul_invT R hupper hdiag hc_pos.ne',
        Matrix.smul_mulVec, normSq_smul, inv_pow, hc_sq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [hn]
    push_cast; ring
  have hdet : 1 / (∏ u : Fin d, Rc u u) = t ^ (-(d : ℝ) / 2) / (∏ u : Fin d, R u u) := by
    have hprod : (∏ u : Fin d, Rc u u) = t ^ ((d : ℝ) / 2) * (∏ u : Fin d, R u u) := by
      have : (∏ u : Fin d, Rc u u) = (∏ u : Fin d, c * R u u) := rfl
      rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      dsimp [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1; ring
    rw [hprod, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos ht _).ne', (Finset.prod_pos (fun u _ => hdiag u)).ne']
  rw [tsum_congr hlhs, tsum_congr hrhs] at hpoi
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, hdet] at hpoi
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hpoi
  exact Complex.ofReal_injective hpoi

/-- Rising binomial coefficient `a * (a+1) * ... * (a+k-1) / k!`. -/
noncomputable def ascBinom (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ascBinom a k * (a + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)

lemma ascBinom_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ k : ℕ, 0 ≤ ascBinom a k
  | 0 => by simp [ascBinom]
  | k + 1 => by
    unfold ascBinom
    have ih := ascBinom_nonneg ha k
    positivity

lemma ascBinom_eq_ring_choose (a : ℝ) : ∀ k : ℕ,
    (ascBinom a k : ℂ) = Ring.choose ((a : ℂ) + (k : ℂ) - 1) k
  | 0 => by simp [ascBinom]
  | k + 1 => by
    have ih := ascBinom_eq_ring_choose a k
    unfold ascBinom
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    -- Use `descPochhammer_eq_factorial_smul_choose` and `descPochhammer_succ_left`
    have hdp1 := Ring.descPochhammer_eq_factorial_smul_choose ((a : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) (k + 1)
    have hdp0 := Ring.descPochhammer_eq_factorial_smul_choose ((a : ℂ) + (k : ℂ) - 1) k
    have hstep : (descPochhammer ℤ (k + 1)).smeval ((a : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) =
        ((a : ℂ) + (k : ℂ)) * (descPochhammer ℤ k).smeval ((a : ℂ) + (k : ℂ) - 1) := by
      rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_comp]
      have hsub : (Polynomial.X - 1 : Polynomial ℤ).smeval ((a : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) =
          (a : ℂ) + (k : ℂ) - 1 := by
        rw [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
        push_cast; ring
      rw [hsub, show (a : ℂ) + ((k + 1 : ℕ) : ℂ) - 1 = (a : ℂ) + (k : ℂ) by push_cast; ring, pow_one]
    rw [hdp1, hdp0, nsmul_eq_mul, nsmul_eq_mul] at hstep
    rw [Nat.factorial_succ, Nat.cast_mul] at hstep
    have hchoose : Ring.choose ((a : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) (k + 1) =
        Ring.choose ((a : ℂ) + (k : ℂ) - 1) k * ((a : ℂ) + (k : ℂ)) / ((k + 1 : ℕ) : ℂ) := by
      have hkfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply (eq_div_iff hk1_ne).mpr
      apply mul_left_cancel₀ hkfac_ne
      linear_combination hstep
    rw [hchoose, ← ih]
    push_cast; ring

lemma hasSum_ascBinom {a : ℝ} (_ha : 0 < a) {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ => ascBinom a k * s ^ k) ((1 - s) ^ (-a)) := by
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)
  have hs_ball : (s : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real]
    exact_mod_cast hs
  have hsumC := hfps.hasSum hs_ball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq] at hsumC
  have h1s_pos : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have hrhsC : (1 : ℂ) / (1 - (s : ℂ)) ^ (a : ℂ) = (((1 - s) ^ (-a) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1s_pos.le, Real.rpow_neg h1s_pos.le]
    push_cast; ring
  have htermC : ∀ k : ℕ,
      Ring.choose ((a : ℂ) + (k : ℂ) - 1) k * (s : ℂ) ^ k = ((ascBinom a k * s ^ k : ℝ) : ℂ) := by
    intro k
    rw [← ascBinom_eq_ring_choose a k]
    push_cast; rfl
  have hsumC' : HasSum (fun k : ℕ => ((ascBinom a k * s ^ k : ℝ) : ℂ)) (((1 - s) ^ (-a) : ℝ) : ℂ) := by
    simpa only [smul_eq_mul, htermC, hrhsC] using hsumC
  exact Complex.hasSum_ofReal.mp hsumC'

/-- Generalized Laguerre polynomial `L_j^(d/2 - 1)(u)`. -/
noncomputable def laguerreReal (d j : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * (-u) ^ r / (r.factorial : ℝ)

/-- Unsigned majorant of `laguerreReal d j u`. -/
noncomputable def laguerreAbsMajor (d j : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * u ^ r / (r.factorial : ℝ)

lemma abs_laguerreReal_le_major {d j : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    |laguerreReal d j u| ≤ laguerreAbsMajor d j u := by
  unfold laguerreReal laguerreAbsMajor
  calc
    |∑ r ∈ Finset.range (j + 1), ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * (-u) ^ r / (r.factorial : ℝ)|
        ≤ ∑ r ∈ Finset.range (j + 1),
            |ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * (-u) ^ r / (r.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range (j + 1),
          ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * u ^ r / (r.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hu,
            abs_of_nonneg (ascBinom_nonneg (by positivity) _),
            abs_of_nonneg (Nat.cast_nonneg _)]

private def triEquiv : (ℕ × ℕ) ≃ (Σ j : ℕ, Fin (j + 1)) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun q := (q.2.val, q.1 - q.2.val)
  left_inv p := by ext <;> simp
  right_inv q := by
    rcases q with ⟨j, ⟨r, hr⟩⟩
    have hj : r + (j - r) = j := by omega
    refine Sigma.ext hj ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hj)).mpr rfl

lemma hasSum_laguerreAbsMajor {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun j : ℕ => laguerreAbsMajor d j u * s ^ j)
      ((1 - s) ^ (-(d : ℝ) / 2) * Real.exp (u * s / (1 - s))) := by
  have hs_abs : |s| < 1 := by rwa [abs_of_nonneg hs0]
  have h1s_pos : 0 < 1 - s := by linarith
  let T : ℕ × ℕ → ℝ := fun p =>
    ascBinom ((d : ℝ) / 2 + (p.1 : ℝ)) p.2 * u ^ p.1 / (p.1.factorial : ℝ) * s ^ (p.1 + p.2)
  have hT_nn : ∀ p : ℕ × ℕ, 0 ≤ T p := fun ⟨r, k⟩ => by
    dsimp [T]
    have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) k
    positivity
  have hinner : ∀ r : ℕ, HasSum (fun k : ℕ => T (r, k))
      ((1 - s) ^ (-(d : ℝ) / 2) * ((u * s / (1 - s)) ^ r / (r.factorial : ℝ))) := by
    intro r
    have hha : 0 < (d : ℝ) / 2 + (r : ℝ) := by positivity
    have hbin := (hasSum_ascBinom hha hs_abs).mul_left (u ^ r / (r.factorial : ℝ) * s ^ r)
    have hterm : ∀ k : ℕ,
        u ^ r / (r.factorial : ℝ) * s ^ r * (ascBinom ((d : ℝ) / 2 + (r : ℝ)) k * s ^ k) =
        T (r, k) := fun k => by dsimp [T]; rw [pow_add]; ring
    have hrhs : u ^ r / (r.factorial : ℝ) * s ^ r * (1 - s) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
        (1 - s) ^ (-(d : ℝ) / 2) * ((u * s / (1 - s)) ^ r / (r.factorial : ℝ)) := by
      have hpow : (1 - s) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
          (1 - s) ^ (-(d : ℝ) / 2) * ((1 - s) ^ r)⁻¹ := by
        rw [show -((d : ℝ) / 2 + (r : ℝ)) = (-(d : ℝ) / 2) + (-(r : ℝ)) by ring,
          Real.rpow_add h1s_pos, Real.rpow_neg h1s_pos.le, Real.rpow_natCast]
      rw [hpow, div_pow, mul_pow]
      field_simp [pow_ne_zero r h1s_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
    simpa only [hterm, hrhs] using hbin
  have houter : HasSum (fun r : ℕ => ∑' k : ℕ, T (r, k))
      ((1 - s) ^ (-(d : ℝ) / 2) * Real.exp (u * s / (1 - s))) := by
    have hexp : HasSum (fun r : ℕ => (u * s / (1 - s)) ^ r / (r.factorial : ℝ))
        (Real.exp (u * s / (1 - s))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (u * s / (1 - s))
    have hmul := hexp.mul_left ((1 - s) ^ (-(d : ℝ) / 2))
    simpa only [fun r => (hinner r).tsum_eq] using hmul
  have hT_sum : Summable T :=
    (summable_prod_of_nonneg hT_nn).mpr ⟨fun r => (hinner r).summable, houter.summable⟩
  have hT_tsum : ∑' p : ℕ × ℕ, T p = (1 - s) ^ (-(d : ℝ) / 2) * Real.exp (u * s / (1 - s)) := by
    rw [hT_sum.tsum_prod' (fun r => (hinner r).summable), houter.tsum_eq]
  have hsig_sum : Summable (fun q : Σ j : ℕ, Fin (j + 1) => T (triEquiv.symm q)) :=
    triEquiv.symm.summable_iff.mpr hT_sum
  have hsig_tsum : ∑' j : ℕ, ∑' r : Fin (j + 1), T (triEquiv.symm ⟨j, r⟩) =
      (1 - s) ^ (-(d : ℝ) / 2) * Real.exp (u * s / (1 - s)) := by
    rw [← hsig_sum.tsum_sigma' (fun j => Summable.of_finite), triEquiv.symm.tsum_eq, hT_tsum]
  have hlag_eq : ∀ j : ℕ,
      ∑' r : Fin (j + 1), T (triEquiv.symm ⟨j, r⟩) = laguerreAbsMajor d j u * s ^ j := by
    intro j
    rw [tsum_fintype, laguerreAbsMajor, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [T, triEquiv]
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
  have hsum_j : Summable (fun j : ℕ => laguerreAbsMajor d j u * s ^ j) := by
    have h1 : Summable (fun j : ℕ => ∑' r : Fin (j + 1), T (triEquiv.symm ⟨j, r⟩)) :=
      (summable_sigma_of_nonneg (fun q => hT_nn _)).mp hsig_sum |>.2
    simpa only [hlag_eq] using h1
  rw [← hsig_tsum]
  have : ∑' j : ℕ, laguerreAbsMajor d j u * s ^ j =
      ∑' j : ℕ, ∑' r : Fin (j + 1), T (triEquiv.symm ⟨j, r⟩) := tsum_congr fun j => (hlag_eq j).symm
  rw [← this]
  exact hsum_j.hasSum

lemma hasSum_laguerreReal {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) {s : ℝ} (hs : |s| < 1) :
    HasSum (fun j : ℕ => laguerreReal d j u * s ^ j)
      ((1 - s) ^ (-(d : ℝ) / 2) * Real.exp (-u * s / (1 - s))) := by
  have h1s_pos : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  let T : ℕ × ℕ → ℝ := fun p =>
    ascBinom ((d : ℝ) / 2 + (p.1 : ℝ)) p.2 * (-u) ^ p.1 / (p.1.factorial : ℝ) * s ^ (p.1 + p.2)
  let Tabs : ℕ × ℕ → ℝ := fun p =>
    ascBinom ((d : ℝ) / 2 + (p.1 : ℝ)) p.2 * u ^ p.1 / (p.1.factorial : ℝ) * |s| ^ (p.1 + p.2)
  have hTabs_sum : Summable Tabs := by
    have h1a : 0 < 1 - |s| := by linarith
    refine (summable_prod_of_nonneg fun ⟨r, k⟩ => by
      dsimp [Tabs]; have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) k; positivity).mpr ?_
    have hrow : ∀ r : ℕ, HasSum (fun k : ℕ => Tabs (r, k))
        ((1 - |s|) ^ (-(d : ℝ) / 2) * ((u * |s| / (1 - |s|)) ^ r / (r.factorial : ℝ))) := by
      intro r
      have hbin := (hasSum_ascBinom (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity)
        (s := |s|) (by rwa [abs_abs])).mul_left (u ^ r / (r.factorial : ℝ) * |s| ^ r)
      have hterm : ∀ k : ℕ,
          u ^ r / (r.factorial : ℝ) * |s| ^ r * (ascBinom ((d : ℝ) / 2 + (r : ℝ)) k * |s| ^ k) =
          Tabs (r, k) := fun k => by dsimp [Tabs]; rw [pow_add]; ring
      have hrhs : u ^ r / (r.factorial : ℝ) * |s| ^ r * (1 - |s|) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
          (1 - |s|) ^ (-(d : ℝ) / 2) * ((u * |s| / (1 - |s|)) ^ r / (r.factorial : ℝ)) := by
        have hpow : (1 - |s|) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
            (1 - |s|) ^ (-(d : ℝ) / 2) * ((1 - |s|) ^ r)⁻¹ := by
          rw [show -((d : ℝ) / 2 + (r : ℝ)) = (-(d : ℝ) / 2) + (-(r : ℝ)) by ring,
            Real.rpow_add h1a, Real.rpow_neg h1a.le, Real.rpow_natCast]
        rw [hpow, div_pow, mul_pow]
        field_simp [pow_ne_zero r h1a.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
      simpa only [hterm, hrhs] using hbin
    refine ⟨fun r => (hrow r).summable, ?_⟩
    simp_rw [fun r => (hrow r).tsum_eq]
    have hexp : Summable (fun r : ℕ => (u * |s| / (1 - |s|)) ^ r / (r.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (u * |s| / (1 - |s|))).summable
    exact hexp.mul_left _
  have hT_sum : Summable T := by
    refine Summable.of_norm_bounded hTabs_sum fun ⟨r, k⟩ => ?_
    dsimp [T, Tabs]
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hu,
      abs_pow, abs_of_nonneg (ascBinom_nonneg (by positivity) _),
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hinner : ∀ r : ℕ, HasSum (fun k : ℕ => T (r, k))
      ((1 - s) ^ (-(d : ℝ) / 2) * ((-u * s / (1 - s)) ^ r / (r.factorial : ℝ))) := by
    intro r
    have hbin := (hasSum_ascBinom (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) hs).mul_left
      ((-u) ^ r / (r.factorial : ℝ) * s ^ r)
    have hterm : ∀ k : ℕ,
        (-u) ^ r / (r.factorial : ℝ) * s ^ r * (ascBinom ((d : ℝ) / 2 + (r : ℝ)) k * s ^ k) =
        T (r, k) := fun k => by dsimp [T]; rw [pow_add]; ring
    have hrhs : (-u) ^ r / (r.factorial : ℝ) * s ^ r * (1 - s) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
        (1 - s) ^ (-(d : ℝ) / 2) * ((-u * s / (1 - s)) ^ r / (r.factorial : ℝ)) := by
      have hpow : (1 - s) ^ (-((d : ℝ) / 2 + (r : ℝ))) =
          (1 - s) ^ (-(d : ℝ) / 2) * ((1 - s) ^ r)⁻¹ := by
        rw [show -((d : ℝ) / 2 + (r : ℝ)) = (-(d : ℝ) / 2) + (-(r : ℝ)) by ring,
          Real.rpow_add h1s_pos, Real.rpow_neg h1s_pos.le, Real.rpow_natCast]
      rw [hpow, show -u * s / (1 - s) = (-u) * s / (1 - s) by ring, div_pow, mul_pow]
      field_simp [pow_ne_zero r h1s_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
    simpa only [hterm, hrhs] using hbin
  have houter : HasSum (fun r : ℕ => ∑' k : ℕ, T (r, k))
      ((1 - s) ^ (-(d : ℝ) / 2) * Real.exp (-u * s / (1 - s))) := by
    have hexp : HasSum (fun r : ℕ => (-u * s / (1 - s)) ^ r / (r.factorial : ℝ))
        (Real.exp (-u * s / (1 - s))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-u * s / (1 - s))
    simpa only [fun r => (hinner r).tsum_eq] using hexp.mul_left ((1 - s) ^ (-(d : ℝ) / 2))
  have hT_tsum : ∑' p : ℕ × ℕ, T p = (1 - s) ^ (-(d : ℝ) / 2) * Real.exp (-u * s / (1 - s)) := by
    rw [hT_sum.tsum_prod' (fun r => (hinner r).summable), houter.tsum_eq]
  have hsig_sum : Summable (fun q : Σ j : ℕ, Fin (j + 1) => T (triEquiv.symm q)) :=
    triEquiv.symm.summable_iff.mpr hT_sum
  have hlag_eq : ∀ j : ℕ,
      ∑' r : Fin (j + 1), T (triEquiv.symm ⟨j, r⟩) = laguerreReal d j u * s ^ j := by
    intro j
    rw [tsum_fintype, laguerreReal, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [T, triEquiv]
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
  have hsum_j : Summable (fun j : ℕ => laguerreReal d j u * s ^ j) := by
    have hmaj := (hasSum_laguerreAbsMajor hd hu (abs_nonneg s) hs).summable
    refine Summable.of_norm_bounded hmaj fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (abs_laguerreReal_le_major hu) (pow_nonneg (abs_nonneg s) j)
  have htsum_j : ∑' j : ℕ, laguerreReal d j u * s ^ j =
      (1 - s) ^ (-(d : ℝ) / 2) * Real.exp (-u * s / (1 - s)) := by
    rw [← hT_tsum, ← triEquiv.symm.tsum_eq, hsig_sum.tsum_sigma' (fun j => Summable.of_finite)]
    exact tsum_congr fun j => (hlag_eq j).symm
  rw [← htsum_j]
  exact hsum_j.hasSum

/-- Uniqueness of real power-series coefficients on `(-1/4, 1/4)`. -/
lemma power_series_coeff_eq_zero {c : ℕ → ℝ}
    (habs : Summable (fun j : ℕ => |c j| * (1 / 4 : ℝ) ^ j))
    (hzero : ∀ s : ℝ, |s| < 1 / 4 → ∑' j : ℕ, c j * s ^ j = 0) :
    ∀ j : ℕ, c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_contra hcj
    have hpos : 0 < |c j| := abs_pos.mpr hcj
    let M : ℝ := ∑' n : ℕ, |c n| * (1 / 4 : ℝ) ^ n
    have hM_nn : 0 ≤ M := tsum_nonneg fun n => by positivity
    let B : ℝ := (4 : ℝ) ^ (j + 1) * M + 1
    have hB_pos : 0 < B := by positivity
    let s : ℝ := min (1 / 8 : ℝ) (|c j| / (2 * B))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hs_lt : s < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hs_abs : |s| < 1 / 4 := by rwa [abs_of_pos hs_pos]
    have hsum_s : Summable (fun n : ℕ => c n * s ^ n) := by
      refine Summable.of_norm_bounded habs fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_lt.le n) (abs_nonneg _)
    have hsum_shift : Summable (fun k : ℕ => c (k + (j + 1)) * s ^ (k + (j + 1))) :=
      (summable_nat_add_iff (j + 1)).mpr hsum_s
    have hsplit := hsum_s.sum_add_tsum_nat_add (j + 1)
    rw [hzero s hs_abs] at hsplit
    have hprefix : ∑ n ∈ Finset.range (j + 1), c n * s ^ n = c j * s ^ j := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ n ∈ Finset.range j, c n * s ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [ih n (Finset.mem_range.mp hn), zero_mul]
      rw [h0, zero_add]
    rw [hprefix] at hsplit
    have htail_bound : |∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))| ≤ s ^ (j + 1) * ((4 : ℝ) ^ (j + 1) * M) := by
      have h1 : Summable (fun k : ℕ => |c (k + (j + 1))| * (1 / 4 : ℝ) ^ (k + (j + 1))) :=
        (summable_nat_add_iff (j + 1)).mpr habs
      have h2 : Summable (fun k : ℕ => |c (k + (j + 1)) * s ^ (k + (j + 1))|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) h1
        rw [abs_mul, abs_pow, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_lt.le _) (abs_nonneg _)
      have habs_le : |∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))| ≤
          ∑' k : ℕ, |c (k + (j + 1)) * s ^ (k + (j + 1))| :=
        abs_tsum_le_tsum_abs h2
      have hterm_le : ∀ k : ℕ, |c (k + (j + 1)) * s ^ (k + (j + 1))| ≤
          (s ^ (j + 1) * (4 : ℝ) ^ (j + 1)) * (|c (k + (j + 1))| * (1 / 4 : ℝ) ^ (k + (j + 1))) := by
        intro k
        rw [abs_mul, abs_pow, abs_of_pos hs_pos, pow_add s k (j + 1), pow_add (1 / 4 : ℝ) k (j + 1)]
        have hk_le : s ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ hs_pos.le hs_lt.le k
        have h4 : (4 : ℝ) ^ (j + 1) * (1 / 4 : ℝ) ^ (j + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          |c (k + (j + 1))| * (s ^ k * s ^ (j + 1))
              ≤ |c (k + (j + 1))| * ((1 / 4 : ℝ) ^ k * s ^ (j + 1)) := by
                have := mul_le_mul_of_nonneg_right hk_le (pow_nonneg hs_pos.le (j + 1))
                exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = s ^ (j + 1) * ((4 : ℝ) ^ (j + 1) * (1 / 4 : ℝ) ^ (j + 1)) *
                (|c (k + (j + 1))| * (1 / 4 : ℝ) ^ k) := by rw [h4]; ring
          _ = s ^ (j + 1) * (4 : ℝ) ^ (j + 1) * (|c (k + (j + 1))| * ((1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (j + 1))) := by
                ring
      have htsum_tail : ∑' k : ℕ, |c (k + (j + 1))| * (1 / 4 : ℝ) ^ (k + (j + 1)) ≤ M := by
        have hsp := habs.sum_add_tsum_nat_add (j + 1)
        have hnn : 0 ≤ ∑ n ∈ Finset.range (j + 1), |c n| * (1 / 4 : ℝ) ^ n :=
          Finset.sum_nonneg fun n _ => by positivity
        dsimp [M]
        linarith
      calc
        |∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))|
            ≤ ∑' k : ℕ, |c (k + (j + 1)) * s ^ (k + (j + 1))| := habs_le
        _ ≤ ∑' k : ℕ, (s ^ (j + 1) * (4 : ℝ) ^ (j + 1)) * (|c (k + (j + 1))| * (1 / 4 : ℝ) ^ (k + (j + 1))) :=
              h2.tsum_le_tsum hterm_le (h1.mul_left _)
        _ = (s ^ (j + 1) * (4 : ℝ) ^ (j + 1)) * ∑' k : ℕ, |c (k + (j + 1))| * (1 / 4 : ℝ) ^ (k + (j + 1)) :=
              tsum_mul_left
        _ ≤ (s ^ (j + 1) * (4 : ℝ) ^ (j + 1)) * M :=
              mul_le_mul_of_nonneg_left htsum_tail (by positivity)
        _ = s ^ (j + 1) * ((4 : ℝ) ^ (j + 1) * M) := by ring
    have heq_abs : |c j| * s ^ j = |∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))| := by
      have h1 : c j * s ^ j = -(∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))) := by linarith
      calc
        |c j| * s ^ j = |c j * s ^ j| := by rw [abs_mul, abs_pow, abs_of_pos hs_pos]
        _ = |-(∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1)))| := by rw [h1]
        _ = |∑' k : ℕ, c (k + (j + 1)) * s ^ (k + (j + 1))| := abs_neg _
    have hle1 : |c j| * s ^ j ≤ (s * ((4 : ℝ) ^ (j + 1) * M)) * s ^ j := by
      rw [heq_abs]
      exact htail_bound.trans_eq (by rw [pow_succ]; ring)
    have hle2 : |c j| ≤ s * ((4 : ℝ) ^ (j + 1) * M) :=
      le_of_mul_le_mul_right hle1 (pow_pos hs_pos j)
    have hs_le_half : s ≤ |c j| / (2 * B) := min_le_right _ _
    have hle3 : s * ((4 : ℝ) ^ (j + 1) * M) < s * B :=
      mul_lt_mul_of_pos_left (by dsimp [B]; linarith) hs_pos
    have hle4 : s * B ≤ |c j| / 2 := by
      have := mul_le_mul_of_nonneg_right hs_le_half hB_pos.le
      calc
        s * B ≤ |c j| / (2 * B) * B := this
        _ = |c j| / 2 := by field_simp [hB_pos.ne']
    linarith

lemma summable_laguerre_lattice {d : ℕ} (hd : 0 < d)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u)
    {s : ℝ} (hs : |s| ≤ 1 / 4) :
    Summable (fun p : (Fin d → ℤ) × ℕ =>
      laguerreReal d p.2 (2 * Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ)))) * s ^ p.2) ∧
    Summable (fun p : (Fin d → ℤ) × ℕ =>
      |laguerreReal d p.2 (2 * Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ))))| *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ)))) * |s| ^ p.2) := by
  have hs_lt1 : |s| < 1 := hs.trans_lt (by norm_num)
  have h1s_pos : 0 < 1 - |s| := by linarith
  have hratio_le : |s| / (1 - |s|) ≤ 1 / 3 := by
    rw [div_le_iff₀ h1s_pos]; linarith
  -- Scaled matrix `(1 / √3) • R` has `normSq ((1/√3 • R) z) = (1/3) * normSq (R z)`
  let c : ℝ := (Real.sqrt 3)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc_sq : c ^ 2 = 1 / 3 := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have hgauss_third : Summable (fun z : Fin d → ℤ =>
      Real.exp (-Real.pi / 3 * normSq (R.mulVec (fun i => (z i : ℝ))))) := by
    have hsum := summable_upperTriangular_gaussian d (c • R)
      (fun i j hij => by simp [Matrix.smul_apply, hupper hij])
      (fun u => by simp [Matrix.smul_apply]; exact mul_pos hc_pos (hdiag u)) 0
    refine hsum.congr fun z => ?_
    simp only [Pi.zero_apply, add_zero, Matrix.smul_mulVec, normSq_smul, hc_sq]
    congr 1; ring
  let Maj : (Fin d → ℤ) × ℕ → ℝ := fun p =>
    laguerreAbsMajor d p.2 (2 * Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ)))) *
      Real.exp (-Real.pi * normSq (R.mulVec (fun i => (p.1 i : ℝ)))) * |s| ^ p.2
  have hMaj_sum : Summable Maj := by
    refine (summable_prod_of_nonneg fun ⟨z, j⟩ => by
      dsimp [Maj]
      have hnn : 0 ≤ laguerreAbsMajor d j (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) :=
        Finset.sum_nonneg fun r _ => by
          have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) (j - r)
          have := normSq_nonneg (R.mulVec (fun i => (z i : ℝ)))
          positivity
      positivity).mpr ⟨fun z => ?_, ?_⟩
    · have hu : 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have h1 := (hasSum_laguerreAbsMajor hd hu (abs_nonneg s) hs_lt1).summable.mul_left
        (Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))))
      exact h1.congr fun j => by dsimp [Maj]; ring
    · refine Summable.of_nonneg_of_le (fun z => tsum_nonneg fun j => by
          dsimp [Maj]
          have hnn : 0 ≤ laguerreAbsMajor d j (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) :=
            Finset.sum_nonneg fun r _ => by
              have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) (j - r)
              have := normSq_nonneg (R.mulVec (fun i => (z i : ℝ)))
              positivity
          positivity) (fun z => ?_) (hgauss_third.mul_left ((1 - |s|) ^ (-(d : ℝ) / 2)))
      have hu : 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have hrow : ∑' j : ℕ, Maj (z, j) =
          Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
            ((1 - |s|) ^ (-(d : ℝ) / 2) *
              Real.exp (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) * |s| / (1 - |s|))) := by
        have hre : ∀ j : ℕ, Maj (z, j) =
            Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
              (laguerreAbsMajor d j (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) * |s| ^ j) :=
          fun j => by dsimp [Maj]; ring
        rw [tsum_congr hre, tsum_mul_left, (hasSum_laguerreAbsMajor hd hu (abs_nonneg s) hs_lt1).tsum_eq]
      rw [hrow, mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h1s_pos.le _)
      apply Real.exp_le_exp.mpr
      have hns := normSq_nonneg (R.mulVec (fun i => (z i : ℝ)))
      have hmul := mul_le_mul_of_nonneg_left hratio_le (show 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) by positivity)
      rw [show 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) * (|s| / (1 - |s|)) =
          2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) * |s| / (1 - |s|) by ring] at hmul
      linarith
  constructor
  · refine Summable.of_norm_bounded hMaj_sum fun ⟨z, j⟩ => ?_
    dsimp [Maj]
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hu : 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) :=
      mul_nonneg (by positivity) (normSq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_laguerreReal_le_major hu) (Real.exp_pos _).le)
      (pow_nonneg (abs_nonneg s) j)
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ⟨z, j⟩ => ?_) hMaj_sum
    dsimp [Maj]
    have hu : 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) :=
      mul_nonneg (by positivity) (normSq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_laguerreReal_le_major hu) (Real.exp_pos _).le)
      (pow_nonneg (abs_nonneg s) j)

lemma summable_laguerre_dual_lattice {d : ℕ} (hd : 0 < d)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u)
    {s : ℝ} (hs : |s| ≤ 1 / 4) :
    Summable (fun p : (Fin d → ℤ) × ℕ =>
      laguerreReal d p.2 (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ)))) * s ^ p.2) ∧
    Summable (fun p : (Fin d → ℤ) × ℕ =>
      |laguerreReal d p.2 (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ))))| *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ)))) * |s| ^ p.2) := by
  have hs_lt1 : |s| < 1 := hs.trans_lt (by norm_num)
  have h1s_pos : 0 < 1 - |s| := by linarith
  have hratio_le : |s| / (1 - |s|) ≤ 1 / 3 := by
    rw [div_le_iff₀ h1s_pos]; linarith
  let c : ℝ := Real.sqrt 3
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_inv_sq : (c⁻¹) ^ 2 = 1 / 3 := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have hgauss_third : Summable (fun w : Fin d → ℤ =>
      Real.exp (-Real.pi / 3 * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := by
    have hsum := (summable_upperTriangular_invT_gaussian d (c • R)
      (fun i j hij => by simp [Matrix.smul_apply, hupper hij])
      (fun u => by simp [Matrix.smul_apply]; exact mul_pos hc_pos (hdiag u)) 0).1
    refine hsum.congr fun w => ?_
    simp only [Pi.zero_apply, sub_zero, upperTriangular_smul_invT R hupper hdiag hc_pos.ne',
      Matrix.smul_mulVec, normSq_smul, hc_inv_sq]
    congr 1; ring
  let Maj : (Fin d → ℤ) × ℕ → ℝ := fun p =>
    laguerreAbsMajor d p.2 (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ)))) *
      Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (p.1 i : ℝ)))) * |s| ^ p.2
  have hMaj_sum : Summable Maj := by
    refine (summable_prod_of_nonneg fun ⟨w, j⟩ => by
      dsimp [Maj]
      have hnn : 0 ≤ laguerreAbsMajor d j (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) :=
        Finset.sum_nonneg fun r _ => by
          have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) (j - r)
          have := normSq_nonneg (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))
          positivity
      positivity).mpr ⟨fun w => ?_, ?_⟩
    · have hu : 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have h1 := (hasSum_laguerreAbsMajor hd hu (abs_nonneg s) hs_lt1).summable.mul_left
        (Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))))
      exact h1.congr fun j => by dsimp [Maj]; ring
    · refine Summable.of_nonneg_of_le (fun w => tsum_nonneg fun j => by
          dsimp [Maj]
          have hnn : 0 ≤ laguerreAbsMajor d j (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) :=
            Finset.sum_nonneg fun r _ => by
              have := ascBinom_nonneg (a := (d : ℝ) / 2 + (r : ℝ)) (by positivity) (j - r)
              have := normSq_nonneg (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))
              positivity
          positivity) (fun w => ?_) (hgauss_third.mul_left ((1 - |s|) ^ (-(d : ℝ) / 2)))
      have hu : 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have hrow : ∑' j : ℕ, Maj (w, j) =
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            ((1 - |s|) ^ (-(d : ℝ) / 2) *
              Real.exp (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) * |s| / (1 - |s|))) := by
        have hre : ∀ j : ℕ, Maj (w, j) =
            Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
              (laguerreAbsMajor d j (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) * |s| ^ j) :=
          fun j => by dsimp [Maj]; ring
        rw [tsum_congr hre, tsum_mul_left, (hasSum_laguerreAbsMajor hd hu (abs_nonneg s) hs_lt1).tsum_eq]
      rw [hrow, mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h1s_pos.le _)
      apply Real.exp_le_exp.mpr
      have hns := normSq_nonneg (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))
      have hmul := mul_le_mul_of_nonneg_left hratio_le (show 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) by positivity)
      rw [show 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) * (|s| / (1 - |s|)) =
          2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) * |s| / (1 - |s|) by ring] at hmul
      linarith
  constructor
  · refine Summable.of_norm_bounded hMaj_sum fun ⟨w, j⟩ => ?_
    dsimp [Maj]
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hu : 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) :=
      mul_nonneg (by positivity) (normSq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_laguerreReal_le_major hu) (Real.exp_pos _).le)
      (pow_nonneg (abs_nonneg s) j)
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ⟨w, j⟩ => ?_) hMaj_sum
    dsimp [Maj]
    have hu : 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) :=
      mul_nonneg (by positivity) (normSq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_laguerreReal_le_major hu) (Real.exp_pos _).le)
      (pow_nonneg (abs_nonneg s) j)

/-- **Laguerre Eigenfunction Poisson Summation on Any Upper-Triangular Lattice**:
For every `j : ℕ`, `f_j(v) = L_j^(d/2 - 1)(2π ‖v‖²) exp(-π ‖v‖²)` satisfies
`∑' z, f_j(R z) = ((-1)^j / det R) * ∑' w, f_j(R⁻¹ᵀ w)`. -/
theorem upperTriangular_laguerre_poisson {d : ℕ} (hd : 0 < d)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) (j : ℕ) :
    Summable (fun z : Fin d → ℤ =>
      laguerreReal d j (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) ∧
    Summable (fun w : Fin d → ℤ =>
      laguerreReal d j (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) ∧
    (∑' z : Fin d → ℤ,
      laguerreReal d j (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) =
    ((-1 : ℝ) ^ j / (∏ u : Fin d, R u u)) *
      ∑' w : Fin d → ℤ,
        laguerreReal d j (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) := by
  let A : ℕ → ℝ := fun k =>
    ∑' z : Fin d → ℤ,
      laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))
  let B : ℕ → ℝ := fun k =>
    ∑' w : Fin d → ℤ,
      laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))
  have hL_q := summable_laguerre_lattice hd R hupper hdiag (s := (1 / 4 : ℝ)) (by norm_num)
  have hD_q := summable_laguerre_dual_lattice hd R hupper hdiag (s := (1 / 4 : ℝ)) (by norm_num)
  have hL_col : ∀ k : ℕ, Summable (fun z : Fin d → ℤ =>
      laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) := by
    intro k
    have hk := hL_q.1.comp_injective (show Function.Injective (fun z : Fin d → ℤ => (z, k)) from
      fun _ _ h => (Prod.mk.inj h).1)
    have hmul := hk.mul_right ((4 : ℝ) ^ k)
    refine hmul.congr fun z => ?_
    dsimp only [Function.comp_def]
    have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
      Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) * h4
  have hD_col : ∀ k : ℕ, Summable (fun w : Fin d → ℤ =>
      laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := by
    intro k
    have hk := hD_q.1.comp_injective (show Function.Injective (fun w : Fin d → ℤ => (w, k)) from
      fun _ _ h => (Prod.mk.inj h).1)
    have hmul := hk.mul_right ((4 : ℝ) ^ k)
    refine hmul.congr fun w => ?_
    dsimp only [Function.comp_def]
    have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
      Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) * h4
  refine ⟨hL_col j, hD_col j, ?_⟩
  let detR : ℝ := ∏ u : Fin d, R u u
  have hdet_pos : 0 < detR := Finset.prod_pos fun u _ => hdiag u
  let diff : ℕ → ℝ := fun k => A k - ((-1 : ℝ) ^ k / detR) * B k
  have hA_abs : Summable (fun k : ℕ => |A k| * (1 / 4 : ℝ) ^ k) := by
    have hswap := summable_tsum_fst_of_nonneg hL_q.2 (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hswap
    dsimp only
    have hcol_abs : Summable (fun z : Fin d → ℤ =>
        |laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))|) := by
      have hk := hL_q.2.comp_injective (show Function.Injective (fun z : Fin d → ℤ => (z, k)) from
        fun _ _ h => (Prod.mk.inj h).1)
      refine (hk.mul_right ((4 : ℝ) ^ k)).congr fun z => ?_
      dsimp only [Function.comp_def]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (|laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))| *
        Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) * h4
    have hnorm : |A k| ≤ ∑' z : Fin d → ℤ,
        |laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))| *
          Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) := by
      have h := abs_tsum_le_tsum_abs hcol_abs
      simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using h
    calc
      |A k| * (1 / 4 : ℝ) ^ k
          ≤ (∑' z : Fin d → ℤ,
              |laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))| *
                Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = ∑' z : Fin d → ℤ,
            |laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))))| *
              Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) * |(1 / 4 : ℝ)| ^ k := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← real_tsum_mul_right]
  have hB_abs : Summable (fun k : ℕ => |B k| * (1 / 4 : ℝ) ^ k) := by
    have hswap := summable_tsum_fst_of_nonneg hD_q.2 (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hswap
    dsimp only
    have hcol_abs : Summable (fun w : Fin d → ℤ =>
        |laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))|) := by
      have hk := hD_q.2.comp_injective (show Function.Injective (fun w : Fin d → ℤ => (w, k)) from
        fun _ _ h => (Prod.mk.inj h).1)
      refine (hk.mul_right ((4 : ℝ) ^ k)).congr fun w => ?_
      dsimp only [Function.comp_def]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (|laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))| *
        Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) * h4
    have hnorm : |B k| ≤ ∑' w : Fin d → ℤ,
        |laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))| *
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) := by
      have h := abs_tsum_le_tsum_abs hcol_abs
      simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using h
    calc
      |B k| * (1 / 4 : ℝ) ^ k
          ≤ (∑' w : Fin d → ℤ,
              |laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))| *
                Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = ∑' w : Fin d → ℤ,
            |laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))| *
              Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) * |(1 / 4 : ℝ)| ^ k := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← real_tsum_mul_right]
  have hdiff_abs : Summable (fun k : ℕ => |diff k| * (1 / 4 : ℝ) ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (hA_abs.add (hB_abs.mul_left detR⁻¹))
    dsimp [diff]
    have htri : |A k - (-1 : ℝ) ^ k / detR * B k| ≤ |A k| + detR⁻¹ * |B k| := by
      calc
        |A k - (-1 : ℝ) ^ k / detR * B k|
            ≤ |A k| + |(-1 : ℝ) ^ k / detR * B k| := abs_sub _ _
        _ = |A k| + detR⁻¹ * |B k| := by
              rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hdet_pos, one_div]
    calc
      |A k - (-1 : ℝ) ^ k / detR * B k| * (1 / 4 : ℝ) ^ k
          ≤ (|A k| + detR⁻¹ * |B k|) * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right htri (by positivity)
      _ = |A k| * (1 / 4 : ℝ) ^ k + detR⁻¹ * (|B k| * (1 / 4 : ℝ) ^ k) := by ring
  have hdiff_zero : ∀ s : ℝ, |s| < 1 / 4 → ∑' k : ℕ, diff k * s ^ k = 0 := by
    intro s hs
    have hs_le : |s| ≤ 1 / 4 := hs.le
    have hs_lt1 : |s| < 1 := hs.trans (by norm_num)
    have h1ms : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
    have h1ps : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
    have ht_pos : 0 < (1 + s) / (1 - s) := div_pos h1ps h1ms
    -- LHS: swap `∑' k` and `∑' z`
    have hL_s := (summable_laguerre_lattice hd R hupper hdiag hs_le).1
    have hLHS : ∑' k : ℕ, A k * s ^ k =
        (1 - s) ^ (-(d : ℝ) / 2) *
          ∑' z : Fin d → ℤ, Real.exp (-Real.pi * ((1 + s) / (1 - s)) *
            normSq (R.mulVec (fun i => (z i : ℝ)))) := by
      have hstep1 : ∀ k : ℕ, A k * s ^ k =
          ∑' z : Fin d → ℤ,
            laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
              Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) * s ^ k := fun k => by
        dsimp [A]; rw [← tsum_mul_right]
      rw [tsum_congr hstep1, ← real_tsum_comm hL_s, ← tsum_mul_left]
      refine tsum_congr fun z => ?_
      have hu : 0 ≤ 2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have hre : ∀ k : ℕ,
          laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
            Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) * s ^ k =
          Real.exp (-Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) *
            (laguerreReal d k (2 * Real.pi * normSq (R.mulVec (fun i => (z i : ℝ)))) * s ^ k) :=
        fun k => by ring
      rw [tsum_congr hre, tsum_mul_left, (hasSum_laguerreReal hd hu hs_lt1).tsum_eq]
      rw [mul_left_comm, ← Real.exp_add]
      apply congrArg (HMul.hMul _)
      apply congrArg Real.exp
      field_simp [h1ms.ne']; ring
    -- RHS: swap `∑' k` and `∑' w` using `-s`
    have hD_s := (summable_laguerre_dual_lattice hd R hupper hdiag (s := -s) (by rwa [abs_neg])).1
    have hRHS : ∑' k : ℕ, ((-1 : ℝ) ^ k / detR * B k) * s ^ k =
        (1 / detR) * ((1 + s) ^ (-(d : ℝ) / 2) *
          ∑' w : Fin d → ℤ, Real.exp (-Real.pi * ((1 - s) / (1 + s)) *
            normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := by
      have hstep1 : ∀ k : ℕ, ((-1 : ℝ) ^ k / detR * B k) * s ^ k =
          (1 / detR) * ∑' w : Fin d → ℤ,
            laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
              Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) * (-s) ^ k := fun k => by
        have h1 : ((-1 : ℝ) ^ k / detR * B k) * s ^ k = (1 / detR) * (B k * (-s) ^ k) := by
          rw [show (-s) ^ k = (-1 : ℝ) ^ k * s ^ k by rw [← mul_pow]; ring]; ring
        rw [h1]
        apply congrArg ((1 / detR) * ·)
        dsimp only [B]
        rw [← real_tsum_mul_right]
      rw [tsum_congr hstep1, tsum_mul_left]
      apply congrArg (HMul.hMul _)
      rw [← real_tsum_comm hD_s, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      have hu : 0 ≤ 2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) :=
        mul_nonneg (by positivity) (normSq_nonneg _)
      have hre : ∀ k : ℕ,
          laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) * (-s) ^ k =
          Real.exp (-Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            (laguerreReal d k (2 * Real.pi * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) * (-s) ^ k) :=
        fun k => by ring
      rw [tsum_congr hre, tsum_mul_left,
        (hasSum_laguerreReal hd hu (s := -s) (by rwa [abs_neg])).tsum_eq]
      rw [show 1 - (-s) = 1 + s by ring, mul_left_comm, ← Real.exp_add]
      apply congrArg (HMul.hMul _)
      apply congrArg Real.exp
      field_simp [h1ps.ne']; ring
    -- Compare LHS and RHS using `upperTriangular_theta_identity` at `t = (1 + s) / (1 - s)`
    have htheta := upperTriangular_theta_identity R hupper hdiag ht_pos
    have hpow_comb : (1 - s) ^ (-(d : ℝ) / 2) * ((1 + s) / (1 - s)) ^ (-(d : ℝ) / 2) =
        (1 + s) ^ (-(d : ℝ) / 2) := by
      rw [← Real.mul_rpow h1ms.le ht_pos.le, mul_div_cancel₀ _ h1ms.ne']
    have hinv_t : ∀ w : Fin d → ℤ,
        -Real.pi / ((1 + s) / (1 - s)) * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) =
        -Real.pi * ((1 - s) / (1 + s)) * normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))) := fun w => by
      field_simp [h1ms.ne', h1ps.ne']
    have heq_sums : ∑' k : ℕ, A k * s ^ k = ∑' k : ℕ, ((-1 : ℝ) ^ k / detR * B k) * s ^ k := by
      rw [hLHS, htheta, ← mul_assoc, mul_div_assoc', hpow_comb, hRHS]
      have hrew : (∑' w : Fin d → ℤ, Real.exp (-Real.pi / ((1 + s) / (1 - s)) *
          normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) =
          ∑' w : Fin d → ℤ, Real.exp (-Real.pi * ((1 - s) / (1 + s)) *
            normSq (R⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) :=
        tsum_congr fun w => congrArg Real.exp (hinv_t w)
      rw [hrew]
      dsimp [detR]; ring
    have hA_sum_s : Summable (fun k : ℕ => A k * s ^ k) := by
      refine Summable.of_norm_bounded hA_abs fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le k) (abs_nonneg _)
    have hB_sum_s : Summable (fun k : ℕ => ((-1 : ℝ) ^ k / detR * B k) * s ^ k) := by
      refine Summable.of_norm_bounded (hB_abs.mul_left detR⁻¹) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos hdet_pos, abs_pow, one_div]
      calc
        detR⁻¹ * |B k| * |s| ^ k
            ≤ detR⁻¹ * |B k| * (1 / 4 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le k) (by positivity)
        _ = detR⁻¹ * (|B k| * (1 / 4 : ℝ) ^ k) := by ring
    have hsub : ∑' k : ℕ, diff k * s ^ k =
        (∑' k : ℕ, A k * s ^ k) - ∑' k : ℕ, ((-1 : ℝ) ^ k / detR * B k) * s ^ k := by
      rw [← hA_sum_s.tsum_sub hB_sum_s]
      exact tsum_congr fun k => by dsimp [diff]; ring
    rw [hsub, heq_sums, sub_self]
  have h0 := power_series_coeff_eq_zero hdiff_abs hdiff_zero j
  dsimp [diff, A, B, detR] at h0
  linarith

/-! ## Section 4: General Cohn–Elkies Theorem & Pure-Integer Positivity Certificates -/

/-- Shortest nonzero integer vector existence for any upper-triangular `R` with positive diagonal. -/
lemma exists_shortest_upperTriangular {d : ℕ} (hd : 0 < d)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) :
    ∃ z₀ : Fin d → ℤ, z₀ ≠ 0 ∧
      0 < normSq (R.mulVec (fun j => (z₀ j : ℝ))) ∧
      ∀ z : Fin d → ℤ, z ≠ 0 →
        normSq (R.mulVec (fun j => (z₀ j : ℝ))) ≤ normSq (R.mulVec (fun j => (z j : ℝ))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let b₀ : Module.Basis (Fin d) ℝ E := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hR_unit : IsUnit R.det := upperTriangular_isUnit_det R hupper hdiag
  let T : E →ₗ[ℝ] E := Matrix.toLin b₀ b₀ R
  let Tinv : E →ₗ[ℝ] E := Matrix.toLin b₀ b₀ R⁻¹
  have hTTinv : T.comp Tinv = LinearMap.id := by
    rw [← Matrix.toLin_mul b₀ b₀ b₀, Matrix.mul_nonsing_inv R hR_unit, Matrix.toLin_one]
  have hTinvT : Tinv.comp T = LinearMap.id := by
    rw [← Matrix.toLin_mul b₀ b₀ b₀, Matrix.nonsing_inv_mul R hR_unit, Matrix.toLin_one]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap T Tinv hTTinv hTinvT
  let b : Module.Basis (Fin d) ℝ E := b₀.map e
  let Lsub := Submodule.span ℤ (Set.range b)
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
  -- Extract integer coordinates `z₀` of `v₀` in basis `b`
  have hv₀_repr : ∀ z : Fin d → ℤ,
      normSq (R.mulVec (fun j => (z j : ℝ))) = ‖∑ j : Fin d, (z j : ℝ) • b j‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    unfold normSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    have hcoord : (∑ j : Fin d, (z j : ℝ) • b j) i = R.mulVec (fun j => (z j : ℝ)) i := by
      have hb_eq : ∀ j : Fin d, b j = T (b₀ j) := fun _ => rfl
      simp_rw [hb_eq, ← map_smul, ← map_sum]
      let x : E := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => (z j : ℝ))
      have hrepr_x : ∀ j : Fin d, b₀.repr x j = (z j : ℝ) := fun _ => rfl
      have hsum : (∑ j : Fin d, (z j : ℝ) • b₀ j) = x := by
        have := b₀.sum_repr x
        simpa only [hrepr_x] using this
      rw [hsum]
      have hrepr_T : b₀.repr (T x) i = (T x) i := rfl
      rw [← hrepr_T]
      change (b₀.repr (Matrix.toLin b₀ b₀ R x)) i = _
      rw [Matrix.toLin_apply, b₀.repr_sum_self]
      rfl
    exact hcoord.symm
  -- Since `v₀ ∈ Submodule.span ℤ (Set.range b)`, write `v₀ = ∑ j, z₀ j • b j`
  rw [Submodule.mem_span_range_iff_exists_fun] at hv₀_L
  obtain ⟨z₀, hz₀_eq⟩ := hv₀_L
  have hz₀_real : ∑ j : Fin d, (z₀ j : ℝ) • b j = v₀ := by
    simpa only [Int.cast_smul_eq_zsmul ℝ] using hz₀_eq
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; apply hv₀_ne; rw [← hz₀_real, h0]; simp
  refine ⟨z₀, hz₀_ne, ?_, ?_⟩
  · rw [hv₀_repr z₀, hz₀_real]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
  · intro z hz_ne
    rw [hv₀_repr z₀, hv₀_repr z, hz₀_real]
    let w : E := ∑ j : Fin d, (z j : ℝ) • b j
    have hw_L : w ∈ Lsub := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨z, by dsimp [w]; simp only [Int.cast_smul_eq_zsmul ℝ]⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hz_ne
      ext j
      have hlin := b.linearIndependent
      have := Fintype.linearIndependent_iff.mp hlin (fun i => (z i : ℝ)) hw0 j
      exact Int.cast_eq_zero.mp this
    have hnorm_le : ‖v₀‖ ≤ ‖w‖ := by
      by_cases hball : ‖w‖ ≤ ‖b i0‖
      · apply hv₀_min w
        rw [Set.Finite.mem_toFinset]
        exact ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hball, hw_L⟩, hw_ne⟩
      · exact (hv₀_min (b i0) hb0_in_A).trans (le_of_not_ge hball)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- **General Cohn–Elkies Linear Programming Bound for Upper-Triangular Lattices**:
Given any finite Laguerre combination `P(u) = ∑ j, c j * L_j^(d/2-1)(u)` and its Fourier dual
`Q(u) = ∑ j, (-1)^j * c j * L_j^(d/2-1)(u)` with `t0 > 0`, `P(0) > 0`, `Q(0) > 0`,
`P(u) ≤ 0` for `u ≥ t0`, and `Q(u) ≥ 0` for `u ≥ 0`, every upper-triangular `d × d` lattice `R`
contains a nonzero vector of squared norm at most
`(t0 / (2π)) * (P(0) / Q(0))^(2/d) * (∏ u, R u u ^ 2)^(1/d)`. -/
theorem cohnElkies_upperTriangular {d : ℕ} (hd : 0 < d) (deg : ℕ) (c : Fin (deg + 1) → ℝ)
    {t0 : ℝ} (ht0 : 0 < t0)
    (P Q : ℝ → ℝ)
    (hP_def : ∀ u, P u = ∑ j : Fin (deg + 1), c j * laguerreReal d j.val u)
    (hQ_def : ∀ u, Q u = ∑ j : Fin (deg + 1), (-1 : ℝ) ^ j.val * c j * laguerreReal d j.val u)
    (hP0 : 0 < P 0) (hQ0 : 0 < Q 0)
    (hP_neg : ∀ u, t0 ≤ u → P u ≤ 0)
    (hQ_pos : ∀ u, 0 ≤ u → 0 ≤ Q u)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∑ u : Fin d, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        (t0 / (2 * Real.pi)) * (P 0 / Q 0) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  -- Step 1: Extract shortest nonzero lattice vector `z₀`
  obtain ⟨z₀, hz₀_ne, hz₀_pos, hz₀_min⟩ := exists_shortest_upperTriangular hd R hupper hdiag
  let lamSq : ℝ := normSq (R.mulVec (fun j => (z₀ j : ℝ)))
  have hlam_pos : 0 < lamSq := hz₀_pos
  -- Step 2: Rescale `R` by `α = √(t0 / (2π * lamSq)) > 0` so all nonzero vectors have `2π ‖Rα z‖² ≥ t0`
  let α : ℝ := Real.sqrt (t0 / (2 * Real.pi * lamSq))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = t0 / (2 * Real.pi * lamSq) := Real.sq_sqrt (by positivity)
  let Rα : Matrix (Fin d) (Fin d) ℝ := α • R
  have hRα_upper : Rα.IsUpperTriangular := fun i j hij => by
    simp [Rα, Matrix.smul_apply, hupper hij]
  have hRα_diag : ∀ u : Fin d, 0 < Rα u u := fun u => by
    simp [Rα, Matrix.smul_apply]; exact mul_pos hα_pos (hdiag u)
  let detRα : ℝ := ∏ u : Fin d, Rα u u
  have hdetRα_pos : 0 < detRα := Finset.prod_pos fun u _ => hRα_diag u
  -- Step 3: Sum `upperTriangular_laguerre_poisson` over `j : Fin (deg + 1)` weighted by `c j`
  have hpoi_j := fun j : Fin (deg + 1) =>
    upperTriangular_laguerre_poisson hd Rα hRα_upper hRα_diag j.val
  have hsumP : Summable (fun z : Fin d → ℤ =>
      P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))))) := by
    have h1 : Summable (fun z : Fin d → ℤ => ∑ j : Fin (deg + 1),
        c j * (laguerreReal d j.val (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))))) :=
      summable_sum fun j _ => (hpoi_j j).1.mul_left (c j)
    refine h1.congr fun z => ?_
    rw [hP_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsumQ : Summable (fun w : Fin d → ℤ =>
      Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
        Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := by
    have h1 : Summable (fun w : Fin d → ℤ => ∑ j : Fin (deg + 1),
        ((-1 : ℝ) ^ j.val * c j) *
          (laguerreReal d j.val (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))))) :=
      summable_sum fun j _ => (hpoi_j j).2.1.mul_left _
    refine h1.congr fun w => ?_
    rw [hQ_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hPQ_eq :
      (∑' z : Fin d → ℤ,
        P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))))) =
      (1 / detRα) * ∑' w : Fin d → ℤ,
        Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) := by
    have hL :
        (∑' z : Fin d → ℤ,
          P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))))) =
        ∑ j : Fin (deg + 1), c j * ∑' z : Fin d → ℤ,
          laguerreReal d j.val (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) := by
      have hre : ∀ z : Fin d → ℤ,
          P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) =
          ∑ j : Fin (deg + 1), c j *
            (laguerreReal d j.val (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
              Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))))) := fun z => by
        rw [hP_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [tsum_congr hre, Summable.tsum_finsetSum (fun j _ => (hpoi_j j).1.mul_left (c j))]
      refine Finset.sum_congr rfl fun j _ => tsum_mul_left
    have hR :
        (1 / detRα) * ∑' w : Fin d → ℤ,
          Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) =
        ∑ j : Fin (deg + 1), c j * (((-1 : ℝ) ^ j.val / detRα) * ∑' w : Fin d → ℤ,
          laguerreReal d j.val (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := by
      have hre : ∀ w : Fin d → ℤ,
          Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
            Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) =
          ∑ j : Fin (deg + 1), ((-1 : ℝ) ^ j.val * c j) *
            (laguerreReal d j.val (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
              Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ))))) := fun w => by
        rw [hQ_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [tsum_congr hre, Summable.tsum_finsetSum (fun j _ => (hpoi_j j).2.1.mul_left _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tsum_mul_left]; ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (hpoi_j j).2.2
  -- Step 4: Bound LHS ≤ P 0 and RHS ≥ Q 0 / detRα
  have hLHS_le :
      (∑' z : Fin d → ℤ,
        P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))))) ≤ P 0 := by
    have hpt : ∀ z : Fin d → ℤ,
        P (2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ)))) ≤
        if z = 0 then P 0 else 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz
        have h0 : normSq (Rα.mulVec (fun _ => (0 : ℝ))) = 0 := by
          unfold normSq; simp [Matrix.mulVec]
        simp [h0]
      · simp only [hz, ↓reduceIte]
        have hge : t0 ≤ 2 * Real.pi * normSq (Rα.mulVec (fun i => (z i : ℝ))) := by
          have hn : normSq (Rα.mulVec (fun i => (z i : ℝ))) =
              α ^ 2 * normSq (R.mulVec (fun i => (z i : ℝ))) := by
            simp only [Rα, Matrix.smul_mulVec, normSq_smul]
          rw [hn, hα_sq]
          have hmin := hz₀_min z hz
          have hmul : 2 * Real.pi * (t0 / (2 * Real.pi * lamSq) * lamSq) ≤
              2 * Real.pi * (t0 / (2 * Real.pi * lamSq) * normSq (R.mulVec (fun i => (z i : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by positivity)) (by positivity)
          have hlhs' : 2 * Real.pi * (t0 / (2 * Real.pi * lamSq) * lamSq) = t0 := by
            field_simp [Real.pi_pos.ne', hlam_pos.ne']
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg (hP_neg _ hge) (Real.exp_pos _).le
    have hsum_ite : Summable (fun z : Fin d → ℤ => if z = 0 then P 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun z hz => by simp at hz; simp [hz]
    calc
      _ ≤ ∑' z : Fin d → ℤ, (if z = 0 then P 0 else 0) := hsumP.tsum_le_tsum hpt hsum_ite
      _ = P 0 := by rw [tsum_ite_eq]
  have hRHS_ge : Q 0 ≤
      ∑' w : Fin d → ℤ,
        Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) := by
    have hpt : ∀ w : Fin d → ℤ,
        (if w = 0 then Q 0 else 0) ≤
        Q (2 * Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) *
          Real.exp (-Real.pi * normSq (Rα⁻¹ᵀ.mulVec (fun i => (w i : ℝ)))) := by
      intro w
      by_cases hw : w = 0
      · subst hw
        have h0 : normSq (Rα⁻¹ᵀ.mulVec (fun _ => (0 : ℝ))) = 0 := by
          unfold normSq; simp [Matrix.mulVec]
        simp [h0]
      · simp only [hw, ↓reduceIte]
        exact mul_nonneg (hQ_pos _ (mul_nonneg (by positivity) (normSq_nonneg _))) (Real.exp_pos _).le
    have hsum_ite : Summable (fun w : Fin d → ℤ => if w = 0 then Q 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun w hw => by simp at hw; simp [hw]
    calc
      Q 0 = ∑' w : Fin d → ℤ, (if w = 0 then Q 0 else 0) := by rw [tsum_ite_eq]
      _ ≤ _ := hsum_ite.tsum_le_tsum hpt hsumQ
  -- Step 5: Conclude `Q 0 / detRα ≤ P 0`, unwind `detRα = α^d * ∏ u, R u u`
  have hdet_ge : Q 0 / P 0 ≤ detRα := by
    have h1 : (1 / detRα) * Q 0 ≤ P 0 := by
      calc
        (1 / detRα) * Q 0 ≤ (1 / detRα) * _ := mul_le_mul_of_nonneg_left hRHS_ge (by positivity)
        _ = _ := hPQ_eq.symm
        _ ≤ P 0 := hLHS_le
    rw [div_le_iff₀ hP0]
    have := (mul_le_mul_iff_right₀ hdetRα_pos).mpr h1
    field_simp [hdetRα_pos.ne'] at this
    linarith
  let D : ℝ := ∏ u : Fin d, R u u
  have hD_pos : 0 < D := Finset.prod_pos fun u _ => hdiag u
  have hdetRα_eq : detRα = α ^ d * D := by
    change (∏ u : Fin d, α * R u u) = α ^ d * (∏ u : Fin d, R u u)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsq_pow : (Q 0 / P 0) ^ 2 ≤ (t0 / (2 * Real.pi * lamSq)) ^ d * D ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hdet_ge 2
    rw [hdetRα_eq, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, hα_sq] at hsq
    exact hsq
  have hlam_pow : lamSq ^ d ≤ (t0 / (2 * Real.pi)) ^ d * (P 0 / Q 0) ^ 2 * D ^ 2 := by
    have h1 : (t0 / (2 * Real.pi * lamSq)) ^ d = (t0 / (2 * Real.pi)) ^ d / lamSq ^ d := by
      rw [show t0 / (2 * Real.pi * lamSq) = (t0 / (2 * Real.pi)) / lamSq by ring, div_pow]
    rw [h1] at hsq_pow
    have h2 := mul_le_mul_of_nonneg_right hsq_pow (pow_nonneg hz₀_pos.le d)
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg hP0.le hQ0.le) 2)
    have hlhs_simp : (P 0 / Q 0) ^ 2 * ((Q 0 / P 0) ^ 2 * lamSq ^ d) = lamSq ^ d := by
      field_simp [hP0.ne', hQ0.ne']
    have hrhs_simp : (P 0 / Q 0) ^ 2 * ((t0 / (2 * Real.pi)) ^ d / lamSq ^ d * D ^ 2 * lamSq ^ d) =
        (t0 / (2 * Real.pi)) ^ d * (P 0 / Q 0) ^ 2 * D ^ 2 := by
      field_simp [pow_ne_zero d hlam_pos.ne']
    linarith
  -- Take `d`-th roots!
  have hD_sq_eq : D ^ 2 = ∏ u : Fin d, R u u ^ 2 := by
    dsimp [D]; rw [Finset.prod_pow]
  have hlam_le : lamSq ≤
      (t0 / (2 * Real.pi)) * (P 0 / Q 0) ^ ((2 : ℝ) / (d : ℝ)) *
        (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n := d) (by omega) (by positivity)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((P 0 / Q 0) ^ _),
      ← Real.rpow_mul (div_nonneg hP0.le hQ0.le),
      ← Real.rpow_natCast ((∏ u : Fin d, R u u ^ 2) ^ _),
      ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _)]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (2 : ℝ) / (d : ℝ) * (d : ℝ) = 2 by field_simp [hdR],
      show (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 by field_simp [hdR],
      Real.rpow_two, Real.rpow_one, ← hD_sq_eq]
    exact hlam_pow
  -- Match `normSq (R.mulVec z₀)` with `∑ u, (∑ t ∈ Finset.Ici u, R u t * z₀ t) ^ 2`
  refine ⟨z₀, hz₀_ne, ?_⟩
  have htri_eq :
      ∑ u : Fin d, (∑ t ∈ Finset.Ici u, R u t * (z₀ t : ℝ)) ^ 2 = lamSq := by
    dsimp [lamSq, normSq]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have hlt : t < u := lt_of_not_ge (by simpa [Finset.mem_Ici] using ht)
    rw [hupper hlt, zero_mul]
  rwa [htri_eq]

/-! ## Section 5: Pure-Integer Polynomial Positivity Certificate Machinery -/

def evalPolyInt (p : List ℤ) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: rest => (a : ℝ) + x * evalPolyInt rest x

def addPolyInt : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPolyInt p q

def scalePolyInt (k : ℤ) (p : List ℤ) : List ℤ :=
  p.map (fun a => k * a)

def mulPolyInt : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: rest, q => addPolyInt (scalePolyInt a q) (0 :: mulPolyInt rest q)

def shiftPolyInt : List ℤ → ℤ → List ℤ
  | [], _ => []
  | a :: rest, t0 => addPolyInt [a] (mulPolyInt [t0, 1] (shiftPolyInt rest t0))

def mulLinListInt (D : ℤ) : List ℤ → List ℤ → List ℤ
  | [], acc => acc
  | r :: rest, acc => mulLinListInt D rest (mulPolyInt acc [r, D])

def mulQuadListInt (D : ℤ) : List (ℤ × ℤ) → List ℤ → List ℤ
  | [], acc => acc
  | (a, b) :: rest, acc => mulQuadListInt D rest (mulPolyInt acc [a * a + b * b, -2 * a * D, D * D])

def facPolyInt (D : ℤ) (lin : List ℤ) (quad : List (ℤ × ℤ)) : List ℤ :=
  mulQuadListInt D quad (mulLinListInt D lin [1])

def diffPolyInt (M_poly M_fac : ℤ) (p f : List ℤ) : List ℤ :=
  addPolyInt (scalePolyInt M_poly p) (scalePolyInt (-M_fac) f)

lemma evalPolyInt_add : ∀ (p q : List ℤ) (x : ℝ),
    evalPolyInt (addPolyInt p q) x = evalPolyInt p x + evalPolyInt q x
  | [], q, x => by simp [addPolyInt, evalPolyInt]
  | a :: p, [], x => by simp [addPolyInt, evalPolyInt]
  | a :: p, b :: q, x => by
    simp only [addPolyInt, evalPolyInt, evalPolyInt_add p q x, Int.cast_add]
    ring

lemma evalPolyInt_scale (k : ℤ) : ∀ (p : List ℤ) (x : ℝ),
    evalPolyInt (scalePolyInt k p) x = (k : ℝ) * evalPolyInt p x
  | [], x => by simp [scalePolyInt, evalPolyInt]
  | a :: p, x => by
    simp only [scalePolyInt, List.map_cons, evalPolyInt, Int.cast_mul]
    rw [show p.map (fun a => k * a) = scalePolyInt k p from rfl, evalPolyInt_scale k p x]
    ring

lemma evalPolyInt_mul : ∀ (p q : List ℤ) (x : ℝ),
    evalPolyInt (mulPolyInt p q) x = evalPolyInt p x * evalPolyInt q x
  | [], q, x => by simp [mulPolyInt, evalPolyInt]
  | a :: rest, q, x => by
    simp only [mulPolyInt, evalPolyInt_add, evalPolyInt_scale, evalPolyInt, Int.cast_zero, zero_add]
    rw [evalPolyInt_mul rest q x]
    ring

lemma evalPolyInt_shift : ∀ (p : List ℤ) (t0 : ℤ) (u : ℝ),
    evalPolyInt (shiftPolyInt p t0) u = evalPolyInt p ((t0 : ℝ) + u)
  | [], _, _ => by simp [shiftPolyInt, evalPolyInt]
  | a :: rest, t0, u => by
    simp only [shiftPolyInt, evalPolyInt_add, evalPolyInt_mul, evalPolyInt, Int.cast_one,
      mul_zero, add_zero, evalPolyInt_shift rest t0 u]
    ring

lemma evalPolyInt_nonneg_of_all_nonneg : ∀ (p : List ℤ),
    p.all (fun c => decide (0 ≤ c)) = true → ∀ {x : ℝ}, 0 ≤ x → 0 ≤ evalPolyInt p x
  | [], _, _, _ => by simp [evalPolyInt]
  | a :: rest, hall, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalPolyInt]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hall.1
    have hrest : 0 ≤ evalPolyInt rest x := evalPolyInt_nonneg_of_all_nonneg rest hall.2 hx
    positivity

lemma evalPolyInt_mulLinListInt_nonneg (D : ℤ) (hD : 0 ≤ D) :
    ∀ (lin : List ℤ) (acc : List ℤ),
      lin.all (fun r => decide (0 ≤ r)) = true →
      ∀ {x : ℝ}, 0 ≤ x → 0 ≤ evalPolyInt acc x → 0 ≤ evalPolyInt (mulLinListInt D lin acc) x
  | [], acc, _, _, _, hacc => hacc
  | r :: rest, acc, hlin, x, hx, hacc => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlin
    apply evalPolyInt_mulLinListInt_nonneg D hD rest _ hlin.2 hx
    rw [evalPolyInt_mul]
    refine mul_nonneg hacc ?_
    simp only [evalPolyInt, mul_zero, add_zero]
    have hr : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlin.1
    have hDR : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    positivity

lemma evalPolyInt_mulQuadListInt_nonneg (D : ℤ) :
    ∀ (quad : List (ℤ × ℤ)) (acc : List ℤ) (x : ℝ),
      0 ≤ evalPolyInt acc x → 0 ≤ evalPolyInt (mulQuadListInt D quad acc) x
  | [], acc, _, hacc => hacc
  | (a, b) :: rest, acc, x, hacc => by
    apply evalPolyInt_mulQuadListInt_nonneg D rest _ x
    rw [evalPolyInt_mul]
    refine mul_nonneg hacc ?_
    simp only [evalPolyInt, mul_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    have hsq : ((a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ)) +
        x * (-2 * (a : ℝ) * (D : ℝ) + x * ((D : ℝ) * (D : ℝ))) =
        ((D : ℝ) * x - (a : ℝ)) ^ 2 + (b : ℝ) ^ 2 := by ring
    rw [hsq]
    positivity

theorem evalPolyInt_nonneg_of_cert (polyInt : List ℤ)
    (D M_poly M_fac : ℤ) (lin : List ℤ) (quad : List (ℤ × ℤ))
    (hMp : 0 < M_poly) (hMf : 0 ≤ M_fac) (hD : 0 ≤ D)
    (hlin : lin.all (fun r => decide (0 ≤ r)) = true)
    (hres : (diffPolyInt M_poly M_fac polyInt (facPolyInt D lin quad)).all (fun c => decide (0 ≤ c)) = true)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalPolyInt polyInt x := by
  have hfac : 0 ≤ evalPolyInt (facPolyInt D lin quad) x := by
    unfold facPolyInt
    apply evalPolyInt_mulQuadListInt_nonneg D quad _ x
    apply evalPolyInt_mulLinListInt_nonneg D hD lin [1] hlin hx
    simp [evalPolyInt]
  have hdiff : 0 ≤ evalPolyInt (diffPolyInt M_poly M_fac polyInt (facPolyInt D lin quad)) x :=
    evalPolyInt_nonneg_of_all_nonneg _ hres hx
  unfold diffPolyInt at hdiff
  rw [evalPolyInt_add, evalPolyInt_scale, evalPolyInt_scale, Int.cast_neg] at hdiff
  have hMpR : (0 : ℝ) < (M_poly : ℝ) := by exact_mod_cast hMp
  have hMfR : (0 : ℝ) ≤ (M_fac : ℝ) := by exact_mod_cast hMf
  have hmul : 0 ≤ (M_poly : ℝ) * evalPolyInt polyInt x := by nlinarith
  exact nonneg_of_mul_nonneg_right hmul hMpR

/-! ### Connecting Integer Laguerre Coefficient Lists to `laguerreReal` -/

def oddRisingProd (d r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => oddRisingProd d r k * (d + 2 * r + 2 * k)

lemma ascBinom_eq_oddRisingProd (d r : ℕ) : ∀ k : ℕ,
    ascBinom ((d : ℝ) / 2 + (r : ℝ)) k =
      (oddRisingProd d r k : ℝ) / ((2 ^ k * k.factorial : ℕ) : ℝ)
  | 0 => by simp [ascBinom, oddRisingProd]
  | k + 1 => by
    rw [ascBinom, ascBinom_eq_oddRisingProd d r k, oddRisingProd, Nat.cast_mul]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2, hfac, hk1]

def laguerreIntCoeff (d deg j r : ℕ) : ℤ :=
  let k := j - r
  let mag : ℕ := 2 ^ (deg - k) * (deg.factorial / (r.factorial * k.factorial)) * oddRisingProd d r k
  if r % 2 = 0 then (mag : ℤ) else -(mag : ℤ)

lemma laguerreIntCoeff_eq {d deg j r : ℕ} (hrj : r ≤ j) (hjd : j ≤ deg) :
    ((laguerreIntCoeff d deg j r : ℤ) : ℝ) =
      ((2 ^ deg * deg.factorial : ℕ) : ℝ) *
        (ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j - r) * (-1 : ℝ) ^ r / (r.factorial : ℝ)) := by
  let k := j - r
  have hkd : k ≤ deg := by omega
  have hrk_le : r + k ≤ deg := by omega
  have hdvd : r.factorial * k.factorial ∣ deg.factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add r k).trans (Nat.factorial_dvd_factorial hrk_le)
  have hdiv_cast : ((deg.factorial / (r.factorial * k.factorial) : ℕ) : ℝ) =
      (deg.factorial : ℝ) / ((r.factorial : ℝ) * (k.factorial : ℝ)) := by
    have hne : ((r.factorial * k.factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero r) (Nat.factorial_ne_zero k))
    rw [Nat.cast_div hdvd hne, Nat.cast_mul]
  have hpow_eq : (2 : ℝ) ^ (deg - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ deg := by
    rw [← pow_add, Nat.sub_add_cancel hkd]
  have hsign : (if r % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ r := by
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 = 0 := by omega
      rw [ite_eq_left hmod, show (-1 : ℝ) ^ (m + m) = ((-1 : ℝ) ^ 2) ^ m by rw [← pow_mul, two_mul]]
      norm_num
    · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hmod, pow_succ, pow_mul]
      norm_num
  have hmag : ((laguerreIntCoeff d deg j r : ℤ) : ℝ) =
      (-1 : ℝ) ^ r *
        ((2 : ℝ) ^ (deg - k) * ((deg.factorial : ℝ) / ((r.factorial : ℝ) * (k.factorial : ℝ))) *
          (oddRisingProd d r k : ℝ)) := by
    unfold laguerreIntCoeff
    dsimp only
    rw [← hsign]
    split_ifs
    · change ((2 ^ (deg - k) * (deg.factorial / (r.factorial * k.factorial)) * oddRisingProd d r k : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hdiv_cast]
      ring
    · change -((2 ^ (deg - k) * (deg.factorial / (r.factorial * k.factorial)) * oddRisingProd d r k : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hdiv_cast]
      ring
  rw [hmag, show j - r = k from rfl, ascBinom_eq_oddRisingProd d r k]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [h2k, hr_ne, hk_ne]
  rw [← hpow_eq]
  ring

def polyIntOfLaguerre (d deg : ℕ) (w : List ℤ) : List ℤ :=
  List.ofFn fun r : Fin (deg + 1) =>
    ∑ j : Fin (deg + 1), if r.val ≤ j.val then w.getD j.val 0 * laguerreIntCoeff d deg j.val r.val else 0

lemma evalPolyInt_ofFn {n : ℕ} (f : Fin n → ℤ) (x : ℝ) :
    evalPolyInt (List.ofFn f) x = ∑ r : Fin n, (f r : ℝ) * x ^ r.val := by
  induction n with
  | zero => simp [evalPolyInt]
  | succ n ih =>
    rw [List.ofFn_succ, evalPolyInt, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring

lemma evalPolyInt_polyIntOfLaguerre (d deg : ℕ) (w : List ℤ) (u : ℝ) :
    evalPolyInt (polyIntOfLaguerre d deg w) u =
      ((2 ^ deg * deg.factorial : ℕ) : ℝ) *
        ∑ j : Fin (deg + 1), (w.getD j.val 0 : ℝ) * laguerreReal d j.val u := by
  unfold polyIntOfLaguerre
  rw [evalPolyInt_ofFn]
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, laguerreReal, Finset.mul_sum, Finset.mul_sum]
  have hsum_range :
      ∑ r : Fin (deg + 1),
        ((if r.val ≤ j.val then w.getD j.val 0 * laguerreIntCoeff d deg j.val r.val else 0 : ℤ) : ℝ) *
          u ^ r.val =
      ∑ r ∈ Finset.range (j.val + 1),
        (w.getD j.val 0 : ℝ) *
          (((2 ^ deg * deg.factorial : ℕ) : ℝ) *
            (ascBinom ((d : ℝ) / 2 + (r : ℝ)) (j.val - r) * (-u) ^ r / (r.factorial : ℝ))) := by
    have hfilt :
        ∑ r : Fin (deg + 1),
          ((if r.val ≤ j.val then w.getD j.val 0 * laguerreIntCoeff d deg j.val r.val else 0 : ℤ) : ℝ) *
            u ^ r.val =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (deg + 1) => r.val ≤ j.val),
          (w.getD j.val 0 : ℝ) * ((laguerreIntCoeff d deg j.val r.val : ℤ) : ℝ) * u ^ r.val := by
      have hterm : ∀ r : Fin (deg + 1),
          ((if r.val ≤ j.val then w.getD j.val 0 * laguerreIntCoeff d deg j.val r.val else 0 : ℤ) : ℝ) *
            u ^ r.val =
          if r.val ≤ j.val then
            (w.getD j.val 0 : ℝ) * ((laguerreIntCoeff d deg j.val r.val : ℤ) : ℝ) * u ^ r.val
          else 0 := fun r => by split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_nbij (fun r : Fin (deg + 1) => r.val) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro r hr
      have hrj : r ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩, rfl⟩
    · intro r hr
      have hrj : r.val ≤ j.val := (Finset.mem_filter.mp hr).2
      rw [laguerreIntCoeff_eq hrj (Nat.le_of_lt_succ j.isLt)]
      rw [show (-u) ^ r.val = (-1 : ℝ) ^ r.val * u ^ r.val by rw [← mul_pow]; ring]
      ring
  exact hsum_range

def alternateSignsInt (w : List ℤ) : List ℤ :=
  w.mapIdx (fun j x => if j % 2 = 0 then x else -x)

/-- **Master Pure-Integer Cohn–Elkies Theorem**:
Given integer Laguerre weights `cNum : List ℤ` (length `deg + 1`), integer threshold `t0 : ℕ` (`0 < t0`),
and integer-scaled factored positivity certificates for `Q(t)` and `-P(t0 + u)`,
proves the Cohn–Elkies upper bound for EVERY upper-triangular `d × d` real matrix `R`! -/
theorem cohnElkies_upperTriangular_of_intCert {d deg : ℕ} (hd : 0 < d)
    (cNum : List ℤ) (t0 : ℕ) (ht0 : 0 < t0)
    (DQ MpQ MfQ : ℤ) (linQ : List ℤ) (quadQ : List (ℤ × ℤ))
    (DP MpP MfP : ℤ) (linP : List ℤ) (quadP : List (ℤ × ℤ))
    (hMpQ : 0 < MpQ) (hMfQ : 0 ≤ MfQ) (hDQ : 0 ≤ DQ)
    (hlinQ : linQ.all (fun r => decide (0 ≤ r)) = true)
    (hMpP : 0 < MpP) (hMfP : 0 ≤ MfP) (hDP : 0 ≤ DP)
    (hlinP : linP.all (fun r => decide (0 ≤ r)) = true)
    (hresQ : (diffPolyInt MpQ MfQ (polyIntOfLaguerre d deg (alternateSignsInt cNum))
      (facPolyInt DQ linQ quadQ)).all (fun c => decide (0 ≤ c)) = true)
    (hresP : (diffPolyInt MpP MfP (scalePolyInt (-1) (shiftPolyInt (polyIntOfLaguerre d deg cNum) (t0 : ℤ)))
      (facPolyInt DP linP quadP)).all (fun c => decide (0 ≤ c)) = true)
    (P0Int Q0Int : ℤ)
    (hP0_eq : (polyIntOfLaguerre d deg cNum).headD 0 = P0Int)
    (hQ0_eq : (polyIntOfLaguerre d deg (alternateSignsInt cNum)).headD 0 = Q0Int)
    (hP0_pos : 0 < P0Int) (hQ0_pos : 0 < Q0Int)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ u : Fin d, 0 < R u u) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∑ u : Fin d, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        ((t0 : ℝ) / (2 * Real.pi)) * ((P0Int : ℝ) / (Q0Int : ℝ)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ u : Fin d, R u u ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  let cQ := alternateSignsInt cNum
  let polyQ := polyIntOfLaguerre d deg cQ
  let polyP := polyIntOfLaguerre d deg cNum
  let polyNegPShift := scalePolyInt (-1) (shiftPolyInt polyP (t0 : ℤ))
  let scale : ℝ := ((2 ^ deg * deg.factorial : ℕ) : ℝ)
  have hscale_pos : 0 < scale := by
    dsimp [scale]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos deg)
  let c : Fin (deg + 1) → ℝ := fun j => (cNum.getD j.val 0 : ℝ)
  let P : ℝ → ℝ := fun u => ∑ j : Fin (deg + 1), c j * laguerreReal d j.val u
  let Q : ℝ → ℝ := fun u => ∑ j : Fin (deg + 1), (-1 : ℝ) ^ j.val * c j * laguerreReal d j.val u
  have hP_poly : ∀ u : ℝ, evalPolyInt polyP u = scale * P u := fun u =>
    evalPolyInt_polyIntOfLaguerre d deg cNum u
  have hQ_poly : ∀ u : ℝ, evalPolyInt polyQ u = scale * Q u := by
    intro u
    rw [show polyQ = polyIntOfLaguerre d deg cQ from rfl, evalPolyInt_polyIntOfLaguerre d deg cQ u]
    apply congrArg (scale * ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcQ_j : (cQ.getD j.val 0 : ℝ) = (-1 : ℝ) ^ j.val * c j := by
      dsimp [cQ, alternateSignsInt, c]
      by_cases hj : j.val < cNum.length
      · have hj' : j.val < (cNum.mapIdx (fun j x => if j % 2 = 0 then x else -x)).length := by
          simpa using hj
        rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getElem_mapIdx]
        rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hmod : j.val % 2 = 0 := by omega
          have hp : (-1 : ℝ) ^ j.val = 1 := by
            rw [hm, show (-1 : ℝ) ^ (m + m) = ((-1 : ℝ) ^ 2) ^ m by rw [← pow_mul, two_mul]]
            norm_num
          rw [ite_eq_left hmod, hp, one_mul]
        · have hmod : j.val % 2 ≠ 0 := by omega
          have hp : (-1 : ℝ) ^ j.val = -1 := by
            rw [hm, pow_succ, pow_mul]
            norm_num
          rw [ite_eq_right hmod, hp, Int.cast_neg]
          ring
      · have hge : cNum.length ≤ j.val := Nat.le_of_not_lt hj
        have hge' : (cNum.mapIdx (fun j x => if j % 2 = 0 then x else -x)).length ≤ j.val := by
          simpa using hge
        rw [List.getD_eq_default _ _ hge', List.getD_eq_default _ _ hge]
        simp
    rw [hcQ_j]
  have hhead_eval : ∀ p : List ℤ, evalPolyInt p 0 = (p.headD 0 : ℝ) := fun p => by
    cases p <;> simp [evalPolyInt]
  have hP0_val : scale * P 0 = (P0Int : ℝ) := by
    rw [← hP_poly 0, hhead_eval, hP0_eq]
  have hQ0_val : scale * Q 0 = (Q0Int : ℝ) := by
    rw [← hQ_poly 0, hhead_eval, hQ0_eq]
  have hP0_posR : 0 < P 0 := by
    have : (0 : ℝ) < scale * P 0 := by rw [hP0_val]; exact_mod_cast hP0_pos
    exact pos_of_mul_pos_right this hscale_pos.le
  have hQ0_posR : 0 < Q 0 := by
    have : (0 : ℝ) < scale * Q 0 := by rw [hQ0_val]; exact_mod_cast hQ0_pos
    exact pos_of_mul_pos_right this hscale_pos.le
  have hQ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ Q u := by
    intro u hu
    have h1 := evalPolyInt_nonneg_of_cert polyQ DQ MpQ MfQ linQ quadQ hMpQ hMfQ hDQ hlinQ hresQ hu
    rw [hQ_poly u] at h1
    exact nonneg_of_mul_nonneg_right h1 hscale_pos
  have hP_nonpos : ∀ u : ℝ, (t0 : ℝ) ≤ u → P u ≤ 0 := by
    intro u hu
    have hx : 0 ≤ u - (t0 : ℝ) := sub_nonneg.mpr hu
    have h1 := evalPolyInt_nonneg_of_cert polyNegPShift DP MpP MfP linP quadP hMpP hMfP hDP hlinP hresP hx
    dsimp only [polyNegPShift] at h1
    rw [evalPolyInt_scale, evalPolyInt_shift] at h1
    have harg : ((t0 : ℤ) : ℝ) + (u - (t0 : ℝ)) = u := by push_cast; ring
    rw [harg, hP_poly u] at h1
    have h2 : scale * P u ≤ 0 := by norm_num at h1; linarith
    exact nonpos_of_mul_nonpos_right h2 hscale_pos
  have hratio : P 0 / Q 0 = (P0Int : ℝ) / (Q0Int : ℝ) := by
    rw [← hP0_val, ← hQ0_val, mul_div_mul_left _ _ hscale_pos.ne']
  have hce := cohnElkies_upperTriangular hd deg c (by exact_mod_cast ht0 : (0 : ℝ) < (t0 : ℝ))
    P Q (fun _ => rfl) (fun _ => rfl) hP0_posR hQ0_posR hP_nonpos hQ_nonneg R hupper hdiag
  rwa [hratio] at hce

end HermiteSVP.Bkz.CohnElkies
