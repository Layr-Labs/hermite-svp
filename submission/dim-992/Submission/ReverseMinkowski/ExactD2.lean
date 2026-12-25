import Submission.ReverseMinkowski.Core
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Sharp Reverse Minkowski Theorem in Dimensions `d = 1` and `d = 2` (All `s > 0`, Zero Gap)

Proves the **exact** Reverse Minkowski conjecture `ρ_s(L) ≤ ρ_s(ℤ^d)` for EVERY unit-covolume
upper-triangular lattice `R` with `λ₁(L) ≥ 1` and EVERY Gaussian scale `s > 0` in dimensions
`d = 1` (`exact_rm_d1`) and `d = 2` (`exact_rm_d2`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace ReverseMinkowski.ExactD2

open scoped BigOperators
open ReverseMinkowski.PoissonLaguerre ReverseMinkowski.Core

/-- Standard `d × d` identity matrix (basis of `ℤ^d`). -/
def idMat (d : Nat) : Fin d → Fin d → ℝ :=
  fun i j => if i = j then 1 else 0

theorem idMat_upper (d : Nat) : ∀ i j : Fin d, j < i → idMat d i j = 0 := by
  intro i j hij
  simp [idMat, ne_of_gt hij]

theorem idMat_pos (d : Nat) : ∀ i : Fin d, 0 < idMat d i i := by
  intro i; simp [idMat]

/-! ## Section 1: Exact `d = 1` Reverse Minkowski for All `s > 0` -/

theorem exact_rm_d1 (R : Fin 1 → Fin 1 → ℝ) (hR1 : 1 ≤ R 0 0) {s : ℝ} (hs : 0 < s) :
    rhoPrimal R s ≤ rhoPrimal (idMat 1) s := by
  have hR_pos : ∀ i : Fin 1, 0 < R i i := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; linarith
  have hR_up : ∀ i j : Fin 1, j < i → R i j = 0 := fun i j hij => by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj; exact absurd hij (lt_irrefl _)
  unfold rhoPrimal
  refine (rhoPrimal_summable R hR_up hR_pos hs).tsum_le_tsum (fun v => ?_)
    (rhoPrimal_summable (idMat 1) (idMat_upper 1) (idMat_pos 1) hs)
  apply Real.exp_le_exp.mpr
  have hsq : primalSq (idMat 1) v 0 ≤ primalSq R v 0 := by
    simp only [primalSq, idMat, Fin.sum_univ_one, ↓reduceIte, one_mul, Pi.zero_apply, add_zero]
    rw [mul_pow]
    have hv : (0 : ℝ) ≤ (v 0 : ℝ) ^ 2 := sq_nonneg _
    have hRsq : (1 : ℝ) ≤ R 0 0 ^ 2 := by nlinarith
    nlinarith
  have hfac : 0 < Real.pi * (1 / s ^ 2) := by positivity
  nlinarith

/-! ## Section 2: Canonical 2D Quadratic Form `q2D`, `R2D`, and Exact Self-Duality -/

/-- Canonical 2D quadratic form `q(m, n) = ((m + n x)² + (n y)²) / y`. -/
noncomputable def q2D (x y : ℝ) (m n : ℤ) : ℝ :=
  (((m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2) / y

/-- Canonical 2D upper-triangular unit-covolume basis with QR parameters `(x, y)`. -/
noncomputable def R2D (x y : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i = 0 then (if j = 0 then 1 / Real.sqrt y else x / Real.sqrt y)
    else (if j = 1 then Real.sqrt y else 0)

theorem R2D_upper (x y : ℝ) : ∀ i j : Fin 2, j < i → R2D x y i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [R2D]

theorem R2D_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ i : Fin 2, 0 < R2D x y i i := by
  intro i
  fin_cases i
  · simp [R2D, Real.sqrt_pos.mpr hy]
  · simp [R2D, Real.sqrt_pos.mpr hy]

theorem R2D_det (x : ℝ) {y : ℝ} (hy : 0 < y) : upperDet (R2D x y) = 1 := by
  unfold upperDet
  rw [Fin.prod_univ_two]
  simp only [R2D, Fin.isValue, ↓reduceIte, one_ne_zero]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr hy).ne'

theorem R2D_primalSq (x : ℝ) {y : ℝ} (hy : 0 < y) (v : Fin 2 → ℤ) :
    primalSq (R2D x y) v 0 = q2D x y (v 0) (v 1) := by
  unfold primalSq q2D
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, R2D, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul,
    zero_add, Pi.zero_apply, add_zero]
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.le
  have h1 : (1 / Real.sqrt y * (v 0 : ℝ) + x / Real.sqrt y * (v 1 : ℝ)) ^ 2 =
      (((v 0 : ℝ) + (v 1 : ℝ) * x) ^ 2) / y := by
    rw [show 1 / Real.sqrt y * (v 0 : ℝ) + x / Real.sqrt y * (v 1 : ℝ) =
        ((v 0 : ℝ) + (v 1 : ℝ) * x) / Real.sqrt y by ring, div_pow, hsq]
  have h2 : (Real.sqrt y * (v 1 : ℝ)) ^ 2 = ((v 1 : ℝ) * y) ^ 2 / y := by
    rw [mul_pow, hsq]
    field_simp [hy.ne']
  rw [h1, h2, add_div]

theorem R2D_dualSq (x : ℝ) {y : ℝ} (hy : 0 < y) (w : Fin 2 → ℤ) :
    dualSq (R2D x y) w 0 = q2D x y (w 1) (-w 0) := by
  unfold dualSq q2D
  rw [Fin.sum_univ_two]
  simp only [dualCoord, tailMat, Fin.cons_zero, Pi.zero_apply, sub_zero, zero_add]
  change ((((w 0 : ℝ) / R2D x y 0 0) ^ 2) +
    (((w 1 : ℝ) - R2D x y 0 1 * ((w 0 : ℝ) / R2D x y 0 0)) / R2D x y 1 1) ^ 2) = _
  simp only [R2D, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.le
  have hsq_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hdiv : (w 0 : ℝ) / (1 / Real.sqrt y) = (w 0 : ℝ) * Real.sqrt y := by
    field_simp [hsq_ne]
  have hterm1 : ((w 0 : ℝ) / (1 / Real.sqrt y)) ^ 2 = ((w 0 : ℝ) * y) ^ 2 / y := by
    rw [hdiv, mul_pow, hsq]
    field_simp [hy.ne']
  have hterm2 : (((w 1 : ℝ) - x / Real.sqrt y * ((w 0 : ℝ) / (1 / Real.sqrt y))) / Real.sqrt y) ^ 2 =
      ((w 1 : ℝ) + ((-w 0 : ℤ) : ℝ) * x) ^ 2 / y := by
    rw [hdiv]
    have hsimp : x / Real.sqrt y * ((w 0 : ℝ) * Real.sqrt y) = (w 0 : ℝ) * x := by
      field_simp [hsq_ne]
    rw [hsimp, div_pow, hsq, Int.cast_neg]
    ring
  rw [hterm1, hterm2, Int.cast_neg]
  ring

theorem R2D_zero_one_eq_idMat : R2D 0 1 = idMat 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [R2D, idMat]

/-- Exact self-duality of every 2D unit-covolume lattice: `ρ_s(L) = s² · ρ_{1/s}(L)`. -/
theorem rhoPrimal_R2D_self_dual (x : ℝ) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    rhoPrimal (R2D x y) s = s ^ 2 * rhoPrimal (R2D x y) (1 / s) := by
  rw [rhoPrimal_poisson (R2D x y) (R2D_upper x y) (R2D_pos x hy) hs, R2D_det x hy, div_one]
  refine congrArg (s ^ 2 * ·) ?_
  unfold rhoDual rhoPrimal
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun w => ![w 1, -w 0]
      invFun := fun v => ![-v 1, v 0]
      left_inv := fun w => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun w => ?_
  congr 1
  rw [R2D_dualSq x hy (e.symm w), R2D_primalSq x hy w]
  simp [e]

/-! ## Section 3: Exact 2D Gauss Reduction (`SL₂(ℤ)` Invariance of `rhoPrimal`) -/

private theorem primalSq_2d_expand (R : Fin 2 → Fin 2 → ℝ) (hR10 : R 1 0 = 0) (v : Fin 2 → ℤ) :
    primalSq R v 0 = (R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)) ^ 2 + (R 1 1 * (v 1 : ℝ)) ^ 2 := by
  unfold primalSq
  rw [Fin.sum_univ_two]
  simp [Fin.sum_univ_two, hR10]

private theorem exists_shortest_2d (R : Fin 2 → Fin 2 → ℝ)
    (hR10 : R 1 0 = 0) (hR0 : 0 < R 0 0) (hR1 : 0 < R 1 1) :
    ∃ v1 : Fin 2 → ℤ, v1 ≠ 0 ∧ ∀ v : Fin 2 → ℤ, v ≠ 0 → primalSq R v1 0 ≤ primalSq R v 0 := by
  let M : ℝ := R 0 0
  let B1 : ℤ := ⌈M / R 1 1⌉ + 1
  let B0 : ℤ := ⌈(M + |R 0 1| * (B1 : ℝ)) / R 0 0⌉ + 1
  have hB1_ge1 : (1 : ℤ) ≤ B1 := by
    have hnn : (0 : ℤ) ≤ ⌈M / R 1 1⌉ := Int.ceil_nonneg (by dsimp [M]; positivity)
    dsimp [B1]; omega
  have hB1R_ge1 : (1 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hB1_ge1
  have hB0_ge1 : (1 : ℤ) ≤ B0 := by
    have hnn : (0 : ℤ) ≤ ⌈(M + |R 0 1| * (B1 : ℝ)) / R 0 0⌉ :=
      Int.ceil_nonneg (by dsimp [M]; positivity)
    dsimp [B0]; omega
  let box : Finset (Fin 2 → ℤ) :=
    ((Finset.Icc (-B0) B0 ×ˢ Finset.Icc (-B1) B1).image (fun p => ![p.1, p.2])).filter (· ≠ 0)
  have he0_mem : (![1, 0] : Fin 2 → ℤ) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨(1, 0), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩, ?_⟩
    intro h; have := congrFun h 0; simp at this
  obtain ⟨v1, hv1_mem, hv1_min⟩ := box.exists_min_image (fun v => primalSq R v 0) ⟨![1, 0], he0_mem⟩
  have hv1_ne : v1 ≠ 0 := (Finset.mem_filter.mp hv1_mem).2
  refine ⟨v1, hv1_ne, fun v hv => ?_⟩
  by_cases hle : primalSq R v 0 ≤ M ^ 2
  · have hexp := primalSq_2d_expand R hR10 v
    have hM_nn : 0 ≤ M := hR0.le
    have hv1_sq : (R 1 1 * (v 1 : ℝ)) ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_nonneg (R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ))]
    have hv1_abs : |(v 1 : ℝ)| ≤ M / R 1 1 := by
      have h1 : |R 1 1 * (v 1 : ℝ)| ≤ M := by
        have := sq_le_sq.mp hv1_sq
        rwa [abs_of_nonneg hM_nn] at this
      rw [abs_mul, abs_of_pos hR1] at h1
      exact (le_div_iff₀ hR1).mpr (by linarith)
    have hv1_B1 : |(v 1 : ℝ)| ≤ (B1 : ℝ) := by
      have hc : M / R 1 1 ≤ (⌈M / R 1 1⌉ : ℝ) := Int.le_ceil _
      have hcast : (B1 : ℝ) = (⌈M / R 1 1⌉ : ℝ) + 1 := by simp [B1]
      linarith
    have hrow0_sq : (R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)) ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_nonneg (R 1 1 * (v 1 : ℝ))]
    have hrow0_abs : |R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)| ≤ M := by
      have := sq_le_sq.mp hrow0_sq
      rwa [abs_of_nonneg hM_nn] at this
    have hv0_abs : |(v 0 : ℝ)| ≤ (M + |R 0 1| * (B1 : ℝ)) / R 0 0 := by
      have hsplit : R 0 0 * (v 0 : ℝ) =
          (R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)) - R 0 1 * (v 1 : ℝ) := by ring
      have htri : |R 0 0 * (v 0 : ℝ)| ≤
          |R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)| + |R 0 1 * (v 1 : ℝ)| := by
        have h := abs_sub (R 0 0 * (v 0 : ℝ) + R 0 1 * (v 1 : ℝ)) (R 0 1 * (v 1 : ℝ))
        rwa [← hsplit] at h
      rw [abs_mul, abs_of_pos hR0, abs_mul] at htri
      have hmul : |R 0 1| * |(v 1 : ℝ)| ≤ |R 0 1| * (B1 : ℝ) :=
        mul_le_mul_of_nonneg_left hv1_B1 (abs_nonneg _)
      exact (le_div_iff₀ hR0).mpr (by linarith)
    have hv0_B0 : |(v 0 : ℝ)| ≤ (B0 : ℝ) := by
      have hc : (M + |R 0 1| * (B1 : ℝ)) / R 0 0 ≤ (⌈(M + |R 0 1| * (B1 : ℝ)) / R 0 0⌉ : ℝ) :=
        Int.le_ceil _
      have hcast : (B0 : ℝ) = (⌈(M + |R 0 1| * (B1 : ℝ)) / R 0 0⌉ : ℝ) + 1 := by simp [B0]
      linarith
    have hv0_lo : -B0 ≤ v 0 := by
      have : -(B0 : ℝ) ≤ (v 0 : ℝ) := (abs_le.mp hv0_B0).1
      exact_mod_cast this
    have hv0_hi : v 0 ≤ B0 := by exact_mod_cast (abs_le.mp hv0_B0).2
    have hv1_lo : -B1 ≤ v 1 := by
      have : -(B1 : ℝ) ≤ (v 1 : ℝ) := (abs_le.mp hv1_B1).1
      exact_mod_cast this
    have hv1_hi : v 1 ≤ B1 := by exact_mod_cast (abs_le.mp hv1_B1).2
    have hv_mem : v ∈ box := by
      simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨(v 0, v 1), ⟨⟨hv0_lo, hv0_hi⟩, ⟨hv1_lo, hv1_hi⟩⟩, by ext i; fin_cases i <;> simp⟩, hv⟩
    exact hv1_min v hv_mem
  · have h1 : primalSq R v1 0 ≤ primalSq R ![1, 0] 0 := hv1_min ![1, 0] he0_mem
    have h2 : primalSq R ![1, 0] 0 = M ^ 2 := by
      rw [primalSq_2d_expand R hR10]; simp [M]
    linarith

/-- **2D Gauss Reduction**: Every unit-covolume 2D upper-triangular lattice `R` with `λ₁(R) ≥ 1`
    has QR parameters `(x, y)` in the Gauss triangle `0 ≤ x ≤ 1/2`, `1 ≤ x² + y²`, `0 < y ≤ 1`
    with identical discrete Gaussian mass `rhoPrimal R s = rhoPrimal (R2D x y) s` for all `s > 0`. -/
theorem gauss_reduction_d2 (R : Fin 2 → Fin 2 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 / 2 ∧ 0 < y ∧ y ≤ 1 ∧ 1 ≤ x ^ 2 + y ^ 2 ∧
      ∀ s : ℝ, 0 < s → rhoPrimal R s = rhoPrimal (R2D x y) s := by
  have hR10 : R 1 0 = 0 := hR_upper 1 0 (by decide)
  have hR0 : 0 < R 0 0 := hR_pos 0
  have hR1 : 0 < R 1 1 := hR_pos 1
  have hdet' : R 0 0 * R 1 1 = 1 := by
    unfold upperDet at hdet; rw [Fin.prod_univ_two] at hdet; exact hdet
  obtain ⟨v1, hv1_ne, hv1_min⟩ := exists_shortest_2d R hR10 hR0 hR1
  have hv1_ge1 : 1 ≤ primalSq R v1 0 := hprimal1 v1 hv1_ne
  -- Step 1: v1 is primitive (Int.gcd (v1 0) (v1 1) = 1)
  have hgcd1 : Int.gcd (v1 0) (v1 1) = 1 := by
    generalize hg_def : Int.gcd (v1 0) (v1 1) = g
    have hg_pos : 0 < g := by
      apply Nat.pos_of_ne_zero
      intro hg0
      rw [hg0] at hg_def
      have h0 : v1 0 = 0 := (Int.gcd_eq_zero_iff.mp hg_def).1
      have h1 : v1 1 = 0 := (Int.gcd_eq_zero_iff.mp hg_def).2
      apply hv1_ne; ext i; fin_cases i <;> simp [h0, h1]
    by_contra hg_ne1
    have hg_ge2 : 2 ≤ g := by omega
    obtain ⟨q0, hq0⟩ : (g : ℤ) ∣ v1 0 := hg_def ▸ Int.gcd_dvd_left (v1 0) (v1 1)
    obtain ⟨q1, hq1⟩ : (g : ℤ) ∣ v1 1 := hg_def ▸ Int.gcd_dvd_right (v1 0) (v1 1)
    let q : Fin 2 → ℤ := ![q0, q1]
    have hq_ne : q ≠ 0 := by
      intro hq
      apply hv1_ne; ext i; fin_cases i
      · have h0 : q0 = 0 := by simpa [q] using congrFun hq 0
        change v1 0 = 0; rw [hq0, h0, mul_zero]
      · have h1 : q1 = 0 := by simpa [q] using congrFun hq 1
        change v1 1 = 0; rw [hq1, h1, mul_zero]
    have hsq_rel : primalSq R v1 0 = (g : ℝ) ^ 2 * primalSq R q 0 := by
      rw [primalSq_2d_expand R hR10 v1, primalSq_2d_expand R hR10 q]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hq0, hq1]
      push_cast; ring
    have hq_le : primalSq R v1 0 ≤ primalSq R q 0 := hv1_min q hq_ne
    have hq_ge1 : 1 ≤ primalSq R q 0 := hprimal1 q hq_ne
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge2
    have hgsq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- Step 2: Bezout yields u with det(v1, u) = 1
  have hbez : (1 : ℤ) = v1 0 * Int.gcdA (v1 0) (v1 1) + v1 1 * Int.gcdB (v1 0) (v1 1) := by
    have h := Int.gcd_eq_gcd_ab (v1 0) (v1 1)
    rw [hgcd1] at h
    exact h
  let u0 : ℤ := -Int.gcdB (v1 0) (v1 1)
  let u1 : ℤ := Int.gcdA (v1 0) (v1 1)
  have hdet_u : v1 0 * u1 - v1 1 * u0 = 1 := by dsimp [u0, u1]; linarith
  -- Step 3: Size-reduce u against v1 via k = ⌊⟨R v1, R u⟩ / ‖R v1‖² + 1/2⌋
  let a1 : ℝ := R 0 0 * (v1 0 : ℝ) + R 0 1 * (v1 1 : ℝ)
  let b1 : ℝ := R 1 1 * (v1 1 : ℝ)
  let au : ℝ := R 0 0 * (u0 : ℝ) + R 0 1 * (u1 : ℝ)
  let bu : ℝ := R 1 1 * (u1 : ℝ)
  have hL1_eq : primalSq R v1 0 = a1 ^ 2 + b1 ^ 2 := primalSq_2d_expand R hR10 v1
  have hL1_pos : 0 < a1 ^ 2 + b1 ^ 2 := by linarith
  let μ : ℝ := (a1 * au + b1 * bu) / (a1 ^ 2 + b1 ^ 2)
  let k : ℤ := ⌊μ + 1 / 2⌋
  let w0 : ℤ := u0 - k * v1 0
  let w1 : ℤ := u1 - k * v1 1
  have hdet_w : v1 0 * w1 - v1 1 * w0 = 1 := by dsimp [w0, w1]; linear_combination hdet_u
  let aw : ℝ := R 0 0 * (w0 : ℝ) + R 0 1 * (w1 : ℝ)
  let bw : ℝ := R 1 1 * (w1 : ℝ)
  have hdot_w : (a1 * aw + b1 * bw) / (a1 ^ 2 + b1 ^ 2) = μ - (k : ℝ) := by
    have haw : aw = au - (k : ℝ) * a1 := by dsimp [aw, au, a1, w0, w1]; push_cast; ring
    have hbw : bw = bu - (k : ℝ) * b1 := by dsimp [bw, bu, b1, w1]; push_cast; ring
    rw [haw, hbw]
    dsimp [μ]
    field_simp [hL1_pos.ne']
    ring
  have hmu_lo : -(1 / 2 : ℝ) ≤ μ - (k : ℝ) := by
    have hle : (k : ℝ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
    linarith
  have hmu_hi : μ - (k : ℝ) ≤ 1 / 2 := by
    have hlt : μ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (μ + 1 / 2)
    linarith
  -- Step 4: Flip sign of w if needed so inner product is nonnegative
  let sgn : ℤ := if 0 ≤ μ - (k : ℝ) then 1 else -1
  let v20 : ℤ := sgn * w0
  let v21 : ℤ := sgn * w1
  let v2 : Fin 2 → ℤ := ![v20, v21]
  have hsgn_sq : (sgn : ℝ) ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_sq_int : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> decide
  have hdet_v2 : v1 0 * v21 - v1 1 * v20 = sgn := by
    dsimp [v20, v21]; linear_combination sgn * hdet_w
  let x : ℝ := (sgn : ℝ) * (μ - (k : ℝ))
  let y : ℝ := 1 / (a1 ^ 2 + b1 ^ 2)
  have hx0 : 0 ≤ x := by dsimp [x, sgn]; split_ifs with h <;> simp <;> linarith
  have hx12 : x ≤ 1 / 2 := by dsimp [x, sgn]; split_ifs with h <;> simp <;> linarith
  have hy0 : 0 < y := one_div_pos.mpr hL1_pos
  have hy1 : y ≤ 1 := by dsimp [y]; exact (div_le_one hL1_pos).mpr (by linarith)
  let av2 : ℝ := R 0 0 * (v20 : ℝ) + R 0 1 * (v21 : ℝ)
  let bv2 : ℝ := R 1 1 * (v21 : ℝ)
  have hcross : a1 * bv2 - b1 * av2 = (sgn : ℝ) := by
    have h1 : a1 * bv2 - b1 * av2 = (R 0 0 * R 1 1) * ((v1 0 : ℝ) * (v21 : ℝ) - (v1 1 : ℝ) * (v20 : ℝ)) := by
      dsimp [a1, b1, av2, bv2]; ring
    have hdetR : (v1 0 : ℝ) * (v21 : ℝ) - (v1 1 : ℝ) * (v20 : ℝ) = (sgn : ℝ) := by
      exact_mod_cast hdet_v2
    rw [h1, hdet', hdetR, one_mul]
  have hdot_v2 : a1 * av2 + b1 * bv2 = x / y := by
    have hav2 : av2 = (sgn : ℝ) * aw := by dsimp [av2, aw, v20, v21]; push_cast; ring
    have hbv2 : bv2 = (sgn : ℝ) * bw := by dsimp [bv2, bw, v21]; push_cast; ring
    rw [hav2, hbv2]
    have hdw : a1 * aw + b1 * bw = (μ - (k : ℝ)) * (a1 ^ 2 + b1 ^ 2) :=
      (div_eq_iff hL1_pos.ne').mp hdot_w
    have hxy : x / y = (sgn : ℝ) * (μ - (k : ℝ)) * (a1 ^ 2 + b1 ^ 2) := by
      dsimp [x, y]; field_simp [hL1_pos.ne']
    rw [hxy]
    linear_combination (sgn : ℝ) * hdw
  have hnorm_v2 : av2 ^ 2 + bv2 ^ 2 = (x ^ 2 + y ^ 2) / y := by
    have hlag : (a1 ^ 2 + b1 ^ 2) * (av2 ^ 2 + bv2 ^ 2) =
        (a1 * av2 + b1 * bv2) ^ 2 + (a1 * bv2 - b1 * av2) ^ 2 := by ring
    rw [hdot_v2, hcross, hsgn_sq] at hlag
    have hL1y : a1 ^ 2 + b1 ^ 2 = 1 / y := by dsimp [y]; rw [one_div_one_div]
    rw [hL1y] at hlag
    have hyne : y ≠ 0 := hy0.ne'
    field_simp [hyne] at hlag ⊢
    linarith
  have hv2_ne : v2 ≠ 0 := by
    intro h0
    have h20 : v20 = 0 := by simpa [v2] using congrFun h0 0
    have h21 : v21 = 0 := by simpa [v2] using congrFun h0 1
    rw [h20, h21] at hdet_v2
    dsimp [sgn] at hdet_v2
    split_ifs at hdet_v2 <;> omega
  have hxy_ge1 : 1 ≤ x ^ 2 + y ^ 2 := by
    have hmin := hv1_min v2 hv2_ne
    have hv2_sq : primalSq R v2 0 = (x ^ 2 + y ^ 2) / y := by
      rw [primalSq_2d_expand R hR10 v2]
      simpa [v2, av2, bv2] using hnorm_v2
    rw [hL1_eq, hv2_sq] at hmin
    have h1 : 1 / y ≤ (x ^ 2 + y ^ 2) / y := by dsimp [y]; rwa [one_div_one_div]
    exact (div_le_div_iff_of_pos_right hy0).mp h1
  -- Step 5: Unimodular bijection e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) mapping (m, n) ↦ m • v1 + n • v2
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun p => ![p 0 * v1 0 + p 1 * v20, p 0 * v1 1 + p 1 * v21]
      invFun := fun q => ![sgn * (q 0 * v21 - q 1 * v20), sgn * (v1 0 * q 1 - v1 1 * q 0)]
      left_inv := fun p => by
        ext i; fin_cases i
        · change sgn * ((p 0 * v1 0 + p 1 * v20) * v21 - (p 0 * v1 1 + p 1 * v21) * v20) = p 0
          have h1 : (p 0 * v1 0 + p 1 * v20) * v21 - (p 0 * v1 1 + p 1 * v21) * v20 =
              p 0 * (v1 0 * v21 - v1 1 * v20) := by ring
          rw [h1, hdet_v2]
          linear_combination p 0 * hsgn_sq_int
        · change sgn * (v1 0 * (p 0 * v1 1 + p 1 * v21) - v1 1 * (p 0 * v1 0 + p 1 * v20)) = p 1
          have h1 : v1 0 * (p 0 * v1 1 + p 1 * v21) - v1 1 * (p 0 * v1 0 + p 1 * v20) =
              p 1 * (v1 0 * v21 - v1 1 * v20) := by ring
          rw [h1, hdet_v2]
          linear_combination p 1 * hsgn_sq_int
      right_inv := fun q => by
        ext i; fin_cases i
        · change sgn * (q 0 * v21 - q 1 * v20) * v1 0 + sgn * (v1 0 * q 1 - v1 1 * q 0) * v20 = q 0
          have h1 : sgn * (q 0 * v21 - q 1 * v20) * v1 0 + sgn * (v1 0 * q 1 - v1 1 * q 0) * v20 =
              sgn * (v1 0 * v21 - v1 1 * v20) * q 0 := by ring
          rw [h1, hdet_v2]
          linear_combination q 0 * hsgn_sq_int
        · change sgn * (q 0 * v21 - q 1 * v20) * v1 1 + sgn * (v1 0 * q 1 - v1 1 * q 0) * v21 = q 1
          have h1 : sgn * (q 0 * v21 - q 1 * v20) * v1 1 + sgn * (v1 0 * q 1 - v1 1 * q 0) * v21 =
              sgn * (v1 0 * v21 - v1 1 * v20) * q 1 := by ring
          rw [h1, hdet_v2]
          linear_combination q 1 * hsgn_sq_int }
  refine ⟨x, y, hx0, hx12, hy0, hy1, hxy_ge1, fun s _ => ?_⟩
  unfold rhoPrimal
  rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  congr 1
  rw [primalSq_2d_expand R hR10 (e p), R2D_primalSq x hy0 p]
  unfold q2D
  have he0 : R 0 0 * ((e p 0 : ℤ) : ℝ) + R 0 1 * ((e p 1 : ℤ) : ℝ) =
      (p 0 : ℝ) * a1 + (p 1 : ℝ) * av2 := by
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add,
      Int.cast_mul]
    dsimp [a1, av2]; ring
  have he1 : R 1 1 * ((e p 1 : ℤ) : ℝ) = (p 0 : ℝ) * b1 + (p 1 : ℝ) * bv2 := by
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add,
      Int.cast_mul]
    dsimp [b1, bv2]; ring
  rw [he0, he1]
  have hL1y : a1 ^ 2 + b1 ^ 2 = 1 / y := by dsimp [y]; rw [one_div_one_div]
  have hexp : ((p 0 : ℝ) * a1 + (p 1 : ℝ) * av2) ^ 2 + ((p 0 : ℝ) * b1 + (p 1 : ℝ) * bv2) ^ 2 =
      (p 0 : ℝ) ^ 2 * (a1 ^ 2 + b1 ^ 2) + 2 * (p 0 : ℝ) * (p 1 : ℝ) * (a1 * av2 + b1 * bv2) +
      (p 1 : ℝ) ^ 2 * (av2 ^ 2 + bv2 ^ 2) := by ring
  rw [hexp, hL1y, hdot_v2, hnorm_v2]
  field_simp [hy0.ne']
  ring

/-! ## Section 4: Elementary Exponential Bounds & Exact Quadrant Decomposition (`t ≥ 1`) -/

private theorem exp_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at h
  linarith

private theorem exp_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at h
  linarith

private theorem exp_neg_ge_poly4 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 - 5 / 96 * y ^ 4 ≤ Real.exp (-y) := by
  have habs : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; exact hy1
  have hb := Real.exp_bound habs (n := 4) (by decide)
  rw [abs_neg, abs_of_nonneg hy0] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hlo := (abs_le.mp hb).1
  linarith

private theorem exp_neg_ge_poly8 {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    (1 - x / 8 + (x / 8) ^ 2 / 2 - (x / 8) ^ 3 / 6 - 5 / 96 * (x / 8) ^ 4) ^ 8 ≤ Real.exp (-x) := by
  set y : ℝ := x / 8
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hp_nn : 0 ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 - 5 / 96 * y ^ 4 := by
    have h1 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have h2 : y ^ 4 ≤ y ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y - 1)]
  have hstep := exp_neg_ge_poly4 hy0 hy1
  have hpow := pow_le_pow_left₀ hp_nn hstep 8
  rw [← Real.exp_nat_mul] at hpow
  simpa [y, show (8 : ℝ) * -(x / 8) = -x by ring] using hpow

private theorem exp_sub_exp_neg_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - Real.exp (-u) ≤ 2 * u * (1 + u ^ 2 / 6 + u ^ 4 / 100) := by
  have habs1 : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have habs2 : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact hu1
  have h1 := Real.exp_bound habs1 (n := 5) (by decide)
  have h2 := Real.exp_bound habs2 (n := 5) (by decide)
  rw [abs_of_nonneg hu0] at h1
  rw [abs_neg, abs_of_nonneg hu0] at h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  have h1_hi := (abs_le.mp h1).2
  have h2_lo := (abs_le.mp h2).1
  linarith

/-- Exact algebraic quadrant bound: for any `a, b ≥ 1`, `P > 0`, `x ≥ 0`, `0 < y ≤ 1`, `1 ≤ x² + y²`:
    `2 (e^{-P q(-a, b)} + e^{-P q(a, b)} - 2 e^{-P (a² + b²)}) ≤ 2 e^{-P q(-a, b)} (1 - e^{-2 P a b x / y})²`. -/
private theorem quadrant_pair_le {P x y : ℝ} (hP : 0 < P) (_hx : 0 ≤ x) (hy0 : 0 < y)
    (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2) (a b : Nat) :
    2 * (Real.exp (-P * q2D x y (-(a : ℤ)) (b : ℤ)) + Real.exp (-P * q2D x y (a : ℤ) (b : ℤ)) -
      2 * Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))) ≤
    2 * Real.exp (-P * q2D x y (-(a : ℤ)) (b : ℤ)) *
      (1 - Real.exp (-(2 * P * (a : ℝ) * (b : ℝ) * x / y))) ^ 2 := by
  let A : ℝ := P * (((a : ℝ) ^ 2 * (1 / y - 1)) + (b : ℝ) ^ 2 * ((x ^ 2 + y ^ 2) / y - 1))
  let B : ℝ := 2 * P * (a : ℝ) * (b : ℝ) * x / y
  have hα : 0 ≤ 1 / y - 1 := by rw [sub_nonneg]; exact (one_le_div hy0).mpr hy1
  have hβ : 0 ≤ (x ^ 2 + y ^ 2) / y - 1 := by
    rw [sub_nonneg]; exact (one_le_div hy0).mpr (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hqneg : -P * q2D x y (-(a : ℤ)) (b : ℤ) = -P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - A + B := by
    unfold q2D; dsimp [A, B]; push_cast; field_simp [hy0.ne']; ring
  have hqpos : -P * q2D x y (a : ℤ) (b : ℤ) = -P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - A - B := by
    unfold q2D; dsimp [A, B]; push_cast; field_simp [hy0.ne']; ring
  have hexpA : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexpB_eq : Real.exp (-P * q2D x y (-(a : ℤ)) (b : ℤ)) * (1 - Real.exp (-B)) ^ 2 =
      Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) * Real.exp (-A) *
        (Real.exp B + Real.exp (-B) - 2) := by
    rw [hqneg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    have hmul : Real.exp B * (1 - Real.exp (-B)) ^ 2 = Real.exp B + Real.exp (-B) - 2 := by
      have h1 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp B * (Real.exp (-B)) ^ 2 = Real.exp (-B) := by
        calc Real.exp B * (Real.exp (-B)) ^ 2 = (Real.exp B * Real.exp (-B)) * Real.exp (-B) := by ring
          _ = Real.exp (-B) := by rw [h1, one_mul]
      calc Real.exp B * (1 - Real.exp (-B)) ^ 2
          = Real.exp B - 2 * (Real.exp B * Real.exp (-B)) + Real.exp B * (Real.exp (-B)) ^ 2 := by ring
        _ = Real.exp B + Real.exp (-B) - 2 := by rw [h1, h2]; ring
    calc Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) * Real.exp (-A) * Real.exp B * (1 - Real.exp (-B)) ^ 2
        = Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) * Real.exp (-A) *
            (Real.exp B * (1 - Real.exp (-B)) ^ 2) := by ring
      _ = Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) * Real.exp (-A) *
            (Real.exp B + Real.exp (-B) - 2) := by rw [hmul]
  have hsub1 : -P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - A + B =
      (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + -A) + B := by ring
  have hsub2 : -P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - A - B =
      (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + -A) + -B := by ring
  rw [mul_assoc, hexpB_eq, hqneg, hqpos, hsub1, hsub2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  have hE0 : 0 ≤ Real.exp (-P * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := (Real.exp_pos _).le
  nlinarith

/-- Lower bound `q2D x y (-a) b ≥ a² - a b + b²` on the Gauss triangle. -/
private theorem q2D_neg_ge {x y : ℝ} (_hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2) (a b : Nat) :
    (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤ q2D x y (-(a : ℤ)) (b : ℤ) := by
  unfold q2D
  push_cast
  have hnum : (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤
      (-(a : ℝ) + (b : ℝ) * x) ^ 2 + ((b : ℝ) * y) ^ 2 := by
    have h1 : (-(a : ℝ) + (b : ℝ) * x) ^ 2 + ((b : ℝ) * y) ^ 2 =
        (a : ℝ) ^ 2 - 2 * (a : ℝ) * (b : ℝ) * x + (b : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by ring
    rw [h1]
    have hab : 0 ≤ (a : ℝ) * (b : ℝ) := by positivity
    nlinarith [sq_nonneg (b : ℝ)]
  have hnn : 0 ≤ (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ) / 2), sq_nonneg (b : ℝ)]
  exact le_trans hnum (le_div_iff₀ hy0 |>.mpr (by nlinarith))

/-- Elementary quadratic-to-linear lower bound: for `a ≥ 1, b ≥ 1, a + b ≥ 3`,
    `a² - a b + b² ≥ a + b`. -/
private theorem quad_ge_sum_of_ge3 {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    (a : ℝ) + (b : ℝ) ≤ (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
    push_cast; nlinarith
  · by_cases hb1 : b = 1
    · subst hb1
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
      push_cast; nlinarith
    · have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

/-- Elementary bound `(n + 1)² ≤ 4^n` for all `n : Nat`. -/
private theorem succ_sq_le_four_pow : ∀ n : Nat, ((n + 1 : Nat) : ℝ) ^ 2 ≤ (4 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := succ_sq_le_four_pow (n + 1)
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have h2 : (((n + 2 + 1 : Nat) : ℝ)) ^ 2 ≤ 4 * (((n + 2 : Nat) : ℝ)) ^ 2 := by
        push_cast; nlinarith
      calc (((n + 2 + 1 : Nat) : ℝ)) ^ 2 ≤ 4 * (((n + 2 : Nat) : ℝ)) ^ 2 := h2
        _ ≤ 4 * (4 : ℝ) ^ (n + 1) := by linarith
        _ = (4 : ℝ) ^ (n + 2) := by ring

/-- Geometric tail bound (constant form): for `P ≥ 3.14`,
    `∑' p : Nat × Nat, (if p.1 + p.2 ≥ 1 then exp(-P * ((p.1+1) + (p.2+1) - 1)) else 0) ≤ 2.3 * exp(-2 * P)`. -/
private theorem tail_const_bound {P : ℝ} (hP : 3.14 ≤ P) :
    Summable (fun p : Nat × Nat =>
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) ∧
    (∑' p : Nat × Nat,
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) ≤
      (23 / 10 : ℝ) * Real.exp (-2 * P) := by
  let r : ℝ := Real.exp (-P)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 20 := by
    have h1 : (20 : ℝ) ≤ Real.exp P := by
      have ht := exp_ge_taylor5 (by linarith : (0 : ℝ) ≤ P)
      have h2 : (3.14 : ℝ) ^ 2 ≤ P ^ 2 := by nlinarith
      have h3 : (3.14 : ℝ) ^ 3 ≤ P ^ 3 := by nlinarith
      have h4 : (3.14 : ℝ) ^ 4 ≤ P ^ 4 := by nlinarith
      have h5 : (3.14 : ℝ) ^ 5 ≤ P ^ 5 := by nlinarith
      linarith
    rw [show r = (Real.exp P)⁻¹ from Real.exp_neg P]
    exact (inv_le_comm₀ (Real.exp_pos P) (by norm_num)).mpr (by linarith)
  have hr_lt1 : r < 1 := by linarith
  have hgeom : Summable (fun n : Nat => r ^ n) := summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hprod : Summable (fun p : Nat × Nat => r * (r ^ p.1 * r ^ p.2)) :=
    (hgeom.mul_of_nonneg hgeom (fun _ => pow_nonneg hr_pos.le _) (fun _ => pow_nonneg hr_pos.le _)).mul_left r
  have hterm : ∀ p : Nat × Nat,
      Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1)) = r * (r ^ p.1 * r ^ p.2) := by
    intro p
    dsimp [r]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hsum_ite : Summable (fun p : Nat × Nat =>
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hprod
    split_ifs
    · positivity
    · rw [hterm]
  refine ⟨hsum_ite, ?_⟩
  have hprod0 : Summable (fun p : Nat × Nat => r ^ p.1 * r ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ => pow_nonneg hr_pos.le _) (fun _ => pow_nonneg hr_pos.le _)
  have htsum_prod0 : (∑' p : Nat × Nat, r ^ p.1 * r ^ p.2) = (1 - r)⁻¹ ^ 2 := by
    rw [hprod0.tsum_prod]
    simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, tsum_mul_right,
      tsum_geometric_of_lt_one hr_pos.le hr_lt1, sq]
  have htsum_full : (∑' p : Nat × Nat, r * (r ^ p.1 * r ^ p.2)) = r * (1 - r)⁻¹ ^ 2 := by
    rw [tsum_mul_left, htsum_prod0]
  have hdiff : (∑' p : Nat × Nat,
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) =
      (∑' p : Nat × Nat, r * (r ^ p.1 * r ^ p.2)) - r := by
    have hsub : ∀ p : Nat × Nat,
        r * (r ^ p.1 * r ^ p.2) -
          (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) =
        if p = (0, 0) then r else 0 := by
      intro ⟨i, j⟩
      by_cases h : i = 0 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (i, j) ≠ (0, 0) := fun heq => h (Prod.mk.inj heq)
        simp only [h, hne, ↓reduceIte]
        rw [hterm (i, j), sub_self]
    have h1 := hprod.tsum_sub hsum_ite
    simp_rw [hsub, tsum_ite_eq] at h1
    linarith
  rw [hdiff, htsum_full]
  have h1mr : 0 < 1 - r := by linarith
  have hsq_r : Real.exp (-2 * P) = r ^ 2 := by
    dsimp [r]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq_r]
  have hinv_eq : r * (1 - r)⁻¹ ^ 2 - r = r ^ 2 * (2 - r) / (1 - r) ^ 2 := by
    field_simp [h1mr.ne']; ring
  rw [hinv_eq, div_le_iff₀ (sq_pos_of_pos h1mr)]
  nlinarith

/-- Geometric tail bound (quadratic form for `x ≤ 31/100`, `P ≥ 3.14`):
    `∑_{(a,b) ≠ (1,1)} e^{-P (q(-a,b) - 1)} (a b)² ≤ (17 / 4) * e^{-2 P}`. -/
private theorem tail_quad_bound {P x y : ℝ} (hP : 3.14 ≤ P)
    (hx0 : 0 ≤ x) (hx31 : x ≤ 31 / 100) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2) :
    Summable (fun p : Nat × Nat =>
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
      else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) ∧
    (∑' p : Nat × Nat,
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
      else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) ≤
      (17 / 4 : ℝ) * Real.exp (-2 * P) := by
  have hx12 : x ≤ 1 / 2 := by linarith
  let r : ℝ := Real.exp (-P)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 22 := by
    have h1 : (22 : ℝ) ≤ Real.exp P := by
      have ht := exp_ge_taylor7 (by linarith : (0 : ℝ) ≤ P)
      have h2 : (3.14 : ℝ) ^ 2 ≤ P ^ 2 := by nlinarith
      have h3 : (3.14 : ℝ) ^ 3 ≤ P ^ 3 := by nlinarith
      have h4 : (3.14 : ℝ) ^ 4 ≤ P ^ 4 := by nlinarith
      have h5 : (3.14 : ℝ) ^ 5 ≤ P ^ 5 := by nlinarith
      have h6 : (3.14 : ℝ) ^ 6 ≤ P ^ 6 := by nlinarith
      have h7 : (3.14 : ℝ) ^ 7 ≤ P ^ 7 := by nlinarith
      linarith
    rw [show r = (Real.exp P)⁻¹ from Real.exp_neg P]
    exact (inv_le_comm₀ (Real.exp_pos P) (by norm_num)).mpr (by linarith)
  let q : ℝ := 4 * r
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le : q ≤ 2 / 11 := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by linarith
  have hgeom : Summable (fun n : Nat => q ^ n) := summable_geometric_of_lt_one hq_pos.le hq_lt1
  have hprod0 : Summable (fun p : Nat × Nat => q ^ p.1 * q ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ => pow_nonneg hq_pos.le _) (fun _ => pow_nonneg hq_pos.le _)
  have hprod : Summable (fun p : Nat × Nat => r * (q ^ p.1 * q ^ p.2)) := hprod0.mul_left r
  let g : Nat × Nat → ℝ := fun p =>
    if p.1 = 0 ∧ p.2 = 0 then 0
    else if (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) then 4 * Real.exp (-(11 / 4 : ℝ) * P)
    else r * (q ^ p.1 * q ^ p.2)
  have hg_sum : Summable g := by
    have hfin : Summable (fun p : Nat × Nat =>
        if (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) then 4 * Real.exp (-(11 / 4 : ℝ) * P) else 0) := by
      refine summable_of_ne_finset_zero (s := ({(1, 0), (0, 1)} : Finset (Nat × Nat))) ?_
      intro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
      simp [hp.1, hp.2]
    refine Summable.of_nonneg_of_le (fun p => by dsimp [g]; split_ifs <;> positivity) (fun p => ?_)
      (hfin.add hprod)
    dsimp [g]
    have hE0 : 0 ≤ 4 * Real.exp (-(11 / 4 : ℝ) * P) := by positivity
    have hP0 : 0 ≤ r * (q ^ p.1 * q ^ p.2) := by positivity
    split_ifs <;> linarith
  have hq21 : (11 / 4 : ℝ) ≤ q2D x y (-2) 1 - 1 := by
    unfold q2D; push_cast
    have hnum : (11 / 4 : ℝ) * y + y ≤ (-2 + 1 * x) ^ 2 + (1 * y) ^ 2 := by
      have : (-2 + 1 * x) ^ 2 + (1 * y) ^ 2 = 4 - 4 * x + (x ^ 2 + y ^ 2) := by ring
      rw [this]; nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ hy0]; linarith
  have hq12 : (11 / 4 : ℝ) ≤ q2D x y (-1) 2 - 1 := by
    unfold q2D; push_cast
    have hnum : (11 / 4 : ℝ) * y + y ≤ (-1 + 2 * x) ^ 2 + (2 * y) ^ 2 := by
      have : (-1 + 2 * x) ^ 2 + (2 * y) ^ 2 = 1 - 4 * x + 4 * (x ^ 2 + y ^ 2) := by ring
      rw [this]; nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ hy0]; linarith
  have hle_g : ∀ p : Nat × Nat,
      (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
       else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
         (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) ≤ g p := by
    intro ⟨i, j⟩
    dsimp only [g]
    by_cases h0 : i = 0 ∧ j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)
      · simp only [h1, ↓reduceIte]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hexp : Real.exp (-P * (q2D x y (-2) 1 - 1)) ≤ Real.exp (-(11 / 4 : ℝ) * P) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h4 : (((1 + 1 : Nat) : ℝ) * ((0 + 1 : Nat) : ℝ)) ^ 2 = 4 := by norm_num
          change Real.exp (-P * (q2D x y (-2) 1 - 1)) * (((1 + 1 : Nat) : ℝ) * ((0 + 1 : Nat) : ℝ)) ^ 2 ≤ _
          rw [h4]; linarith
        · have hexp : Real.exp (-P * (q2D x y (-1) 2 - 1)) ≤ Real.exp (-(11 / 4 : ℝ) * P) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h4 : (((0 + 1 : Nat) : ℝ) * ((1 + 1 : Nat) : ℝ)) ^ 2 = 4 := by norm_num
          change Real.exp (-P * (q2D x y (-1) 2 - 1)) * (((0 + 1 : Nat) : ℝ) * ((1 + 1 : Nat) : ℝ)) ^ 2 ≤ _
          rw [h4]; linarith
      · simp only [h1, ↓reduceIte]
        have hab3 : 3 ≤ (i + 1) + (j + 1) := by omega
        have hqge := le_trans (quad_ge_sum_of_ge3 (by omega) (by omega) hab3)
          (q2D_neg_ge hx0 hx12 hy0 hy1 hxy (i + 1) (j + 1))
        have hexp : Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) ≤
            r * (r ^ i * r ^ j) := by
          have hr_eq : r * (r ^ i * r ^ j) =
              Real.exp (-P * (((i + 1 : Nat) : ℝ) + ((j + 1 : Nat) : ℝ) - 1)) := by
            dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
          rw [hr_eq]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hsq : (((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ)) ^ 2 ≤ (4 : ℝ) ^ i * (4 : ℝ) ^ j := by
          rw [mul_pow]
          exact mul_le_mul (succ_sq_le_four_pow i) (succ_sq_le_four_pow j) (by positivity) (by positivity)
        have hmul : Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) *
            (((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ)) ^ 2 ≤
            (r * (r ^ i * r ^ j)) * ((4 : ℝ) ^ i * (4 : ℝ) ^ j) :=
          mul_le_mul hexp hsq (by positivity) (by positivity)
        refine hmul.trans_eq ?_
        dsimp [q]; rw [mul_pow, mul_pow]; ring
  have hsum_main : Summable (fun p : Nat × Nat =>
      if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
      else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) hle_g hg_sum
  refine ⟨hsum_main, (hsum_main.tsum_le_tsum hle_g hg_sum).trans ?_⟩
  have htsum_prod : (∑' p : Nat × Nat, r * (q ^ p.1 * q ^ p.2)) = r * (1 - q)⁻¹ ^ 2 := by
    rw [tsum_mul_left, hprod0.tsum_prod]
    simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1, tsum_mul_right,
      tsum_geometric_of_lt_one hq_pos.le hq_lt1, sq]
  have htsum_g : (∑' p : Nat × Nat, g p) =
      8 * Real.exp (-(11 / 4 : ℝ) * P) + (r * (1 - q)⁻¹ ^ 2 - r - 2 * r * q) := by
    let S3 : Finset (Nat × Nat) := {(0, 0), (1, 0), (0, 1)}
    have hdiff_eq : ∀ p : Nat × Nat, g p - r * (q ^ p.1 * q ^ p.2) =
        if p = (0, 0) then -r
        else if p = (1, 0) then 4 * Real.exp (-(11 / 4 : ℝ) * P) - r * q
        else if p = (0, 1) then 4 * Real.exp (-(11 / 4 : ℝ) * P) - r * q
        else 0 := by
      intro ⟨i, j⟩
      dsimp only [g]
      by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp
      · have hne00 : (i, j) ≠ (0, 0) := fun h => h00 (Prod.mk.inj h)
        by_cases h10 : i = 1 ∧ j = 0
        · rcases h10 with ⟨rfl, rfl⟩; simp
        · have hne10 : (i, j) ≠ (1, 0) := fun h => h10 (Prod.mk.inj h)
          by_cases h01 : i = 0 ∧ j = 1
          · rcases h01 with ⟨rfl, rfl⟩; simp
          · have hne01 : (i, j) ≠ (0, 1) := fun h => h01 (Prod.mk.inj h)
            simp [h00, h10, h01, hne00, hne10, hne01]
    have hfin_tsum : (∑' p : Nat × Nat, (g p - r * (q ^ p.1 * q ^ p.2))) =
        8 * Real.exp (-(11 / 4 : ℝ) * P) - r - 2 * r * q := by
      simp_rw [hdiff_eq]
      rw [tsum_eq_sum (s := S3)]
      · simp [S3]; ring
      · intro p hp
        simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2.1, hp.2.2]
    have hsub := hg_sum.tsum_sub hprod
    rw [htsum_prod] at hsub
    linarith
  rw [htsum_g]
  have hsq_r : Real.exp (-2 * P) = r ^ 2 := by
    dsimp [r]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp34 : Real.exp (-(3 / 4 : ℝ) * P) ≤ 1 / 9 := by
    have h1 : (9 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * P) := by
      have ht := exp_ge_taylor5 (by linarith : (0 : ℝ) ≤ (3 / 4 : ℝ) * P)
      have hx : (2.355 : ℝ) ≤ (3 / 4 : ℝ) * P := by linarith
      have h2 : (2.355 : ℝ) ^ 2 ≤ ((3 / 4 : ℝ) * P) ^ 2 := by nlinarith
      have h3 : (2.355 : ℝ) ^ 3 ≤ ((3 / 4 : ℝ) * P) ^ 3 := by nlinarith
      have h4 : (2.355 : ℝ) ^ 4 ≤ ((3 / 4 : ℝ) * P) ^ 4 := by nlinarith
      have h5 : (2.355 : ℝ) ^ 5 ≤ ((3 / 4 : ℝ) * P) ^ 5 := by nlinarith
      linarith
    rw [show -(3 / 4 : ℝ) * P = -((3 / 4 : ℝ) * P) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hterm1 : 8 * Real.exp (-(11 / 4 : ℝ) * P) ≤ (8 / 9 : ℝ) * r ^ 2 := by
    rw [show -(11 / 4 : ℝ) * P = -(3 / 4 : ℝ) * P + -2 * P by ring, Real.exp_add, hsq_r]
    nlinarith
  have h1mq : 0 < 1 - q := by linarith
  have hterm2 : r * (1 - q)⁻¹ ^ 2 - r - 2 * r * q ≤ (121 / 36 : ℝ) * r ^ 2 := by
    have hrew : r * (1 - q)⁻¹ ^ 2 - r - 2 * r * q = r * q ^ 2 * (3 - 2 * q) / (1 - q) ^ 2 := by
      field_simp [h1mq.ne']; ring
    rw [hrew, div_le_iff₀ (sq_pos_of_pos h1mq)]
    have hq_def : q = 4 * r := rfl
    rw [hq_def]
    have h9 : (9 / 11 : ℝ) ^ 2 ≤ (1 - 4 * r) ^ 2 := by nlinarith
    nlinarith
  rw [hsq_r]
  linarith

private def encQuad : (Bool × Bool) × (Nat × Nat) → ℤ × ℤ := fun ⟨⟨sm, sn⟩, ⟨a, b⟩⟩ =>
  (if sm then ((a + 1 : Nat) : ℤ) else -((a + 1 : Nat) : ℤ),
   if sn then ((b + 1 : Nat) : ℤ) else -((b + 1 : Nat) : ℤ))

private theorem encQuad_inj : Function.Injective encQuad := by
  intro ⟨⟨sm1, sn1⟩, ⟨a1, b1⟩⟩ ⟨⟨sm2, sn2⟩, ⟨a2, b2⟩⟩ h
  have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
  cases sm1 <;> cases sm2 <;> cases sn1 <;> cases sn2 <;>
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 <;>
    first | (exfalso; omega) | (congr 1; congr 1 <;> omega)

private theorem tsum_quad_four_copies {f : Nat × Nat → ℝ} (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) :
    Summable (fun p : ℤ × ℤ => if p.1 ≠ 0 ∧ p.2 ≠ 0 then (1 / 2 : ℝ) * f (p.1.natAbs - 1, p.2.natAbs - 1) else 0) ∧
    (∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then (1 / 2 : ℝ) * f (p.1.natAbs - 1, p.2.natAbs - 1) else 0) =
      2 * ∑' q : Nat × Nat, f q := by
  let M : ℤ × ℤ → ℝ := fun p =>
    if p.1 ≠ 0 ∧ p.2 ≠ 0 then (1 / 2 : ℝ) * f (p.1.natAbs - 1, p.2.natAbs - 1) else 0
  have hM_enc : ∀ q : (Bool × Bool) × (Nat × Nat), M (encQuad q) = (1 / 2 : ℝ) * f q.2 := by
    intro ⟨⟨sm, sn⟩, ⟨a, b⟩⟩
    have ha1 : ((a + 1 : Nat) : ℤ) ≠ 0 := by omega
    have ha2 : -((a + 1 : Nat) : ℤ) ≠ 0 := by omega
    have hb1 : ((b + 1 : Nat) : ℤ) ≠ 0 := by omega
    have hb2 : -((b + 1 : Nat) : ℤ) ≠ 0 := by omega
    have hna : (-((a + 1 : Nat) : ℤ)).natAbs = a + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hnb : (-((b + 1 : Nat) : ℤ)).natAbs = b + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    cases sm <;> cases sn <;>
      (dsimp only [M, encQuad];
       simp only [↓reduceIte, Bool.false_eq_true, ha1, ha2, hb1, hb2, ne_eq, not_false_eq_true,
         and_self, Int.natAbs_natCast, hna, hnb, Nat.add_sub_cancel])
  have hM_supp : ∀ p : ℤ × ℤ, p ∉ Set.range encQuad → M p = 0 := by
    intro ⟨m, n⟩ hp
    by_cases hmn : m ≠ 0 ∧ n ≠ 0
    · exfalso; apply hp
      refine ⟨⟨(decide (0 < m), decide (0 < n)), (m.natAbs - 1, n.natAbs - 1)⟩, ?_⟩
      rcases hmn with ⟨hm, hn⟩
      have hcoord : ∀ k : ℤ, k ≠ 0 →
          (if decide (0 < k) then ((k.natAbs - 1 + 1 : Nat) : ℤ) else -((k.natAbs - 1 + 1 : Nat) : ℤ)) = k := by
        intro k hk
        have hpos : k.natAbs - 1 + 1 = k.natAbs := by omega
        rw [hpos]
        rcases Int.natAbs_eq k with h | h
        · have hk0 : decide (0 < k) = true := decide_eq_true (by omega)
          rw [hk0]; simp only [↓reduceIte]; exact h.symm
        · have hk0 : decide (0 < k) = false := decide_eq_false (by omega)
          rw [hk0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h.symm
      exact Prod.ext (hcoord m hm) (hcoord n hn)
    · simp [M, hmn]
  have hsum_enc : Summable (fun q : (Bool × Bool) × (Nat × Nat) => (1 / 2 : ℝ) * f q.2) :=
    ((hasSum_fintype (fun _ : Bool × Bool => (1 / 2 : ℝ))).summable).mul_of_nonneg hf
      (fun _ => by norm_num) hf0
  have hsum_Menc : Summable (fun q => M (encQuad q)) := hsum_enc.congr fun q => (hM_enc q).symm
  have hsum_M : Summable M := (Function.Injective.summable_iff encQuad_inj hM_supp).mp hsum_Menc
  refine ⟨hsum_M, ?_⟩
  have hsupp_sub : Function.support M ⊆ Set.range encQuad := by
    intro p hp; by_contra h; exact hp (hM_supp p h)
  change (∑' p : ℤ × ℤ, M p) = 2 * ∑' q : Nat × Nat, f q
  rw [← tsum_subtype_eq_of_support_subset hsupp_sub, tsum_range M encQuad_inj,
      tsum_congr hM_enc, hsum_enc.tsum_prod]
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, tsum_mul_left]
  ring

private theorem tsum_q2D_sub_le {P x y : ℝ} (hP : 0 < P)
    (hx0 : 0 ≤ x) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hL' : Summable (fun p : ℤ × ℤ => Real.exp (-P * q2D x y p.1 p.2)))
    (hR' : Summable (fun p : ℤ × ℤ => Real.exp (-P * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))))
    (hquad :
      (∑' p : Nat × Nat,
        Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
      (1 - Real.exp (-P * (1 / y - 1))) +
      (1 - Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1)))) :
    (∑' p : ℤ × ℤ, Real.exp (-P * q2D x y p.1 p.2)) ≤
    (∑' p : ℤ × ℤ, Real.exp (-P * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  let d2 : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-P * q2D x y p.1 p.2) - Real.exp (-P * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hd2_sum : Summable d2 := hL'.sub hR'
  suffices htsum_le : (∑' p : ℤ × ℤ, d2 p) ≤ 0 by
    have hsub := hL'.tsum_sub hR'; linarith
  let Qterm : Nat × Nat → ℝ := fun p =>
    Real.exp (-P * q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ)) *
      (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2
  have hQterm_nn : ∀ p, 0 ≤ Qterm p := fun _ => by dsimp [Qterm]; positivity
  have hQterm_sum : Summable Qterm := by
    have hinj : Function.Injective (fun p : Nat × Nat => (-((p.1 + 1 : Nat) : ℤ), ((p.2 + 1 : Nat) : ℤ))) := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      ext <;> omega
    refine Summable.of_nonneg_of_le hQterm_nn (fun p => ?_) (hL'.comp_injective hinj)
    dsimp [Qterm]
    have hpos : 0 < Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y)) := Real.exp_pos _
    have hle1 : Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    have hsq1 : (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2 ≤ 1 := by
      nlinarith
    have hE : 0 ≤ Real.exp (-P * q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ)) := (Real.exp_pos _).le
    have hmul : Real.exp (-P * q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ)) *
        (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2 ≤
        Real.exp (-P * q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ)) * 1 :=
      mul_le_mul_of_nonneg_left hsq1 hE
    simpa [Function.comp] using hmul
  let Maxis : ℤ × ℤ → ℝ := fun p =>
    if p = (1, 0) ∨ p = (-1, 0) then Real.exp (-P / y) - Real.exp (-P)
    else if p = (0, 1) ∨ p = (0, -1) then Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P)
    else 0
  let Mquad : ℤ × ℤ → ℝ := fun p =>
    if p.1 ≠ 0 ∧ p.2 ≠ 0 then (1 / 2 : ℝ) * Qterm (p.1.natAbs - 1, p.2.natAbs - 1) else 0
  have ⟨hMquad_sum, hMquad_tsum⟩ := tsum_quad_four_copies hQterm_sum hQterm_nn
  have hMaxis_sum : Summable Maxis := by
    refine summable_of_ne_finset_zero (s := ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ))) ?_
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [Maxis, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have hMaxis_tsum : (∑' p : ℤ × ℤ, Maxis p) =
      2 * (Real.exp (-P / y) - Real.exp (-P)) + 2 * (Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P)) := by
    rw [tsum_eq_sum (s := ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)))]
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
      have h1 : Maxis (1, 0) = Real.exp (-P / y) - Real.exp (-P) := by simp [Maxis]
      have h2 : Maxis (-1, 0) = Real.exp (-P / y) - Real.exp (-P) := by simp [Maxis]
      have h3 : Maxis (0, 1) = Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P) := by simp [Maxis]
      have h4 : Maxis (0, -1) = Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P) := by simp [Maxis]
      rw [h1, h2, h3, h4]; ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [Maxis, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  let d2sym : ℤ × ℤ → ℝ := fun p => (d2 p + d2 (-p.1, p.2)) / 2
  have hd2_flip : Summable (fun p : ℤ × ℤ => d2 (-p.1, p.2)) :=
    (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).summable_iff.mpr hd2_sum
  have hd2sym_sum : Summable d2sym := (hd2_sum.add hd2_flip).div_const 2
  have hd2_eq_sym : (∑' p : ℤ × ℤ, d2 p) = ∑' p : ℤ × ℤ, d2sym p := by
    have hfl : (∑' p : ℤ × ℤ, d2 (-p.1, p.2)) = ∑' p : ℤ × ℤ, d2 p :=
      (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).tsum_eq d2
    dsimp only [d2sym]; rw [tsum_div_const, hd2_sum.tsum_add hd2_flip, hfl]; ring
  rw [hd2_eq_sym]
  have hd2sym_le : ∀ p : ℤ × ℤ, d2sym p ≤ Maxis p + Mquad p := by
    intro ⟨m, n⟩
    by_cases hm0 : m = 0
    · subst hm0
      have hmq0 : Mquad (0, n) = 0 := by simp [Mquad]
      rw [hmq0, add_zero]
      by_cases hn0 : n = 0
      · subst hn0; simp [d2sym, d2, Maxis, q2D]
      · by_cases hn1 : n = 1 ∨ n = -1
        · rcases hn1 with rfl | rfl
          · have hma : Maxis (0, 1) = Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P) := by simp [Maxis]
            have hq01 : -P * q2D x y 0 1 = -P * (x ^ 2 + y ^ 2) / y := by unfold q2D; push_cast; ring
            rw [hma]; dsimp only [d2sym, d2]; rw [neg_zero, hq01]; norm_num
          · have hma : Maxis (0, -1) = Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P) := by simp [Maxis]
            have hq01 : -P * q2D x y 0 (-1) = -P * (x ^ 2 + y ^ 2) / y := by unfold q2D; push_cast; ring
            rw [hma]; dsimp only [d2sym, d2]; rw [neg_zero, hq01]; norm_num
        · have hne1 : ((0 : ℤ), n) ≠ (1, 0) ∧ ((0 : ℤ), n) ≠ (-1, 0) := by
            constructor <;> (intro h; have := (Prod.mk.inj h).1; omega)
          have hne2 : ((0 : ℤ), n) ≠ (0, 1) ∧ ((0 : ℤ), n) ≠ (0, -1) := by
            constructor <;> (intro h; have := (Prod.mk.inj h).2; exact hn1 (by omega))
          have hma : Maxis (0, n) = 0 := by simp [Maxis, hne1.1, hne1.2, hne2.1, hne2.2]
          rw [hma]
          have hq : (n : ℝ) ^ 2 ≤ q2D x y 0 n := by
            unfold q2D; push_cast
            have : ((0 + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2) / y =
                (n : ℝ) ^ 2 * ((x ^ 2 + y ^ 2) / y) := by ring
            rw [this]
            have hfac : 1 ≤ (x ^ 2 + y ^ 2) / y := (one_le_div hy0).mpr (by linarith)
            nlinarith [sq_nonneg (n : ℝ)]
          have hexp : Real.exp (-P * q2D x y 0 n) ≤ Real.exp (-P * (n : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          dsimp only [d2sym, d2]
          simp only [neg_zero, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
          linarith
    · by_cases hn0 : n = 0
      · subst hn0
        have hmq0 : Mquad (m, 0) = 0 := by simp [Mquad]
        rw [hmq0, add_zero]
        by_cases hm1 : m = 1 ∨ m = -1
        · rcases hm1 with rfl | rfl
          · have hma : Maxis (1, 0) = Real.exp (-P / y) - Real.exp (-P) := by simp [Maxis]
            have hq1 : -P * q2D x y 1 0 = -P / y := by unfold q2D; push_cast; ring
            have hqm1 : -P * q2D x y (-1) 0 = -P / y := by unfold q2D; push_cast; ring
            rw [hma]; dsimp only [d2sym, d2]; rw [hq1, hqm1]; norm_num
          · have hma : Maxis (-1, 0) = Real.exp (-P / y) - Real.exp (-P) := by simp [Maxis]
            have hq1 : -P * q2D x y 1 0 = -P / y := by unfold q2D; push_cast; ring
            have hqm1 : -P * q2D x y (-1) 0 = -P / y := by unfold q2D; push_cast; ring
            rw [hma]; dsimp only [d2sym, d2]; rw [neg_neg, hq1, hqm1]; norm_num
        · have hne1 : (m, (0 : ℤ)) ≠ (1, 0) ∧ (m, (0 : ℤ)) ≠ (-1, 0) := by
            constructor <;> (intro h; have := (Prod.mk.inj h).1; exact hm1 (by omega))
          have hne2 : (m, (0 : ℤ)) ≠ (0, 1) ∧ (m, (0 : ℤ)) ≠ (0, -1) := by
            constructor <;> (intro h; have := (Prod.mk.inj h).2; omega)
          have hma : Maxis (m, 0) = 0 := by simp [Maxis, hne1.1, hne1.2, hne2.1, hne2.2]
          rw [hma]
          have hq : (m : ℝ) ^ 2 ≤ q2D x y m 0 := by
            unfold q2D; push_cast
            have : (((m : ℝ) + 0 * x) ^ 2 + (0 * y) ^ 2) / y = (m : ℝ) ^ 2 / y := by ring
            rw [this]; exact (le_div_iff₀ hy0).mpr (by nlinarith [sq_nonneg (m : ℝ)])
          have hqm : q2D x y (-m) 0 = q2D x y m 0 := by unfold q2D; push_cast; ring
          have hexp : Real.exp (-P * q2D x y m 0) ≤ Real.exp (-P * (m : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          dsimp only [d2sym, d2]
          simp only [hqm, Int.cast_neg, neg_sq, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
          linarith
      · have hne1 : (m, n) ≠ (1, 0) ∧ (m, n) ≠ (-1, 0) := by
          constructor <;> (intro h; exact hn0 (Prod.mk.inj h).2)
        have hne2 : (m, n) ≠ (0, 1) ∧ (m, n) ≠ (0, -1) := by
          constructor <;> (intro h; exact hm0 (Prod.mk.inj h).1)
        have hma : Maxis (m, n) = 0 := by simp [Maxis, hne1.1, hne1.2, hne2.1, hne2.2]
        have hm1 : m.natAbs - 1 + 1 = m.natAbs := by omega
        have hn1 : n.natAbs - 1 + 1 = n.natAbs := by omega
        have hmq : Mquad (m, n) =
            (1 / 2 : ℝ) * Real.exp (-P * q2D x y (-(m.natAbs : ℤ)) (n.natAbs : ℤ)) *
              (1 - Real.exp (-(2 * P * (m.natAbs : ℝ) * (n.natAbs : ℝ) * x / y))) ^ 2 := by
          dsimp only [Mquad, Qterm]
          simp only [hm0, hn0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hm1, hn1]
          ring
        rw [hma, zero_add, hmq]
        have hpair := quadrant_pair_le hP hx0 hy0 hy1 hxy m.natAbs n.natAbs
        have hsym : d2 (m, n) + d2 (-m, n) =
            Real.exp (-P * q2D x y (-(m.natAbs : ℤ)) (n.natAbs : ℤ)) +
            Real.exp (-P * q2D x y (m.natAbs : ℤ) (n.natAbs : ℤ)) -
            2 * Real.exp (-P * ((m.natAbs : ℝ) ^ 2 + (n.natAbs : ℝ) ^ 2)) := by
          dsimp only [d2]
          have hmsq : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs (m : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hnsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hq_sign : ∀ (s1 s2 : ℤ), (s1 = m.natAbs ∨ s1 = -(m.natAbs : ℤ)) →
              (s2 = n.natAbs ∨ s2 = -(n.natAbs : ℤ)) →
              (q2D x y s1 s2 = q2D x y (m.natAbs : ℤ) (n.natAbs : ℤ) ∧
               q2D x y (-s1) s2 = q2D x y (-(m.natAbs : ℤ)) (n.natAbs : ℤ)) ∨
              (q2D x y s1 s2 = q2D x y (-(m.natAbs : ℤ)) (n.natAbs : ℤ) ∧
               q2D x y (-s1) s2 = q2D x y (m.natAbs : ℤ) (n.natAbs : ℤ)) := by
            intro s1 s2 hs1 hs2
            rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
            · left; exact ⟨rfl, rfl⟩
            · right; constructor <;> (unfold q2D; push_cast; ring)
            · right; constructor <;> (unfold q2D; push_cast; ring)
            · left; constructor <;> (unfold q2D; push_cast; ring)
          rcases hq_sign m n (Int.natAbs_eq m) (Int.natAbs_eq n) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [h1, h2, Int.cast_neg, neg_sq, hmsq, hnsq]; ring)
        dsimp only [d2sym]
        linarith
  refine (hd2sym_sum.tsum_le_tsum hd2sym_le (hMaxis_sum.add hMquad_sum)).trans ?_
  rw [hMaxis_sum.tsum_add hMquad_sum, hMaxis_tsum, hMquad_tsum]
  have hQ_fac : (∑' q : Nat × Nat, Qterm q) =
      Real.exp (-P) * ∑' p : Nat × Nat,
        Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    dsimp [Qterm]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hA_fac : Real.exp (-P / y) - Real.exp (-P) =
      -(Real.exp (-P) * (1 - Real.exp (-P * (1 / y - 1)))) := by
    have : Real.exp (-P) * Real.exp (-P * (1 / y - 1)) = Real.exp (-P / y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hB_fac : Real.exp (-P * (x ^ 2 + y ^ 2) / y) - Real.exp (-P) =
      -(Real.exp (-P) * (1 - Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1)))) := by
    have : Real.exp (-P) * Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1)) =
        Real.exp (-P * (x ^ 2 + y ^ 2) / y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hQ_fac, hA_fac, hB_fac]
  have hEP : 0 < Real.exp (-P) := Real.exp_pos _
  nlinarith

/-- Exact quadrant reduction for `t ≥ 1`: to prove `ρ_s(R2D x y) ≤ ρ_s(R2D 0 1)` for `s > 0`,
    it suffices to bound the sum over `a, b ≥ 1` of `e^{-P (q(-a,b) - 1)} (1 - e^{-2 P a b x / y})²`
    by `(1 - e^{-P α}) + (1 - e^{-P β})`, where `P = π / s²`. -/
private theorem rhoPrimal_R2D_le_of_quad_bound {x y s : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hs : 0 < s)
    (hquad :
      (∑' p : Nat × Nat,
        Real.exp (-(Real.pi * (1 / s ^ 2)) *
          (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
        (1 - Real.exp (-(2 * (Real.pi * (1 / s ^ 2)) *
          ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
      (1 - Real.exp (-(Real.pi * (1 / s ^ 2)) * (1 / y - 1))) +
      (1 - Real.exp (-(Real.pi * (1 / s ^ 2)) * ((x ^ 2 + y ^ 2) / y - 1)))) :
    rhoPrimal (R2D x y) s ≤ rhoPrimal (R2D 0 1) s := by
  let e2 : ℤ × ℤ ≃ (Fin 2 → ℤ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have hsumL := rhoPrimal_summable (R2D x y) (R2D_upper x y) (R2D_pos x hy0) hs
  have hsumR := rhoPrimal_summable (R2D 0 1) (R2D_upper 0 1) (R2D_pos 0 zero_lt_one) hs
  have hL_pt : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (R2D x y) (e2 p) 0) =
      Real.exp (-(Real.pi * (1 / s ^ 2)) * q2D x y p.1 p.2) := by
    intro p; change Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (R2D x y) ![p.1, p.2] 0) = _
    rw [R2D_primalSq x hy0]; congr 1; simp [neg_mul]
  have hR_pt : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (R2D 0 1) (e2 p) 0) =
      Real.exp (-(Real.pi * (1 / s ^ 2)) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    intro p; change Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (R2D 0 1) ![p.1, p.2] 0) = _
    rw [R2D_primalSq 0 zero_lt_one]; unfold q2D; congr 1; simp [neg_mul]
  have hL' : Summable (fun p : ℤ × ℤ => Real.exp (-(Real.pi * (1 / s ^ 2)) * q2D x y p.1 p.2)) :=
    (e2.summable_iff.mpr hsumL).congr hL_pt
  have hR' : Summable (fun p : ℤ × ℤ => Real.exp (-(Real.pi * (1 / s ^ 2)) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
    (e2.summable_iff.mpr hsumR).congr hR_pt
  unfold rhoPrimal
  rw [← e2.tsum_eq, ← e2.tsum_eq, tsum_congr hL_pt, tsum_congr hR_pt]
  exact tsum_q2D_sub_le (by positivity) hx0 hy0 hy1 hxy hL' hR' hquad

/-! ## Section 5: Zero-Calculus Proof of the Quadrant Bound & Exact `d = 2` Reverse Minkowski -/

/-- Exact identities on the Gauss triangle:
    `s := (1/y - 1) + ((x² + y²)/y - 1)` satisfies:
    1. `q2D x y (-1) 1 - 1 = s + 1 - 2 * (x / y)`
    2. `1 + (x / y)² ≤ (1 + s / 2)²`
    3. `s ≤ (x / y)²`
    4. `1 - exp(-P * s) ≤ (1 - exp(-P * (1/y - 1))) + (1 - exp(-P * ((x² + y²)/y - 1)))`. -/
private theorem gauss_s_identities {P x y : ℝ} (hP : 0 < P)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2) :
    let α := 1 / y - 1
    let β := (x ^ 2 + y ^ 2) / y - 1
    let s := α + β
    let z := x / y
    q2D x y (-1) 1 - 1 = s + 1 - 2 * z ∧
    1 + z ^ 2 ≤ (1 + s / 2) ^ 2 ∧
    s ≤ z ^ 2 ∧
    0 ≤ s ∧
    1 - Real.exp (-P * s) ≤ (1 - Real.exp (-P * α)) + (1 - Real.exp (-P * β)) := by
  intro α β s z
  have hα : 0 ≤ α := by dsimp [α]; rw [sub_nonneg, one_le_div hy0]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; rw [sub_nonneg, one_le_div hy0]; linarith
  have hs0 : 0 ≤ s := add_nonneg hα hβ
  refine ⟨?_, ?_, ?_, hs0, ?_⟩
  · unfold q2D; dsimp only [s, α, β, z]; push_cast; field_simp [hy0.ne']; ring
  · have hdiff : (1 + s / 2) ^ 2 - (1 + z ^ 2) = (x ^ 2 + y ^ 2 - 1) ^ 2 / (4 * y ^ 2) := by
      dsimp only [s, α, β, z]; field_simp [hy0.ne']; ring
    have hnn : 0 ≤ (x ^ 2 + y ^ 2 - 1) ^ 2 / (4 * y ^ 2) := by positivity
    linarith
  · have hdiff : z ^ 2 - s = (1 - y) * ((x ^ 2 + y ^ 2 - 1) + (1 - y)) / y ^ 2 := by
      dsimp only [s, α, β, z]; field_simp [hy0.ne']; ring
    have hnn : 0 ≤ (1 - y) * ((x ^ 2 + y ^ 2 - 1) + (1 - y)) / y ^ 2 := by
      have : 0 ≤ 1 - y := by linarith
      have : 0 ≤ x ^ 2 + y ^ 2 - 1 := by linarith
      positivity
    linarith
  · have hmul : Real.exp (-P * s) = Real.exp (-P * α) * Real.exp (-P * β) := by
      dsimp only [s]; rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-P * α) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-P * β) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hmul]; nlinarith

/-- Split `∑' p : Nat × Nat, f p = f (0, 0) + ∑' p, (if p.1 = 0 ∧ p.2 = 0 then 0 else f p)`. -/
private theorem tsum_nat_prod_split {f : Nat × Nat → ℝ} (hf : Summable f) :
    (∑' p : Nat × Nat, f p) =
      f (0, 0) + ∑' p : Nat × Nat, if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else f p := by
  have h0 : Summable (fun p : Nat × Nat => if p = (0, 0) then f (0, 0) else 0) :=
    summable_of_ne_finset_zero (s := {(0, 0)}) (fun p hp => by simp at hp; simp [hp])
  have hrest : Summable (fun p : Nat × Nat => if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else f p) := by
    have heq : (fun p : Nat × Nat => if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else f p) =
        fun p => f p - (if p = (0, 0) then f (0, 0) else 0) := by
      ext ⟨i, j⟩
      by_cases h : i = 0 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (i, j) ≠ (0, 0) := fun heq => h (Prod.mk.inj heq)
        simp [h, hne]
    rw [heq]; exact hf.sub h0
  have hadd := h0.tsum_add hrest
  have hsum_eq : ∀ p : Nat × Nat,
      (if p = (0, 0) then f (0, 0) else 0) + (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else f p) = f p := by
    intro ⟨i, j⟩
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : (i, j) ≠ (0, 0) := fun heq => h (Prod.mk.inj heq)
      simp [h, hne]
  simp_rw [hsum_eq, tsum_ite_eq] at hadd
  exact hadd

/-- Increasing polynomial lower bound `P * (1 + P/2 + P²/6 + P³/24 + P⁴/120 + P⁵/720 + P⁶/5040) ≤ exp P`
    for `P ≥ 0`, yielding `P * exp (-P) ≤ 1 / poly(P0)` for all `P ≥ P0` without calculus. -/
private theorem mul_exp_neg_le_of_ge {P P0 : ℝ} (hP0 : 0 ≤ P0) (hP : P0 ≤ P) :
    P * Real.exp (-P) ≤
      (1 + P0 / 2 + P0 ^ 2 / 6 + P0 ^ 3 / 24 + P0 ^ 4 / 120 + P0 ^ 5 / 720 + P0 ^ 6 / 5040)⁻¹ := by
  have hPnn : 0 ≤ P := le_trans hP0 hP
  have ht := exp_ge_taylor7 hPnn
  have hpoly_le :
      1 + P0 / 2 + P0 ^ 2 / 6 + P0 ^ 3 / 24 + P0 ^ 4 / 120 + P0 ^ 5 / 720 + P0 ^ 6 / 5040 ≤
      1 + P / 2 + P ^ 2 / 6 + P ^ 3 / 24 + P ^ 4 / 120 + P ^ 5 / 720 + P ^ 6 / 5040 := by
    have h2 : P0 ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hP0 hP 2
    have h3 : P0 ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hP0 hP 3
    have h4 : P0 ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hP0 hP 4
    have h5 : P0 ^ 5 ≤ P ^ 5 := pow_le_pow_left₀ hP0 hP 5
    have h6 : P0 ^ 6 ≤ P ^ 6 := pow_le_pow_left₀ hP0 hP 6
    linarith
  have hpoly_pos : 0 < 1 + P0 / 2 + P0 ^ 2 / 6 + P0 ^ 3 / 24 + P0 ^ 4 / 120 + P0 ^ 5 / 720 + P0 ^ 6 / 5040 := by
    positivity
  have hPexp : P * (1 + P0 / 2 + P0 ^ 2 / 6 + P0 ^ 3 / 24 + P0 ^ 4 / 120 + P0 ^ 5 / 720 + P0 ^ 6 / 5040) ≤
      Real.exp P := by
    have h1 : P * (1 + P / 2 + P ^ 2 / 6 + P ^ 3 / 24 + P ^ 4 / 120 + P ^ 5 / 720 + P ^ 6 / 5040) =
        P + P ^ 2 / 2 + P ^ 3 / 6 + P ^ 4 / 24 + P ^ 5 / 120 + P ^ 6 / 720 + P ^ 7 / 5040 := by ring
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos P)]
  have hinv := (le_div_iff₀' hpoly_pos).mpr (by linarith :
    (1 + P0 / 2 + P0 ^ 2 / 6 + P0 ^ 3 / 24 + P0 ^ 4 / 120 + P0 ^ 5 / 720 + P0 ^ 6 / 5040) * P ≤ Real.exp P)
  simpa [div_eq_inv_mul] using hinv

/-- Case 1 (`0 < u = P * z ≤ 19/20`, `P ≥ 3.14`): exact quadratic comparison with zero calculus. -/
private theorem quad_bound_case1 {P x y : ℝ} (hP : 3.14 ≤ P)
    (hx0 : 0 ≤ x) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hu0 : 0 < P * (x / y)) (hu1 : P * (x / y) ≤ 19 / 20) :
    (∑' p : Nat × Nat,
      Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
      (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
    (1 - Real.exp (-P * (1 / y - 1))) + (1 - Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1))) := by
  have hPpos : 0 < P := by linarith
  set z : ℝ := x / y
  set u : ℝ := P * z
  set s : ℝ := (1 / y - 1) + ((x ^ 2 + y ^ 2) / y - 1)
  have ⟨hq11, h1z2, hs_le_z2, hs0, hgain⟩ := gauss_s_identities hPpos hy0 hy1 hxy
  have hz_pos : 0 < z := by
    have : 0 < P * z := hu0
    nlinarith
  have hz31 : z ≤ 31 / 100 := by nlinarith
  have hx31 : x ≤ 31 / 100 := by
    have : x = z * y := by dsimp [z]; field_simp [hy0.ne']
    nlinarith
  have ⟨hsum_quad, htail_quad⟩ := tail_quad_bound hP hx0 hx31 hy0 hy1 hxy
  let F : Nat × Nat → ℝ := fun p =>
    Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
    (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2
  have hF_le_quad : ∀ p : Nat × Nat,
      (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) ≤
      (2 * u) ^ 2 * (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
        else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
          (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) := by
    intro ⟨i, j⟩
    by_cases h0 : i = 0 ∧ j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, F]
      set w : ℝ := 2 * P * ((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ) * x / y
      have hw0 : 0 ≤ w := by dsimp [w]; positivity
      have h1mw : 0 ≤ 1 - Real.exp (-w) := by
        have := Real.exp_le_one_iff.mpr (by linarith : -w ≤ 0); linarith
      have h1mw_le : 1 - Real.exp (-w) ≤ w := by
        have := Real.add_one_le_exp (-w); linarith
      have hsq : (1 - Real.exp (-w)) ^ 2 ≤ w ^ 2 := by nlinarith
      have hw_eq : w ^ 2 = (2 * u) ^ 2 * (((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ)) ^ 2 := by
        dsimp [w, u, z]; field_simp [hy0.ne']
      have hE0 : 0 ≤ Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) :=
        (Real.exp_pos _).le
      calc Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) * (1 - Real.exp (-w)) ^ 2
          ≤ Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) * w ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hE0
        _ = (2 * u) ^ 2 * (Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) *
            (((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ)) ^ 2) := by rw [hw_eq]; ring
  have hsum_Ftail : Summable (fun p : Nat × Nat => if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) :=
    Summable.of_nonneg_of_le (fun p => by dsimp [F]; split_ifs <;> positivity) hF_le_quad
      (hsum_quad.mul_left ((2 * u) ^ 2))
  have hsum_F : Summable F := by
    have h0 : Summable (fun p : Nat × Nat => if p = (0, 0) then F (0, 0) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) (fun p hp => by simp at hp; simp [hp])
    refine (h0.add hsum_Ftail).congr fun ⟨i, j⟩ => ?_
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : (i, j) ≠ (0, 0) := fun heq => h (Prod.mk.inj heq)
      simp [h, hne]
  have htsum_tail :
      (∑' p : Nat × Nat, if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) ≤
      (2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)) := by
    calc (∑' p : Nat × Nat, if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p)
        ≤ ∑' p : Nat × Nat, (2 * u) ^ 2 * (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
            else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
              (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) :=
          hsum_Ftail.tsum_le_tsum hF_le_quad (hsum_quad.mul_left _)
      _ = (2 * u) ^ 2 * ∑' p : Nat × Nat, (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
            else Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
              (((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ)) ^ 2) := tsum_mul_left
      _ ≤ (2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)) :=
          mul_le_mul_of_nonneg_left htail_quad (sq_nonneg _)
  -- Rewrite F (0, 0) = exp(-P * s) * exp(-P) * (exp u - exp (-u))^2
  have hF00 : F (0, 0) = Real.exp (-P * s) * Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 := by
    dsimp only [F]
    have hcast : (-((0 + 1 : Nat) : ℤ)) = -1 ∧ ((0 + 1 : Nat) : ℤ) = 1 := ⟨rfl, rfl⟩
    rw [hcast.1, hcast.2, hq11]
    have h2u : 2 * P * ((0 + 1 : Nat) : ℝ) * ((0 + 1 : Nat) : ℝ) * x / y = 2 * u := by
      dsimp [u, z]; push_cast; ring
    rw [h2u]
    have hexp_split : Real.exp (-P * (s + 1 - 2 * z)) =
        Real.exp (-P * s) * Real.exp (-P) * (Real.exp u) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [u]; ring
    rw [hexp_split]
    have hdiff : Real.exp u * (1 - Real.exp (-(2 * u))) = Real.exp u - Real.exp (-u) := by
      have : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    calc Real.exp (-P * s) * Real.exp (-P) * Real.exp u ^ 2 * (1 - Real.exp (-(2 * u))) ^ 2
        = Real.exp (-P * s) * Real.exp (-P) * (Real.exp u * (1 - Real.exp (-(2 * u)))) ^ 2 := by ring
      _ = Real.exp (-P * s) * Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 := by rw [hdiff]
  -- Now compare F (0,0) + tail <= 1 - exp(-P*s) <= gain!
  refine le_trans ?_ hgain
  change (∑' p : Nat × Nat, F p) ≤ 1 - Real.exp (-P * s)
  rw [tsum_nat_prod_split hsum_F, hF00]
  have hsinh := exp_sub_exp_neg_le hu0.le (by linarith : u ≤ 1)
  have hsinh_nn : 0 ≤ Real.exp u - Real.exp (-u) := by
    have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh_sq : (Real.exp u - Real.exp (-u)) ^ 2 ≤
      4 * u ^ 2 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2 := by
    have hu2 : u ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := by nlinarith
    have hu4 : u ^ 4 ≤ (19 / 20 : ℝ) ^ 4 := by nlinarith
    have h1 : Real.exp u - Real.exp (-u) ≤
        2 * u * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) := by nlinarith
    nlinarith
  -- Multiply desired inequality by exp(P * s) > 0:
  -- Need: exp(-P) * (exp u - exp(-u))^2 + exp(P * s) * 17 * u^2 * exp(-2P) <= exp(P * s) - 1
  have hPs_lo : (24 / 25 : ℝ) * u ^ 2 / P ≤ P * s := by
    have hslo : (24 / 25 : ℝ) * z ^ 2 ≤ s := by
      have hsq : (1 + (12 / 25 : ℝ) * z ^ 2) ^ 2 ≤ 1 + z ^ 2 := by
        have hz2 : z ^ 2 ≤ (31 / 100 : ℝ) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hmul : (24 / 25 : ℝ) * (P * z ^ 2) ≤ P * s := by nlinarith
    have hrew : u ^ 2 / P = P * z ^ 2 := by dsimp [u]; field_simp [hPpos.ne']
    rw [mul_div_assoc, hrew]; linarith
  have hPs_hi : P * s ≤ 3 / 10 := by
    have : P * s ≤ P * z ^ 2 := by nlinarith
    have : P * z ^ 2 = u * z := by dsimp [u]; ring
    nlinarith
  have hexpPs_le : Real.exp (P * s) ≤ 7 / 5 := by
    have h1 : Real.exp (P * s) ≤ Real.exp (3 / 10) := Real.exp_le_exp.mpr hPs_hi
    have h2 : Real.exp (3 / 10) ≤ 7 / 5 := by
      have hb := Real.exp_bound (x := (3 / 10 : ℝ)) (by norm_num) (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hb
      have hhi := (abs_le.mp hb).2
      norm_num at hhi; linarith
    linarith
  have hPexp_le : P * Real.exp (-P) ≤ 100 / 692 := by
    have h1 := mul_exp_neg_le_of_ge (P := P) (P0 := (314 / 100 : ℝ)) (by norm_num) (by linarith)
    have h2 : (692 / 100 : ℝ) ≤
        1 + (314 / 100 : ℝ) / 2 + (314 / 100) ^ 2 / 6 + (314 / 100) ^ 3 / 24 +
        (314 / 100) ^ 4 / 120 + (314 / 100) ^ 5 / 720 + (314 / 100) ^ 6 / 5040 := by
      norm_num
    have h3 : (1 + (314 / 100 : ℝ) / 2 + (314 / 100) ^ 2 / 6 + (314 / 100) ^ 3 / 24 +
        (314 / 100) ^ 4 / 120 + (314 / 100) ^ 5 / 720 + (314 / 100) ^ 6 / 5040)⁻¹ ≤
        (100 / 692 : ℝ) :=
      (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hexp_le : Real.exp (-P) ≤ 1 / 22 := by
    have h1 : (22 : ℝ) ≤ Real.exp P := by
      have ht := exp_ge_taylor7 (by linarith : (0 : ℝ) ≤ P)
      have h2 : (3.14 : ℝ) ^ 2 ≤ P ^ 2 := by nlinarith
      have h3 : (3.14 : ℝ) ^ 3 ≤ P ^ 3 := by nlinarith
      have h4 : (3.14 : ℝ) ^ 4 ≤ P ^ 4 := by nlinarith
      have h5 : (3.14 : ℝ) ^ 5 ≤ P ^ 5 := by nlinarith
      have h6 : (3.14 : ℝ) ^ 6 ≤ P ^ 6 := by nlinarith
      have h7 : (3.14 : ℝ) ^ 7 ≤ P ^ 7 := by nlinarith
      linarith
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos P) (by norm_num)).mpr (by linarith)
  have hsq_exp : Real.exp (-2 * P) = Real.exp (-P) * Real.exp (-P) := by
    rw [← Real.exp_add]; congr 1; ring
  have hPexp2 : P * Real.exp (-2 * P) ≤ (100 / 692 : ℝ) * (1 / 22) := by
    rw [hsq_exp, ← mul_assoc]
    exact mul_le_mul hPexp_le hexp_le (Real.exp_pos _).le (by norm_num)
  have hnum_key :
      P * Real.exp (-P) * (4 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2) +
      (7 / 5 : ℝ) * 17 * (P * Real.exp (-2 * P)) ≤ 24 / 25 := by
    have hA : P * Real.exp (-P) * (4 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2) ≤
        (100 / 692 : ℝ) * (4 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2) := by
      have : 0 ≤ 4 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2 := by positivity
      nlinarith
    norm_num at hA hPexp2 ⊢; linarith
  have hmul_key :
      Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 +
      Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P))) ≤
      Real.exp (P * s) - 1 := by
    have hrhs : P * s ≤ Real.exp (P * s) - 1 := by linarith [Real.add_one_le_exp (P * s)]
    have h1 : P * (Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2) ≤
        u ^ 2 * (P * Real.exp (-P) * (4 * (1 + (19 / 20 : ℝ) ^ 2 / 6 + (19 / 20 : ℝ) ^ 4 / 100) ^ 2)) := by
      have : 0 ≤ P * Real.exp (-P) := by positivity
      nlinarith
    have h2 : P * (Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)))) ≤
        u ^ 2 * ((7 / 5 : ℝ) * 17 * (P * Real.exp (-2 * P))) := by
      have hrew : P * (Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)))) =
          u ^ 2 * (Real.exp (P * s) * (17 * (P * Real.exp (-2 * P)))) := by ring
      rw [hrew]
      have hinner : Real.exp (P * s) * (17 * (P * Real.exp (-2 * P))) ≤
          (7 / 5 : ℝ) * (17 * (P * Real.exp (-2 * P))) :=
        mul_le_mul_of_nonneg_right hexpPs_le (by positivity)
      calc u ^ 2 * (Real.exp (P * s) * (17 * (P * Real.exp (-2 * P))))
          ≤ u ^ 2 * ((7 / 5 : ℝ) * (17 * (P * Real.exp (-2 * P)))) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg u)
        _ = u ^ 2 * ((7 / 5 : ℝ) * 17 * (P * Real.exp (-2 * P))) := by ring
    have h3 : P * (Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 +
        Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)))) ≤ (24 / 25 : ℝ) * u ^ 2 := by
      nlinarith [sq_nonneg u]
    have h4 : (24 / 25 : ℝ) * u ^ 2 ≤ P * (Real.exp (P * s) - 1) := by
      have := (div_le_iff₀ hPpos).mp hPs_lo
      nlinarith
    nlinarith
  have hcancel : Real.exp (-P * s) * Real.exp (P * s) = 1 := by
    rw [← Real.exp_add]; simp
  have heps_pos : 0 < Real.exp (-P * s) := Real.exp_pos _
  calc Real.exp (-P * s) * Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 +
        ∑' p : Nat × Nat, (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p)
      ≤ Real.exp (-P * s) * Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 +
        (2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)) := by linarith
    _ = Real.exp (-P * s) * (Real.exp (-P) * (Real.exp u - Real.exp (-u)) ^ 2 +
        Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)))) := by
        have : Real.exp (-P * s) * Real.exp (P * s) * ((2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P))) =
            (2 * u) ^ 2 * ((17 / 4 : ℝ) * Real.exp (-2 * P)) := by rw [hcancel, one_mul]
        linarith
    _ ≤ Real.exp (-P * s) * (Real.exp (P * s) - 1) :=
        mul_le_mul_of_nonneg_left hmul_key heps_pos.le
    _ = 1 - Real.exp (-P * s) := by linarith

/-- Shared constant-tail upper bound on the quadrant sum (used by both Case 2a and Case 2b):
    `∑_{a,b ≥ 1} F(a, b) ≤ exp(-P * (s + 1 - 2z)) * (1 - exp(-2 P z))² + (23/10) * exp(-2 P)`. -/
private theorem quad_sum_le_head_plus_const_tail {P x y : ℝ} (hP : 3.14 ≤ P)
    (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2) :
    (∑' p : Nat × Nat,
      Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
      (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
    Real.exp (-P * (((1 / y - 1) + ((x ^ 2 + y ^ 2) / y - 1)) + 1 - 2 * (x / y))) *
      (1 - Real.exp (-(2 * P * (x / y)))) ^ 2 + (23 / 10 : ℝ) * Real.exp (-2 * P) := by
  have hPpos : 0 < P := by linarith
  have ⟨hsum_const, htail_const⟩ := tail_const_bound hP
  let F : Nat × Nat → ℝ := fun p =>
    Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
    (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2
  have hF_le : ∀ p : Nat × Nat,
      (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) ≤
      (if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ)
       else Real.exp (-P * (((p.1 + 1 : Nat) : ℝ) + ((p.2 + 1 : Nat) : ℝ) - 1))) := by
    intro ⟨i, j⟩
    by_cases h0 : i = 0 ∧ j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, F]
      have hab3 : 3 ≤ (i + 1) + (j + 1) := by omega
      have hqge := le_trans (quad_ge_sum_of_ge3 (by omega) (by omega) hab3)
        (q2D_neg_ge hx0 hx12 hy0 hy1 hxy (i + 1) (j + 1))
      have hexp : Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) ≤
          Real.exp (-P * (((i + 1 : Nat) : ℝ) + ((j + 1 : Nat) : ℝ) - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpos : 0 < Real.exp (-(2 * P * ((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ) * x / y)) := Real.exp_pos _
      have hle1 : Real.exp (-(2 * P * ((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ) * x / y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
      have hsq1 : (1 - Real.exp (-(2 * P * ((i + 1 : Nat) : ℝ) * ((j + 1 : Nat) : ℝ) * x / y))) ^ 2 ≤ 1 := by
        nlinarith
      have hE0 : 0 ≤ Real.exp (-P * (q2D x y (-((i + 1 : Nat) : ℤ)) ((j + 1 : Nat) : ℤ) - 1)) :=
        (Real.exp_pos _).le
      nlinarith
  have hsum_Ftail : Summable (fun p : Nat × Nat => if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) :=
    Summable.of_nonneg_of_le (fun p => by dsimp [F]; split_ifs <;> positivity) hF_le hsum_const
  have hsum_F : Summable F := by
    have h0 : Summable (fun p : Nat × Nat => if p = (0, 0) then F (0, 0) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) (fun p hp => by simp at hp; simp [hp])
    refine (h0.add hsum_Ftail).congr fun ⟨i, j⟩ => ?_
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : (i, j) ≠ (0, 0) := fun heq => h (Prod.mk.inj heq)
      simp [h, hne]
  have htsum_tail : (∑' p : Nat × Nat, if p.1 = 0 ∧ p.2 = 0 then (0 : ℝ) else F p) ≤
      (23 / 10 : ℝ) * Real.exp (-2 * P) :=
    (hsum_Ftail.tsum_le_tsum hF_le hsum_const).trans htail_const
  have ⟨hq11, _, _, _, _⟩ := gauss_s_identities hPpos hy0 hy1 hxy
  change (∑' p : Nat × Nat, F p) ≤ _
  rw [tsum_nat_prod_split hsum_F]
  have hF00 : F (0, 0) =
      Real.exp (-P * (((1 / y - 1) + ((x ^ 2 + y ^ 2) / y - 1)) + 1 - 2 * (x / y))) *
      (1 - Real.exp (-(2 * P * (x / y)))) ^ 2 := by
    dsimp only [F]
    have hcast : (-((0 + 1 : Nat) : ℤ)) = -1 ∧ ((0 + 1 : Nat) : ℤ) = 1 := ⟨rfl, rfl⟩
    rw [hcast.1, hcast.2, hq11]
    have h2 : 2 * P * ((0 + 1 : Nat) : ℝ) * ((0 + 1 : Nat) : ℝ) * x / y = 2 * P * (x / y) := by
      push_cast; ring
    rw [h2]
  rw [hF00]; linarith

/-- Case 2a (`P * z ≥ 19/20`, `z ≤ 1/4`, hence `P ≥ 19/5 = 3.8`). -/
private theorem quad_bound_case2a {P x y : ℝ}
    (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hu : 19 / 20 ≤ P * (x / y)) (hz : x / y ≤ 1 / 4) :
    (∑' p : Nat × Nat,
      Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
      (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
    (1 - Real.exp (-P * (1 / y - 1))) + (1 - Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1))) := by
  set z : ℝ := x / y
  have hz0 : 0 ≤ z := div_nonneg hx0 hy0.le
  have hP0 : 0 < P := by
    by_contra h
    push Not at h
    have : P * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hz0
    linarith
  have hP38 : (19 / 5 : ℝ) ≤ P := by nlinarith
  have hP314 : (3.14 : ℝ) ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  set s : ℝ := (1 / y - 1) + ((x ^ 2 + y ^ 2) / y - 1)
  have ⟨_, h1z2, hs_le_z2, hs0, hgain⟩ := gauss_s_identities hPpos hy0 hy1 hxy
  refine le_trans (quad_sum_le_head_plus_const_tail hP314 hx0 hx12 hy0 hy1 hxy) (le_trans ?_ hgain)
  have hfac1 : (1 - Real.exp (-(2 * P * z))) ^ 2 ≤ 1 := by
    have hpos : 0 < Real.exp (-(2 * P * z)) := Real.exp_pos _
    have hle1 : Real.exp (-(2 * P * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have h1 : Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 ≤
      Real.exp (-P * s) * Real.exp (-P / 2) := by
    have hsplit : Real.exp (-P * (s + 1 - 2 * z)) = Real.exp (-P * s) * Real.exp (-P * (1 - 2 * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-P * (1 - 2 * z)) ≤ Real.exp (-P / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hE0 : 0 ≤ Real.exp (-P * s) := (Real.exp_pos _).le
    have hE1 : 0 ≤ Real.exp (-P * (s + 1 - 2 * z)) := (Real.exp_pos _).le
    calc Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2
        ≤ Real.exp (-P * (s + 1 - 2 * z)) * 1 := mul_le_mul_of_nonneg_left hfac1 hE1
      _ = Real.exp (-P * s) * Real.exp (-P * (1 - 2 * z)) := by rw [mul_one, hsplit]
      _ ≤ Real.exp (-P * s) * Real.exp (-P / 2) := mul_le_mul_of_nonneg_left hexp_half hE0
  have hPs_lo : (24 / 25 : ℝ) * (19 / 20) ^ 2 / P ≤ P * s := by
    have hslo : (24 / 25 : ℝ) * z ^ 2 ≤ s := by
      have hsq : (1 + (12 / 25 : ℝ) * z ^ 2) ^ 2 ≤ 1 + z ^ 2 := by
        have hz2 : z ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hmul : (24 / 25 : ℝ) * (P * z) ^ 2 ≤ P * (P * s) := by
      have h1 : (24 / 25 : ℝ) * (P * z) ^ 2 = P ^ 2 * ((24 / 25 : ℝ) * z ^ 2) := by ring
      have h2 : P * (P * s) = P ^ 2 * s := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hslo (sq_nonneg P)
    rw [div_le_iff₀ hPpos]; nlinarith
  have hP_half : P * Real.exp (-P / 2) ≤ 7 / 10 := by
    have hw := mul_exp_neg_le_of_ge (P := P / 2) (P0 := 19 / 10) (by norm_num) (by linarith)
    have hpoly : (20 / 7 : ℝ) ≤
        1 + (19 / 10 : ℝ) / 2 + (19 / 10) ^ 2 / 6 + (19 / 10) ^ 3 / 24 +
        (19 / 10) ^ 4 / 120 + (19 / 10) ^ 5 / 720 + (19 / 10) ^ 6 / 5040 := by norm_num
    have hinv : (1 + (19 / 10 : ℝ) / 2 + (19 / 10) ^ 2 / 6 + (19 / 10) ^ 3 / 24 +
        (19 / 10) ^ 4 / 120 + (19 / 10) ^ 5 / 720 + (19 / 10) ^ 6 / 5040)⁻¹ ≤ 7 / 20 :=
      (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hrew : -P / 2 = -(P / 2) := by ring
    rw [hrew]; linarith
  have hP_tail : P * Real.exp (P * s) * Real.exp (-2 * P) ≤ 1 / 100 := by
    have hs16 : s ≤ 1 / 16 := by nlinarith
    have hexp_s : Real.exp (P * s) * Real.exp (-2 * P) ≤ Real.exp (-P) * Real.exp (-(15 / 16 : ℝ) * P) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hPexp : P * Real.exp (-P) ≤ 1 / 10 := by
      have h := mul_exp_neg_le_of_ge (P := P) (P0 := 19 / 5) (by norm_num) hP38
      have hpoly : (10 : ℝ) ≤
          1 + (19 / 5 : ℝ) / 2 + (19 / 5) ^ 2 / 6 + (19 / 5) ^ 3 / 24 +
          (19 / 5) ^ 4 / 120 + (19 / 5) ^ 5 / 720 + (19 / 5) ^ 6 / 5040 := by norm_num
      have hinv := (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith :
        (1 / 10 : ℝ)⁻¹ ≤ 1 + (19 / 5 : ℝ) / 2 + (19 / 5) ^ 2 / 6 + (19 / 5) ^ 3 / 24 +
          (19 / 5) ^ 4 / 120 + (19 / 5) ^ 5 / 720 + (19 / 5) ^ 6 / 5040)
      linarith
    have hexp15 : Real.exp (-(15 / 16 : ℝ) * P) ≤ 1 / 10 := by
      have ht := exp_ge_taylor5 (by linarith : (0 : ℝ) ≤ (15 / 16 : ℝ) * P)
      have hx : (57 / 16 : ℝ) ≤ (15 / 16 : ℝ) * P := by linarith
      have h2 : (57 / 16 : ℝ) ^ 2 ≤ ((15 / 16 : ℝ) * P) ^ 2 := by nlinarith
      have h3 : (57 / 16 : ℝ) ^ 3 ≤ ((15 / 16 : ℝ) * P) ^ 3 := by nlinarith
      have h4 : (57 / 16 : ℝ) ^ 4 ≤ ((15 / 16 : ℝ) * P) ^ 4 := by nlinarith
      have h5 : (57 / 16 : ℝ) ^ 5 ≤ ((15 / 16 : ℝ) * P) ^ 5 := by nlinarith
      have h10 : (10 : ℝ) ≤ Real.exp ((15 / 16 : ℝ) * P) := by linarith
      rw [show -(15 / 16 : ℝ) * P = -((15 / 16 : ℝ) * P) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    calc P * Real.exp (P * s) * Real.exp (-2 * P)
        = P * (Real.exp (P * s) * Real.exp (-2 * P)) := by ring
      _ ≤ P * (Real.exp (-P) * Real.exp (-(15 / 16 : ℝ) * P)) :=
          mul_le_mul_of_nonneg_left hexp_s hPpos.le
      _ = (P * Real.exp (-P)) * Real.exp (-(15 / 16 : ℝ) * P) := by ring
      _ ≤ (1 / 10 : ℝ) * (1 / 10) := mul_le_mul hPexp hexp15 (Real.exp_pos _).le (by norm_num)
      _ = 1 / 100 := by norm_num
  have hkey : Real.exp (-P / 2) + Real.exp (P * s) * ((23 / 10 : ℝ) * Real.exp (-2 * P)) ≤
      Real.exp (P * s) - 1 := by
    have hrhs : P * s ≤ Real.exp (P * s) - 1 := by linarith [Real.add_one_le_exp (P * s)]
    have hP_rhs : (24 / 25 : ℝ) * (19 / 20) ^ 2 ≤ P * (Real.exp (P * s) - 1) := by
      have := (div_le_iff₀ hPpos).mp hPs_lo
      nlinarith
    have hP_lhs : P * (Real.exp (-P / 2) + Real.exp (P * s) * ((23 / 10 : ℝ) * Real.exp (-2 * P))) ≤
        (7 / 10 : ℝ) + (23 / 10) * (1 / 100) := by
      have hrew : P * (Real.exp (-P / 2) + Real.exp (P * s) * ((23 / 10 : ℝ) * Real.exp (-2 * P))) =
          P * Real.exp (-P / 2) + (23 / 10 : ℝ) * (P * Real.exp (P * s) * Real.exp (-2 * P)) := by ring
      rw [hrew]; linarith
    norm_num at hP_lhs hP_rhs
    nlinarith
  have hcancel : Real.exp (-P * s) * Real.exp (P * s) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 + (23 / 10 : ℝ) * Real.exp (-2 * P)
      ≤ Real.exp (-P * s) * Real.exp (-P / 2) + (23 / 10 : ℝ) * Real.exp (-2 * P) := by linarith
    _ = Real.exp (-P * s) * (Real.exp (-P / 2) + Real.exp (P * s) * ((23 / 10 : ℝ) * Real.exp (-2 * P))) := by
        have : Real.exp (-P * s) * Real.exp (P * s) * ((23 / 10 : ℝ) * Real.exp (-2 * P)) =
            (23 / 10 : ℝ) * Real.exp (-2 * P) := by rw [hcancel, one_mul]
        linarith
    _ ≤ Real.exp (-P * s) * (Real.exp (P * s) - 1) :=
        mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le
    _ = 1 - Real.exp (-P * s) := by linarith

/-! ### Case 2b (`z ∈ [1/4, 26/45]`, `P ≥ 3.1415`): Pure-`Int` Kernel-Checked Interval Cover -/

/-- Pure-`Int` numerator of `T5(n / d) = (1 + x + x²/2 + x³/6 + x⁴/24 + x⁵/120)` over denominator `120 * d⁵`. -/
private def t5Num (n d : Int) : Int :=
  120 * d ^ 5 + 120 * n * d ^ 4 + 60 * n ^ 2 * d ^ 3 + 20 * n ^ 3 * d ^ 2 + 5 * n ^ 4 * d + n ^ 5

/-- Pure-`Int` numerator of `T7(n / d)` over denominator `5040 * d⁷`. -/
private def t7Num (n d : Int) : Int :=
  5040 * d ^ 7 + 5040 * n * d ^ 6 + 2520 * n ^ 2 * d ^ 5 + 840 * n ^ 3 * d ^ 4 +
  210 * n ^ 4 * d ^ 3 + 42 * n ^ 5 * d ^ 2 + 7 * n ^ 6 * d + n ^ 7

/-- Pure-`Int` numerator of `P4(n / d) = 1 - y + y²/2 - y³/6 - (5/96) y⁴` over denominator `96 * d⁴`. -/
private def p4Num (n d : Int) : Int :=
  96 * d ^ 4 - 96 * n * d ^ 3 + 48 * n ^ 2 * d ^ 2 - 16 * n ^ 3 * d - 5 * n ^ 4

/-- A cell `(zloN, zhiN, sloN)` uses common denominator `D = 90000` (so `1/4 = 22500/90000`, `26/45 = 52000/90000`)!
    Wait: use per-cell exact `(zloN, zloD, zhiN, zhiD, sloN, sloD)` as plain `Int`s so denominators stay tiny (`≤ 10000`)! -/
private structure Cell2b where
  zloN : Int
  zloD : Int
  zhiN : Int
  zhiD : Int
  sloN : Int
  sloD : Int

/-- Pure-`Int` checker for infinite strip `P ≥ pN / pD`:
    checks `0 ≤ zlo, 0 ≤ slo, (1 + slo/2)² ≤ 1 + zlo², 0 ≤ e1 := slo + 1 - 2*zhi`,
    and `1 / T5(Plo * e1) + (23/10) / T7(2 * Plo) ≤ 1 - 1 / T5(Plo * slo)` via exact cross-multiplication. -/
private def checkCellInfI (pN pD : Int) (c : Cell2b) : Bool :=
  let e1N : Int := c.sloN * c.zhiD + c.sloD * c.zhiD - 2 * c.zhiN * c.sloD
  let e1D : Int := c.sloD * c.zhiD
  let aN : Int := 120 * (pD * e1D) ^ 5
  let aD : Int := t5Num (pN * e1N) (pD * e1D)
  let bN : Int := 5040 * pD ^ 7
  let bD : Int := t7Num (2 * pN) pD
  let cN : Int := 120 * (pD * c.sloD) ^ 5
  let cD : Int := t5Num (pN * c.sloN) (pD * c.sloD)
  decide (0 < c.zloD) && decide (0 < c.zhiD) && decide (0 < c.sloD) &&
  decide (0 ≤ c.zloN) && decide (0 ≤ c.sloN) &&
  decide ((2 * c.sloD + c.sloN) ^ 2 * c.zloD ^ 2 ≤ 4 * c.sloD ^ 2 * (c.zloD ^ 2 + c.zloN ^ 2)) &&
  decide (0 ≤ e1N) &&
  decide (10 * aN * bD * cD + 23 * aD * bN * cD ≤ 10 * aD * bD * (cD - cN))

/-- Pure-`Int` checker for finite strip `pN / pD ≤ P ≤ qN / qD`. -/
private def checkCellFinI (pN pD qN qD : Int) (c : Cell2b) : Bool :=
  let e1N : Int := c.sloN * c.zhiD + c.sloD * c.zhiD - 2 * c.zhiN * c.sloD
  let e1D : Int := c.sloD * c.zhiD
  let aN : Int := 120 * (pD * e1D) ^ 5
  let aD : Int := t5Num (pN * e1N) (pD * e1D)
  let bN : Int := 5040 * pD ^ 7
  let bD : Int := t7Num (2 * pN) pD
  let cN : Int := 120 * (pD * c.sloD) ^ 5
  let cD : Int := t5Num (pN * c.sloN) (pD * c.sloD)
  -- y = (2 * Phi * zhi) / 8 = (qN * zhiN) / (4 * qD * zhiD)
  let yN : Int := qN * c.zhiN
  let yD : Int := 4 * qD * c.zhiD
  let pN4 : Int := p4Num yN yD
  let pD4 : Int := 96 * yD ^ 4
  -- 1 - (pN4 / pD4)^8 = (pD4^8 - pN4^8) / pD4^8
  let fN : Int := pD4 ^ 8 - pN4 ^ 8
  let fD : Int := pD4 ^ 8
  decide (0 < c.zloD) && decide (0 < c.zhiD) && decide (0 < c.sloD) &&
  decide (0 ≤ c.zloN) && decide (0 ≤ c.sloN) &&
  decide ((2 * c.sloD + c.sloN) ^ 2 * c.zloD ^ 2 ≤ 4 * c.sloD ^ 2 * (c.zloD ^ 2 + c.zloN ^ 2)) &&
  decide (0 ≤ e1N) &&
  decide (0 ≤ yN) && decide (yN ≤ yD) && decide (0 ≤ pN4) &&
  decide (10 * aN * fN ^ 2 * bD * cD + 23 * aD * fD ^ 2 * bN * cD ≤
    10 * aD * fD ^ 2 * bD * (cD - cN))

private def zGrid2b : List Cell2b :=
  [ ⟨1, 4, 29, 100, 123, 2000⟩,
    ⟨29, 100, 33, 100, 103, 1250⟩,
    ⟨33, 100, 37, 100, 53, 500⟩,
    ⟨37, 100, 41, 100, 53, 400⟩,
    ⟨41, 100, 11, 25, 323, 2000⟩,
    ⟨11, 25, 47, 100, 37, 200⟩,
    ⟨47, 100, 49, 100, 1049, 5000⟩,
    ⟨49, 100, 51, 100, 2271, 10000⟩,
    ⟨51, 100, 21, 40, 49, 200⟩,
    ⟨21, 40, 27, 50, 647, 2500⟩,
    ⟨27, 50, 11, 20, 2729, 10000⟩,
    ⟨11, 20, 14, 25, 113, 400⟩,
    ⟨14, 25, 57, 100, 1461, 5000⟩,
    ⟨57, 100, 287, 500, 151, 500⟩,
    ⟨287, 500, 26, 45, 153, 500⟩ ]

private theorem check_strip_inf : zGrid2b.all (checkCellInfI 18 5) = true := by decide
private theorem check_strip_s3  : zGrid2b.all (checkCellFinI 84 25 18 5) = true := by decide
private theorem check_strip_s2  : zGrid2b.all (checkCellFinI 161 50 84 25) = true := by decide
private theorem check_strip_s1  : zGrid2b.all (checkCellFinI 6283 2000 161 50) = true := by decide

private theorem zGrid2b_covers {z : ℝ} (hzlo : (1 / 4 : ℝ) ≤ z) (hzhi : z ≤ 26 / 45) :
    ∃ c ∈ zGrid2b, (c.zloN : ℝ) / (c.zloD : ℝ) ≤ z ∧ z ≤ (c.zhiN : ℝ) / (c.zhiD : ℝ) := by
  by_cases h1 : z ≤ 29 / 100
  · exact ⟨⟨1, 4, 29, 100, 123, 2000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h2 : z ≤ 33 / 100
  · exact ⟨⟨29, 100, 33, 100, 103, 1250⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h3 : z ≤ 37 / 100
  · exact ⟨⟨33, 100, 37, 100, 53, 500⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h4 : z ≤ 41 / 100
  · exact ⟨⟨37, 100, 41, 100, 53, 400⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h5 : z ≤ 11 / 25
  · exact ⟨⟨41, 100, 11, 25, 323, 2000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h6 : z ≤ 47 / 100
  · exact ⟨⟨11, 25, 47, 100, 37, 200⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h7 : z ≤ 49 / 100
  · exact ⟨⟨47, 100, 49, 100, 1049, 5000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h8 : z ≤ 51 / 100
  · exact ⟨⟨49, 100, 51, 100, 2271, 10000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h9 : z ≤ 21 / 40
  · exact ⟨⟨51, 100, 21, 40, 49, 200⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h10 : z ≤ 27 / 50
  · exact ⟨⟨21, 40, 27, 50, 647, 2500⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h11 : z ≤ 11 / 20
  · exact ⟨⟨27, 50, 11, 20, 2729, 10000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h12 : z ≤ 14 / 25
  · exact ⟨⟨11, 20, 14, 25, 113, 400⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h13 : z ≤ 57 / 100
  · exact ⟨⟨14, 25, 57, 100, 1461, 5000⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  by_cases h14 : z ≤ 287 / 500
  · exact ⟨⟨57, 100, 287, 500, 151, 500⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩
  · exact ⟨⟨287, 500, 26, 45, 153, 500⟩, by simp [zGrid2b], by norm_num; linarith, by norm_num; linarith⟩

private theorem t5Num_le_exp {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    0 < (t5Num n d : ℝ) ∧
    (t5Num n d : ℝ) / ((120 * d ^ 5 : Int) : ℝ) ≤ Real.exp ((n : ℝ) / (d : ℝ)) := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (t5Num n d : ℝ) := by unfold t5Num; push_cast; positivity
  refine ⟨hpos, ?_⟩
  have ht := exp_ge_taylor5 (div_nonneg hnR hdR.le)
  have heq : (t5Num n d : ℝ) / ((120 * d ^ 5 : Int) : ℝ) =
      1 + (n : ℝ) / (d : ℝ) + ((n : ℝ) / (d : ℝ)) ^ 2 / 2 + ((n : ℝ) / (d : ℝ)) ^ 3 / 6 +
      ((n : ℝ) / (d : ℝ)) ^ 4 / 24 + ((n : ℝ) / (d : ℝ)) ^ 5 / 120 := by
    unfold t5Num; push_cast; field_simp [hdR.ne']; ring
  rw [heq]; exact ht

private theorem t7Num_le_exp {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    0 < (t7Num n d : ℝ) ∧
    (t7Num n d : ℝ) / ((5040 * d ^ 7 : Int) : ℝ) ≤ Real.exp ((n : ℝ) / (d : ℝ)) := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (t7Num n d : ℝ) := by unfold t7Num; push_cast; positivity
  refine ⟨hpos, ?_⟩
  have ht := exp_ge_taylor7 (div_nonneg hnR hdR.le)
  have heq : (t7Num n d : ℝ) / ((5040 * d ^ 7 : Int) : ℝ) =
      1 + (n : ℝ) / (d : ℝ) + ((n : ℝ) / (d : ℝ)) ^ 2 / 2 + ((n : ℝ) / (d : ℝ)) ^ 3 / 6 +
      ((n : ℝ) / (d : ℝ)) ^ 4 / 24 + ((n : ℝ) / (d : ℝ)) ^ 5 / 120 +
      ((n : ℝ) / (d : ℝ)) ^ 6 / 720 + ((n : ℝ) / (d : ℝ)) ^ 7 / 5040 := by
    unfold t7Num; push_cast; field_simp [hdR.ne']; ring
  rw [heq]; exact ht

private theorem exp_neg_le_t5_inv {n d : Int} {x : ℝ} (hn : 0 ≤ n) (hd : 0 < d)
    (hx : (n : ℝ) / (d : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((120 * d ^ 5 : Int) : ℝ) / (t5Num n d : ℝ) := by
  have ⟨hpos, hle⟩ := t5Num_le_exp hn hd
  have hd5 : (0 : ℝ) < ((120 * d ^ 5 : Int) : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    push_cast; positivity
  have h1 : (t5Num n d : ℝ) / ((120 * d ^ 5 : Int) : ℝ) ≤ Real.exp x :=
    le_trans hle (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, ← inv_div]
  exact (inv_le_inv₀ (Real.exp_pos x) (div_pos hpos hd5)).mpr h1

private theorem exp_neg_le_t7_inv {n d : Int} {x : ℝ} (hn : 0 ≤ n) (hd : 0 < d)
    (hx : (n : ℝ) / (d : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((5040 * d ^ 7 : Int) : ℝ) / (t7Num n d : ℝ) := by
  have ⟨hpos, hle⟩ := t7Num_le_exp hn hd
  have hd7 : (0 : ℝ) < ((5040 * d ^ 7 : Int) : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    push_cast; positivity
  have h1 : (t7Num n d : ℝ) / ((5040 * d ^ 7 : Int) : ℝ) ≤ Real.exp x :=
    le_trans hle (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, ← inv_div]
  exact (inv_le_inv₀ (Real.exp_pos x) (div_pos hpos hd7)).mpr h1

private theorem cell_inf_sound {pN pD : Int} {c : Cell2b} {P z s : ℝ}
    (hpN : 0 < pN) (hpD : 0 < pD) (hP : (pN : ℝ) / (pD : ℝ) ≤ P)
    (hzlo : (c.zloN : ℝ) / (c.zloD : ℝ) ≤ z) (hzhi : z ≤ (c.zhiN : ℝ) / (c.zhiD : ℝ))
    (hz0 : 0 ≤ z) (h1z2 : 1 + z ^ 2 ≤ (1 + s / 2) ^ 2) (hs0 : 0 ≤ s)
    (hchk : checkCellInfI pN pD c = true) :
    Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 +
      (23 / 10 : ℝ) * Real.exp (-2 * P) ≤ 1 - Real.exp (-P * s) := by
  unfold checkCellInfI at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hzloD, hzhiD⟩, hsloD⟩, hzloN⟩, hsloN⟩, hsq⟩, he1N⟩, hineq⟩
  have hpNR : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN
  have hpDR : (0 : ℝ) < (pD : ℝ) := by exact_mod_cast hpD
  have hzloDR : (0 : ℝ) < (c.zloD : ℝ) := by exact_mod_cast hzloD
  have hzhiDR : (0 : ℝ) < (c.zhiD : ℝ) := by exact_mod_cast hzhiD
  have hsloDR : (0 : ℝ) < (c.sloD : ℝ) := by exact_mod_cast hsloD
  have hzloNR : (0 : ℝ) ≤ (c.zloN : ℝ) := by exact_mod_cast hzloN
  have hsloNR : (0 : ℝ) ≤ (c.sloN : ℝ) := by exact_mod_cast hsloN
  have hslo_le_s : (c.sloN : ℝ) / (c.sloD : ℝ) ≤ s := by
    have hsqR : (2 * (c.sloD : ℝ) + (c.sloN : ℝ)) ^ 2 * (c.zloD : ℝ) ^ 2 ≤
        4 * (c.sloD : ℝ) ^ 2 * ((c.zloD : ℝ) ^ 2 + (c.zloN : ℝ) ^ 2) := by exact_mod_cast hsq
    have h1 : (1 + ((c.sloN : ℝ) / (c.sloD : ℝ)) / 2) ^ 2 ≤ 1 + ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 := by
      have hdpos : 0 < 4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2 := by positivity
      have hL : (1 + ((c.sloN : ℝ) / (c.sloD : ℝ)) / 2) ^ 2 =
          (2 * (c.sloD : ℝ) + (c.sloN : ℝ)) ^ 2 * (c.zloD : ℝ) ^ 2 / (4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2) := by
        field_simp [hsloDR.ne', hzloDR.ne']; ring
      have hR : 1 + ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 =
          4 * (c.sloD : ℝ) ^ 2 * ((c.zloD : ℝ) ^ 2 + (c.zloN : ℝ) ^ 2) / (4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2) := by
        field_simp [hsloDR.ne', hzloDR.ne']
      rw [hL, hR]; exact div_le_div_of_nonneg_right hsqR hdpos.le
    have h2 : ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 ≤ z ^ 2 := by
      have : 0 ≤ (c.zloN : ℝ) / (c.zloD : ℝ) := div_nonneg hzloNR hzloDR.le
      nlinarith
    have h3 : 0 ≤ (c.sloN : ℝ) / (c.sloD : ℝ) := div_nonneg hsloNR hsloDR.le
    nlinarith
  set e1N : Int := c.sloN * c.zhiD + c.sloD * c.zhiD - 2 * c.zhiN * c.sloD
  set e1D : Int := c.sloD * c.zhiD
  have he1D_pos : 0 < e1D := mul_pos hsloD hzhiD
  have he1R : (e1N : ℝ) / (e1D : ℝ) = (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) := by
    dsimp [e1N, e1D]; push_cast; field_simp [hsloDR.ne', hzhiDR.ne']
  have he1_nn : (0 : ℝ) ≤ (e1N : ℝ) / (e1D : ℝ) := div_nonneg (by exact_mod_cast he1N) (by exact_mod_cast he1D_pos.le)
  have hE1 : Real.exp (-P * (s + 1 - 2 * z)) ≤
      ((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ) := by
    rw [show -P * (s + 1 - 2 * z) = -(P * (s + 1 - 2 * z)) by ring]
    refine exp_neg_le_t5_inv (mul_nonneg hpN.le he1N) (mul_pos hpD he1D_pos) ?_
    have hdiv : ((pN * e1N : Int) : ℝ) / ((pD * e1D : Int) : ℝ) =
        ((pN : ℝ) / (pD : ℝ)) * ((e1N : ℝ) / (e1D : ℝ)) := by push_cast; ring
    rw [hdiv, he1R]
    have : (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) ≤ s + 1 - 2 * z := by linarith
    have : (0 : ℝ) ≤ (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) := by linarith
    have : (0 : ℝ) ≤ (pN : ℝ) / (pD : ℝ) := div_nonneg hpNR.le hpDR.le
    nlinarith
  have hE2 : Real.exp (-2 * P) ≤ ((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ) := by
    rw [show -2 * P = -(2 * P) by ring]
    refine exp_neg_le_t7_inv (by linarith) hpD ?_
    push_cast; rw [mul_div_assoc]; linarith
  have hEs : Real.exp (-P * s) ≤ ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by
    rw [show -P * s = -(P * s) by ring]
    refine exp_neg_le_t5_inv (mul_nonneg hpN.le hsloN) (mul_pos hpD hsloD) ?_
    have hdiv : ((pN * c.sloN : Int) : ℝ) / ((pD * c.sloD : Int) : ℝ) =
        ((pN : ℝ) / (pD : ℝ)) * ((c.sloN : ℝ) / (c.sloD : ℝ)) := by push_cast; ring
    rw [hdiv]
    have : (0 : ℝ) ≤ (c.sloN : ℝ) / (c.sloD : ℝ) := div_nonneg hsloNR hsloDR.le
    have : (0 : ℝ) ≤ (pN : ℝ) / (pD : ℝ) := div_nonneg hpNR.le hpDR.le
    nlinarith
  have haD_pos : (0 : ℝ) < (t5Num (pN * e1N) (pD * e1D) : ℝ) :=
    (t5Num_le_exp (mul_nonneg hpN.le he1N) (mul_pos hpD he1D_pos)).1
  have hbD_pos : (0 : ℝ) < (t7Num (2 * pN) pD : ℝ) := (t7Num_le_exp (by linarith) hpD).1
  have hcD_pos : (0 : ℝ) < (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) :=
    (t5Num_le_exp (mul_nonneg hpN.le hsloN) (mul_pos hpD hsloD)).1
  have hrat_ineq :
      ((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ) +
      (23 / 10 : ℝ) * (((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ)) ≤
      1 - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by
    have hineqR :
        10 * ((120 * (pD * e1D) ^ 5 : Int) : ℝ) * (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) +
        23 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((5040 * pD ^ 7 : Int) : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) ≤
        10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * (t7Num (2 * pN) pD : ℝ) *
          ((t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ)) := by
      exact_mod_cast hineq
    have hden_pos : 0 < 10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * (t7Num (2 * pN) pD : ℝ) *
        (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by positivity
    rw [← sub_nonneg]
    have hrew : (1 - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ)) -
        (((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ) +
         (23 / 10 : ℝ) * (((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ))) =
        (10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * (t7Num (2 * pN) pD : ℝ) *
          ((t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ)) -
         (10 * ((120 * (pD * e1D) ^ 5 : Int) : ℝ) * (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) +
          23 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((5040 * pD ^ 7 : Int) : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ))) /
        (10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ)) := by
      field_simp [haD_pos.ne', hbD_pos.ne', hcD_pos.ne']
    rw [hrew]
    exact div_nonneg (by linarith) hden_pos.le
  have hfac1 : (1 - Real.exp (-(2 * P * z))) ^ 2 ≤ 1 := by
    have hpos : 0 < Real.exp (-(2 * P * z)) := Real.exp_pos _
    have hle1 : Real.exp (-(2 * P * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < P := lt_of_lt_of_le (div_pos hpNR hpDR) hP; nlinarith)
    nlinarith
  have hmul1 : Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 ≤
      ((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ) := by
    calc Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2
        ≤ Real.exp (-P * (s + 1 - 2 * z)) * 1 := mul_le_mul_of_nonneg_left hfac1 (Real.exp_pos _).le
      _ = Real.exp (-P * (s + 1 - 2 * z)) := mul_one _
      _ ≤ _ := hE1
  linarith

private theorem cell_fin_sound {pN pD qN qD : Int} {c : Cell2b} {P z s : ℝ}
    (hpN : 0 < pN) (hpD : 0 < pD) (hqN : 0 < qN) (hqD : 0 < qD)
    (hPlo : (pN : ℝ) / (pD : ℝ) ≤ P) (hPhi : P ≤ (qN : ℝ) / (qD : ℝ))
    (hzlo : (c.zloN : ℝ) / (c.zloD : ℝ) ≤ z) (hzhi : z ≤ (c.zhiN : ℝ) / (c.zhiD : ℝ))
    (hz0 : 0 ≤ z) (h1z2 : 1 + z ^ 2 ≤ (1 + s / 2) ^ 2) (hs0 : 0 ≤ s)
    (hchk : checkCellFinI pN pD qN qD c = true) :
    Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 +
      (23 / 10 : ℝ) * Real.exp (-2 * P) ≤ 1 - Real.exp (-P * s) := by
  unfold checkCellFinI at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzloD, hzhiD⟩, hsloD⟩, hzloN⟩, hsloN⟩, hsq⟩, he1N⟩, hyN⟩, hyLe⟩, hpN4⟩, hineq⟩
  have hpNR : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN
  have hpDR : (0 : ℝ) < (pD : ℝ) := by exact_mod_cast hpD
  have hqNR : (0 : ℝ) < (qN : ℝ) := by exact_mod_cast hqN
  have hqDR : (0 : ℝ) < (qD : ℝ) := by exact_mod_cast hqD
  have hzloDR : (0 : ℝ) < (c.zloD : ℝ) := by exact_mod_cast hzloD
  have hzhiDR : (0 : ℝ) < (c.zhiD : ℝ) := by exact_mod_cast hzhiD
  have hsloDR : (0 : ℝ) < (c.sloD : ℝ) := by exact_mod_cast hsloD
  have hzloNR : (0 : ℝ) ≤ (c.zloN : ℝ) := by exact_mod_cast hzloN
  have hsloNR : (0 : ℝ) ≤ (c.sloN : ℝ) := by exact_mod_cast hsloN
  have hslo_le_s : (c.sloN : ℝ) / (c.sloD : ℝ) ≤ s := by
    have hsqR : (2 * (c.sloD : ℝ) + (c.sloN : ℝ)) ^ 2 * (c.zloD : ℝ) ^ 2 ≤
        4 * (c.sloD : ℝ) ^ 2 * ((c.zloD : ℝ) ^ 2 + (c.zloN : ℝ) ^ 2) := by exact_mod_cast hsq
    have h1 : (1 + ((c.sloN : ℝ) / (c.sloD : ℝ)) / 2) ^ 2 ≤ 1 + ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 := by
      have hdpos : 0 < 4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2 := by positivity
      have hL : (1 + ((c.sloN : ℝ) / (c.sloD : ℝ)) / 2) ^ 2 =
          (2 * (c.sloD : ℝ) + (c.sloN : ℝ)) ^ 2 * (c.zloD : ℝ) ^ 2 / (4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2) := by
        field_simp [hsloDR.ne', hzloDR.ne']; ring
      have hR : 1 + ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 =
          4 * (c.sloD : ℝ) ^ 2 * ((c.zloD : ℝ) ^ 2 + (c.zloN : ℝ) ^ 2) / (4 * (c.sloD : ℝ) ^ 2 * (c.zloD : ℝ) ^ 2) := by
        field_simp [hsloDR.ne', hzloDR.ne']
      rw [hL, hR]; exact div_le_div_of_nonneg_right hsqR hdpos.le
    have h2 : ((c.zloN : ℝ) / (c.zloD : ℝ)) ^ 2 ≤ z ^ 2 := by
      have : 0 ≤ (c.zloN : ℝ) / (c.zloD : ℝ) := div_nonneg hzloNR hzloDR.le
      nlinarith
    have h3 : 0 ≤ (c.sloN : ℝ) / (c.sloD : ℝ) := div_nonneg hsloNR hsloDR.le
    nlinarith
  set e1N : Int := c.sloN * c.zhiD + c.sloD * c.zhiD - 2 * c.zhiN * c.sloD
  set e1D : Int := c.sloD * c.zhiD
  have he1D_pos : 0 < e1D := mul_pos hsloD hzhiD
  have he1R : (e1N : ℝ) / (e1D : ℝ) = (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) := by
    dsimp [e1N, e1D]; push_cast; field_simp [hsloDR.ne', hzhiDR.ne']
  have he1_nn : (0 : ℝ) ≤ (e1N : ℝ) / (e1D : ℝ) := div_nonneg (by exact_mod_cast he1N) (by exact_mod_cast he1D_pos.le)
  have hE1 : Real.exp (-P * (s + 1 - 2 * z)) ≤
      ((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ) := by
    rw [show -P * (s + 1 - 2 * z) = -(P * (s + 1 - 2 * z)) by ring]
    refine exp_neg_le_t5_inv (mul_nonneg hpN.le he1N) (mul_pos hpD he1D_pos) ?_
    have hdiv : ((pN * e1N : Int) : ℝ) / ((pD * e1D : Int) : ℝ) =
        ((pN : ℝ) / (pD : ℝ)) * ((e1N : ℝ) / (e1D : ℝ)) := by push_cast; ring
    rw [hdiv, he1R]
    have : (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) ≤ s + 1 - 2 * z := by linarith
    have : (0 : ℝ) ≤ (c.sloN : ℝ) / (c.sloD : ℝ) + 1 - 2 * ((c.zhiN : ℝ) / (c.zhiD : ℝ)) := by linarith
    have : (0 : ℝ) ≤ (pN : ℝ) / (pD : ℝ) := div_nonneg hpNR.le hpDR.le
    nlinarith
  have hE2 : Real.exp (-2 * P) ≤ ((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ) := by
    rw [show -2 * P = -(2 * P) by ring]
    refine exp_neg_le_t7_inv (by linarith) hpD ?_
    push_cast; rw [mul_div_assoc]; linarith
  have hEs : Real.exp (-P * s) ≤ ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by
    rw [show -P * s = -(P * s) by ring]
    refine exp_neg_le_t5_inv (mul_nonneg hpN.le hsloN) (mul_pos hpD hsloD) ?_
    have hdiv : ((pN * c.sloN : Int) : ℝ) / ((pD * c.sloD : Int) : ℝ) =
        ((pN : ℝ) / (pD : ℝ)) * ((c.sloN : ℝ) / (c.sloD : ℝ)) := by push_cast; ring
    rw [hdiv]
    have : (0 : ℝ) ≤ (c.sloN : ℝ) / (c.sloD : ℝ) := div_nonneg hsloNR hsloDR.le
    have : (0 : ℝ) ≤ (pN : ℝ) / (pD : ℝ) := div_nonneg hpNR.le hpDR.le
    nlinarith
  set yN : Int := qN * c.zhiN
  set yD : Int := 4 * qD * c.zhiD
  have hyD_pos : 0 < yD := by dsimp [yD]; positivity
  have hyDR : (0 : ℝ) < (yD : ℝ) := by exact_mod_cast hyD_pos
  have hpD4_pos : (0 : ℝ) < ((96 * yD ^ 4 : Int) : ℝ) := by push_cast; positivity
  set pN4 : Int := p4Num yN yD
  set pD4 : Int := 96 * yD ^ 4
  have hfac : (1 - Real.exp (-(2 * P * z))) ^ 2 ≤
      (((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) / ((pD4 ^ 8 : Int) : ℝ)) ^ 2 := by
    set w : ℝ := 2 * ((qN : ℝ) / (qD : ℝ)) * ((c.zhiN : ℝ) / (c.zhiD : ℝ))
    have hw_div8 : w / 8 = (yN : ℝ) / (yD : ℝ) := by
      dsimp [w, yN, yD]; push_cast; field_simp [hqDR.ne', hzhiDR.ne']; ring
    have hw0 : 0 ≤ w := by
      have : (0 : ℝ) ≤ (yN : ℝ) / (yD : ℝ) := div_nonneg (by exact_mod_cast hyN) hyDR.le
      linarith
    have hw8 : w ≤ 8 := by
      have : (yN : ℝ) / (yD : ℝ) ≤ 1 := (div_le_one hyDR).mpr (by exact_mod_cast hyLe)
      linarith
    have hp4_eq : 1 - w / 8 + (w / 8) ^ 2 / 2 - (w / 8) ^ 3 / 6 - 5 / 96 * (w / 8) ^ 4 =
        (pN4 : ℝ) / (pD4 : ℝ) := by
      rw [hw_div8]; dsimp [pN4, pD4]; unfold p4Num; push_cast; field_simp [hyDR.ne']; ring
    have hpoly8 := exp_neg_ge_poly8 hw0 hw8
    rw [hp4_eq] at hpoly8
    have hle_exp : ((pN4 : ℝ) / (pD4 : ℝ)) ^ 8 ≤ Real.exp (-(2 * P * z)) := by
      refine le_trans hpoly8 (Real.exp_le_exp.mpr ?_)
      have hPpos : 0 < P := lt_of_lt_of_le (div_pos hpNR hpDR) hPlo
      dsimp [w]; nlinarith
    have hrew : ((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) / ((pD4 ^ 8 : Int) : ℝ) =
        1 - ((pN4 : ℝ) / (pD4 : ℝ)) ^ 8 := by
      push_cast; field_simp [hpD4_pos.ne']
    rw [hrew]
    have h1m_nn : 0 ≤ 1 - Real.exp (-(2 * P * z)) := by
      have hPpos : 0 < P := lt_of_lt_of_le (div_pos hpNR hpDR) hPlo
      have := Real.exp_le_one_iff.mpr (by nlinarith : -(2 * P * z) ≤ 0); linarith
    nlinarith
  have haD_pos : (0 : ℝ) < (t5Num (pN * e1N) (pD * e1D) : ℝ) :=
    (t5Num_le_exp (mul_nonneg hpN.le he1N) (mul_pos hpD he1D_pos)).1
  have hbD_pos : (0 : ℝ) < (t7Num (2 * pN) pD : ℝ) := (t7Num_le_exp (by linarith) hpD).1
  have hcD_pos : (0 : ℝ) < (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) :=
    (t5Num_le_exp (mul_nonneg hpN.le hsloN) (mul_pos hpD hsloD)).1
  have hfD_pos : (0 : ℝ) < ((pD4 ^ 8 : Int) : ℝ) := by push_cast; positivity
  have hrat_ineq :
      (((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ)) *
        (((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) / ((pD4 ^ 8 : Int) : ℝ)) ^ 2 +
      (23 / 10 : ℝ) * (((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ)) ≤
      1 - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by
    have hineqR :
        10 * ((120 * (pD * e1D) ^ 5 : Int) : ℝ) * ((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) ^ 2 *
          (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) +
        23 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 *
          ((5040 * pD ^ 7 : Int) : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) ≤
        10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 * (t7Num (2 * pN) pD : ℝ) *
          ((t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ)) := by
      exact_mod_cast hineq
    have hden_pos : 0 < 10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 *
        (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) := by positivity
    rw [← sub_nonneg]
    have hrew : (1 - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ) / (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ)) -
        ((((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ)) *
          (((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) / ((pD4 ^ 8 : Int) : ℝ)) ^ 2 +
         (23 / 10 : ℝ) * (((5040 * pD ^ 7 : Int) : ℝ) / (t7Num (2 * pN) pD : ℝ))) =
        (10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 * (t7Num (2 * pN) pD : ℝ) *
          ((t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) - ((120 * (pD * c.sloD) ^ 5 : Int) : ℝ)) -
         (10 * ((120 * (pD * e1D) ^ 5 : Int) : ℝ) * ((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) ^ 2 *
            (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ) +
          23 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 *
            ((5040 * pD ^ 7 : Int) : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ))) /
        (10 * (t5Num (pN * e1N) (pD * e1D) : ℝ) * ((pD4 ^ 8 : Int) : ℝ) ^ 2 *
          (t7Num (2 * pN) pD : ℝ) * (t5Num (pN * c.sloN) (pD * c.sloD) : ℝ)) := by
      field_simp [haD_pos.ne', hbD_pos.ne', hcD_pos.ne', hfD_pos.ne']
    rw [hrew]
    exact div_nonneg (by linarith) hden_pos.le
  have hmul1 : Real.exp (-P * (s + 1 - 2 * z)) * (1 - Real.exp (-(2 * P * z))) ^ 2 ≤
      (((120 * (pD * e1D) ^ 5 : Int) : ℝ) / (t5Num (pN * e1N) (pD * e1D) : ℝ)) *
      (((pD4 ^ 8 - pN4 ^ 8 : Int) : ℝ) / ((pD4 ^ 8 : Int) : ℝ)) ^ 2 :=
    mul_le_mul hE1 hfac (sq_nonneg _) (by
      have : (0 : ℝ) ≤ ((120 * (pD * e1D) ^ 5 : Int) : ℝ) := by
        have : (0 : ℝ) < (e1D : ℝ) := by exact_mod_cast he1D_pos
        push_cast; positivity
      exact div_nonneg this haD_pos.le)
  linarith

/-- Case 2b (`z ∈ [1/4, 26/45]`, `P ≥ 3.1415`). -/
private theorem quad_bound_case2b {P x y : ℝ} (hP : (31415 / 10000 : ℝ) ≤ P)
    (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hzlo : (1 / 4 : ℝ) ≤ x / y) :
    (∑' p : Nat × Nat,
      Real.exp (-P * (q2D x y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
      (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * x / y))) ^ 2) ≤
    (1 - Real.exp (-P * (1 / y - 1))) + (1 - Real.exp (-P * ((x ^ 2 + y ^ 2) / y - 1))) := by
  have hP314 : (3.14 : ℝ) ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  set z : ℝ := x / y
  set s : ℝ := (1 / y - 1) + ((x ^ 2 + y ^ 2) / y - 1)
  have hz0 : 0 ≤ z := div_nonneg hx0 hy0.le
  have hzhi : z ≤ 26 / 45 := by
    have hy2 : (3 / 4 : ℝ) ≤ y ^ 2 := by nlinarith
    have hz2 : z ^ 2 ≤ 1 / 3 := by
      dsimp [z]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hy0)]; nlinarith
    have : (1 / 3 : ℝ) ≤ (26 / 45 : ℝ) ^ 2 := by norm_num
    nlinarith
  have ⟨_, h1z2, _, hs0, hgain⟩ := gauss_s_identities hPpos hy0 hy1 hxy
  refine le_trans (quad_sum_le_head_plus_const_tail hP314 hx0 hx12 hy0 hy1 hxy) (le_trans ?_ hgain)
  obtain ⟨c, hc_mem, hczlo, hczhi⟩ := zGrid2b_covers hzlo hzhi
  by_cases hP36 : (18 / 5 : ℝ) ≤ P
  · have hchk := List.all_eq_true.mp check_strip_inf c hc_mem
    exact cell_inf_sound (by decide) (by decide) (by norm_num; linarith) hczlo hczhi hz0 h1z2 hs0 hchk
  · by_cases hP336 : (84 / 25 : ℝ) ≤ P
    · have hchk := List.all_eq_true.mp check_strip_s3 c hc_mem
      exact cell_fin_sound (by decide) (by decide) (by decide) (by decide)
        (by norm_num; linarith) (by norm_num; linarith) hczlo hczhi hz0 h1z2 hs0 hchk
    · by_cases hP322 : (161 / 50 : ℝ) ≤ P
      · have hchk := List.all_eq_true.mp check_strip_s2 c hc_mem
        exact cell_fin_sound (by decide) (by decide) (by decide) (by decide)
          (by norm_num; linarith) (by norm_num; linarith) hczlo hczhi hz0 h1z2 hs0 hchk
      · have hchk := List.all_eq_true.mp check_strip_s1 c hc_mem
        exact cell_fin_sound (by decide) (by decide) (by decide) (by decide)
          (by norm_num; linarith) (by norm_num; linarith) hczlo hczhi hz0 h1z2 hs0 hchk

/-- Complete exact `d = 2` Reverse Minkowski inequality on the canonical Gauss fundamental domain
    for ALL `s > 0` (using exact 2D self-duality `s ↔ 1/s`). -/
theorem exact_rm_d2_canonical {x y s : ℝ}
    (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) (hxy : 1 ≤ x ^ 2 + y ^ 2)
    (hs : 0 < s) :
    rhoPrimal (R2D x y) s ≤ rhoPrimal (R2D 0 1) s := by
  have hle1 : ∀ {t : ℝ}, 0 < t → t ≤ 1 → rhoPrimal (R2D x y) t ≤ rhoPrimal (R2D 0 1) t := by
    intro t ht0 ht1
    apply rhoPrimal_R2D_le_of_quad_bound hx0 hy0 hy1 hxy ht0
    set P : ℝ := Real.pi * (1 / t ^ 2)
    have hPpi : Real.pi ≤ P := by
      dsimp [P]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have h1 : 1 ≤ 1 / t ^ 2 := (one_le_div (sq_pos_of_pos ht0)).mpr ht2
      nlinarith [Real.pi_pos]
    have hP31415 : (31415 / 10000 : ℝ) ≤ P := by linarith [Real.pi_gt_d4]
    have hP314 : (3.14 : ℝ) ≤ P := by linarith
    by_cases hx_zero : x = 0
    · subst hx_zero
      have htsum0 : (∑' p : Nat × Nat,
          Real.exp (-P * (q2D 0 y (-((p.1 + 1 : Nat) : ℤ)) ((p.2 + 1 : Nat) : ℤ) - 1)) *
          (1 - Real.exp (-(2 * P * ((p.1 + 1 : Nat) : ℝ) * ((p.2 + 1 : Nat) : ℝ) * 0 / y))) ^ 2) = 0 := by
        simp
      rw [htsum0]
      have h1 : Real.exp (-P * (1 / y - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 1 / y - 1 := by rw [sub_nonneg, one_le_div hy0]; linarith
          nlinarith)
      have h2 : Real.exp (-P * ((0 ^ 2 + y ^ 2) / y - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (0 ^ 2 + y ^ 2) / y - 1 := by rw [sub_nonneg, one_le_div hy0]; linarith
          nlinarith)
      linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
      have hu0 : 0 < P * (x / y) := by positivity
      by_cases hu1 : P * (x / y) ≤ 19 / 20
      · exact quad_bound_case1 hP314 hx0 hy0 hy1 hxy hu0 hu1
      · by_cases hz : x / y ≤ 1 / 4
        · exact quad_bound_case2a hx0 hx12 hy0 hy1 hxy (by linarith) hz
        · exact quad_bound_case2b hP31415 hx0 hx12 hy0 hy1 hxy (by linarith)
  by_cases hs1 : s ≤ 1
  · exact hle1 hs hs1
  · rw [rhoPrimal_R2D_self_dual x hy0 hs, rhoPrimal_R2D_self_dual 0 zero_lt_one hs]
    have hinv_pos : 0 < 1 / s := one_div_pos.mpr hs
    have hinv_le1 : 1 / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (hle1 hinv_pos hinv_le1) (sq_nonneg s)

/-- **Exact 2D Reverse Minkowski Theorem (Zero Gap, All `s > 0`):**
    For EVERY 2-dimensional unit-covolume upper-triangular lattice `R` with `λ₁(R) ≥ 1`
    and EVERY Gaussian parameter `s > 0`,
    `ρ_s(L(R)) ≤ ρ_s(ℤ²)`. -/
theorem exact_rm_d2 (R : Fin 2 → Fin 2 → ℝ)
    (hUp : ∀ i j : Fin 2, j < i → R i j = 0)
    (hPos : ∀ i : Fin 2, 0 < R i i)
    (hDet : R 0 0 * R 1 1 = 1)
    (hShort : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    {s : ℝ} (hs : 0 < s) :
    rhoPrimal R s ≤ rhoPrimal (idMat 2) s := by
  have hDet' : upperDet R = 1 := by unfold upperDet; simp [Fin.prod_univ_two, hDet]
  obtain ⟨x, y, hx0, hx12, hy0, hy1, hxy, heq⟩ := gauss_reduction_d2 R hUp hPos hDet' hShort
  rw [heq s hs, ← R2D_zero_one_eq_idMat]
  exact exact_rm_d2_canonical hx0 hx12 hy0 hy1 hxy hs

end ReverseMinkowski.ExactD2
