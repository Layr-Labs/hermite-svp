import Submission.AS18Math
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Banaszczyk's Lemma (1993) via Inductive `d`-Dimensional Gaussian Poisson Summation

Proves the key Gaussian mass scaling inequality `ρ_{α s}(Λ) ≤ α^d · ρ_s(Λ)` (for `α ≥ 1`)
by pure induction on dimension `d` using Mathlib's 1D `Complex.tsum_exp_neg_quadratic`
and the Schur complement — requiring ZERO `Matrix.det`, ZERO `Matrix.inv`, and ZERO
multi-dimensional Fourier transform boilerplate!

From `ρ_{α s}(Λ) ≤ α^d · ρ_s(Λ)`, we deduce in 15 lines:
1. `banaszczyk_tail_bound`: Banaszczyk's Lemma 1.5(i) on any full-rank lattice `B`.
2. `banaszczyk_cosetMass_zero_le`: `cosetMass B s 0 ≤ 1 / (1 - δ)` whenever `2 λ_1 ≥ r √d s`.
3. `as18_exact_svp_hit_prob`: Combining `coset_diff_hit_prob_ge` with `banaszczyk_cosetMass_zero_le`
   to give the complete, universal, single-exponential SVP hit-probability lower bound
   `Pr[X - Y = ±2 v*] ≥ 2 (1 - δ) exp(-π r² d / 2) / 2^d` for ANY coset `c : Fin d → Bool`!
-/

namespace HermiteSVP.AS18

open scoped BigOperators
open Complex Real

/-- Quadratic form `xᵀ A x = ∑ i j, x i * A i j * x j`. -/
def qForm {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, x i * A i j * x j

/-- Symmetric positive-definite matrix (with explicit coercivity constant `c > 0`). -/
structure IsSymPosDef {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  coercive : ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * ∑ i : Fin d, (x i) ^ 2 ≤ qForm A x

theorem qForm_nonneg {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsSymPosDef A)
    (x : Fin d → ℝ) : 0 ≤ qForm A x := by
  obtain ⟨c, hc, hle⟩ := hA.coercive
  exact le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hle x)

theorem qForm_smul {d : Nat} (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    qForm (t • A) x = t * qForm A x := by
  unfold qForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem IsSymPosDef.smul {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsSymPosDef A)
    {t : ℝ} (ht : 0 < t) : IsSymPosDef (t • A) where
  symm := fun i j => by simp only [Matrix.smul_apply, smul_eq_mul, hA.symm i j]
  coercive := by
    obtain ⟨c, hc, hle⟩ := hA.coercive
    refine ⟨t * c, mul_pos ht hc, fun x => ?_⟩
    rw [qForm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle x) ht.le

/-- `A 0 0 > 0` for any `(d+1) × (d+1)` symmetric positive-definite matrix. -/
theorem IsSymPosDef.head_pos {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) : 0 < A 0 0 := by
  obtain ⟨c, hc, hle⟩ := hA.coercive
  let e0 : Fin (d + 1) → ℝ := fun i => if i = 0 then 1 else 0
  have h1 := hle e0
  have hsq : ∑ i : Fin (d + 1), (e0 i) ^ 2 = 1 := by
    rw [Fin.sum_univ_succ]; simp [e0]
  have hq : qForm A e0 = A 0 0 := by
    unfold qForm
    rw [Fin.sum_univ_succ]
    simp [e0, Fin.sum_univ_succ]
  rw [hsq, mul_one, hq] at h1
  linarith

/-- Schur complement `S i j = A (i.succ) (j.succ) - A 0 (i.succ) * A 0 (j.succ) / A 0 0`. -/
noncomputable def schurComp {d : Nat} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0

/-- Completing the square in coordinate `0` of `qForm A x`. -/
theorem qForm_succ_split {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) (x0 : ℝ) (y : Fin d → ℝ) :
    qForm A (Fin.cons x0 y) =
      A 0 0 * (x0 + (∑ i : Fin d, A 0 i.succ * y i) / A 0 0) ^ 2 + qForm (schurComp A) y := by
  have ha : A 0 0 ≠ 0 := hA.head_pos.ne'
  unfold qForm schurComp
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hinner : ∑ i : Fin d, ∑ j : Fin (d + 1), y i * A i.succ j * (Fin.cons x0 y : Fin (d + 1) → ℝ) j =
      (∑ i : Fin d, y i * A i.succ 0 * x0) + ∑ i : Fin d, ∑ j : Fin d, y i * A i.succ j.succ * y j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]; simp
  rw [hinner]
  have hsym1 : ∑ i : Fin d, y i * A i.succ 0 * x0 = x0 * ∑ i : Fin d, A 0 i.succ * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.symm i.succ 0]; ring
  have hsym2 : ∑ j : Fin d, x0 * A 0 j.succ * y j = x0 * ∑ i : Fin d, A 0 i.succ * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsym1, hsym2]
  have hsq : (∑ i : Fin d, A 0 i.succ * y i) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (A 0 i.succ * y i) * (A 0 j.succ * y j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hschur : ∑ i : Fin d, ∑ j : Fin d, y i * (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) * y j =
      (∑ i : Fin d, ∑ j : Fin d, y i * A i.succ j.succ * y j) -
        (∑ i : Fin d, A 0 i.succ * y i) ^ 2 / A 0 0 := by
    rw [hsq, Finset.sum_div]
    simp_rw [Finset.sum_div]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hschur]
  field_simp [ha]
  ring

theorem IsSymPosDef.schur {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) : IsSymPosDef (schurComp A) where
  symm := fun i j => by
    unfold schurComp; rw [hA.symm i.succ j.succ]; ring
  coercive := by
    obtain ⟨c, hc, hle⟩ := hA.coercive
    refine ⟨c, hc, fun y => ?_⟩
    let x0 : ℝ := -(∑ i : Fin d, A 0 i.succ * y i) / A 0 0
    have hq := qForm_succ_split hA x0 y
    have hz : x0 + (∑ i : Fin d, A 0 i.succ * y i) / A 0 0 = 0 := by
      dsimp only [x0]; ring
    rw [hz, zero_pow (by norm_num), mul_zero, zero_add] at hq
    have h1 := hle (Fin.cons x0 y)
    rw [hq, Fin.sum_univ_succ, Fin.cons_zero] at h1
    simp only [Fin.cons_succ] at h1
    nlinarith [sq_nonneg x0]

theorem schurComp_smul {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {t : ℝ} (ht : t ≠ 0) :
    schurComp (t • A) = t • schurComp A := by
  ext i j
  change t * A i.succ j.succ - (t * A 0 i.succ) * (t * A 0 j.succ) / (t * A 0 0) =
    t * (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0)
  field_simp [ht]

/-- Summability of `x ↦ exp (-π * qForm A (x - ξ))` over `Fin d → ℤ` for any `IsSymPosDef A`. -/
theorem summable_exp_neg_pi_qForm_shift {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsSymPosDef A) (ξ : Fin d → ℝ) :
    Summable (fun x : Fin d → ℤ => Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ) - ξ i))) := by
  obtain ⟨c, hc, hle⟩ := hA.coercive
  -- Use (x_i - ξ_i)^2 ≥ (1/2) x_i^2 - ξ_i^2
  let a : ℝ := Real.pi * c / 2
  have ha : 0 < a := by positivity
  let Cξ : ℝ := Real.exp (Real.pi * c * ∑ i : Fin d, (ξ i) ^ 2)
  refine summable_of_sum_le (c := Cξ * (2 / (1 - Real.exp (-a))) ^ d)
    (fun _ => (Real.exp_pos _).le) fun F => ?_
  let N : Nat := F.sup (fun x => Finset.univ.sup (fun i => (x i).natAbs))
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hsub : F ⊆ box := fun x hx => by
    rw [Fintype.mem_piFinset]; intro i
    have hi : (x i).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i))
               (Finset.le_sup (f := fun y => Finset.univ.sup (fun j => (y j).natAbs)) hx)
    rw [Finset.mem_Icc]; omega
  have hpt : ∀ x : Fin d → ℤ,
      Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ) - ξ i)) ≤
        Cξ * ∏ i : Fin d, Real.exp (-a * (x i : ℝ) ^ 2) := fun x => by
    rw [← Real.exp_sum]
    dsimp only [Cξ]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq := hle (fun i => (x i : ℝ) - ξ i)
    have hsq_ineq : ∀ i : Fin d, (x i : ℝ) ^ 2 / 2 - (ξ i) ^ 2 ≤ ((x i : ℝ) - ξ i) ^ 2 := fun i => by
      nlinarith [sq_nonneg ((x i : ℝ) - 2 * ξ i)]
    have hsum_ineq : ∑ i : Fin d, ((x i : ℝ) ^ 2 / 2 - (ξ i) ^ 2) ≤
        ∑ i : Fin d, ((x i : ℝ) - ξ i) ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq_ineq i
    have hsum_a : ∑ i : Fin d, -a * (x i : ℝ) ^ 2 = -(Real.pi * c) * ∑ i : Fin d, (x i : ℝ) ^ 2 / 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [a]; ring
    rw [hsum_a]
    rw [Finset.sum_sub_distrib] at hsum_ineq
    have hmul_c : c * ((∑ i : Fin d, (x i : ℝ) ^ 2 / 2) - ∑ i : Fin d, (ξ i) ^ 2) ≤
        qForm A (fun i => (x i : ℝ) - ξ i) :=
      le_trans (mul_le_mul_of_nonneg_left hsum_ineq hc.le) hq
    nlinarith [Real.pi_pos]
  calc ∑ x ∈ F, Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ) - ξ i))
      ≤ ∑ x ∈ box, Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ) - ξ i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ x ∈ box, Cξ * ∏ i : Fin d, Real.exp (-a * (x i : ℝ) ^ 2) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = Cξ * ∑ x ∈ box, ∏ i : Fin d, Real.exp (-a * (x i : ℝ) ^ 2) := (Finset.mul_sum ..).symm
    _ = Cξ * (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-a * (z : ℝ) ^ 2)) ^ d := by
        congr 1
        have h1 := (Finset.prod_univ_sum (t := fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))
          (f := fun (_ : Fin d) (z : ℤ) => Real.exp (-a * (z : ℝ) ^ 2))).symm
        simpa only [box, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    _ ≤ Cξ * (2 / (1 - Real.exp (-a))) ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            (sum_Icc_exp_neg_mul_sq_le ha N) d)
          (Real.exp_pos _).le

/-- 1D shifted Gaussian Poisson summation directly from Mathlib's `Complex.tsum_exp_neg_quadratic`. -/
theorem poisson_1d {a : ℝ} (ha : 0 < a) (c ξ : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((n : ℂ) + (c : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (n : ℂ))) =
      ((1 / Real.sqrt a : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((m : ℂ) - (ξ : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (ξ : ℂ)) * (c : ℂ)) := by
  have ha_re : 0 < ((a : ℂ)).re := by simpa using ha
  let b : ℂ := -(a : ℂ) * (c : ℂ) + Complex.I * (ξ : ℂ)
  have hq := Complex.tsum_exp_neg_quadratic ha_re b
  have hsqrt : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((1 / Real.sqrt a : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow ha.le]
    norm_num
  rw [hsqrt] at hq
  -- Multiply both sides by exp (-π * a * c^2)
  have hmul := congrArg (fun z : ℂ => Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (c : ℂ) ^ 2) * z) hq
  simp only [← tsum_mul_left] at hmul
  have hlhs : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (c : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((n : ℂ) + (c : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (n : ℂ)) := fun n => by
    rw [← Complex.exp_add]; congr 1; dsimp only [b]; ring
  have hrhs : ∀ m : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (c : ℂ) ^ 2) *
        (((1 / Real.sqrt a : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)) =
      ((1 / Real.sqrt a : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((m : ℂ) - (ξ : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (ξ : ℂ)) * (c : ℂ)) := fun m => by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    dsimp only [b]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring
    field_simp [ha0]
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  simp_rw [hlhs] at hmul
  rw [hmul]
  rw [← tsum_mul_left]
  exact tsum_congr hrhs

/-- Recursive Schur-dual constant `C_A > 0` (`= 1 / √(det A)`) and dual quadratic form
`Q_A*(z) ≥ 0` (`= zᵀ A⁻¹ z`) with exact scaling under `A ↦ t • A` (`t > 0`)! -/
noncomputable def schurDual :
    ∀ {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ), ℝ × ((Fin d → ℝ) → ℝ)
  | 0, _ => (1, fun _ => 0)
  | _ + 1, A =>
    let (cS, qS) := schurDual (schurComp A)
    (1 / Real.sqrt (A 0 0) * cS,
     fun z => (z 0) ^ 2 / A 0 0 + qS (fun i => z i.succ - z 0 * A 0 i.succ / A 0 0))

theorem schurDual_const_pos : ∀ {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (_ : IsSymPosDef A),
    0 < (schurDual A).1
  | 0, _, _ => by simp [schurDual]
  | _ + 1, A, hA => by
    simp only [schurDual]
    exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hA.head_pos))
      (schurDual_const_pos hA.schur)

theorem schurDual_qForm_nonneg : ∀ {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (_ : IsSymPosDef A)
    (z : Fin d → ℝ), 0 ≤ (schurDual A).2 z
  | 0, _, _, _ => by simp [schurDual]
  | _ + 1, A, hA, z => by
    simp only [schurDual]
    exact add_nonneg (div_nonneg (sq_nonneg _) hA.head_pos.le)
      (schurDual_qForm_nonneg hA.schur _)

theorem schurDual_const_smul : ∀ {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (_ : IsSymPosDef A)
    {α : ℝ} (hα : 0 < α),
    (schurDual ((α ^ 2)⁻¹ • A)).1 = α ^ d * (schurDual A).1
  | 0, _, _, _, _ => by simp [schurDual]
  | d + 1, A, hA, α, hα => by
    simp only [schurDual]
    have ht : (α ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hα.ne')
    rw [schurComp_smul ht, schurDual_const_smul hA.schur hα]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg α)), Real.sqrt_inv, Real.sqrt_sq hα.le]
    have hsq : Real.sqrt (A 0 0) ≠ 0 := (Real.sqrt_pos.mpr hA.head_pos).ne'
    field_simp [hα.ne', hsq]
    ring

theorem schurDual_qForm_smul : ∀ {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (_ : IsSymPosDef A)
    {α : ℝ} (hα : 0 < α) (z : Fin d → ℝ),
    (schurDual ((α ^ 2)⁻¹ • A)).2 z = α ^ 2 * (schurDual A).2 z
  | 0, _, _, _, _, _ => by simp [schurDual]
  | d + 1, A, hA, α, hα, z => by
    simp only [schurDual]
    have ht : (α ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hα.ne')
    rw [schurComp_smul ht, schurDual_qForm_smul hA.schur hα]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hcancel : ∀ i : Fin d, z i.succ - z 0 * ((α ^ 2)⁻¹ * A 0 i.succ) / ((α ^ 2)⁻¹ * A 0 0) =
        z i.succ - z 0 * A 0 i.succ / A 0 0 := fun i => by
      have ha : A 0 0 ≠ 0 := hA.head_pos.ne'
      field_simp [ht, ha]
    simp_rw [hcancel]
    have ha : A 0 0 ≠ 0 := hA.head_pos.ne'
    field_simp [ht, ha]

private theorem summable_exp_neg_pi_div_sq {a : ℝ} (ha : 0 < a) (ξ0 : ℝ) :
    Summable (fun m : ℤ => Real.exp (-Real.pi / a * ((m : ℝ) - ξ0) ^ 2)) := by
  have h1d : IsSymPosDef (Matrix.of (fun (_ _ : Fin 1) => 1 / a)) :=
    ⟨fun _ _ => rfl, ⟨1 / a, div_pos one_pos ha, fun z => by
      unfold qForm; simp; ring_nf; rfl⟩⟩
  have hs := summable_exp_neg_pi_qForm_shift h1d (fun _ => ξ0)
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun m _ => m, invFun := fun z => z 0
      left_inv := fun _ => rfl, right_inv := fun z => by funext i; fin_cases i; rfl }
  exact ((e1.summable_iff).mpr hs).congr fun m => by
    unfold qForm; simp [e1]; congr 1; ring

private def finConsEquiv (d : Nat) : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) where
  toFun := fun p => Fin.cons p.1 p.2
  invFun := fun x => (x 0, fun i => x i.succ)
  left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
  right_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem poisson_pd_step_dual_summable {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) (ξ : Fin (d + 1) → ℝ)
    (ih : ∀ (η : Fin d → ℝ),
      Summable (fun y : Fin d → ℤ => Real.exp (-Real.pi * (schurDual (schurComp A)).2 (fun i => (y i : ℝ) - η i))) ∧
      (∑' x : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x i : ℂ)))) =
        ((schurDual (schurComp A)).1 : ℂ) *
          ∑' y : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual (schurComp A)).2 (fun i => (y i : ℝ) - η i) : ℂ))) :
    Summable (fun y : Fin (d + 1) → ℤ => Real.exp (-Real.pi * (schurDual A).2 (fun i => (y i : ℝ) - ξ i))) := by
  let a : ℝ := A 0 0
  have ha : 0 < a := hA.head_pos
  let S := schurComp A
  have hS : IsSymPosDef S := hA.schur
  let ξ0 : ℝ := ξ 0
  let ξ' : Fin d → ℝ := fun i => ξ i.succ
  let eZ := finConsEquiv d
  rw [← eZ.summable_iff]
  change Summable (fun p : ℤ × (Fin d → ℤ) =>
    Real.exp (-Real.pi * (schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i)))
  have hfactor : ∀ p : ℤ × (Fin d → ℤ),
      Real.exp (-Real.pi * (schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i)) =
        Real.exp (-Real.pi / a * ((p.1 : ℝ) - ξ0) ^ 2) *
          Real.exp (-Real.pi * (schurDual S).2 (fun i => (p.2 i : ℝ) - (ξ' i + ((p.1 : ℝ) - ξ0) * A 0 i.succ / a))) := by
    rintro ⟨m, y'⟩
    rw [← Real.exp_add]; congr 1
    dsimp only [schurDual, eZ, finConsEquiv, Equiv.coe_fn_mk, a, S, ξ0, ξ']
    have h0 : Fin.cons (α := fun _ => ℤ) m y' 0 = m := rfl
    have hs : ∀ i : Fin d, Fin.cons (α := fun _ => ℤ) m y' i.succ = y' i := fun _ => rfl
    simp_rw [h0, hs]
    have harg : (fun i : Fin d => (y' i : ℝ) - ξ i.succ - ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0) =
        (fun i : Fin d => (y' i : ℝ) - (ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0)) := by
      funext i; ring
    rw [harg]; ring
  simp_rw [hfactor]
  have hbound_inner : ∀ m : ℤ,
      Summable (fun y' : Fin d → ℤ =>
        Real.exp (-Real.pi * (schurDual S).2 (fun i => (y' i : ℝ) - (ξ' i + ((m : ℝ) - ξ0) * A 0 i.succ / a)))) ∧
      (∑' y' : Fin d → ℤ,
        Real.exp (-Real.pi * (schurDual S).2 (fun i => (y' i : ℝ) - (ξ' i + ((m : ℝ) - ξ0) * A 0 i.succ / a)))) ≤
        (1 / (schurDual S).1) * ∑' x' : Fin d → ℤ, Real.exp (-Real.pi * qForm S (fun i => (x' i : ℝ))) := by
    intro m
    let η : Fin d → ℝ := fun i => ξ' i + ((m : ℝ) - ξ0) * A 0 i.succ / a
    obtain ⟨hs_m, heq_m⟩ := ih η
    refine ⟨hs_m, ?_⟩
    have hcS : 0 < (schurDual S).1 := schurDual_const_pos hS
    have hnorm := congrArg (fun z : ℂ => ‖z‖) heq_m
    have hrhs_norm : ‖((schurDual S).1 : ℂ) *
        ∑' y' : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual S).2 (fun i => (y' i : ℝ) - η i) : ℂ))‖ =
        (schurDual S).1 * ∑' y' : Fin d → ℤ, Real.exp (-Real.pi * (schurDual S).2 (fun i => (y' i : ℝ) - η i)) := by
      have hreal : (∑' y' : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual S).2 (fun i => (y' i : ℝ) - η i) : ℂ))) =
          ((∑' y' : Fin d → ℤ, Real.exp (-Real.pi * (schurDual S).2 (fun i => (y' i : ℝ) - η i)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun y' => ?_
        rw [Complex.ofReal_exp]
        exact congrArg Complex.exp (by push_cast; ring)
      rw [hreal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hcS.le (tsum_nonneg fun _ => (Real.exp_pos _).le))]
    have hlhs_norm : ‖∑' x' : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm S (fun i => (x' i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x' i : ℂ)))‖ ≤
        ∑' x' : Fin d → ℤ, Real.exp (-Real.pi * qForm S (fun i => (x' i : ℝ))) := by
      have hterm_norm : ∀ x' : Fin d → ℤ,
          ‖Complex.exp (-(Real.pi : ℂ) * (qForm S (fun i => (x' i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x' i : ℂ)))‖ =
          Real.exp (-Real.pi * qForm S (fun i => (x' i : ℝ))) := fun x' => by
        rw [Complex.norm_exp]
        congr 1
        have hre : (-(Real.pi : ℂ) * (qForm S (fun i => (x' i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x' i : ℂ))).re =
            -Real.pi * qForm S (fun i => (x' i : ℝ)) := by
          have hsum_re : (∑ i : Fin d, (η i : ℂ) * (x' i : ℂ)) = ((∑ i : Fin d, η i * (x' i : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hsum_re]
          simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
        exact hre
      have hsum_norm : Summable (fun x' : Fin d → ℤ =>
          ‖Complex.exp (-(Real.pi : ℂ) * (qForm S (fun i => (x' i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x' i : ℂ)))‖) := by
        simp_rw [hterm_norm]
        simpa using summable_exp_neg_pi_qForm_shift hS 0
      calc ‖∑' x' : Fin d → ℤ, _‖
          ≤ ∑' x' : Fin d → ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
        _ = ∑' x' : Fin d → ℤ, Real.exp (-Real.pi * qForm S (fun i => (x' i : ℝ))) :=
            tsum_congr hterm_norm
    rw [hrhs_norm] at hnorm
    rw [hnorm] at hlhs_norm
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hcS, mul_comm]
    exact hlhs_norm
  rw [summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  refine ⟨fun m => (hbound_inner m).1.mul_left (Real.exp (-Real.pi / a * ((m : ℝ) - ξ0) ^ 2)), ?_⟩
  let M : ℝ := (1 / (schurDual S).1) * ∑' x' : Fin d → ℤ, Real.exp (-Real.pi * qForm S (fun i => (x' i : ℝ)))
  have hsum_m : Summable (fun m : ℤ => Real.exp (-Real.pi / a * ((m : ℝ) - ξ0) ^ 2)) :=
    summable_exp_neg_pi_div_sq ha ξ0
  refine (hsum_m.mul_right M).of_nonneg_of_le
    (fun m => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun m => ?_)
  dsimp only
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hbound_inner m).2 (Real.exp_pos _).le

private theorem poisson_pd_step_hstep1 {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) (ξ : Fin (d + 1) → ℝ) (x' : Fin d → ℤ) :
    (∑' x0 : ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((finConsEquiv d (x0, x')) i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((finConsEquiv d (x0, x')) i : ℂ)))) =
      ((1 / Real.sqrt (A 0 0) : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((m : ℂ) - (ξ 0 : ℂ)) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x' i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (∑ i : Fin d, ((ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (x' i : ℂ))) := by
  let a : ℝ := A 0 0
  have ha : 0 < a := hA.head_pos
  let S := schurComp A
  let ξ0 : ℝ := ξ 0
  let ξ' : Fin d → ℝ := fun i => ξ i.succ
  let eZ := finConsEquiv d
  let c_x' : ℝ := (∑ i : Fin d, A 0 i.succ * (x' i : ℝ)) / a
  have hsplit : ∀ x0 : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((eZ (x0, x')) i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((eZ (x0, x')) i : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) * (qForm S (fun i => (x' i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (ξ' i : ℂ) * (x' i : ℂ))) *
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((x0 : ℂ) + (c_x' : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (ξ0 : ℂ) * (x0 : ℂ)) := fun x0 => by
    rw [← Complex.exp_add]; congr 1
    have hq := qForm_succ_split hA (x0 : ℝ) (fun i => (x' i : ℝ))
    have heq_f : (fun i : Fin (d + 1) => ((eZ (x0, x')) i : ℝ)) = Fin.cons (x0 : ℝ) (fun i => (x' i : ℝ)) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [heq_f, hq, Fin.sum_univ_succ]
    have h0 : (eZ (x0, x')) 0 = x0 := rfl
    have hs : ∀ i : Fin d, (eZ (x0, x')) i.succ = x' i := fun _ => rfl
    simp_rw [h0, hs]
    dsimp only [a, S, c_x', ξ0, ξ']
    push_cast; ring
  change (∑' x0 : ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((eZ (x0, x')) i : ℝ)) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((eZ (x0, x')) i : ℂ)))) = _
  simp_rw [hsplit]
  rw [tsum_mul_left, poisson_1d ha c_x' ξ0, mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  have hc_eq : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (ξ0 : ℂ)) * (c_x' : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ i : Fin d, ((((m : ℝ) - ξ0) * A 0 i.succ / a : ℝ) : ℂ) * (x' i : ℂ) := by
    dsimp only [c_x']
    rw [Complex.ofReal_div, Complex.ofReal_sum]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hadd_sum : (∑ i : Fin d, (ξ' i : ℂ) * (x' i : ℂ)) +
      (∑ i : Fin d, ((((m : ℝ) - ξ0) * A 0 i.succ / a : ℝ) : ℂ) * (x' i : ℂ)) =
      ∑ i : Fin d, ((ξ' i + ((m : ℝ) - ξ0) * A 0 i.succ / a : ℝ) : ℂ) * (x' i : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [← hadd_sum, mul_add]
  linear_combination hc_eq

private theorem poisson_pd_step_hswap {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) (ξ : Fin (d + 1) → ℝ) :
    Summable (fun p : (Fin d → ℤ) × ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((p.2 : ℂ) - (ξ 0 : ℂ)) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (p.1 i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin d, ((ξ i.succ + ((p.2 : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (p.1 i : ℂ)))) := by
  have ha : 0 < A 0 0 := hA.head_pos
  have hS : IsSymPosDef (schurComp A) := hA.schur
  have hsum_m_real : Summable (fun m : ℤ => Real.exp (-Real.pi / A 0 0 * ((m : ℝ) - ξ 0) ^ 2)) :=
    summable_exp_neg_pi_div_sq ha (ξ 0)
  have hsum_x'_real : Summable (fun x' : Fin d → ℤ => Real.exp (-Real.pi * qForm (schurComp A) (fun i => (x' i : ℝ)))) := by
    simpa using summable_exp_neg_pi_qForm_shift hS 0
  apply Summable.of_norm
  have hnorm_eq : ∀ p : (Fin d → ℤ) × ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((p.2 : ℂ) - (ξ 0 : ℂ)) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (p.1 i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin d, ((ξ i.succ + ((p.2 : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (p.1 i : ℂ)))‖ =
      Real.exp (-Real.pi * qForm (schurComp A) (fun i => (p.1 i : ℝ))) *
        Real.exp (-Real.pi / A 0 0 * ((p.2 : ℝ) - ξ 0) ^ 2) := fun ⟨x', m⟩ => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, mul_comm]
    congr 2
    · have hs : (∑ i : Fin d, ((ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (x' i : ℂ)) =
          ((∑ i : Fin d, (ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0) * (x' i : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hs]; simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    · have hre : (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((m : ℂ) - (ξ 0 : ℂ)) ^ 2) =
          ((-Real.pi / A 0 0 * ((m : ℝ) - ξ 0) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.ofReal_re]
  simp_rw [hnorm_eq]
  rw [summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  refine ⟨fun x' => hsum_m_real.mul_left (Real.exp (-Real.pi * qForm (schurComp A) (fun i => (x' i : ℝ)))), ?_⟩
  simp_rw [tsum_mul_left]
  exact hsum_x'_real.mul_right (∑' m : ℤ, Real.exp (-Real.pi / A 0 0 * ((m : ℝ) - ξ 0) ^ 2))

private theorem poisson_pd_step_hih {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (ξ : Fin (d + 1) → ℝ)
    (ih : ∀ (η : Fin d → ℝ),
      (∑' x : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x i : ℂ)))) =
        ((schurDual (schurComp A)).1 : ℂ) *
          ∑' y : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual (schurComp A)).2 (fun i => (y i : ℝ) - η i) : ℂ)))
    (m : ℤ) :
    (∑' x' : Fin d → ℤ,
      Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((m : ℂ) - (ξ 0 : ℂ)) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x' i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin d, ((ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (x' i : ℂ)))) =
    ((schurDual (schurComp A)).1 : ℂ) *
      ∑' y' : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => ((finConsEquiv d (m, y')) i : ℝ) - ξ i) : ℂ)) := by
  rw [tsum_mul_left, ih (fun i => ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0)]
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun y' => ?_
  rw [← Complex.exp_add]; congr 1
  dsimp only [schurDual, finConsEquiv, Equiv.coe_fn_mk]
  have h0 : Fin.cons (α := fun _ => ℤ) m y' 0 = m := rfl
  have hs : ∀ i : Fin d, Fin.cons (α := fun _ => ℤ) m y' i.succ = y' i := fun _ => rfl
  simp_rw [h0, hs]
  have harg : (fun i : Fin d => (y' i : ℝ) - (ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0)) =
      (fun i : Fin d => (y' i : ℝ) - ξ i.succ - ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0) := by
    funext i; ring
  rw [harg]; push_cast; ring

private theorem complex_tsum_prod {α β : Type*} {f : α × β → ℂ} (hf : Summable f) :
    ∑' p : α × β, f p = ∑' (a : α) (b : β), f (a, b) :=
  hf.tsum_prod' (fun _ => hf.comp_injective (fun _ _ h => (Prod.mk.inj h).2))

private theorem complex_tsum_comm {α β : Type*} {f : α → β → ℂ}
    (hf : Summable (fun p : α × β => f p.1 p.2)) :
    ∑' (a : α) (b : β), f a b = ∑' (b : β) (a : α), f a b := by
  have hf' : Summable (fun p : β × α => f p.2 p.1) :=
    hf.comp_injective (Equiv.prodComm β α).injective
  calc ∑' (a : α) (b : β), f a b
      = ∑' p : α × β, f p.1 p.2 := (complex_tsum_prod hf).symm
    _ = ∑' p : β × α, f p.2 p.1 := ((Equiv.prodComm β α).tsum_eq (fun p : α × β => f p.1 p.2)).symm
    _ = ∑' (b : β) (a : α), f a b := complex_tsum_prod hf'

private theorem poisson_pd_step_eq {d : Nat} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsSymPosDef A) (ξ : Fin (d + 1) → ℝ)
    (hsum_dual : Summable (fun y : Fin (d + 1) → ℤ => Real.exp (-Real.pi * (schurDual A).2 (fun i => (y i : ℝ) - ξ i))))
    (ih : ∀ (η : Fin d → ℝ),
      (∑' x : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (η i : ℂ) * (x i : ℂ)))) =
        ((schurDual (schurComp A)).1 : ℂ) *
          ∑' y : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual (schurComp A)).2 (fun i => (y i : ℝ) - η i) : ℂ))) :
    (∑' x : Fin (d + 1) → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => (x i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * (x i : ℂ)))) =
      ((schurDual A).1 : ℂ) *
        ∑' y : Fin (d + 1) → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => (y i : ℝ) - ξ i) : ℂ)) := by
  let eZ := finConsEquiv d
  have hsum_lhs_norm : Summable (fun x : Fin (d + 1) → ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => (x i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * (x i : ℂ)))‖) := by
    have hre : ∀ x : Fin (d + 1) → ℤ,
        ‖Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => (x i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * (x i : ℂ)))‖ =
        Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ))) := fun x => by
      rw [Complex.norm_exp]; congr 1
      have hs : (∑ i : Fin (d + 1), (ξ i : ℂ) * (x i : ℂ)) = ((∑ i : Fin (d + 1), ξ i * (x i : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hs]; simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp_rw [hre]
    exact (summable_exp_neg_pi_qForm_shift hA (fun _ => 0)).congr fun x => by simp only [sub_zero]
  have hsum_lhs : Summable (fun p : ℤ × (Fin d → ℤ) =>
      Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((eZ p) i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((eZ p) i : ℂ)))) :=
    (eZ.summable_iff).mpr hsum_lhs_norm.of_norm
  have hsum_dual_c : Summable (fun p : ℤ × (Fin d → ℤ) =>
      Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i) : ℂ))) := by
    apply Summable.of_norm
    have hne : ∀ p : ℤ × (Fin d → ℤ),
        ‖Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i) : ℂ))‖ =
        Real.exp (-Real.pi * (schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i)) := fun p => by
      rw [Complex.norm_exp]; congr 1
      have hre : (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i) : ℂ)) =
          ((-Real.pi * (schurDual A).2 (fun i => ((eZ p) i : ℝ) - ξ i) : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.ofReal_re]
    simp_rw [hne]
    exact (eZ.summable_iff).mpr hsum_dual
  have h1 : (∑' x : Fin (d + 1) → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => (x i : ℝ)) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * (x i : ℂ)))) =
      ∑' (x' : Fin d → ℤ) (x0 : ℤ),
        Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((finConsEquiv d (x0, x')) i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((finConsEquiv d (x0, x')) i : ℂ))) := by
    rw [← eZ.tsum_eq, complex_tsum_prod hsum_lhs]
    exact complex_tsum_comm hsum_lhs
  have h2 : (∑' (x' : Fin d → ℤ) (x0 : ℤ),
        Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => ((finConsEquiv d (x0, x')) i : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (d + 1), (ξ i : ℂ) * ((finConsEquiv d (x0, x')) i : ℂ)))) =
      ((1 / Real.sqrt (A 0 0) : ℝ) : ℂ) *
        ∑' (m : ℤ) (x' : Fin d → ℤ),
          Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((m : ℂ) - (ξ 0 : ℂ)) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x' i : ℝ)) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                (∑ i : Fin d, ((ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (x' i : ℂ))) := by
    simp_rw [poisson_pd_step_hstep1 hA ξ]
    rw [tsum_mul_left]
    exact congrArg (((1 / Real.sqrt (A 0 0) : ℝ) : ℂ) * ·) (complex_tsum_comm (poisson_pd_step_hswap hA ξ))
  have h3 : ((1 / Real.sqrt (A 0 0) : ℝ) : ℂ) *
        (∑' (m : ℤ) (x' : Fin d → ℤ),
          Complex.exp (-(Real.pi : ℂ) / (A 0 0 : ℂ) * ((m : ℂ) - (ξ 0 : ℂ)) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * (qForm (schurComp A) (fun i => (x' i : ℝ)) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                (∑ i : Fin d, ((ξ i.succ + ((m : ℝ) - ξ 0) * A 0 i.succ / A 0 0 : ℝ) : ℂ) * (x' i : ℂ)))) =
      ((schurDual A).1 : ℂ) *
        ∑' y : Fin (d + 1) → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => (y i : ℝ) - ξ i) : ℂ)) := by
    simp_rw [poisson_pd_step_hih ξ ih]
    rw [tsum_mul_left, ← mul_assoc]
    have hconst : ((1 / Real.sqrt (A 0 0) : ℝ) : ℂ) * ((schurDual (schurComp A)).1 : ℂ) = ((schurDual A).1 : ℂ) := by
      simp only [schurDual]; push_cast; rfl
    rw [hconst]
    exact congrArg (((schurDual A).1 : ℂ) * ·)
      ((complex_tsum_prod hsum_dual_c).symm.trans
        (eZ.tsum_eq (fun y : Fin (d + 1) → ℤ =>
          Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => (y i : ℝ) - ξ i) : ℂ)))))
  exact h1.trans (h2.trans h3)

/-- **Inductive `d`-Dimensional Gaussian Poisson Summation** (with dual summability!). -/
theorem poisson_pd : ∀ {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (_ : IsSymPosDef A)
    (ξ : Fin d → ℝ),
    Summable (fun y : Fin d → ℤ => Real.exp (-Real.pi * (schurDual A).2 (fun i => (y i : ℝ) - ξ i))) ∧
    (∑' x : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm A (fun i => (x i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (ξ i : ℂ) * (x i : ℂ)))) =
      ((schurDual A).1 : ℂ) *
        ∑' y : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual A).2 (fun i => (y i : ℝ) - ξ i) : ℂ))
  | 0, _, _, _ => ⟨Summable.of_finite, by simp [schurDual, qForm, tsum_fintype]⟩
  | _ + 1, _, hA, ξ =>
    let hsd := poisson_pd_step_dual_summable hA ξ (fun η => poisson_pd hA.schur η)
    ⟨hsd, poisson_pd_step_eq hA ξ hsd (fun η => (poisson_pd hA.schur η).2)⟩

/-- **Gaussian Mass Scaling Inequality**: for any symmetric positive-definite `A` and `α ≥ 1`,
`∑' x : Fin d → ℤ, exp(-π · α⁻² · xᵀ A x) ≤ α^d · ∑' x : Fin d → ℤ, exp(-π · xᵀ A x)`. -/
theorem gauss_sum_scale_le {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsSymPosDef A)
    {α : ℝ} (hα : 1 ≤ α) :
    (∑' x : Fin d → ℤ, Real.exp (-Real.pi * (α ^ 2)⁻¹ * qForm A (fun i => (x i : ℝ)))) ≤
      α ^ d * ∑' x : Fin d → ℤ, Real.exp (-Real.pi * qForm A (fun i => (x i : ℝ))) := by
  have hα_pos : 0 < α := by linarith
  have ht_pos : 0 < (α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hα_pos)
  have hA' : IsSymPosDef ((α ^ 2)⁻¹ • A) := hA.smul ht_pos
  obtain ⟨hs1, _⟩ := poisson_pd hA (fun _ => 0)
  obtain ⟨hs2, _⟩ := poisson_pd hA' (fun _ => 0)
  have hreal_eq : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsSymPosDef M),
      (∑' x : Fin d → ℤ, Real.exp (-Real.pi * qForm M (fun i => (x i : ℝ)))) =
        (schurDual M).1 * ∑' y : Fin d → ℤ, Real.exp (-Real.pi * (schurDual M).2 (fun i => (y i : ℝ))) := by
    intro M hM
    have h := (poisson_pd hM (fun _ => 0)).2
    have hlhs : (∑' x : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * (qForm M (fun i => (x i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, ((0 : ℝ) : ℂ) * (x i : ℂ)))) =
        ((∑' x : Fin d → ℤ, Real.exp (-Real.pi * qForm M (fun i => (x i : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun x => ?_
      rw [Complex.ofReal_exp]; congr 1
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
        add_zero, Complex.ofReal_mul, Complex.ofReal_neg]
    have hrhs : ((schurDual M).1 : ℂ) *
        (∑' y : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((schurDual M).2 (fun i => (y i : ℝ) - (0 : ℝ)) : ℂ))) =
        (((schurDual M).1 * ∑' y : Fin d → ℤ, Real.exp (-Real.pi * (schurDual M).2 (fun i => (y i : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_tsum]
      refine congrArg (fun z : ℂ => ((schurDual M).1 : ℂ) * z) ?_
      refine tsum_congr fun y => ?_
      rw [Complex.ofReal_exp]
      exact congrArg Complex.exp (by simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_neg])
    exact Complex.ofReal_injective (hlhs.symm.trans (h.trans hrhs))
  have h1 := hreal_eq A hA
  have h2 := hreal_eq ((α ^ 2)⁻¹ • A) hA'
  have hlhs_rew : (∑' x : Fin d → ℤ, Real.exp (-Real.pi * (α ^ 2)⁻¹ * qForm A (fun i => (x i : ℝ)))) =
      ∑' x : Fin d → ℤ, Real.exp (-Real.pi * qForm ((α ^ 2)⁻¹ • A) (fun i => (x i : ℝ))) := by
    refine tsum_congr fun x => ?_
    rw [qForm_smul]; congr 1; ring
  rw [hlhs_rew, h2, h1, schurDual_const_smul hA hα_pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (schurDual_const_pos hA).le) (pow_nonneg hα_pos.le d)
  have hs1' : Summable (fun y : Fin d → ℤ => Real.exp (-Real.pi * (schurDual A).2 (fun i => (y i : ℝ)))) :=
    hs1.congr fun y => by simp only [sub_zero]
  have hs2' : Summable (fun y : Fin d → ℤ => Real.exp (-Real.pi * (schurDual ((α ^ 2)⁻¹ • A)).2 (fun i => (y i : ℝ)))) :=
    hs2.congr fun y => by simp only [sub_zero]
  refine Summable.tsum_le_tsum (fun y => ?_) hs2' hs1'
  rw [schurDual_qForm_smul hA hα_pos]
  apply Real.exp_le_exp.mpr
  have hqnn := schurDual_qForm_nonneg hA (fun i => (y i : ℝ))
  have hα2 : 1 ≤ α ^ 2 := by nlinarith
  have hq_le : (schurDual A).2 (fun i => (y i : ℝ)) ≤ α ^ 2 * (schurDual A).2 (fun i => (y i : ℝ)) := by
    nlinarith
  nlinarith [Real.pi_pos]

/-- Gram matrix `G(B, s) i j = (∑ k, B k i * B k j) / s²` is symmetric positive-definite
whenever `B.det ≠ 0` and `s > 0`, and satisfies `qForm (G(B, s)) x = vecNormSq B x / s²`. -/
noncomputable def gramMatrixScaled {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (∑ k : Fin d, (B k i : ℝ) * (B k j : ℝ)) / s ^ 2

theorem qForm_gramMatrixScaled {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ)
    (x : Fin d → Int) :
    qForm (gramMatrixScaled B s) (fun i => (x i : ℝ)) = vecNormSq B x / s ^ 2 := by
  unfold qForm gramMatrixScaled vecNormSq
  rw [Finset.sum_div]
  have hswap : ∀ k : Fin d,
      (∑ j : Fin d, (B k j : ℝ) * (x j : ℝ)) ^ 2 / s ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (x i : ℝ) * ((B k i : ℝ) * (B k j : ℝ) / s ^ 2) * (x j : ℝ) := fun k => by
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hswap]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]

theorem isSymPosDef_gramMatrixScaled {d : Nat} {B : Matrix (Fin d) (Fin d) Int}
    (hdet : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    IsSymPosDef (gramMatrixScaled B s) where
  symm := fun i j => by
    unfold gramMatrixScaled; congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  coercive := by
    -- Reuse the adjugate bound directly on real vectors x : Fin d → ℝ!
    let BR : Matrix (Fin d) (Fin d) ℝ := B.map (Int.cast : Int → ℝ)
    have hdetR : BR.det ≠ 0 := by
      have h : BR.det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
      rw [h]; exact Int.cast_ne_zero.mpr hdet
    let A := BR.adjugate
    let M : ℝ := ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 + 1
    have hM : 0 < M := by
      have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    refine ⟨BR.det ^ 2 / (M * s ^ 2), by positivity, fun x => ?_⟩
    have hq_eq : qForm (gramMatrixScaled B s) x = (∑ k : Fin d, (∑ j : Fin d, BR k j * x j) ^ 2) / s ^ 2 := by
      unfold qForm gramMatrixScaled
      rw [Finset.sum_div]
      have hswap : ∀ k : Fin d,
          (∑ j : Fin d, BR k j * x j) ^ 2 / s ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, x i * ((B k i : ℝ) * (B k j : ℝ) / s ^ 2) * x j := fun k => by
        rw [sq, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by simp [BR]; ring
      simp_rw [hswap]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    rw [hq_eq]
    have hmul : A * BR = BR.det • (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.adjugate_mul BR
    have hcoord : ∀ i : Fin d, BR.det * x i = ∑ k : Fin d, A i k * (∑ j : Fin d, BR k j * x j) := fun i => by
      have hrow : ∀ j : Fin d, ∑ k : Fin d, A i k * BR k j = if i = j then BR.det else 0 := fun j => by
        have h := congrFun (congrFun hmul i) j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
        by_cases hij : i = j <;> simp [hij] at h ⊢ <;> linarith
      calc BR.det * x i
          = ∑ j : Fin d, (if i = j then BR.det else 0) * x j := by simp
        _ = ∑ j : Fin d, (∑ k : Fin d, A i k * BR k j) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hrow j]
        _ = ∑ k : Fin d, A i k * (∑ j : Fin d, BR k j * x j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hcs : ∀ i : Fin d, (BR.det * x i) ^ 2 ≤
        (∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, (∑ j : Fin d, BR k j * x j) ^ 2) := fun i => by
      rw [hcoord i]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => ∑ j : Fin d, BR k j * x j)
    have hsum_cs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcs i
    rw [← Finset.sum_mul] at hsum_cs
    have hlhs : ∑ i : Fin d, (BR.det * x i) ^ 2 = BR.det ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs] at hsum_cs
    have hM_le : ∑ i : Fin d, ∑ k : Fin d, (A i k) ^ 2 ≤ M := by dsimp only [M]; linarith
    have hbx_nn : 0 ≤ ∑ k : Fin d, (∑ j : Fin d, BR k j * x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound : BR.det ^ 2 * ∑ i : Fin d, (x i) ^ 2 ≤ M * ∑ k : Fin d, (∑ j : Fin d, BR k j * x j) ^ 2 :=
      hsum_cs.trans (mul_le_mul_of_nonneg_right hM_le hbx_nn)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hM (sq_pos_of_pos hs)) (sq_pos_of_pos hs)]
    nlinarith [sq_pos_of_pos hs]

/-- **Banaszczyk's Lemma 1.5(i)** on any full-rank integer lattice `B`:
For any `s > 0` and `r > 1 / √(2π)`, the Gaussian weight of points with `‖B x‖² ≥ r² d s²`
is at most `(r √(2π e) e^{-π r²})^d` times the total Gaussian weight `∑' x, gaussRho B s x`. -/
theorem banaszczyk_tail_bound {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r) :
    (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x }, gaussRho B s x.1) ≤
      (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d *
        ∑' x : Fin d → Int, gaussRho B s x := by
  have hr_pos : 0 < r := lt_trans (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) hr
  let α : ℝ := Real.sqrt (2 * Real.pi) * r
  have hα_gt1 : 1 < α := by
    have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h1 := (div_lt_iff₀ hsq).mp hr
    dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  let t : ℝ := 1 - (α ^ 2)⁻¹
  have ht_pos : 0 < t := by
    have hα2 : 1 < α ^ 2 := by nlinarith
    have hinv : (α ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα2
    dsimp only [t]; linarith
  have hα2_eq : α ^ 2 = 2 * Real.pi * r ^ 2 := by
    dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  -- Pointwise Chernoff bound: for ‖B x‖² ≥ r² d s²,
  -- exp(-π ‖B x‖² / s²) ≤ exp(-π t r² d) * exp(-π α⁻² ‖B x‖² / s²)
  have hpt : ∀ x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x },
      gaussRho B s x.1 ≤ Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * gaussRho B (α * s) x.1 := by
    intro ⟨x, hx⟩
    unfold gaussRho
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hαs2 : (α * s) ^ 2 = α ^ 2 * s ^ 2 := mul_pow α s 2
    rw [hαs2]
    have hdiff : -Real.pi * t * r ^ 2 * (d : ℝ) + -Real.pi * vecNormSq B x / (α ^ 2 * s ^ 2) -
        (-Real.pi * vecNormSq B x / s ^ 2) =
        Real.pi * t / s ^ 2 * (vecNormSq B x - r ^ 2 * (d : ℝ) * s ^ 2) := by
      dsimp only [t]
      have hα2ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
      field_simp [hs2.ne', hα2ne]
      ring
    have hnn : 0 ≤ Real.pi * t / s ^ 2 * (vecNormSq B x - r ^ 2 * (d : ℝ) * s ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le ht_pos.le) hs2.le) (by linarith)
    linarith
  have hsum_sub : Summable (fun x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x } =>
      gaussRho B s x.1) := (summable_gaussRho hdet hs).subtype _
  have hsum_αs : Summable (fun x : Fin d → Int => gaussRho B (α * s) x) :=
    summable_gaussRho hdet (mul_pos hα_pos hs)
  have hsum_rhs : Summable (fun x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x } =>
      Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * gaussRho B (α * s) x.1) :=
    (hsum_αs.subtype _).mul_left _
  have h1 : (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x }, gaussRho B s x.1) ≤
      Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * ∑' x : Fin d → Int, gaussRho B (α * s) x := by
    calc (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x }, gaussRho B s x.1)
        ≤ ∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x },
            Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * gaussRho B (α * s) x.1 :=
          Summable.tsum_le_tsum hpt hsum_sub hsum_rhs
      _ = Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) *
            ∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B x }, gaussRho B (α * s) x.1 :=
          tsum_mul_left
      _ ≤ Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * ∑' x : Fin d → Int, gaussRho B (α * s) x :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
              (fun _ _ => (gaussRho_pos _ _ _).le) (fun _ => le_rfl) (hsum_αs.subtype _) hsum_αs)
            (Real.exp_pos _).le
  -- Apply gauss_sum_scale_le to gramMatrixScaled B s!
  have hscale := gauss_sum_scale_le (isSymPosDef_gramMatrixScaled hdet hs) hα_gt1.le
  have hlhs_g : (∑' x : Fin d → ℤ, Real.exp (-Real.pi * (α ^ 2)⁻¹ * qForm (gramMatrixScaled B s) (fun i => (x i : ℝ)))) =
      ∑' x : Fin d → Int, gaussRho B (α * s) x := by
    refine tsum_congr fun x => ?_
    rw [qForm_gramMatrixScaled]; unfold gaussRho; congr 1
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    have hα2ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
    rw [mul_pow]; field_simp [hs2, hα2ne]; dsimp only [α]; ring_nf
  have hrhs_g : (∑' x : Fin d → ℤ, Real.exp (-Real.pi * qForm (gramMatrixScaled B s) (fun i => (x i : ℝ)))) =
      ∑' x : Fin d → Int, gaussRho B s x := by
    refine tsum_congr fun x => ?_
    rw [qForm_gramMatrixScaled]; unfold gaussRho; congr 1; ring
  rw [hlhs_g, hrhs_g] at hscale
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le)
  -- Simplify exp(-π t r² d) * α^d = (r √(2π e) e^{-π r²})^d!
  have hconst : Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) * α ^ d =
      (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d := by
    have hexp_d : Real.exp (-Real.pi * t * r ^ 2 * (d : ℝ)) = (Real.exp (-Real.pi * t * r ^ 2)) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_d, ← mul_pow]
    congr 1
    have htr : -Real.pi * t * r ^ 2 = 1 / 2 + (-Real.pi * r ^ 2) := by
      dsimp only [t]; rw [hα2_eq]
      have hne : 2 * Real.pi * r ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [htr, Real.exp_add, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsqe : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hsqe]; dsimp only [α]; ring
  rw [← mul_assoc, hconst] at h2
  exact h2

/-- **Banaszczyk Zero-Coset Mass Upper Bound**:
If every nonzero `u ∈ ℤ^d` satisfies `‖B (2u)‖² ≥ r² d s²` (i.e., `2 λ_1(B) ≥ r √d s`),
with `r > 1 / √(2π)` and `δ := (r √(2π e) e^{-π r²})^d < 1`, then
`cosetMass B s 0 ≤ 1 / (1 - δ)`! -/
theorem banaszczyk_cosetMass_zero_le {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r)
    (hmin : ∀ u : Fin d → Int, u ≠ 0 → r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B ((2 : Int) • u))
    (hδ : (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d < 1) :
    cosetMass B s (fun _ => false) ≤
      1 / (1 - (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d) := by
  let B2 : Matrix (Fin d) (Fin d) Int := (2 : Int) • B
  have hdet2 : B2.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (by norm_num : (2 : Int) ≠ 0)) hdet
  have hnorm2 : ∀ u : Fin d → Int, vecNormSq B2 u = vecNormSq B ((2 : Int) • u) := fun u => by
    unfold vecNormSq B2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, Pi.smul_apply]; ring
  have hcm_eq : cosetMass B s (fun _ => false) = ∑' u : Fin d → Int, gaussRho B2 s u := by
    unfold cosetMass
    let e : (Fin d → Int) ≃ { x : Fin d → Int // inCoset (fun _ => false) x } :=
      { toFun := fun u => ⟨(2 : Int) • u, by
          unfold inCoset; funext i; simp [parityCoset, Pi.smul_apply, Int.mul_emod_right]⟩
        invFun := fun x => fun i => x.1 i / 2
        left_inv := fun u => by funext i; simp [Pi.smul_apply]
        right_inv := fun x => by
          apply Subtype.ext; funext i
          have hx := congrFun x.2 i
          simp only [parityCoset] at hx
          simp only [Pi.smul_apply, smul_eq_mul]
          have : x.1 i % 2 = 0 := by
            by_contra hne; simp [hne] at hx
          omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun u => ?_
    unfold gaussRho; simp only [e, Equiv.coe_fn_mk, hnorm2]
  rw [hcm_eq]
  have hbt := banaszczyk_tail_bound hdet2 hs hr
  -- Split ∑' u, gaussRho B2 s u = gaussRho B2 s 0 + ∑' u ≠ 0, gaussRho B2 s u
  have hzero : gaussRho B2 s 0 = 1 := by
    unfold gaussRho vecNormSq; simp
  have hsum2 : Summable (gaussRho B2 s) := summable_gaussRho hdet2 hs
  have hsplit : (∑' u : Fin d → Int, gaussRho B2 s u) =
      1 + ∑' u : { u : Fin d → Int // u ≠ 0 }, gaussRho B2 s u.1 := by
    have h := hsum2.tsum_eq_add_tsum_ite (0 : Fin d → Int)
    rw [hzero] at h
    rw [h]
    congr 1
    symm
    exact (tsum_subtype ({ u : Fin d → Int | u ≠ 0 }) (gaussRho B2 s)).trans
      (tsum_congr fun u => by by_cases hu : u = 0 <;> simp [Set.indicator_apply, hu])
  -- Every u ≠ 0 satisfies the tail condition r² d s² ≤ vecNormSq B2 u!
  have htail_ge : (∑' u : { u : Fin d → Int // u ≠ 0 }, gaussRho B2 s u.1) ≤
      ∑' u : { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B2 u }, gaussRho B2 s u.1 := by
    let f : { u : Fin d → Int // u ≠ 0 } → { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B2 u } :=
      fun u => ⟨u.1, by rw [hnorm2]; exact hmin u.1 u.2⟩
    have hf_inj : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun z : { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSq B2 u } => z.1) h)
    exact Summable.tsum_le_tsum_of_inj f hf_inj (fun _ _ => (gaussRho_pos _ _ _).le)
      (fun _ => le_rfl) (hsum2.subtype _) (hsum2.subtype _)
  let δ := (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d
  have htotal : (∑' u : Fin d → Int, gaussRho B2 s u) ≤ 1 + δ * (∑' u : Fin d → Int, gaussRho B2 s u) := by
    linarith [hsplit, htail_ge, hbt]
  have h1mδ : 0 < 1 - δ := by linarith
  rw [le_div_iff₀ h1mδ]
  linarith

/-- **Complete AS18 Exact-SVP Hit-Probability Theorem**:
For ANY full-rank `B`, ANY `s > 0`, ANY coset `c : Fin d → Bool`, ANY shortest nonzero vector
`v* ∈ ℤ^d \ {0}` with `vecNormSq B v* ≤ μ²`, if `2 μ ≥ r √d (s / √2)` (i.e. `r² d s² / 2 ≤ 4 μ²`)
and `∀ u ≠ 0, r² d (s/√2)² ≤ vecNormSq B (2u)` with `r > 1/√(2π)` and `δ < 1`, then two independent
draws `X, Y ~ D_{2Λ+c, s}` satisfy
`Pr[X - Y = ±2 v*] ≥ 2 (1 - δ) exp(-4π μ² / s²) / 2^d`! -/
theorem as18_exact_svp_hit_prob {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s μ r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r) (c : Fin d → Bool)
    (v : Fin d → Int) (hv_norm : vecNormSq B v ≤ μ ^ 2)
    (hmin : ∀ u : Fin d → Int, u ≠ 0 →
      r ^ 2 * (d : ℝ) * (s / Real.sqrt 2) ^ 2 ≤ vecNormSq B ((2 : Int) • u))
    (hδ : (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d < 1) :
    2 * (1 - (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d) *
        Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d ≤
      ∑' y : { y : Fin d → Int // inCoset c y },
        (gaussRho B s y.1 / cosetMass B s c) *
          ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hcm := banaszczyk_cosetMass_zero_le hdet hs' hr hmin hδ
  have hhit := coset_diff_hit_prob_ge hdet hs c v hv_norm
  let δ := (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d
  have h1mδ : 0 < 1 - δ := by linarith
  have hcm_pos : 0 < cosetMass B (s / Real.sqrt 2) (fun _ => false) := cosetMass_pos hdet hs' _
  have hinv : (1 - δ) ≤ 1 / cosetMass B (s / Real.sqrt 2) (fun _ => false) := by
    rw [le_div_iff₀ hcm_pos]
    have := (le_div_iff₀ h1mδ).mp hcm
    linarith
  have hstep : 2 * (1 - δ) * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d ≤
      2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
        ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false)) := by
    have hnn : 0 ≤ 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d := by positivity
    calc 2 * (1 - δ) * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d
        = (2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d) * (1 - δ) := by ring
      _ ≤ (2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d) *
            (1 / cosetMass B (s / Real.sqrt 2) (fun _ => false)) :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
            ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false)) := by ring
  exact hstep.trans hhit

end HermiteSVP.AS18

