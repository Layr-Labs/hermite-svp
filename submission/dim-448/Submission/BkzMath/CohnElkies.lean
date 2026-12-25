import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Analytic.Binomial

/-!
# Cohn–Elkies (2003) Linear Programming Bound on Hermite's Constant

This module formalizes Henry Cohn and Noam Elkies's (2003) linear programming upper bound on
Hermite's constant (`Ann. of Math. 157 (2003), 689–714`) for upper-triangular lattice bases
using only 1D complex shifted-Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`)
and the generalized Laguerre generating function (`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.CohnElkies

open scoped BigOperators Nat
open Complex Real

/-! ## Section 1: Uniform 1D Shifted-Gaussian Summability Bound -/

private theorem summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  simpa [Int.cast_neg, neg_sq] using hnat

/-- Explicit uniform constant for `∑' n : ℤ, exp(-a * (n + s)^2)` independent of `s`. -/
private noncomputable def shiftGaussBound (a : ℝ) : ℝ :=
  ∑' k : ℤ,
    (if k = 0 ∨ k = -1 then (1 : ℝ)
     else if 0 < k then Real.exp (-a * (k : ℝ) ^ 2)
     else Real.exp (-a * ((k : ℝ) + 1) ^ 2))

private theorem shiftGauss_summable_and_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) + s) ^ 2)) ∧
    (∑' n : ℤ, Real.exp (-a * ((n : ℝ) + s) ^ 2)) ≤ shiftGaussBound a := by
  let m : ℤ := ⌊s⌋
  let r : ℝ := s - (m : ℝ)
  have hr0 : 0 ≤ r := Int.fract_nonneg s
  have hr1 : r < 1 := Int.fract_lt_one s
  let g : ℤ → ℝ := fun k =>
    if k = 0 ∨ k = -1 then 1
    else if 0 < k then Real.exp (-a * (k : ℝ) ^ 2)
    else Real.exp (-a * ((k : ℝ) + 1) ^ 2)
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k => by dsimp [g]; split_ifs <;> positivity
  have hg_sum : Summable g := by
    have h1 : Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq ha
    have h2 : Summable (fun k : ℤ => Real.exp (-a * ((k : ℝ) + 1) ^ 2)) := by
      have h1' : Summable (fun k : ℤ => Real.exp (-a * ((k + 1 : ℤ) : ℝ) ^ 2)) :=
        (Equiv.addRight (1 : ℤ)).summable_iff.mpr h1
      simpa [Int.cast_add, Int.cast_one] using h1'
    have h3 : Summable (fun k : ℤ =>
        (if k = 0 ∨ k = -1 then (1 : ℝ) else 0) +
        Real.exp (-a * (k : ℝ) ^ 2) + Real.exp (-a * ((k : ℝ) + 1) ^ 2)) := by
      refine (Summable.add ?_ h1).add h2
      refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) ?_
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    refine Summable.of_nonneg_of_le hg_nn (fun k => ?_) h3
    dsimp only [g]
    split_ifs with h0 hpos
    · have hnn1 : 0 ≤ Real.exp (-a * (k : ℝ) ^ 2) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ Real.exp (-a * ((k : ℝ) + 1) ^ 2) := (Real.exp_pos _).le
      linarith
    · have hnn2 : 0 ≤ Real.exp (-a * ((k : ℝ) + 1) ^ 2) := (Real.exp_pos _).le
      linarith
    · have hnn1 : 0 ≤ Real.exp (-a * (k : ℝ) ^ 2) := (Real.exp_pos _).le
      linarith
  have hle : ∀ k : ℤ, Real.exp (-a * ((k : ℝ) + r) ^ 2) ≤ g k := by
    intro k; dsimp only [g]
    split_ifs with h0 hpos
    · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k : ℝ) + r)])
    · apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) < k := by exact_mod_cast hpos
      have hsq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + r) ^ 2 := by nlinarith
      nlinarith
    · apply Real.exp_le_exp.mpr
      have hk : k ≤ -2 := by omega
      have hkR : (k : ℝ) + 1 ≤ -1 := by
        have : (k : ℝ) ≤ -2 := by exact_mod_cast hk
        linarith
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + r) ^ 2 := by nlinarith
      nlinarith
  have hsum_r : Summable (fun k : ℤ => Real.exp (-a * ((k : ℝ) + r) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hg_sum
  have heq : (fun k : ℤ => Real.exp (-a * ((k : ℝ) + r) ^ 2)) =
      (fun k : ℤ => Real.exp (-a * (((k - m : ℤ) : ℝ) + s) ^ 2)) := by
    ext k; congr 2; dsimp [r]; push_cast; ring
  have hsum_s : Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) + s) ^ 2)) := by
    rw [heq] at hsum_r
    exact (Equiv.subRight m).summable_iff.mp hsum_r
  refine ⟨hsum_s, ?_⟩
  have htsum_eq : (∑' n : ℤ, Real.exp (-a * ((n : ℝ) + s) ^ 2)) =
      ∑' k : ℤ, Real.exp (-a * ((k : ℝ) + r) ^ 2) := by
    rw [heq]
    exact ((Equiv.subRight m).tsum_eq (fun n : ℤ => Real.exp (-a * ((n : ℝ) + s) ^ 2))).symm
  rw [htsum_eq]
  exact hsum_r.tsum_le_tsum hle hg_sum

private theorem shiftGaussBound_nonneg {a : ℝ} : 0 ≤ shiftGaussBound a := by
  unfold shiftGaussBound
  exact tsum_nonneg fun k => by split_ifs <;> positivity

/-! ## Section 2: `d`-Dimensional Upper-Triangular Shifted-Gaussian Poisson Summation -/

/-- Bottom-right `k × k` block of a `(k + 1) × (k + 1)` matrix. -/
def tailMat {k : Nat} (R : Fin (k + 1) → Fin (k + 1) → ℝ) : Fin k → Fin k → ℝ :=
  fun i j => R i.succ j.succ

/-- Dual lattice coordinates `y = R⁻ᵀ (w - ξ)` defined recursively from row `0` down to `d - 1`. -/
noncomputable def dualCoord : (d : Nat) → (Fin d → Fin d → ℝ) → (Fin d → ℤ) → (Fin d → ℝ) → Fin d → ℝ
  | 0, _, _, _ => Fin.elim0
  | k + 1, R, w, ξ =>
    let y0 : ℝ := ((w 0 : ℝ) - ξ 0) / R 0 0
    let ξ' : Fin k → ℝ := fun j => ξ j.succ + R 0 j.succ * y0
    Fin.cons y0 (dualCoord k (tailMat R) (fun j => w j.succ) ξ')

/-- Primal norm-squared `∑ i, (∑ j, R i j * v j + c i)^2`. -/
def primalSq {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) (c : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (∑ j : Fin d, R i j * (v j : ℝ) + c i) ^ 2

/-- Dual norm-squared `∑ i, (dualCoord d R w ξ i)^2`. -/
noncomputable def dualSq {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (ξ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (dualCoord d R w ξ i) ^ 2

/-- Uniform `d`-dimensional primal Gaussian summability bound. -/
noncomputable def primalGaussBound : (d : Nat) → (Fin d → Fin d → ℝ) → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, R, t => shiftGaussBound (Real.pi * t * (R 0 0) ^ 2) * primalGaussBound k (tailMat R) t

/-- Uniform `d`-dimensional dual Gaussian summability bound. -/
noncomputable def dualGaussBound : (d : Nat) → (Fin d → Fin d → ℝ) → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, R, t => shiftGaussBound (Real.pi / (t * (R 0 0) ^ 2)) * dualGaussBound k (tailMat R) t

private theorem primalGaussBound_nonneg : ∀ (d : Nat) (R : Fin d → Fin d → ℝ) (t : ℝ),
    0 ≤ primalGaussBound d R t
  | 0, _, _ => by simp [primalGaussBound]
  | k + 1, R, t => mul_nonneg shiftGaussBound_nonneg (primalGaussBound_nonneg k (tailMat R) t)

private theorem dualGaussBound_nonneg : ∀ (d : Nat) (R : Fin d → Fin d → ℝ) (t : ℝ),
    0 ≤ dualGaussBound d R t
  | 0, _, _ => by simp [dualGaussBound]
  | k + 1, R, t => mul_nonneg shiftGaussBound_nonneg (dualGaussBound_nonneg k (tailMat R) t)

private def finSuccPiEquiv (k : Nat) : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) where
  toFun v := (v 0, fun j => v j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

private theorem primalSq_succ {k : Nat} (R : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0)
    (v0 : ℤ) (v' : Fin k → ℤ) (c : Fin (k + 1) → ℝ) :
    primalSq R (Fin.cons v0 v') c =
      (R 0 0 * (v0 : ℝ) + (∑ j : Fin k, R 0 j.succ * (v' j : ℝ) + c 0)) ^ 2 +
      primalSq (tailMat R) v' (fun i => c i.succ) := by
  unfold primalSq tailMat
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    have h0 : R i.succ 0 = 0 := hR_upper i.succ 0 (Fin.succ_pos i)
    simp [h0]

private theorem dualSq_succ {k : Nat} (R : Fin (k + 1) → Fin (k + 1) → ℝ)
    (w0 : ℤ) (w' : Fin k → ℤ) (ξ : Fin (k + 1) → ℝ) :
    dualSq R (Fin.cons w0 w') ξ =
      (((w0 : ℝ) - ξ 0) / R 0 0) ^ 2 +
      dualSq (tailMat R) w' (fun j => ξ j.succ + R 0 j.succ * (((w0 : ℝ) - ξ 0) / R 0 0)) := by
  change (∑ i : Fin (k + 1), (dualCoord (k + 1) R (Fin.cons w0 w') ξ i) ^ 2) = _
  rw [Fin.sum_univ_succ]
  simp only [dualCoord, Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem tsum_fin0 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : (Fin 0 → ℤ) → α) : (∑' v : Fin 0 → ℤ, f v) = f 0 :=
  tsum_eq_single 0 fun x hx => absurd (Subsingleton.elim x 0) hx

/-- Real primal Gaussian sum is summable and bounded uniformly in the shift `c`. -/
theorem primal_gaussian_summable_and_le :
    ∀ (d : Nat) (R : Fin d → Fin d → ℝ),
      (∀ i j, j < i → R i j = 0) → (∀ i, 0 < R i i) →
      ∀ {t : ℝ}, 0 < t → ∀ (c : Fin d → ℝ),
        Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * t * primalSq R v c)) ∧
        (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t * primalSq R v c)) ≤ primalGaussBound d R t
  | 0, R, _, _, t, _, c => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fin0]; simp [primalSq, primalGaussBound]
  | k + 1, R, hR_upper, hR_pos, t, ht, c => by
    have hR0 : 0 < R 0 0 := hR_pos 0
    have ha : 0 < Real.pi * t * (R 0 0) ^ 2 := by positivity
    have hIH := primal_gaussian_summable_and_le k (tailMat R)
      (fun i j hij => hR_upper i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      (fun i => hR_pos i.succ) ht (fun i => c i.succ)
    let f : ℤ × (Fin k → ℤ) → ℝ := fun p =>
      Real.exp (-Real.pi * t * primalSq R (Fin.cons p.1 p.2) c)
    have hf_eq : ∀ p : ℤ × (Fin k → ℤ),
        f p = Real.exp (-Real.pi * t * (R 0 0) ^ 2 *
          ((p.1 : ℝ) + (∑ j : Fin k, R 0 j.succ * (p.2 j : ℝ) + c 0) / R 0 0) ^ 2) *
          Real.exp (-Real.pi * t * primalSq (tailMat R) p.2 (fun i => c i.succ)) := by
      intro p
      dsimp only [f]
      rw [primalSq_succ R hR_upper p.1 p.2 c, mul_add, Real.exp_add]
      congr 2
      field_simp [hR0.ne']
    have hrow : ∀ v' : Fin k → ℤ,
        Summable (fun v0 : ℤ => f (v0, v')) ∧
        (∑' v0 : ℤ, f (v0, v')) ≤
          shiftGaussBound (Real.pi * t * (R 0 0) ^ 2) *
          Real.exp (-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ)) := by
      intro v'
      let s0 : ℝ := (∑ j : Fin k, R 0 j.succ * (v' j : ℝ) + c 0) / R 0 0
      have h1d := shiftGauss_summable_and_le ha s0
      have heq' : (fun v0 : ℤ => f (v0, v')) =
          (fun v0 : ℤ => Real.exp (-(Real.pi * t * (R 0 0) ^ 2) * ((v0 : ℝ) + s0) ^ 2) *
            Real.exp (-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ))) := by
        ext v0; rw [hf_eq]; congr 2; ring
      rw [heq']
      refine ⟨h1d.1.mul_right _, ?_⟩
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right h1d.2 (Real.exp_pos _).le
    have houter : Summable (fun v' : Fin k → ℤ => ∑' v0 : ℤ, f (v0, v')) := by
      refine Summable.of_nonneg_of_le (fun v' => tsum_nonneg fun v0 => (Real.exp_pos _).le)
        (fun v' => (hrow v').2) (hIH.1.mul_left _)
    have hprod_swap : Summable (fun q : (Fin k → ℤ) × ℤ => f (q.2, q.1)) :=
      (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨fun v' => (hrow v').1, houter⟩
    have hprod : Summable f :=
      (Equiv.prodComm (Fin k → ℤ) ℤ).summable_iff.mp (hprod_swap.congr fun _ => rfl)
    have hsum : Summable (fun v : Fin (k + 1) → ℤ => Real.exp (-Real.pi * t * primalSq R v c)) :=
      (finSuccPiEquiv k).symm.summable_iff.mp (hprod.congr fun _ => rfl)
    refine ⟨hsum, ?_⟩
    have htsum_eq : (∑' v : Fin (k + 1) → ℤ, Real.exp (-Real.pi * t * primalSq R v c)) =
        ∑' v' : Fin k → ℤ, ∑' v0 : ℤ, f (v0, v') := by
      rw [← (finSuccPiEquiv k).symm.tsum_eq]
      change (∑' p : ℤ × (Fin k → ℤ), f p) = _
      rw [← (Equiv.prodComm (Fin k → ℤ) ℤ).tsum_eq]
      exact hprod_swap.tsum_prod
    rw [htsum_eq]
    calc (∑' v' : Fin k → ℤ, ∑' v0 : ℤ, f (v0, v'))
        ≤ ∑' v' : Fin k → ℤ, shiftGaussBound (Real.pi * t * (R 0 0) ^ 2) *
            Real.exp (-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ)) :=
          houter.tsum_le_tsum (fun v' => (hrow v').2) (hIH.1.mul_left _)
      _ = shiftGaussBound (Real.pi * t * (R 0 0) ^ 2) *
            ∑' v' : Fin k → ℤ, Real.exp (-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ)) :=
          tsum_mul_left
      _ ≤ shiftGaussBound (Real.pi * t * (R 0 0) ^ 2) * primalGaussBound k (tailMat R) t :=
          mul_le_mul_of_nonneg_left hIH.2 shiftGaussBound_nonneg
      _ = primalGaussBound (k + 1) R t := rfl

/-- Real dual Gaussian sum is summable and bounded uniformly in the phase shift `ξ`. -/
theorem dual_gaussian_summable_and_le :
    ∀ (d : Nat) (R : Fin d → Fin d → ℝ),
      (∀ i, 0 < R i i) → ∀ {t : ℝ}, 0 < t → ∀ (ξ : Fin d → ℝ),
        Summable (fun w : Fin d → ℤ => Real.exp (-Real.pi / t * dualSq R w ξ)) ∧
        (∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * dualSq R w ξ)) ≤ dualGaussBound d R t
  | 0, R, _, t, _, ξ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fin0]; simp [dualSq, dualGaussBound]
  | k + 1, R, hR_pos, t, ht, ξ => by
    have hR0 : 0 < R 0 0 := hR_pos 0
    have ha : 0 < Real.pi / (t * (R 0 0) ^ 2) := by positivity
    let f : ℤ × (Fin k → ℤ) → ℝ := fun p =>
      Real.exp (-Real.pi / t * dualSq R (Fin.cons p.1 p.2) ξ)
    have hinner : ∀ w0 : ℤ,
        Summable (fun w' : Fin k → ℤ => f (w0, w')) ∧
        (∑' w' : Fin k → ℤ, f (w0, w')) ≤
          Real.exp (-(Real.pi / (t * (R 0 0) ^ 2)) * ((w0 : ℝ) + (-ξ 0)) ^ 2) *
          dualGaussBound k (tailMat R) t := by
      intro w0
      let ξ' : Fin k → ℝ := fun j => ξ j.succ + R 0 j.succ * (((w0 : ℝ) - ξ 0) / R 0 0)
      have hIH := dual_gaussian_summable_and_le k (tailMat R) (fun i => hR_pos i.succ) ht ξ'
      have heq' : (fun w' : Fin k → ℤ => f (w0, w')) =
          (fun w' : Fin k → ℤ =>
            Real.exp (-(Real.pi / (t * (R 0 0) ^ 2)) * ((w0 : ℝ) + (-ξ 0)) ^ 2) *
            Real.exp (-Real.pi / t * dualSq (tailMat R) w' ξ')) := by
        ext w'
        dsimp only [f]
        rw [dualSq_succ R w0 w' ξ, mul_add, Real.exp_add]
        congr 2
        field_simp [ht.ne', hR0.ne']
        ring
      rw [heq']
      refine ⟨hIH.1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hIH.2 (Real.exp_pos _).le
    have h1d := shiftGauss_summable_and_le ha (-ξ 0)
    have houter : Summable (fun w0 : ℤ => ∑' w' : Fin k → ℤ, f (w0, w')) :=
      Summable.of_nonneg_of_le (fun w0 => tsum_nonneg fun w' => (Real.exp_pos _).le)
        (fun w0 => (hinner w0).2) (h1d.1.mul_right _)
    have hprod : Summable f :=
      (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨fun w0 => (hinner w0).1, houter⟩
    have hsum : Summable (fun w : Fin (k + 1) → ℤ => Real.exp (-Real.pi / t * dualSq R w ξ)) :=
      (finSuccPiEquiv k).symm.summable_iff.mp (by simpa [Function.comp_def, finSuccPiEquiv] using hprod)
    refine ⟨hsum, ?_⟩
    have htsum_eq : (∑' w : Fin (k + 1) → ℤ, Real.exp (-Real.pi / t * dualSq R w ξ)) =
        ∑' w0 : ℤ, ∑' w' : Fin k → ℤ, f (w0, w') := by
      rw [← (finSuccPiEquiv k).symm.tsum_eq]
      exact hprod.tsum_prod
    rw [htsum_eq]
    calc (∑' w0 : ℤ, ∑' w' : Fin k → ℤ, f (w0, w'))
        ≤ ∑' w0 : ℤ, Real.exp (-(Real.pi / (t * (R 0 0) ^ 2)) * ((w0 : ℝ) + (-ξ 0)) ^ 2) *
            dualGaussBound k (tailMat R) t :=
          houter.tsum_le_tsum (fun w0 => (hinner w0).2) (h1d.1.mul_right _)
      _ = (∑' w0 : ℤ, Real.exp (-(Real.pi / (t * (R 0 0) ^ 2)) * ((w0 : ℝ) + (-ξ 0)) ^ 2)) *
            dualGaussBound k (tailMat R) t :=
          tsum_mul_right
      _ ≤ shiftGaussBound (Real.pi / (t * (R 0 0) ^ 2)) * dualGaussBound k (tailMat R) t :=
          mul_le_mul_of_nonneg_right h1d.2 (dualGaussBound_nonneg k (tailMat R) t)
      _ = dualGaussBound (k + 1) R t := rfl

private theorem norm_cexp_real_add_imag (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
  rw [Complex.norm_exp]
  simp

private theorem complex_gauss_exponent_id {R0 t s0 w0 ξ0 : ℂ} (hR0 : R0 ≠ 0) (ht : t ≠ 0) :
    -(Real.pi : ℂ) * t * s0 ^ 2 +
      -(Real.pi : ℂ) / (t * R0 ^ 2) * (w0 + Complex.I * (-t * R0 * s0 + ξ0 * Complex.I)) ^ 2 =
    -(Real.pi : ℂ) / t * ((w0 - ξ0) / R0) ^ 2 +
      2 * (Real.pi : ℂ) * s0 * ((w0 - ξ0) / R0) * Complex.I := by
  have h1 : w0 + Complex.I * (-t * R0 * s0 + ξ0 * Complex.I) =
      (w0 - ξ0) - Complex.I * (t * R0 * s0) := by
    linear_combination (ξ0 : ℂ) * Complex.I_sq
  rw [h1]
  have h2 : ((w0 - ξ0) - Complex.I * (t * R0 * s0)) ^ 2 =
      (w0 - ξ0) ^ 2 - 2 * Complex.I * (w0 - ξ0) * (t * R0 * s0) - (t * R0 * s0) ^ 2 := by
    linear_combination (t * R0 * s0) ^ 2 * Complex.I_sq
  rw [h2]
  field_simp [hR0, ht]
  ring

/-- Complex `d`-dimensional shifted and phased Gaussian Poisson summation for any upper-triangular `R`. -/
theorem complex_tsum_gaussian_upperTriangular :
    ∀ (d : Nat) (R : Fin d → Fin d → ℝ),
      (∀ i j, j < i → R i j = 0) → (∀ i, 0 < R i i) →
      ∀ {t : ℝ}, 0 < t → ∀ (c ξ : Fin d → ℝ),
        (∑' v : Fin d → ℤ,
          Complex.exp (((-Real.pi * t * primalSq R v c : ℝ) : ℂ) +
            ((2 * Real.pi * ∑ j : Fin d, ξ j * (v j : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (1 / (((∏ i : Fin d, R i i) * t ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
          ∑' w : Fin d → ℤ,
            Complex.exp (((-Real.pi / t * dualSq R w ξ : ℝ) : ℂ) +
              ((2 * Real.pi * ∑ i : Fin d, c i * dualCoord d R w ξ i : ℝ) : ℂ) * Complex.I)
  | 0, R, _, _, t, ht, c, ξ => by
    rw [tsum_fin0, tsum_fin0]
    simp [primalSq, dualSq]
  | k + 1, R, hR_upper, hR_pos, t, ht, c, ξ => by
    have hR0 : 0 < R 0 0 := hR_pos 0
    have hR'_upper : ∀ i j : Fin k, j < i → tailMat R i j = 0 :=
      fun i j hij => hR_upper i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hR'_pos : ∀ i : Fin k, 0 < tailMat R i i := fun i => hR_pos i.succ
    let gL : (Fin (k + 1) → ℤ) → ℂ := fun v =>
      Complex.exp (((-Real.pi * t * primalSq R v c : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ j : Fin (k + 1), ξ j * (v j : ℝ) : ℝ) : ℂ) * Complex.I)
    let gR : (Fin (k + 1) → ℤ) → ℂ := fun w =>
      Complex.exp (((-Real.pi / t * dualSq R w ξ : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ i : Fin (k + 1), c i * dualCoord (k + 1) R w ξ i : ℝ) : ℂ) * Complex.I)
    have hsumL : Summable gL :=
      Summable.of_norm <| by
        simpa only [gL, norm_cexp_real_add_imag] using
          (primal_gaussian_summable_and_le (k + 1) R hR_upper hR_pos ht c).1
    have hsumR : Summable gR :=
      Summable.of_norm <| by
        simpa only [gR, norm_cexp_real_add_imag] using
          (dual_gaussian_summable_and_le (k + 1) R hR_pos ht ξ).1
    have hL_split : (∑' v : Fin (k + 1) → ℤ, gL v) =
        ∑' v' : Fin k → ℤ, ∑' v0 : ℤ, gL (Fin.cons v0 v') := by
      let e : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) :=
        (Equiv.prodComm (Fin k → ℤ) ℤ).trans (finSuccPiEquiv k).symm
      have he_app : ∀ q : (Fin k → ℤ) × ℤ, e q = Fin.cons q.2 q.1 := fun _ => rfl
      have hprodL : Summable (fun q : (Fin k → ℤ) × ℤ => gL (Fin.cons q.2 q.1)) :=
        e.summable_iff.mpr hsumL
      have h1 : (∑' v : Fin (k + 1) → ℤ, gL v) =
          ∑' q : (Fin k → ℤ) × ℤ, gL (Fin.cons q.2 q.1) := (e.tsum_eq gL).symm
      rw [h1]
      exact hprodL.tsum_prod
    have hinner_1d : ∀ v' : Fin k → ℤ,
        (∑' v0 : ℤ, gL (Fin.cons v0 v')) =
          (1 / (((R 0 0 * t ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) *
            ∑' w0 : ℤ,
              Complex.exp (((-Real.pi / t * (((w0 : ℝ) - ξ 0) / R 0 0) ^ 2 : ℝ) : ℂ) +
                ((2 * Real.pi * c 0 * (((w0 : ℝ) - ξ 0) / R 0 0) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ) : ℝ) : ℂ) +
                ((2 * Real.pi * ∑ j : Fin k,
                  (ξ j.succ + R 0 j.succ * (((w0 : ℝ) - ξ 0) / R 0 0)) * (v' j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro v'
      let s0 : ℝ := ∑ j : Fin k, R 0 j.succ * (v' j : ℝ) + c 0
      let a : ℂ := ((t * (R 0 0) ^ 2 : ℝ) : ℂ)
      let b : ℂ := ((-t * R 0 0 * s0 : ℝ) : ℂ) + ((ξ 0 : ℝ) : ℂ) * Complex.I
      have ha_re : 0 < a.re := by
        dsimp only [a]
        rw [Complex.ofReal_re]
        exact mul_pos ht (sq_pos_of_pos hR0)
      have h1d := Complex.tsum_exp_neg_quadratic ha_re b
      let K : ℂ := Complex.exp (((-Real.pi * t * s0 ^ 2 - Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ) : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ j : Fin k, ξ j.succ * (v' j : ℝ) : ℝ) : ℂ) * Complex.I)
      have hfac : ∀ v0 : ℤ,
          gL (Fin.cons v0 v') = K * Complex.exp (-↑Real.pi * a * (v0 : ℂ) ^ 2 + 2 * ↑Real.pi * b * (v0 : ℂ)) := by
        intro v0
        dsimp only [gL, K, a, b]
        rw [← Complex.exp_add]
        congr 1
        rw [primalSq_succ R hR_upper v0 v' c, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        dsimp only [s0]
        push_cast
        ring
      simp_rw [hfac, tsum_mul_left, h1d]
      have ha_sqrt : a ^ (1 / 2 : ℂ) = (((R 0 0 * t ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) := by
        have hpos : 0 ≤ t * (R 0 0) ^ 2 := by positivity
        dsimp only [a]
        rw [show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by norm_num]
        rw [← Complex.ofReal_cpow hpos]
        congr 1
        rw [Real.mul_rpow ht.le (sq_nonneg _)]
        have hsq : ((R 0 0) ^ 2) ^ ((1 : ℝ) / 2) = R 0 0 := by
          rw [← Real.rpow_natCast (R 0 0) 2, ← Real.rpow_mul hR0.le]
          norm_num
        rw [hsq, mul_comm]
      rw [ha_sqrt, mul_left_comm, ← tsum_mul_left]
      refine congrArg ((1 / (((R 0 0 * t ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) * ·) ?_
      refine tsum_congr fun w0 => ?_
      dsimp only [K, a, b]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hR0c : ((R 0 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
      have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hexp := complex_gauss_exponent_id (R0 := (R 0 0 : ℂ)) (t := (t : ℂ))
        (s0 := (s0 : ℂ)) (w0 := (w0 : ℂ)) (ξ0 := (ξ 0 : ℂ)) hR0c htc
      let X : ℝ := ∑ j : Fin k, R 0 j.succ * (v' j : ℝ)
      let Y : ℝ := ∑ j : Fin k, ξ j.succ * (v' j : ℝ)
      let P : ℝ := primalSq (tailMat R) v' (fun i => c i.succ)
      have hsum_split :
          (∑ j : Fin k, (ξ j.succ + R 0 j.succ * (((w0 : ℝ) - ξ 0) / R 0 0)) * (v' j : ℝ)) =
          Y + (((w0 : ℝ) - ξ 0) / R 0 0) * X := by
        dsimp only [X, Y]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hs0c : (s0 : ℂ) = (X : ℂ) + (c 0 : ℂ) := by
        change ((X + c 0 : ℝ) : ℂ) = (X : ℂ) + (c 0 : ℂ)
        exact Complex.ofReal_add X (c 0)
      rw [hsum_split]
      change (((-Real.pi * t * s0 ^ 2 - Real.pi * t * P : ℝ) : ℂ) + ((2 * Real.pi * Y : ℝ) : ℂ) * Complex.I) +
          (-↑Real.pi / ((t * (R 0 0) ^ 2 : ℝ) : ℂ) *
            ((w0 : ℂ) + Complex.I * (((-t * R 0 0 * s0 : ℝ) : ℂ) + ((ξ 0 : ℝ) : ℂ) * Complex.I)) ^ 2) =
        (((-Real.pi / t * (((w0 : ℝ) - ξ 0) / R 0 0) ^ 2 : ℝ) : ℂ) +
            ((2 * Real.pi * c 0 * (((w0 : ℝ) - ξ 0) / R 0 0) : ℝ) : ℂ) * Complex.I) +
          (((-Real.pi * t * P : ℝ) : ℂ) +
            ((2 * Real.pi * (Y + (((w0 : ℝ) - ξ 0) / R 0 0) * X) : ℝ) : ℂ) * Complex.I)
      push_cast
      have hstep :
          -(Real.pi : ℂ) * (t : ℂ) * (s0 : ℂ) ^ 2 - (Real.pi : ℂ) * (t : ℂ) * (P : ℂ) +
              2 * (Real.pi : ℂ) * (Y : ℂ) * Complex.I +
            -(Real.pi : ℂ) / ((t : ℂ) * (R 0 0 : ℂ) ^ 2) *
              ((w0 : ℂ) + Complex.I * (-(t : ℂ) * (R 0 0 : ℂ) * (s0 : ℂ) + (ξ 0 : ℂ) * Complex.I)) ^ 2 =
          (-(Real.pi : ℂ) * (t : ℂ) * (s0 : ℂ) ^ 2 +
            -(Real.pi : ℂ) / ((t : ℂ) * (R 0 0 : ℂ) ^ 2) *
              ((w0 : ℂ) + Complex.I * (-(t : ℂ) * (R 0 0 : ℂ) * (s0 : ℂ) + (ξ 0 : ℂ) * Complex.I)) ^ 2) -
            (Real.pi : ℂ) * (t : ℂ) * (P : ℂ) + 2 * (Real.pi : ℂ) * (Y : ℂ) * Complex.I := by ring
      rw [hstep, hexp, hs0c]
      ring
    let F : (Fin k → ℤ) × ℤ → ℂ := fun q =>
      Complex.exp (((-Real.pi / t * (((q.2 : ℝ) - ξ 0) / R 0 0) ^ 2 : ℝ) : ℂ) +
        ((2 * Real.pi * c 0 * (((q.2 : ℝ) - ξ 0) / R 0 0) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-Real.pi * t * primalSq (tailMat R) q.1 (fun i => c i.succ) : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ j : Fin k,
          (ξ j.succ + R 0 j.succ * (((q.2 : ℝ) - ξ 0) / R 0 0)) * (q.1 j : ℝ) : ℝ) : ℂ) * Complex.I)
    have hF_sum : Summable F := by
      refine Summable.of_norm ?_
      have hnorm : ∀ q : (Fin k → ℤ) × ℤ,
          ‖F q‖ = Real.exp (-Real.pi * t * primalSq (tailMat R) q.1 (fun i => c i.succ)) *
                  Real.exp (-(Real.pi / (t * (R 0 0) ^ 2)) * ((q.2 : ℝ) + (-ξ 0)) ^ 2) := by
        intro q
        dsimp only [F]
        rw [norm_mul, norm_cexp_real_add_imag, norm_cexp_real_add_imag, mul_comm]
        congr 2
        field_simp [ht.ne', hR0.ne']
        ring
      simp_rw [hnorm]
      have h1 := (primal_gaussian_summable_and_le k (tailMat R) hR'_upper hR'_pos ht (fun i => c i.succ)).1
      have h2 := (shiftGauss_summable_and_le (a := Real.pi / (t * (R 0 0) ^ 2)) (by positivity) (-ξ 0)).1
      exact h1.mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    rw [hL_split]
    simp_rw [hinner_1d, tsum_mul_left]
    change (1 / (((R 0 0 * t ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) * (∑' v' : Fin k → ℤ, ∑' w0 : ℤ, F (v', w0)) = _
    have hF_comm : (∑' v' : Fin k → ℤ, ∑' w0 : ℤ, F (v', w0)) = ∑' w0 : ℤ, ∑' v' : Fin k → ℤ, F (v', w0) := by
      rw [← hF_sum.tsum_prod]
      have hswap : Summable (fun p : ℤ × (Fin k → ℤ) => F (p.2, p.1)) :=
        (Equiv.prodComm ℤ (Fin k → ℤ)).summable_iff.mpr hF_sum
      rw [← hswap.tsum_prod]
      exact ((Equiv.prodComm ℤ (Fin k → ℤ)).tsum_eq F).symm
    rw [hF_comm]
    have hIH_step : ∀ w0 : ℤ,
        (∑' v' : Fin k → ℤ, F (v', w0)) =
          (1 / (((∏ i : Fin k, tailMat R i i) * t ^ ((k : ℝ) / 2) : ℝ) : ℂ)) *
            ∑' w' : Fin k → ℤ, gR (Fin.cons w0 w') := by
      intro w0
      let y0 : ℝ := ((w0 : ℝ) - ξ 0) / R 0 0
      let ξ' : Fin k → ℝ := fun j => ξ j.succ + R 0 j.succ * y0
      let A : ℂ := Complex.exp (((-Real.pi / t * y0 ^ 2 : ℝ) : ℂ) +
        ((2 * Real.pi * c 0 * y0 : ℝ) : ℂ) * Complex.I)
      have hF_eq : (fun v' => F (v', w0)) = fun v' =>
          A * Complex.exp (((-Real.pi * t * primalSq (tailMat R) v' (fun i => c i.succ) : ℝ) : ℂ) +
            ((2 * Real.pi * ∑ j : Fin k, ξ' j * (v' j : ℝ) : ℝ) : ℂ) * Complex.I) := rfl
      rw [hF_eq, tsum_mul_left]
      rw [complex_tsum_gaussian_upperTriangular k (tailMat R) hR'_upper hR'_pos ht (fun i => c i.succ) ξ']
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun w' => ?_
      dsimp only [A, gR]
      rw [← Complex.exp_add]
      congr 1
      rw [dualSq_succ R w0 w' ξ]
      have hsum_c : (∑ i : Fin (k + 1), c i * dualCoord (k + 1) R (Fin.cons w0 w') ξ i) =
          c 0 * y0 + ∑ i : Fin k, c i.succ * dualCoord k (tailMat R) w' ξ' i := by
        rw [Fin.sum_univ_succ]
        simp [dualCoord, y0, ξ']
      rw [hsum_c]
      dsimp only [y0, ξ']
      push_cast
      ring
    simp_rw [hIH_step, tsum_mul_left]
    have hR_split : (∑' w0 : ℤ, ∑' w' : Fin k → ℤ, gR (Fin.cons w0 w')) =
        ∑' w : Fin (k + 1) → ℤ, gR w := by
      have hprodR : Summable (fun p : ℤ × (Fin k → ℤ) => gR (Fin.cons p.1 p.2)) :=
        (finSuccPiEquiv k).symm.summable_iff.mpr hsumR
      rw [← hprodR.tsum_prod]
      exact (finSuccPiEquiv k).symm.tsum_eq gR
    rw [hR_split, ← mul_assoc]
    congr 1
    rw [one_div_mul_one_div]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Fin.prod_univ_succ]
    have hpow : t ^ (((k + 1 : Nat) : ℝ) / 2) = t ^ ((1 : ℝ) / 2) * t ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      congr 1; push_cast; ring
    rw [hpow]
    dsimp only [tailMat]
    ring

/-- Real `d`-dimensional Gaussian Poisson summation for any upper-triangular `R`. -/
theorem gaussian_poisson_upperTriangular {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {t : ℝ} (ht : 0 < t) :
    (∑' v : Fin d → ℤ, Real.exp (-Real.pi * t * primalSq R v 0)) =
      (1 / ((∏ i : Fin d, R i i) * t ^ ((d : ℝ) / 2))) *
        (∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * dualSq R w 0)) := by
  have hC := complex_tsum_gaussian_upperTriangular d R hR_upper hR_pos ht 0 0
  have hL : (∑' v : Fin d → ℤ,
      Complex.exp (((-Real.pi * t * primalSq R v 0 : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ j : Fin d, (0 : Fin d → ℝ) j * (v j : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((∑' v : Fin d → ℤ, Real.exp (-Real.pi * t * primalSq R v 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun v => ?_
    simp [Complex.ofReal_exp]
  have hR : (∑' w : Fin d → ℤ,
      Complex.exp (((-Real.pi / t * dualSq R w 0 : ℝ) : ℂ) +
        ((2 * Real.pi * ∑ i : Fin d, (0 : Fin d → ℝ) i * dualCoord d R w 0 i : ℝ) : ℂ) * Complex.I)) =
      ((∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * dualSq R w 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun w => ?_
    simp [Complex.ofReal_exp]
  rw [hL, hR] at hC
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_div, Complex.ofReal_mul] using hC)

/-! ## Section 3: Generalized Laguerre Polynomials, Generating Function & Eigenfunction Theorem -/

/-- Generalized Laguerre polynomial `L_k^{(α)}(x) = ∑_{j=0}^k (-x)^j / j! * C(α + k, k - j)`. -/
noncomputable def laguerrePoly (α : ℝ) (k : Nat) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((-x) ^ j / (j.factorial : ℝ)) * Ring.choose (α + (k : ℝ)) (k - j)

private theorem ringChoose_nonneg_of_ge : ∀ (m : Nat) (x : ℝ), ((m : ℝ) - 1 ≤ x) → 0 ≤ Ring.choose x m
  | 0, _, _ => by simp [Ring.choose]
  | m + 1, x, hx => by
    have hsmul := Ring.choose_smul_choose x (Nat.le_succ m)
    have hch : Nat.choose (m + 1) m = m + 1 := Nat.choose_succ_self_right m
    have hsub : m.succ - m = 1 := by omega
    rw [hch, hsub, Ring.choose_one_right, nsmul_eq_mul] at hsmul
    have hprev : 0 ≤ Ring.choose x m := ringChoose_nonneg_of_ge m x (by push_cast at hx; linarith)
    have hfac : 0 ≤ x - (m : ℝ) := by push_cast at hx; linarith
    have hpos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
    have hprod : 0 ≤ ((m + 1 : Nat) : ℝ) * Ring.choose x (m + 1) := by
      rw [hsmul]; exact mul_nonneg hprev hfac
    exact nonneg_of_mul_nonneg_right hprod hpos

private theorem one_div_one_sub_rpow_hasSum {a z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : Nat => Ring.choose (a + (m : ℝ) - 1) m * z ^ m) (1 / (1 - z) ^ a) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a
  have hball : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hz
  have hs := hps.hasSum hball
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hs

private theorem real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : Nat => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

/-- Generating function of `L_k^{(α)}(x)` for `α + 1 > 0`, `x ≥ 0`, `|z| < 1`. -/
theorem laguerre_genfun {α x z : ℝ} (hα : 0 < α + 1) (hx : 0 ≤ x) (hz : |z| < 1) :
    HasSum (fun k : Nat => laguerrePoly α k x * z ^ k)
      ((1 / (1 - z) ^ (α + 1)) * Real.exp (-x * z / (1 - z))) ∧
    (∑' k : Nat, |laguerrePoly α k x| * |z| ^ k) ≤
      (1 / (1 - |z|) ^ (α + 1)) * Real.exp (x * |z| / (1 - |z|)) ∧
    Summable (fun k : Nat => |laguerrePoly α k x| * |z| ^ k) := by
  have h1z : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have h1az : 0 < 1 - |z| := by linarith
  let T : Nat × Nat → ℝ := fun p =>
    ((-x) ^ p.1 / (p.1.factorial : ℝ)) * Ring.choose (α + (p.1 : ℝ) + (p.2 : ℝ)) p.2 * z ^ (p.1 + p.2)
  let Tabs : Nat × Nat → ℝ := fun p =>
    (x ^ p.1 / (p.1.factorial : ℝ)) * Ring.choose (α + (p.1 : ℝ) + (p.2 : ℝ)) p.2 * |z| ^ (p.1 + p.2)
  have hch_nn : ∀ p : Nat × Nat, 0 ≤ Ring.choose (α + (p.1 : ℝ) + (p.2 : ℝ)) p.2 := fun p =>
    ringChoose_nonneg_of_ge p.2 (α + (p.1 : ℝ) + (p.2 : ℝ)) (by
      have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      linarith)
  have hTabs_nn : ∀ p, 0 ≤ Tabs p := fun p =>
    mul_nonneg (mul_nonneg (by positivity) (hch_nn p)) (by positivity)
  have hT_le_abs : ∀ p, |T p| ≤ Tabs p := by
    intro p
    dsimp only [T, Tabs]
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.1.factorial), abs_pow, abs_of_nonneg (hch_nn p)]
  have hTabs_inner : ∀ j : Nat,
      HasSum (fun m : Nat => Tabs (j, m))
        ((1 / (1 - |z|) ^ (α + 1)) * ((x * |z| / (1 - |z|)) ^ j / (j.factorial : ℝ))) := by
    intro j
    have hbin := one_div_one_sub_rpow_hasSum (a := α + 1 + (j : ℝ)) (z := |z|) (by simpa using hz)
    have hmul := hbin.mul_left ((x ^ j / (j.factorial : ℝ)) * |z| ^ j)
    convert hmul using 1
    · ext m; dsimp only [Tabs]
      have harg : α + 1 + (j : ℝ) + (m : ℝ) - 1 = α + (j : ℝ) + (m : ℝ) := by ring
      rw [harg, pow_add]; ring
    · have hrp : (1 - |z|) ^ (α + 1 + (j : ℝ)) = (1 - |z|) ^ (α + 1) * (1 - |z|) ^ j := by
        rw [Real.rpow_add h1az, Real.rpow_natCast]
      rw [hrp, div_pow, mul_pow]
      field_simp [h1az.ne', (Real.rpow_pos_of_pos h1az (α + 1)).ne']
  have hTabs_outer :
      HasSum (fun j : Nat => (1 / (1 - |z|) ^ (α + 1)) * ((x * |z| / (1 - |z|)) ^ j / (j.factorial : ℝ)))
        ((1 / (1 - |z|) ^ (α + 1)) * Real.exp (x * |z| / (1 - |z|))) :=
    (real_hasSum_pow_div_factorial (x * |z| / (1 - |z|))).mul_left (1 / (1 - |z|) ^ (α + 1))
  have hTabs_sum : Summable Tabs :=
    (summable_prod_of_nonneg hTabs_nn).mpr
      ⟨fun j => (hTabs_inner j).summable,
        by simpa only [fun j => (hTabs_inner j).tsum_eq] using hTabs_outer.summable⟩
  have hTabs_tsum : (∑' p : Nat × Nat, Tabs p) =
      (1 / (1 - |z|) ^ (α + 1)) * Real.exp (x * |z| / (1 - |z|)) := by
    rw [hTabs_sum.tsum_prod]
    simp_rw [(hTabs_inner _).tsum_eq]
    exact hTabs_outer.tsum_eq
  have hT_sum : Summable T :=
    Summable.of_norm_bounded hTabs_sum (fun p => by simpa [Real.norm_eq_abs] using hT_le_abs p)
  have hT_inner : ∀ j : Nat,
      HasSum (fun m : Nat => T (j, m))
        ((1 / (1 - z) ^ (α + 1)) * ((-x * z / (1 - z)) ^ j / (j.factorial : ℝ))) := by
    intro j
    have hbin := one_div_one_sub_rpow_hasSum (a := α + 1 + (j : ℝ)) (z := z) hz
    have hmul := hbin.mul_left (((-x) ^ j / (j.factorial : ℝ)) * z ^ j)
    convert hmul using 1
    · ext m; dsimp only [T]
      have harg : α + 1 + (j : ℝ) + (m : ℝ) - 1 = α + (j : ℝ) + (m : ℝ) := by ring
      rw [harg, pow_add]; ring
    · have hrp : (1 - z) ^ (α + 1 + (j : ℝ)) = (1 - z) ^ (α + 1) * (1 - z) ^ j := by
        rw [Real.rpow_add h1z, Real.rpow_natCast]
      rw [hrp, div_pow, mul_pow]
      field_simp [h1z.ne', (Real.rpow_pos_of_pos h1z (α + 1)).ne']
  have hT_tsum : (∑' p : Nat × Nat, T p) = (1 / (1 - z) ^ (α + 1)) * Real.exp (-x * z / (1 - z)) := by
    rw [hT_sum.tsum_prod]
    simp_rw [(hT_inner _).tsum_eq]
    exact ((real_hasSum_pow_div_factorial (-x * z / (1 - z))).mul_left (1 / (1 - z) ^ (α + 1))).tsum_eq
  let diagEquiv : (Σ k : Nat, Fin (k + 1)) ≃ Nat × Nat :=
    { toFun := fun ⟨k, j⟩ => (j.val, k - j.val)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨k, j⟩ => by
        have hk : j.val + (k - j.val) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)
        refine Sigma.ext hk ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr rfl
      right_inv := fun p => by ext <;> simp }
  have hT_sig : Summable (fun s : Σ k : Nat, Fin (k + 1) => T (diagEquiv s)) :=
    diagEquiv.summable_iff.mpr hT_sum
  have hTabs_sig : Summable (fun s : Σ k : Nat, Fin (k + 1) => Tabs (diagEquiv s)) :=
    diagEquiv.summable_iff.mpr hTabs_sum
  have hdiag_T : ∀ k : Nat, (∑ j : Fin (k + 1), T (diagEquiv ⟨k, j⟩)) = laguerrePoly α k x * z ^ k := by
    intro k
    unfold laguerrePoly
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((-x) ^ j.val / (j.val.factorial : ℝ)) *
        Ring.choose (α + (j.val : ℝ) + ((k - j.val : Nat) : ℝ)) (k - j.val) *
        z ^ (j.val + (k - j.val)) = _
    have hk : j.val + (k - j.val) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)
    have hkR : α + (j.val : ℝ) + ((k - j.val : Nat) : ℝ) = α + (k : ℝ) := by
      have : (j.val : ℝ) + ((k - j.val : Nat) : ℝ) = (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hk, hkR]
  have hdiag_abs_le : ∀ k : Nat,
      |laguerrePoly α k x| * |z| ^ k ≤ ∑ j : Fin (k + 1), Tabs (diagEquiv ⟨k, j⟩) := by
    intro k
    have h1 : |laguerrePoly α k x| * |z| ^ k = |laguerrePoly α k x * z ^ k| := by
      rw [abs_mul, abs_pow]
    rw [h1, ← hdiag_T k]
    calc |∑ j : Fin (k + 1), T (diagEquiv ⟨k, j⟩)|
        ≤ ∑ j : Fin (k + 1), |T (diagEquiv ⟨k, j⟩)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), Tabs (diagEquiv ⟨k, j⟩) := Finset.sum_le_sum fun j _ => hT_le_abs _
  have hT_k_sum : Summable (fun k : Nat => laguerrePoly α k x * z ^ k) := by
    have h1 := hT_sig.sigma
    simpa only [tsum_fintype, hdiag_T] using h1
  have hT_k_tsum : (∑' k : Nat, laguerrePoly α k x * z ^ k) =
      (1 / (1 - z) ^ (α + 1)) * Real.exp (-x * z / (1 - z)) := by
    rw [← hT_tsum, ← diagEquiv.tsum_eq T, hT_sig.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    simp only [tsum_fintype, hdiag_T]
  have hTabs_k_sum : Summable (fun k : Nat => ∑ j : Fin (k + 1), Tabs (diagEquiv ⟨k, j⟩)) := by
    have h1 := hTabs_sig.sigma
    simpa only [tsum_fintype] using h1
  have hTabs_k_tsum : (∑' k : Nat, ∑ j : Fin (k + 1), Tabs (diagEquiv ⟨k, j⟩)) =
      (1 / (1 - |z|) ^ (α + 1)) * Real.exp (x * |z| / (1 - |z|)) := by
    rw [← hTabs_tsum, ← diagEquiv.tsum_eq Tabs, hTabs_sig.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    simp only [tsum_fintype]
  have habs_sum : Summable (fun k : Nat => |laguerrePoly α k x| * |z| ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdiag_abs_le hTabs_k_sum
  refine ⟨hT_k_tsum ▸ hT_k_sum.hasSum, ?_, habs_sum⟩
  rw [← hTabs_k_tsum]
  exact habs_sum.tsum_le_tsum hdiag_abs_le hTabs_k_sum

/-- Elementary power-series coefficient uniqueness on `(0, r]`. -/
private theorem power_series_coeff_eq {A B : Nat → ℝ} {r : ℝ} (hr : 0 < r)
    (hA : Summable (fun k => |A k| * r ^ k))
    (hB : Summable (fun k => |B k| * r ^ k))
    (heq : ∀ z : ℝ, 0 < z → z ≤ r → (∑' k, A k * z ^ k) = ∑' k, B k * z ^ k) :
    ∀ k : Nat, A k = B k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let D : Nat → ℝ := fun n => A n - B n
    have hD_sum : Summable (fun n => |D n| * r ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hA.add hB)
      calc |A n - B n| * r ^ n
          ≤ (|A n| + |B n|) * r ^ n := mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ = |A n| * r ^ n + |B n| * r ^ n := add_mul _ _ _
    have hD_zero_lt : ∀ j < k, D j = 0 := fun j hj => sub_eq_zero.mpr (ih j hj)
    have htail_sum : Summable (fun m => |D (k + 1 + m)| * r ^ m) := by
      have hshift : Summable (fun m => |D (m + (k + 1))| * r ^ (m + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hD_sum
      have hrk : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
      have hdiv := hshift.mul_right ((r ^ (k + 1))⁻¹)
      refine hdiv.congr fun m => ?_
      rw [add_comm m (k + 1), pow_add]
      field_simp [hrk]
    let M : ℝ := ∑' m, |D (k + 1 + m)| * r ^ m
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => by positivity
    have hbound : ∀ z : ℝ, 0 < z → z ≤ r → |D k| ≤ z * M := by
      intro z hz0 hzr
      have hAz : Summable (fun n => A n * z ^ n) :=
        Summable.of_norm_bounded hA fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr n) (abs_nonneg _)
      have hBz : Summable (fun n => B n * z ^ n) :=
        Summable.of_norm_bounded hB fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr n) (abs_nonneg _)
      have hDz : Summable (fun n => D n * z ^ n) := by
        simpa [D, sub_mul] using hAz.sub hBz
      have hDz_zero : (∑' n, D n * z ^ n) = 0 := by
        have : (fun n => D n * z ^ n) = fun n => A n * z ^ n - B n * z ^ n := by
          ext n; simp [D, sub_mul]
        rw [this, hAz.tsum_sub hBz, heq z hz0 hzr, sub_self]
      rw [← hDz.sum_add_tsum_nat_add (k + 1)] at hDz_zero
      have hhead : (∑ j ∈ Finset.range (k + 1), D j * z ^ j) = D k * z ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : (∑ j ∈ Finset.range k, D j * z ^ j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hD_zero_lt j (Finset.mem_range.mp hj), zero_mul]
        rw [hzero, zero_add]
      rw [hhead] at hDz_zero
      have htail_eq : (∑' m, D (m + (k + 1)) * z ^ (m + (k + 1))) =
          z ^ (k + 1) * ∑' m, D (k + 1 + m) * z ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [add_comm m (k + 1), pow_add]; ring
      rw [htail_eq] at hDz_zero
      have hzk_pos : 0 < z ^ k := pow_pos hz0 k
      have hDk_eq : D k = -(z * ∑' m, D (k + 1 + m) * z ^ m) := by
        have hfac : z ^ k * (D k + z * ∑' m, D (k + 1 + m) * z ^ m) = 0 := by
          rw [← hDz_zero, pow_succ]; ring
        have := (mul_eq_zero.mp hfac).resolve_left hzk_pos.ne'
        linarith
      have htz_sum : Summable (fun m => D (k + 1 + m) * z ^ m) :=
        Summable.of_norm_bounded htail_sum fun m => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr m) (abs_nonneg _)
      have habs_tail : |∑' m, D (k + 1 + m) * z ^ m| ≤ M := by
        have h1 := norm_tsum_le_tsum_norm htz_sum.norm
        simp only [Real.norm_eq_abs] at h1
        refine h1.trans (htz_sum.norm.tsum_le_tsum (fun m => ?_) htail_sum)
        rw [abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr m) (abs_nonneg _)
      calc |D k| = |-(z * ∑' m, D (k + 1 + m) * z ^ m)| := by rw [hDk_eq]
        _ = z * |∑' m, D (k + 1 + m) * z ^ m| := by rw [abs_neg, abs_mul, abs_of_pos hz0]
        _ ≤ z * M := mul_le_mul_of_nonneg_left habs_tail hz0.le
    have hDk0 : |D k| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let z := min r (|D k| / (2 * (M + 1)))
      have hz0 : 0 < z := lt_min hr (div_pos hpos (by linarith))
      have hzr : z ≤ r := min_le_left _ _
      have hz_le : z ≤ |D k| / (2 * (M + 1)) := min_le_right _ _
      have hb := hbound z hz0 hzr
      have hlt : z * M < |D k| := by
        have h1 : z * M ≤ (|D k| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hz_le hM_nn
        have h2 : (|D k| / (2 * (M + 1))) * M < |D k| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hDk0)

/-- Generalized Laguerre Poisson eigenfunction theorem for upper-triangular `R`. -/
theorem laguerre_poisson_upperTriangular {d : Nat} (hd : 0 < d) (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i) (k : Nat) :
    Summable (fun v : Fin d → ℤ =>
      laguerrePoly ((d : ℝ) / 2 - 1) k (2 * Real.pi * primalSq R v 0) *
        Real.exp (-Real.pi * primalSq R v 0)) ∧
    Summable (fun w : Fin d → ℤ =>
      laguerrePoly ((d : ℝ) / 2 - 1) k (2 * Real.pi * dualSq R w 0) *
        Real.exp (-Real.pi * dualSq R w 0)) ∧
    (∑' v : Fin d → ℤ,
      laguerrePoly ((d : ℝ) / 2 - 1) k (2 * Real.pi * primalSq R v 0) *
        Real.exp (-Real.pi * primalSq R v 0)) =
      ((-1 : ℝ) ^ k / (∏ i : Fin d, R i i)) *
        (∑' w : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k (2 * Real.pi * dualSq R w 0) *
            Real.exp (-Real.pi * dualSq R w 0)) := by
  let α : ℝ := (d : ℝ) / 2 - 1
  have hα : 0 < α + 1 := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    dsimp [α]; linarith
  have hα1 : α + 1 = (d : ℝ) / 2 := by dsimp [α]; ring
  let r : ℝ := 1 / 4
  have hr_pos : 0 < r := by norm_num
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  have hjoint_primal : ∀ z : ℝ, |z| ≤ r →
      Summable (fun p : (Fin d → ℤ) × Nat =>
        |laguerrePoly α p.2 (2 * Real.pi * primalSq R p.1 0)| *
          Real.exp (-Real.pi * primalSq R p.1 0) * |z| ^ p.2) := by
    intro z hz
    have hz1 : |z| < 1 := lt_of_le_of_lt hz (by norm_num [r])
    have ht_pos : 0 < (1 - 3 * |z|) / (1 - |z|) := by
      have h1 : 0 < 1 - |z| := by linarith
      have h2 : 0 < 1 - 3 * |z| := by linarith [show |z| ≤ 1 / 4 from hz]
      exact div_pos h2 h1
    have hG := (primal_gaussian_summable_and_le d R hR_upper hR_pos ht_pos 0).1
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨?_, ?_⟩
    · intro v
      have hsq : 0 ≤ 2 * Real.pi * primalSq R v 0 := by
        have : 0 ≤ primalSq R v 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hlg := (laguerre_genfun hα hsq hz1).2.2
      exact (hlg.mul_right (Real.exp (-Real.pi * primalSq R v 0))).congr fun n => by ring
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun v => ?_)
        (hG.mul_left (1 / (1 - |z|) ^ (α + 1)))
      have hsq : 0 ≤ 2 * Real.pi * primalSq R v 0 := by
        have : 0 ≤ primalSq R v 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hlg := (laguerre_genfun hα hsq hz1).2.1
      have hrew : (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * primalSq R v 0)| *
          Real.exp (-Real.pi * primalSq R v 0) * |z| ^ n) =
          (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * primalSq R v 0)| * |z| ^ n) *
            Real.exp (-Real.pi * primalSq R v 0) := by
        rw [← tsum_mul_right]
        refine tsum_congr fun n => by ring
      rw [hrew]
      calc (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * primalSq R v 0)| * |z| ^ n) *
            Real.exp (-Real.pi * primalSq R v 0)
          ≤ ((1 / (1 - |z|) ^ (α + 1)) * Real.exp (2 * Real.pi * primalSq R v 0 * |z| / (1 - |z|))) *
            Real.exp (-Real.pi * primalSq R v 0) :=
            mul_le_mul_of_nonneg_right hlg (Real.exp_pos _).le
        _ = (1 / (1 - |z|) ^ (α + 1)) *
            Real.exp (-Real.pi * ((1 - 3 * |z|) / (1 - |z|)) * primalSq R v 0) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            have h1az : 1 - |z| ≠ 0 := by linarith
            field_simp [h1az]; ring
  have hjoint_dual : ∀ z : ℝ, |z| ≤ r →
      Summable (fun p : (Fin d → ℤ) × Nat =>
        |laguerrePoly α p.2 (2 * Real.pi * dualSq R p.1 0)| *
          Real.exp (-Real.pi * dualSq R p.1 0) * |z| ^ p.2) := by
    intro z hz
    have hz1 : |z| < 1 := lt_of_le_of_lt hz (by norm_num [r])
    have ht_pos : 0 < (1 - |z|) / (1 - 3 * |z|) := by
      have h1 : 0 < 1 - |z| := by linarith
      have h2 : 0 < 1 - 3 * |z| := by linarith [show |z| ≤ 1 / 4 from hz]
      exact div_pos h1 h2
    have hG := (dual_gaussian_summable_and_le d R hR_pos ht_pos 0).1
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨?_, ?_⟩
    · intro w
      have hsq : 0 ≤ 2 * Real.pi * dualSq R w 0 := by
        have : 0 ≤ dualSq R w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hlg := (laguerre_genfun hα hsq hz1).2.2
      exact (hlg.mul_right (Real.exp (-Real.pi * dualSq R w 0))).congr fun n => by ring
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun w => ?_)
        (hG.mul_left (1 / (1 - |z|) ^ (α + 1)))
      have hsq : 0 ≤ 2 * Real.pi * dualSq R w 0 := by
        have : 0 ≤ dualSq R w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hlg := (laguerre_genfun hα hsq hz1).2.1
      have hrew : (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * dualSq R w 0)| *
          Real.exp (-Real.pi * dualSq R w 0) * |z| ^ n) =
          (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * dualSq R w 0)| * |z| ^ n) *
            Real.exp (-Real.pi * dualSq R w 0) := by
        rw [← tsum_mul_right]
        refine tsum_congr fun n => by ring
      rw [hrew]
      calc (∑' n : Nat, |laguerrePoly α n (2 * Real.pi * dualSq R w 0)| * |z| ^ n) *
            Real.exp (-Real.pi * dualSq R w 0)
          ≤ ((1 / (1 - |z|) ^ (α + 1)) * Real.exp (2 * Real.pi * dualSq R w 0 * |z| / (1 - |z|))) *
            Real.exp (-Real.pi * dualSq R w 0) :=
            mul_le_mul_of_nonneg_right hlg (Real.exp_pos _).le
        _ = (1 / (1 - |z|) ^ (α + 1)) *
            Real.exp (-Real.pi / ((1 - |z|) / (1 - 3 * |z|)) * dualSq R w 0) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            have h1az : 1 - |z| ≠ 0 := by linarith
            have h3az : 1 - 3 * |z| ≠ 0 := by linarith [show |z| ≤ 1 / 4 from hz]
            field_simp [h1az, h3az]; ring
  have hjp_swap : Summable (fun q : Nat × (Fin d → ℤ) =>
      |laguerrePoly α q.1 (2 * Real.pi * primalSq R q.2 0)| *
        Real.exp (-Real.pi * primalSq R q.2 0) * r ^ q.1) := by
    have h1 := (Equiv.prodComm Nat (Fin d → ℤ)).summable_iff.mpr (hjoint_primal r (by simp [r]))
    refine h1.congr fun q => ?_
    simp [abs_of_pos hr_pos]
  have hjd_swap : Summable (fun q : Nat × (Fin d → ℤ) =>
      |laguerrePoly α q.1 (2 * Real.pi * dualSq R q.2 0)| *
        Real.exp (-Real.pi * dualSq R q.2 0) * r ^ q.1) := by
    have h1 := (Equiv.prodComm Nat (Fin d → ℤ)).summable_iff.mpr (hjoint_dual r (by simp [r]))
    refine h1.congr fun q => ?_
    simp [abs_of_pos hr_pos]
  have hprimal_k : ∀ n : Nat, Summable (fun v : Fin d → ℤ =>
      laguerrePoly α n (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) := by
    intro n
    have hfac : Summable (fun v : Fin d → ℤ =>
        |laguerrePoly α n (2 * Real.pi * primalSq R v 0)| *
          Real.exp (-Real.pi * primalSq R v 0) * r ^ n) := hjp_swap.prod_factor n
    have hdiv := hfac.mul_right ((r ^ n)⁻¹)
    refine Summable.of_norm ?_
    refine hdiv.congr fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr_pos.ne'
    field_simp [hrn]
  have hdual_k : ∀ n : Nat, Summable (fun w : Fin d → ℤ =>
      laguerrePoly α n (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) := by
    intro n
    have hfac : Summable (fun w : Fin d → ℤ =>
        |laguerrePoly α n (2 * Real.pi * dualSq R w 0)| *
          Real.exp (-Real.pi * dualSq R w 0) * r ^ n) := hjd_swap.prod_factor n
    have hdiv := hfac.mul_right ((r ^ n)⁻¹)
    refine Summable.of_norm ?_
    refine hdiv.congr fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr_pos.ne'
    field_simp [hrn]
  let A : Nat → ℝ := fun n =>
    ∑' v : Fin d → ℤ, laguerrePoly α n (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)
  let B : Nat → ℝ := fun n =>
    ((-1 : ℝ) ^ n / (∏ i : Fin d, R i i)) *
      ∑' w : Fin d → ℤ, laguerrePoly α n (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)
  have hA_sum : Summable (fun n => |A n| * r ^ n) := by
    have houter : Summable (fun n : Nat => ∑' v : Fin d → ℤ,
        |laguerrePoly α n (2 * Real.pi * primalSq R v 0)| *
          Real.exp (-Real.pi * primalSq R v 0) * r ^ n) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hjp_swap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) houter
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := norm_tsum_le_tsum_norm (hprimal_k n).norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h1
  have hB_sum : Summable (fun n => |B n| * r ^ n) := by
    have houter : Summable (fun n : Nat => ∑' w : Fin d → ℤ,
        |laguerrePoly α n (2 * Real.pi * dualSq R w 0)| *
          Real.exp (-Real.pi * dualSq R w 0) * r ^ n) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hjd_swap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (houter.mul_left (1 / (∏ i : Fin d, R i i)))
    dsimp only [B]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hdet_pos,
      tsum_mul_right, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    have h1 := norm_tsum_le_tsum_norm (hdual_k n).norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h1
  have heq : ∀ z : ℝ, 0 < z → z ≤ r → (∑' n, A n * z ^ n) = ∑' n, B n * z ^ n := by
    intro z hz0 hzr
    have hz_abs : |z| ≤ r := by rwa [abs_of_pos hz0]
    have hz1 : |z| < 1 := lt_of_le_of_lt hz_abs (by norm_num [r])
    have hnz1 : |-z| < 1 := by simpa using hz1
    have h1z : 0 < 1 - z := by linarith [show z ≤ 1 / 4 from hzr]
    have h1pz : 0 < 1 + z := by linarith
    let t : ℝ := (1 + z) / (1 - z)
    have ht : 0 < t := div_pos h1pz h1z
    let Fp : (Fin d → ℤ) × Nat → ℝ := fun p =>
      laguerrePoly α p.2 (2 * Real.pi * primalSq R p.1 0) *
        Real.exp (-Real.pi * primalSq R p.1 0) * z ^ p.2
    have hFp_sum : Summable Fp :=
      Summable.of_norm_bounded (hjoint_primal z hz_abs) fun p => by
        dsimp only [Fp]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
    have hFp_comm : (∑' n : Nat, ∑' v : Fin d → ℤ, Fp (v, n)) = ∑' v : Fin d → ℤ, ∑' n : Nat, Fp (v, n) := by
      have hswap : Summable (fun q : Nat × (Fin d → ℤ) => Fp (q.2, q.1)) :=
        (Equiv.prodComm Nat (Fin d → ℤ)).summable_iff.mpr hFp_sum
      rw [← hswap.tsum_prod, ← hFp_sum.tsum_prod]
      exact (Equiv.prodComm Nat (Fin d → ℤ)).tsum_eq Fp
    have hLHS : (∑' n, A n * z ^ n) =
        (1 / (1 - z) ^ ((d : ℝ) / 2)) * ∑' v : Fin d → ℤ, Real.exp (-Real.pi * t * primalSq R v 0) := by
      have h1 : (∑' n, A n * z ^ n) = ∑' n, ∑' v : Fin d → ℤ, Fp (v, n) := by
        refine tsum_congr fun n => ?_
        dsimp only [A, Fp]; rw [← tsum_mul_right]
      rw [h1, hFp_comm, ← tsum_mul_left]
      refine tsum_congr fun v => ?_
      have hsq : 0 ≤ 2 * Real.pi * primalSq R v 0 := by
        have : 0 ≤ primalSq R v 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hlg := (laguerre_genfun hα hsq hz1).1.tsum_eq
      have hrew : (∑' n : Nat, Fp (v, n)) =
          (∑' n : Nat, laguerrePoly α n (2 * Real.pi * primalSq R v 0) * z ^ n) *
            Real.exp (-Real.pi * primalSq R v 0) := by
        rw [← tsum_mul_right]; refine tsum_congr fun n => by dsimp [Fp]; ring
      rw [hrew, hlg, hα1, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t]; field_simp [h1z.ne']; ring
    let Fd : (Fin d → ℤ) × Nat → ℝ := fun p =>
      laguerrePoly α p.2 (2 * Real.pi * dualSq R p.1 0) *
        Real.exp (-Real.pi * dualSq R p.1 0) * (-z) ^ p.2
    have hFd_sum : Summable Fd :=
      Summable.of_norm_bounded (hjoint_dual z hz_abs) fun p => by
        dsimp only [Fd]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_neg]
    have hFd_comm : (∑' n : Nat, ∑' w : Fin d → ℤ, Fd (w, n)) = ∑' w : Fin d → ℤ, ∑' n : Nat, Fd (w, n) := by
      have hswap : Summable (fun q : Nat × (Fin d → ℤ) => Fd (q.2, q.1)) :=
        (Equiv.prodComm Nat (Fin d → ℤ)).summable_iff.mpr hFd_sum
      rw [← hswap.tsum_prod, ← hFd_sum.tsum_prod]
      exact (Equiv.prodComm Nat (Fin d → ℤ)).tsum_eq Fd
    have hRHS : (∑' n, B n * z ^ n) =
        (1 / ((∏ i : Fin d, R i i) * (1 + z) ^ ((d : ℝ) / 2))) *
          ∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * dualSq R w 0) := by
      have h1 : (∑' n, B n * z ^ n) =
          (1 / (∏ i : Fin d, R i i)) * ∑' n, ∑' w : Fin d → ℤ, Fd (w, n) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp only [B, Fd]
        have hstep : ((-1 : ℝ) ^ n / (∏ i : Fin d, R i i)) *
            (∑' w : Fin d → ℤ, laguerrePoly α n (2 * Real.pi * dualSq R w 0) *
              Real.exp (-Real.pi * dualSq R w 0)) * z ^ n =
            (1 / (∏ i : Fin d, R i i)) *
            ((∑' w : Fin d → ℤ, laguerrePoly α n (2 * Real.pi * dualSq R w 0) *
              Real.exp (-Real.pi * dualSq R w 0)) * (-z) ^ n) := by
          rw [neg_eq_neg_one_mul, mul_pow]; ring
        rw [hstep, ← tsum_mul_right]
      rw [h1, hFd_comm]
      have h2 : (∑' w : Fin d → ℤ, ∑' n, Fd (w, n)) =
          (1 / (1 + z) ^ ((d : ℝ) / 2)) * ∑' w : Fin d → ℤ, Real.exp (-Real.pi / t * dualSq R w 0) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun w => ?_
        have hsq : 0 ≤ 2 * Real.pi * dualSq R w 0 := by
          have : 0 ≤ dualSq R w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          positivity
        have hlg := (laguerre_genfun hα hsq hnz1).1.tsum_eq
        have hrew : (∑' n : Nat, Fd (w, n)) =
            (∑' n : Nat, laguerrePoly α n (2 * Real.pi * dualSq R w 0) * (-z) ^ n) *
              Real.exp (-Real.pi * dualSq R w 0) := by
          rw [← tsum_mul_right]; refine tsum_congr fun n => by dsimp [Fd]; ring
        rw [hrew, hlg, hα1, sub_neg_eq_add, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [t]; field_simp [h1z.ne', h1pz.ne']; ring
      rw [h2, ← mul_assoc, one_div_mul_one_div]
    rw [hLHS, hRHS, gaussian_poisson_upperTriangular R hR_upper hR_pos ht, ← mul_assoc]
    congr 1
    rw [one_div_mul_one_div]
    congr 1
    dsimp only [t]
    rw [Real.div_rpow h1pz.le h1z.le]
    have h1zr : (1 - z) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    field_simp [h1zr]
  exact ⟨hprimal_k k, hdual_k k, power_series_coeff_eq hr_pos hA_sum hB_sum heq k⟩

/-! ## Section 4: Cohn–Elkies Linear Programming Theorem -/

private theorem dualCoord_zero : ∀ (m : Nat) (M : Fin m → Fin m → ℝ), dualCoord m M 0 0 = 0
  | 0, _ => by ext i; exact Fin.elim0 i
  | m + 1, M => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [dualCoord]
    · intro j
      simp only [dualCoord, Fin.cons_succ]
      have hξ : (fun l : Fin m => (0 : Fin (m + 1) → ℝ) l.succ +
          M 0 l.succ * (((0 : Fin (m + 1) → ℤ) 0 : ℝ) - (0 : Fin (m + 1) → ℝ) 0) / M 0 0) = 0 := by
        ext l; simp
      have hw : (fun l : Fin m => (0 : Fin (m + 1) → ℤ) l.succ) = 0 := by ext l; rfl
      rw [hw]
      have hξ' : (fun l : Fin m => (0 : Fin (m + 1) → ℝ) l.succ +
          M 0 l.succ * ((((0 : Fin (m + 1) → ℤ) 0 : ℝ) - (0 : Fin (m + 1) → ℝ) 0) / M 0 0)) = 0 := by
        ext l; simp
      rw [hξ', dualCoord_zero m (tailMat M)]
      rfl

/-- Cohn–Elkies (2003) upper bound on `λ₁(R)²` from any Laguerre-Gaussian test function
`P(u) = ∑ k, c k * L_k^{(d/2-1)}(u)` with `P(0) > 0`, `Q(0) > 0`, `P(u) ≤ 0` for `u ≥ u₀`,
and `Q(u) ≥ 0` for `u ≥ 0`. -/
theorem cohn_elkies_upperTriangular {d : Nat} (hd : 0 < d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {deg : Nat} (c : Fin deg → ℝ) {u0 : ℝ} (hu0 : 0 < u0)
    (hP0 : 0 < ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hQ0 : 0 < ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hP_le : ∀ u : ℝ, u0 ≤ u → ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u ≤ 0)
    (hQ_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      primalSq R v 0 ≤
        (u0 / (2 * Real.pi)) *
          ((∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0) /
           (∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  let P : ℝ → ℝ := fun u => ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Q : ℝ → ℝ := fun u => ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let B : ℝ := (u0 / (2 * Real.pi)) * (P 0 / Q 0) ^ ((2 : ℝ) / (d : ℝ)) *
    (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ))
  by_contra hnone
  push Not at hnone
  let e0 : Fin d → ℤ := fun i => if i.val = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hd⟩; simp [e0] at this
  let M0 : ℝ := primalSq R e0 0
  have hfin : {v : Fin d → ℤ | primalSq R v 0 ≤ M0}.Finite := by
    have hs := (primal_gaussian_summable_and_le d R hR_upper hR_pos one_pos 0).1
    have hlt := hs.tendsto_cofinite_zero
    have hpos : 0 < Real.exp (-Real.pi * M0) := Real.exp_pos _
    have hev := hlt.eventually (Metric.ball_mem_nhds 0 hpos)
    refine (Filter.mem_cofinite.mp hev).subset fun v hv => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos _), not_lt] at hv ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  let S : Finset (Fin d → ℤ) := hfin.toFinset.erase 0
  have hS_ne : S.Nonempty := by
    refine ⟨e0, Finset.mem_erase.mpr ⟨he0_ne, hfin.mem_toFinset.mpr (le_rfl : primalSq R e0 0 ≤ M0)⟩⟩
  obtain ⟨v0, hv0S, hv0_min⟩ := S.exists_min_image (fun v => primalSq R v 0) hS_ne
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0S).1
  have hv0_all : ∀ v : Fin d → ℤ, v ≠ 0 → primalSq R v0 0 ≤ primalSq R v 0 := by
    intro v hv
    by_cases hle : primalSq R v 0 ≤ M0
    · exact hv0_min v (Finset.mem_erase.mpr ⟨hv, hfin.mem_toFinset.mpr hle⟩)
    · push Not at hle
      have hv0_le : primalSq R v0 0 ≤ M0 := hfin.mem_toFinset.mp (Finset.mem_erase.mp hv0S).2
      exact hv0_le.trans hle.le
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hdet2 : 0 < ∏ i : Fin d, R i i ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hR_pos i)
    positivity
  have hv0_gt_B : B < primalSq R v0 0 := hnone v0 hv0_ne
  have hv0_pos : 0 < primalSq R v0 0 := hB_pos.trans hv0_gt_B
  let s : ℝ := Real.sqrt (u0 / (2 * Real.pi * primalSq R v0 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hu0 (by positivity))
  have hs_sq : s ^ 2 = u0 / (2 * Real.pi * primalSq R v0 0) :=
    Real.sq_sqrt (div_nonneg hu0.le (by positivity))
  let Rs : Fin d → Fin d → ℝ := fun i j => s * R i j
  have hRs_upper : ∀ i j, j < i → Rs i j = 0 := fun i j hij => by simp [Rs, hR_upper i j hij]
  have hRs_pos : ∀ i, 0 < Rs i i := fun i => mul_pos hs_pos (hR_pos i)
  have hRs_primal : ∀ v, primalSq Rs v 0 = s ^ 2 * primalSq R v 0 := by
    intro v; unfold primalSq Rs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
  have hpois := fun k : Fin deg => laguerre_poisson_upperTriangular hd Rs hRs_upper hRs_pos k.val
  have hsumP : Summable (fun v : Fin d → ℤ =>
      P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) := by
    have : (fun v : Fin d → ℤ => P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) =
        fun v => ∑ k : Fin deg, c k * (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
          Real.exp (-Real.pi * primalSq Rs v 0)) := by
      ext v; dsimp only [P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact summable_sum fun k _ => (hpois k).1.mul_left (c k)
  have hsumQ : Summable (fun w : Fin d → ℤ =>
      Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
            Real.exp (-Real.pi * dualSq Rs w 0)) := by
      ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact summable_sum fun k _ => (hpois k).2.1.mul_left _
  have hPQ_eq : (∑' v : Fin d → ℤ, P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) =
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hL : (∑' v : Fin d → ℤ, P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) =
        ∑ k : Fin deg, c k * ∑' v : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0) := by
      have : (fun v : Fin d → ℤ => P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) =
          fun v => ∑ k : Fin deg, c k * (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
            Real.exp (-Real.pi * primalSq Rs v 0)) := by
        ext v; dsimp only [P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, Summable.tsum_finsetSum (fun k _ => (hpois k).1.mul_left _)]
      refine Finset.sum_congr rfl fun k _ => tsum_mul_left
    have hR : (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) * ∑' w : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0) := by
      have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
          fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
            (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
              Real.exp (-Real.pi * dualSq Rs w 0)) := by
        ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, Summable.tsum_finsetSum (fun k _ => (hpois k).2.1.mul_left _)]
      refine Finset.sum_congr rfl fun k _ => tsum_mul_left
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hpois k).2.2]; ring
  have hLHS_le : (∑' v : Fin d → ℤ, P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)) ≤ P 0 := by
    have h0_eq : P (2 * Real.pi * primalSq Rs 0 0) * Real.exp (-Real.pi * primalSq Rs 0 0) = P 0 := by
      simp [primalSq]
    have hle_ind : ∀ v : Fin d → ℤ,
        P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0) ≤
          if v = 0 then P 0 else 0 := by
      intro v
      split_ifs with hv
      · subst hv; exact h0_eq.le
      · refine mul_nonpos_of_nonpos_of_nonneg (hP_le _ ?_) (Real.exp_pos _).le
        rw [hRs_primal, hs_sq]
        have hv_ge : primalSq R v0 0 ≤ primalSq R v 0 := hv0_all v hv
        have hcalc : 2 * Real.pi * (u0 / (2 * Real.pi * primalSq R v0 0) * primalSq R v0 0) = u0 := by
          field_simp [Real.pi_pos.ne', hv0_pos.ne']
        nlinarith [div_pos hu0 (by positivity : (0 : ℝ) < 2 * Real.pi * primalSq R v0 0), Real.pi_pos]
    have hsum_ind : Summable (fun v : Fin d → ℤ => if v = 0 then P 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun v hv => ite_eq_right (Finset.notMem_singleton.mp hv)
    calc (∑' v : Fin d → ℤ, P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0))
        ≤ ∑' v : Fin d → ℤ, if v = 0 then P 0 else 0 := hsumP.tsum_le_tsum hle_ind hsum_ind
      _ = P 0 := by simp
  have hRHS_ge : (1 / (∏ i : Fin d, Rs i i)) * Q 0 ≤
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hdetRs : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdual0 : dualSq Rs 0 0 = 0 := by simp [dualSq, dualCoord_zero]
    have hge_ind : ∀ w : Fin d → ℤ,
        (if w = 0 then Q 0 else 0) ≤
          Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0) := by
      intro w
      split_ifs with hw
      · subst hw; simp [hdual0]
      · refine mul_nonneg (hQ_ge _ ?_) (Real.exp_pos _).le
        have : 0 ≤ dualSq Rs w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
    have hsum_ind : Summable (fun w : Fin d → ℤ => if w = 0 then Q 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun w hw => ite_eq_right (Finset.notMem_singleton.mp hw)
    calc Q 0 = ∑' w : Fin d → ℤ, if w = 0 then Q 0 else 0 := by simp
      _ ≤ ∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0) :=
        hsum_ind.tsum_le_tsum hge_ind hsumQ
  have hdetRs_eq : (∏ i : Fin d, Rs i i) = s ^ d * ∏ i : Fin d, R i i := by
    simp [Rs, Finset.prod_mul_distrib]
  have hdetRs_pos : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
  have hkey : Q 0 / P 0 ≤ s ^ d * ∏ i : Fin d, R i i := by
    have h1 : (1 / (∏ i : Fin d, Rs i i)) * Q 0 ≤ P 0 := hRHS_ge.trans (hPQ_eq ▸ hLHS_le)
    rw [hdetRs_eq] at h1 hdetRs_pos
    rw [div_le_iff₀ hP0]
    rw [one_div_mul_eq_div, div_le_iff₀ hdetRs_pos] at h1
    linarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow_le : (Q 0 / P 0) ^ ((2 : ℝ) / (d : ℝ)) ≤
      (s ^ d * ∏ i : Fin d, R i i) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hkey (by positivity)
  have hrhs_simp : (s ^ d * ∏ i : Fin d, R i i) ^ ((2 : ℝ) / (d : ℝ)) =
      s ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hs_pos.le d) hdet_pos.le]
    congr 1
    · rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs_pos.le]
      have : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp [hd_posR.ne']
      rw [this]; norm_cast
    · have hprod2 : (∏ i : Fin d, R i i ^ 2) = (∏ i : Fin d, R i i) ^ 2 := by
        rw [Finset.prod_pow]
      rw [hprod2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet_pos.le]
      congr 1; ring
  rw [hrhs_simp, hs_sq] at hpow_le
  have hinv_eq : ((Q 0 / P 0) ^ ((2 : ℝ) / (d : ℝ)))⁻¹ = (P 0 / Q 0) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hle_B : primalSq R v0 0 ≤ B := by
    dsimp only [B]
    have hq_pos : 0 < (Q 0 / P 0) ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos (div_pos hQ0 hP0) _
    have h1 : (Q 0 / P 0) ^ ((2 : ℝ) / (d : ℝ)) * primalSq R v0 0 ≤
        (u0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hpow_le hv0_pos.le
      have hrw : u0 / (2 * Real.pi * primalSq R v0 0) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) * primalSq R v0 0 =
          (u0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
        field_simp [Real.pi_pos.ne', hv0_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul, hinv_eq] at h2
    linarith
  linarith

#print axioms cohn_elkies_upperTriangular

end HermiteSVP.Bkz.CohnElkies
