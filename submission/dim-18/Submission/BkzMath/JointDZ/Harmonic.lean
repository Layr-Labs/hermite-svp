import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {d : ℕ}
abbrev MP (d : ℕ) := MvPolynomial (Fin d) ℝ

noncomputable def weight (m : Fin d →₀ ℕ) : ℝ := ∏ i, ((m i).factorial : ℝ)
noncomputable def pairing (p q : MP d) : ℝ := q.coeff.sum fun m a => p.coeff m * a * weight m

lemma pairing_monomial (p : MP d) (m : Fin d →₀ ℕ) (a : ℝ) :
    pairing p (monomial m a) = p.coeff m * a * weight m := by
  unfold pairing
  exact sum_monomial_eq (by simp)

lemma pairing_add_right (p q r : MP d) : pairing p (q+r) = pairing p q + pairing p r := by
  unfold pairing
  change (q.coeff + r.coeff).sum _ = _
  exact Finsupp.sum_add_index' (by simp) (by intro; intros; ring)

lemma pairing_zero_right (p : MP d) : pairing p 0 = 0 := by simp [pairing]

lemma pairing_symm (p q : MP d) : pairing p q = pairing q p := by
  classical
  unfold pairing
  rw [Finsupp.sum_of_support_subset q.coeff (s := p.support ∪ q.support) (Finset.subset_union_right) _ (by simp),
    Finsupp.sum_of_support_subset p.coeff (s := p.support ∪ q.support) (Finset.subset_union_left) _ (by simp)]
  apply Finset.sum_congr rfl
  intro m hm
  ring

lemma pairing_add_left (p q r : MP d) : pairing (p+q) r = pairing p r + pairing q r := by
  rw [pairing_symm (p+q) r, pairing_add_right, pairing_symm r p, pairing_symm r q]

lemma pairing_nonneg (p : MP d) : 0 ≤ pairing p p := by
  unfold pairing
  rw [MvPolynomial.sum_def]
  apply Finset.sum_nonneg
  intro m hm
  exact mul_nonneg (mul_self_nonneg _) (by unfold weight; positivity)

lemma pairing_sum_right {ι : Type*} (s : Finset ι) (p : MP d) (q : ι → MP d) :
    pairing p (∑ i ∈ s, q i) = ∑ i ∈ s, pairing p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing_zero_right]
  | insert i s hi ih => simp [Finset.sum_insert hi, pairing_add_right, ih]

lemma pairing_sum_left {ι : Type*} (s : Finset ι) (p : ι → MP d) (q : MP d) :
    pairing (∑ i ∈ s, p i) q = ∑ i ∈ s, pairing (p i) q := by
  rw [pairing_symm, pairing_sum_right]
  exact Finset.sum_congr rfl fun i _ => pairing_symm _ _

lemma weight_succ (m : Fin d →₀ ℕ) (i : Fin d) :
    weight (m + single i 1) = ((m i : ℝ) + 1) * weight m := by
  classical
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ (fun j => ((m j).factorial : ℝ)) (Finset.mem_univ i)]
  have hprod : (∏ x ∈ Finset.univ.erase i, ((((m + Finsupp.single i 1 : Fin d →₀ ℕ) x).factorial) : ℝ)) = ∏ x ∈ Finset.univ.erase i, ((m x).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

lemma pairing_mul_X (p q : MP d) (i : Fin d) :
    pairing p (X i * q) = pairing (pderiv i p) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X, monomial_mul_monomial, one_mul, add_comm (single i 1) m, pairing_monomial, pairing_monomial,
      coeff_pderiv, weight_succ]
    push_cast
    ring
  | add q r hq hr => rw [mul_add, pairing_add_right, pairing_add_right, hq, hr]

noncomputable def radiusSq (d : ℕ) : MP d := ∑ i, X i ^ 2
noncomputable def laplace (p : MP d) : MP d := ∑ i, pderiv i (pderiv i p)
noncomputable def linear (u : Fin d → ℝ) : MP d := ∑ i, u i • X i

lemma pairing_radius (p q : MP d) : pairing p (radiusSq d * q) = pairing (laplace p) q := by
  unfold radiusSq laplace
  rw [Finset.sum_mul, pairing_sum_right, pairing_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two, mul_assoc, pairing_mul_X, pairing_mul_X]

lemma pairing_reproduce (p : MP d) (k : ℕ) (hp : p.IsHomogeneous k) (u : Fin d → ℝ) :
    pairing p ((linear u)^k) = (k.factorial : ℝ) * p.eval u := by
  classical
  rw [pairing_symm]
  unfold pairing
  rw [MvPolynomial.sum_def]
  have hev : p.eval u = ∑ m ∈ p.support, p.coeff m * m.prod (fun i n => u i ^ n) := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
    simp only [eval_monomial]
  rw [hev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  have hd : m.sum (fun _ n => n) = k := hdeg
  rw [linear, coeff_linearCombination_X_pow_of_fintype, if_pos hd]
  have hwt : weight m * (m.multinomial : ℝ) = (k.factorial : ℝ) := by
    unfold weight
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ m.support)]
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) (fun i => m i)
    rw [← Finsupp.degree_eq_sum, hdeg] at h
    exact_mod_cast h
  linear_combination (p.coeff m * m.prod (fun i n => u i ^ n)) * hwt

lemma pairing_zero_left (p : MP d) : pairing 0 p = 0 := by rw [pairing_symm, pairing_zero_right]

lemma harmonic_kernel_nonneg {N k : ℕ} (u : Fin N → Fin d → ℝ) (H R : Fin N → MP d)
    (hh : ∀ i, (H i).IsHomogeneous k)
    (hl : ∀ i, laplace (H i) = 0)
    (hr : ∀ i, (linear (u i))^k = H i + radiusSq d * R i) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, (H i).eval (u j) := by
  have hpair : ∀ i j, (k.factorial : ℝ) * (H i).eval (u j) = pairing (H i) (H j) := by
    intro i j
    rw [← pairing_reproduce _ _ (hh i), hr j, pairing_add_right, pairing_radius, hl i, pairing_zero_left, add_zero]
  have hn := pairing_nonneg (∑ i : Fin N, H i)
  rw [pairing_sum_left] at hn
  simp_rw [pairing_sum_right, ← hpair, ← Finset.mul_sum] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

lemma radius_hom : (radiusSq d).IsHomogeneous 2 := by
  unfold radiusSq
  apply IsHomogeneous.sum
  intro i hi
  simpa using (isHomogeneous_X ℝ i).pow 2

lemma linear_hom (u : Fin d → ℝ) : (linear u).IsHomogeneous 1 := by
  unfold linear
  apply IsHomogeneous.sum
  intro i hi
  rw [smul_eq_C_mul]
  simpa using (isHomogeneous_C (Fin d) (u i)).mul (isHomogeneous_X ℝ i)

lemma d_radius (i : Fin d) : pderiv i (radiusSq d) = 2 * X i := by
  unfold radiusSq
  rw [map_sum]
  simp only [pderiv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [hbi]
  · simp

lemma d_linear (u : Fin d → ℝ) (i : Fin d) : pderiv i (linear u) = C (u i) := by
  unfold linear
  rw [map_sum]
  simp only [smul_eq_C_mul, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [hbi]
  · simp

lemma laplace_add (p q : MP d) : laplace (p+q) = laplace p + laplace q := by
  simp [laplace, Finset.sum_add_distrib]

lemma laplace_C_mul (a : ℝ) (p : MP d) : laplace (C a*p) = C a*laplace p := by
  simp [laplace, pderiv_C_mul, Finset.mul_sum]

lemma laplace_mul (p q : MP d) : laplace (p*q) = laplace p*q + p*laplace q + 2*∑ i, pderiv i p * pderiv i q := by
  unfold laplace
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [pderiv_mul, map_add]
  ring

lemma laplace_radius : laplace (radiusSq d) = (2*d : ℕ) := by
  unfold laplace
  have h : ∀ i : Fin d, pderiv i (2 * X i : MP d) = 2 := by
    intro i
    have h2 : (2 : MP d) = C 2 := by exact (map_ofNat (C : ℝ →+* MP d) 2).symm
    rw [h2, pderiv_C_mul, pderiv_X_self, mul_one]
  simp [d_radius, h, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

lemma laplace_linear (u : Fin d → ℝ) : laplace (linear u) = 0 := by simp [laplace, d_linear]

lemma laplace_pow (p : MP d) (n : ℕ) : laplace (p^n) =
    (n : MP d) * p^(n-1) * laplace p + (n : MP d) * ((n-1 : ℕ) : MP d) * p^(n-2) * (∑ i, (pderiv i p)^2) := by
  cases n with
  | zero => simp [laplace]
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      unfold laplace
      have h (i : Fin d) : pderiv i (pderiv i (p ^ (n+1+1))) =
          ((n+1+1 : ℕ) : MP d) * p^(n+1) * pderiv i (pderiv i p) +
          ((n+1+1 : ℕ) : MP d) * ((n+1 : ℕ) : MP d) * p^n * (pderiv i p)^2 := by
        rw [pderiv_pow, pderiv_mul, pderiv_mul, pderiv_pow]
        simp [pderiv_mul]
        ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

lemma grad_radius_sum : ∑ i : Fin d, (pderiv i (radiusSq d))^2 = 4 * radiusSq d := by
  simp_rw [d_radius, mul_pow, ← Finset.mul_sum, radiusSq]
  norm_num

lemma grad_linear_sum (u : Fin d → ℝ) (hu : ∑ i, u i ^ 2 = 1) : ∑ i, (pderiv i (linear u))^2 = 1 := by
  simp_rw [d_linear, ← map_pow, ← map_sum, hu, map_one]

lemma grad_cross_sum (u : Fin d → ℝ) : ∑ i, pderiv i (radiusSq d) * pderiv i (linear u) = 2 * linear u := by
  simp_rw [d_radius, d_linear, mul_assoc, ← Finset.mul_sum, linear, smul_eq_C_mul, mul_comm (X _)]

lemma laplace_radial_monomial (u : Fin d → ℝ) (hu : ∑ i, u i ^ 2 = 1) (j m : ℕ) :
    laplace (radiusSq d ^ j * linear u ^ m) =
      ((j : MP d) * radiusSq d^(j-1) * ((2*d : ℕ) : MP d) +
        (j : MP d) * ((j-1 : ℕ) : MP d) * radiusSq d^(j-2) * (4 * radiusSq d)) * linear u ^ m +
      radiusSq d^j * ((m : MP d) * ((m-1 : ℕ) : MP d) * linear u^(m-2)) +
      4 * (j : MP d) * (m : MP d) * radiusSq d^(j-1) * linear u^(m-1) * linear u := by
  rw [laplace_mul, laplace_pow, laplace_pow, laplace_radius, laplace_linear, grad_radius_sum, grad_linear_sum u hu]
  have h : (∑ i : Fin d, pderiv i (radiusSq d ^ j) * pderiv i (linear u ^ m)) =
      (j : MP d) * (m : MP d) * radiusSq d^(j-1) * linear u^(m-1) * (2*linear u) := by
    rw [← grad_cross_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_pow, pderiv_pow]
    ring
  rw [h]
  ring

lemma pairing_C_right (p q : MP d) (a : ℝ) : pairing p (C a * q) = a * pairing p q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b => rw [C_mul_monomial, pairing_monomial, pairing_monomial]; ring
  | add q r hq hr => rw [mul_add, pairing_add_right, pairing_add_right, hq, hr, mul_add]

lemma harmonic_scaled_kernel_nonneg {N k : ℕ} (u : Fin N → Fin d → ℝ) (H R : Fin N → MP d)
    (a : ℝ) (ha : 0 < a) (hh : ∀ i, (H i).IsHomogeneous k)
    (hl : ∀ i, laplace (H i) = 0)
    (hr : ∀ i, C a * (linear (u i))^k = H i + radiusSq d * R i) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, (H i).eval (u j) := by
  have hpair : ∀ i j, a * ((k.factorial : ℝ) * (H i).eval (u j)) = pairing (H i) (H j) := by
    intro i j
    rw [← pairing_reproduce _ _ (hh i), ← pairing_C_right, hr j, pairing_add_right, pairing_radius, hl i, pairing_zero_left, add_zero]
  have hn := pairing_nonneg (∑ i : Fin N, H i)
  rw [pairing_sum_left] at hn
  simp_rw [pairing_sum_right, ← hpair, ← Finset.mul_sum] at hn
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hn ha) (by positivity)

lemma radial_term_hom (u : Fin d → ℝ) (a : ℝ) (j m : ℕ) :
    (C a * (radiusSq d^j * linear u^m)).IsHomogeneous (2*j+m) := by
  have h := (radius_hom (d := d)).pow j |>.mul ((linear_hom u).pow m)
  simpa using (isHomogeneous_C (Fin d) a).mul h

lemma eval_radius (u : Fin d → ℝ) (hu : ∑ i, u i ^ 2 = 1) : (radiusSq d).eval u = 1 := by
  simp [radiusSq, hu]
lemma eval_linear (u v : Fin d → ℝ) : (linear u).eval v = ∑ i, u i * v i := by
  simp [linear, smul_eq_C_mul]


end JointDZ
