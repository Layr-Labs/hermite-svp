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

noncomputable def H2 (u : Fin 64 → ℝ) : MP 64 := C (64 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 64 → ℝ) : MP 64 := -(C (-1 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (64 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 64 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (64 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 64 → ℝ) : C (64 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 64 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 64 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 64 → ℝ) : MP 64 := C (1496 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 4) + C (-132 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 64 → ℝ) : MP 64 := -(C (-132 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1496 : ℝ) * t ^ 4 + (-132 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 64 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1496 : ℝ) 0 4).add (radial_term_hom u (-132 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 64 → ℝ) : C (1496 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 64 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1496 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 64 → ℝ) : MP 64 := C (22848 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 6) + C (-4760 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 4) + C (204 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 64 → ℝ) : MP 64 := -(C (-4760 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 4)) + -(C (204 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (22848 : ℝ) * t ^ 6 + (-4760 : ℝ) * t ^ 4 + (204 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 64 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (22848 : ℝ) 0 6).add (radial_term_hom u (-4760 : ℝ) 1 4)).add (radial_term_hom u (204 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 64 → ℝ) : C (22848 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 64 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 22848 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 64 → ℝ) : MP 64 := C (269952 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 8) + C (-99456 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 6) + C (10080 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 4) + C (-280 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 64 → ℝ) : MP 64 := -(C (-99456 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 6)) + -(C (10080 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 4)) + -(C (-280 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (269952 : ℝ) * t ^ 8 + (-99456 : ℝ) * t ^ 6 + (10080 : ℝ) * t ^ 4 + (-280 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 64 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (269952 : ℝ) 0 8).add (radial_term_hom u (-99456 : ℝ) 1 6)).add (radial_term_hom u (10080 : ℝ) 2 4)).add (radial_term_hom u (-280 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 64 → ℝ) : C (269952 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 64 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 269952 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 64 → ℝ) : MP 64 := C (18716672 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 10) + C (-10528128 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 8) + C (1889664 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 6) + C (-124320 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 4) + C (2520 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 64 → ℝ) : MP 64 := -(C (-10528128 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 8)) + -(C (1889664 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 6)) + -(C (-124320 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 4)) + -(C (2520 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (18716672 : ℝ) * t ^ 10 + (-10528128 : ℝ) * t ^ 8 + (1889664 : ℝ) * t ^ 6 + (-124320 : ℝ) * t ^ 4 + (2520 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 64 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (18716672 : ℝ) 0 10).add (radial_term_hom u (-10528128 : ℝ) 1 8)).add (radial_term_hom u (1889664 : ℝ) 2 6)).add (radial_term_hom u (-124320 : ℝ) 3 4)).add (radial_term_hom u (2520 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0)
lemma H10_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 64 → ℝ) : C (18716672 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 64 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 18716672 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 64 → ℝ) : MP 64 := C (5371684864 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 12) + C (-4220609536 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 10) + C (1158094080 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 8) + C (-135110976 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 6) + C (6495720 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 4) + C (-102564 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 2) + C (231 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 64 → ℝ) : MP 64 := -(C (-4220609536 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 10)) + -(C (1158094080 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 8)) + -(C (-135110976 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 6)) + -(C (6495720 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 4)) + -(C (-102564 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 2)) + -(C (231 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (5371684864 : ℝ) * t ^ 12 + (-4220609536 : ℝ) * t ^ 10 + (1158094080 : ℝ) * t ^ 8 + (-135110976 : ℝ) * t ^ 6 + (6495720 : ℝ) * t ^ 4 + (-102564 : ℝ) * t ^ 2 + (231 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 64 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (5371684864 : ℝ) 0 12).add (radial_term_hom u (-4220609536 : ℝ) 1 10)).add (radial_term_hom u (1158094080 : ℝ) 2 8)).add (radial_term_hom u (-135110976 : ℝ) 3 6)).add (radial_term_hom u (6495720 : ℝ) 4 4)).add (radial_term_hom u (-102564 : ℝ) 5 2)).add (radial_term_hom u (231 : ℝ) 6 0)
lemma H12_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 64 → ℝ) : C (5371684864 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 64 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 5371684864 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 64 → ℝ) : MP 64 := C (6036963328 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 14) + C (-6242768896 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 12) + C (2395481088 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 10) + C (-427764480 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 8) + C (36516480 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 6) + C (-1369368 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 4) + C (17556 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 2) + C (-33 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 64 → ℝ) : MP 64 := -(C (-6242768896 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 12)) + -(C (2395481088 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 10)) + -(C (-427764480 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 8)) + -(C (36516480 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 6)) + -(C (-1369368 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 4)) + -(C (17556 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 2)) + -(C (-33 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (6036963328 : ℝ) * t ^ 14 + (-6242768896 : ℝ) * t ^ 12 + (2395481088 : ℝ) * t ^ 10 + (-427764480 : ℝ) * t ^ 8 + (36516480 : ℝ) * t ^ 6 + (-1369368 : ℝ) * t ^ 4 + (17556 : ℝ) * t ^ 2 + (-33 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 64 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (6036963328 : ℝ) 0 14).add (radial_term_hom u (-6242768896 : ℝ) 1 12)).add (radial_term_hom u (2395481088 : ℝ) 2 10)).add (radial_term_hom u (-427764480 : ℝ) 3 8)).add (radial_term_hom u (36516480 : ℝ) 4 6)).add (radial_term_hom u (-1369368 : ℝ) 5 4)).add (radial_term_hom u (17556 : ℝ) 6 2)).add (radial_term_hom u (-33 : ℝ) 7 0)
lemma H14_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 64 → ℝ) : C (6036963328 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 64 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 6036963328 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 64 → ℝ) : MP 64 := C (3986128896 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 16) + C (-5199298560 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 14) + C (2628534272 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 12) + C (-657133568 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 10) + C (85962240 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 8) + C (-5730816 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 6) + C (174720 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 4) + C (-1872 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 64 → ℝ) : MP 64 := -(C (-5199298560 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 14)) + -(C (2628534272 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 12)) + -(C (-657133568 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 10)) + -(C (85962240 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 8)) + -(C (-5730816 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 6)) + -(C (174720 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 4)) + -(C (-1872 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (3986128896 : ℝ) * t ^ 16 + (-5199298560 : ℝ) * t ^ 14 + (2628534272 : ℝ) * t ^ 12 + (-657133568 : ℝ) * t ^ 10 + (85962240 : ℝ) * t ^ 8 + (-5730816 : ℝ) * t ^ 6 + (174720 : ℝ) * t ^ 4 + (-1872 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 64 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (3986128896 : ℝ) 0 16).add (radial_term_hom u (-5199298560 : ℝ) 1 14)).add (radial_term_hom u (2628534272 : ℝ) 2 12)).add (radial_term_hom u (-657133568 : ℝ) 3 10)).add (radial_term_hom u (85962240 : ℝ) 4 8)).add (radial_term_hom u (-5730816 : ℝ) 5 6)).add (radial_term_hom u (174720 : ℝ) 6 4)).add (radial_term_hom u (-1872 : ℝ) 7 2)).add (radial_term_hom u (3 : ℝ) 8 0)
lemma H16_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 64 → ℝ) : C (3986128896 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 64 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 3986128896 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 64 → ℝ) : MP 64 := C (1998379286528 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 18) + C (-3184916987904 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 16) + C (2032925736960 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 14) + C (-670276239360 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 12) + C (122883977216 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 10) + C (-12567679488 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 8) + C (681967104 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 6) + C (-17397120 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 4) + C (159120 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 2) + C (-221 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 64 → ℝ) : MP 64 := -(C (-3184916987904 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 16)) + -(C (2032925736960 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 14)) + -(C (-670276239360 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 12)) + -(C (122883977216 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 10)) + -(C (-12567679488 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 8)) + -(C (681967104 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 6)) + -(C (-17397120 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 4)) + -(C (159120 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 2)) + -(C (-221 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (1998379286528 : ℝ) * t ^ 18 + (-3184916987904 : ℝ) * t ^ 16 + (2032925736960 : ℝ) * t ^ 14 + (-670276239360 : ℝ) * t ^ 12 + (122883977216 : ℝ) * t ^ 10 + (-12567679488 : ℝ) * t ^ 8 + (681967104 : ℝ) * t ^ 6 + (-17397120 : ℝ) * t ^ 4 + (159120 : ℝ) * t ^ 2 + (-221 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 64 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact (((((((((radial_term_hom u (1998379286528 : ℝ) 0 18).add (radial_term_hom u (-3184916987904 : ℝ) 1 16)).add (radial_term_hom u (2032925736960 : ℝ) 2 14)).add (radial_term_hom u (-670276239360 : ℝ) 3 12)).add (radial_term_hom u (122883977216 : ℝ) 4 10)).add (radial_term_hom u (-12567679488 : ℝ) 5 8)).add (radial_term_hom u (681967104 : ℝ) 6 6)).add (radial_term_hom u (-17397120 : ℝ) 7 4)).add (radial_term_hom u (159120 : ℝ) 8 2)).add (radial_term_hom u (-221 : ℝ) 9 0)
lemma H18_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 64 → ℝ) : C (1998379286528 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 64 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 1998379286528 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

noncomputable def H20 (u : Fin 64 → ℝ) : MP 64 := C (244801462599680 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 20) + C (-465122778939392 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 18) + C (363080536621056 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 16) + C (-151283556925440 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 14) + C (36613839575040 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 12) + C (-5253290025984 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 10) + C (437774168832 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 8) + C (-19898825856 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 6) + C (433840680 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 4) + C (-3443180 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 2) + C (4199 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 0)
noncomputable def H20rem (u : Fin 64 → ℝ) : MP 64 := -(C (-465122778939392 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 18)) + -(C (363080536621056 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 16)) + -(C (-151283556925440 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 14)) + -(C (36613839575040 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 12)) + -(C (-5253290025984 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 10)) + -(C (437774168832 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 8)) + -(C (-19898825856 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 6)) + -(C (433840680 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 4)) + -(C (-3443180 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 2)) + -(C (4199 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 0))
noncomputable def G20 (t : ℝ) : ℝ := (244801462599680 : ℝ) * t ^ 20 + (-465122778939392 : ℝ) * t ^ 18 + (363080536621056 : ℝ) * t ^ 16 + (-151283556925440 : ℝ) * t ^ 14 + (36613839575040 : ℝ) * t ^ 12 + (-5253290025984 : ℝ) * t ^ 10 + (437774168832 : ℝ) * t ^ 8 + (-19898825856 : ℝ) * t ^ 6 + (433840680 : ℝ) * t ^ 4 + (-3443180 : ℝ) * t ^ 2 + (4199 : ℝ) * t ^ 0
lemma H20_hom (u : Fin 64 → ℝ) : (H20 u).IsHomogeneous 20 := by
  unfold H20
  exact ((((((((((radial_term_hom u (244801462599680 : ℝ) 0 20).add (radial_term_hom u (-465122778939392 : ℝ) 1 18)).add (radial_term_hom u (363080536621056 : ℝ) 2 16)).add (radial_term_hom u (-151283556925440 : ℝ) 3 14)).add (radial_term_hom u (36613839575040 : ℝ) 4 12)).add (radial_term_hom u (-5253290025984 : ℝ) 5 10)).add (radial_term_hom u (437774168832 : ℝ) 6 8)).add (radial_term_hom u (-19898825856 : ℝ) 7 6)).add (radial_term_hom u (433840680 : ℝ) 8 4)).add (radial_term_hom u (-3443180 : ℝ) 9 2)).add (radial_term_hom u (4199 : ℝ) 10 0)
lemma H20_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H20 u) = 0 := by
  unfold H20
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H20_decomp (u : Fin 64 → ℝ) : C (244801462599680 : ℝ) * (linear u) ^ 20 = H20 u + radiusSq 64 * H20rem u := by
  unfold H20 H20rem
  ring
lemma H20_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H20 u).eval v = G20 (∑ i, u i * v i) := by
  simp [H20, G20, eval_radius v hv, eval_linear]
lemma G20_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H20 (u i)) (fun i => H20rem (u i)) 244801462599680 (by norm_num)
    (fun i => H20_hom (u i)) (fun i => H20_lap (u i) (hu i)) (fun i => H20_decomp (u i))
  simpa only [H20_eval _ _ (hu _)] using h

noncomputable def H22 (u : Fin 64 → ℝ) : MP 64 := C (1508045246955520 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 22) + C (-3349600500449280 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 20) + C (3119725956300800 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 18) + C (-1591060237713408 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 16) + C (487059256442880 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 14) + C (-92338317367296 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 12) + C (10805547777024 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 10) + C (-755046040320 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 8) + C (29362901568 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 6) + C (-556115560 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 4) + C (3879876 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 2) + C (-4199 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 0)
noncomputable def H22rem (u : Fin 64 → ℝ) : MP 64 := -(C (-3349600500449280 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 20)) + -(C (3119725956300800 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 18)) + -(C (-1591060237713408 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 16)) + -(C (487059256442880 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 14)) + -(C (-92338317367296 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 12)) + -(C (10805547777024 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 10)) + -(C (-755046040320 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 8)) + -(C (29362901568 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 6)) + -(C (-556115560 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 4)) + -(C (3879876 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 2)) + -(C (-4199 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 0))
noncomputable def G22 (t : ℝ) : ℝ := (1508045246955520 : ℝ) * t ^ 22 + (-3349600500449280 : ℝ) * t ^ 20 + (3119725956300800 : ℝ) * t ^ 18 + (-1591060237713408 : ℝ) * t ^ 16 + (487059256442880 : ℝ) * t ^ 14 + (-92338317367296 : ℝ) * t ^ 12 + (10805547777024 : ℝ) * t ^ 10 + (-755046040320 : ℝ) * t ^ 8 + (29362901568 : ℝ) * t ^ 6 + (-556115560 : ℝ) * t ^ 4 + (3879876 : ℝ) * t ^ 2 + (-4199 : ℝ) * t ^ 0
lemma H22_hom (u : Fin 64 → ℝ) : (H22 u).IsHomogeneous 22 := by
  unfold H22
  exact (((((((((((radial_term_hom u (1508045246955520 : ℝ) 0 22).add (radial_term_hom u (-3349600500449280 : ℝ) 1 20)).add (radial_term_hom u (3119725956300800 : ℝ) 2 18)).add (radial_term_hom u (-1591060237713408 : ℝ) 3 16)).add (radial_term_hom u (487059256442880 : ℝ) 4 14)).add (radial_term_hom u (-92338317367296 : ℝ) 5 12)).add (radial_term_hom u (10805547777024 : ℝ) 6 10)).add (radial_term_hom u (-755046040320 : ℝ) 7 8)).add (radial_term_hom u (29362901568 : ℝ) 8 6)).add (radial_term_hom u (-556115560 : ℝ) 9 4)).add (radial_term_hom u (3879876 : ℝ) 10 2)).add (radial_term_hom u (-4199 : ℝ) 11 0)
lemma H22_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H22 u) = 0 := by
  unfold H22
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H22_decomp (u : Fin 64 → ℝ) : C (1508045246955520 : ℝ) * (linear u) ^ 22 = H22 u + radiusSq 64 * H22rem u := by
  unfold H22 H22rem
  ring
lemma H22_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H22 u).eval v = G22 (∑ i, u i * v i) := by
  simp [H22, G22, eval_radius v hv, eval_linear]
lemma G22_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G22 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H22 (u i)) (fun i => H22rem (u i)) 1508045246955520 (by norm_num)
    (fun i => H22_hom (u i)) (fun i => H22_lap (u i) (hu i)) (fun i => H22_decomp (u i))
  simpa only [H22_eval _ _ (hu _)] using h


noncomputable def H24 (u : Fin 64 → ℝ) : MP 64 := C (3679476126842880 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 24) + C (-9403105657487360 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 22) + C (10245836824903680 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 20) + C (-6239451912601600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 18) + C (2339794467225600 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 16) + C (-561550672134144 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 14) + C (86906651639808 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 12) + C (-8535474714624 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 10) + C (510766439040 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 8) + C (-17272295040 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 6) + C (287871584 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 4) + C (-1784328 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 2) + C (1729 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 0)
noncomputable def H24rem (u : Fin 64 → ℝ) : MP 64 := -(C (-9403105657487360 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 22)) + -(C (10245836824903680 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 20)) + -(C (-6239451912601600 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 18)) + -(C (2339794467225600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 16)) + -(C (-561550672134144 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 14)) + -(C (86906651639808 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 12)) + -(C (-8535474714624 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 10)) + -(C (510766439040 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 8)) + -(C (-17272295040 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 6)) + -(C (287871584 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 4)) + -(C (-1784328 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 2)) + -(C (1729 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 0))
noncomputable def G24 (t : ℝ) : ℝ := (3679476126842880 : ℝ) * t ^ 24 + (-9403105657487360 : ℝ) * t ^ 22 + (10245836824903680 : ℝ) * t ^ 20 + (-6239451912601600 : ℝ) * t ^ 18 + (2339794467225600 : ℝ) * t ^ 16 + (-561550672134144 : ℝ) * t ^ 14 + (86906651639808 : ℝ) * t ^ 12 + (-8535474714624 : ℝ) * t ^ 10 + (510766439040 : ℝ) * t ^ 8 + (-17272295040 : ℝ) * t ^ 6 + (287871584 : ℝ) * t ^ 4 + (-1784328 : ℝ) * t ^ 2 + (1729 : ℝ) * t ^ 0
lemma H24_hom (u : Fin 64 → ℝ) : (H24 u).IsHomogeneous 24 := by
  unfold H24
  exact (((((((((((((radial_term_hom u (3679476126842880 : ℝ) 0 24).add (radial_term_hom u (-9403105657487360 : ℝ) 1 22)).add (radial_term_hom u (10245836824903680 : ℝ) 2 20)).add (radial_term_hom u (-6239451912601600 : ℝ) 3 18)).add (radial_term_hom u (2339794467225600 : ℝ) 4 16)).add (radial_term_hom u (-561550672134144 : ℝ) 5 14)).add (radial_term_hom u (86906651639808 : ℝ) 6 12)).add (radial_term_hom u (-8535474714624 : ℝ) 7 10)).add (radial_term_hom u (510766439040 : ℝ) 8 8)).add (radial_term_hom u (-17272295040 : ℝ) 9 6)).add (radial_term_hom u (287871584 : ℝ) 10 4)).add (radial_term_hom u (-1784328 : ℝ) 11 2)).add (radial_term_hom u (1729 : ℝ) 12 0))
lemma H24_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H24 u) = 0 := by
  unfold H24
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H24_decomp (u : Fin 64 → ℝ) : C (3679476126842880 : ℝ) * (linear u) ^ 24 = H24 u + radiusSq 64 * H24rem u := by
  unfold H24 H24rem
  ring
lemma H24_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H24 u).eval v = G24 (∑ i, u i * v i) := by
  simp [H24, G24, eval_radius v hv, eval_linear]
lemma G24_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G24 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H24 (u i)) (fun i => H24rem (u i)) 3679476126842880 (by norm_num)
    (fun i => H24_hom (u i)) (fun i => H24_lap (u i) (hu i)) (fun i => H24_decomp (u i))
  simpa only [H24_eval _ _ (hu _)] using h

noncomputable def H26 (u : Fin 64 → ℝ) : MP 64 := C (1621865684533248 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 26) + C (-4706306673868800 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 24) + C (5904275645399040 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 22) + C (-4209529858293760 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 20) + C (1886345927065600 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 18) + C (-555021013155840 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 16) + C (108827649638400 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 14) + C (-14147594452992 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 12) + C (1190996471808 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 10) + C (-62031066240 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 8) + C (1847733888 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 6) + C (-27387360 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 4) + C (152152 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 2) + C (-133 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 0)
noncomputable def H26rem (u : Fin 64 → ℝ) : MP 64 := -(C (-4706306673868800 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 24)) + -(C (5904275645399040 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 22)) + -(C (-4209529858293760 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 20)) + -(C (1886345927065600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 18)) + -(C (-555021013155840 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 16)) + -(C (108827649638400 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 14)) + -(C (-14147594452992 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 12)) + -(C (1190996471808 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 10)) + -(C (-62031066240 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 8)) + -(C (1847733888 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 6)) + -(C (-27387360 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 4)) + -(C (152152 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 2)) + -(C (-133 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 0))
noncomputable def G26 (t : ℝ) : ℝ := (1621865684533248 : ℝ) * t ^ 26 + (-4706306673868800 : ℝ) * t ^ 24 + (5904275645399040 : ℝ) * t ^ 22 + (-4209529858293760 : ℝ) * t ^ 20 + (1886345927065600 : ℝ) * t ^ 18 + (-555021013155840 : ℝ) * t ^ 16 + (108827649638400 : ℝ) * t ^ 14 + (-14147594452992 : ℝ) * t ^ 12 + (1190996471808 : ℝ) * t ^ 10 + (-62031066240 : ℝ) * t ^ 8 + (1847733888 : ℝ) * t ^ 6 + (-27387360 : ℝ) * t ^ 4 + (152152 : ℝ) * t ^ 2 + (-133 : ℝ) * t ^ 0
lemma H26_hom (u : Fin 64 → ℝ) : (H26 u).IsHomogeneous 26 := by
  unfold H26
  exact ((((((((((((((radial_term_hom u (1621865684533248 : ℝ) 0 26).add (radial_term_hom u (-4706306673868800 : ℝ) 1 24)).add (radial_term_hom u (5904275645399040 : ℝ) 2 22)).add (radial_term_hom u (-4209529858293760 : ℝ) 3 20)).add (radial_term_hom u (1886345927065600 : ℝ) 4 18)).add (radial_term_hom u (-555021013155840 : ℝ) 5 16)).add (radial_term_hom u (108827649638400 : ℝ) 6 14)).add (radial_term_hom u (-14147594452992 : ℝ) 7 12)).add (radial_term_hom u (1190996471808 : ℝ) 8 10)).add (radial_term_hom u (-62031066240 : ℝ) 9 8)).add (radial_term_hom u (1847733888 : ℝ) 10 6)).add (radial_term_hom u (-27387360 : ℝ) 11 4)).add (radial_term_hom u (152152 : ℝ) 12 2)).add (radial_term_hom u (-133 : ℝ) 13 0))
lemma H26_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H26 u) = 0 := by
  unfold H26
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H26_decomp (u : Fin 64 → ℝ) : C (1621865684533248 : ℝ) * (linear u) ^ 26 = H26 u + radiusSq 64 * H26rem u := by
  unfold H26 H26rem
  ring
lemma H26_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H26 u).eval v = G26 (∑ i, u i * v i) := by
  simp [H26, G26, eval_radius v hv, eval_linear]
lemma G26_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G26 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H26 (u i)) (fun i => H26rem (u i)) 1621865684533248 (by norm_num)
    (fun i => H26_hom (u i)) (fun i => H26_lap (u i) (hu i)) (fun i => H26_decomp (u i))
  simpa only [H26_eval _ _ (hu _)] using h

end JointDZ
