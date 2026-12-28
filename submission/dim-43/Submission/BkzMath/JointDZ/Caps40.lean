import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D40
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 40 → ℝ) : MP 40 := C (40 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 40 → ℝ) : MP 40 := -(C (-1 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (40 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 40 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (40 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 40 → ℝ) : C (40 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 40 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 40 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 40 → ℝ) : MP 40 := C (616 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 4) + C (-84 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 40 → ℝ) : MP 40 := -(C (-84 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (616 : ℝ) * t ^ 4 + (-84 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 40 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (616 : ℝ) 0 4).add (radial_term_hom u (-84 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 40 → ℝ) : C (616 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 40 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 616 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 40 → ℝ) : MP 40 := C (32384 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 6) + C (-10120 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 4) + C (660 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 40 → ℝ) : MP 40 := -(C (-10120 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 4)) + -(C (660 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (32384 : ℝ) * t ^ 6 + (-10120 : ℝ) * t ^ 4 + (660 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 40 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (32384 : ℝ) 0 6).add (radial_term_hom u (-10120 : ℝ) 1 4)).add (radial_term_hom u (660 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 40 → ℝ) : C (32384 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 40 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 32384 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 40 → ℝ) : MP 40 := C (382720 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 8) + C (-206080 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 6) + C (30912 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 4) + C (-1288 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 40 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 40 → ℝ) : MP 40 := -(C (-206080 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 6)) + -(C (30912 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 4)) + -(C (-1288 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (382720 : ℝ) * t ^ 8 + (-206080 : ℝ) * t ^ 6 + (30912 : ℝ) * t ^ 4 + (-1288 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 40 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (382720 : ℝ) 0 8).add (radial_term_hom u (-206080 : ℝ) 1 6)).add (radial_term_hom u (30912 : ℝ) 2 4)).add (radial_term_hom u (-1288 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 40 → ℝ) : C (382720 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 40 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 382720 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 40 → ℝ) : MP 40 := C (2795520 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 10) + C (-2246400 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 8) + C (582400 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 6) + C (-56000 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 4) + C (1680 : ℝ) * (radiusSq 40 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 40 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 40 → ℝ) : MP 40 := -(C (-2246400 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 8)) + -(C (582400 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 6)) + -(C (-56000 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 4)) + -(C (1680 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 40 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (2795520 : ℝ) * t ^ 10 + (-2246400 : ℝ) * t ^ 8 + (582400 : ℝ) * t ^ 6 + (-56000 : ℝ) * t ^ 4 + (1680 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 40 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (2795520 : ℝ) 0 10).add (radial_term_hom u (-2246400 : ℝ) 1 8)).add (radial_term_hom u (582400 : ℝ) 2 6)).add (radial_term_hom u (-56000 : ℝ) 3 4)).add (radial_term_hom u (1680 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0)
lemma H10_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 40 → ℝ) : C (2795520 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 40 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 2795520 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 40 → ℝ) : MP 40 := C (28953600 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 12) + C (-31848960 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 10) + C (12355200 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 8) + C (-2059200 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 6) + C (143000 : ℝ) * (radiusSq 40 ^ 4 * linear u ^ 4) + C (-3300 : ℝ) * (radiusSq 40 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 40 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 40 → ℝ) : MP 40 := -(C (-31848960 : ℝ) * (radiusSq 40 ^ 0 * linear u ^ 10)) + -(C (12355200 : ℝ) * (radiusSq 40 ^ 1 * linear u ^ 8)) + -(C (-2059200 : ℝ) * (radiusSq 40 ^ 2 * linear u ^ 6)) + -(C (143000 : ℝ) * (radiusSq 40 ^ 3 * linear u ^ 4)) + -(C (-3300 : ℝ) * (radiusSq 40 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 40 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (28953600 : ℝ) * t ^ 12 + (-31848960 : ℝ) * t ^ 10 + (12355200 : ℝ) * t ^ 8 + (-2059200 : ℝ) * t ^ 6 + (143000 : ℝ) * t ^ 4 + (-3300 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 40 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (28953600 : ℝ) 0 12).add (radial_term_hom u (-31848960 : ℝ) 1 10)).add (radial_term_hom u (12355200 : ℝ) 2 8)).add (radial_term_hom u (-2059200 : ℝ) 3 6)).add (radial_term_hom u (143000 : ℝ) 4 4)).add (radial_term_hom u (-3300 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 40 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 40 → ℝ) : C (28953600 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 40 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 40 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 28953600 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (f : ℝ → ℝ) (c : ℝ) (cap : ℕ) (hc : 0 < c)
    (hoff : ∀ i j, i ≠ j → f (∑ a, u i a * u j a) ≤ 0)
    (hlo : c * (N : ℝ)^2 ≤ ∑ i, ∑ j, f (∑ a, u i a * u j a))
    (hval : f 1 ≤ c * cap) : N ≤ cap := by
  classical
  have hup : (∑ i, ∑ j, f (∑ a, u i a * u j a)) ≤ (N : ℝ)*f 1 := by
    calc
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i=j then f 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : i=j
        · subst j
          simp only [if_true]
          have h1 : ∑ a, u i a * u i a = 1 := by simpa only [← pow_two] using hu i
          rw [h1]
        · simp only [h, if_false]
          exact hoff i j h
      _ = _ := by simp [mul_comm]
  have h := hlo.trans (hup.trans (mul_le_mul_of_nonneg_left hval (by positivity)))
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcN : 0 < c*(N : ℝ) := mul_pos hc hNp
    have h' : c*(N : ℝ)*(N : ℝ) ≤ c*(N : ℝ)*(cap : ℝ) := by nlinarith only [h]
    exact_mod_cast (le_of_mul_le_mul_left h' hcN)


theorem normalize_code {N : ℕ} {S : ℝ} (hS1 : 1 ≤ S) (hS2 : S ≤ 2)
    (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 40 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
      ∀ i j, i ≠ j → |∑ a, v i a*v j a| ≤ 1-1/(2*S) := by
  let sq (i : Fin N) := ∑ a, (u i a)^2
  let r (i : Fin N) := Real.sqrt (sq i)
  let R := Real.sqrt S
  have hr1 i : 1 ≤ r i := by
    dsimp [r,sq]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hn i).1
  have hr2 i : r i ≤ R := Real.sqrt_le_sqrt (hn i).2
  have hr_sq i : r i ^ 2 = sq i := Real.sq_sqrt (by dsimp [sq]; linarith [(hn i).1])
  have hR1 : 1 ≤ R := by dsimp [R]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hR2 : R^2 = S := Real.sq_sqrt (by linarith)
  let v : Fin N → Fin 40 → ℝ := fun i a => u i a / r i
  refine ⟨v, ?_, ?_⟩
  · intro i
    dsimp only [v]
    simp only [div_pow, ← Finset.sum_div, hr_sq]
    exact div_self (by dsimp [sq]; linarith [(hn i).1])
  · intro i j hij
    have hposi : 0 < r i := by linarith [hr1 i]
    have hposj : 0 < r j := by linarith [hr1 j]
    have hposR : 0 < R := by linarith
    let ip : ℝ := ∑ a, u i a * u j a
    have hminus : (∑ a, (u i a-u j a)^2) = sq i + sq j - 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hplus : (∑ a, (u i a+u j a)^2) = sq i + sq j + 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsep1 := (hsep i j hij).1
    have hsep2 := (hsep i j hij).2
    rw [hminus] at hsep1; rw [hplus] at hsep2
    have habs : 2 * |ip| ≤ sq i + sq j - 1 := by
      by_cases h : 0 ≤ ip
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg (lt_of_not_ge h)]; linarith
    have hdot : ∑ a, v i a * v j a = ip / (r i * r j) := by
      dsimp [v,ip]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, abs_div, abs_of_pos (mul_pos hposi hposj)]
    have hstep : |ip| / (r i*r j) ≤ (r i^2+r j^2-1)/(2*r i*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hr_sq, hr_sq]
      nlinarith [mul_nonneg (show 0 ≤ sq i+sq j-1-2*|ip| by linarith) (show 0 ≤ r i*r j by positivity)]
    have hstep1 : (r i^2+r j^2-1)/(2*r i*r j) ≤ (R^2+r j^2-1)/(2*R*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r i*R+1-r j^2 := by
        have h := mul_le_mul (hr1 i) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r i)
        nlinarith [hr_sq j, (hn j).2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*r j by positivity) (sub_nonneg.mpr (hr2 i))) hprod]
    have hstep2 : (R^2+r j^2-1)/(2*R*r j) ≤ (R^2+R^2-1)/(2*R*R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r j*R+1-R^2 := by
        have h := mul_le_mul (hr1 j) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r j)
        nlinarith [hR2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*R by positivity) (sub_nonneg.mpr (hr2 j))) hprod]
    have heq : (R^2+R^2-1)/(2*R*R) = 1-1/(2*S) := by
      rw [show 2*R*R=2*R^2 by ring,hR2]
      field_simp [show S ≠ 0 by linarith]
      ring
    exact (hstep.trans (hstep1.trans hstep2)).trans_eq heq


noncomputable def Fcap0 (t : ℝ) : ℝ := (641216729766412800000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((104937 : ℝ) / 4000000))^2 * (t^2 - ((10676741 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (15138556626360536918651301314816948949 : ℝ) + (186592015311387740291383209765834252519 : ℝ) * G2 t + (713900841254138436430013105741667303570 : ℝ) * G4 t + (280024373932199922037919751058130000000 : ℝ) * G6 t + (221653629270219176754616794000000000000 : ℝ) * G8 t + (133930118934306551450000000000000000000 : ℝ) * G10 t + (22146355885500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 24030447 := by
  apply spherical_bound u hu Fcap0 15138556626360536918651301314816948949 24030447 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (641216729766412800000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (186592015311387740291383209765834252519 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (713900841254138436430013105741667303570 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (280024373932199922037919751058130000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (221653629270219176754616794000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (133930118934306551450000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (22146355885500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

theorem rawCap0 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 24030447 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5001 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap1 (t : ℝ) : ℝ := (138276172534500000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * t^2 * (t^2 - ((1312499 : ℝ) / 50000000))^2 * (t^2 - ((5341571 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (3239804457420948751187084729827529889 : ℝ) + (40098046347833953354157872839594787659 : ℝ) * G2 t + (153588289930705205758504075237892257770 : ℝ) * G4 t + (60287068399916130806784344925625000000 : ℝ) * G6 t + (47747927440964765031734062500000000000 : ℝ) * G8 t + (28866262090195878906250000000000000000 : ℝ) * G10 t + (4775785136718750000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 24205101 := by
  apply spherical_bound u hu Fcap1 3239804457420948751187084729827529889 24205101 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (138276172534500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (40098046347833953354157872839594787659 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (153588289930705205758504075237892257770 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (60287068399916130806784344925625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (47747927440964765031734062500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (28866262090195878906250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4775785136718750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

theorem rawCap1 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2001 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 24205101 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2001 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap2 (t : ℝ) : ℝ := (15679757851570312500000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((657919 : ℝ) / 25000000))^2 * (t^2 - ((1337749 : ℝ) / 12500000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (362609632335121072027478360934130101 : ℝ) + (4518499570395612232017840739588133031 : ℝ) * G2 t + (17334917555113693262191403803732127930 : ℝ) * G4 t + (6812081174189443184649600863140625000 : ℝ) * G6 t + (5401060976511752052909052734375000000 : ℝ) * G8 t + (3269010597162565368652343750000000000 : ℝ) * G10 t + (541547781677246093750000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 24501391 := by
  apply spherical_bound u hu Fcap2 362609632335121072027478360934130101 24501391 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (15679757851570312500000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4518499570395612232017840739588133031 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (17334917555113693262191403803732127930 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (6812081174189443184649600863140625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5401060976511752052909052734375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3269010597162565368652343750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (541547781677246093750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

theorem rawCap2 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 24501391 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1001 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap3 (t : ℝ) : ℝ := (1004507254876125000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * t^2 * (t^2 - ((2634299 : ℝ) / 100000000))^2 * (t^2 - ((1340107 : ℝ) / 12500000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (22927847491268217972318518010165308181 : ℝ) + (287702232902775916923893532251700065511 : ℝ) * G2 t + (1105608738177034077577521442327862882330 : ℝ) * G4 t + (434959707771478297952706436007890625000 : ℝ) * G6 t + (345229255935856887912233232421875000000 : ℝ) * G8 t + (209181601093073702392578125000000000000 : ℝ) * G10 t + (34693691108398437500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 24804410 := by
  apply spherical_bound u hu Fcap3 22927847491268217972318518010165308181 24804410 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (1004507254876125000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (287702232902775916923893532251700065511 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1105608738177034077577521442327862882330 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (434959707771478297952706436007890625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (345229255935856887912233232421875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (209181601093073702392578125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (34693691108398437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

theorem rawCap3 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2003 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 24804410 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2003 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap4 (t : ℝ) : ℝ := (10055105080020000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((264099 : ℝ) / 10000000))^2 * (t^2 - ((5365763 : ℝ) / 50000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (226514455171300629903748282212631029 : ℝ) + (2862723252580469505603939495362568999 : ℝ) * G2 t + (11021191022488366241229018920524937970 : ℝ) * G4 t + (4341054760481459264844593041475000000 : ℝ) * G6 t + (3448926386134520587849162500000000000 : ℝ) * G8 t + (2091758669842113593750000000000000000 : ℝ) * G10 t + (347283414843750000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 25114331 := by
  apply spherical_bound u hu Fcap4 226514455171300629903748282212631029 25114331 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (10055105080020000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2862723252580469505603939495362568999 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (11021191022488366241229018920524937970 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4341054760481459264844593041475000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3448926386134520587849162500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2091758669842113593750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (347283414843750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

theorem rawCap4 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 25114331 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap5 (t : ℝ) : ℝ := (16120296264072000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((2650319 : ℝ) / 100000000))^2 * (t^2 - ((10769301 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (353496215102651376711826888779049904109 : ℝ) + (4532630133593987712294481107582230866479 : ℝ) * G2 t + (17508112751512000218530793547965680962370 : ℝ) * G4 t + (6911799610933977698439903615832500000000 : ℝ) * G6 t + (5503135398738165524535911250000000000000 : ℝ) * G8 t + (3345188962118633437500000000000000000000 : ℝ) * G10 t + (556763105937500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 25756036 := by
  apply spherical_bound u hu Fcap5 353496215102651376711826888779049904109 25756036 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (16120296264072000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4532630133593987712294481107582230866479 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (17508112751512000218530793547965680962370 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (6911799610933977698439903615832500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5503135398738165524535911250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3345188962118633437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (556763105937500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap5]

theorem rawCap5 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1003 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 25756036 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1003 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap6 (t : ℝ) : ℝ := (1009528528008000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((2659661 : ℝ) / 100000000))^2 * (t^2 - ((10798883 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (21541462267451532980826210715573282479 : ℝ) + (280408228940644269834475850642728516449 : ℝ) * G2 t + (1086993131416356246649088606037155233970 : ℝ) * G4 t + (430123781073522049562208543222000000000 : ℝ) * G6 t + (343166682022221641145086250000000000000 : ℝ) * G8 t + (209030358406229250000000000000000000000 : ℝ) * G10 t + (34867115937500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 26428568 := by
  apply spherical_bound u hu Fcap6 21541462267451532980826210715573282479 26428568 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (1009528528008000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (280408228940644269834475850642728516449 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1086993131416356246649088606037155233970 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (430123781073522049562208543222000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (343166682022221641145086250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (209030358406229250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (34867115937500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap6]

theorem rawCap6 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((251 : ℝ) / 250))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 26428568 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((251 : ℝ) / 250)) (by norm_num) (by norm_num) u hn hs
  exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap7 (t : ℝ) : ℝ := (161846486802000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1334509 : ℝ) / 50000000))^2 * (t^2 - ((10828479 : ℝ) / 100000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (3358569527801143112431912474029733461 : ℝ) + (44406607950586504928829174957087049191 : ℝ) * G2 t + (172760496750627907913471504658369815730 : ℝ) * G4 t + (68521912761895242652275129685062500000 : ℝ) * G6 t + (54781689645123100331507343750000000000 : ℝ) * G8 t + (33437592891050433593750000000000000000 : ℝ) * G10 t + (5589857109375000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 27134282 := by
  apply spherical_bound u hu Fcap7 3358569527801143112431912474029733461 27134282 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (161846486802000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (44406607950586504928829174957087049191 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (172760496750627907913471504658369815730 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (68521912761895242652275129685062500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (54781689645123100331507343750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (33437592891050433593750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5589857109375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap7]

theorem rawCap7 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((201 : ℝ) / 200))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 27134282 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((201 : ℝ) / 200)) (by norm_num) (by norm_num) u hn hs
  exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap8 (t : ℝ) : ℝ := (2602443115272000000000000000000000000000000000 : ℝ) * (t^2 - ((41209 : ℝ) / 162409)) * t^2 * (t^2 - ((2694537 : ℝ) / 100000000))^2 * (t^2 - ((10906691 : ℝ) / 100000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (50225687155432848845669659161603789741 : ℝ) + (692173218421941426501898103292887729871 : ℝ) * G2 t + (2717088815771268113749641506238783940130 : ℝ) * G4 t + (1084017404496340654245178362421500000000 : ℝ) * G6 t + (871183082041830203233211250000000000000 : ℝ) * G8 t + (534578768089766812500000000000000000000 : ℝ) * G10 t + (89883230937500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((203 : ℝ) / 403)) : N ≤ 29061131 := by
  apply spherical_bound u hu Fcap8 50225687155432848845669659161603789741 29061131 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((41209 : ℝ) / 162409) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (2602443115272000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (692173218421941426501898103292887729871 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2717088815771268113749641506238783940130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1084017404496340654245178362421500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (871183082041830203233211250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (534578768089766812500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (89883230937500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap8]

theorem rawCap8 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((403 : ℝ) / 400))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 29061131 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((403 : ℝ) / 400)) (by norm_num) (by norm_num) u hn hs
  exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap9 (t : ℝ) : ℝ := (2615374489728000000000000000000000000000 : ℝ) * (t^2 - ((2601 : ℝ) / 10201)) * t^2 * (t^2 - ((271601 : ℝ) / 10000000))^2 * (t^2 - ((439067 : ℝ) / 4000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (46752597165963772698231463988349 : ℝ) + (674354003319070171251300908729919 : ℝ) * G2 t + (2672420227226382160847617657241570 : ℝ) * G4 t + (1072594433173779260935759642500000 : ℝ) * G6 t + (866439560737163113197750000000000 : ℝ) * G8 t + (534364569337788750000000000000000 : ℝ) * G10 t + (90329855000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 40 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((51 : ℝ) / 101)) : N ≤ 31260028 := by
  apply spherical_bound u hu Fcap9 46752597165963772698231463988349 31260028 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((2601 : ℝ) / 10201) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (2615374489728000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (674354003319070171251300908729919 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2672420227226382160847617657241570 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1072594433173779260935759642500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (866439560737163113197750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (534364569337788750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (90329855000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap9]

theorem rawCap9 {N : ℕ} (u : Fin N → Fin 40 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 31260028 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((101 : ℝ) / 100)) (by norm_num) (by norm_num) u hn hs
  exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D40
