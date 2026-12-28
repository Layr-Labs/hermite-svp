import Submission.BkzMath.JointDZ.Harmonic

open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D47
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
noncomputable def H2 (u : Fin 47 → ℝ) : MP 47 := C (47 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 47 → ℝ) : MP 47 := -(C (-1 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (47 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 47 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (47 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 47 → ℝ) : C (47 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 47 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 47 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 47 → ℝ) : MP 47 := C (833 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 4) + C (-98 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 47 → ℝ) : MP 47 := -(C (-98 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (833 : ℝ) * t ^ 4 + (-98 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 47 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (833 : ℝ) 0 4).add (radial_term_hom u (-98 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 47 → ℝ) : C (833 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 47 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 833 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 47 → ℝ) : MP 47 := C (9911 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 6) + C (-2703 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 4) + C (153 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 47 → ℝ) : MP 47 := -(C (-2703 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 4)) + -(C (153 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (9911 : ℝ) * t ^ 6 + (-2703 : ℝ) * t ^ 4 + (153 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 47 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (9911 : ℝ) 0 6).add (radial_term_hom u (-2703 : ℝ) 1 4)).add (radial_term_hom u (153 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 47 → ℝ) : C (9911 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 47 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 9911 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 47 → ℝ) : MP 47 := C (653543 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 8) + C (-310156 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 6) + C (40810 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 4) + C (-1484 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 47 → ℝ) : MP 47 := -(C (-310156 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 6)) + -(C (40810 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 4)) + -(C (-1484 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (653543 : ℝ) * t ^ 8 + (-310156 : ℝ) * t ^ 6 + (40810 : ℝ) * t ^ 4 + (-1484 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 47 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (653543 : ℝ) 0 8).add (radial_term_hom u (-310156 : ℝ) 1 6)).add (radial_term_hom u (40810 : ℝ) 2 4)).add (radial_term_hom u (-1484 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0))
lemma H8_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 47 → ℝ) : C (653543 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 47 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 653543 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 47 → ℝ) : MP 47 := C (5265337 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 10) + C (-3760955 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 8) + C (863170 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 6) + C (-73150 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 4) + C (1925 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 47 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 47 → ℝ) : MP 47 := -(C (-3760955 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 8)) + -(C (863170 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 6)) + -(C (-73150 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 4)) + -(C (1925 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (5265337 : ℝ) * t ^ 10 + (-3760955 : ℝ) * t ^ 8 + (863170 : ℝ) * t ^ 6 + (-73150 : ℝ) * t ^ 4 + (1925 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 47 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (5265337 : ℝ) 0 10).add (radial_term_hom u (-3760955 : ℝ) 1 8)).add (radial_term_hom u (863170 : ℝ) 2 6)).add (radial_term_hom u (-73150 : ℝ) 3 4)).add (radial_term_hom u (1925 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0))
lemma H10_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 47 → ℝ) : C (5265337 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 47 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 5265337 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 47 → ℝ) : MP 47 := C (59559851 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 12) + C (-58670898 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 10) + C (20309157 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 8) + C (-3008764 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 6) + C (184965 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 4) + C (-3762 : ℝ) * (radiusSq 47 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 47 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 47 → ℝ) : MP 47 := -(C (-58670898 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 10)) + -(C (20309157 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 8)) + -(C (-3008764 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 6)) + -(C (184965 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 4)) + -(C (-3762 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 47 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (59559851 : ℝ) * t ^ 12 + (-58670898 : ℝ) * t ^ 10 + (20309157 : ℝ) * t ^ 8 + (-3008764 : ℝ) * t ^ 6 + (184965 : ℝ) * t ^ 4 + (-3762 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 47 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (59559851 : ℝ) 0 12).add (radial_term_hom u (-58670898 : ℝ) 1 10)).add (radial_term_hom u (20309157 : ℝ) 2 8)).add (radial_term_hom u (-3008764 : ℝ) 3 6)).add (radial_term_hom u (184965 : ℝ) 4 4)).add (radial_term_hom u (-3762 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0))
lemma H12_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 47 → ℝ) : C (59559851 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 47 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 59559851 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 47 → ℝ) : MP 47 := C (393770189 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 14) + C (-504691369 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 12) + C (241374133 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 10) + C (-54038985 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 8) + C (5819583 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 6) + C (-277123 : ℝ) * (radiusSq 47 ^ 5 * linear u ^ 4) + C (4543 : ℝ) * (radiusSq 47 ^ 6 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 47 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 47 → ℝ) : MP 47 := -(C (-504691369 : ℝ) * (radiusSq 47 ^ 0 * linear u ^ 12)) + -(C (241374133 : ℝ) * (radiusSq 47 ^ 1 * linear u ^ 10)) + -(C (-54038985 : ℝ) * (radiusSq 47 ^ 2 * linear u ^ 8)) + -(C (5819583 : ℝ) * (radiusSq 47 ^ 3 * linear u ^ 6)) + -(C (-277123 : ℝ) * (radiusSq 47 ^ 4 * linear u ^ 4)) + -(C (4543 : ℝ) * (radiusSq 47 ^ 5 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 47 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (393770189 : ℝ) * t ^ 14 + (-504691369 : ℝ) * t ^ 12 + (241374133 : ℝ) * t ^ 10 + (-54038985 : ℝ) * t ^ 8 + (5819583 : ℝ) * t ^ 6 + (-277123 : ℝ) * t ^ 4 + (4543 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 47 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact ((((((((radial_term_hom u (393770189 : ℝ) 0 14).add (radial_term_hom u (-504691369 : ℝ) 1 12)).add (radial_term_hom u (241374133 : ℝ) 2 10)).add (radial_term_hom u (-54038985 : ℝ) 3 8)).add (radial_term_hom u (5819583 : ℝ) 4 6)).add (radial_term_hom u (-277123 : ℝ) 5 4)).add (radial_term_hom u (4543 : ℝ) 6 2)).add (radial_term_hom u (-11 : ℝ) 7 0))
lemma H14_lap (u : Fin 47 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 47 → ℝ) : C (393770189 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 47 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 47 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 393770189 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

end JointDZ.D47
