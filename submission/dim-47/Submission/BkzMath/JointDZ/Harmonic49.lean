import Submission.BkzMath.JointDZ.Harmonic

open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D49
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
noncomputable def H2 (u : Fin 49 → ℝ) : MP 49 := C (49 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 49 → ℝ) : MP 49 := -(C (-1 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (49 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 49 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (49 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 49 → ℝ) : C (49 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 49 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 49 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 49 → ℝ) : MP 49 := C (901 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 4) + C (-102 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 49 → ℝ) : MP 49 := -(C (-102 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (901 : ℝ) * t ^ 4 + (-102 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 49 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (901 : ℝ) 0 4).add (radial_term_hom u (-102 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 49 → ℝ) : C (901 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 49 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 901 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 49 → ℝ) : MP 49 := C (11077 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 6) + C (-2915 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 4) + C (159 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 49 → ℝ) : MP 49 := -(C (-2915 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 4)) + -(C (159 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (11077 : ℝ) * t ^ 6 + (-2915 : ℝ) * t ^ 4 + (159 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 49 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (11077 : ℝ) 0 6).add (radial_term_hom u (-2915 : ℝ) 1 4)).add (radial_term_hom u (159 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 49 → ℝ) : C (11077 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 49 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 11077 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 49 → ℝ) : MP 49 := C (752191 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 8) + C (-345268 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 6) + C (43890 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 4) + C (-1540 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 49 → ℝ) : MP 49 := -(C (-345268 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 6)) + -(C (43890 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 4)) + -(C (-1540 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (752191 : ℝ) * t ^ 8 + (-345268 : ℝ) * t ^ 6 + (43890 : ℝ) * t ^ 4 + (-1540 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 49 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (752191 : ℝ) 0 8).add (radial_term_hom u (-345268 : ℝ) 1 6)).add (radial_term_hom u (43890 : ℝ) 2 4)).add (radial_term_hom u (-1540 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0))
lemma H8_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 49 → ℝ) : C (752191 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 49 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 752191 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 49 → ℝ) : MP 49 := C (888953 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 10) + C (-615429 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 8) + C (136762 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 6) + C (-11210 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 4) + C (285 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 49 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 49 → ℝ) : MP 49 := -(C (-615429 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 8)) + -(C (136762 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 6)) + -(C (-11210 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 4)) + -(C (285 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (888953 : ℝ) * t ^ 10 + (-615429 : ℝ) * t ^ 8 + (136762 : ℝ) * t ^ 6 + (-11210 : ℝ) * t ^ 4 + (285 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 49 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (888953 : ℝ) 0 10).add (radial_term_hom u (-615429 : ℝ) 1 8)).add (radial_term_hom u (136762 : ℝ) 2 6)).add (radial_term_hom u (-11210 : ℝ) 3 4)).add (radial_term_hom u (285 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0))
lemma H10_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 49 → ℝ) : C (888953 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 49 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 888953 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 49 → ℝ) : MP 49 := C (72098767 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 12) + C (-68964038 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 10) + C (23159565 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 8) + C (-3325476 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 6) + C (197945 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 4) + C (-3894 : ℝ) * (radiusSq 49 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 49 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 49 → ℝ) : MP 49 := -(C (-68964038 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 10)) + -(C (23159565 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 8)) + -(C (-3325476 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 6)) + -(C (197945 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 4)) + -(C (-3894 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 49 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (72098767 : ℝ) * t ^ 12 + (-68964038 : ℝ) * t ^ 10 + (23159565 : ℝ) * t ^ 8 + (-3325476 : ℝ) * t ^ 6 + (197945 : ℝ) * t ^ 4 + (-3894 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 49 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (72098767 : ℝ) 0 12).add (radial_term_hom u (-68964038 : ℝ) 1 10)).add (radial_term_hom u (23159565 : ℝ) 2 8)).add (radial_term_hom u (-3325476 : ℝ) 3 6)).add (radial_term_hom u (197945 : ℝ) 4 4)).add (radial_term_hom u (-3894 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0))
lemma H12_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 49 → ℝ) : C (72098767 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 49 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 72098767 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 49 → ℝ) : MP 49 := C (487207183 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 14) + C (-607340461 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 12) + C (282285003 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 10) + C (-61366305 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 8) + C (6411405 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 6) + C (-295911 : ℝ) * (radiusSq 49 ^ 5 * linear u ^ 4) + C (4697 : ℝ) * (radiusSq 49 ^ 6 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 49 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 49 → ℝ) : MP 49 := -(C (-607340461 : ℝ) * (radiusSq 49 ^ 0 * linear u ^ 12)) + -(C (282285003 : ℝ) * (radiusSq 49 ^ 1 * linear u ^ 10)) + -(C (-61366305 : ℝ) * (radiusSq 49 ^ 2 * linear u ^ 8)) + -(C (6411405 : ℝ) * (radiusSq 49 ^ 3 * linear u ^ 6)) + -(C (-295911 : ℝ) * (radiusSq 49 ^ 4 * linear u ^ 4)) + -(C (4697 : ℝ) * (radiusSq 49 ^ 5 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 49 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (487207183 : ℝ) * t ^ 14 + (-607340461 : ℝ) * t ^ 12 + (282285003 : ℝ) * t ^ 10 + (-61366305 : ℝ) * t ^ 8 + (6411405 : ℝ) * t ^ 6 + (-295911 : ℝ) * t ^ 4 + (4697 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 49 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact ((((((((radial_term_hom u (487207183 : ℝ) 0 14).add (radial_term_hom u (-607340461 : ℝ) 1 12)).add (radial_term_hom u (282285003 : ℝ) 2 10)).add (radial_term_hom u (-61366305 : ℝ) 3 8)).add (radial_term_hom u (6411405 : ℝ) 4 6)).add (radial_term_hom u (-295911 : ℝ) 5 4)).add (radial_term_hom u (4697 : ℝ) 6 2)).add (radial_term_hom u (-11 : ℝ) 7 0))
lemma H14_lap (u : Fin 49 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 49 → ℝ) : C (487207183 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 49 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 49 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 487207183 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

end JointDZ.D49
