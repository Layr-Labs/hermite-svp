import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim50
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 50 → ℝ) : MP 50 := C (50 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 50 → ℝ) : MP 50 := -(C (-1 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (50 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 50 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (50 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 50 → ℝ) : C (50 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 50 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 50 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 50 → ℝ) : MP 50 := C (936 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 4) + C (-104 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 50 → ℝ) : MP 50 := -(C (-104 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (936 : ℝ) * t ^ 4 + (-104 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 50 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (936 : ℝ) 0 4).add (radial_term_hom u (-104 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 50 → ℝ) : C (936 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 50 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 936 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 50 → ℝ) : MP 50 := C (58464 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 6) + C (-15120 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 4) + C (810 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 50 → ℝ) : MP 50 := -(C (-15120 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 4)) + -(C (810 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (58464 : ℝ) * t ^ 6 + (-15120 : ℝ) * t ^ 4 + (810 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 50 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (58464 : ℝ) 0 6).add (radial_term_hom u (-15120 : ℝ) 1 4)).add (radial_term_hom u (810 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0))
lemma H6_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 50 → ℝ) : C (58464 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 50 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 58464 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 50 → ℝ) : MP 50 := C (115072 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 8) + C (-51968 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 6) + C (6496 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 4) + C (-224 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 50 → ℝ) : MP 50 := -(C (-51968 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 6)) + -(C (6496 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 4)) + -(C (-224 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (115072 : ℝ) * t ^ 8 + (-51968 : ℝ) * t ^ 6 + (6496 : ℝ) * t ^ 4 + (-224 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 50 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (115072 : ℝ) 0 8).add (radial_term_hom u (-51968 : ℝ) 1 6)).add (radial_term_hom u (6496 : ℝ) 2 4)).add (radial_term_hom u (-224 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0))
lemma H8_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 50 → ℝ) : C (115072 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 50 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 115072 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 50 → ℝ) : MP 50 := C (20252672 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 10) + C (-13808640 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 8) + C (3020640 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 6) + C (-243600 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 4) + C (6090 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 2) + C (-21 : ℝ) * (radiusSq 50 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 50 → ℝ) : MP 50 := -(C (-13808640 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 8)) + -(C (3020640 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 6)) + -(C (-243600 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 4)) + -(C (6090 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 2)) + -(C (-21 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (20252672 : ℝ) * t ^ 10 + (-13808640 : ℝ) * t ^ 8 + (3020640 : ℝ) * t ^ 6 + (-243600 : ℝ) * t ^ 4 + (6090 : ℝ) * t ^ 2 + (-21 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 50 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (20252672 : ℝ) 0 10).add (radial_term_hom u (-13808640 : ℝ) 1 8)).add (radial_term_hom u (3020640 : ℝ) 2 6)).add (radial_term_hom u (-243600 : ℝ) 3 4)).add (radial_term_hom u (6090 : ℝ) 4 2)).add (radial_term_hom u (-21 : ℝ) 5 0))
lemma H10_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 50 → ℝ) : C (20252672 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 50 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 20252672 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 50 → ℝ) : MP 50 := C (151101440 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 12) + C (-142467072 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 10) + C (47139840 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 8) + C (-6666240 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 6) + C (390600 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 4) + C (-7560 : ℝ) * (radiusSq 50 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 50 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 50 → ℝ) : MP 50 := -(C (-142467072 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 10)) + -(C (47139840 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 8)) + -(C (-6666240 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 6)) + -(C (390600 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 4)) + -(C (-7560 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 50 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (151101440 : ℝ) * t ^ 12 + (-142467072 : ℝ) * t ^ 10 + (47139840 : ℝ) * t ^ 8 + (-6666240 : ℝ) * t ^ 6 + (390600 : ℝ) * t ^ 4 + (-7560 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 50 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (151101440 : ℝ) 0 12).add (radial_term_hom u (-142467072 : ℝ) 1 10)).add (radial_term_hom u (47139840 : ℝ) 2 8)).add (radial_term_hom u (-6666240 : ℝ) 3 6)).add (radial_term_hom u (390600 : ℝ) 4 4)).add (radial_term_hom u (-7560 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0))
lemma H12_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 50 → ℝ) : C (151101440 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 50 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 151101440 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 50 → ℝ) : MP 50 := C (1916829696 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 14) + C (-2357182464 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 12) + C (1080375296 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 10) + C (-231508992 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 8) + C (23831808 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 6) + C (-1083264 : ℝ) * (radiusSq 50 ^ 5 * linear u ^ 4) + C (16926 : ℝ) * (radiusSq 50 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 50 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 50 → ℝ) : MP 50 := -(C (-2357182464 : ℝ) * (radiusSq 50 ^ 0 * linear u ^ 12)) + -(C (1080375296 : ℝ) * (radiusSq 50 ^ 1 * linear u ^ 10)) + -(C (-231508992 : ℝ) * (radiusSq 50 ^ 2 * linear u ^ 8)) + -(C (23831808 : ℝ) * (radiusSq 50 ^ 3 * linear u ^ 6)) + -(C (-1083264 : ℝ) * (radiusSq 50 ^ 4 * linear u ^ 4)) + -(C (16926 : ℝ) * (radiusSq 50 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 50 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (1916829696 : ℝ) * t ^ 14 + (-2357182464 : ℝ) * t ^ 12 + (1080375296 : ℝ) * t ^ 10 + (-231508992 : ℝ) * t ^ 8 + (23831808 : ℝ) * t ^ 6 + (-1083264 : ℝ) * t ^ 4 + (16926 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 50 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact ((((((((radial_term_hom u (1916829696 : ℝ) 0 14).add (radial_term_hom u (-2357182464 : ℝ) 1 12)).add (radial_term_hom u (1080375296 : ℝ) 2 10)).add (radial_term_hom u (-231508992 : ℝ) 3 8)).add (radial_term_hom u (23831808 : ℝ) 4 6)).add (radial_term_hom u (-1083264 : ℝ) 5 4)).add (radial_term_hom u (16926 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0))
lemma H14_lap (u : Fin 50 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 50 → ℝ) : C (1916829696 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 50 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 50 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 1916829696 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

end JointDZ.Dim50
