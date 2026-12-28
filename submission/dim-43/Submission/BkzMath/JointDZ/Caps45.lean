import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D45
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 45 → ℝ) : MP 45 := C (45 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 45 → ℝ) : MP 45 := -(C (-1 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (45 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 45 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (45 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 45 → ℝ) : C (45 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 45 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 45 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 45 → ℝ) : MP 45 := C (2303 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 4) + C (-282 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 45 → ℝ) : MP 45 := -(C (-282 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (2303 : ℝ) * t ^ 4 + (-282 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 45 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (2303 : ℝ) 0 4).add (radial_term_hom u (-282 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 45 → ℝ) : C (2303 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 45 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 2303 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 45 → ℝ) : MP 45 := C (44149 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 6) + C (-12495 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 4) + C (735 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 45 → ℝ) : MP 45 := -(C (-12495 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 4)) + -(C (735 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (44149 : ℝ) * t ^ 6 + (-12495 : ℝ) * t ^ 4 + (735 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 45 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (44149 : ℝ) 0 6).add (radial_term_hom u (-12495 : ℝ) 1 4)).add (radial_term_hom u (735 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 45 → ℝ) : C (44149 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 45 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 44149 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 45 → ℝ) : MP 45 := C (564927 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 8) + C (-277508 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 6) + C (37842 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 4) + C (-1428 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 45 → ℝ) : MP 45 := -(C (-277508 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 6)) + -(C (37842 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 4)) + -(C (-1428 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (564927 : ℝ) * t ^ 8 + (-277508 : ℝ) * t ^ 6 + (37842 : ℝ) * t ^ 4 + (-1428 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 45 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (564927 : ℝ) 0 8).add (radial_term_hom u (-277508 : ℝ) 1 6)).add (radial_term_hom u (37842 : ℝ) 2 4)).add (radial_term_hom u (-1428 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 45 → ℝ) : C (564927 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 45 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 564927 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 45 → ℝ) : MP 45 := C (39866123 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 10) + C (-29409435 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 8) + C (6978510 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 6) + C (-612150 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 4) + C (16695 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 2) + C (-63 : ℝ) * (radiusSq 45 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 45 → ℝ) : MP 45 := -(C (-29409435 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 8)) + -(C (6978510 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 6)) + -(C (-612150 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 4)) + -(C (16695 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 2)) + -(C (-63 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (39866123 : ℝ) * t ^ 10 + (-29409435 : ℝ) * t ^ 8 + (6978510 : ℝ) * t ^ 6 + (-612150 : ℝ) * t ^ 4 + (16695 : ℝ) * t ^ 2 + (-63 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 45 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (39866123 : ℝ) 0 10).add (radial_term_hom u (-29409435 : ℝ) 1 8)).add (radial_term_hom u (6978510 : ℝ) 2 6)).add (radial_term_hom u (-612150 : ℝ) 3 4)).add (radial_term_hom u (16695 : ℝ) 4 2)).add (radial_term_hom u (-63 : ℝ) 5 0)
lemma H10_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 45 → ℝ) : C (39866123 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 45 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 39866123 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 45 → ℝ) : MP 45 := C (31113355 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 12) + C (-31592022 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 10) + C (11282865 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 8) + C (-1726340 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 6) + C (109725 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 4) + C (-2310 : ℝ) * (radiusSq 45 ^ 5 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 45 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 45 → ℝ) : MP 45 := -(C (-31592022 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 10)) + -(C (11282865 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 8)) + -(C (-1726340 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 6)) + -(C (109725 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 4)) + -(C (-2310 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 45 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (31113355 : ℝ) * t ^ 12 + (-31592022 : ℝ) * t ^ 10 + (11282865 : ℝ) * t ^ 8 + (-1726340 : ℝ) * t ^ 6 + (109725 : ℝ) * t ^ 4 + (-2310 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 45 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (31113355 : ℝ) 0 12).add (radial_term_hom u (-31592022 : ℝ) 1 10)).add (radial_term_hom u (11282865 : ℝ) 2 8)).add (radial_term_hom u (-1726340 : ℝ) 3 6)).add (radial_term_hom u (109725 : ℝ) 4 4)).add (radial_term_hom u (-2310 : ℝ) 5 2)).add (radial_term_hom u (7 : ℝ) 6 0)
lemma H12_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 45 → ℝ) : C (31113355 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 45 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 31113355 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 45 → ℝ) : MP 45 := C (316125363 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 14) + C (-416918957 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 12) + C (205348143 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 10) + C (-47388033 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 8) + C (5265337 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 6) + C (-258951 : ℝ) * (radiusSq 45 ^ 5 * linear u ^ 4) + C (4389 : ℝ) * (radiusSq 45 ^ 6 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 45 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 45 → ℝ) : MP 45 := -(C (-416918957 : ℝ) * (radiusSq 45 ^ 0 * linear u ^ 12)) + -(C (205348143 : ℝ) * (radiusSq 45 ^ 1 * linear u ^ 10)) + -(C (-47388033 : ℝ) * (radiusSq 45 ^ 2 * linear u ^ 8)) + -(C (5265337 : ℝ) * (radiusSq 45 ^ 3 * linear u ^ 6)) + -(C (-258951 : ℝ) * (radiusSq 45 ^ 4 * linear u ^ 4)) + -(C (4389 : ℝ) * (radiusSq 45 ^ 5 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 45 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (316125363 : ℝ) * t ^ 14 + (-416918957 : ℝ) * t ^ 12 + (205348143 : ℝ) * t ^ 10 + (-47388033 : ℝ) * t ^ 8 + (5265337 : ℝ) * t ^ 6 + (-258951 : ℝ) * t ^ 4 + (4389 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 45 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (316125363 : ℝ) 0 14).add (radial_term_hom u (-416918957 : ℝ) 1 12)).add (radial_term_hom u (205348143 : ℝ) 2 10)).add (radial_term_hom u (-47388033 : ℝ) 3 8)).add (radial_term_hom u (5265337 : ℝ) 4 6)).add (radial_term_hom u (-258951 : ℝ) 5 4)).add (radial_term_hom u (4389 : ℝ) 6 2)).add (radial_term_hom u (-11 : ℝ) 7 0)
lemma H14_lap (u : Fin 45 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 45 → ℝ) : C (316125363 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 45 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 45 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 316125363 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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
    (u : Fin N → Fin 45 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 45 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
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
  let v : Fin N → Fin 45 → ℝ := fun i a => u i a / r i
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


noncomputable def Fcap0 (t : ℝ) : ℝ := (56394079574578555445836200000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((358469 : ℝ) / 100000000))^2 * (t^2 - ((736351 : ℝ) / 20000000))^2 * (t^2 - ((11536313 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (190068290122828961174618421923174576466620081008903761187523036 : ℝ) + (1986941344112229852974532451008186716651076409658973618600781181 : ℝ) * G2 t + (2727918084296059739559258025553313718161748016688309203400000000 : ℝ) * G4 t + (3680381639665282878033450106742510484610334572782000000000000000 : ℝ) * G6 t + (3562445893127667432499561221693424648207200000000000000000000000 : ℝ) * G8 t + (326433045159063432117858563764020000000000000000000000000000000 : ℝ) * G10 t + (1371745619266831811365994400000000000000000000000000000000000000 : ℝ) * G12 t + (178391505950057400000000000000000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 160296340 := by
  apply spherical_bound u hu Fcap0 190068290122828961174618421923174576466620081008903761187523036 160296340 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (56394079574578555445836200000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1986941344112229852974532451008186716651076409658973618600781181 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2727918084296059739559258025553313718161748016688309203400000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3680381639665282878033450106742510484610334572782000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3562445893127667432499561221693424648207200000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (326433045159063432117858563764020000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1371745619266831811365994400000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (178391505950057400000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0]

theorem rawCap0 {N : ℕ} (u : Fin N → Fin 45 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 160296340 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1001 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap1 (t : ℝ) : ℝ := (75417625911150174286635000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((40401 : ℝ) / 160801)) * (t^2 - ((370137 : ℝ) / 100000000))^2 * (t^2 - ((3741077 : ℝ) / 100000000))^2 * (t^2 - ((11613457 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (247112802944804028967476897396342609895310601754867013820557532 : ℝ) + (2599333105523554170752025914914719544928912753907916468635865647 : ℝ) * G2 t + (3580073378290938095570124368790205331418373493879528961000000000 : ℝ) * G4 t + (4844448467828057898734004954598618496665860762250000000000000000 : ℝ) * G6 t + (4704157258812719941185390642623196022700000000000000000000000000 : ℝ) * G8 t + (432601386917456752982523579157500000000000000000000000000000000 : ℝ) * G10 t + (1825483548947938331373460000000000000000000000000000000000000000 : ℝ) * G12 t + (238568728543145000000000000000000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((201 : ℝ) / 401)) : N ≤ 164190760 := by
  apply spherical_bound u hu Fcap1 247112802944804028967476897396342609895310601754867013820557532 164190760 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((40401 : ℝ) / 160801) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (75417625911150174286635000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2599333105523554170752025914914719544928912753907916468635865647 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3580073378290938095570124368790205331418373493879528961000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4844448467828057898734004954598618496665860762250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4704157258812719941185390642623196022700000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (432601386917456752982523579157500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1825483548947938331373460000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (238568728543145000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1]

theorem rawCap1 {N : ℕ} (u : Fin N → Fin 45 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((401 : ℝ) / 400))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 164190760 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((401 : ℝ) / 400)) (by norm_num) (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap2 (t : ℝ) : ℝ := (69046469328900516822509765625000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * (t^2 - ((96863 : ℝ) / 25000000))^2 * (t^2 - ((479131 : ℝ) / 12500000))^2 * (t^2 - ((5869893 : ℝ) / 50000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (215776803221867673033238326252267750303608706051010296764 : ℝ) + (2295040581276241642863830311720402075205325391286684619869 : ℝ) * G2 t + (3178229044631385381930905650705969842636368686591125000000 : ℝ) * G4 t + (4322065990480167713072356129465029730086353906250000000000 : ℝ) * G6 t + (4218976958324214595575546856619741367187500000000000000000 : ℝ) * G8 t + (390269981981433896221741630371093750000000000000000000000 : ℝ) * G10 t + (1658048632340703480732421875000000000000000000000000000000 : ℝ) * G12 t + (218414836043701171875000000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 45 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 170986296 := by
  apply spherical_bound u hu Fcap2 215776803221867673033238326252267750303608706051010296764 170986296 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (69046469328900516822509765625000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2295040581276241642863830311720402075205325391286684619869 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3178229044631385381930905650705969842636368686591125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4322065990480167713072356129465029730086353906250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4218976958324214595575546856619741367187500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (390269981981433896221741630371093750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1658048632340703480732421875000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (218414836043701171875000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2]

theorem rawCap2 {N : ℕ} (u : Fin N → Fin 45 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((201 : ℝ) / 200))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 170986296 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((201 : ℝ) / 200)) (by norm_num) (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D45
