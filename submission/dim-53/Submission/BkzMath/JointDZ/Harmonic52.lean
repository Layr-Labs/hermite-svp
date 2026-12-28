import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D52
open JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 52 → ℝ) : MP 52 := C (52 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 52 → ℝ) : MP 52 := -(C (-1 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (52 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 52 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (52 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 52 → ℝ) : C (52 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 52 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 52 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 52 → ℝ) : MP 52 := C (1008 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 4) + C (-108 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 52 → ℝ) : MP 52 := -(C (-108 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1008 : ℝ) * t ^ 4 + (-108 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 52 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1008 : ℝ) 0 4).add (radial_term_hom u (-108 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 52 → ℝ) : C (1008 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 52 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1008 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 52 → ℝ) : MP 52 := C (12992 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 6) + C (-3248 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 4) + C (168 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 52 → ℝ) : MP 52 := -(C (-3248 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 4)) + -(C (168 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (12992 : ℝ) * t ^ 6 + (-3248 : ℝ) * t ^ 4 + (168 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 52 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (12992 : ℝ) 0 6).add (radial_term_hom u (-3248 : ℝ) 1 4)).add (radial_term_hom u (168 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 52 → ℝ) : C (12992 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 52 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 12992 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 52 → ℝ) : MP 52 := C (920576 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 8) + C (-402752 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 6) + C (48720 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 4) + C (-1624 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 52 → ℝ) : MP 52 := -(C (-402752 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 6)) + -(C (48720 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 4)) + -(C (-1624 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (920576 : ℝ) * t ^ 8 + (-402752 : ℝ) * t ^ 6 + (48720 : ℝ) * t ^ 4 + (-1624 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 52 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (920576 : ℝ) 0 8).add (radial_term_hom u (-402752 : ℝ) 1 6)).add (radial_term_hom u (48720 : ℝ) 2 4)).add (radial_term_hom u (-1624 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 52 → ℝ) : C (920576 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 52 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 920576 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 52 → ℝ) : MP 52 := C (23744512 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 10) + C (-15713280 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 8) + C (3333120 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 6) + C (-260400 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 4) + C (6300 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 2) + C (-21 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 52 → ℝ) : MP 52 := -(C (-15713280 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 8)) + -(C (3333120 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 6)) + -(C (-260400 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 4)) + -(C (6300 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 2)) + -(C (-21 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (23744512 : ℝ) * t ^ 10 + (-15713280 : ℝ) * t ^ 8 + (3333120 : ℝ) * t ^ 6 + (-260400 : ℝ) * t ^ 4 + (6300 : ℝ) * t ^ 2 + (-21 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 52 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (23744512 : ℝ) 0 10).add (radial_term_hom u (-15713280 : ℝ) 1 8)).add (radial_term_hom u (3333120 : ℝ) 2 6)).add (radial_term_hom u (-260400 : ℝ) 3 4)).add (radial_term_hom u (6300 : ℝ) 4 2)).add (radial_term_hom u (-21 : ℝ) 5 0)
lemma H10_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 52 → ℝ) : C (23744512 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 52 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 23744512 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 52 → ℝ) : MP 52 := C (181321728 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 12) + C (-166211584 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 10) + C (53425152 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 8) + C (-7332864 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 6) + C (416640 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 4) + C (-7812 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 52 → ℝ) : MP 52 := -(C (-166211584 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 10)) + -(C (53425152 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 8)) + -(C (-7332864 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 6)) + -(C (416640 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 4)) + -(C (-7812 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (181321728 : ℝ) * t ^ 12 + (-166211584 : ℝ) * t ^ 10 + (53425152 : ℝ) * t ^ 8 + (-7332864 : ℝ) * t ^ 6 + (416640 : ℝ) * t ^ 4 + (-7812 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 52 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (181321728 : ℝ) 0 12).add (radial_term_hom u (-166211584 : ℝ) 1 10)).add (radial_term_hom u (53425152 : ℝ) 2 8)).add (radial_term_hom u (-7332864 : ℝ) 3 6)).add (radial_term_hom u (416640 : ℝ) 4 4)).add (radial_term_hom u (-7812 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0)
lemma H12_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 52 → ℝ) : C (181321728 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 52 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 181321728 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 52 → ℝ) : MP 52 := C (783220736 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 14) + C (-937803776 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 12) + C (418209792 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 10) + C (-87127040 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 8) + C (8712704 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 6) + C (-384384 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 4) + C (5824 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 2) + C (-13 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 52 → ℝ) : MP 52 := -(C (-937803776 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 12)) + -(C (418209792 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 10)) + -(C (-87127040 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 8)) + -(C (8712704 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 6)) + -(C (-384384 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 4)) + -(C (5824 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 2)) + -(C (-13 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (783220736 : ℝ) * t ^ 14 + (-937803776 : ℝ) * t ^ 12 + (418209792 : ℝ) * t ^ 10 + (-87127040 : ℝ) * t ^ 8 + (8712704 : ℝ) * t ^ 6 + (-384384 : ℝ) * t ^ 4 + (5824 : ℝ) * t ^ 2 + (-13 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 52 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (783220736 : ℝ) 0 14).add (radial_term_hom u (-937803776 : ℝ) 1 12)).add (radial_term_hom u (418209792 : ℝ) 2 10)).add (radial_term_hom u (-87127040 : ℝ) 3 8)).add (radial_term_hom u (8712704 : ℝ) 4 6)).add (radial_term_hom u (-384384 : ℝ) 5 4)).add (radial_term_hom u (5824 : ℝ) 6 2)).add (radial_term_hom u (-13 : ℝ) 7 0)
lemma H14_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 52 → ℝ) : C (783220736 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 52 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 783220736 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 52 → ℝ) : MP 52 := C (391610368 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 16) + C (-587415552 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 14) + C (342659072 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 12) + C (-99190784 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 10) + C (15079680 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 8) + C (-1172864 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 6) + C (41888 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 4) + C (-528 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 52 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 52 → ℝ) : MP 52 := -(C (-587415552 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 14)) + -(C (342659072 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 12)) + -(C (-99190784 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 10)) + -(C (15079680 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 8)) + -(C (-1172864 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 6)) + -(C (41888 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 4)) + -(C (-528 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (391610368 : ℝ) * t ^ 16 + (-587415552 : ℝ) * t ^ 14 + (342659072 : ℝ) * t ^ 12 + (-99190784 : ℝ) * t ^ 10 + (15079680 : ℝ) * t ^ 8 + (-1172864 : ℝ) * t ^ 6 + (41888 : ℝ) * t ^ 4 + (-528 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 52 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (391610368 : ℝ) 0 16).add (radial_term_hom u (-587415552 : ℝ) 1 14)).add (radial_term_hom u (342659072 : ℝ) 2 12)).add (radial_term_hom u (-99190784 : ℝ) 3 10)).add (radial_term_hom u (15079680 : ℝ) 4 8)).add (radial_term_hom u (-1172864 : ℝ) 5 6)).add (radial_term_hom u (41888 : ℝ) 6 4)).add (radial_term_hom u (-528 : ℝ) 7 2)).add (radial_term_hom u (1 : ℝ) 8 0)
lemma H16_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 52 → ℝ) : C (391610368 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 52 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 391610368 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 52 → ℝ) : MP 52 := C (26445217792 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 18) + C (-48168075264 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 16) + C (35244933120 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 14) + C (-13363703808 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 12) + C (2826937344 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 10) + C (-334768896 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 8) + C (21111552 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 6) + C (-628320 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 4) + C (6732 : ℝ) * (radiusSq 52 ^ 8 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 52 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 52 → ℝ) : MP 52 := -(C (-48168075264 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 16)) + -(C (35244933120 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 14)) + -(C (-13363703808 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 12)) + -(C (2826937344 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 10)) + -(C (-334768896 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 8)) + -(C (21111552 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 6)) + -(C (-628320 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 4)) + -(C (6732 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 52 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (26445217792 : ℝ) * t ^ 18 + (-48168075264 : ℝ) * t ^ 16 + (35244933120 : ℝ) * t ^ 14 + (-13363703808 : ℝ) * t ^ 12 + (2826937344 : ℝ) * t ^ 10 + (-334768896 : ℝ) * t ^ 8 + (21111552 : ℝ) * t ^ 6 + (-628320 : ℝ) * t ^ 4 + (6732 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 52 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact (((((((((radial_term_hom u (26445217792 : ℝ) 0 18).add (radial_term_hom u (-48168075264 : ℝ) 1 16)).add (radial_term_hom u (35244933120 : ℝ) 2 14)).add (radial_term_hom u (-13363703808 : ℝ) 3 12)).add (radial_term_hom u (2826937344 : ℝ) 4 10)).add (radial_term_hom u (-334768896 : ℝ) 5 8)).add (radial_term_hom u (21111552 : ℝ) 6 6)).add (radial_term_hom u (-628320 : ℝ) 7 4)).add (radial_term_hom u (6732 : ℝ) 8 2)).add (radial_term_hom u (-11 : ℝ) 9 0)
lemma H18_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 52 → ℝ) : C (26445217792 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 52 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 26445217792 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

noncomputable def H20 (u : Fin 52 → ℝ) : MP 52 := C (2633386950656 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 20) + C (-5685721825280 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 18) + C (5057647902720 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 16) + C (-2408403763200 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 14) + C (668185190400 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 12) + C (-110250556416 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 10) + C (10601015040 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 8) + C (-557948160 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 6) + C (14137200 : ℝ) * (radiusSq 52 ^ 8 * linear u ^ 4) + C (-130900 : ℝ) * (radiusSq 52 ^ 9 * linear u ^ 2) + C (187 : ℝ) * (radiusSq 52 ^ 10 * linear u ^ 0)
noncomputable def H20rem (u : Fin 52 → ℝ) : MP 52 := -(C (-5685721825280 : ℝ) * (radiusSq 52 ^ 0 * linear u ^ 18)) + -(C (5057647902720 : ℝ) * (radiusSq 52 ^ 1 * linear u ^ 16)) + -(C (-2408403763200 : ℝ) * (radiusSq 52 ^ 2 * linear u ^ 14)) + -(C (668185190400 : ℝ) * (radiusSq 52 ^ 3 * linear u ^ 12)) + -(C (-110250556416 : ℝ) * (radiusSq 52 ^ 4 * linear u ^ 10)) + -(C (10601015040 : ℝ) * (radiusSq 52 ^ 5 * linear u ^ 8)) + -(C (-557948160 : ℝ) * (radiusSq 52 ^ 6 * linear u ^ 6)) + -(C (14137200 : ℝ) * (radiusSq 52 ^ 7 * linear u ^ 4)) + -(C (-130900 : ℝ) * (radiusSq 52 ^ 8 * linear u ^ 2)) + -(C (187 : ℝ) * (radiusSq 52 ^ 9 * linear u ^ 0))
noncomputable def G20 (t : ℝ) : ℝ := (2633386950656 : ℝ) * t ^ 20 + (-5685721825280 : ℝ) * t ^ 18 + (5057647902720 : ℝ) * t ^ 16 + (-2408403763200 : ℝ) * t ^ 14 + (668185190400 : ℝ) * t ^ 12 + (-110250556416 : ℝ) * t ^ 10 + (10601015040 : ℝ) * t ^ 8 + (-557948160 : ℝ) * t ^ 6 + (14137200 : ℝ) * t ^ 4 + (-130900 : ℝ) * t ^ 2 + (187 : ℝ) * t ^ 0
lemma H20_hom (u : Fin 52 → ℝ) : (H20 u).IsHomogeneous 20 := by
  unfold H20
  exact ((((((((((radial_term_hom u (2633386950656 : ℝ) 0 20).add (radial_term_hom u (-5685721825280 : ℝ) 1 18)).add (radial_term_hom u (5057647902720 : ℝ) 2 16)).add (radial_term_hom u (-2408403763200 : ℝ) 3 14)).add (radial_term_hom u (668185190400 : ℝ) 4 12)).add (radial_term_hom u (-110250556416 : ℝ) 5 10)).add (radial_term_hom u (10601015040 : ℝ) 6 8)).add (radial_term_hom u (-557948160 : ℝ) 7 6)).add (radial_term_hom u (14137200 : ℝ) 8 4)).add (radial_term_hom u (-130900 : ℝ) 9 2)).add (radial_term_hom u (187 : ℝ) 10 0)
lemma H20_lap (u : Fin 52 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H20 u) = 0 := by
  unfold H20
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H20_decomp (u : Fin 52 → ℝ) : C (2633386950656 : ℝ) * (linear u) ^ 20 = H20 u + radiusSq 52 * H20rem u := by
  unfold H20 H20rem
  ring
lemma H20_eval (u v : Fin 52 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H20 u).eval v = G20 (∑ i, u i * v i) := by
  simp [H20, G20, eval_radius v hv, eval_linear]
lemma G20_nonneg {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H20 (u i)) (fun i => H20rem (u i)) 2633386950656 (by norm_num)
    (fun i => H20_hom (u i)) (fun i => H20_lap (u i) (hu i)) (fun i => H20_decomp (u i))
  simpa only [H20_eval _ _ (hu _)] using h

end JointDZ.D52
