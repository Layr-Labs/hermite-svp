import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D54
open JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 54 → ℝ) : MP 54 := C (54 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 54 → ℝ) : MP 54 := -(C (-1 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (54 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 54 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (54 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 54 → ℝ) : C (54 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 54 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 54 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 54 → ℝ) : MP 54 := C (3248 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 4) + C (-336 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 54 → ℝ) : MP 54 := -(C (-336 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (3248 : ℝ) * t ^ 4 + (-336 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 54 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (3248 : ℝ) 0 4).add (radial_term_hom u (-336 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 54 → ℝ) : C (3248 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 54 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 3248 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 54 → ℝ) : MP 54 := C (14384 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 6) + C (-3480 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 4) + C (174 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 54 → ℝ) : MP 54 := -(C (-3480 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 4)) + -(C (174 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (14384 : ℝ) * t ^ 6 + (-3480 : ℝ) * t ^ 4 + (174 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 54 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (14384 : ℝ) 0 6).add (radial_term_hom u (-3480 : ℝ) 1 4)).add (radial_term_hom u (174 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 54 → ℝ) : C (14384 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 54 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 14384 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 54 → ℝ) : MP 54 := C (1047552 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 8) + C (-444416 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 6) + C (52080 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 4) + C (-1680 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 54 → ℝ) : MP 54 := -(C (-444416 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 6)) + -(C (52080 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 4)) + -(C (-1680 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (1047552 : ℝ) * t ^ 8 + (-444416 : ℝ) * t ^ 6 + (52080 : ℝ) * t ^ 4 + (-1680 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 54 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (1047552 : ℝ) 0 8).add (radial_term_hom u (-444416 : ℝ) 1 6)).add (radial_term_hom u (52080 : ℝ) 2 4)).add (radial_term_hom u (-1680 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 54 → ℝ) : C (1047552 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 54 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 1047552 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 54 → ℝ) : MP 54 := C (83105792 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 10) + C (-53425152 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 8) + C (10999296 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 6) + C (-833280 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 4) + C (19530 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 2) + C (-63 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 54 → ℝ) : MP 54 := -(C (-53425152 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 8)) + -(C (10999296 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 6)) + -(C (-833280 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 4)) + -(C (19530 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 2)) + -(C (-63 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (83105792 : ℝ) * t ^ 10 + (-53425152 : ℝ) * t ^ 8 + (10999296 : ℝ) * t ^ 6 + (-833280 : ℝ) * t ^ 4 + (19530 : ℝ) * t ^ 2 + (-63 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 54 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (83105792 : ℝ) 0 10).add (radial_term_hom u (-53425152 : ℝ) 1 8)).add (radial_term_hom u (10999296 : ℝ) 2 6)).add (radial_term_hom u (-833280 : ℝ) 3 4)).add (radial_term_hom u (19530 : ℝ) 4 2)).add (radial_term_hom u (-63 : ℝ) 5 0)
lemma H10_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 54 → ℝ) : C (83105792 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 54 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 83105792 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 54 → ℝ) : MP 54 := C (10305536 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 12) + C (-9191424 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 10) + C (2872320 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 8) + C (-382976 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 6) + C (21120 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 4) + C (-384 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 54 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 54 → ℝ) : MP 54 := -(C (-9191424 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 10)) + -(C (2872320 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 8)) + -(C (-382976 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 6)) + -(C (21120 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 4)) + -(C (-384 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (10305536 : ℝ) * t ^ 12 + (-9191424 : ℝ) * t ^ 10 + (2872320 : ℝ) * t ^ 8 + (-382976 : ℝ) * t ^ 6 + (21120 : ℝ) * t ^ 4 + (-384 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 54 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (10305536 : ℝ) 0 12).add (radial_term_hom u (-9191424 : ℝ) 1 10)).add (radial_term_hom u (2872320 : ℝ) 2 8)).add (radial_term_hom u (-382976 : ℝ) 3 6)).add (radial_term_hom u (21120 : ℝ) 4 4)).add (radial_term_hom u (-384 : ℝ) 5 2)).add (radial_term_hom u (1 : ℝ) 6 0)
lemma H12_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 54 → ℝ) : C (10305536 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 54 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 10305536 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 54 → ℝ) : MP 54 := C (73426944 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 14) + C (-85664768 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 12) + C (37196544 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 10) + C (-7539840 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 8) + C (733040 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 6) + C (-31416 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 4) + C (462 : ℝ) * (radiusSq 54 ^ 6 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 54 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 54 → ℝ) : MP 54 := -(C (-85664768 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 12)) + -(C (37196544 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 10)) + -(C (-7539840 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 8)) + -(C (733040 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 6)) + -(C (-31416 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 4)) + -(C (462 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 54 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (73426944 : ℝ) * t ^ 14 + (-85664768 : ℝ) * t ^ 12 + (37196544 : ℝ) * t ^ 10 + (-7539840 : ℝ) * t ^ 8 + (733040 : ℝ) * t ^ 6 + (-31416 : ℝ) * t ^ 4 + (462 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 54 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (73426944 : ℝ) 0 14).add (radial_term_hom u (-85664768 : ℝ) 1 12)).add (radial_term_hom u (37196544 : ℝ) 2 10)).add (radial_term_hom u (-7539840 : ℝ) 3 8)).add (radial_term_hom u (733040 : ℝ) 4 6)).add (radial_term_hom u (-31416 : ℝ) 5 4)).add (radial_term_hom u (462 : ℝ) 6 2)).add (radial_term_hom u (-1 : ℝ) 7 0)
lemma H14_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 54 → ℝ) : C (73426944 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 54 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 73426944 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 54 → ℝ) : MP 54 := C (16056025088 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 16) + C (-23496622080 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 14) + C (13363703808 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 12) + C (-3769249792 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 10) + C (557948160 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 8) + C (-42223104 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 6) + C (1466080 : ℝ) * (radiusSq 54 ^ 6 * linear u ^ 4) + C (-17952 : ℝ) * (radiusSq 54 ^ 7 * linear u ^ 2) + C (33 : ℝ) * (radiusSq 54 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 54 → ℝ) : MP 54 := -(C (-23496622080 : ℝ) * (radiusSq 54 ^ 0 * linear u ^ 14)) + -(C (13363703808 : ℝ) * (radiusSq 54 ^ 1 * linear u ^ 12)) + -(C (-3769249792 : ℝ) * (radiusSq 54 ^ 2 * linear u ^ 10)) + -(C (557948160 : ℝ) * (radiusSq 54 ^ 3 * linear u ^ 8)) + -(C (-42223104 : ℝ) * (radiusSq 54 ^ 4 * linear u ^ 6)) + -(C (1466080 : ℝ) * (radiusSq 54 ^ 5 * linear u ^ 4)) + -(C (-17952 : ℝ) * (radiusSq 54 ^ 6 * linear u ^ 2)) + -(C (33 : ℝ) * (radiusSq 54 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (16056025088 : ℝ) * t ^ 16 + (-23496622080 : ℝ) * t ^ 14 + (13363703808 : ℝ) * t ^ 12 + (-3769249792 : ℝ) * t ^ 10 + (557948160 : ℝ) * t ^ 8 + (-42223104 : ℝ) * t ^ 6 + (1466080 : ℝ) * t ^ 4 + (-17952 : ℝ) * t ^ 2 + (33 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 54 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (16056025088 : ℝ) 0 16).add (radial_term_hom u (-23496622080 : ℝ) 1 14)).add (radial_term_hom u (13363703808 : ℝ) 2 12)).add (radial_term_hom u (-3769249792 : ℝ) 3 10)).add (radial_term_hom u (557948160 : ℝ) 4 8)).add (radial_term_hom u (-42223104 : ℝ) 5 6)).add (radial_term_hom u (1466080 : ℝ) 6 4)).add (radial_term_hom u (-17952 : ℝ) 7 2)).add (radial_term_hom u (33 : ℝ) 8 0)
lemma H16_lap (u : Fin 54 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 54 → ℝ) : C (16056025088 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 54 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 54 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 54 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 16056025088 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

end JointDZ.D54
