import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D57
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 57 → ℝ) : MP 57 := C (57 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 57 → ℝ) : MP 57 := -(C (-1 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (57 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 57 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (57 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 57 → ℝ) : C (57 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 57 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 57 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 57 → ℝ) : MP 57 := C (3599 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 4) + C (-354 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 57 → ℝ) : MP 57 := -(C (-354 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (3599 : ℝ) * t ^ 4 + (-354 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 57 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (3599 : ℝ) 0 4).add (radial_term_hom u (-354 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 57 → ℝ) : C (3599 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 57 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 3599 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 57 → ℝ) : MP 57 := C (16653 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 6) + C (-3843 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 4) + C (183 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 57 → ℝ) : MP 57 := -(C (-3843 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 4)) + -(C (183 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (16653 : ℝ) * t ^ 6 + (-3843 : ℝ) * t ^ 4 + (183 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 57 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (16653 : ℝ) 0 6).add (radial_term_hom u (-3843 : ℝ) 1 4)).add (radial_term_hom u (183 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 57 → ℝ) : C (16653 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 57 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 16653 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 57 → ℝ) : MP 57 := C (180297 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 8) + C (-73164 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 6) + C (8190 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 4) + C (-252 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 57 → ℝ) : MP 57 := -(C (-73164 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 6)) + -(C (8190 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 4)) + -(C (-252 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (180297 : ℝ) * t ^ 8 + (-73164 : ℝ) * t ^ 6 + (8190 : ℝ) * t ^ 4 + (-252 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 57 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (180297 : ℝ) 0 8).add (radial_term_hom u (-73164 : ℝ) 1 6)).add (radial_term_hom u (8190 : ℝ) 2 4)).add (radial_term_hom u (-252 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 57 → ℝ) : C (180297 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 57 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 180297 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 57 → ℝ) : MP 57 := C (103831039 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 10) + C (-64005435 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 8) + C (12620790 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 6) + C (-914550 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 4) + C (20475 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 2) + C (-63 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 57 → ℝ) : MP 57 := -(C (-64005435 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 8)) + -(C (12620790 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 6)) + -(C (-914550 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 4)) + -(C (20475 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 2)) + -(C (-63 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (103831039 : ℝ) * t ^ 10 + (-64005435 : ℝ) * t ^ 8 + (12620790 : ℝ) * t ^ 6 + (-914550 : ℝ) * t ^ 4 + (20475 : ℝ) * t ^ 2 + (-63 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 57 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (103831039 : ℝ) 0 10).add (radial_term_hom u (-64005435 : ℝ) 1 8)).add (radial_term_hom u (12620790 : ℝ) 2 6)).add (radial_term_hom u (-914550 : ℝ) 3 4)).add (radial_term_hom u (20475 : ℝ) 4 2)).add (radial_term_hom u (-63 : ℝ) 5 0)
lemma H10_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 57 → ℝ) : C (103831039 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 57 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 103831039 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 57 → ℝ) : MP 57 := C (279545105 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 12) + C (-239610090 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 10) + C (71883027 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 8) + C (-9190524 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 6) + C (485415 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 4) + C (-8442 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 57 → ℝ) : MP 57 := -(C (-239610090 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 10)) + -(C (71883027 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 8)) + -(C (-9190524 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 6)) + -(C (485415 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 4)) + -(C (-8442 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (279545105 : ℝ) * t ^ 12 + (-239610090 : ℝ) * t ^ 10 + (71883027 : ℝ) * t ^ 8 + (-9190524 : ℝ) * t ^ 6 + (485415 : ℝ) * t ^ 4 + (-8442 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 57 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (279545105 : ℝ) 0 12).add (radial_term_hom u (-239610090 : ℝ) 1 10)).add (radial_term_hom u (71883027 : ℝ) 2 8)).add (radial_term_hom u (-9190524 : ℝ) 3 6)).add (radial_term_hom u (485415 : ℝ) 4 4)).add (radial_term_hom u (-8442 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0)
lemma H12_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 57 → ℝ) : C (279545105 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 57 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 279545105 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 57 → ℝ) : MP 57 := C (3814091955 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 14) + C (-4284967505 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 12) + C (1789923135 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 10) + C (-348686325 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 8) + C (32544057 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 6) + C (-1337427 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 4) + C (18837 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 57 → ℝ) : MP 57 := -(C (-4284967505 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 12)) + -(C (1789923135 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 10)) + -(C (-348686325 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 8)) + -(C (32544057 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 6)) + -(C (-1337427 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 4)) + -(C (18837 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (3814091955 : ℝ) * t ^ 14 + (-4284967505 : ℝ) * t ^ 12 + (1789923135 : ℝ) * t ^ 10 + (-348686325 : ℝ) * t ^ 8 + (32544057 : ℝ) * t ^ 6 + (-1337427 : ℝ) * t ^ 4 + (18837 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 57 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (3814091955 : ℝ) 0 14).add (radial_term_hom u (-4284967505 : ℝ) 1 12)).add (radial_term_hom u (1789923135 : ℝ) 2 10)).add (radial_term_hom u (-348686325 : ℝ) 3 8)).add (radial_term_hom u (32544057 : ℝ) 4 6)).add (radial_term_hom u (-1337427 : ℝ) 5 4)).add (radial_term_hom u (18837 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0)
lemma H14_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 57 → ℝ) : C (3814091955 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 57 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 3814091955 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 57 → ℝ) : MP 57 := C (77995416645 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 16) + C (-110111176440 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 14) + C (60362150940 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 12) + C (-16394658280 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 10) + C (2334682350 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 8) + C (-169795080 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 6) + C (5659836 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 4) + C (-66456 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 2) + C (117 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 57 → ℝ) : MP 57 := -(C (-110111176440 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 14)) + -(C (60362150940 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 12)) + -(C (-16394658280 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 10)) + -(C (2334682350 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 8)) + -(C (-169795080 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 6)) + -(C (5659836 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 4)) + -(C (-66456 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 2)) + -(C (117 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (77995416645 : ℝ) * t ^ 16 + (-110111176440 : ℝ) * t ^ 14 + (60362150940 : ℝ) * t ^ 12 + (-16394658280 : ℝ) * t ^ 10 + (2334682350 : ℝ) * t ^ 8 + (-169795080 : ℝ) * t ^ 6 + (5659836 : ℝ) * t ^ 4 + (-66456 : ℝ) * t ^ 2 + (117 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 57 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (77995416645 : ℝ) 0 16).add (radial_term_hom u (-110111176440 : ℝ) 1 14)).add (radial_term_hom u (60362150940 : ℝ) 2 12)).add (radial_term_hom u (-16394658280 : ℝ) 3 10)).add (radial_term_hom u (2334682350 : ℝ) 4 8)).add (radial_term_hom u (-169795080 : ℝ) 5 6)).add (radial_term_hom u (5659836 : ℝ) 6 4)).add (radial_term_hom u (-66456 : ℝ) 7 2)).add (radial_term_hom u (117 : ℝ) 8 0)
lemma H16_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 57 → ℝ) : C (77995416645 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 57 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 77995416645 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 57 → ℝ) : MP 57 := C (55594081845 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 18) + C (-95571848565 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 16) + C (65911619700 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 14) + C (-23521401540 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 12) + C (4675941270 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 10) + C (-519549030 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 8) + C (30690660 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 6) + C (-854100 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 4) + C (8541 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 2) + C (-13 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 57 → ℝ) : MP 57 := -(C (-95571848565 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 16)) + -(C (65911619700 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 14)) + -(C (-23521401540 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 12)) + -(C (4675941270 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 10)) + -(C (-519549030 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 8)) + -(C (30690660 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 6)) + -(C (-854100 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 4)) + -(C (8541 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 2)) + -(C (-13 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (55594081845 : ℝ) * t ^ 18 + (-95571848565 : ℝ) * t ^ 16 + (65911619700 : ℝ) * t ^ 14 + (-23521401540 : ℝ) * t ^ 12 + (4675941270 : ℝ) * t ^ 10 + (-519549030 : ℝ) * t ^ 8 + (30690660 : ℝ) * t ^ 6 + (-854100 : ℝ) * t ^ 4 + (8541 : ℝ) * t ^ 2 + (-13 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 57 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact (((((((((radial_term_hom u (55594081845 : ℝ) 0 18).add (radial_term_hom u (-95571848565 : ℝ) 1 16)).add (radial_term_hom u (65911619700 : ℝ) 2 14)).add (radial_term_hom u (-23521401540 : ℝ) 3 12)).add (radial_term_hom u (4675941270 : ℝ) 4 10)).add (radial_term_hom u (-519549030 : ℝ) 5 8)).add (radial_term_hom u (30690660 : ℝ) 6 6)).add (radial_term_hom u (-854100 : ℝ) 7 4)).add (radial_term_hom u (8541 : ℝ) 8 2)).add (radial_term_hom u (-13 : ℝ) 9 0)
lemma H18_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 57 → ℝ) : C (55594081845 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 57 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 55594081845 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

noncomputable def H20 (u : Fin 57 → ℝ) : MP 57 := C (6445105680195 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 20) + C (-13167420206850 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 18) + C (11069314789275 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 16) + C (-4974972939000 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 14) + C (1300926831750 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 12) + C (-202026284460 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 10) + C (18255387150 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 8) + C (-901500600 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 6) + C (21396375 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 4) + C (-185250 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 2) + C (247 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 0)
noncomputable def H20rem (u : Fin 57 → ℝ) : MP 57 := -(C (-13167420206850 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 18)) + -(C (11069314789275 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 16)) + -(C (-4974972939000 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 14)) + -(C (1300926831750 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 12)) + -(C (-202026284460 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 10)) + -(C (18255387150 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 8)) + -(C (-901500600 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 6)) + -(C (21396375 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 4)) + -(C (-185250 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 2)) + -(C (247 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 0))
noncomputable def G20 (t : ℝ) : ℝ := (6445105680195 : ℝ) * t ^ 20 + (-13167420206850 : ℝ) * t ^ 18 + (11069314789275 : ℝ) * t ^ 16 + (-4974972939000 : ℝ) * t ^ 14 + (1300926831750 : ℝ) * t ^ 12 + (-202026284460 : ℝ) * t ^ 10 + (18255387150 : ℝ) * t ^ 8 + (-901500600 : ℝ) * t ^ 6 + (21396375 : ℝ) * t ^ 4 + (-185250 : ℝ) * t ^ 2 + (247 : ℝ) * t ^ 0
lemma H20_hom (u : Fin 57 → ℝ) : (H20 u).IsHomogeneous 20 := by
  unfold H20
  exact ((((((((((radial_term_hom u (6445105680195 : ℝ) 0 20).add (radial_term_hom u (-13167420206850 : ℝ) 1 18)).add (radial_term_hom u (11069314789275 : ℝ) 2 16)).add (radial_term_hom u (-4974972939000 : ℝ) 3 14)).add (radial_term_hom u (1300926831750 : ℝ) 4 12)).add (radial_term_hom u (-202026284460 : ℝ) 5 10)).add (radial_term_hom u (18255387150 : ℝ) 6 8)).add (radial_term_hom u (-901500600 : ℝ) 7 6)).add (radial_term_hom u (21396375 : ℝ) 8 4)).add (radial_term_hom u (-185250 : ℝ) 9 2)).add (radial_term_hom u (247 : ℝ) 10 0)
lemma H20_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H20 u) = 0 := by
  unfold H20
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H20_decomp (u : Fin 57 → ℝ) : C (6445105680195 : ℝ) * (linear u) ^ 20 = H20 u + radiusSq 57 * H20rem u := by
  unfold H20 H20rem
  ring
lemma H20_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H20 u).eval v = G20 (∑ i, u i * v i) := by
  simp [H20, G20, eval_radius v hv, eval_linear]
lemma G20_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H20 (u i)) (fun i => H20rem (u i)) 6445105680195 (by norm_num)
    (fun i => H20_hom (u i)) (fun i => H20_lap (u i) (hu i)) (fun i => H20_decomp (u i))
  simpa only [H20_eval _ _ (hu _)] using h

noncomputable def H22 (u : Fin 57 → ℝ) : MP 57 := C (5954050009323 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 22) + C (-14179232496429 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 20) + C (14179232496429 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 18) + C (-7775708143203 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 16) + C (2563420266990 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 14) + C (-524205043362 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 12) + C (66278798586 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 10) + C (-5012682246 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 8) + C (211378167 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 6) + C (-4349345 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 4) + C (33033 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 57 ^ 11 * linear u ^ 0)
noncomputable def H22rem (u : Fin 57 → ℝ) : MP 57 := -(C (-14179232496429 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 20)) + -(C (14179232496429 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 18)) + -(C (-7775708143203 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 16)) + -(C (2563420266990 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 14)) + -(C (-524205043362 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 12)) + -(C (66278798586 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 10)) + -(C (-5012682246 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 8)) + -(C (211378167 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 6)) + -(C (-4349345 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 4)) + -(C (33033 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 0))
noncomputable def G22 (t : ℝ) : ℝ := (5954050009323 : ℝ) * t ^ 22 + (-14179232496429 : ℝ) * t ^ 20 + (14179232496429 : ℝ) * t ^ 18 + (-7775708143203 : ℝ) * t ^ 16 + (2563420266990 : ℝ) * t ^ 14 + (-524205043362 : ℝ) * t ^ 12 + (66278798586 : ℝ) * t ^ 10 + (-5012682246 : ℝ) * t ^ 8 + (211378167 : ℝ) * t ^ 6 + (-4349345 : ℝ) * t ^ 4 + (33033 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H22_hom (u : Fin 57 → ℝ) : (H22 u).IsHomogeneous 22 := by
  unfold H22
  exact (((((((((((radial_term_hom u (5954050009323 : ℝ) 0 22).add (radial_term_hom u (-14179232496429 : ℝ) 1 20)).add (radial_term_hom u (14179232496429 : ℝ) 2 18)).add (radial_term_hom u (-7775708143203 : ℝ) 3 16)).add (radial_term_hom u (2563420266990 : ℝ) 4 14)).add (radial_term_hom u (-524205043362 : ℝ) 5 12)).add (radial_term_hom u (66278798586 : ℝ) 6 10)).add (radial_term_hom u (-5012682246 : ℝ) 7 8)).add (radial_term_hom u (211378167 : ℝ) 8 6)).add (radial_term_hom u (-4349345 : ℝ) 9 4)).add (radial_term_hom u (33033 : ℝ) 10 2)).add (radial_term_hom u (-39 : ℝ) 11 0)
lemma H22_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H22 u) = 0 := by
  unfold H22
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H22_decomp (u : Fin 57 → ℝ) : C (5954050009323 : ℝ) * (linear u) ^ 22 = H22 u + radiusSq 57 * H22rem u := by
  unfold H22 H22rem
  ring
lemma H22_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H22 u).eval v = G22 (∑ i, u i * v i) := by
  simp [H22, G22, eval_radius v hv, eval_linear]
lemma G22_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G22 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H22 (u i)) (fun i => H22rem (u i)) 5954050009323 (by norm_num)
    (fun i => H22_hom (u i)) (fun i => H22_lap (u i) (hu i)) (fun i => H22_decomp (u i))
  simpa only [H22_eval _ _ (hu _)] using h

noncomputable def H24 (u : Fin 57 → ℝ) : MP 57 := C (138775165601913 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 24) + C (-379227185209188 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 22) + C (442431716077386 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 20) + C (-288872941768740 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 18) + C (116309368659519 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 16) + C (-30015320944392 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 14) + C (5002553490732 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 12) + C (-529965538344 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 10) + C (34265013255 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 8) + C (-1254144276 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 6) + C (22665258 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 4) + C (-152628 : ℝ) * (radiusSq 57 ^ 11 * linear u ^ 2) + C (161 : ℝ) * (radiusSq 57 ^ 12 * linear u ^ 0)
noncomputable def H24rem (u : Fin 57 → ℝ) : MP 57 := -(C (-379227185209188 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 22)) + -(C (442431716077386 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 20)) + -(C (-288872941768740 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 18)) + -(C (116309368659519 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 16)) + -(C (-30015320944392 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 14)) + -(C (5002553490732 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 12)) + -(C (-529965538344 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 10)) + -(C (34265013255 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 8)) + -(C (-1254144276 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 6)) + -(C (22665258 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 4)) + -(C (-152628 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 2)) + -(C (161 : ℝ) * (radiusSq 57 ^ 11 * linear u ^ 0))
noncomputable def G24 (t : ℝ) : ℝ := (138775165601913 : ℝ) * t ^ 24 + (-379227185209188 : ℝ) * t ^ 22 + (442431716077386 : ℝ) * t ^ 20 + (-288872941768740 : ℝ) * t ^ 18 + (116309368659519 : ℝ) * t ^ 16 + (-30015320944392 : ℝ) * t ^ 14 + (5002553490732 : ℝ) * t ^ 12 + (-529965538344 : ℝ) * t ^ 10 + (34265013255 : ℝ) * t ^ 8 + (-1254144276 : ℝ) * t ^ 6 + (22665258 : ℝ) * t ^ 4 + (-152628 : ℝ) * t ^ 2 + (161 : ℝ) * t ^ 0
lemma H24_hom (u : Fin 57 → ℝ) : (H24 u).IsHomogeneous 24 := by
  unfold H24
  exact ((((((((((((radial_term_hom u (138775165601913 : ℝ) 0 24).add (radial_term_hom u (-379227185209188 : ℝ) 1 22)).add (radial_term_hom u (442431716077386 : ℝ) 2 20)).add (radial_term_hom u (-288872941768740 : ℝ) 3 18)).add (radial_term_hom u (116309368659519 : ℝ) 4 16)).add (radial_term_hom u (-30015320944392 : ℝ) 5 14)).add (radial_term_hom u (5002553490732 : ℝ) 6 12)).add (radial_term_hom u (-529965538344 : ℝ) 7 10)).add (radial_term_hom u (34265013255 : ℝ) 8 8)).add (radial_term_hom u (-1254144276 : ℝ) 9 6)).add (radial_term_hom u (22665258 : ℝ) 10 4)).add (radial_term_hom u (-152628 : ℝ) 11 2)).add (radial_term_hom u (161 : ℝ) 12 0)
lemma H24_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H24 u) = 0 := by
  unfold H24
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H24_decomp (u : Fin 57 → ℝ) : C (138775165601913 : ℝ) * (linear u) ^ 24 = H24 u + radiusSq 57 * H24rem u := by
  unfold H24 H24rem
  ring
lemma H24_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H24 u).eval v = G24 (∑ i, u i * v i) := by
  simp [H24, G24, eval_radius v hv, eval_linear]
lemma G24_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G24 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H24 (u i)) (fun i => H24rem (u i)) 138775165601913 (by norm_num)
    (fun i => H24_hom (u i)) (fun i => H24_lap (u i) (hu i)) (fun i => H24_decomp (u i))
  simpa only [H24_eval _ _ (hu _)] using h

noncomputable def H26 (u : Fin 57 → ℝ) : MP 57 := C (3799628901227061 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 26) + C (-11760756122845665 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 24) + C (15757129562647590 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 22) + C (-12012861151721430 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 20) + C (5763746512189575 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 18) + C (-1818254054360835 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 16) + C (382790327233860 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 14) + C (-53508325312260 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 12) + C (4851029492595 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 10) + C (-272529746775 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 8) + C (8771072310 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 6) + C (-140712390 : ℝ) * (radiusSq 57 ^ 11 * linear u ^ 4) + C (847665 : ℝ) * (radiusSq 57 ^ 12 * linear u ^ 2) + C (-805 : ℝ) * (radiusSq 57 ^ 13 * linear u ^ 0)
noncomputable def H26rem (u : Fin 57 → ℝ) : MP 57 := -(C (-11760756122845665 : ℝ) * (radiusSq 57 ^ 0 * linear u ^ 24)) + -(C (15757129562647590 : ℝ) * (radiusSq 57 ^ 1 * linear u ^ 22)) + -(C (-12012861151721430 : ℝ) * (radiusSq 57 ^ 2 * linear u ^ 20)) + -(C (5763746512189575 : ℝ) * (radiusSq 57 ^ 3 * linear u ^ 18)) + -(C (-1818254054360835 : ℝ) * (radiusSq 57 ^ 4 * linear u ^ 16)) + -(C (382790327233860 : ℝ) * (radiusSq 57 ^ 5 * linear u ^ 14)) + -(C (-53508325312260 : ℝ) * (radiusSq 57 ^ 6 * linear u ^ 12)) + -(C (4851029492595 : ℝ) * (radiusSq 57 ^ 7 * linear u ^ 10)) + -(C (-272529746775 : ℝ) * (radiusSq 57 ^ 8 * linear u ^ 8)) + -(C (8771072310 : ℝ) * (radiusSq 57 ^ 9 * linear u ^ 6)) + -(C (-140712390 : ℝ) * (radiusSq 57 ^ 10 * linear u ^ 4)) + -(C (847665 : ℝ) * (radiusSq 57 ^ 11 * linear u ^ 2)) + -(C (-805 : ℝ) * (radiusSq 57 ^ 12 * linear u ^ 0))
noncomputable def G26 (t : ℝ) : ℝ := (3799628901227061 : ℝ) * t ^ 26 + (-11760756122845665 : ℝ) * t ^ 24 + (15757129562647590 : ℝ) * t ^ 22 + (-12012861151721430 : ℝ) * t ^ 20 + (5763746512189575 : ℝ) * t ^ 18 + (-1818254054360835 : ℝ) * t ^ 16 + (382790327233860 : ℝ) * t ^ 14 + (-53508325312260 : ℝ) * t ^ 12 + (4851029492595 : ℝ) * t ^ 10 + (-272529746775 : ℝ) * t ^ 8 + (8771072310 : ℝ) * t ^ 6 + (-140712390 : ℝ) * t ^ 4 + (847665 : ℝ) * t ^ 2 + (-805 : ℝ) * t ^ 0
lemma H26_hom (u : Fin 57 → ℝ) : (H26 u).IsHomogeneous 26 := by
  unfold H26
  exact (((((((((((((radial_term_hom u (3799628901227061 : ℝ) 0 26).add (radial_term_hom u (-11760756122845665 : ℝ) 1 24)).add (radial_term_hom u (15757129562647590 : ℝ) 2 22)).add (radial_term_hom u (-12012861151721430 : ℝ) 3 20)).add (radial_term_hom u (5763746512189575 : ℝ) 4 18)).add (radial_term_hom u (-1818254054360835 : ℝ) 5 16)).add (radial_term_hom u (382790327233860 : ℝ) 6 14)).add (radial_term_hom u (-53508325312260 : ℝ) 7 12)).add (radial_term_hom u (4851029492595 : ℝ) 8 10)).add (radial_term_hom u (-272529746775 : ℝ) 9 8)).add (radial_term_hom u (8771072310 : ℝ) 10 6)).add (radial_term_hom u (-140712390 : ℝ) 11 4)).add (radial_term_hom u (847665 : ℝ) 12 2)).add (radial_term_hom u (-805 : ℝ) 13 0)
lemma H26_lap (u : Fin 57 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H26 u) = 0 := by
  unfold H26
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H26_decomp (u : Fin 57 → ℝ) : C (3799628901227061 : ℝ) * (linear u) ^ 26 = H26 u + radiusSq 57 * H26rem u := by
  unfold H26 H26rem
  ring
lemma H26_eval (u v : Fin 57 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H26 u).eval v = G26 (∑ i, u i * v i) := by
  simp [H26, G26, eval_radius v hv, eval_linear]
lemma G26_nonneg {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G26 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H26 (u i)) (fun i => H26rem (u i)) 3799628901227061 (by norm_num)
    (fun i => H26_hom (u i)) (fun i => H26_lap (u i) (hu i)) (fun i => H26_decomp (u i))
  simpa only [H26_eval _ _ (hu _)] using h

end JointDZ.D57
