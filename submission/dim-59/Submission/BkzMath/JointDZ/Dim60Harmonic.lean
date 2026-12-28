import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim60
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 60 → ℝ) : MP 60 := C (60 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 60 → ℝ) : MP 60 := -(C (-1 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (60 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 60 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (60 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 60 → ℝ) : C (60 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 60 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 60 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 60 → ℝ) : MP 60 := C (3968 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 4) + C (-372 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 60 → ℝ) : MP 60 := -(C (-372 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (3968 : ℝ) * t ^ 4 + (-372 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 60 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (3968 : ℝ) 0 4).add (radial_term_hom u (-372 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 60 → ℝ) : C (3968 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 60 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 3968 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 60 → ℝ) : MP 60 := C (95744 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 6) + C (-21120 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 4) + C (960 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 60 → ℝ) : MP 60 := -(C (-21120 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 4)) + -(C (960 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (95744 : ℝ) * t ^ 6 + (-21120 : ℝ) * t ^ 4 + (960 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 60 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (95744 : ℝ) 0 6).add (radial_term_hom u (-21120 : ℝ) 1 4)).add (radial_term_hom u (960 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 60 → ℝ) : C (95744 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 60 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 95744 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 60 → ℝ) : MP 60 := C (215424 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 8) + C (-83776 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 6) + C (8976 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 4) + C (-264 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 60 → ℝ) : MP 60 := -(C (-83776 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 6)) + -(C (8976 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 4)) + -(C (-264 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (215424 : ℝ) * t ^ 8 + (-83776 : ℝ) * t ^ 6 + (8976 : ℝ) * t ^ 4 + (-264 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 60 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (215424 : ℝ) 0 8).add (radial_term_hom u (-83776 : ℝ) 1 6)).add (radial_term_hom u (8976 : ℝ) 2 4)).add (radial_term_hom u (-264 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 60 → ℝ) : C (215424 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 60 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 215424 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 60 → ℝ) : MP 60 := C (6118912 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 10) + C (-3623040 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 8) + C (685440 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 6) + C (-47600 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 4) + C (1020 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 2) + C (-3 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 60 → ℝ) : MP 60 := -(C (-3623040 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 8)) + -(C (685440 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 6)) + -(C (-47600 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 4)) + -(C (1020 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 2)) + -(C (-3 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (6118912 : ℝ) * t ^ 10 + (-3623040 : ℝ) * t ^ 8 + (685440 : ℝ) * t ^ 6 + (-47600 : ℝ) * t ^ 4 + (1020 : ℝ) * t ^ 2 + (-3 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 60 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (6118912 : ℝ) 0 10).add (radial_term_hom u (-3623040 : ℝ) 1 8)).add (radial_term_hom u (685440 : ℝ) 2 6)).add (radial_term_hom u (-47600 : ℝ) 3 4)).add (radial_term_hom u (1020 : ℝ) 4 2)).add (radial_term_hom u (-3 : ℝ) 5 0)
lemma H10_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 60 → ℝ) : C (6118912 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 60 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 6118912 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 60 → ℝ) : MP 60 := C (187166720 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 12) + C (-154412544 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 10) + C (44542080 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 8) + C (-5470080 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 6) + C (277200 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 4) + C (-4620 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 60 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 60 → ℝ) : MP 60 := -(C (-154412544 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 10)) + -(C (44542080 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 8)) + -(C (-5470080 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 6)) + -(C (277200 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 4)) + -(C (-4620 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (187166720 : ℝ) * t ^ 12 + (-154412544 : ℝ) * t ^ 10 + (44542080 : ℝ) * t ^ 8 + (-5470080 : ℝ) * t ^ 6 + (277200 : ℝ) * t ^ 4 + (-4620 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 60 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (187166720 : ℝ) 0 12).add (radial_term_hom u (-154412544 : ℝ) 1 10)).add (radial_term_hom u (44542080 : ℝ) 2 8)).add (radial_term_hom u (-5470080 : ℝ) 3 6)).add (radial_term_hom u (277200 : ℝ) 4 4)).add (radial_term_hom u (-4620 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 60 → ℝ) : C (187166720 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 60 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 187166720 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 60 → ℝ) : MP 60 := C (1416708096 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 14) + C (-1534767104 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 12) + C (617650176 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 10) + C (-115809408 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 8) + C (10393152 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 6) + C (-410256 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 4) + C (5544 : ℝ) * (radiusSq 60 ^ 6 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 60 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 60 → ℝ) : MP 60 := -(C (-1534767104 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 12)) + -(C (617650176 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 10)) + -(C (-115809408 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 8)) + -(C (10393152 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 6)) + -(C (-410256 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 4)) + -(C (5544 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 60 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (1416708096 : ℝ) * t ^ 14 + (-1534767104 : ℝ) * t ^ 12 + (617650176 : ℝ) * t ^ 10 + (-115809408 : ℝ) * t ^ 8 + (10393152 : ℝ) * t ^ 6 + (-410256 : ℝ) * t ^ 4 + (5544 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 60 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (1416708096 : ℝ) 0 14).add (radial_term_hom u (-1534767104 : ℝ) 1 12)).add (radial_term_hom u (617650176 : ℝ) 2 10)).add (radial_term_hom u (-115809408 : ℝ) 3 8)).add (radial_term_hom u (10393152 : ℝ) 4 6)).add (radial_term_hom u (-410256 : ℝ) 5 4)).add (radial_term_hom u (5544 : ℝ) 6 2)).add (radial_term_hom u (-11 : ℝ) 7 0)
lemma H14_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 60 → ℝ) : C (1416708096 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 60 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 1416708096 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 60 → ℝ) : MP 60 := C (446735286272 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 16) + C (-609184481280 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 14) + C (322301091840 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 12) + C (-84412190720 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 10) + C (11580940800 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 8) + C (-810665856 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 6) + C (25982880 : ℝ) * (radiusSq 60 ^ 6 * linear u ^ 4) + C (-293040 : ℝ) * (radiusSq 60 ^ 7 * linear u ^ 2) + C (495 : ℝ) * (radiusSq 60 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 60 → ℝ) : MP 60 := -(C (-609184481280 : ℝ) * (radiusSq 60 ^ 0 * linear u ^ 14)) + -(C (322301091840 : ℝ) * (radiusSq 60 ^ 1 * linear u ^ 12)) + -(C (-84412190720 : ℝ) * (radiusSq 60 ^ 2 * linear u ^ 10)) + -(C (11580940800 : ℝ) * (radiusSq 60 ^ 3 * linear u ^ 8)) + -(C (-810665856 : ℝ) * (radiusSq 60 ^ 4 * linear u ^ 6)) + -(C (25982880 : ℝ) * (radiusSq 60 ^ 5 * linear u ^ 4)) + -(C (-293040 : ℝ) * (radiusSq 60 ^ 6 * linear u ^ 2)) + -(C (495 : ℝ) * (radiusSq 60 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (446735286272 : ℝ) * t ^ 16 + (-609184481280 : ℝ) * t ^ 14 + (322301091840 : ℝ) * t ^ 12 + (-84412190720 : ℝ) * t ^ 10 + (11580940800 : ℝ) * t ^ 8 + (-810665856 : ℝ) * t ^ 6 + (25982880 : ℝ) * t ^ 4 + (-293040 : ℝ) * t ^ 2 + (495 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 60 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (446735286272 : ℝ) 0 16).add (radial_term_hom u (-609184481280 : ℝ) 1 14)).add (radial_term_hom u (322301091840 : ℝ) 2 12)).add (radial_term_hom u (-84412190720 : ℝ) 3 10)).add (radial_term_hom u (11580940800 : ℝ) 4 8)).add (radial_term_hom u (-810665856 : ℝ) 5 6)).add (radial_term_hom u (25982880 : ℝ) 6 4)).add (radial_term_hom u (-293040 : ℝ) 7 2)).add (radial_term_hom u (495 : ℝ) 8 0)
lemma H16_lap (u : Fin 60 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 60 → ℝ) : C (446735286272 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 60 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 60 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 446735286272 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

end JointDZ.Dim60
