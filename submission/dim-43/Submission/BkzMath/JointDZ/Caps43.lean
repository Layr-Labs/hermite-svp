import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D43
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 43 → ℝ) : MP 43 := C (43 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 43 → ℝ) : MP 43 := -(C (-1 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (43 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 43 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (43 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 43 → ℝ) : C (43 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 43 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 43 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 43 → ℝ) : MP 43 := C (705 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 4) + C (-90 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 43 → ℝ) : MP 43 := -(C (-90 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (705 : ℝ) * t ^ 4 + (-90 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 43 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (705 : ℝ) 0 4).add (radial_term_hom u (-90 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 43 → ℝ) : C (705 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 43 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 705 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 43 → ℝ) : MP 43 := C (39151 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 6) + C (-11515 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 4) + C (705 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 43 → ℝ) : MP 43 := -(C (-11515 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 4)) + -(C (705 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (39151 : ℝ) * t ^ 6 + (-11515 : ℝ) * t ^ 4 + (705 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 43 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (39151 : ℝ) 0 6).add (radial_term_hom u (-11515 : ℝ) 1 4)).add (radial_term_hom u (705 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 43 → ℝ) : C (39151 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 43 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 39151 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 43 → ℝ) : MP 43 := C (346885 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 8) + C (-176596 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 6) + C (24990 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 4) + C (-980 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 43 → ℝ) : MP 43 := -(C (-176596 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 6)) + -(C (24990 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 4)) + -(C (-980 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (346885 : ℝ) * t ^ 8 + (-176596 : ℝ) * t ^ 6 + (24990 : ℝ) * t ^ 4 + (-980 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 43 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (346885 : ℝ) 0 8).add (radial_term_hom u (-176596 : ℝ) 1 6)).add (radial_term_hom u (24990 : ℝ) 2 4)).add (radial_term_hom u (-980 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0)
lemma H8_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 43 → ℝ) : C (346885 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 43 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 346885 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 43 → ℝ) : MP 43 := C (11110231 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 10) + C (-8473905 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 8) + C (2081310 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 6) + C (-189210 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 4) + C (5355 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 2) + C (-21 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 43 → ℝ) : MP 43 := -(C (-8473905 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 8)) + -(C (2081310 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 6)) + -(C (-189210 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 4)) + -(C (5355 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 2)) + -(C (-21 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (11110231 : ℝ) * t ^ 10 + (-8473905 : ℝ) * t ^ 8 + (2081310 : ℝ) * t ^ 6 + (-189210 : ℝ) * t ^ 4 + (5355 : ℝ) * t ^ 2 + (-21 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 43 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (11110231 : ℝ) 0 10).add (radial_term_hom u (-8473905 : ℝ) 1 8)).add (radial_term_hom u (2081310 : ℝ) 2 6)).add (radial_term_hom u (-189210 : ℝ) 3 4)).add (radial_term_hom u (5355 : ℝ) 4 2)).add (radial_term_hom u (-21 : ℝ) 5 0)
lemma H10_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 43 → ℝ) : C (11110231 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 43 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 11110231 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 43 → ℝ) : MP 43 := C (76108053 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 12) + C (-79732246 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 10) + C (29409435 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 8) + C (-4652340 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 6) + C (306075 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 4) + C (-6678 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 43 → ℝ) : MP 43 := -(C (-79732246 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 10)) + -(C (29409435 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 8)) + -(C (-4652340 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 6)) + -(C (306075 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 4)) + -(C (-6678 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (76108053 : ℝ) * t ^ 12 + (-79732246 : ℝ) * t ^ 10 + (29409435 : ℝ) * t ^ 8 + (-4652340 : ℝ) * t ^ 6 + (306075 : ℝ) * t ^ 4 + (-6678 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 43 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (76108053 : ℝ) 0 12).add (radial_term_hom u (-79732246 : ℝ) 1 10)).add (radial_term_hom u (29409435 : ℝ) 2 8)).add (radial_term_hom u (-4652340 : ℝ) 3 6)).add (radial_term_hom u (306075 : ℝ) 4 4)).add (radial_term_hom u (-6678 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0)
lemma H12_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 43 → ℝ) : C (76108053 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 43 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 76108053 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 43 → ℝ) : MP 43 := C (22907635 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 14) + C (-31113355 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 12) + C (15796011 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 10) + C (-3760955 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 8) + C (431585 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 6) + C (-21945 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 4) + C (385 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 43 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 43 → ℝ) : MP 43 := -(C (-31113355 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 12)) + -(C (15796011 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 10)) + -(C (-3760955 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 8)) + -(C (431585 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 6)) + -(C (-21945 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 4)) + -(C (385 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (22907635 : ℝ) * t ^ 14 + (-31113355 : ℝ) * t ^ 12 + (15796011 : ℝ) * t ^ 10 + (-3760955 : ℝ) * t ^ 8 + (431585 : ℝ) * t ^ 6 + (-21945 : ℝ) * t ^ 4 + (385 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 43 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (22907635 : ℝ) 0 14).add (radial_term_hom u (-31113355 : ℝ) 1 12)).add (radial_term_hom u (15796011 : ℝ) 2 10)).add (radial_term_hom u (-3760955 : ℝ) 3 8)).add (radial_term_hom u (431585 : ℝ) 4 6)).add (radial_term_hom u (-21945 : ℝ) 5 4)).add (radial_term_hom u (385 : ℝ) 6 2)).add (radial_term_hom u (-1 : ℝ) 7 0)
lemma H14_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 43 → ℝ) : C (22907635 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 43 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 22907635 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 43 → ℝ) : MP 43 := C (7481633591 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 16) + C (-12645014520 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 14) + C (8338379140 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 12) + C (-2737975240 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 10) + C (473880330 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 8) + C (-42122696 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 6) + C (1726340 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 4) + C (-25080 : ℝ) * (radiusSq 43 ^ 7 * linear u ^ 2) + C (55 : ℝ) * (radiusSq 43 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 43 → ℝ) : MP 43 := -(C (-12645014520 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 14)) + -(C (8338379140 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 12)) + -(C (-2737975240 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 10)) + -(C (473880330 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 8)) + -(C (-42122696 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 6)) + -(C (1726340 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 4)) + -(C (-25080 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 2)) + -(C (55 : ℝ) * (radiusSq 43 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (7481633591 : ℝ) * t ^ 16 + (-12645014520 : ℝ) * t ^ 14 + (8338379140 : ℝ) * t ^ 12 + (-2737975240 : ℝ) * t ^ 10 + (473880330 : ℝ) * t ^ 8 + (-42122696 : ℝ) * t ^ 6 + (1726340 : ℝ) * t ^ 4 + (-25080 : ℝ) * t ^ 2 + (55 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 43 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (7481633591 : ℝ) 0 16).add (radial_term_hom u (-12645014520 : ℝ) 1 14)).add (radial_term_hom u (8338379140 : ℝ) 2 12)).add (radial_term_hom u (-2737975240 : ℝ) 3 10)).add (radial_term_hom u (473880330 : ℝ) 4 8)).add (radial_term_hom u (-42122696 : ℝ) 5 6)).add (radial_term_hom u (1726340 : ℝ) 6 4)).add (radial_term_hom u (-25080 : ℝ) 7 2)).add (radial_term_hom u (55 : ℝ) 8 0)
lemma H16_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 43 → ℝ) : C (7481633591 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 43 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 7481633591 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 43 → ℝ) : MP 43 := C (718630594925 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 18) + C (-1466006413647 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 16) + C (1204936778340 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 14) + C (-514785196380 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 12) + C (123100807830 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 10) + C (-16535929410 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 8) + C (1187194932 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 6) + C (-40380780 : ℝ) * (radiusSq 43 ^ 7 * linear u ^ 4) + C (496485 : ℝ) * (radiusSq 43 ^ 8 * linear u ^ 2) + C (-935 : ℝ) * (radiusSq 43 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 43 → ℝ) : MP 43 := -(C (-1466006413647 : ℝ) * (radiusSq 43 ^ 0 * linear u ^ 16)) + -(C (1204936778340 : ℝ) * (radiusSq 43 ^ 1 * linear u ^ 14)) + -(C (-514785196380 : ℝ) * (radiusSq 43 ^ 2 * linear u ^ 12)) + -(C (123100807830 : ℝ) * (radiusSq 43 ^ 3 * linear u ^ 10)) + -(C (-16535929410 : ℝ) * (radiusSq 43 ^ 4 * linear u ^ 8)) + -(C (1187194932 : ℝ) * (radiusSq 43 ^ 5 * linear u ^ 6)) + -(C (-40380780 : ℝ) * (radiusSq 43 ^ 6 * linear u ^ 4)) + -(C (496485 : ℝ) * (radiusSq 43 ^ 7 * linear u ^ 2)) + -(C (-935 : ℝ) * (radiusSq 43 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (718630594925 : ℝ) * t ^ 18 + (-1466006413647 : ℝ) * t ^ 16 + (1204936778340 : ℝ) * t ^ 14 + (-514785196380 : ℝ) * t ^ 12 + (123100807830 : ℝ) * t ^ 10 + (-16535929410 : ℝ) * t ^ 8 + (1187194932 : ℝ) * t ^ 6 + (-40380780 : ℝ) * t ^ 4 + (496485 : ℝ) * t ^ 2 + (-935 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 43 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact (((((((((radial_term_hom u (718630594925 : ℝ) 0 18).add (radial_term_hom u (-1466006413647 : ℝ) 1 16)).add (radial_term_hom u (1204936778340 : ℝ) 2 14)).add (radial_term_hom u (-514785196380 : ℝ) 3 12)).add (radial_term_hom u (123100807830 : ℝ) 4 10)).add (radial_term_hom u (-16535929410 : ℝ) 5 8)).add (radial_term_hom u (1187194932 : ℝ) 6 6)).add (radial_term_hom u (-40380780 : ℝ) 7 4)).add (radial_term_hom u (496485 : ℝ) 8 2)).add (radial_term_hom u (-935 : ℝ) 9 0)
lemma H18_lap (u : Fin 43 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 43 → ℝ) : C (718630594925 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 43 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 43 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 718630594925 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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
    (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 43 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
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
  let v : Fin N → Fin 43 → ℝ := fun i a => u i a / r i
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


noncomputable def Fcap0 (t : ℝ) : ℝ := (31446445290273164306304984375558215183347188750000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * (t^2 - ((148767 : ℝ) / 100000000))^2 * (t^2 - ((2987611 : ℝ) / 100000000))^2 * (t^2 - ((5498883 : ℝ) / 50000000))^2 * ((t^2 + ((-14724805440827 : ℝ) / 19539063281250))^2 + ((15837168544338909780830132471741 : ℝ) / 76102518252433455000000000000000))
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (55142377309108711566153157343163432191307430976429051030946046316238266990887905278303702923428874 : ℝ) + (614077571483467407120144542180685430603955388553440007666682468292155074237507760210305796380023003 : ℝ) * G2 t + (2480709368944709681975997544793418584181095549453008404128115374989597718446587375530752864580000000 : ℝ) * G4 t + (1044204289328228786574195201595268924068980397801893310163108177901754124475627938302500000000000000 : ℝ) * G6 t + (1260185627354386487824194091260604475835752956499359908245461474680616905269700000000000000000000000 : ℝ) * G8 t + (202123927665496098279519839439919465914653354933764817494136777521962500000000000000000000000000000 : ℝ) * G10 t + (61128110061235141776614640389730585294606483508594028929175000000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (43758845660551201178466837282294150000000000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 85447798 := by
  apply spherical_bound u hu Fcap0 55142377309108711566153157343163432191307430976429051030946046316238266990887905278303702923428874 85447798 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (31446445290273164306304984375558215183347188750000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (614077571483467407120144542180685430603955388553440007666682468292155074237507760210305796380023003 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2480709368944709681975997544793418584181095549453008404128115374989597718446587375530752864580000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1044204289328228786574195201595268924068980397801893310163108177901754124475627938302500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1260185627354386487824194091260604475835752956499359908245461474680616905269700000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (202123927665496098279519839439919465914653354933764817494136777521962500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (61128110061235141776614640389730585294606483508594028929175000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (43758845660551201178466837282294150000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap0]

theorem rawCap0 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 85447798 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5001 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap1 (t : ℝ) : ℝ := (40073483163557571556054689597471243074437500000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * (t^2 - ((3843 : ℝ) / 2500000))^2 * (t^2 - ((300239 : ℝ) / 10000000))^2 * (t^2 - ((11012659 : ℝ) / 100000000))^2 * ((t^2 + ((-301576286755231 : ℝ) / 400400100000000))^2 + ((404834806554212968646193931061 : ℝ) / 1950562920973455000000000000000))
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (69643798584814995562420074800184103482270519103562716014356197415764489670432579442778562 : ℝ) + (776762404063204847982396813506025755743528106850983990459656697142824324558932909882308939 : ℝ) * G2 t + (3140337452882833610518560120596972094949050919744430189363081486826910039769598838549000000 : ℝ) * G4 t + (1322729911765243010219669678515406666195822565897478615402825575170180637986193750000000000 : ℝ) * G6 t + (1597392132968783245980589633493764338639633611954093074898229434650221525000000000000000000 : ℝ) * G8 t + (256400079484935191081535029475013797961048424822694245055856964375000000000000000000000000 : ℝ) * G10 t + (77610000846537377423263533345849593320547806333973070500000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (55763675310456058726999918507500000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 86024031 := by
  apply spherical_bound u hu Fcap1 69643798584814995562420074800184103482270519103562716014356197415764489670432579442778562 86024031 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (40073483163557571556054689597471243074437500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (776762404063204847982396813506025755743528106850983990459656697142824324558932909882308939 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3140337452882833610518560120596972094949050919744430189363081486826910039769598838549000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1322729911765243010219669678515406666195822565897478615402825575170180637986193750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1597392132968783245980589633493764338639633611954093074898229434650221525000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (256400079484935191081535029475013797961048424822694245055856964375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (77610000846537377423263533345849593320547806333973070500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (55763675310456058726999918507500000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap1]

theorem rawCap1 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2001 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 86024031 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2001 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap2 (t : ℝ) : ℝ := (252781281058269957559872622619100102148593750000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((161827 : ℝ) / 100000000))^2 * (t^2 - ((1513559 : ℝ) / 50000000))^2 * (t^2 - ((2760069 : ℝ) / 25000000))^2 * ((t^2 + ((-75396358328779 : ℝ) / 100200100000000))^2 + ((15141340993294060811306648151 : ℝ) / 73292438292073000000000000000))
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (432724692369144354309218356112477219208424079012188070001155592032264766553403411770895631274 : ℝ) + (4838202007318493396531849515231386188646885314084915134680165482616472619801011537171104967803 : ℝ) * G2 t + (19583965325409480852576523565066010025518533478234751861548155908659399513635441247480650000000 : ℝ) * G4 t + (8257737901188736549927994064886565005254768486482377254766493023315792313397121875000000000000 : ℝ) * G6 t + (9983773637035579890448723833285874015740341855135289534959131305037755187500000000000000000000 : ℝ) * G8 t + (1604580273572631869204550575875786731344816546521498269583681535937500000000000000000000000000 : ℝ) * G10 t + (486427517793766769868062723912893001681406606319428200000000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (351754131877242879494527836768750000000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 86996523 := by
  apply spherical_bound u hu Fcap2 432724692369144354309218356112477219208424079012188070001155592032264766553403411770895631274 86996523 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (252781281058269957559872622619100102148593750000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4838202007318493396531849515231386188646885314084915134680165482616472619801011537171104967803 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (19583965325409480852576523565066010025518533478234751861548155908659399513635441247480650000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8257737901188736549927994064886565005254768486482377254766493023315792313397121875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (9983773637035579890448723833285874015740341855135289534959131305037755187500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1604580273572631869204550575875786731344816546521498269583681535937500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (486427517793766769868062723912893001681406606319428200000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (351754131877242879494527836768750000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap2]

theorem rawCap2 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 86996523 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1001 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap3 (t : ℝ) : ℝ := (6490619237946097281020355472553043164154937500000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * (t^2 - ((3403 : ℝ) / 2000000))^2 * (t^2 - ((1525983 : ℝ) / 50000000))^2 * (t^2 - ((5533967 : ℝ) / 50000000))^2 * ((t^2 + ((-6031853175791 : ℝ) / 8024018000000))^2 + ((151008458265376685133905386091 : ℝ) / 734389864858695625000000000000))
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (10943713344815960615270347635799284063340799074717760662624005425464719137542052839686669158 : ℝ) + (122661334374698709594103182599957155159029943931760475339916943781018087637463340696807078401 : ℝ) * G2 t + (497109031194249167989634712758737062111189395467011407549227260702483497321029970132867200000 : ℝ) * G4 t + (209834725523684093341956310412205393042594261527526706515908945413377257566240608000000000000 : ℝ) * G6 t + (253982820053393649751874719073336688746510238372494849103881818490917104000000000000000000000 : ℝ) * G8 t + (40872559305686902148509968734940974908891941854160826848992834580000000000000000000000000000 : ℝ) * G10 t + (12409298987363835888639888495698049024403306764350362500000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (9031927229070301165233061166767500000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 87984494 := by
  apply spherical_bound u hu Fcap3 10943713344815960615270347635799284063340799074717760662624005425464719137542052839686669158 87984494 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (6490619237946097281020355472553043164154937500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (122661334374698709594103182599957155159029943931760475339916943781018087637463340696807078401 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (497109031194249167989634712758737062111189395467011407549227260702483497321029970132867200000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (209834725523684093341956310412205393042594261527526706515908945413377257566240608000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (253982820053393649751874719073336688746510238372494849103881818490917104000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (40872559305686902148509968734940974908891941854160826848992834580000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12409298987363835888639888495698049024403306764350362500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (9031927229070301165233061166767500000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap3]

theorem rawCap3 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2003 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 87984494 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2003 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap4 (t : ℝ) : ℝ := (31787530345438790082873015003248313438750000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((177633 : ℝ) / 100000000))^2 * (t^2 - ((1536271 : ℝ) / 50000000))^2 * (t^2 - ((11087289 : ℝ) / 100000000))^2 * ((t^2 + ((-2356666774817 : ℝ) / 3137512500000))^2 + ((314031253613909320756134157 : ℝ) / 1533036548691000000000000000))
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (52824873389903185046165164327919869184070677931651903789140850902899439913197239692380562442 : ℝ) + (593950876353738609027722360037057327428917266948193685720156762928055911442847631385700060799 : ℝ) * G2 t + (2410695529613862424894734383884081713214293909504840424327553138925316044974557270036100000000 : ℝ) * G4 t + (1018745193811666693675992218345149720848534910302230148451491428159329140039412500000000000000 : ℝ) * G6 t + (1234404244766005782263852290532610840248789435187246483776955091211458500000000000000000000000 : ℝ) * G8 t + (198870199863620097844941469464989834477306370028259280695484162500000000000000000000000000000 : ℝ) * G10 t + (60454430277058052215244188179040449195380148270445475000000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (44233477630821299648652744150000000000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 88988249 := by
  apply spherical_bound u hu Fcap4 52824873389903185046165164327919869184070677931651903789140850902899439913197239692380562442 88988249 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (31787530345438790082873015003248313438750000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (593950876353738609027722360037057327428917266948193685720156762928055911442847631385700060799 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2410695529613862424894734383884081713214293909504840424327553138925316044974557270036100000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1018745193811666693675992218345149720848534910302230148451491428159329140039412500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1234404244766005782263852290532610840248789435187246483776955091211458500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (198870199863620097844941469464989834477306370028259280695484162500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (60454430277058052215244188179040449195380148270445475000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (44233477630821299648652744150000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap4]

theorem rawCap4 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 88988249 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap5 (t : ℝ) : ℝ := (6395670076471932628665040373198729173746093750000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((12069 : ℝ) / 6250000))^2 * (t^2 - ((779593 : ℝ) / 25000000))^2 * (t^2 - ((445711 : ℝ) / 4000000))^2 * ((t^2 + ((-75421361405741 : ℝ) / 100600900000000))^2 + ((74985634290044268131469148069 : ℝ) / 369399749449565000000000000000))
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (10311101355709310886367817840033159378792097242518999844642535231134406562451855523850162 : ℝ) + (116556011019451670567333015005704349083023970099032157515710192081830562809198057014196639 : ℝ) * G2 t + (474251787650545643369591611802238727612138594343107828740120092377820947283890850654300000 : ℝ) * G4 t + (200846635738501813174861496748648494460722698228665899815002570442971917271534187500000000 : ℝ) * G6 t + (243914493572413872989540594632631503357162266242956868619353403481882599375000000000000000 : ℝ) * G8 t + (39396676334909567824567883693845861626660094657679787363147724179687500000000000000000000 : ℝ) * G10 t + (12011902245704223634701511689042183366404878358687628640625000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (8899802098099396653189383235468750000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 43 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 91044841 := by
  apply spherical_bound u hu Fcap5 10311101355709310886367817840033159378792097242518999844642535231134406562451855523850162 91044841 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (6395670076471932628665040373198729173746093750000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (116556011019451670567333015005704349083023970099032157515710192081830562809198057014196639 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (474251787650545643369591611802238727612138594343107828740120092377820947283890850654300000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (200846635738501813174861496748648494460722698228665899815002570442971917271534187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (243914493572413872989540594632631503357162266242956868619353403481882599375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (39396676334909567824567883693845861626660094657679787363147724179687500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12011902245704223634701511689042183366404878358687628640625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (8899802098099396653189383235468750000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap5]

theorem rawCap5 {N : ℕ} (u : Fin N → Fin 43 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1003 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 91044841 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1003 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D43
