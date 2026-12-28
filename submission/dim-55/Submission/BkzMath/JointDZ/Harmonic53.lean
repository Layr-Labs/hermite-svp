import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D53
open JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 53 → ℝ) : MP 53 := C (53 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 53 → ℝ) : MP 53 := -(C (-1 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (53 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 53 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (53 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 53 → ℝ) : C (53 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 53 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 53 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 53 → ℝ) : MP 53 := C (1045 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 4) + C (-110 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 53 → ℝ) : MP 53 := -(C (-110 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1045 : ℝ) * t ^ 4 + (-110 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 53 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1045 : ℝ) 0 4).add (radial_term_hom u (-110 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 53 → ℝ) : C (1045 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 53 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1045 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 53 → ℝ) : MP 53 := C (68381 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 6) + C (-16815 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 4) + C (855 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 53 → ℝ) : MP 53 := -(C (-16815 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 4)) + -(C (855 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (68381 : ℝ) * t ^ 6 + (-16815 : ℝ) * t ^ 4 + (855 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 53 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (68381 : ℝ) 0 6).add (radial_term_hom u (-16815 : ℝ) 1 4)).add (radial_term_hom u (855 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 53 → ℝ) : C (68381 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 53 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 68381 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 53 → ℝ) : MP 53 := C (701805 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 8) + C (-302316 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 6) + C (35990 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 4) + C (-1180 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 53 → ℝ) : MP 53 := -(C (-302316 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 6)) + -(C (35990 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 4)) + -(C (-1180 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (701805 : ℝ) * t ^ 8 + (-302316 : ℝ) * t ^ 6 + (35990 : ℝ) * t ^ 4 + (-1180 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 53 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (701805 : ℝ) 0 8).add (radial_term_hom u (-302316 : ℝ) 1 6)).add (radial_term_hom u (35990 : ℝ) 2 4)).add (radial_term_hom u (-1180 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0)
lemma H8_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 53 → ℝ) : C (701805 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 53 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 701805 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 53 → ℝ) : MP 53 := C (1222013 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 10) + C (-796965 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 8) + C (166530 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 6) + C (-12810 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 4) + C (305 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 53 → ℝ) : MP 53 := -(C (-796965 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 8)) + -(C (166530 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 6)) + -(C (-12810 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 4)) + -(C (305 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1222013 : ℝ) * t ^ 10 + (-796965 : ℝ) * t ^ 8 + (166530 : ℝ) * t ^ 6 + (-12810 : ℝ) * t ^ 4 + (305 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 53 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (1222013 : ℝ) 0 10).add (radial_term_hom u (-796965 : ℝ) 1 8)).add (radial_term_hom u (166530 : ℝ) 2 6)).add (radial_term_hom u (-12810 : ℝ) 3 4)).add (radial_term_hom u (305 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 53 → ℝ) : C (1222013 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 53 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1222013 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 53 → ℝ) : MP 53 := C (103831039 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 12) + C (-93874638 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 10) + C (29749005 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 8) + C (-4024020 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 6) + C (225225 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 4) + C (-4158 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 53 → ℝ) : MP 53 := -(C (-93874638 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 10)) + -(C (29749005 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 8)) + -(C (-4024020 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 6)) + -(C (225225 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 4)) + -(C (-4158 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (103831039 : ℝ) * t ^ 12 + (-93874638 : ℝ) * t ^ 10 + (29749005 : ℝ) * t ^ 8 + (-4024020 : ℝ) * t ^ 6 + (225225 : ℝ) * t ^ 4 + (-4158 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 53 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (103831039 : ℝ) 0 12).add (radial_term_hom u (-93874638 : ℝ) 1 10)).add (radial_term_hom u (29749005 : ℝ) 2 8)).add (radial_term_hom u (-4024020 : ℝ) 3 6)).add (radial_term_hom u (225225 : ℝ) 4 4)).add (radial_term_hom u (-4158 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 53 → ℝ) : C (103831039 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 53 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 103831039 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 53 → ℝ) : MP 53 := C (2196425825 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 14) + C (-2595775975 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 12) + C (1142141429 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 10) + C (-234686595 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 8) + C (23138115 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 6) + C (-1006005 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 4) + C (15015 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 2) + C (-33 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 53 → ℝ) : MP 53 := -(C (-2595775975 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 12)) + -(C (1142141429 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 10)) + -(C (-234686595 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 8)) + -(C (23138115 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 6)) + -(C (-1006005 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 4)) + -(C (15015 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 2)) + -(C (-33 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (2196425825 : ℝ) * t ^ 14 + (-2595775975 : ℝ) * t ^ 12 + (1142141429 : ℝ) * t ^ 10 + (-234686595 : ℝ) * t ^ 8 + (23138115 : ℝ) * t ^ 6 + (-1006005 : ℝ) * t ^ 4 + (15015 : ℝ) * t ^ 2 + (-33 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 53 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (2196425825 : ℝ) 0 14).add (radial_term_hom u (-2595775975 : ℝ) 1 12)).add (radial_term_hom u (1142141429 : ℝ) 2 10)).add (radial_term_hom u (-234686595 : ℝ) 3 8)).add (radial_term_hom u (23138115 : ℝ) 4 6)).add (radial_term_hom u (-1006005 : ℝ) 5 4)).add (radial_term_hom u (15015 : ℝ) 6 2)).add (radial_term_hom u (-33 : ℝ) 7 0)
lemma H14_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 53 → ℝ) : C (2196425825 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 53 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 2196425825 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 53 → ℝ) : MP 53 := C (85181386995 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 16) + C (-126194647400 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 14) + C (72681727300 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 12) + C (-20766207800 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 10) + C (3114931170 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 8) + C (-238953624 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 6) + C (8413860 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 4) + C (-104520 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 2) + C (195 : ℝ) * (radiusSq 53 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 53 → ℝ) : MP 53 := -(C (-126194647400 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 14)) + -(C (72681727300 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 12)) + -(C (-20766207800 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 10)) + -(C (3114931170 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 8)) + -(C (-238953624 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 6)) + -(C (8413860 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 4)) + -(C (-104520 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 2)) + -(C (195 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (85181386995 : ℝ) * t ^ 16 + (-126194647400 : ℝ) * t ^ 14 + (72681727300 : ℝ) * t ^ 12 + (-20766207800 : ℝ) * t ^ 10 + (3114931170 : ℝ) * t ^ 8 + (-238953624 : ℝ) * t ^ 6 + (8413860 : ℝ) * t ^ 4 + (-104520 : ℝ) * t ^ 2 + (195 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 53 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (85181386995 : ℝ) 0 16).add (radial_term_hom u (-126194647400 : ℝ) 1 14)).add (radial_term_hom u (72681727300 : ℝ) 2 12)).add (radial_term_hom u (-20766207800 : ℝ) 3 10)).add (radial_term_hom u (3114931170 : ℝ) 4 8)).add (radial_term_hom u (-238953624 : ℝ) 5 6)).add (radial_term_hom u (8413860 : ℝ) 6 4)).add (radial_term_hom u (-104520 : ℝ) 7 2)).add (radial_term_hom u (195 : ℝ) 8 0)
lemma H16_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 53 → ℝ) : C (85181386995 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 53 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 85181386995 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 53 → ℝ) : MP 53 := C (175872017925 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 18) + C (-316569632265 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 16) + C (228845517300 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 14) + C (-85699350100 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 12) + C (17899231350 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 10) + C (-2092117950 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 8) + C (130176228 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 6) + C (-3821220 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 4) + C (40365 : ℝ) * (radiusSq 53 ^ 8 * linear u ^ 2) + C (-65 : ℝ) * (radiusSq 53 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 53 → ℝ) : MP 53 := -(C (-316569632265 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 16)) + -(C (228845517300 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 14)) + -(C (-85699350100 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 12)) + -(C (17899231350 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 10)) + -(C (-2092117950 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 8)) + -(C (130176228 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 6)) + -(C (-3821220 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 4)) + -(C (40365 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 2)) + -(C (-65 : ℝ) * (radiusSq 53 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (175872017925 : ℝ) * t ^ 18 + (-316569632265 : ℝ) * t ^ 16 + (228845517300 : ℝ) * t ^ 14 + (-85699350100 : ℝ) * t ^ 12 + (17899231350 : ℝ) * t ^ 10 + (-2092117950 : ℝ) * t ^ 8 + (130176228 : ℝ) * t ^ 6 + (-3821220 : ℝ) * t ^ 4 + (40365 : ℝ) * t ^ 2 + (-65 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 53 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact (((((((((radial_term_hom u (175872017925 : ℝ) 0 18).add (radial_term_hom u (-316569632265 : ℝ) 1 16)).add (radial_term_hom u (228845517300 : ℝ) 2 14)).add (radial_term_hom u (-85699350100 : ℝ) 3 12)).add (radial_term_hom u (17899231350 : ℝ) 4 10)).add (radial_term_hom u (-2092117950 : ℝ) 5 8)).add (radial_term_hom u (130176228 : ℝ) 6 6)).add (radial_term_hom u (-3821220 : ℝ) 7 4)).add (radial_term_hom u (40365 : ℝ) 8 2)).add (radial_term_hom u (-65 : ℝ) 9 0)
lemma H18_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 53 → ℝ) : C (175872017925 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 53 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 175872017925 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

noncomputable def H20 (u : Fin 53 → ℝ) : MP 53 := C (3947179810995 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 20) + C (-8426563641450 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 18) + C (7409564581275 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 16) + C (-3486853920600 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 14) + C (955734056550 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 12) + C (-155749253660 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 10) + C (14786321550 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 8) + C (-768120600 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 6) + C (19203015 : ℝ) * (radiusSq 53 ^ 8 * linear u ^ 4) + C (-175370 : ℝ) * (radiusSq 53 ^ 9 * linear u ^ 2) + C (247 : ℝ) * (radiusSq 53 ^ 10 * linear u ^ 0)
noncomputable def H20rem (u : Fin 53 → ℝ) : MP 53 := -(C (-8426563641450 : ℝ) * (radiusSq 53 ^ 0 * linear u ^ 18)) + -(C (7409564581275 : ℝ) * (radiusSq 53 ^ 1 * linear u ^ 16)) + -(C (-3486853920600 : ℝ) * (radiusSq 53 ^ 2 * linear u ^ 14)) + -(C (955734056550 : ℝ) * (radiusSq 53 ^ 3 * linear u ^ 12)) + -(C (-155749253660 : ℝ) * (radiusSq 53 ^ 4 * linear u ^ 10)) + -(C (14786321550 : ℝ) * (radiusSq 53 ^ 5 * linear u ^ 8)) + -(C (-768120600 : ℝ) * (radiusSq 53 ^ 6 * linear u ^ 6)) + -(C (19203015 : ℝ) * (radiusSq 53 ^ 7 * linear u ^ 4)) + -(C (-175370 : ℝ) * (radiusSq 53 ^ 8 * linear u ^ 2)) + -(C (247 : ℝ) * (radiusSq 53 ^ 9 * linear u ^ 0))
noncomputable def G20 (t : ℝ) : ℝ := (3947179810995 : ℝ) * t ^ 20 + (-8426563641450 : ℝ) * t ^ 18 + (7409564581275 : ℝ) * t ^ 16 + (-3486853920600 : ℝ) * t ^ 14 + (955734056550 : ℝ) * t ^ 12 + (-155749253660 : ℝ) * t ^ 10 + (14786321550 : ℝ) * t ^ 8 + (-768120600 : ℝ) * t ^ 6 + (19203015 : ℝ) * t ^ 4 + (-175370 : ℝ) * t ^ 2 + (247 : ℝ) * t ^ 0
lemma H20_hom (u : Fin 53 → ℝ) : (H20 u).IsHomogeneous 20 := by
  unfold H20
  exact ((((((((((radial_term_hom u (3947179810995 : ℝ) 0 20).add (radial_term_hom u (-8426563641450 : ℝ) 1 18)).add (radial_term_hom u (7409564581275 : ℝ) 2 16)).add (radial_term_hom u (-3486853920600 : ℝ) 3 14)).add (radial_term_hom u (955734056550 : ℝ) 4 12)).add (radial_term_hom u (-155749253660 : ℝ) 5 10)).add (radial_term_hom u (14786321550 : ℝ) 6 8)).add (radial_term_hom u (-768120600 : ℝ) 7 6)).add (radial_term_hom u (19203015 : ℝ) 8 4)).add (radial_term_hom u (-175370 : ℝ) 9 2)).add (radial_term_hom u (247 : ℝ) 10 0)
lemma H20_lap (u : Fin 53 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H20 u) = 0 := by
  unfold H20
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H20_decomp (u : Fin 53 → ℝ) : C (3947179810995 : ℝ) * (linear u) ^ 20 = H20 u + radiusSq 53 * H20rem u := by
  unfold H20 H20rem
  ring
lemma H20_eval (u v : Fin 53 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H20 u).eval v = G20 (∑ i, u i * v i) := by
  simp [H20, G20, eval_radius v hv, eval_linear]
lemma G20_nonneg {N : ℕ} (u : Fin N → Fin 53 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H20 (u i)) (fun i => H20rem (u i)) 3947179810995 (by norm_num)
    (fun i => H20_hom (u i)) (fun i => H20_lap (u i) (hu i)) (fun i => H20_decomp (u i))
  simpa only [H20_eval _ _ (hu _)] using h

end JointDZ.D53
