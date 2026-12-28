import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim42
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 42 → ℝ) : MP 42 := C (42 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 42 → ℝ) : MP 42 := -(C (-1 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (42 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 42 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (42 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 42 → ℝ) : C (42 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 42 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 42 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 42 → ℝ) : MP 42 := C (2024 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 4) + C (-264 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 42 → ℝ) : MP 42 := -(C (-264 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (2024 : ℝ) * t ^ 4 + (-264 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 42 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (2024 : ℝ) 0 4).add (radial_term_hom u (-264 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0))
lemma H4_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 42 → ℝ) : C (2024 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 42 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 2024 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 42 → ℝ) : MP 42 := C (7360 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 6) + C (-2208 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 4) + C (138 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 42 → ℝ) : MP 42 := -(C (-2208 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 4)) + -(C (138 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (7360 : ℝ) * t ^ 6 + (-2208 : ℝ) * t ^ 4 + (138 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 42 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (7360 : ℝ) 0 6).add (radial_term_hom u (-2208 : ℝ) 1 4)).add (radial_term_hom u (138 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 42 → ℝ) : C (7360 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 42 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 7360 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 42 → ℝ) : MP 42 := C (449280 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 8) + C (-232960 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 6) + C (33600 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 4) + C (-1344 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 42 → ℝ) : MP 42 := -(C (-232960 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 6)) + -(C (33600 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 4)) + -(C (-1344 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (449280 : ℝ) * t ^ 8 + (-232960 : ℝ) * t ^ 6 + (33600 : ℝ) * t ^ 4 + (-1344 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 42 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (449280 : ℝ) 0 8).add (radial_term_hom u (-232960 : ℝ) 1 6)).add (radial_term_hom u (33600 : ℝ) 2 4)).add (radial_term_hom u (-1344 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0))
lemma H8_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 42 → ℝ) : C (449280 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 42 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 449280 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 42 → ℝ) : MP 42 := C (1447680 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 10) + C (-1123200 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 8) + C (280800 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 6) + C (-26000 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 4) + C (750 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 2) + C (-3 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 42 → ℝ) : MP 42 := -(C (-1123200 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 8)) + -(C (280800 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 6)) + -(C (-26000 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 4)) + -(C (750 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 2)) + -(C (-3 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1447680 : ℝ) * t ^ 10 + (-1123200 : ℝ) * t ^ 8 + (280800 : ℝ) * t ^ 6 + (-26000 : ℝ) * t ^ 4 + (750 : ℝ) * t ^ 2 + (-3 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 42 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (1447680 : ℝ) 0 10).add (radial_term_hom u (-1123200 : ℝ) 1 8)).add (radial_term_hom u (280800 : ℝ) 2 6)).add (radial_term_hom u (-26000 : ℝ) 3 4)).add (radial_term_hom u (750 : ℝ) 4 2)).add (radial_term_hom u (-3 : ℝ) 5 0))
lemma H10_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 42 → ℝ) : C (1447680 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 42 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1447680 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 42 → ℝ) : MP 42 := C (35902464 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 12) + C (-38218752 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 10) + C (14332032 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 8) + C (-2306304 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 6) + C (154440 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 4) + C (-3432 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 42 → ℝ) : MP 42 := -(C (-38218752 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 10)) + -(C (14332032 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 8)) + -(C (-2306304 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 6)) + -(C (154440 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 4)) + -(C (-3432 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (35902464 : ℝ) * t ^ 12 + (-38218752 : ℝ) * t ^ 10 + (14332032 : ℝ) * t ^ 8 + (-2306304 : ℝ) * t ^ 6 + (154440 : ℝ) * t ^ 4 + (-3432 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 42 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (35902464 : ℝ) 0 12).add (radial_term_hom u (-38218752 : ℝ) 1 10)).add (radial_term_hom u (14332032 : ℝ) 2 8)).add (radial_term_hom u (-2306304 : ℝ) 3 6)).add (radial_term_hom u (154440 : ℝ) 4 4)).add (radial_term_hom u (-3432 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0))
lemma H12_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 42 → ℝ) : C (35902464 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 42 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 35902464 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 42 → ℝ) : MP 42 := C (2916384768 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 14) + C (-4021075968 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 12) + C (2073367296 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 10) + C (-501621120 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 8) + C (58522464 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 6) + C (-3027024 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 4) + C (54054 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 2) + C (-143 : ℝ) * (radiusSq 42 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 42 → ℝ) : MP 42 := -(C (-4021075968 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 12)) + -(C (2073367296 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 10)) + -(C (-501621120 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 8)) + -(C (58522464 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 6)) + -(C (-3027024 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 4)) + -(C (54054 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 2)) + -(C (-143 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (2916384768 : ℝ) * t ^ 14 + (-4021075968 : ℝ) * t ^ 12 + (2073367296 : ℝ) * t ^ 10 + (-501621120 : ℝ) * t ^ 8 + (58522464 : ℝ) * t ^ 6 + (-3027024 : ℝ) * t ^ 4 + (54054 : ℝ) * t ^ 2 + (-143 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 42 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact ((((((((radial_term_hom u (2916384768 : ℝ) 0 14).add (radial_term_hom u (-4021075968 : ℝ) 1 12)).add (radial_term_hom u (2073367296 : ℝ) 2 10)).add (radial_term_hom u (-501621120 : ℝ) 3 8)).add (radial_term_hom u (58522464 : ℝ) 4 6)).add (radial_term_hom u (-3027024 : ℝ) 5 4)).add (radial_term_hom u (54054 : ℝ) 6 2)).add (radial_term_hom u (-143 : ℝ) 7 0))
lemma H14_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 42 → ℝ) : C (2916384768 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 42 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 2916384768 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 42 → ℝ) : MP 42 := C (14022213632 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 16) + C (-24038080512 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 14) + C (16084303872 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 12) + C (-5361434624 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 10) + C (942439680 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 8) + C (-85123584 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 6) + C (3546816 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 4) + C (-52416 : ℝ) * (radiusSq 42 ^ 7 * linear u ^ 2) + C (117 : ℝ) * (radiusSq 42 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 42 → ℝ) : MP 42 := -(C (-24038080512 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 14)) + -(C (16084303872 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 12)) + -(C (-5361434624 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 10)) + -(C (942439680 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 8)) + -(C (-85123584 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 6)) + -(C (3546816 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 4)) + -(C (-52416 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 2)) + -(C (117 : ℝ) * (radiusSq 42 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (14022213632 : ℝ) * t ^ 16 + (-24038080512 : ℝ) * t ^ 14 + (16084303872 : ℝ) * t ^ 12 + (-5361434624 : ℝ) * t ^ 10 + (942439680 : ℝ) * t ^ 8 + (-85123584 : ℝ) * t ^ 6 + (3546816 : ℝ) * t ^ 4 + (-52416 : ℝ) * t ^ 2 + (117 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 42 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact (((((((((radial_term_hom u (14022213632 : ℝ) 0 16).add (radial_term_hom u (-24038080512 : ℝ) 1 14)).add (radial_term_hom u (16084303872 : ℝ) 2 12)).add (radial_term_hom u (-5361434624 : ℝ) 3 10)).add (radial_term_hom u (942439680 : ℝ) 4 8)).add (radial_term_hom u (-85123584 : ℝ) 5 6)).add (radial_term_hom u (3546816 : ℝ) 6 4)).add (radial_term_hom u (-52416 : ℝ) 7 2)).add (radial_term_hom u (117 : ℝ) 8 0))
lemma H16_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 42 → ℝ) : C (14022213632 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 42 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 14022213632 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

noncomputable def H18 (u : Fin 42 → ℝ) : MP 42 := C (8719695872 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 18) + C (-18028560384 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 16) + C (15023800320 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 14) + C (-6510313472 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 12) + C (1579708416 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 10) + C (-215414784 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 8) + C (15707328 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 6) + C (-542880 : ℝ) * (radiusSq 42 ^ 7 * linear u ^ 4) + C (6786 : ℝ) * (radiusSq 42 ^ 8 * linear u ^ 2) + C (-13 : ℝ) * (radiusSq 42 ^ 9 * linear u ^ 0)
noncomputable def H18rem (u : Fin 42 → ℝ) : MP 42 := -(C (-18028560384 : ℝ) * (radiusSq 42 ^ 0 * linear u ^ 16)) + -(C (15023800320 : ℝ) * (radiusSq 42 ^ 1 * linear u ^ 14)) + -(C (-6510313472 : ℝ) * (radiusSq 42 ^ 2 * linear u ^ 12)) + -(C (1579708416 : ℝ) * (radiusSq 42 ^ 3 * linear u ^ 10)) + -(C (-215414784 : ℝ) * (radiusSq 42 ^ 4 * linear u ^ 8)) + -(C (15707328 : ℝ) * (radiusSq 42 ^ 5 * linear u ^ 6)) + -(C (-542880 : ℝ) * (radiusSq 42 ^ 6 * linear u ^ 4)) + -(C (6786 : ℝ) * (radiusSq 42 ^ 7 * linear u ^ 2)) + -(C (-13 : ℝ) * (radiusSq 42 ^ 8 * linear u ^ 0))
noncomputable def G18 (t : ℝ) : ℝ := (8719695872 : ℝ) * t ^ 18 + (-18028560384 : ℝ) * t ^ 16 + (15023800320 : ℝ) * t ^ 14 + (-6510313472 : ℝ) * t ^ 12 + (1579708416 : ℝ) * t ^ 10 + (-215414784 : ℝ) * t ^ 8 + (15707328 : ℝ) * t ^ 6 + (-542880 : ℝ) * t ^ 4 + (6786 : ℝ) * t ^ 2 + (-13 : ℝ) * t ^ 0
lemma H18_hom (u : Fin 42 → ℝ) : (H18 u).IsHomogeneous 18 := by
  unfold H18
  exact ((((((((((radial_term_hom u (8719695872 : ℝ) 0 18).add (radial_term_hom u (-18028560384 : ℝ) 1 16)).add (radial_term_hom u (15023800320 : ℝ) 2 14)).add (radial_term_hom u (-6510313472 : ℝ) 3 12)).add (radial_term_hom u (1579708416 : ℝ) 4 10)).add (radial_term_hom u (-215414784 : ℝ) 5 8)).add (radial_term_hom u (15707328 : ℝ) 6 6)).add (radial_term_hom u (-542880 : ℝ) 7 4)).add (radial_term_hom u (6786 : ℝ) 8 2)).add (radial_term_hom u (-13 : ℝ) 9 0))
lemma H18_lap (u : Fin 42 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H18 u) = 0 := by
  unfold H18
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H18_decomp (u : Fin 42 → ℝ) : C (8719695872 : ℝ) * (linear u) ^ 18 = H18 u + radiusSq 42 * H18rem u := by
  unfold H18 H18rem
  ring
lemma H18_eval (u v : Fin 42 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H18 u).eval v = G18 (∑ i, u i * v i) := by
  simp [H18, G18, eval_radius v hv, eval_linear]
lemma G18_nonneg {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H18 (u i)) (fun i => H18rem (u i)) 8719695872 (by norm_num)
    (fun i => H18_hom (u i)) (fun i => H18_lap (u i) (hu i)) (fun i => H18_decomp (u i))
  simpa only [H18_eval _ _ (hu _)] using h

end JointDZ.Dim42
