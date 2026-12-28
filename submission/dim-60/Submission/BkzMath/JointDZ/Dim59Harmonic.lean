import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim59
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 59 → ℝ) : MP 59 := C (59 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 59 → ℝ) : MP 59 := -(C (-1 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (59 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 59 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (59 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 59 → ℝ) : C (59 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 59 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 59 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 59 → ℝ) : MP 59 := C (1281 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 4) + C (-122 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 59 → ℝ) : MP 59 := -(C (-122 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1281 : ℝ) * t ^ 4 + (-122 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 59 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1281 : ℝ) 0 4).add (radial_term_hom u (-122 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 59 → ℝ) : C (1281 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 59 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1281 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 59 → ℝ) : MP 59 := C (18291 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 6) + C (-4095 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 4) + C (189 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 59 → ℝ) : MP 59 := -(C (-4095 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 4)) + -(C (189 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (18291 : ℝ) * t ^ 6 + (-4095 : ℝ) * t ^ 4 + (189 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 59 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (18291 : ℝ) 0 6).add (radial_term_hom u (-4095 : ℝ) 1 4)).add (radial_term_hom u (189 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 59 → ℝ) : C (18291 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 59 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 18291 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 59 → ℝ) : MP 59 := C (1422343 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 8) + C (-560924 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 6) + C (60970 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 4) + C (-1820 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 59 → ℝ) : MP 59 := -(C (-560924 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 6)) + -(C (60970 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 4)) + -(C (-1820 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (1422343 : ℝ) * t ^ 8 + (-560924 : ℝ) * t ^ 6 + (60970 : ℝ) * t ^ 4 + (-1820 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 59 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (1422343 : ℝ) 0 8).add (radial_term_hom u (-560924 : ℝ) 1 6)).add (radial_term_hom u (60970 : ℝ) 2 4)).add (radial_term_hom u (-1820 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 59 → ℝ) : C (1422343 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 59 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 1422343 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 59 → ℝ) : MP 59 := C (39935015 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 10) + C (-23961009 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 8) + C (4595262 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 6) + C (-323610 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 4) + C (7035 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 2) + C (-21 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 59 → ℝ) : MP 59 := -(C (-23961009 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 8)) + -(C (4595262 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 6)) + -(C (-323610 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 4)) + -(C (7035 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 2)) + -(C (-21 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (39935015 : ℝ) * t ^ 10 + (-23961009 : ℝ) * t ^ 8 + (4595262 : ℝ) * t ^ 6 + (-323610 : ℝ) * t ^ 4 + (7035 : ℝ) * t ^ 2 + (-21 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 59 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (39935015 : ℝ) 0 10).add (radial_term_hom u (-23961009 : ℝ) 1 8)).add (radial_term_hom u (4595262 : ℝ) 2 6)).add (radial_term_hom u (-323610 : ℝ) 3 4)).add (radial_term_hom u (7035 : ℝ) 4 2)).add (radial_term_hom u (-21 : ℝ) 5 0)
lemma H10_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 59 → ℝ) : C (39935015 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 59 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 39935015 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 59 → ℝ) : MP 59 := C (329612885 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 12) + C (-275372790 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 10) + C (80466075 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 8) + C (-10013556 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 6) + C (514395 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 4) + C (-8694 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 59 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 59 → ℝ) : MP 59 := -(C (-275372790 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 10)) + -(C (80466075 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 8)) + -(C (-10013556 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 6)) + -(C (514395 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 4)) + -(C (-8694 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (329612885 : ℝ) * t ^ 12 + (-275372790 : ℝ) * t ^ 10 + (80466075 : ℝ) * t ^ 8 + (-10013556 : ℝ) * t ^ 6 + (514395 : ℝ) * t ^ 4 + (-8694 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 59 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (329612885 : ℝ) 0 12).add (radial_term_hom u (-275372790 : ℝ) 1 10)).add (radial_term_hom u (80466075 : ℝ) 2 8)).add (radial_term_hom u (-10013556 : ℝ) 3 6)).add (radial_term_hom u (514395 : ℝ) 4 4)).add (radial_term_hom u (-8694 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0)
lemma H12_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 59 → ℝ) : C (329612885 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 59 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 329612885 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 59 → ℝ) : MP 59 := C (4587965685 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 14) + C (-5030179245 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 12) + C (2049332285 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 10) + C (-389113725 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 8) + C (35373975 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 6) + C (-1414959 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 4) + C (19383 : ℝ) * (radiusSq 59 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 59 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 59 → ℝ) : MP 59 := -(C (-5030179245 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 12)) + -(C (2049332285 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 10)) + -(C (-389113725 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 8)) + -(C (35373975 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 6)) + -(C (-1414959 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 4)) + -(C (19383 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 59 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (4587965685 : ℝ) * t ^ 14 + (-5030179245 : ℝ) * t ^ 12 + (2049332285 : ℝ) * t ^ 10 + (-389113725 : ℝ) * t ^ 8 + (35373975 : ℝ) * t ^ 6 + (-1414959 : ℝ) * t ^ 4 + (19383 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 59 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (4587965685 : ℝ) 0 14).add (radial_term_hom u (-5030179245 : ℝ) 1 12)).add (radial_term_hom u (2049332285 : ℝ) 2 10)).add (radial_term_hom u (-389113725 : ℝ) 3 8)).add (radial_term_hom u (35373975 : ℝ) 4 6)).add (radial_term_hom u (-1414959 : ℝ) 5 4)).add (radial_term_hom u (19383 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0)
lemma H14_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 59 → ℝ) : C (4587965685 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 59 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 4587965685 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 59 → ℝ) : MP 59 := C (10619094285 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 16) + C (-14647026600 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 14) + C (7840467180 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 12) + C (-2078196120 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 10) + C (288638350 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 8) + C (-20460440 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 6) + C (664300 : ℝ) * (radiusSq 59 ^ 6 * linear u ^ 4) + C (-7592 : ℝ) * (radiusSq 59 ^ 7 * linear u ^ 2) + C (13 : ℝ) * (radiusSq 59 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 59 → ℝ) : MP 59 := -(C (-14647026600 : ℝ) * (radiusSq 59 ^ 0 * linear u ^ 14)) + -(C (7840467180 : ℝ) * (radiusSq 59 ^ 1 * linear u ^ 12)) + -(C (-2078196120 : ℝ) * (radiusSq 59 ^ 2 * linear u ^ 10)) + -(C (288638350 : ℝ) * (radiusSq 59 ^ 3 * linear u ^ 8)) + -(C (-20460440 : ℝ) * (radiusSq 59 ^ 4 * linear u ^ 6)) + -(C (664300 : ℝ) * (radiusSq 59 ^ 5 * linear u ^ 4)) + -(C (-7592 : ℝ) * (radiusSq 59 ^ 6 * linear u ^ 2)) + -(C (13 : ℝ) * (radiusSq 59 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (10619094285 : ℝ) * t ^ 16 + (-14647026600 : ℝ) * t ^ 14 + (7840467180 : ℝ) * t ^ 12 + (-2078196120 : ℝ) * t ^ 10 + (288638350 : ℝ) * t ^ 8 + (-20460440 : ℝ) * t ^ 6 + (664300 : ℝ) * t ^ 4 + (-7592 : ℝ) * t ^ 2 + (13 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 59 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (10619094285 : ℝ) 0 16).add (radial_term_hom u (-14647026600 : ℝ) 1 14)).add (radial_term_hom u (7840467180 : ℝ) 2 12)).add (radial_term_hom u (-2078196120 : ℝ) 3 10)).add (radial_term_hom u (288638350 : ℝ) 4 8)).add (radial_term_hom u (-20460440 : ℝ) 5 6)).add (radial_term_hom u (664300 : ℝ) 6 4)).add (radial_term_hom u (-7592 : ℝ) 7 2)).add (radial_term_hom u (13 : ℝ) 8 0)
lemma H16_lap (u : Fin 59 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 59 → ℝ) : C (10619094285 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 59 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 59 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 10619094285 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

end JointDZ.Dim59
