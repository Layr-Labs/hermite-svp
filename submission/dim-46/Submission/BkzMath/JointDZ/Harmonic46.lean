import Submission.BkzMath.JointDZ.Harmonic

open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D46
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
noncomputable def H2 (u : Fin 46 → ℝ) : MP 46 := C (46 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 46 → ℝ) : MP 46 := -(C (-1 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (46 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 46 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (46 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 46 → ℝ) : C (46 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 46 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 46 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 46 → ℝ) : MP 46 := C (800 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 4) + C (-96 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 46 → ℝ) : MP 46 := -(C (-96 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (800 : ℝ) * t ^ 4 + (-96 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 46 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (800 : ℝ) 0 4).add (radial_term_hom u (-96 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 46 → ℝ) : C (800 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 46 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 800 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 46 → ℝ) : MP 46 := C (9360 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 6) + C (-2600 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 4) + C (150 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 46 → ℝ) : MP 46 := -(C (-2600 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 4)) + -(C (150 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (9360 : ℝ) * t ^ 6 + (-2600 : ℝ) * t ^ 4 + (150 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 46 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (9360 : ℝ) 0 6).add (radial_term_hom u (-2600 : ℝ) 1 4)).add (radial_term_hom u (150 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 46 → ℝ) : C (9360 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 46 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 9360 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 46 → ℝ) : MP 46 := C (434304 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 8) + C (-209664 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 6) + C (28080 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 4) + C (-1040 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 46 → ℝ) : MP 46 := -(C (-209664 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 6)) + -(C (28080 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 4)) + -(C (-1040 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (434304 : ℝ) * t ^ 8 + (-209664 : ℝ) * t ^ 6 + (28080 : ℝ) * t ^ 4 + (-1040 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 46 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (434304 : ℝ) 0 8).add (radial_term_hom u (-209664 : ℝ) 1 6)).add (radial_term_hom u (28080 : ℝ) 2 4)).add (radial_term_hom u (-1040 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0))
lemma H8_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 46 → ℝ) : C (434304 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 46 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 434304 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 46 → ℝ) : MP 46 := C (690432 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 10) + C (-501120 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 8) + C (116928 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 6) + C (-10080 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 4) + C (270 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 46 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 46 → ℝ) : MP 46 := -(C (-501120 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 8)) + -(C (116928 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 6)) + -(C (-10080 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 4)) + -(C (270 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (690432 : ℝ) * t ^ 10 + (-501120 : ℝ) * t ^ 8 + (116928 : ℝ) * t ^ 6 + (-10080 : ℝ) * t ^ 4 + (270 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 46 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (690432 : ℝ) 0 10).add (radial_term_hom u (-501120 : ℝ) 1 8)).add (radial_term_hom u (116928 : ℝ) 2 6)).add (radial_term_hom u (-10080 : ℝ) 3 4)).add (radial_term_hom u (270 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0))
lemma H10_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 46 → ℝ) : C (690432 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 46 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 690432 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 46 → ℝ) : MP 46 := C (14729216 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 12) + C (-14729216 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 10) + C (5178240 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 8) + C (-779520 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 6) + C (48720 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 4) + C (-1008 : ℝ) * (radiusSq 46 ^ 5 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 46 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 46 → ℝ) : MP 46 := -(C (-14729216 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 10)) + -(C (5178240 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 8)) + -(C (-779520 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 6)) + -(C (48720 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 4)) + -(C (-1008 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 46 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (14729216 : ℝ) * t ^ 12 + (-14729216 : ℝ) * t ^ 10 + (5178240 : ℝ) * t ^ 8 + (-779520 : ℝ) * t ^ 6 + (48720 : ℝ) * t ^ 4 + (-1008 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 46 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (14729216 : ℝ) 0 12).add (radial_term_hom u (-14729216 : ℝ) 1 10)).add (radial_term_hom u (5178240 : ℝ) 2 8)).add (radial_term_hom u (-779520 : ℝ) 3 6)).add (radial_term_hom u (48720 : ℝ) 4 4)).add (radial_term_hom u (-1008 : ℝ) 5 2)).add (radial_term_hom u (3 : ℝ) 6 0))
lemma H12_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 46 → ℝ) : C (14729216 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 46 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 14729216 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 46 → ℝ) : MP 46 := C (1251983360 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 14) + C (-1627578368 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 12) + C (789854208 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 10) + C (-179512320 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 8) + C (19634160 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 6) + C (-950040 : ℝ) * (radiusSq 46 ^ 5 * linear u ^ 4) + C (15834 : ℝ) * (radiusSq 46 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 46 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 46 → ℝ) : MP 46 := -(C (-1627578368 : ℝ) * (radiusSq 46 ^ 0 * linear u ^ 12)) + -(C (789854208 : ℝ) * (radiusSq 46 ^ 1 * linear u ^ 10)) + -(C (-179512320 : ℝ) * (radiusSq 46 ^ 2 * linear u ^ 8)) + -(C (19634160 : ℝ) * (radiusSq 46 ^ 3 * linear u ^ 6)) + -(C (-950040 : ℝ) * (radiusSq 46 ^ 4 * linear u ^ 4)) + -(C (15834 : ℝ) * (radiusSq 46 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 46 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (1251983360 : ℝ) * t ^ 14 + (-1627578368 : ℝ) * t ^ 12 + (789854208 : ℝ) * t ^ 10 + (-179512320 : ℝ) * t ^ 8 + (19634160 : ℝ) * t ^ 6 + (-950040 : ℝ) * t ^ 4 + (15834 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 46 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact ((((((((radial_term_hom u (1251983360 : ℝ) 0 14).add (radial_term_hom u (-1627578368 : ℝ) 1 12)).add (radial_term_hom u (789854208 : ℝ) 2 10)).add (radial_term_hom u (-179512320 : ℝ) 3 8)).add (radial_term_hom u (19634160 : ℝ) 4 6)).add (radial_term_hom u (-950040 : ℝ) 5 4)).add (radial_term_hom u (15834 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0))
lemma H14_lap (u : Fin 46 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 46 → ℝ) : C (1251983360 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 46 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 46 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 1251983360 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

end JointDZ.D46
