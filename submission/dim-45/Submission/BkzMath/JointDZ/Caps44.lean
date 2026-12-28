import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D44
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 44 → ℝ) : MP 44 := C (44 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 44 → ℝ) : MP 44 := -(C (-1 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (44 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 44 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (44 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 44 → ℝ) : C (44 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 44 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 44 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 44 → ℝ) : MP 44 := C (736 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 4) + C (-92 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 44 → ℝ) : MP 44 := -(C (-92 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (736 : ℝ) * t ^ 4 + (-92 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 44 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (736 : ℝ) 0 4).add (radial_term_hom u (-92 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 44 → ℝ) : C (736 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 44 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 736 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 44 → ℝ) : MP 44 := C (8320 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 6) + C (-2400 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 4) + C (144 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 44 → ℝ) : MP 44 := -(C (-2400 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 4)) + -(C (144 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (8320 : ℝ) * t ^ 6 + (-2400 : ℝ) * t ^ 4 + (144 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 44 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (8320 : ℝ) 0 6).add (radial_term_hom u (-2400 : ℝ) 1 4)).add (radial_term_hom u (144 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 44 → ℝ) : C (8320 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 44 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 8320 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 44 → ℝ) : MP 44 := C (74880 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 8) + C (-37440 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 6) + C (5200 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 4) + C (-200 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 44 → ℝ) : MP 44 := -(C (-37440 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 6)) + -(C (5200 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 4)) + -(C (-200 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (74880 : ℝ) * t ^ 8 + (-37440 : ℝ) * t ^ 6 + (5200 : ℝ) * t ^ 4 + (-200 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 44 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (74880 : ℝ) 0 8).add (radial_term_hom u (-37440 : ℝ) 1 6)).add (radial_term_hom u (5200 : ℝ) 2 4)).add (radial_term_hom u (-200 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 44 → ℝ) : C (74880 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 44 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 74880 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 44 → ℝ) : MP 44 := C (579072 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 10) + C (-434304 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 8) + C (104832 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 6) + C (-9360 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 4) + C (260 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 44 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 44 → ℝ) : MP 44 := -(C (-434304 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 8)) + -(C (104832 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 6)) + -(C (-9360 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 4)) + -(C (260 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (579072 : ℝ) * t ^ 10 + (-434304 : ℝ) * t ^ 8 + (104832 : ℝ) * t ^ 6 + (-9360 : ℝ) * t ^ 4 + (260 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 44 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (579072 : ℝ) 0 10).add (radial_term_hom u (-434304 : ℝ) 1 8)).add (radial_term_hom u (104832 : ℝ) 2 6)).add (radial_term_hom u (-9360 : ℝ) 3 4)).add (radial_term_hom u (260 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 44 → ℝ) : C (579072 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 44 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 579072 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 44 → ℝ) : MP 44 := C (44187648 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 12) + C (-45568512 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 10) + C (16536960 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 8) + C (-2572416 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 6) + C (166320 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 4) + C (-3564 : ℝ) * (radiusSq 44 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 44 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 44 → ℝ) : MP 44 := -(C (-45568512 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 10)) + -(C (16536960 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 8)) + -(C (-2572416 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 6)) + -(C (166320 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 4)) + -(C (-3564 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 44 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (44187648 : ℝ) * t ^ 12 + (-45568512 : ℝ) * t ^ 10 + (16536960 : ℝ) * t ^ 8 + (-2572416 : ℝ) * t ^ 6 + (166320 : ℝ) * t ^ 4 + (-3564 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 44 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (44187648 : ℝ) 0 12).add (radial_term_hom u (-45568512 : ℝ) 1 10)).add (radial_term_hom u (16536960 : ℝ) 2 8)).add (radial_term_hom u (-2572416 : ℝ) 3 6)).add (radial_term_hom u (166320 : ℝ) 4 4)).add (radial_term_hom u (-3564 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 44 → ℝ) : C (44187648 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 44 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 44187648 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 44 → ℝ) : MP 44 := C (1001586688 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 14) + C (-1340358656 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 12) + C (670179328 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 10) + C (-157073280 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 8) + C (17734080 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 6) + C (-886704 : ℝ) * (radiusSq 44 ^ 5 * linear u ^ 4) + C (15288 : ℝ) * (radiusSq 44 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 44 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 44 → ℝ) : MP 44 := -(C (-1340358656 : ℝ) * (radiusSq 44 ^ 0 * linear u ^ 12)) + -(C (670179328 : ℝ) * (radiusSq 44 ^ 1 * linear u ^ 10)) + -(C (-157073280 : ℝ) * (radiusSq 44 ^ 2 * linear u ^ 8)) + -(C (17734080 : ℝ) * (radiusSq 44 ^ 3 * linear u ^ 6)) + -(C (-886704 : ℝ) * (radiusSq 44 ^ 4 * linear u ^ 4)) + -(C (15288 : ℝ) * (radiusSq 44 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 44 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (1001586688 : ℝ) * t ^ 14 + (-1340358656 : ℝ) * t ^ 12 + (670179328 : ℝ) * t ^ 10 + (-157073280 : ℝ) * t ^ 8 + (17734080 : ℝ) * t ^ 6 + (-886704 : ℝ) * t ^ 4 + (15288 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 44 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (1001586688 : ℝ) 0 14).add (radial_term_hom u (-1340358656 : ℝ) 1 12)).add (radial_term_hom u (670179328 : ℝ) 2 10)).add (radial_term_hom u (-157073280 : ℝ) 3 8)).add (radial_term_hom u (17734080 : ℝ) 4 6)).add (radial_term_hom u (-886704 : ℝ) 5 4)).add (radial_term_hom u (15288 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0)
lemma H14_lap (u : Fin 44 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 44 → ℝ) : C (1001586688 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 44 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 44 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 1001586688 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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
    (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 44 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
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
  let v : Fin N → Fin 44 → ℝ := fun i a => u i a / r i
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


noncomputable def Fcap0 (t : ℝ) : ℝ := (1767863507534700468750000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * (t^2 - ((268561 : ℝ) / 100000000))^2 * (t^2 - ((832419 : ℝ) / 25000000))^2 * (t^2 - ((280989 : ℝ) / 2500000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (8106348405297819894081230430682212146848138533533421 : ℝ) + (81548463731559834916833419827393608431149021689465153 : ℝ) * G2 t + (328065197048797253968648327375499794695332991113125000 : ℝ) * G4 t + (721442375155465398160388295933149522087181679687500000 : ℝ) * G6 t + (955128207468065284716881651341997017578125000000000000 : ℝ) * G8 t + (767793490734383194725042118927001953125000000000000000 : ℝ) * G10 t + (31661578784179771235847473144531250000000000000000000 : ℝ) * G12 t + (1765062903406620025634765625000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 119761228 := by
  apply spherical_bound u hu Fcap0 8106348405297819894081230430682212146848138533533421 119761228 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (1767863507534700468750000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (81548463731559834916833419827393608431149021689465153 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (328065197048797253968648327375499794695332991113125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (721442375155465398160388295933149522087181679687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (955128207468065284716881651341997017578125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (767793490734383194725042118927001953125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (31661578784179771235847473144531250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1765062903406620025634765625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0]

theorem rawCap0 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 119761228 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5001 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap1 (t : ℝ) : ℝ := (1768924172582112304687500000000000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * (t^2 - ((136313 : ℝ) / 50000000))^2 * (t^2 - ((3345383 : ℝ) / 100000000))^2 * (t^2 - ((351709 : ℝ) / 3125000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (8067597605583089401941808711534280673196345073643891 : ℝ) + (81228659571594522288846763506752760481806889448135613 : ℝ) * G2 t + (326968913476895592534063986974152233128683946601562500 : ℝ) * G4 t + (719454895345093467425410907480582391862040954589843750 : ℝ) * G6 t + (953115513800725152969752974751807415771484375000000000 : ℝ) * G8 t + (766749284559338871026049430274963378906250000000000000 : ℝ) * G10 t + (31646629665387685199975967407226562500000000000000000 : ℝ) * G12 t + (1766121888175606727600097656250000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 120294651 := by
  apply spherical_bound u hu Fcap1 8067597605583089401941808711534280673196345073643891 120294651 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (1768924172582112304687500000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (81228659571594522288846763506752760481806889448135613 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (326968913476895592534063986974152233128683946601562500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (719454895345093467425410907480582391862040954589843750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (953115513800725152969752974751807415771484375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (766749284559338871026049430274963378906250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (31646629665387685199975967407226562500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1766121888175606727600097656250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1]

theorem rawCap1 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2001 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 120294651 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2001 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap2 (t : ℝ) : ℝ := (1813189278232332000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((278153 : ℝ) / 100000000))^2 * (t^2 - ((3371659 : ℝ) / 100000000))^2 * (t^2 - ((11282729 : ℝ) / 100000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (8195073347956368099262840165029034687441238440229545269 : ℝ) + (82627345298994151782655167554346048426401125063776214017 : ℝ) * G2 t + (332908198787386695727218071517037706944541873704375000000 : ℝ) * G4 t + (733234164054300595003684337830358846973320062500000000000 : ℝ) * G6 t + (972437867558446951051027286570704475000000000000000000000 : ℝ) * G8 t + (783299145481617152275953424218750000000000000000000000000 : ℝ) * G10 t + (32379183462912144536132812500000000000000000000000000000 : ℝ) * G12 t + (1810316870178222656250000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 121190368 := by
  apply spherical_bound u hu Fcap2 8195073347956368099262840165029034687441238440229545269 121190368 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (1813189278232332000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (82627345298994151782655167554346048426401125063776214017 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (332908198787386695727218071517037706944541873704375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (733234164054300595003684337830358846973320062500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (972437867558446951051027286570704475000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (783299145481617152275953424218750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (32379183462912144536132812500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1810316870178222656250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2]

theorem rawCap2 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 121190368 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1001 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap3 (t : ℝ) : ℝ := (116160070945583808000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * (t^2 - ((11403 : ℝ) / 4000000))^2 * (t^2 - ((3398057 : ℝ) / 100000000))^2 * (t^2 - ((1131081 : ℝ) / 10000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (520260689820278708796099133020530770598098263042189 : ℝ) + (5252743312195680061194282537034625917655659478675577 : ℝ) * G2 t + (21182938262650821441135786762237663868438507739500000 : ℝ) * G4 t + (46700932852771335268491831143079532025643975000000000 : ℝ) * G6 t + (62004663397816084275206724578568992000000000000000000 : ℝ) * G8 t + (50009609456852405430732793725000000000000000000000000 : ℝ) * G10 t + (2070453872706664824843750000000000000000000000000000 : ℝ) * G12 t + (115976053133789062500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 122094576 := by
  apply spherical_bound u hu Fcap3 520260689820278708796099133020530770598098263042189 122094576 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (116160070945583808000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5252743312195680061194282537034625917655659478675577 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (21182938262650821441135786762237663868438507739500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (46700932852771335268491831143079532025643975000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (62004663397816084275206724578568992000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (50009609456852405430732793725000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2070453872706664824843750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (115976053133789062500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3]

theorem rawCap3 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2003 : ℝ) / 2000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 122094576 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2003 : ℝ) / 2000)) (by norm_num) (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap4 (t : ℝ) : ℝ := (2520216291394775390625000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((18171 : ℝ) / 6250000))^2 * (t^2 - ((427493 : ℝ) / 12500000))^2 * (t^2 - ((11338931 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (11186669534448166759020156096363632094272149497039 : ℝ) + (113117913782419274307192234053653965078437151953127 : ℝ) * G2 t + (456613883394726582461276902375635111959299985937500 : ℝ) * G4 t + (1007645921981231123427906220040450198867431640625000 : ℝ) * G6 t + (1339291730318351993289968488435919189453125000000000 : ℝ) * G8 t + (1081548732367125292155923223495483398437500000000000 : ℝ) * G10 t + (44842964364019888937473297119140625000000000000000 : ℝ) * G12 t + (2516223829239606857299804687500000000000000000000 : ℝ) * G14 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 123007406 := by
  apply spherical_bound u hu Fcap4 11186669534448166759020156096363632094272149497039 123007406 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (2520216291394775390625000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (113117913782419274307192234053653965078437151953127 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (456613883394726582461276902375635111959299985937500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1007645921981231123427906220040450198867431640625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1339291730318351993289968488435919189453125000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1081548732367125292155923223495483398437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (44842964364019888937473297119140625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2516223829239606857299804687500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4]

theorem rawCap4 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 123007406 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

noncomputable def Fcap5 (t : ℝ) : ℝ := (1070848251827640000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((302241 : ℝ) / 100000000))^2 * (t^2 - ((1734321 : ℝ) / 50000000))^2 * (t^2 - ((2279059 : ℝ) / 20000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (4667886835699947519082589390973597878689110875053917 : ℝ) + (47341286354395616828429193607683811170238179130354281 : ℝ) * G2 t + (191458139029806426015063296059600123111918716297500000 : ℝ) * G4 t + (423322884290109834502970343940388713683639375000000000 : ℝ) * G6 t + (563878734423368167531944337829471500000000000000000000 : ℝ) * G8 t + (456520837480575268524973265625000000000000000000000000 : ℝ) * G10 t + (18985339417208938769531250000000000000000000000000000 : ℝ) * G12 t + (1069151841430664062500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 44 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 124859594 := by
  apply spherical_bound u hu Fcap5 4667886835699947519082589390973597878689110875053917 124859594 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (1070848251827640000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (47341286354395616828429193607683811170238179130354281 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (191458139029806426015063296059600123111918716297500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (423322884290109834502970343940388713683639375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (563878734423368167531944337829471500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (456520837480575268524973265625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (18985339417208938769531250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1069151841430664062500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5]

theorem rawCap5 {N : ℕ} (u : Fin N → Fin 44 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1003 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 124859594 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1003 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D44
