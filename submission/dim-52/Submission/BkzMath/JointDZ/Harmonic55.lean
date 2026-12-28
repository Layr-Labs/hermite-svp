import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D55
open JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 55 → ℝ) : MP 55 := C (55 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 55 → ℝ) : MP 55 := -(C (-1 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (55 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 55 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (55 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 55 → ℝ) : C (55 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 55 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 55 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 55 → ℝ) : MP 55 := C (1121 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 4) + C (-114 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 55 → ℝ) : MP 55 := -(C (-114 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1121 : ℝ) * t ^ 4 + (-114 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 55 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1121 : ℝ) 0 4).add (radial_term_hom u (-114 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 55 → ℝ) : C (1121 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 55 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1121 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 55 → ℝ) : MP 55 := C (75579 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 6) + C (-17995 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 4) + C (885 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 55 → ℝ) : MP 55 := -(C (-17995 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 4)) + -(C (885 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (75579 : ℝ) * t ^ 6 + (-17995 : ℝ) * t ^ 4 + (885 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 55 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (75579 : ℝ) 0 6).add (radial_term_hom u (-17995 : ℝ) 1 4)).add (radial_term_hom u (885 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 55 → ℝ) : C (75579 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 55 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 75579 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 55 → ℝ) : MP 55 := C (159393 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 8) + C (-66612 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 6) + C (7686 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 4) + C (-244 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 55 → ℝ) : MP 55 := -(C (-66612 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 6)) + -(C (7686 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 4)) + -(C (-244 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (159393 : ℝ) * t ^ 8 + (-66612 : ℝ) * t ^ 6 + (7686 : ℝ) * t ^ 4 + (-244 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 55 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (159393 : ℝ) 0 8).add (radial_term_hom u (-66612 : ℝ) 1 6)).add (radial_term_hom u (7686 : ℝ) 2 4)).add (radial_term_hom u (-244 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 55 → ℝ) : C (159393 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 55 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 159393 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 55 → ℝ) : MP 55 := C (1422343 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 10) + C (-901485 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 8) + C (182910 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 6) + C (-13650 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 4) + C (315 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 55 → ℝ) : MP 55 := -(C (-901485 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 8)) + -(C (182910 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 6)) + -(C (-13650 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 4)) + -(C (315 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1422343 : ℝ) * t ^ 10 + (-901485 : ℝ) * t ^ 8 + (182910 : ℝ) * t ^ 6 + (-13650 : ℝ) * t ^ 4 + (315 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 55 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (1422343 : ℝ) 0 10).add (radial_term_hom u (-901485 : ℝ) 1 8)).add (radial_term_hom u (182910 : ℝ) 2 6)).add (radial_term_hom u (-13650 : ℝ) 3 4)).add (radial_term_hom u (315 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 55 → ℝ) : C (1422343 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 55 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1422343 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 55 → ℝ) : MP 55 := C (2595775975 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 12) + C (-2284282858 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 10) + C (704059785 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 8) + C (-92552460 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 6) + C (5030025 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 4) + C (-90090 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 2) + C (231 : ℝ) * (radiusSq 55 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 55 → ℝ) : MP 55 := -(C (-2284282858 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 10)) + -(C (704059785 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 8)) + -(C (-92552460 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 6)) + -(C (5030025 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 4)) + -(C (-90090 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 2)) + -(C (231 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (2595775975 : ℝ) * t ^ 12 + (-2284282858 : ℝ) * t ^ 10 + (704059785 : ℝ) * t ^ 8 + (-92552460 : ℝ) * t ^ 6 + (5030025 : ℝ) * t ^ 4 + (-90090 : ℝ) * t ^ 2 + (231 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 55 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (2595775975 : ℝ) 0 12).add (radial_term_hom u (-2284282858 : ℝ) 1 10)).add (radial_term_hom u (704059785 : ℝ) 2 8)).add (radial_term_hom u (-92552460 : ℝ) 3 6)).add (radial_term_hom u (5030025 : ℝ) 4 4)).add (radial_term_hom u (-90090 : ℝ) 5 2)).add (radial_term_hom u (231 : ℝ) 6 0)
lemma H12_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 55 → ℝ) : C (2595775975 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 55 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 2595775975 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 55 → ℝ) : MP 55 := C (3154866185 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 14) + C (-3634086365 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 12) + C (1557465585 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 10) + C (-311493117 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 8) + C (29869203 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 6) + C (-1262079 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 4) + C (18291 : ℝ) * (radiusSq 55 ^ 6 * linear u ^ 2) + C (-39 : ℝ) * (radiusSq 55 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 55 → ℝ) : MP 55 := -(C (-3634086365 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 12)) + -(C (1557465585 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 10)) + -(C (-311493117 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 8)) + -(C (29869203 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 6)) + -(C (-1262079 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 4)) + -(C (18291 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 2)) + -(C (-39 : ℝ) * (radiusSq 55 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (3154866185 : ℝ) * t ^ 14 + (-3634086365 : ℝ) * t ^ 12 + (1557465585 : ℝ) * t ^ 10 + (-311493117 : ℝ) * t ^ 8 + (29869203 : ℝ) * t ^ 6 + (-1262079 : ℝ) * t ^ 4 + (18291 : ℝ) * t ^ 2 + (-39 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 55 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (3154866185 : ℝ) 0 14).add (radial_term_hom u (-3634086365 : ℝ) 1 12)).add (radial_term_hom u (1557465585 : ℝ) 2 10)).add (radial_term_hom u (-311493117 : ℝ) 3 8)).add (radial_term_hom u (29869203 : ℝ) 4 6)).add (radial_term_hom u (-1262079 : ℝ) 5 4)).add (radial_term_hom u (18291 : ℝ) 6 2)).add (radial_term_hom u (-39 : ℝ) 7 0)
lemma H14_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 55 → ℝ) : C (3154866185 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 55 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 3154866185 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 55 → ℝ) : MP 55 := C (105523210755 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 16) + C (-152563678200 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 14) + C (85699350100 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 12) + C (-23865641800 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 10) + C (3486863250 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 8) + C (-260352456 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 6) + C (8916180 : ℝ) * (radiusSq 55 ^ 6 * linear u ^ 4) + C (-107640 : ℝ) * (radiusSq 55 ^ 7 * linear u ^ 2) + C (195 : ℝ) * (radiusSq 55 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 55 → ℝ) : MP 55 := -(C (-152563678200 : ℝ) * (radiusSq 55 ^ 0 * linear u ^ 14)) + -(C (85699350100 : ℝ) * (radiusSq 55 ^ 1 * linear u ^ 12)) + -(C (-23865641800 : ℝ) * (radiusSq 55 ^ 2 * linear u ^ 10)) + -(C (3486863250 : ℝ) * (radiusSq 55 ^ 3 * linear u ^ 8)) + -(C (-260352456 : ℝ) * (radiusSq 55 ^ 4 * linear u ^ 6)) + -(C (8916180 : ℝ) * (radiusSq 55 ^ 5 * linear u ^ 4)) + -(C (-107640 : ℝ) * (radiusSq 55 ^ 6 * linear u ^ 2)) + -(C (195 : ℝ) * (radiusSq 55 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (105523210755 : ℝ) * t ^ 16 + (-152563678200 : ℝ) * t ^ 14 + (85699350100 : ℝ) * t ^ 12 + (-23865641800 : ℝ) * t ^ 10 + (3486863250 : ℝ) * t ^ 8 + (-260352456 : ℝ) * t ^ 6 + (8916180 : ℝ) * t ^ 4 + (-107640 : ℝ) * t ^ 2 + (195 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 55 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (105523210755 : ℝ) 0 16).add (radial_term_hom u (-152563678200 : ℝ) 1 14)).add (radial_term_hom u (85699350100 : ℝ) 2 12)).add (radial_term_hom u (-23865641800 : ℝ) 3 10)).add (radial_term_hom u (3486863250 : ℝ) 4 8)).add (radial_term_hom u (-260352456 : ℝ) 5 6)).add (radial_term_hom u (8916180 : ℝ) 6 4)).add (radial_term_hom u (-107640 : ℝ) 7 2)).add (radial_term_hom u (195 : ℝ) 8 0)
lemma H16_lap (u : Fin 55 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 55 → ℝ) : C (105523210755 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 55 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 55 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 105523210755 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

end JointDZ.D55
