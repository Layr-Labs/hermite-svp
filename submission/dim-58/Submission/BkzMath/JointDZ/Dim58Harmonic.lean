import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim58
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 58 → ℝ) : MP 58 := C (58 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 58 → ℝ) : MP 58 := -(C (-1 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (58 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 58 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (58 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 58 → ℝ) : C (58 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 58 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 58 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 58 → ℝ) : MP 58 := C (1240 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 4) + C (-120 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 58 → ℝ) : MP 58 := -(C (-120 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1240 : ℝ) * t ^ 4 + (-120 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 58 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1240 : ℝ) 0 4).add (radial_term_hom u (-120 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 58 → ℝ) : C (1240 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 58 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1240 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 58 → ℝ) : MP 58 := C (87296 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 6) + C (-19840 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 4) + C (930 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 58 → ℝ) : MP 58 := -(C (-19840 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 4)) + -(C (930 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (87296 : ℝ) * t ^ 6 + (-19840 : ℝ) * t ^ 4 + (930 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 58 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (87296 : ℝ) 0 6).add (radial_term_hom u (-19840 : ℝ) 1 4)).add (radial_term_hom u (930 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 58 → ℝ) : C (87296 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 58 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 87296 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 58 → ℝ) : MP 58 := C (957440 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 8) + C (-382976 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 6) + C (42240 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 4) + C (-1280 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 58 → ℝ) : MP 58 := -(C (-382976 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 6)) + -(C (42240 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 4)) + -(C (-1280 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (957440 : ℝ) * t ^ 8 + (-382976 : ℝ) * t ^ 6 + (42240 : ℝ) * t ^ 4 + (-1280 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 58 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (957440 : ℝ) 0 8).add (radial_term_hom u (-382976 : ℝ) 1 6)).add (radial_term_hom u (42240 : ℝ) 2 4)).add (radial_term_hom u (-1280 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0)
lemma H8_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 58 → ℝ) : C (957440 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 58 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 957440 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 58 → ℝ) : MP 58 := C (1771264 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 10) + C (-1077120 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 8) + C (209440 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 6) + C (-14960 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 4) + C (330 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 58 → ℝ) : MP 58 := -(C (-1077120 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 8)) + -(C (209440 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 6)) + -(C (-14960 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 4)) + -(C (330 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1771264 : ℝ) * t ^ 10 + (-1077120 : ℝ) * t ^ 8 + (209440 : ℝ) * t ^ 6 + (-14960 : ℝ) * t ^ 4 + (330 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 58 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (1771264 : ℝ) 0 10).add (radial_term_hom u (-1077120 : ℝ) 1 8)).add (radial_term_hom u (209440 : ℝ) 2 6)).add (radial_term_hom u (-14960 : ℝ) 3 4)).add (radial_term_hom u (330 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 58 → ℝ) : C (1771264 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 58 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1771264 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 58 → ℝ) : MP 58 := C (159091712 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 12) + C (-134616064 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 10) + C (39853440 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 8) + C (-5026560 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 6) + C (261800 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 4) + C (-4488 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 58 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 58 → ℝ) : MP 58 := -(C (-134616064 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 10)) + -(C (39853440 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 8)) + -(C (-5026560 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 6)) + -(C (261800 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 4)) + -(C (-4488 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (159091712 : ℝ) * t ^ 12 + (-134616064 : ℝ) * t ^ 10 + (39853440 : ℝ) * t ^ 8 + (-5026560 : ℝ) * t ^ 6 + (261800 : ℝ) * t ^ 4 + (-4488 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 58 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (159091712 : ℝ) 0 12).add (radial_term_hom u (-134616064 : ℝ) 1 10)).add (radial_term_hom u (39853440 : ℝ) 2 8)).add (radial_term_hom u (-5026560 : ℝ) 3 6)).add (radial_term_hom u (261800 : ℝ) 4 4)).add (radial_term_hom u (-4488 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 58 → ℝ) : C (159091712 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 58 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 159091712 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 58 → ℝ) : MP 58 := C (1180590080 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 14) + C (-1310167040 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 12) + C (540443904 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 10) + C (-103931520 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 8) + C (9572640 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 6) + C (-388080 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 4) + C (5390 : ℝ) * (radiusSq 58 ^ 6 * linear u ^ 2) + C (-11 : ℝ) * (radiusSq 58 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 58 → ℝ) : MP 58 := -(C (-1310167040 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 12)) + -(C (540443904 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 10)) + -(C (-103931520 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 8)) + -(C (9572640 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 6)) + -(C (-388080 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 4)) + -(C (5390 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 2)) + -(C (-11 : ℝ) * (radiusSq 58 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (1180590080 : ℝ) * t ^ 14 + (-1310167040 : ℝ) * t ^ 12 + (540443904 : ℝ) * t ^ 10 + (-103931520 : ℝ) * t ^ 8 + (9572640 : ℝ) * t ^ 6 + (-388080 : ℝ) * t ^ 4 + (5390 : ℝ) * t ^ 2 + (-11 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 58 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (1180590080 : ℝ) 0 14).add (radial_term_hom u (-1310167040 : ℝ) 1 12)).add (radial_term_hom u (540443904 : ℝ) 2 10)).add (radial_term_hom u (-103931520 : ℝ) 3 8)).add (radial_term_hom u (9572640 : ℝ) 4 6)).add (radial_term_hom u (-388080 : ℝ) 5 4)).add (radial_term_hom u (5390 : ℝ) 6 2)).add (radial_term_hom u (-11 : ℝ) 7 0)
lemma H14_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 58 → ℝ) : C (1180590080 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 58 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 1180590080 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 58 → ℝ) : MP 58 := C (40612298752 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 16) + C (-56668323840 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 14) + C (30695342080 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 12) + C (-8235335680 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 10) + C (1158094080 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 8) + C (-83145216 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 6) + C (2735040 : ℝ) * (radiusSq 58 ^ 6 * linear u ^ 4) + C (-31680 : ℝ) * (radiusSq 58 ^ 7 * linear u ^ 2) + C (55 : ℝ) * (radiusSq 58 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 58 → ℝ) : MP 58 := -(C (-56668323840 : ℝ) * (radiusSq 58 ^ 0 * linear u ^ 14)) + -(C (30695342080 : ℝ) * (radiusSq 58 ^ 1 * linear u ^ 12)) + -(C (-8235335680 : ℝ) * (radiusSq 58 ^ 2 * linear u ^ 10)) + -(C (1158094080 : ℝ) * (radiusSq 58 ^ 3 * linear u ^ 8)) + -(C (-83145216 : ℝ) * (radiusSq 58 ^ 4 * linear u ^ 6)) + -(C (2735040 : ℝ) * (radiusSq 58 ^ 5 * linear u ^ 4)) + -(C (-31680 : ℝ) * (radiusSq 58 ^ 6 * linear u ^ 2)) + -(C (55 : ℝ) * (radiusSq 58 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (40612298752 : ℝ) * t ^ 16 + (-56668323840 : ℝ) * t ^ 14 + (30695342080 : ℝ) * t ^ 12 + (-8235335680 : ℝ) * t ^ 10 + (1158094080 : ℝ) * t ^ 8 + (-83145216 : ℝ) * t ^ 6 + (2735040 : ℝ) * t ^ 4 + (-31680 : ℝ) * t ^ 2 + (55 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 58 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (40612298752 : ℝ) 0 16).add (radial_term_hom u (-56668323840 : ℝ) 1 14)).add (radial_term_hom u (30695342080 : ℝ) 2 12)).add (radial_term_hom u (-8235335680 : ℝ) 3 10)).add (radial_term_hom u (1158094080 : ℝ) 4 8)).add (radial_term_hom u (-83145216 : ℝ) 5 6)).add (radial_term_hom u (2735040 : ℝ) 6 4)).add (radial_term_hom u (-31680 : ℝ) 7 2)).add (radial_term_hom u (55 : ℝ) 8 0)
lemma H16_lap (u : Fin 58 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 58 → ℝ) : C (40612298752 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 58 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 58 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 40612298752 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h

end JointDZ.Dim58
