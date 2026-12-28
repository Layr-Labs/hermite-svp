import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.Dim41
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 41 → ℝ) : MP 41 := C (41 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 41 → ℝ) : MP 41 := -(C (-1 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (41 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 41 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (41 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 41 → ℝ) : C (41 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 41 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 41 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 41 → ℝ) : MP 41 := C (645 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 4) + C (-86 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 41 → ℝ) : MP 41 := -(C (-86 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (645 : ℝ) * t ^ 4 + (-86 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 41 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (645 : ℝ) 0 4).add (radial_term_hom u (-86 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 41 → ℝ) : C (645 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 41 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 645 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 41 → ℝ) : MP 41 := C (6909 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 6) + C (-2115 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 4) + C (135 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 41 → ℝ) : MP 41 := -(C (-2115 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 4)) + -(C (135 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (6909 : ℝ) * t ^ 6 + (-2115 : ℝ) * t ^ 4 + (135 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 41 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (6909 : ℝ) 0 6).add (radial_term_hom u (-2115 : ℝ) 1 4)).add (radial_term_hom u (135 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 41 → ℝ) : C (6909 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 41 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 6909 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 41 → ℝ) : MP 41 := C (296429 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 8) + C (-156604 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 6) + C (23030 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 4) + C (-940 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 41 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 41 → ℝ) : MP 41 := -(C (-156604 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 6)) + -(C (23030 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 4)) + -(C (-940 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (296429 : ℝ) * t ^ 8 + (-156604 : ℝ) * t ^ 6 + (23030 : ℝ) * t ^ 4 + (-940 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 41 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (296429 : ℝ) 0 8).add (radial_term_hom u (-156604 : ℝ) 1 6)).add (radial_term_hom u (23030 : ℝ) 2 4)).add (radial_term_hom u (-940 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0))
lemma H8_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 41 → ℝ) : C (296429 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 41 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 296429 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 41 → ℝ) : MP 41 := C (1318163 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 10) + C (-1040655 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 8) + C (264894 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 6) + C (-24990 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 4) + C (735 : ℝ) * (radiusSq 41 ^ 4 * linear u ^ 2) + C (-3 : ℝ) * (radiusSq 41 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 41 → ℝ) : MP 41 := -(C (-1040655 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 8)) + -(C (264894 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 6)) + -(C (-24990 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 4)) + -(C (735 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 2)) + -(C (-3 : ℝ) * (radiusSq 41 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1318163 : ℝ) * t ^ 10 + (-1040655 : ℝ) * t ^ 8 + (264894 : ℝ) * t ^ 6 + (-24990 : ℝ) * t ^ 4 + (735 : ℝ) * t ^ 2 + (-3 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 41 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (1318163 : ℝ) 0 10).add (radial_term_hom u (-1040655 : ℝ) 1 8)).add (radial_term_hom u (264894 : ℝ) 2 6)).add (radial_term_hom u (-24990 : ℝ) 3 4)).add (radial_term_hom u (735 : ℝ) 4 2)).add (radial_term_hom u (-3 : ℝ) 5 0))
lemma H10_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 41 → ℝ) : C (1318163 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 41 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1318163 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 41 → ℝ) : MP 41 := C (61611281 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 12) + C (-66661386 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 10) + C (25421715 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 8) + C (-4162620 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 6) + C (283815 : ℝ) * (radiusSq 41 ^ 4 * linear u ^ 4) + C (-6426 : ℝ) * (radiusSq 41 ^ 5 * linear u ^ 2) + C (21 : ℝ) * (radiusSq 41 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 41 → ℝ) : MP 41 := -(C (-66661386 : ℝ) * (radiusSq 41 ^ 0 * linear u ^ 10)) + -(C (25421715 : ℝ) * (radiusSq 41 ^ 1 * linear u ^ 8)) + -(C (-4162620 : ℝ) * (radiusSq 41 ^ 2 * linear u ^ 6)) + -(C (283815 : ℝ) * (radiusSq 41 ^ 3 * linear u ^ 4)) + -(C (-6426 : ℝ) * (radiusSq 41 ^ 4 * linear u ^ 2)) + -(C (21 : ℝ) * (radiusSq 41 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (61611281 : ℝ) * t ^ 12 + (-66661386 : ℝ) * t ^ 10 + (25421715 : ℝ) * t ^ 8 + (-4162620 : ℝ) * t ^ 6 + (283815 : ℝ) * t ^ 4 + (-6426 : ℝ) * t ^ 2 + (21 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 41 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact (((((((radial_term_hom u (61611281 : ℝ) 0 12).add (radial_term_hom u (-66661386 : ℝ) 1 10)).add (radial_term_hom u (25421715 : ℝ) 2 8)).add (radial_term_hom u (-4162620 : ℝ) 3 6)).add (radial_term_hom u (283815 : ℝ) 4 4)).add (radial_term_hom u (-6426 : ℝ) 5 2)).add (radial_term_hom u (21 : ℝ) 6 0))
lemma H12_lap (u : Fin 41 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 41 → ℝ) : C (61611281 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 41 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 41 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 61611281 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

end JointDZ.Dim41
