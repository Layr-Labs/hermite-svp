import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D33
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 33 → ℝ) : MP 33 := C (33 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 33 → ℝ) : MP 33 := -(C (-1 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (33 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 33 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (33 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 33 → ℝ) : C (33 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 33 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 33 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 33 → ℝ) : MP 33 := C (1295 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 4) + C (-210 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 33 → ℝ) : MP 33 := -(C (-210 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1295 : ℝ) * t ^ 4 + (-210 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 33 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1295 : ℝ) 0 4).add (radial_term_hom u (-210 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 33 → ℝ) : C (1295 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 33 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1295 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 33 → ℝ) : MP 33 := C (19721 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 6) + C (-7215 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 4) + C (555 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 33 → ℝ) : MP 33 := -(C (-7215 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 4)) + -(C (555 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (19721 : ℝ) * t ^ 6 + (-7215 : ℝ) * t ^ 4 + (555 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 33 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (19721 : ℝ) 0 6).add (radial_term_hom u (-7215 : ℝ) 1 4)).add (radial_term_hom u (555 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 33 → ℝ) : C (19721 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 33 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 19721 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 33 → ℝ) : MP 33 := C (1031355 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 8) + C (-641732 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 6) + C (111930 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 4) + C (-5460 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 33 → ℝ) : MP 33 := -(C (-641732 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 6)) + -(C (111930 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 4)) + -(C (-5460 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (1031355 : ℝ) * t ^ 8 + (-641732 : ℝ) * t ^ 6 + (111930 : ℝ) * t ^ 4 + (-5460 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 33 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (1031355 : ℝ) 0 8).add (radial_term_hom u (-641732 : ℝ) 1 6)).add (radial_term_hom u (111930 : ℝ) 2 4)).add (radial_term_hom u (-5460 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0)
lemma H8_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 33 → ℝ) : C (1031355 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 33 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 1031355 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 33 → ℝ) : MP 33 := C (4060189 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 10) + C (-3728745 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 8) + C (1110690 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 6) + C (-123410 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 4) + C (4305 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 2) + C (-21 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 33 → ℝ) : MP 33 := -(C (-3728745 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 8)) + -(C (1110690 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 6)) + -(C (-123410 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 4)) + -(C (4305 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 2)) + -(C (-21 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (4060189 : ℝ) * t ^ 10 + (-3728745 : ℝ) * t ^ 8 + (1110690 : ℝ) * t ^ 6 + (-123410 : ℝ) * t ^ 4 + (4305 : ℝ) * t ^ 2 + (-21 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 33 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (4060189 : ℝ) 0 10).add (radial_term_hom u (-3728745 : ℝ) 1 8)).add (radial_term_hom u (1110690 : ℝ) 2 6)).add (radial_term_hom u (-123410 : ℝ) 3 4)).add (radial_term_hom u (4305 : ℝ) 4 2)).add (radial_term_hom u (-21 : ℝ) 5 0)
lemma H10_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 33 → ℝ) : C (4060189 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 33 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 4060189 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 33 → ℝ) : MP 33 := C (12746447 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 12) + C (-15872934 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 10) + C (7002765 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 8) + C (-1333860 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 6) + C (106425 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 4) + C (-2838 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 2) + C (11 : ℝ) * (radiusSq 33 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 33 → ℝ) : MP 33 := -(C (-15872934 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 10)) + -(C (7002765 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 8)) + -(C (-1333860 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 6)) + -(C (106425 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 4)) + -(C (-2838 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 2)) + -(C (11 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (12746447 : ℝ) * t ^ 12 + (-15872934 : ℝ) * t ^ 10 + (7002765 : ℝ) * t ^ 8 + (-1333860 : ℝ) * t ^ 6 + (106425 : ℝ) * t ^ 4 + (-2838 : ℝ) * t ^ 2 + (11 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 33 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (12746447 : ℝ) 0 12).add (radial_term_hom u (-15872934 : ℝ) 1 10)).add (radial_term_hom u (7002765 : ℝ) 2 8)).add (radial_term_hom u (-1333860 : ℝ) 3 6)).add (radial_term_hom u (106425 : ℝ) 4 4)).add (radial_term_hom u (-2838 : ℝ) 5 2)).add (radial_term_hom u (11 : ℝ) 6 0)
lemma H12_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 33 → ℝ) : C (12746447 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 33 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 12746447 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h

noncomputable def H14 (u : Fin 33 → ℝ) : MP 33 := C (84482265 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 14) + C (-134875195 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 12) + C (80925117 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 10) + C (-22903335 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 8) + C (3143595 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 6) + C (-192465 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 4) + C (4095 : ℝ) * (radiusSq 33 ^ 6 * linear u ^ 2) + C (-13 : ℝ) * (radiusSq 33 ^ 7 * linear u ^ 0)
noncomputable def H14rem (u : Fin 33 → ℝ) : MP 33 := -(C (-134875195 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 12)) + -(C (80925117 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 10)) + -(C (-22903335 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 8)) + -(C (3143595 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 6)) + -(C (-192465 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 4)) + -(C (4095 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 2)) + -(C (-13 : ℝ) * (radiusSq 33 ^ 6 * linear u ^ 0))
noncomputable def G14 (t : ℝ) : ℝ := (84482265 : ℝ) * t ^ 14 + (-134875195 : ℝ) * t ^ 12 + (80925117 : ℝ) * t ^ 10 + (-22903335 : ℝ) * t ^ 8 + (3143595 : ℝ) * t ^ 6 + (-192465 : ℝ) * t ^ 4 + (4095 : ℝ) * t ^ 2 + (-13 : ℝ) * t ^ 0
lemma H14_hom (u : Fin 33 → ℝ) : (H14 u).IsHomogeneous 14 := by
  unfold H14
  exact (((((((radial_term_hom u (84482265 : ℝ) 0 14).add (radial_term_hom u (-134875195 : ℝ) 1 12)).add (radial_term_hom u (80925117 : ℝ) 2 10)).add (radial_term_hom u (-22903335 : ℝ) 3 8)).add (radial_term_hom u (3143595 : ℝ) 4 6)).add (radial_term_hom u (-192465 : ℝ) 5 4)).add (radial_term_hom u (4095 : ℝ) 6 2)).add (radial_term_hom u (-13 : ℝ) 7 0)
lemma H14_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H14 u) = 0 := by
  unfold H14
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H14_decomp (u : Fin 33 → ℝ) : C (84482265 : ℝ) * (linear u) ^ 14 = H14 u + radiusSq 33 * H14rem u := by
  unfold H14 H14rem
  ring
lemma H14_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H14 u).eval v = G14 (∑ i, u i * v i) := by
  simp [H14, G14, eval_radius v hv, eval_linear]
lemma G14_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H14 (u i)) (fun i => H14rem (u i)) 84482265 (by norm_num)
    (fun i => H14_hom (u i)) (fun i => H14_lap (u i) (hu i)) (fun i => H14_decomp (u i))
  simpa only [H14_eval _ _ (hu _)] using h

noncomputable def H16 (u : Fin 33 → ℝ) : MP 33 := C (20270111449 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 16) + C (-39875629080 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 14) + C (30751544460 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 12) + C (-11869017160 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 10) + C (2427753510 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 8) + C (-256517352 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 6) + C (12574380 : ℝ) * (radiusSq 33 ^ 6 * linear u ^ 4) + C (-219960 : ℝ) * (radiusSq 33 ^ 7 * linear u ^ 2) + C (585 : ℝ) * (radiusSq 33 ^ 8 * linear u ^ 0)
noncomputable def H16rem (u : Fin 33 → ℝ) : MP 33 := -(C (-39875629080 : ℝ) * (radiusSq 33 ^ 0 * linear u ^ 14)) + -(C (30751544460 : ℝ) * (radiusSq 33 ^ 1 * linear u ^ 12)) + -(C (-11869017160 : ℝ) * (radiusSq 33 ^ 2 * linear u ^ 10)) + -(C (2427753510 : ℝ) * (radiusSq 33 ^ 3 * linear u ^ 8)) + -(C (-256517352 : ℝ) * (radiusSq 33 ^ 4 * linear u ^ 6)) + -(C (12574380 : ℝ) * (radiusSq 33 ^ 5 * linear u ^ 4)) + -(C (-219960 : ℝ) * (radiusSq 33 ^ 6 * linear u ^ 2)) + -(C (585 : ℝ) * (radiusSq 33 ^ 7 * linear u ^ 0))
noncomputable def G16 (t : ℝ) : ℝ := (20270111449 : ℝ) * t ^ 16 + (-39875629080 : ℝ) * t ^ 14 + (30751544460 : ℝ) * t ^ 12 + (-11869017160 : ℝ) * t ^ 10 + (2427753510 : ℝ) * t ^ 8 + (-256517352 : ℝ) * t ^ 6 + (12574380 : ℝ) * t ^ 4 + (-219960 : ℝ) * t ^ 2 + (585 : ℝ) * t ^ 0
lemma H16_hom (u : Fin 33 → ℝ) : (H16 u).IsHomogeneous 16 := by
  unfold H16
  exact ((((((((radial_term_hom u (20270111449 : ℝ) 0 16).add (radial_term_hom u (-39875629080 : ℝ) 1 14)).add (radial_term_hom u (30751544460 : ℝ) 2 12)).add (radial_term_hom u (-11869017160 : ℝ) 3 10)).add (radial_term_hom u (2427753510 : ℝ) 4 8)).add (radial_term_hom u (-256517352 : ℝ) 5 6)).add (radial_term_hom u (12574380 : ℝ) 6 4)).add (radial_term_hom u (-219960 : ℝ) 7 2)).add (radial_term_hom u (585 : ℝ) 8 0)
lemma H16_lap (u : Fin 33 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H16 u) = 0 := by
  unfold H16
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H16_decomp (u : Fin 33 → ℝ) : C (20270111449 : ℝ) * (linear u) ^ 16 = H16 u + radiusSq 33 * H16rem u := by
  unfold H16 H16rem
  ring
lemma H16_eval (u v : Fin 33 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H16 u).eval v = G16 (∑ i, u i * v i) := by
  simp [H16, G16, eval_radius v hv, eval_linear]
lemma G16_nonneg {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H16 (u i)) (fun i => H16rem (u i)) 20270111449 (by norm_num)
    (fun i => H16_hom (u i)) (fun i => H16_lap (u i) (hu i)) (fun i => H16_decomp (u i))
  simpa only [H16_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (149496909900237629152973550000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((1136977 : ℝ) / 100000000))^2 * (t^2 - ((8990841 : ℝ) / 100000000))^2 * ((t^2 + ((-6054631 : ℝ) / 8000000))^2 + ((12456151293839 : ℝ) / 64000000000000))
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (8530189323694518100452805245786074141235407617332761547072 : ℝ) + (76827527708371832922129226932967165749283000689341872888680 : ℝ) * G2 t + (81422176234632263411063194959755716602288600439504113203661 : ℝ) * G4 t + (76534174042536419820802511644765893384861039923824945653875 : ℝ) * G6 t + (8844558154822307772007462033738052090189431182074900000000 : ℝ) * G8 t + (5103446270559941166269714728082394496721100000000000000000 : ℝ) * G10 t + (149180260078740278458240170000000000000000000000000 : ℝ) * G12 t + (8405638880941602300000000000000000000000000000000 : ℝ) * G14 t + (7375238674753950000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 33 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 2696599 := by
  apply spherical_bound u hu Fcap0 8530189323694518100452805245786074141235407617332761547072 2696599 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (149496909900237629152973550000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (76827527708371832922129226932967165749283000689341872888680 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (81422176234632263411063194959755716602288600439504113203661 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (76534174042536419820802511644765893384861039923824945653875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8844558154822307772007462033738052090189431182074900000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (5103446270559941166269714728082394496721100000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (149180260078740278458240170000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8405638880941602300000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (7375238674753950000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

end JointDZ.D33
