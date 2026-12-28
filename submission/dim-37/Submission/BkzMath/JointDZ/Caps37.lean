import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D37
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 37 → ℝ) : MP 37 := C (37 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 37 → ℝ) : MP 37 := -(C (-1 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (37 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 37 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (37 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 37 → ℝ) : C (37 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 37 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 37 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 37 → ℝ) : MP 37 := C (533 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 4) + C (-78 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 37 → ℝ) : MP 37 := -(C (-78 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (533 : ℝ) * t ^ 4 + (-78 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 37 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (533 : ℝ) 0 4).add (radial_term_hom u (-78 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 37 → ℝ) : C (533 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 37 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 533 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 37 → ℝ) : MP 37 := C (5289 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 6) + C (-1763 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 4) + C (123 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 37 → ℝ) : MP 37 := -(C (-1763 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 4)) + -(C (123 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (5289 : ℝ) * t ^ 6 + (-1763 : ℝ) * t ^ 4 + (123 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 37 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (5289 : ℝ) 0 6).add (radial_term_hom u (-1763 : ℝ) 1 4)).add (radial_term_hom u (123 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 37 → ℝ) : C (5289 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 37 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 5289 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 37 → ℝ) : MP 37 := C (42441 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 8) + C (-24252 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 6) + C (3870 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 4) + C (-172 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 37 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 37 → ℝ) : MP 37 := -(C (-24252 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 6)) + -(C (3870 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 4)) + -(C (-172 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (42441 : ℝ) * t ^ 8 + (-24252 : ℝ) * t ^ 6 + (3870 : ℝ) * t ^ 4 + (-172 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 37 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (42441 : ℝ) 0 8).add (radial_term_hom u (-24252 : ℝ) 1 6)).add (radial_term_hom u (3870 : ℝ) 2 4)).add (radial_term_hom u (-172 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 37 → ℝ) : C (42441 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 37 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 42441 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 37 → ℝ) : MP 37 := C (296429 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 10) + C (-251685 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 8) + C (69090 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 6) + C (-7050 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 4) + C (225 : ℝ) * (radiusSq 37 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 37 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 37 → ℝ) : MP 37 := -(C (-251685 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 8)) + -(C (69090 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 6)) + -(C (-7050 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 4)) + -(C (225 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 37 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (296429 : ℝ) * t ^ 10 + (-251685 : ℝ) * t ^ 8 + (69090 : ℝ) * t ^ 6 + (-7050 : ℝ) * t ^ 4 + (225 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 37 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (296429 : ℝ) 0 10).add (radial_term_hom u (-251685 : ℝ) 1 8)).add (radial_term_hom u (69090 : ℝ) 2 6)).add (radial_term_hom u (-7050 : ℝ) 3 4)).add (radial_term_hom u (225 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 37 → ℝ) : C (296429 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 37 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 296429 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 37 → ℝ) : MP 37 := C (5632151 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 12) + C (-6521438 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 10) + C (2667861 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 8) + C (-469812 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 6) + C (34545 : ℝ) * (radiusSq 37 ^ 4 * linear u ^ 4) + C (-846 : ℝ) * (radiusSq 37 ^ 5 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 37 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 37 → ℝ) : MP 37 := -(C (-6521438 : ℝ) * (radiusSq 37 ^ 0 * linear u ^ 10)) + -(C (2667861 : ℝ) * (radiusSq 37 ^ 1 * linear u ^ 8)) + -(C (-469812 : ℝ) * (radiusSq 37 ^ 2 * linear u ^ 6)) + -(C (34545 : ℝ) * (radiusSq 37 ^ 3 * linear u ^ 4)) + -(C (-846 : ℝ) * (radiusSq 37 ^ 4 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 37 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (5632151 : ℝ) * t ^ 12 + (-6521438 : ℝ) * t ^ 10 + (2667861 : ℝ) * t ^ 8 + (-469812 : ℝ) * t ^ 6 + (34545 : ℝ) * t ^ 4 + (-846 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 37 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (5632151 : ℝ) 0 12).add (radial_term_hom u (-6521438 : ℝ) 1 10)).add (radial_term_hom u (2667861 : ℝ) 2 8)).add (radial_term_hom u (-469812 : ℝ) 3 6)).add (radial_term_hom u (34545 : ℝ) 4 4)).add (radial_term_hom u (-846 : ℝ) 5 2)).add (radial_term_hom u (3 : ℝ) 6 0)
lemma H12_lap (u : Fin 37 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 37 → ℝ) : C (5632151 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 37 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 37 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 5632151 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (2187190964297799214837646484375000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((37041 : ℝ) / 1562500))^2 * (t^2 - ((5112049 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (142247973247740048839361159467650147103892 : ℝ) + (1320887401930645579220713352190712582101455 : ℝ) * G2 t + (4577839537105319877286418936975129250622563 : ℝ) * G4 t + (8326947874793092762595219639034781659375000 : ℝ) * G6 t + (8602264371945619710921842347907714843750000 : ℝ) * G8 t + (4839537375240633433903564453125000000000000 : ℝ) * G10 t + (388340256555230712890625000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 8857774 := by
  apply spherical_bound u hu Fcap0 142247973247740048839361159467650147103892 8857774 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (2187190964297799214837646484375000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1320887401930645579220713352190712582101455 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4577839537105319877286418936975129250622563 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8326947874793092762595219639034781659375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8602264371945619710921842347907714843750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4839537375240633433903564453125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (388340256555230712890625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (5737029863301226935900000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * t^2 * (t^2 - ((2375899 : ℝ) / 100000000))^2 * (t^2 - ((10238229 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (371243130148596882841440949337251848880378812 : ℝ) + (3452836551092733371087515270094150751558316255 : ℝ) * G2 t + (11974700031037184366887358427887986317077937443 : ℝ) * G4 t + (21794523938707306667359986993871087414400000000 : ℝ) * G6 t + (22529307710001667636942702886740000000000000000 : ℝ) * G8 t + (12683754755390108848224000000000000000000000000 : ℝ) * G10 t + (1018621458000900000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 8896970 := by
  apply spherical_bound u hu Fcap1 371243130148596882841440949337251848880378812 8896970 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (5737029863301226935900000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3452836551092733371087515270094150751558316255 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (11974700031037184366887358427887986317077937443 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (21794523938707306667359986993871087414400000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (22529307710001667636942702886740000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12683754755390108848224000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1018621458000900000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (57427654589074205436000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((477199 : ℝ) / 20000000))^2 * (t^2 - ((10256463 : ℝ) / 100000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (3685312002927816963677954387509415207956308 : ℝ) + (34372273760337511510399037587517021484838295 : ℝ) * G2 t + (119349775769283563445599229607168057236881987 : ℝ) * G4 t + (217440074785015343264844261633560450960000000 : ℝ) * G6 t + (224994254548355363620526115226400000000000000 : ℝ) * G8 t + (126806188519321889254560000000000000000000000 : ℝ) * G10 t + (10196398248036000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 8962914 := by
  apply spherical_bound u hu Fcap2 3685312002927816963677954387509415207956308 8962914 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (57427654589074205436000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (34372273760337511510399037587517021484838295 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (119349775769283563445599229607168057236881987 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (217440074785015343264844261633560450960000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (224994254548355363620526115226400000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (126806188519321889254560000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (10196398248036000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (5748503920162180823100000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * t^2 * (t^2 - ((2396119 : ℝ) / 100000000))^2 * (t^2 - ((10282737 : ℝ) / 100000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (365760940790578801936635703919311807557786492 : ℝ) + (3420386790170894000329864433477636263365898455 : ℝ) * G2 t + (11889213375583049058283120549096340761408111963 : ℝ) * G4 t + (21681985972997806542034409570758016305600000000 : ℝ) * G6 t + (22459753268098925051376517751220000000000000000 : ℝ) * G8 t + (12674330922528152369232000000000000000000000000 : ℝ) * G10 t + (1020658700408100000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 9029648 := by
  apply spherical_bound u hu Fcap3 365760940790578801936635703919311807557786492 9029648 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (5748503920162180823100000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3420386790170894000329864433477636263365898455 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (11889213375583049058283120549096340761408111963 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (21681985972997806542034409570758016305600000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (22459753268098925051376517751220000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12674330922528152369232000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1020658700408100000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (1404845031021852483984375000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((150149 : ℝ) / 6250000))^2 * (t^2 - ((10301009 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (88645704523832671576359973058321545733292 : ℝ) + (831406029737100630887306493956006613353455 : ℝ) * G2 t + (2893571952451088666948425132255057530120163 : ℝ) * G4 t + (5282169259110252698963589448818309962500000 : ℝ) * G6 t + (5476959318655593856927673337460937500000000 : ℝ) * G8 t + (3093901065309333740601562500000000000000000 : ℝ) * G10 t + (249433126175390625000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 9097178 := by
  apply spherical_bound u hu Fcap4 88645704523832671576359973058321545733292 9097178 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (1404845031021852483984375000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (831406029737100630887306493956006613353455 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2893571952451088666948425132255057530120163 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5282169259110252698963589448818309962500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5476959318655593856927673337460937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3093901065309333740601562500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (249433126175390625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (57657364978178616924000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((484549 : ℝ) / 20000000))^2 * (t^2 - ((10345659 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (3576552064869012634220230700487259340649828 : ℝ) + (33732913988475739362807871251977784511586095 : ℝ) * G2 t + (117670378734973688717635033213511486930936267 : ℝ) * G4 t + (215233152693159764620809127488420961760000000 : ℝ) * G6 t + (223636933471571780731281734826400000000000000 : ℝ) * G8 t + (126629348990750978099520000000000000000000000 : ℝ) * G10 t + (10237183800324000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 9234709 := by
  apply spherical_bound u hu Fcap5 3576552064869012634220230700487259340649828 9234709 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (57657364978178616924000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (33732913988475739362807871251977784511586095 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (117670378734973688717635033213511486930936267 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (215233152693159764620809127488420961760000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (223636933471571780731281734826400000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (126629348990750978099520000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (10237183800324000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (2314599042934488100000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((2439291 : ℝ) / 100000000))^2 * (t^2 - ((10390413 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (141135933788835087064373855906372576754557 : ℝ) + (1338904555908640327810000472486411230845930 : ℝ) * G2 t + (4681389182723434830344821875187413054091373 : ℝ) * G4 t + (8579807422673454270870503878607374400000000 : ℝ) * G6 t + (8933250477213946969271308620000000000000000 : ℝ) * G8 t + (5069949084444122288000000000000000000000000 : ℝ) * G10 t + (410961823100000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 9375641 := by
  apply spherical_bound u hu Fcap6 141135933788835087064373855906372576754557 9375641 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (2314599042934488100000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1338904555908640327810000472486411230845930 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4681389182723434830344821875187413054091373 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8579807422673454270870503878607374400000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8933250477213946969271308620000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (5069949084444122288000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (410961823100000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (904492716735213998437500000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1227953 : ℝ) / 50000000))^2 * (t^2 - ((2606789 : ℝ) / 25000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (54216672225946537226264504429872163124948 : ℝ) + (517491403818923937840193897125240590154495 : ℝ) * G2 t + (1813869592336432773941266294273731577029547 : ℝ) * G4 t + (3331035828318555966679426258453363150000000 : ℝ) * G6 t + (3475103243311158205789589356875000000000000 : ℝ) * G8 t + (1976445905153245112437500000000000000000000 : ℝ) * G10 t + (160594543139062500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 9520105 := by
  apply spherical_bound u hu Fcap7 54216672225946537226264504429872163124948 9520105 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (904492716735213998437500000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (517491403818923937840193897125240590154495 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1813869592336432773941266294273731577029547 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3331035828318555966679426258453363150000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3475103243311158205789589356875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1976445905153245112437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (160594543139062500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (56812392341870161889648437500000000000000000000 : ℝ) * (t^2 - ((41209 : ℝ) / 162409)) * t^2 * (t^2 - ((78117 : ℝ) / 3125000))^2 * (t^2 - ((5267801 : ℝ) / 50000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (3259215104649460317709013652205887000732 : ℝ) + (31593160018566434378898238570166326616655 : ℝ) * G2 t + (111395069610222345426254420059568320865923 : ℝ) * G4 t + (205589846996127223169441567631842256250000 : ℝ) * G6 t + (215588655166830318653009184990234375000000 : ℝ) * G8 t + (123321404376847334036132812500000000000000 : ℝ) * G10 t + (10087157169946289062500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((203 : ℝ) / 403)) : N ≤ 9897707 := by
  apply spherical_bound u hu Fcap8 3259215104649460317709013652205887000732 9897707 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((41209 : ℝ) / 162409) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (56812392341870161889648437500000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (31593160018566434378898238570166326616655 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (111395069610222345426254420059568320865923 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (205589846996127223169441567631842256250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (215588655166830318653009184990234375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (123321404376847334036132812500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (10087157169946289062500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (3654060128577378975000000000000000000000000000000 : ℝ) * (t^2 - ((2601 : ℝ) / 10201)) * t^2 * (t^2 - ((2540039 : ℝ) / 100000000))^2 * (t^2 - ((5318199 : ℝ) / 50000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (200469629371435131978598829453700675755772 : ℝ) + (1975765128383989150321989581938014670976855 : ℝ) * G2 t + (7009423325576553350210254842882927295221083 : ℝ) * G4 t + (13001451470353953204135621057898613300000000 : ℝ) * G6 t + (13702695273320044808768756967500000000000000 : ℝ) * G8 t + (7881729315205090936500000000000000000000000 : ℝ) * G10 t + (648785895225000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 37 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((51 : ℝ) / 101)) : N ≤ 10300819 := by
  apply spherical_bound u hu Fcap9 200469629371435131978598829453700675755772 10300819 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((2601 : ℝ) / 10201) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (3654060128577378975000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1975765128383989150321989581938014670976855 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (7009423325576553350210254842882927295221083 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (13001451470353953204135621057898613300000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (13702695273320044808768756967500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7881729315205090936500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (648785895225000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap9]

end JointDZ.D37
