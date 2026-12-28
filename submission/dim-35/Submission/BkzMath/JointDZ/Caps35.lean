import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D35
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 35 → ℝ) : MP 35 := C (35 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 35 → ℝ) : MP 35 := -(C (-1 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (35 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 35 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (35 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 35 → ℝ) : C (35 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 35 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 35 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 35 → ℝ) : MP 35 := C (481 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 4) + C (-74 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 35 → ℝ) : MP 35 := -(C (-74 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (481 : ℝ) * t ^ 4 + (-74 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 35 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (481 : ℝ) 0 4).add (radial_term_hom u (-74 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 35 → ℝ) : C (481 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 35 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 481 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 35 → ℝ) : MP 35 := C (22919 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 6) + C (-7995 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 4) + C (585 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 35 → ℝ) : MP 35 := -(C (-7995 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 4)) + -(C (585 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (22919 : ℝ) * t ^ 6 + (-7995 : ℝ) * t ^ 4 + (585 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 35 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (22919 : ℝ) 0 6).add (radial_term_hom u (-7995 : ℝ) 1 4)).add (radial_term_hom u (585 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 35 → ℝ) : C (22919 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 35 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 22919 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 35 → ℝ) : MP 35 := C (248583 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 8) + C (-148092 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 6) + C (24682 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 4) + C (-1148 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 35 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 35 → ℝ) : MP 35 := -(C (-148092 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 6)) + -(C (24682 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 4)) + -(C (-1148 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (248583 : ℝ) * t ^ 8 + (-148092 : ℝ) * t ^ 6 + (24682 : ℝ) * t ^ 4 + (-1148 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 35 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (248583 : ℝ) 0 8).add (radial_term_hom u (-148092 : ℝ) 1 6)).add (radial_term_hom u (24682 : ℝ) 2 4)).add (radial_term_hom u (-1148 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0)
lemma H8_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 35 → ℝ) : C (248583 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 35 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 248583 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 35 → ℝ) : MP 35 := C (240499 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 10) + C (-212205 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 8) + C (60630 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 6) + C (-6450 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 4) + C (215 : ℝ) * (radiusSq 35 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 35 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 35 → ℝ) : MP 35 := -(C (-212205 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 8)) + -(C (60630 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 6)) + -(C (-6450 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 4)) + -(C (215 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 35 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (240499 : ℝ) * t ^ 10 + (-212205 : ℝ) * t ^ 8 + (60630 : ℝ) * t ^ 6 + (-6450 : ℝ) * t ^ 4 + (215 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 35 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (240499 : ℝ) 0 10).add (radial_term_hom u (-212205 : ℝ) 1 8)).add (radial_term_hom u (60630 : ℝ) 2 6)).add (radial_term_hom u (-6450 : ℝ) 3 4)).add (radial_term_hom u (215 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 35 → ℝ) : C (240499 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 35 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 240499 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 35 → ℝ) : MP 35 := C (1482145 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 12) + C (-1778574 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 10) + C (755055 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 8) + C (-138180 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 6) + C (10575 : ℝ) * (radiusSq 35 ^ 4 * linear u ^ 4) + C (-270 : ℝ) * (radiusSq 35 ^ 5 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 35 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 35 → ℝ) : MP 35 := -(C (-1778574 : ℝ) * (radiusSq 35 ^ 0 * linear u ^ 10)) + -(C (755055 : ℝ) * (radiusSq 35 ^ 1 * linear u ^ 8)) + -(C (-138180 : ℝ) * (radiusSq 35 ^ 2 * linear u ^ 6)) + -(C (10575 : ℝ) * (radiusSq 35 ^ 3 * linear u ^ 4)) + -(C (-270 : ℝ) * (radiusSq 35 ^ 4 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 35 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (1482145 : ℝ) * t ^ 12 + (-1778574 : ℝ) * t ^ 10 + (755055 : ℝ) * t ^ 8 + (-138180 : ℝ) * t ^ 6 + (10575 : ℝ) * t ^ 4 + (-270 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 35 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (1482145 : ℝ) 0 12).add (radial_term_hom u (-1778574 : ℝ) 1 10)).add (radial_term_hom u (755055 : ℝ) 2 8)).add (radial_term_hom u (-138180 : ℝ) 3 6)).add (radial_term_hom u (10575 : ℝ) 4 4)).add (radial_term_hom u (-270 : ℝ) 5 2)).add (radial_term_hom u (1 : ℝ) 6 0)
lemma H12_lap (u : Fin 35 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 35 → ℝ) : C (1482145 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 35 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 35 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 1482145 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (7886849296964785875000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((996843 : ℝ) / 50000000))^2 * (t^2 - ((9747213 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (923660214877556928739017479405617180309878 : ℝ) + (7785699293694593266514847928915958259661313 : ℝ) * G2 t + (25620242625022337304990759711299608579351435 : ℝ) * G4 t + (8897134460392856500676159479857853500000000 : ℝ) * G6 t + (6260989177062531831237981162500000000000000 : ℝ) * G8 t + (23420695508753741282500000000000000000000000 : ℝ) * G10 t + (5321240025075000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 35 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 5003836 := by
  apply spherical_bound u hu Fcap0 923660214877556928739017479405617180309878 5003836 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (7886849296964785875000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (7785699293694593266514847928915958259661313 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (25620242625022337304990759711299608579351435 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8897134460392856500676159479857853500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6260989177062531831237981162500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (23420695508753741282500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5321240025075000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

end JointDZ.D35
