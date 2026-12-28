import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D28
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 28 → ℝ) : MP 28 := C (28 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 28 → ℝ) : MP 28 := -(C (-1 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (28 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 28 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (28 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 28 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 28 → ℝ) : C (28 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 28 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 28 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 28 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 28 → ℝ) : MP 28 := C (320 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 4) + C (-60 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 28 → ℝ) : MP 28 := -(C (-60 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (320 : ℝ) * t ^ 4 + (-60 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 28 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (320 : ℝ) 0 4).add (radial_term_hom u (-60 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 28 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 28 → ℝ) : C (320 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 28 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 28 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 320 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 28 → ℝ) : MP 28 := C (13056 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 6) + C (-5440 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 4) + C (480 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 28 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 28 → ℝ) : MP 28 := -(C (-5440 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 4)) + -(C (480 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (13056 : ℝ) * t ^ 6 + (-5440 : ℝ) * t ^ 4 + (480 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 28 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (13056 : ℝ) 0 6).add (radial_term_hom u (-5440 : ℝ) 1 4)).add (radial_term_hom u (480 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 28 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 28 → ℝ) : C (13056 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 28 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 28 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 13056 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 28 → ℝ) : MP 28 := C (620160 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 8) + C (-434112 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 6) + C (85680 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 4) + C (-4760 : ℝ) * (radiusSq 28 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 28 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 28 → ℝ) : MP 28 := -(C (-434112 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 6)) + -(C (85680 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 4)) + -(C (-4760 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 28 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (620160 : ℝ) * t ^ 8 + (-434112 : ℝ) * t ^ 6 + (85680 : ℝ) * t ^ 4 + (-4760 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 28 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (620160 : ℝ) 0 8).add (radial_term_hom u (-434112 : ℝ) 1 6)).add (radial_term_hom u (85680 : ℝ) 2 4)).add (radial_term_hom u (-4760 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0)
lemma H8_lap (u : Fin 28 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 28 → ℝ) : C (620160 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 28 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 28 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 620160 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 28 → ℝ) : MP 28 := C (107008 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 10) + C (-109440 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 8) + C (36480 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 6) + C (-4560 : ℝ) * (radiusSq 28 ^ 3 * linear u ^ 4) + C (180 : ℝ) * (radiusSq 28 ^ 4 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 28 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 28 → ℝ) : MP 28 := -(C (-109440 : ℝ) * (radiusSq 28 ^ 0 * linear u ^ 8)) + -(C (36480 : ℝ) * (radiusSq 28 ^ 1 * linear u ^ 6)) + -(C (-4560 : ℝ) * (radiusSq 28 ^ 2 * linear u ^ 4)) + -(C (180 : ℝ) * (radiusSq 28 ^ 3 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 28 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (107008 : ℝ) * t ^ 10 + (-109440 : ℝ) * t ^ 8 + (36480 : ℝ) * t ^ 6 + (-4560 : ℝ) * t ^ 4 + (180 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 28 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (107008 : ℝ) 0 10).add (radial_term_hom u (-109440 : ℝ) 1 8)).add (radial_term_hom u (36480 : ℝ) 2 6)).add (radial_term_hom u (-4560 : ℝ) 3 4)).add (radial_term_hom u (180 : ℝ) 4 2)).add (radial_term_hom u (-1 : ℝ) 5 0)
lemma H10_lap (u : Fin 28 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 28 → ℝ) : C (107008 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 28 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 28 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 107008 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (6796572783000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((84963 : ℝ) / 10000000))^2 * (t^2 - ((4124287 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (12199549626648204474975076583942757 : ℝ) + (91457538710187972762987192276067009 : ℝ) * G2 t + (247483344138488039123542836013500000 : ℝ) * G4 t + (66391862262660884316346875000000000 : ℝ) * G6 t + (6468924873642875000000000000000000 : ℝ) * G8 t + (63514623046875000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap0 G2 G4 G6 G8 G10
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 345568 := by
  apply spherical_bound u hu Fcap0 12199549626648204474975076583942757 345568 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (6796572783000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (91457538710187972762987192276067009 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (247483344138488039123542836013500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (66391862262660884316346875000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6468924873642875000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (63514623046875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (74911750452000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((428749 : ℝ) / 50000000))^2 * (t^2 - ((1658769 : ℝ) / 20000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (132675125130576512538598721674619727 : ℝ) + (999240929502726719936774595839646899 : ℝ) * G2 t + (2709321621451378942834335105230250000 : ℝ) * G4 t + (728223895521082804968042187500000000 : ℝ) * G6 t + (71111734585698625000000000000000000 : ℝ) * G8 t + (700057476562500000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap1 G2 G4 G6 G8 G10
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 349591 := by
  apply spherical_bound u hu Fcap1 132675125130576512538598721674619727 349591 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (74911750452000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (999240929502726719936774595839646899 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2709321621451378942834335105230250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (728223895521082804968042187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (71111734585698625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (700057476562500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (1876533737925000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((865411 : ℝ) / 100000000))^2 * (t^2 - ((2082403 : ℝ) / 25000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (3279680642288418293830681098348413607 : ℝ) + (24822254563202910873361670547627379459 : ℝ) * G2 t + (67446409283095189608431429824998125000 : ℝ) * G4 t + (18162874220641508263857724609375000000 : ℝ) * G6 t + (1777191049783641406250000000000000000 : ℝ) * G8 t + (17536387353515625000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap2 G2 G4 G6 G8 G10
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 353694 := by
  apply spherical_bound u hu Fcap2 3279680642288418293830681098348413607 353694 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (1876533737925000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (24822254563202910873361670547627379459 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (67446409283095189608431429824998125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (18162874220641508263857724609375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1777191049783641406250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (17536387353515625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (29379335081250000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * (t^2 - ((217561 : ℝ) / 25000000))^2 * (t^2 - ((4182731 : ℝ) / 50000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (50668535560172358591591186330683667 : ℝ) + (385422994313147703147080124492051179 : ℝ) * G2 t + (1049533662272237039246917419438125000 : ℝ) * G4 t + (283163055220052906401357421875000000 : ℝ) * G6 t + (27761858700124609375000000000000000 : ℝ) * G8 t + (274552697753906250000000000000000000 : ℝ) * G10 t := by
  unfold Fcap3 G2 G4 G6 G8 G10
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 357878 := by
  apply spherical_bound u hu Fcap3 50668535560172358591591186330683667 357878 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (29379335081250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (385422994313147703147080124492051179 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1049533662272237039246917419438125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (283163055220052906401357421875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (27761858700124609375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (274552697753906250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (301443981300000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * (t^2 - ((878231 : ℝ) / 100000000))^2 * (t^2 - ((4200697 : ℝ) / 50000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (512925249183398670589715152922390943 : ℝ) + (3921492320864229696742103844688030691 : ℝ) * G2 t + (10701399583425770349361012380156250000 : ℝ) * G4 t + (2892702902441833151364804687500000000 : ℝ) * G6 t + (284179110996484375000000000000000000 : ℝ) * G8 t + (2817022851562500000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap4 G2 G4 G6 G8 G10
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 362146 := by
  apply spherical_bound u hu Fcap4 512925249183398670589715152922390943 362146 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (301443981300000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3921492320864229696742103844688030691 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (10701399583425770349361012380156250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2892702902441833151364804687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (284179110996484375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2817022851562500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (7551104206800000000000000000000000000000000 : ℝ) * (t^2 - ((64009 : ℝ) / 253009)) * (t^2 - ((883109 : ℝ) / 100000000))^2 * (t^2 - ((8437409 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (12676304868011381821263752170627147143 : ℝ) + (97420537619050129570656167298005739291 : ℝ) * G2 t + (266430977062413050532702508851785000000 : ℝ) * G4 t + (72154587333026984989400312500000000000 : ℝ) * G6 t + (7102610215287825000000000000000000000 : ℝ) * G8 t + (70565791406250000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap5 G2 G4 G6 G8 G10
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 28 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((253 : ℝ) / 503)) : N ≤ 366501 := by
  apply spherical_bound u hu Fcap5 12676304868011381821263752170627147143 366501 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((64009 : ℝ) / 253009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (7551104206800000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (97420537619050129570656167298005739291 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (266430977062413050532702508851785000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (72154587333026984989400312500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7102610215287825000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (70565791406250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap5]

end JointDZ.D28
