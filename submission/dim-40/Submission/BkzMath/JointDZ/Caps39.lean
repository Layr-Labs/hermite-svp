import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D39
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 39 → ℝ) : MP 39 := C (39 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 39 → ℝ) : MP 39 := -(C (-1 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (39 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 39 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (39 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 39 → ℝ) : C (39 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 39 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 39 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 39 → ℝ) : MP 39 := C (1763 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 4) + C (-246 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 39 → ℝ) : MP 39 := -(C (-246 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1763 : ℝ) * t ^ 4 + (-246 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 39 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1763 : ℝ) 0 4).add (radial_term_hom u (-246 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 39 → ℝ) : C (1763 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 39 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1763 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 39 → ℝ) : MP 39 := C (6063 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 6) + C (-1935 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 4) + C (129 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 39 → ℝ) : MP 39 := -(C (-1935 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 4)) + -(C (129 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (6063 : ℝ) * t ^ 6 + (-1935 : ℝ) * t ^ 4 + (129 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 39 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (6063 : ℝ) 0 6).add (radial_term_hom u (-1935 : ℝ) 1 4)).add (radial_term_hom u (129 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 39 → ℝ) : C (6063 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 39 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 6063 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 39 → ℝ) : MP 39 := C (50337 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 8) + C (-27636 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 6) + C (4230 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 4) + C (-180 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 39 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 39 → ℝ) : MP 39 := -(C (-27636 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 6)) + -(C (4230 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 4)) + -(C (-180 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (50337 : ℝ) * t ^ 8 + (-27636 : ℝ) * t ^ 6 + (4230 : ℝ) * t ^ 4 + (-180 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 39 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (50337 : ℝ) 0 8).add (radial_term_hom u (-27636 : ℝ) 1 6)).add (radial_term_hom u (4230 : ℝ) 2 4)).add (radial_term_hom u (-180 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 39 → ℝ) : C (50337 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 39 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 50337 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 39 → ℝ) : MP 39 := C (3260719 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 10) + C (-2667861 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 8) + C (704718 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 6) + C (-69090 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 4) + C (2115 : ℝ) * (radiusSq 39 ^ 4 * linear u ^ 2) + C (-9 : ℝ) * (radiusSq 39 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 39 → ℝ) : MP 39 := -(C (-2667861 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 8)) + -(C (704718 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 6)) + -(C (-69090 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 4)) + -(C (2115 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 2)) + -(C (-9 : ℝ) * (radiusSq 39 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (3260719 : ℝ) * t ^ 10 + (-2667861 : ℝ) * t ^ 8 + (704718 : ℝ) * t ^ 6 + (-69090 : ℝ) * t ^ 4 + (2115 : ℝ) * t ^ 2 + (-9 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 39 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (3260719 : ℝ) 0 10).add (radial_term_hom u (-2667861 : ℝ) 1 8)).add (radial_term_hom u (704718 : ℝ) 2 6)).add (radial_term_hom u (-69090 : ℝ) 3 4)).add (radial_term_hom u (2115 : ℝ) 4 2)).add (radial_term_hom u (-9 : ℝ) 5 0)
lemma H10_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 39 → ℝ) : C (3260719 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 39 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 3260719 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 39 → ℝ) : MP 39 := C (7070147 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 12) + C (-7908978 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 10) + C (3121965 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 8) + C (-529788 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 6) + C (37485 : ℝ) * (radiusSq 39 ^ 4 * linear u ^ 4) + C (-882 : ℝ) * (radiusSq 39 ^ 5 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 39 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 39 → ℝ) : MP 39 := -(C (-7908978 : ℝ) * (radiusSq 39 ^ 0 * linear u ^ 10)) + -(C (3121965 : ℝ) * (radiusSq 39 ^ 1 * linear u ^ 8)) + -(C (-529788 : ℝ) * (radiusSq 39 ^ 2 * linear u ^ 6)) + -(C (37485 : ℝ) * (radiusSq 39 ^ 3 * linear u ^ 4)) + -(C (-882 : ℝ) * (radiusSq 39 ^ 4 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 39 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (7070147 : ℝ) * t ^ 12 + (-7908978 : ℝ) * t ^ 10 + (3121965 : ℝ) * t ^ 8 + (-529788 : ℝ) * t ^ 6 + (37485 : ℝ) * t ^ 4 + (-882 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 39 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (7070147 : ℝ) 0 12).add (radial_term_hom u (-7908978 : ℝ) 1 10)).add (radial_term_hom u (3121965 : ℝ) 2 8)).add (radial_term_hom u (-529788 : ℝ) 3 6)).add (radial_term_hom u (37485 : ℝ) 4 4)).add (radial_term_hom u (-882 : ℝ) 5 2)).add (radial_term_hom u (3 : ℝ) 6 0)
lemma H12_lap (u : Fin 39 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 39 → ℝ) : C (7070147 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 39 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 39 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 7070147 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (157141040247478293081075000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((1285519 : ℝ) / 50000000))^2 * (t^2 - ((10570789 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (5321192961734663347389936660923457904931189354 : ℝ) + (58173673042426219257915469822363126258526118877 : ℝ) * G2 t + (71580549646354912767612648624415302415298309841 : ℝ) * G4 t + (410553558824717118518128752808623738892300000000 : ℝ) * G6 t + (444699514945582210418580840096817500000000000000 : ℝ) * G8 t + (29190345005226772143640500000000000000000000000 : ℝ) * G10 t + (22225993355934225000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 16811983 := by
  apply spherical_bound u hu Fcap0 5321192961734663347389936660923457904931189354 16811983 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (157141040247478293081075000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (58173673042426219257915469822363126258526118877 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (71580549646354912767612648624415302415298309841 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (410553558824717118518128752808623738892300000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (444699514945582210418580840096817500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (29190345005226772143640500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (22225993355934225000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (754729536746451948932250000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * t^2 * (t^2 - ((128629 : ℝ) / 5000000))^2 * (t^2 - ((10577127 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (25396348216574371932222732712881711025333478 : ℝ) + (278491962781567330797764920070697750324392639 : ℝ) * G2 t + (343022128007408808299534997602267573689686387 : ℝ) * G4 t + (1968734468347405977660571174945811681770000000 : ℝ) * G6 t + (2133656184225448469511843369496825000000000000 : ℝ) * G8 t + (140126534737539578653815000000000000000000000 : ℝ) * G10 t + (106748775767526750000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 16912049 := by
  apply spherical_bound u hu Fcap1 25396348216574371932222732712881711025333478 16912049 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (754729536746451948932250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (278491962781567330797764920070697750324392639 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (343022128007408808299534997602267573689686387 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1968734468347405977660571174945811681770000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2133656184225448469511843369496825000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (140126534737539578653815000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (106748775767526750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (2324566392618034885320000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((515833 : ℝ) / 20000000))^2 * (t^2 - ((1059583 : ℝ) / 10000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (77377535120912453255378695036089232845734 : ℝ) + (852679658335247646002121784022229697147067 : ℝ) * G2 t + (1051781565005882520469325124903855814767111 : ℝ) * G4 t + (6043101051739984860530005297025426980000000 : ℝ) * G6 t + (6556158782667864104520773011300000000000000 : ℝ) * G8 t + (431050971608874623628000000000000000000000 : ℝ) * G10 t + (328786147249560000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 17081189 := by
  apply spherical_bound u hu Fcap2 77377535120912453255378695036089232845734 17081189 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (2324566392618034885320000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (852679658335247646002121784022229697147067 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1051781565005882520469325124903855814767111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (6043101051739984860530005297025426980000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6556158782667864104520773011300000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (431050971608874623628000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (328786147249560000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (3938744767932068574949218750000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * t^2 * (t^2 - ((16161 : ℝ) / 625000))^2 * (t^2 - ((10614547 : ℝ) / 100000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (129685162141693917180051687621501293117234 : ℝ) + (1436218545202102627495823071132847295218317 : ℝ) * G2 t + (1774157105406790091368034773972998591950361 : ℝ) * G4 t + (10204602084197409221059460522836946648750000 : ℝ) * G6 t + (11082514628592981229958705709429296875000000 : ℝ) * G8 t + (729459555259192532381953125000000000000000 : ℝ) * G10 t + (557095173259066406250000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 17253342 := by
  apply spherical_bound u hu Fcap3 129685162141693917180051687621501293117234 17253342 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (3938744767932068574949218750000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1436218545202102627495823071132847295218317 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1774157105406790091368034773972998591950361 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10204602084197409221059460522836946648750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11082514628592981229958705709429296875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (729459555259192532381953125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (557095173259066406250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (11947510894456114818750000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((1296183 : ℝ) / 50000000))^2 * (t^2 - ((5316639 : ℝ) / 50000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (389076688166212499686841848798433926466162 : ℝ) + (4330668652922638696221094906600609824562181 : ℝ) * G2 t + (5357474450781012903963728260358824032698673 : ℝ) * G4 t + (30848511261864850660305939008274296200000000 : ℝ) * G6 t + (33537400816127563549449007285000000000000000 : ℝ) * G8 t + (2209920077274230600500000000000000000000000 : ℝ) * G10 t + (1689853251206250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 17428591 := by
  apply spherical_bound u hu Fcap4 389076688166212499686841848798433926466162 17428591 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (11947510894456114818750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4330668652922638696221094906600609824562181 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5357474450781012903963728260358824032698673 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (30848511261864850660305939008274296200000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (33537400816127563549449007285000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2209920077274230600500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1689853251206250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (321400852074306479475000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((1302803 : ℝ) / 50000000))^2 * (t^2 - ((10670783 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (10236466801976407907278155061560937789595002 : ℝ) + (115117800996543154417483051153672843534223101 : ℝ) * G2 t + (142830207007848524793857894347210214814876033 : ℝ) * G4 t + (824205623874597676479582381547018738700000000 : ℝ) * G6 t + (897919948714334146687713594597500000000000000 : ℝ) * G8 t + (59300022683665588675500000000000000000000000 : ℝ) * G10 t + (45458864161425000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 17788734 := by
  apply spherical_bound u hu Fcap5 10236466801976407907278155061560937789595002 17788734 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (321400852074306479475000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (115117800996543154417483051153672843534223101 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (142830207007848524793857894347210214814876033 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (824205623874597676479582381547018738700000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (897919948714334146687713594597500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (59300022683665588675500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (45458864161425000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (475012024667958067290000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((104593 : ℝ) / 4000000))^2 * (t^2 - ((2675033 : ℝ) / 25000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (14795324524597737442715892652070576582297 : ℝ) + (168194487185011743532497180366655294487186 : ℝ) * G2 t + (209354348881478300385056056320795746634963 : ℝ) * G4 t + (1210759671637030427458590044280802522000000 : ℝ) * G6 t + (1321652718512111695416603163033000000000000 : ℝ) * G8 t + (87457079150256907002600000000000000000000 : ℝ) * G10 t + (67185593831070000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 18162322 := by
  apply spherical_bound u hu Fcap6 14795324524597737442715892652070576582297 18162322 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (475012024667958067290000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (168194487185011743532497180366655294487186 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (209354348881478300385056056320795746634963 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1210759671637030427458590044280802522000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1321652718512111695416603163033000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (87457079150256907002600000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (67185593831070000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (3046135903971393132900000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((2628129 : ℝ) / 100000000))^2 * (t^2 - ((10737727 : ℝ) / 100000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (92729720656821103103647221506377936394375278 : ℝ) + (1065715752746703611048510880423725574756447439 : ℝ) * G2 t + (1330454620594815573440276501003675267187357387 : ℝ) * G4 t + (7711189254281053363707096931433678163200000000 : ℝ) * G6 t + (8435100928276094650403131087340000000000000000 : ℝ) * G8 t + (559424870351300611008000000000000000000000000 : ℝ) * G10 t + (430844776490700000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 18550178 := by
  apply spherical_bound u hu Fcap7 92729720656821103103647221506377936394375278 18550178 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (3046135903971393132900000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1065715752746703611048510880423725574756447439 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1330454620594815573440276501003675267187357387 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7711189254281053363707096931433678163200000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8435100928276094650403131087340000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (559424870351300611008000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (430844776490700000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (2989560213233005545922851562500000000000000000000 : ℝ) * (t^2 - ((41209 : ℝ) / 162409)) * t^2 * (t^2 - ((331669 : ℝ) / 12500000))^2 * (t^2 - ((1352959 : ℝ) / 12500000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (85832439314081062517229697482419526594838 : ℝ) + (1015451043627240562578549135658537753662919 : ℝ) * G2 t + (1277684161488006823489300198241232442356027 : ℝ) * G4 t + (7446157199156591385532881824985079100000000 : ℝ) * G6 t + (8186911311689431394079425668437500000000000 : ℝ) * G8 t + (545857351474645703390625000000000000000000 : ℝ) * G10 t + (422842723529370117187500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((203 : ℝ) / 403)) : N ≤ 19587976 := by
  apply spherical_bound u hu Fcap8 85832439314081062517229697482419526594838 19587976 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((41209 : ℝ) / 162409) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (2989560213233005545922851562500000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1015451043627240562578549135658537753662919 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1277684161488006823489300198241232442356027 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7446157199156591385532881824985079100000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8186911311689431394079425668437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (545857351474645703390625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (422842723529370117187500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (1230608444599378484640000000000000000000000000000 : ℝ) * (t^2 - ((2601 : ℝ) / 10201)) * t^2 * (t^2 - ((107313 : ℝ) / 4000000))^2 * (t^2 - ((10901521 : ℝ) / 100000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (33242193424370683292307042907447509726758 : ℝ) + (405782298085001245573884272780350325526479 : ℝ) * G2 t + (514731266627696491081805249124599034599907 : ℝ) * G4 t + (3016605781789598477390496431452894288000000 : ℝ) * G6 t + (3333529092255642478509857913952000000000000 : ℝ) * G8 t + (223416438863540323564800000000000000000000 : ℝ) * G10 t + (174056981361120000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 39 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((51 : ℝ) / 101)) : N ≤ 20735793 := by
  apply spherical_bound u hu Fcap9 33242193424370683292307042907447509726758 20735793 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((2601 : ℝ) / 10201) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (1230608444599378484640000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (405782298085001245573884272780350325526479 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (514731266627696491081805249124599034599907 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3016605781789598477390496431452894288000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3333529092255642478509857913952000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (223416438863540323564800000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (174056981361120000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap9]

end JointDZ.D39
