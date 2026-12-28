import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D25
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 25 → ℝ) : MP 25 := C (25 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 25 → ℝ) : MP 25 := -(C (-1 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (25 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 25 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (25 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 25 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 25 → ℝ) : C (25 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 25 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 25 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 25 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 25 → ℝ) : MP 25 := C (261 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 4) + C (-54 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 25 → ℝ) : MP 25 := -(C (-54 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (261 : ℝ) * t ^ 4 + (-54 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 25 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (261 : ℝ) 0 4).add (radial_term_hom u (-54 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 25 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 25 → ℝ) : C (261 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 25 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 25 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 261 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 25 → ℝ) : MP 25 := C (9889 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 6) + C (-4495 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 4) + C (435 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 25 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 25 → ℝ) : MP 25 := -(C (-4495 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 4)) + -(C (435 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (9889 : ℝ) * t ^ 6 + (-4495 : ℝ) * t ^ 4 + (435 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 25 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (9889 : ℝ) 0 6).add (radial_term_hom u (-4495 : ℝ) 1 4)).add (radial_term_hom u (435 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 25 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 25 → ℝ) : C (9889 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 25 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 25 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 9889 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 25 → ℝ) : MP 25 := C (12617 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 8) + C (-9548 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 6) + C (2046 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 4) + C (-124 : ℝ) * (radiusSq 25 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 25 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 25 → ℝ) : MP 25 := -(C (-9548 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 6)) + -(C (2046 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 4)) + -(C (-124 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 25 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (12617 : ℝ) * t ^ 8 + (-9548 : ℝ) * t ^ 6 + (2046 : ℝ) * t ^ 4 + (-124 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 25 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (12617 : ℝ) 0 8).add (radial_term_hom u (-9548 : ℝ) 1 6)).add (radial_term_hom u (2046 : ℝ) 2 4)).add (radial_term_hom u (-124 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 25 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 25 → ℝ) : C (12617 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 25 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 25 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 12617 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 25 → ℝ) : MP 25 := C (216931 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 10) + C (-238095 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 8) + C (85470 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 6) + C (-11550 : ℝ) * (radiusSq 25 ^ 3 * linear u ^ 4) + C (495 : ℝ) * (radiusSq 25 ^ 4 * linear u ^ 2) + C (-3 : ℝ) * (radiusSq 25 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 25 → ℝ) : MP 25 := -(C (-238095 : ℝ) * (radiusSq 25 ^ 0 * linear u ^ 8)) + -(C (85470 : ℝ) * (radiusSq 25 ^ 1 * linear u ^ 6)) + -(C (-11550 : ℝ) * (radiusSq 25 ^ 2 * linear u ^ 4)) + -(C (495 : ℝ) * (radiusSq 25 ^ 3 * linear u ^ 2)) + -(C (-3 : ℝ) * (radiusSq 25 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (216931 : ℝ) * t ^ 10 + (-238095 : ℝ) * t ^ 8 + (85470 : ℝ) * t ^ 6 + (-11550 : ℝ) * t ^ 4 + (495 : ℝ) * t ^ 2 + (-3 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 25 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (216931 : ℝ) 0 10).add (radial_term_hom u (-238095 : ℝ) 1 8)).add (radial_term_hom u (85470 : ℝ) 2 6)).add (radial_term_hom u (-11550 : ℝ) 3 4)).add (radial_term_hom u (495 : ℝ) 4 2)).add (radial_term_hom u (-3 : ℝ) 5 0)
lemma H10_lap (u : Fin 25 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 25 → ℝ) : C (216931 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 25 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 25 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 216931 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (9394769517258125000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((407219 : ℝ) / 100000000))^2 * (t^2 - ((3493971 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (44783463235124228042888961010730716141888 : ℝ) + (284107705983011370994718243562191773247213 : ℝ) * G2 t + (694848848593890265590024960294657500000000 : ℝ) * G4 t + (169278738190712366789768062500000000000000 : ℝ) * G6 t + (520601436066194637500000000000000000000000 : ℝ) * G8 t + (43307639375000000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap0 G2 G4 G6 G8 G10
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 134920 := by
  apply spherical_bound u hu Fcap0 44783463235124228042888961010730716141888 134920 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (9394769517258125000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (284107705983011370994718243562191773247213 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (694848848593890265590024960294657500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (169278738190712366789768062500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (520601436066194637500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (43307639375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (22945527299985468750000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((213729 : ℝ) / 50000000))^2 * (t^2 - ((3518633 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (108248642913015840439817695986532409306968 : ℝ) + (688103672775482949651548873005735658033043 : ℝ) * G2 t + (1685684724248658837508374696686105000000000 : ℝ) * G4 t + (411419044159471214923822125000000000000000 : ℝ) * G6 t + (1268064544330248112500000000000000000000000 : ℝ) * G8 t + (105773390156250000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap1 G2 G4 G6 G8 G10
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 25 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 136037 := by
  apply spherical_bound u hu Fcap1 108248642913015840439817695986532409306968 136037 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (22945527299985468750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (688103672775482949651548873005735658033043 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1685684724248658837508374696686105000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (411419044159471214923822125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1268064544330248112500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (105773390156250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap1]

end JointDZ.D25
