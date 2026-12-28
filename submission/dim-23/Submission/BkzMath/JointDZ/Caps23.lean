import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open MvPolynomial
namespace JointDZ.D23
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def H2 (u : Fin 23 → ℝ) : MP 23 := C (23 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 23 → ℝ) : MP 23 := -(C (-1 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (23 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 23 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (23 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 23 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 23 → ℝ) : C (23 : ℝ) * linear u ^ 2 = H2 u + radiusSq 23 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 23 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 23 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 23 → ℝ) : MP 23 := C (225 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 4) + C (-50 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 23 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 23 → ℝ) : MP 23 := -(C (-50 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (225 : ℝ) * t ^ 4 + (-50 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 23 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (225 : ℝ) 0 4).add (radial_term_hom u (-50 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 23 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 23 → ℝ) : C (225 : ℝ) * linear u ^ 4 = H4 u + radiusSq 23 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 23 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 225 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 23 → ℝ) : MP 23 := C (8091 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 6) + C (-3915 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 4) + C (405 : ℝ) * (radiusSq 23 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 23 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 23 → ℝ) : MP 23 := -(C (-3915 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 4)) + -(C (405 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 23 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (8091 : ℝ) * t ^ 6 + (-3915 : ℝ) * t ^ 4 + (405 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 23 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (8091 : ℝ) 0 6).add (radial_term_hom u (-3915 : ℝ) 1 4)).add (radial_term_hom u (405 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 23 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 23 → ℝ) : C (8091 : ℝ) * linear u ^ 6 = H6 u + radiusSq 23 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 23 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 8091 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 23 → ℝ) : MP 23 := C (49445 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 8) + C (-39556 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 6) + C (8990 : ℝ) * (radiusSq 23 ^ 2 * linear u ^ 4) + C (-580 : ℝ) * (radiusSq 23 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 23 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 23 → ℝ) : MP 23 := -(C (-39556 : ℝ) * (radiusSq 23 ^ 0 * linear u ^ 6)) + -(C (8990 : ℝ) * (radiusSq 23 ^ 1 * linear u ^ 4)) + -(C (-580 : ℝ) * (radiusSq 23 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 23 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (49445 : ℝ) * t ^ 8 + (-39556 : ℝ) * t ^ 6 + (8990 : ℝ) * t ^ 4 + (-580 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 23 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (49445 : ℝ) 0 8).add (radial_term_hom u (-39556 : ℝ) 1 6)).add (radial_term_hom u (8990 : ℝ) 2 4)).add (radial_term_hom u (-580 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0)
lemma H8_lap (u : Fin 23 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 23 → ℝ) : C (49445 : ℝ) * linear u ^ 8 = H8 u + radiusSq 23 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 23 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 49445 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def Fcap0 (t : ℝ) : ℝ := (80282003128593750000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((156091 : ℝ) / 2500000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (913671422172694013818 : ℝ) + (8915727256129044083425 : ℝ) * G2 t + (20925555043941975069607 : ℝ) * G4 t + (4208362560747125000000 : ℝ) * G6 t + (1623662718750000000000 : ℝ) * G8 t := by
  unfold Fcap0 G2 G4 G6 G8
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 57852 := by
  apply spherical_bound u hu Fcap0 913671422172694013818 57852 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (80282003128593750000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8915727256129044083425 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (20925555043941975069607 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4208362560747125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1623662718750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap0]

theorem rawCap0 (N : Nat) (u : Fin N → Fin 23 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 57852 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  apply cap0 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap1 (t : ℝ) : ℝ := (26867603338125000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((314051 : ℝ) / 5000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (292587610654153170301 : ℝ) + (2941715184319737125850 : ℝ) * G2 t + (6945208472039333955549 : ℝ) * G4 t + (1402599804674750000000 : ℝ) * G6 t + (543383625000000000000 : ℝ) * G8 t := by
  unfold Fcap1 G2 G4 G6 G8
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 60330 := by
  apply spherical_bound u hu Fcap1 292587610654153170301 60330 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (26867603338125000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2941715184319737125850 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6945208472039333955549 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1402599804674750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (543383625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap1]

theorem rawCap1 (N : Nat) (u : Fin N → Fin 23 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((251 : ℝ) / 250))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 60330 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((251 : ℝ) / 250)) (by norm_num) (by norm_num) u hn hs
  apply cap1 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap2 (t : ℝ) : ℝ := (51688610139375000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((314671 : ℝ) / 5000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (550338127846278834898 : ℝ) + (5620056117172392606425 : ℝ) * G2 t + (13310811943122363771527 : ℝ) * G4 t + (2693594665759250000000 : ℝ) * G6 t + (1045375875000000000000 : ℝ) * G8 t := by
  unfold Fcap2 G2 G4 G6 G8
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 23 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 61649 := by
  apply spherical_bound u hu Fcap2 550338127846278834898 61649 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (51688610139375000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5620056117172392606425 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (13310811943122363771527 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2693594665759250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1045375875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap2]

theorem rawCap2 (N : Nat) (u : Fin N → Fin 23 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((201 : ℝ) / 200))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 61649 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((201 : ℝ) / 200)) (by norm_num) (by norm_num) u hn hs
  apply cap2 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

end JointDZ.D23
