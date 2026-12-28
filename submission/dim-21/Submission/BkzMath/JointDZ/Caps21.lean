import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open MvPolynomial
namespace JointDZ.D21
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def H2 (u : Fin 21 → ℝ) : MP 21 := C (21 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 21 → ℝ) : MP 21 := -(C (-1 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (21 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 21 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (21 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 21 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 21 → ℝ) : C (21 : ℝ) * linear u ^ 2 = H2 u + radiusSq 21 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 21 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 21 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 21 → ℝ) : MP 21 := C (575 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 4) + C (-138 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 21 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 21 → ℝ) : MP 21 := -(C (-138 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (575 : ℝ) * t ^ 4 + (-138 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 21 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (575 : ℝ) 0 4).add (radial_term_hom u (-138 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 21 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 21 → ℝ) : C (575 : ℝ) * linear u ^ 4 = H4 u + radiusSq 21 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 21 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 575 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 21 → ℝ) : MP 21 := C (1305 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 6) + C (-675 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 4) + C (75 : ℝ) * (radiusSq 21 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 21 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 21 → ℝ) : MP 21 := -(C (-675 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 4)) + -(C (75 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 21 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (1305 : ℝ) * t ^ 6 + (-675 : ℝ) * t ^ 4 + (75 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 21 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (1305 : ℝ) 0 6).add (radial_term_hom u (-675 : ℝ) 1 4)).add (radial_term_hom u (75 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 21 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 21 → ℝ) : C (1305 : ℝ) * linear u ^ 6 = H6 u + radiusSq 21 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 21 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 1305 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 21 → ℝ) : MP 21 := C (267003 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 8) + C (-226548 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 6) + C (54810 : ℝ) * (radiusSq 21 ^ 2 * linear u ^ 4) + C (-3780 : ℝ) * (radiusSq 21 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 21 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 21 → ℝ) : MP 21 := -(C (-226548 : ℝ) * (radiusSq 21 ^ 0 * linear u ^ 6)) + -(C (54810 : ℝ) * (radiusSq 21 ^ 1 * linear u ^ 4)) + -(C (-3780 : ℝ) * (radiusSq 21 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 21 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (267003 : ℝ) * t ^ 8 + (-226548 : ℝ) * t ^ 6 + (54810 : ℝ) * t ^ 4 + (-3780 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 21 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (267003 : ℝ) 0 8).add (radial_term_hom u (-226548 : ℝ) 1 6)).add (radial_term_hom u (54810 : ℝ) 2 4)).add (radial_term_hom u (-3780 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0)
lemma H8_lap (u : Fin 21 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 21 → ℝ) : C (267003 : ℝ) * linear u ^ 8 = H8 u + radiusSq 21 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 21 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 267003 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def Fcap0 (t : ℝ) : ℝ := (672216872881207500000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((598893 : ℝ) / 10000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (18919806917622489800025500 : ℝ) + (126331352718173677285756787 : ℝ) * G2 t + (88592326174279769861910429 : ℝ) * G4 t + (246482759309788122100000000 : ℝ) * G6 t + (2517637902500000000000000 : ℝ) * G8 t := by
  unfold Fcap0 G2 G4 G6 G8
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 23545 := by
  apply spherical_bound u hu Fcap0 18919806917622489800025500 23545 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (672216872881207500000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (126331352718173677285756787 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (88592326174279769861910429 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (246482759309788122100000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2517637902500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap0]

theorem rawCap0 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2501 : ℝ) / 2500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23545 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2501 : ℝ) / 2500)) (by norm_num) (by norm_num) u hn hs
  apply cap0 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap1 (t : ℝ) : ℝ := (24017345678065781250000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((149783 : ℝ) / 2500000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (674337624792533665353500 : ℝ) + (4508499311859593534698709 : ℝ) * G2 t + (3163204159381454431448403 : ℝ) * G4 t + (8803756610608553425000000 : ℝ) * G6 t + (89951594843750000000000 : ℝ) * G8 t := by
  unfold Fcap1 G2 G4 G6 G8
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 23598 := by
  apply spherical_bound u hu Fcap1 674337624792533665353500 23598 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (24017345678065781250000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4508499311859593534698709 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3163204159381454431448403 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8803756610608553425000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (89951594843750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap1]

theorem rawCap1 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5003 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23598 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5003 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  apply cap1 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap2 (t : ℝ) : ℝ := (56062878235402500000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((600597 : ℝ) / 10000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (1569849236071033967614125 : ℝ) + (10507339117395527034704714 : ℝ) * G2 t + (7373979071202134455696863 : ℝ) * G4 t + (20533431194781910300000000 : ℝ) * G6 t + (209970967500000000000000 : ℝ) * G8 t := by
  unfold Fcap2 G2 G4 G6 G8
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 23651 := by
  apply spherical_bound u hu Fcap2 1569849236071033967614125 23651 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (56062878235402500000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10507339117395527034704714 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (7373979071202134455696863 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (20533431194781910300000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (209970967500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap2]

theorem rawCap2 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1251 : ℝ) / 1250))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23651 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1251 : ℝ) / 1250)) (by norm_num) (by norm_num) u hn hs
  apply cap2 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap3 (t : ℝ) : ℝ := (6011539461659531250000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((150269 : ℝ) / 2500000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (167513361933954371571500 : ℝ) + (1124119599249218199566741 : ℝ) * G2 t + (789664439276932034331747 : ℝ) * G4 t + (2200407743796782275000000 : ℝ) * G6 t + (22514876093750000000000 : ℝ) * G8 t := by
  unfold Fcap3 G2 G4 G6 G8
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 23758 := by
  apply spherical_bound u hu Fcap3 167513361933954371571500 23758 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (6011539461659531250000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1124119599249218199566741 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (789664439276932034331747 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2200407743796782275000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (22514876093750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap3]

theorem rawCap3 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2503 : ℝ) / 2500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23758 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((2503 : ℝ) / 2500)) (by norm_num) (by norm_num) u hn hs
  apply cap3 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap4 (t : ℝ) : ℝ := (56130120062326406250000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((150329 : ℝ) / 2500000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (1560261159153553856323500 : ℝ) + (10483999997747298773294489 : ℝ) * G2 t + (7368308417115089797323663 : ℝ) * G4 t + (20538984647907774475000000 : ℝ) * G6 t + (210222806718750000000000 : ℝ) * G8 t := by
  unfold Fcap4 G2 G4 G6 G8
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 23812 := by
  apply spherical_bound u hu Fcap4 1560261159153553856323500 23812 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (56130120062326406250000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10483999997747298773294489 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (7368308417115089797323663 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (20538984647907774475000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (210222806718750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap4]

theorem rawCap4 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5007 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23812 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5007 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  apply cap4 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap5 (t : ℝ) : ℝ := (6738305155243200000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((120311 : ℝ) / 2000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (186847662598414921948625 : ℝ) + (1257146273009993495242817 : ℝ) * G2 t + (883970157240139311098064 : ℝ) * G4 t + (2464900365308839360000000 : ℝ) * G6 t + (25236814400000000000000 : ℝ) * G8 t := by
  unfold Fcap5 G2 G4 G6 G8
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 23866 := by
  apply spherical_bound u hu Fcap5 186847662598414921948625 23866 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (6738305155243200000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1257146273009993495242817 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (883970157240139311098064 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2464900365308839360000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (25236814400000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap5]

theorem rawCap5 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((626 : ℝ) / 625))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23866 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((626 : ℝ) / 625)) (by norm_num) (by norm_num) u hn hs
  apply cap5 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap6 (t : ℝ) : ℝ := (10532806938048076171875000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((37689 : ℝ) / 625000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (291273603255243038424500 : ℝ) + (1961954791533737338210763 : ℝ) * G2 t + (1379919904956465335345421 : ℝ) * G4 t + (3849768042557698581250000 : ℝ) * G6 t + (39448271884765625000000 : ℝ) * G8 t := by
  unfold Fcap6 G2 G4 G6 G8
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 23920 := by
  apply spherical_bound u hu Fcap6 291273603255243038424500 23920 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (10532806938048076171875000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1961954791533737338210763 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1379919904956465335345421 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3849768042557698581250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (39448271884765625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap6]

theorem rawCap6 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5009 : ℝ) / 5000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23920 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((5009 : ℝ) / 5000)) (by norm_num) (by norm_num) u hn hs
  apply cap6 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap7 (t : ℝ) : ℝ := (548802755761871337890625 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((4713 : ℝ) / 78125))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (15139283510395176000 : ℝ) + (102109178808492842624 : ℝ) * G2 t + (71852309088092972208 : ℝ) * G4 t + (200526659804316015625 : ℝ) * G6 t + (2055417938232421875 : ℝ) * G8 t := by
  unfold Fcap7 G2 G4 G6 G8
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 21 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 23975 := by
  apply spherical_bound u hu Fcap7 15139283510395176000 23975 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (548802755761871337890625 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (102109178808492842624 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (71852309088092972208 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (200526659804316015625 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2055417938232421875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap7]

theorem rawCap7 (N : Nat) (u : Fin N → Fin 21 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 23975 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  apply cap7 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

end JointDZ.D21
