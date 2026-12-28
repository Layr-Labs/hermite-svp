import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open MvPolynomial
namespace JointDZ.D20
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def H2 (u : Fin 20 → ℝ) : MP 20 := C (20 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 20 → ℝ) : MP 20 := -(C (-1 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (20 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 20 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (20 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 20 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 20 → ℝ) : C (20 : ℝ) * linear u ^ 2 = H2 u + radiusSq 20 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 20 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 20 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 20 → ℝ) : MP 20 := C (176 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 4) + C (-44 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 20 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 20 → ℝ) : MP 20 := -(C (-44 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (176 : ℝ) * t ^ 4 + (-44 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 20 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (176 : ℝ) 0 4).add (radial_term_hom u (-44 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 20 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 20 → ℝ) : C (176 : ℝ) * linear u ^ 4 = H4 u + radiusSq 20 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 20 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 176 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 20 → ℝ) : MP 20 := C (5824 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 6) + C (-3120 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 4) + C (360 : ℝ) * (radiusSq 20 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 20 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 20 → ℝ) : MP 20 := -(C (-3120 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 4)) + -(C (360 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 20 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (5824 : ℝ) * t ^ 6 + (-3120 : ℝ) * t ^ 4 + (360 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 20 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (5824 : ℝ) 0 6).add (radial_term_hom u (-3120 : ℝ) 1 4)).add (radial_term_hom u (360 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 20 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 20 → ℝ) : C (5824 : ℝ) * linear u ^ 6 = H6 u + radiusSq 20 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 20 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 5824 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 20 → ℝ) : MP 20 := C (6656 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 8) + C (-5824 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 6) + C (1456 : ℝ) * (radiusSq 20 ^ 2 * linear u ^ 4) + C (-104 : ℝ) * (radiusSq 20 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 20 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 20 → ℝ) : MP 20 := -(C (-5824 : ℝ) * (radiusSq 20 ^ 0 * linear u ^ 6)) + -(C (1456 : ℝ) * (radiusSq 20 ^ 1 * linear u ^ 4)) + -(C (-104 : ℝ) * (radiusSq 20 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 20 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (6656 : ℝ) * t ^ 8 + (-5824 : ℝ) * t ^ 6 + (1456 : ℝ) * t ^ 4 + (-104 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 20 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (6656 : ℝ) 0 8).add (radial_term_hom u (-5824 : ℝ) 1 6)).add (radial_term_hom u (1456 : ℝ) 2 4)).add (radial_term_hom u (-104 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 20 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 20 → ℝ) : C (6656 : ℝ) * linear u ^ 8 = H8 u + radiusSq 20 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 20 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 6656 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def Fcap0 (t : ℝ) : ℝ := (8024024008000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((580161 : ℝ) / 10000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (327037291330082333182 : ℝ) + (1954129150547913037237 : ℝ) * G2 t + (3924272181246455704055 : ℝ) * G4 t + (700542555030725000000 : ℝ) * G6 t + (1205532453125000000000 : ℝ) * G8 t := by
  unfold Fcap0 G2 G4 G6 G8
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 16318 := by
  apply spherical_bound u hu Fcap0 327037291330082333182 16318 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (8024024008000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1954129150547913037237 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3924272181246455704055 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (700542555030725000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1205532453125000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap0]

theorem rawCap0 (N : Nat) (u : Fin N → Fin 20 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 16318 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1001 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  apply cap0 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap1 (t : ℝ) : ℝ := (502504002000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((291263 : ℝ) / 5000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (20270530579098271598 : ℝ) + (121682273947005418493 : ℝ) * G2 t + (244853081062094646895 : ℝ) * G4 t + (43787546445087500000 : ℝ) * G6 t + (75496394531250000000 : ℝ) * G8 t := by
  unfold Fcap1 G2 G4 G6 G8
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 16468 := by
  apply spherical_bound u hu Fcap1 20270530579098271598 16468 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (502504002000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (121682273947005418493 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (244853081062094646895 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (43787546445087500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (75496394531250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap1]

theorem rawCap1 (N : Nat) (u : Fin N → Fin 20 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 16468 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((501 : ℝ) / 500)) (by norm_num) (by norm_num) u hn hs
  apply cap1 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap2 (t : ℝ) : ℝ := (2247801359375000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((9139 : ℝ) / 156250))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (89737572749478172 : ℝ) + (541212361975467952 : ℝ) * G2 t + (1091239523436927280 : ℝ) * G4 t + (195495054996484375 : ℝ) * G6 t + (337710540771484375 : ℝ) * G8 t := by
  unfold Fcap2 G2 G4 G6 G8
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 16620 := by
  apply spherical_bound u hu Fcap2 89737572749478172 16620 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (2247801359375000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (541212361975467952 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1091239523436927280 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (195495054996484375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (337710540771484375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap2]

theorem rawCap2 (N : Nat) (u : Fin N → Fin 20 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1003 : ℝ) / 1000))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 16620 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((1003 : ℝ) / 1000)) (by norm_num) (by norm_num) u hn hs
  apply cap2 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap3 (t : ℝ) : ℝ := (45864728000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((587271 : ℝ) / 10000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (1811989685075638502 : ℝ) + (10980088035383343107 : ℝ) * G2 t + (22183703316432704605 : ℝ) * G4 t + (3981267868225000000 : ℝ) * G6 t + (6890734375000000000 : ℝ) * G8 t := by
  unfold Fcap3 G2 G4 G6 G8
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 20 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 16775 := by
  apply spherical_bound u hu Fcap3 1811989685075638502 16775 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (45864728000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10980088035383343107 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (22183703316432704605 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3981267868225000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6890734375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap3]

theorem rawCap3 (N : Nat) (u : Fin N → Fin 20 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((251 : ℝ) / 250))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 16775 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((251 : ℝ) / 250)) (by norm_num) (by norm_num) u hn hs
  apply cap3 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

end JointDZ.D20
