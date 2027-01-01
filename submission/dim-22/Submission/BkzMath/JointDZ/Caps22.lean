import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open MvPolynomial
namespace JointDZ.D22
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def H2 (u : Fin 22 → ℝ) : MP 22 := C (22 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 22 → ℝ) : MP 22 := -(C (-1 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (22 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 22 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (22 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 22 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 22 → ℝ) : C (22 : ℝ) * linear u ^ 2 = H2 u + radiusSq 22 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 22 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 22 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 22 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 22 → ℝ) : MP 22 := C (208 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 4) + C (-48 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 22 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 22 → ℝ) : MP 22 := -(C (-48 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (208 : ℝ) * t ^ 4 + (-48 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 22 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (208 : ℝ) 0 4).add (radial_term_hom u (-48 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 22 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 22 → ℝ) : C (208 : ℝ) * linear u ^ 4 = H4 u + radiusSq 22 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 22 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 22 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 208 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 22 → ℝ) : MP 22 := C (1456 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 6) + C (-728 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 4) + C (78 : ℝ) * (radiusSq 22 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 22 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 22 → ℝ) : MP 22 := -(C (-728 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 4)) + -(C (78 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 22 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (1456 : ℝ) * t ^ 6 + (-728 : ℝ) * t ^ 4 + (78 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 22 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (1456 : ℝ) 0 6).add (radial_term_hom u (-728 : ℝ) 1 4)).add (radial_term_hom u (78 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 22 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 22 → ℝ) : C (1456 : ℝ) * linear u ^ 6 = H6 u + radiusSq 22 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 22 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 22 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 1456 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 22 → ℝ) : MP 22 := C (8704 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 8) + C (-7168 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 6) + C (1680 : ℝ) * (radiusSq 22 ^ 2 * linear u ^ 4) + C (-112 : ℝ) * (radiusSq 22 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 22 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 22 → ℝ) : MP 22 := -(C (-7168 : ℝ) * (radiusSq 22 ^ 0 * linear u ^ 6)) + -(C (1680 : ℝ) * (radiusSq 22 ^ 1 * linear u ^ 4)) + -(C (-112 : ℝ) * (radiusSq 22 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 22 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (8704 : ℝ) * t ^ 8 + (-7168 : ℝ) * t ^ 6 + (1680 : ℝ) * t ^ 4 + (-112 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 22 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (8704 : ℝ) 0 8).add (radial_term_hom u (-7168 : ℝ) 1 6)).add (radial_term_hom u (1680 : ℝ) 2 4)).add (radial_term_hom u (-112 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 22 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 22 → ℝ) : C (8704 : ℝ) * linear u ^ 8 = H8 u + radiusSq 22 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 22 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 22 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 8704 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def Fcap0 (t : ℝ) : ℝ := (69436166800000000000000 : ℝ) * (t^2 - ((2601 : ℝ) / 10201)) * t^2 * (t^2 - ((315857 : ℝ) / 5000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (1109155744247669979 : ℝ) + (9461509423685411920 : ℝ) * G2 t + (21463780827597741941 : ℝ) * G4 t + (21088927929410000000 : ℝ) * G6 t + (7977500781250000000 : ℝ) * G8 t := by
  unfold Fcap0 G2 G4 G6 G8
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 22 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((51 : ℝ) / 101)) : N ≤ 40935 := by
  apply spherical_bound u hu Fcap0 1109155744247669979 40935 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((2601 : ℝ) / 10201) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (69436166800000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (9461509423685411920 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (21463780827597741941 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (21088927929410000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7977500781250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [Fcap0]

theorem rawCap0 (N : Nat) (u : Fin N → Fin 22 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 40935 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (S := ((101 : ℝ) / 100)) (by norm_num) (by norm_num) u hn hs
  apply cap0 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

end JointDZ.D22
