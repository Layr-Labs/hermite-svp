import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D38
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 38 → ℝ) : MP 38 := C (38 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 38 → ℝ) : MP 38 := -(C (-1 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (38 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 38 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (38 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 38 → ℝ) : C (38 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 38 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 38 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 38 → ℝ) : MP 38 := C (560 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 4) + C (-80 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 38 → ℝ) : MP 38 := -(C (-80 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (560 : ℝ) * t ^ 4 + (-80 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 38 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (560 : ℝ) 0 4).add (radial_term_hom u (-80 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 38 → ℝ) : C (560 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 38 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 560 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 38 → ℝ) : MP 38 := C (28336 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 6) + C (-9240 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 4) + C (630 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 38 → ℝ) : MP 38 := -(C (-9240 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 4)) + -(C (630 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (28336 : ℝ) * t ^ 6 + (-9240 : ℝ) * t ^ 4 + (630 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 38 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (28336 : ℝ) 0 6).add (radial_term_hom u (-9240 : ℝ) 1 4)).add (radial_term_hom u (630 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0)
lemma H6_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 38 → ℝ) : C (28336 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 38 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 28336 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 38 → ℝ) : MP 38 := C (1619200 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 8) + C (-906752 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 6) + C (141680 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 4) + C (-6160 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 38 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 38 → ℝ) : MP 38 := -(C (-906752 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 6)) + -(C (141680 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 4)) + -(C (-6160 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (1619200 : ℝ) * t ^ 8 + (-906752 : ℝ) * t ^ 6 + (141680 : ℝ) * t ^ 4 + (-6160 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 38 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (1619200 : ℝ) 0 8).add (radial_term_hom u (-906752 : ℝ) 1 6)).add (radial_term_hom u (141680 : ℝ) 2 4)).add (radial_term_hom u (-6160 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0)
lemma H8_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 38 → ℝ) : C (1619200 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 38 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 1619200 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 38 → ℝ) : MP 38 := C (2296320 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 10) + C (-1913600 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 8) + C (515200 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 6) + C (-51520 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 4) + C (1610 : ℝ) * (radiusSq 38 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 38 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 38 → ℝ) : MP 38 := -(C (-1913600 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 8)) + -(C (515200 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 6)) + -(C (-51520 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 4)) + -(C (1610 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 38 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (2296320 : ℝ) * t ^ 10 + (-1913600 : ℝ) * t ^ 8 + (515200 : ℝ) * t ^ 6 + (-51520 : ℝ) * t ^ 4 + (1610 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 38 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (2296320 : ℝ) 0 10).add (radial_term_hom u (-1913600 : ℝ) 1 8)).add (radial_term_hom u (515200 : ℝ) 2 6)).add (radial_term_hom u (-51520 : ℝ) 3 4)).add (radial_term_hom u (1610 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0)
lemma H10_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 38 → ℝ) : C (2296320 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 38 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 2296320 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 38 → ℝ) : MP 38 := C (162140160 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 12) + C (-184504320 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 10) + C (74131200 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 8) + C (-12812800 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 6) + C (924000 : ℝ) * (radiusSq 38 ^ 4 * linear u ^ 4) + C (-22176 : ℝ) * (radiusSq 38 ^ 5 * linear u ^ 2) + C (77 : ℝ) * (radiusSq 38 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 38 → ℝ) : MP 38 := -(C (-184504320 : ℝ) * (radiusSq 38 ^ 0 * linear u ^ 10)) + -(C (74131200 : ℝ) * (radiusSq 38 ^ 1 * linear u ^ 8)) + -(C (-12812800 : ℝ) * (radiusSq 38 ^ 2 * linear u ^ 6)) + -(C (924000 : ℝ) * (radiusSq 38 ^ 3 * linear u ^ 4)) + -(C (-22176 : ℝ) * (radiusSq 38 ^ 4 * linear u ^ 2)) + -(C (77 : ℝ) * (radiusSq 38 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (162140160 : ℝ) * t ^ 12 + (-184504320 : ℝ) * t ^ 10 + (74131200 : ℝ) * t ^ 8 + (-12812800 : ℝ) * t ^ 6 + (924000 : ℝ) * t ^ 4 + (-22176 : ℝ) * t ^ 2 + (77 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 38 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (162140160 : ℝ) 0 12).add (radial_term_hom u (-184504320 : ℝ) 1 10)).add (radial_term_hom u (74131200 : ℝ) 2 8)).add (radial_term_hom u (-12812800 : ℝ) 3 6)).add (radial_term_hom u (924000 : ℝ) 4 4)).add (radial_term_hom u (-22176 : ℝ) 5 2)).add (radial_term_hom u (77 : ℝ) 6 0)
lemma H12_lap (u : Fin 38 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 38 → ℝ) : C (162140160 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 38 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 38 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 162140160 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (122392134244380000000000000000000000000000000 : ℝ) * (t^2 - ((40401 : ℝ) / 160801)) * t^2 * (t^2 - ((126139 : ℝ) / 5000000))^2 * (t^2 - ((10513423 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (5544189865496770423820760044994561867 : ℝ) + (56259092108811138922850492650104267120 : ℝ) * G2 t + (202192371715891946290032852292859705253 : ℝ) * G4 t + (75760853870400723343271164250050000000 : ℝ) * G6 t + (11506996953097099473760077187500000000 : ℝ) * G8 t + (33363120683798518593750000000000000000 : ℝ) * G10 t + (754853913085937500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((201 : ℝ) / 401)) : N ≤ 12576947 := by
  apply spherical_bound u hu Fcap0 5544189865496770423820760044994561867 12576947 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((40401 : ℝ) / 160801) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (122392134244380000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (56259092108811138922850492650104267120 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (202192371715891946290032852292859705253 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (75760853870400723343271164250050000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11506996953097099473760077187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (33363120683798518593750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (754853913085937500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (2762987150673750000000000000000000000000000 : ℝ) * (t^2 - ((14641 : ℝ) / 58081)) * t^2 * (t^2 - ((31839 : ℝ) / 1250000))^2 * (t^2 - ((10572651 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (121218729147789518536292334238616763 : ℝ) + (1246247466025021963527422387985587280 : ℝ) * G2 t + (4499272179382421441738503245403220517 : ℝ) * G4 t + (1691735776247812286247164501612500000 : ℝ) * G6 t + (257811555603868721621544980468750000 : ℝ) * G8 t + (750157919540551005859375000000000000 : ℝ) * G10 t + (17040732849121093750000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((121 : ℝ) / 241)) : N ≤ 12947769 := by
  apply spherical_bound u hu Fcap1 121218729147789518536292334238616763 12947769 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((14641 : ℝ) / 58081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (2762987150673750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1246247466025021963527422387985587280 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4499272179382421441738503245403220517 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1691735776247812286247164501612500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (257811555603868721621544980468750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (750157919540551005859375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (17040732849121093750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (443546640585048000000000000000000000000000000000 : ℝ) * (t^2 - ((368449 : ℝ) / 1456849)) * t^2 * (t^2 - ((2571603 : ℝ) / 100000000))^2 * (t^2 - ((10640211 : ℝ) / 100000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (18831530691954858104353166886766014620643 : ℝ) + (196227025704196346775129739484312655834480 : ℝ) * G2 t + (711548806194965294213343247714636641213837 : ℝ) * G4 t + (268469215102981199867257849773418000000000 : ℝ) * G6 t + (41054614204751389369106359250000000000000 : ℝ) * G8 t + (119908291744773329875000000000000000000000 : ℝ) * G10 t + (2735575446484375000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((607 : ℝ) / 1207)) : N ≤ 13337765 := by
  apply spherical_bound u hu Fcap2 18831530691954858104353166886766014620643 13337765 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((368449 : ℝ) / 1456849) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (443546640585048000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (196227025704196346775129739484312655834480 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (711548806194965294213343247714636641213837 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (268469215102981199867257849773418000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (41054614204751389369106359250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (119908291744773329875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2735575446484375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (27905708780449500000000000000000000000000000000 : ℝ) * (t^2 - ((373321 : ℝ) / 1466521)) * t^2 * (t^2 - ((2616911 : ℝ) / 100000000))^2 * (t^2 - ((2689849 : ℝ) / 25000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (1107809055103938429147043752238815356283 : ℝ) + (11883899066756773240399959956895672128880 : ℝ) * G2 t + (43495129619980645931342184126298106772597 : ℝ) * G4 t + (16526045767879248771263050779640750000000 : ℝ) * G6 t + (2544183347733349017575206742187500000000 : ℝ) * G8 t + (7483940962698682152343750000000000000000 : ℝ) * G10 t + (172108555834960937500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((611 : ℝ) / 1211)) : N ≤ 14181808 := by
  apply spherical_bound u hu Fcap3 1107809055103938429147043752238815356283 14181808 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((373321 : ℝ) / 1466521) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (27905708780449500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (11883899066756773240399959956895672128880 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (43495129619980645931342184126298106772597 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16526045767879248771263050779640750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2544183347733349017575206742187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7483940962698682152343750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (172108555834960937500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (262833791220000000000000000000000000000000 : ℝ) * (t^2 - ((1681 : ℝ) / 6561)) * t^2 * (t^2 - ((663609 : ℝ) / 25000000))^2 * (t^2 - ((2175821 : ℝ) / 20000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (9728622137568140494195832082376137 : ℝ) + (107736756871335026721555452862279120 : ℝ) * G2 t + (398116898998545444572726668529902983 : ℝ) * G4 t + (152331598954720857837891847050000000 : ℝ) * G6 t + (23608839033720328916974062500000000 : ℝ) * G8 t + (69939902333635468750000000000000000 : ℝ) * G10 t + (1621028320312500000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 38 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((41 : ℝ) / 81)) : N ≤ 15124153 := by
  apply spherical_bound u hu Fcap4 9728622137568140494195832082376137 15124153 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1681 : ℝ) / 6561) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (262833791220000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (107736756871335026721555452862279120 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (398116898998545444572726668529902983 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (152331598954720857837891847050000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (23608839033720328916974062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (69939902333635468750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1621028320312500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

end JointDZ.D38
