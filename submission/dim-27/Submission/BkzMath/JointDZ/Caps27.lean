import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D27
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 27 → ℝ) : MP 27 := C (27 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 27 → ℝ) : MP 27 := -(C (-1 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (27 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 27 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (27 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 27 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 27 → ℝ) : C (27 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 27 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 27 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 27 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 27 → ℝ) : MP 27 := C (899 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 4) + C (-174 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 27 → ℝ) : MP 27 := -(C (-174 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (899 : ℝ) * t ^ 4 + (-174 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 27 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (899 : ℝ) 0 4).add (radial_term_hom u (-174 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 27 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 27 → ℝ) : C (899 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 27 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 27 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 899 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 27 → ℝ) : MP 27 := C (2387 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 6) + C (-1023 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 4) + C (93 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 27 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 27 → ℝ) : MP 27 := -(C (-1023 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 4)) + -(C (93 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (2387 : ℝ) * t ^ 6 + (-1023 : ℝ) * t ^ 4 + (93 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 27 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (2387 : ℝ) 0 6).add (radial_term_hom u (-1023 : ℝ) 1 4)).add (radial_term_hom u (93 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 27 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 27 → ℝ) : C (2387 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 27 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 27 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 2387 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 27 → ℝ) : MP 27 := C (15873 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 8) + C (-11396 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 6) + C (2310 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 4) + C (-132 : ℝ) * (radiusSq 27 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 27 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 27 → ℝ) : MP 27 := -(C (-11396 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 6)) + -(C (2310 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 4)) + -(C (-132 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 27 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (15873 : ℝ) * t ^ 8 + (-11396 : ℝ) * t ^ 6 + (2310 : ℝ) * t ^ 4 + (-132 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 27 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (15873 : ℝ) 0 8).add (radial_term_hom u (-11396 : ℝ) 1 6)).add (radial_term_hom u (2310 : ℝ) 2 4)).add (radial_term_hom u (-132 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0)
lemma H8_lap (u : Fin 27 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 27 → ℝ) : C (15873 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 27 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 27 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 15873 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 27 → ℝ) : MP 27 := C (848003 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 10) + C (-887445 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 8) + C (303030 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 6) + C (-38850 : ℝ) * (radiusSq 27 ^ 3 * linear u ^ 4) + C (1575 : ℝ) * (radiusSq 27 ^ 4 * linear u ^ 2) + C (-9 : ℝ) * (radiusSq 27 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 27 → ℝ) : MP 27 := -(C (-887445 : ℝ) * (radiusSq 27 ^ 0 * linear u ^ 8)) + -(C (303030 : ℝ) * (radiusSq 27 ^ 1 * linear u ^ 6)) + -(C (-38850 : ℝ) * (radiusSq 27 ^ 2 * linear u ^ 4)) + -(C (1575 : ℝ) * (radiusSq 27 ^ 3 * linear u ^ 2)) + -(C (-9 : ℝ) * (radiusSq 27 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (848003 : ℝ) * t ^ 10 + (-887445 : ℝ) * t ^ 8 + (303030 : ℝ) * t ^ 6 + (-38850 : ℝ) * t ^ 4 + (1575 : ℝ) * t ^ 2 + (-9 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 27 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (848003 : ℝ) 0 10).add (radial_term_hom u (-887445 : ℝ) 1 8)).add (radial_term_hom u (303030 : ℝ) 2 6)).add (radial_term_hom u (-38850 : ℝ) 3 4)).add (radial_term_hom u (1575 : ℝ) 4 2)).add (radial_term_hom u (-9 : ℝ) 5 0)
lemma H10_lap (u : Fin 27 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 27 → ℝ) : C (848003 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 27 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 27 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 848003 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (39702671770713526575000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((762779 : ℝ) / 100000000))^2 * (t^2 - ((3967683 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (98946664689994429950291375448318709144561894 : ℝ) + (693175031609103681662507007345458637460860581 : ℝ) * G2 t + (603796154720391596579174222863976419500000000 : ℝ) * G4 t + (2355345683617872311511310913242500000000000000 : ℝ) * G6 t + (1555912958806691986252500000000000000000000000 : ℝ) * G8 t + (46819022775525000000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap0 G2 G4 G6 G8 G10
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 251030 := by
  apply spherical_bound u hu Fcap0 98946664689994429950291375448318709144561894 251030 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (39702671770713526575000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (693175031609103681662507007345458637460860581 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (603796154720391596579174222863976419500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2355345683617872311511310913242500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1555912958806691986252500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (46819022775525000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (887991906509437640625000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((193271 : ℝ) / 25000000))^2 * (t^2 - ((398973 : ℝ) / 5000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (2186763532914720230505994366160747963762 : ℝ) + (15373511642576615964248985836435109670163 : ℝ) * G2 t + (13416398744564784288236176877767920000000 : ℝ) * G4 t + (52433686129770836693896117050000000000000 : ℝ) * G6 t + (34710830368333431390000000000000000000000 : ℝ) * G8 t + (1047156562546875000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap1 G2 G4 G6 G8 G10
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 253582 := by
  apply spherical_bound u hu Fcap1 2186763532914720230505994366160747963762 253582 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (887991906509437640625000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (15373511642576615964248985836435109670163 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (13416398744564784288236176877767920000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (52433686129770836693896117050000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (34710830368333431390000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1047156562546875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (39861482299302839175000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((783473 : ℝ) / 100000000))^2 * (t^2 - ((4011851 : ℝ) / 50000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (96990650520316234061273343516725190734550166 : ℝ) + (684306509401775690532774351424721441732103109 : ℝ) * G2 t + (598312905333069500668343316872161417500000000 : ℝ) * G4 t + (2342682164777645638024890755242500000000000000 : ℝ) * G6 t + (1554154262817327461587500000000000000000000000 : ℝ) * G8 t + (47006298679725000000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap2 G2 G4 G6 G8 G10
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 256175 := by
  apply spherical_bound u hu Fcap2 96990650520316234061273343516725190734550166 256175 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (39861482299302839175000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (684306509401775690532774351424721441732103109 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (598312905333069500668343316872161417500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2342682164777645638024890755242500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1554154262817327461587500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (47006298679725000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (24963129021096015750000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * (t^2 - ((395483 : ℝ) / 50000000))^2 * (t^2 - ((806809 : ℝ) / 10000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (60014577515250351436270532316270468866329 : ℝ) + (424986532677994721629825090292849251528021 : ℝ) * G2 t + (372284976559417594339362996165608160000000 : ℝ) * G4 t + (1460375701171247467827749064600000000000000 : ℝ) * G6 t + (970868831882551726320000000000000000000000 : ℝ) * G8 t + (29437548005250000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap3 G2 G4 G6 G8 G10
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 258811 := by
  apply spherical_bound u hu Fcap3 60014577515250351436270532316270468866329 258811 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (24963129021096015750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (424986532677994721629825090292849251528021 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (372284976559417594339362996165608160000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1460375701171247467827749064600000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (970868831882551726320000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (29437548005250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (1600824392599006575000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * (t^2 - ((801501 : ℝ) / 100000000))^2 * (t^2 - ((4056313 : ℝ) / 50000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (3802136193383190912304541683970267289736214 : ℝ) + (27023269390970920006411716036141022718341661 : ℝ) * G2 t + (23716573681729172230996467228054771300000000 : ℝ) * G4 t + (93207823286335250200243803922500000000000000 : ℝ) * G6 t + (62098163425882565131500000000000000000000000 : ℝ) * G8 t + (1887757935525000000000000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap4 G2 G4 G6 G8 G10
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 27 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 261489 := by
  apply spherical_bound u hu Fcap4 3802136193383190912304541683970267289736214 261489 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (1600824392599006575000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (27023269390970920006411716036141022718341661 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (23716573681729172230996467228054771300000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (93207823286335250200243803922500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (62098163425882565131500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1887757935525000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap4]

end JointDZ.D27
