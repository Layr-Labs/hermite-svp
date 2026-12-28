import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D36
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 36 → ℝ) : MP 36 := C (36 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 36 → ℝ) : MP 36 := -(C (-1 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (36 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 36 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (36 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 36 → ℝ) : C (36 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 36 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 36 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 36 → ℝ) : MP 36 := C (1520 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 4) + C (-228 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 36 → ℝ) : MP 36 := -(C (-228 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1520 : ℝ) * t ^ 4 + (-228 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 36 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (1520 : ℝ) 0 4).add (radial_term_hom u (-228 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0)
lemma H4_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 36 → ℝ) : C (1520 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 36 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1520 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 36 → ℝ) : MP 36 := C (4928 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 6) + C (-1680 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 4) + C (120 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 36 → ℝ) : MP 36 := -(C (-1680 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 4)) + -(C (120 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (4928 : ℝ) * t ^ 6 + (-1680 : ℝ) * t ^ 4 + (120 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 36 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (4928 : ℝ) 0 6).add (radial_term_hom u (-1680 : ℝ) 1 4)).add (radial_term_hom u (120 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 36 → ℝ) : C (4928 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 36 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 4928 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 36 → ℝ) : MP 36 := C (194304 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 8) + C (-113344 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 6) + C (18480 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 4) + C (-840 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 36 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 36 → ℝ) : MP 36 := -(C (-113344 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 6)) + -(C (18480 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 4)) + -(C (-840 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (194304 : ℝ) * t ^ 8 + (-113344 : ℝ) * t ^ 6 + (18480 : ℝ) * t ^ 4 + (-840 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 36 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (194304 : ℝ) 0 8).add (radial_term_hom u (-113344 : ℝ) 1 6)).add (radial_term_hom u (18480 : ℝ) 2 4)).add (radial_term_hom u (-840 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0)
lemma H8_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 36 → ℝ) : C (194304 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 36 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 194304 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 36 → ℝ) : MP 36 := C (16839680 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 10) + C (-14572800 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 8) + C (4080384 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 6) + C (-425040 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 4) + C (13860 : ℝ) * (radiusSq 36 ^ 4 * linear u ^ 2) + C (-63 : ℝ) * (radiusSq 36 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 36 → ℝ) : MP 36 := -(C (-14572800 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 8)) + -(C (4080384 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 6)) + -(C (-425040 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 4)) + -(C (13860 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 2)) + -(C (-63 : ℝ) * (radiusSq 36 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (16839680 : ℝ) * t ^ 10 + (-14572800 : ℝ) * t ^ 8 + (4080384 : ℝ) * t ^ 6 + (-425040 : ℝ) * t ^ 4 + (13860 : ℝ) * t ^ 2 + (-63 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 36 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (16839680 : ℝ) 0 10).add (radial_term_hom u (-14572800 : ℝ) 1 8)).add (radial_term_hom u (4080384 : ℝ) 2 6)).add (radial_term_hom u (-425040 : ℝ) 3 4)).add (radial_term_hom u (13860 : ℝ) 4 2)).add (radial_term_hom u (-63 : ℝ) 5 0)
lemma H10_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 36 → ℝ) : C (16839680 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 36 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 16839680 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def H12 (u : Fin 36 → ℝ) : MP 36 := C (128593920 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 12) + C (-151557120 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 10) + C (63148800 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 8) + C (-11334400 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 6) + C (850080 : ℝ) * (radiusSq 36 ^ 4 * linear u ^ 4) + C (-21252 : ℝ) * (radiusSq 36 ^ 5 * linear u ^ 2) + C (77 : ℝ) * (radiusSq 36 ^ 6 * linear u ^ 0)
noncomputable def H12rem (u : Fin 36 → ℝ) : MP 36 := -(C (-151557120 : ℝ) * (radiusSq 36 ^ 0 * linear u ^ 10)) + -(C (63148800 : ℝ) * (radiusSq 36 ^ 1 * linear u ^ 8)) + -(C (-11334400 : ℝ) * (radiusSq 36 ^ 2 * linear u ^ 6)) + -(C (850080 : ℝ) * (radiusSq 36 ^ 3 * linear u ^ 4)) + -(C (-21252 : ℝ) * (radiusSq 36 ^ 4 * linear u ^ 2)) + -(C (77 : ℝ) * (radiusSq 36 ^ 5 * linear u ^ 0))
noncomputable def G12 (t : ℝ) : ℝ := (128593920 : ℝ) * t ^ 12 + (-151557120 : ℝ) * t ^ 10 + (63148800 : ℝ) * t ^ 8 + (-11334400 : ℝ) * t ^ 6 + (850080 : ℝ) * t ^ 4 + (-21252 : ℝ) * t ^ 2 + (77 : ℝ) * t ^ 0
lemma H12_hom (u : Fin 36 → ℝ) : (H12 u).IsHomogeneous 12 := by
  unfold H12
  exact ((((((radial_term_hom u (128593920 : ℝ) 0 12).add (radial_term_hom u (-151557120 : ℝ) 1 10)).add (radial_term_hom u (63148800 : ℝ) 2 8)).add (radial_term_hom u (-11334400 : ℝ) 3 6)).add (radial_term_hom u (850080 : ℝ) 4 4)).add (radial_term_hom u (-21252 : ℝ) 5 2)).add (radial_term_hom u (77 : ℝ) 6 0)
lemma H12_lap (u : Fin 36 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H12 u) = 0 := by
  unfold H12
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H12_decomp (u : Fin 36 → ℝ) : C (128593920 : ℝ) * (linear u) ^ 12 = H12 u + radiusSq 36 * H12rem u := by
  unfold H12 H12rem
  ring
lemma H12_eval (u v : Fin 36 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H12 u).eval v = G12 (∑ i, u i * v i) := by
  simp [H12, G12, eval_radius v hv, eval_linear]
lemma G12_nonneg {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H12 (u i)) (fun i => H12rem (u i)) 128593920 (by norm_num)
    (fun i => H12_hom (u i)) (fun i => H12_lap (u i) (hu i)) (fun i => H12_decomp (u i))
  simpa only [H12_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (658782746622000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((1118229 : ℝ) / 50000000))^2 * (t^2 - ((10051959 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (56770988903953776550734586527428228650 : ℝ) + (501774521115362642314950975665844390097 : ℝ) * G2 t + (565604593263473763765639195969430387149 : ℝ) * G4 t + (3021316314747248545902845730019875000000 : ℝ) * G6 t + (611084277356589210011528906250000000000 : ℝ) * G8 t + (26672761603817320312500000000000000000 : ℝ) * G10 t + (5122969628906250000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 6721024 := by
  apply spherical_bound u hu Fcap0 56770988903953776550734586527428228650 6721024 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (658782746622000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (501774521115362642314950975665844390097 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (565604593263473763765639195969430387149 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3021316314747248545902845730019875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (611084277356589210011528906250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (26672761603817320312500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5122969628906250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (161478330685546875000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((2285639 : ℝ) / 100000000))^2 * (t^2 - ((39671 : ℝ) / 390625))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (13484295405159863261458461982560650 : ℝ) + (120176283587349949165309009019281532 : ℝ) * G2 t + (136009129475856204376619747977084044 : ℝ) * G4 t + (729334916137899319865691466669921875 : ℝ) * G6 t + (148149465720139511616315460205078125 : ℝ) * G8 t + (6499023433841056823730468750000000 : ℝ) * G10 t + (1255722904205322265625000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 36 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 6903782 := by
  apply spherical_bound u hu Fcap1 13484295405159863261458461982560650 6903782 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (161478330685546875000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (120176283587349949165309009019281532 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (136009129475856204376619747977084044 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (729334916137899319865691466669921875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (148149465720139511616315460205078125 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (6499023433841056823730468750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1255722904205322265625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

end JointDZ.D36
