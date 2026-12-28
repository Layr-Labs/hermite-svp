import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D26
open JointDZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable def H2 (u : Fin 26 → ℝ) : MP 26 := C (26 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 26 → ℝ) : MP 26 := -(C (-1 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (26 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 26 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact (radial_term_hom u (26 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0)
lemma H2_lap (u : Fin 26 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 26 → ℝ) : C (26 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 26 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 26 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 26 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 26 → ℝ) : MP 26 := C (280 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 4) + C (-56 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 26 → ℝ) : MP 26 := -(C (-56 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (280 : ℝ) * t ^ 4 + (-56 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 26 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact ((radial_term_hom u (280 : ℝ) 0 4).add (radial_term_hom u (-56 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0)
lemma H4_lap (u : Fin 26 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 26 → ℝ) : C (280 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 26 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 26 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 280 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 26 → ℝ) : MP 26 := C (2176 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 6) + C (-960 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 4) + C (90 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 26 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 26 → ℝ) : MP 26 := -(C (-960 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 4)) + -(C (90 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (2176 : ℝ) * t ^ 6 + (-960 : ℝ) * t ^ 4 + (90 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 26 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact (((radial_term_hom u (2176 : ℝ) 0 6).add (radial_term_hom u (-960 : ℝ) 1 4)).add (radial_term_hom u (90 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0)
lemma H6_lap (u : Fin 26 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 26 → ℝ) : C (2176 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 26 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 26 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 2176 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 26 → ℝ) : MP 26 := C (496128 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 8) + C (-365568 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 6) + C (76160 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 4) + C (-4480 : ℝ) * (radiusSq 26 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 26 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 26 → ℝ) : MP 26 := -(C (-365568 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 6)) + -(C (76160 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 4)) + -(C (-4480 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 26 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (496128 : ℝ) * t ^ 8 + (-365568 : ℝ) * t ^ 6 + (76160 : ℝ) * t ^ 4 + (-4480 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 26 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact ((((radial_term_hom u (496128 : ℝ) 0 8).add (radial_term_hom u (-365568 : ℝ) 1 6)).add (radial_term_hom u (76160 : ℝ) 2 4)).add (radial_term_hom u (-4480 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0)
lemma H8_lap (u : Fin 26 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 26 → ℝ) : C (496128 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 26 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 26 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 496128 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 26 → ℝ) : MP 26 := C (578816 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 10) + C (-620160 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 8) + C (217056 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 6) + C (-28560 : ℝ) * (radiusSq 26 ^ 3 * linear u ^ 4) + C (1190 : ℝ) * (radiusSq 26 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 26 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 26 → ℝ) : MP 26 := -(C (-620160 : ℝ) * (radiusSq 26 ^ 0 * linear u ^ 8)) + -(C (217056 : ℝ) * (radiusSq 26 ^ 1 * linear u ^ 6)) + -(C (-28560 : ℝ) * (radiusSq 26 ^ 2 * linear u ^ 4)) + -(C (1190 : ℝ) * (radiusSq 26 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 26 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (578816 : ℝ) * t ^ 10 + (-620160 : ℝ) * t ^ 8 + (217056 : ℝ) * t ^ 6 + (-28560 : ℝ) * t ^ 4 + (1190 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 26 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact (((((radial_term_hom u (578816 : ℝ) 0 10).add (radial_term_hom u (-620160 : ℝ) 1 8)).add (radial_term_hom u (217056 : ℝ) 2 6)).add (radial_term_hom u (-28560 : ℝ) 3 4)).add (radial_term_hom u (1190 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0)
lemma H10_lap (u : Fin 26 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 26 → ℝ) : C (578816 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 26 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 26 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 578816 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h
noncomputable def Fcap0 (t : ℝ) : ℝ := (98610989039062500000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((9833 : ℝ) / 1562500))^2 * (t^2 - ((1505437 : ℝ) / 20000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (339659227474165648604402464583100 : ℝ) + (2252182419265871825563508635417191 : ℝ) * G2 t + (5690816665592619784629008843500000 : ℝ) * G4 t + (7167340147097274809049737548828125 : ℝ) * G6 t + (130744884962017517089843750000000 : ℝ) * G8 t + (170366729736328125000000000000000 : ℝ) * G10 t := by
  unfold Fcap0 G2 G4 G6 G8 G10
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 183738 := by
  apply spherical_bound u hu Fcap0 339659227474165648604402464583100 183738 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (98610989039062500000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2252182419265871825563508635417191 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5690816665592619784629008843500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7167340147097274809049737548828125 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (130744884962017517089843750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (170366729736328125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (110665085895000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((32061 : ℝ) / 5000000))^2 * (t^2 - ((756973 : ℝ) / 10000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (377059860897956640535893802689825 : ℝ) + (2507202176240456660397208843997847 : ℝ) * G2 t + (6346612193641931993506969302500000 : ℝ) * G4 t + (8007713723465851704577734375000000 : ℝ) * G6 t + (146372708760458984375000000000000 : ℝ) * G8 t + (191192167968750000000000000000000 : ℝ) * G10 t := by
  unfold Fcap1 G2 G4 G6 G8 G10
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 185406 := by
  apply spherical_bound u hu Fcap1 377059860897956640535893802689825 185406 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (110665085895000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2507202176240456660397208843997847 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6346612193641931993506969302500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8007713723465851704577734375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (146372708760458984375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (191192167968750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (369620281712500000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((326629 : ℝ) / 50000000))^2 * (t^2 - ((3810823 : ℝ) / 50000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (1245465991461314328178336071788505475 : ℝ) + (8303181579701222998978124449618850261 : ℝ) * G2 t + (21054049681381042866467838365780000000 : ℝ) * G4 t + (26613879478286523768863984375000000000 : ℝ) * G6 t + (487558884483988281250000000000000000 : ℝ) * G8 t + (638579931640625000000000000000000000 : ℝ) * G10 t := by
  unfold Fcap2 G2 G4 G6 G8 G10
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 187097 := by
  apply spherical_bound u hu Fcap2 1245465991461314328178336071788505475 187097 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (369620281712500000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8303181579701222998978124449618850261 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (21054049681381042866467838365780000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (26613879478286523768863984375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (487558884483988281250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (638579931640625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (226048387817382812500000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * (t^2 - ((522 : ℝ) / 78125))^2 * (t^2 - ((959223 : ℝ) / 12500000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (753199823002072808772097847400 : ℝ) + (5034323187703646564307354231919 : ℝ) * G2 t + (12786846680512710499585919625000 : ℝ) * G4 t + (16193780926593644136968994140625 : ℝ) * G6 t + (297338089833412170410156250000 : ℝ) * G8 t + (390535831451416015625000000000 : ℝ) * G10 t := by
  unfold Fcap3 G2 G4 G6 G8 G10
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 26 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 188809 := by
  apply spherical_bound u hu Fcap3 753199823002072808772097847400 188809 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (226048387817382812500000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5034323187703646564307354231919 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (12786846680512710499585919625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16193780926593644136968994140625 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (297338089833412170410156250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (390535831451416015625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [Fcap3]

end JointDZ.D26
