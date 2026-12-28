import Submission.BkzMath.JointDZ.Harmonic
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def H24 (u : Fin 64 → ℝ) : MP 64 := C (3679476126842880 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 24) + C (-9403105657487360 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 22) + C (10245836824903680 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 20) + C (-6239451912601600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 18) + C (2339794467225600 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 16) + C (-561550672134144 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 14) + C (86906651639808 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 12) + C (-8535474714624 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 10) + C (510766439040 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 8) + C (-17272295040 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 6) + C (287871584 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 4) + C (-1784328 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 2) + C (1729 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 0)
noncomputable def H24rem (u : Fin 64 → ℝ) : MP 64 := -(C (-9403105657487360 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 22)) + -(C (10245836824903680 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 20)) + -(C (-6239451912601600 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 18)) + -(C (2339794467225600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 16)) + -(C (-561550672134144 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 14)) + -(C (86906651639808 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 12)) + -(C (-8535474714624 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 10)) + -(C (510766439040 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 8)) + -(C (-17272295040 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 6)) + -(C (287871584 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 4)) + -(C (-1784328 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 2)) + -(C (1729 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 0))
noncomputable def G24 (t : ℝ) : ℝ := (3679476126842880 : ℝ) * t ^ 24 + (-9403105657487360 : ℝ) * t ^ 22 + (10245836824903680 : ℝ) * t ^ 20 + (-6239451912601600 : ℝ) * t ^ 18 + (2339794467225600 : ℝ) * t ^ 16 + (-561550672134144 : ℝ) * t ^ 14 + (86906651639808 : ℝ) * t ^ 12 + (-8535474714624 : ℝ) * t ^ 10 + (510766439040 : ℝ) * t ^ 8 + (-17272295040 : ℝ) * t ^ 6 + (287871584 : ℝ) * t ^ 4 + (-1784328 : ℝ) * t ^ 2 + (1729 : ℝ) * t ^ 0
lemma H24_hom (u : Fin 64 → ℝ) : (H24 u).IsHomogeneous 24 := by
  unfold H24
  exact ((((((((((((radial_term_hom u (3679476126842880 : ℝ) 0 24).add (radial_term_hom u (-9403105657487360 : ℝ) 1 22)).add (radial_term_hom u (10245836824903680 : ℝ) 2 20)).add (radial_term_hom u (-6239451912601600 : ℝ) 3 18)).add (radial_term_hom u (2339794467225600 : ℝ) 4 16)).add (radial_term_hom u (-561550672134144 : ℝ) 5 14)).add (radial_term_hom u (86906651639808 : ℝ) 6 12)).add (radial_term_hom u (-8535474714624 : ℝ) 7 10)).add (radial_term_hom u (510766439040 : ℝ) 8 8)).add (radial_term_hom u (-17272295040 : ℝ) 9 6)).add (radial_term_hom u (287871584 : ℝ) 10 4)).add (radial_term_hom u (-1784328 : ℝ) 11 2)).add (radial_term_hom u (1729 : ℝ) 12 0)
lemma H24_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H24 u) = 0 := by
  unfold H24
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H24_decomp (u : Fin 64 → ℝ) : C (3679476126842880 : ℝ) * (linear u) ^ 24 = H24 u + radiusSq 64 * H24rem u := by
  unfold H24 H24rem
  ring
lemma H24_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H24 u).eval v = G24 (∑ i, u i * v i) := by
  simp [H24, G24, eval_radius v hv, eval_linear]
lemma G24_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G24 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H24 (u i)) (fun i => H24rem (u i)) 3679476126842880 (by norm_num)
    (fun i => H24_hom (u i)) (fun i => H24_lap (u i) (hu i)) (fun i => H24_decomp (u i))
  simpa only [H24_eval _ _ (hu _)] using h

noncomputable def H26 (u : Fin 64 → ℝ) : MP 64 := C (1621865684533248 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 26) + C (-4706306673868800 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 24) + C (5904275645399040 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 22) + C (-4209529858293760 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 20) + C (1886345927065600 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 18) + C (-555021013155840 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 16) + C (108827649638400 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 14) + C (-14147594452992 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 12) + C (1190996471808 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 10) + C (-62031066240 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 8) + C (1847733888 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 6) + C (-27387360 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 4) + C (152152 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 2) + C (-133 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 0)
noncomputable def H26rem (u : Fin 64 → ℝ) : MP 64 := -(C (-4706306673868800 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 24)) + -(C (5904275645399040 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 22)) + -(C (-4209529858293760 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 20)) + -(C (1886345927065600 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 18)) + -(C (-555021013155840 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 16)) + -(C (108827649638400 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 14)) + -(C (-14147594452992 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 12)) + -(C (1190996471808 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 10)) + -(C (-62031066240 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 8)) + -(C (1847733888 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 6)) + -(C (-27387360 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 4)) + -(C (152152 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 2)) + -(C (-133 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 0))
noncomputable def G26 (t : ℝ) : ℝ := (1621865684533248 : ℝ) * t ^ 26 + (-4706306673868800 : ℝ) * t ^ 24 + (5904275645399040 : ℝ) * t ^ 22 + (-4209529858293760 : ℝ) * t ^ 20 + (1886345927065600 : ℝ) * t ^ 18 + (-555021013155840 : ℝ) * t ^ 16 + (108827649638400 : ℝ) * t ^ 14 + (-14147594452992 : ℝ) * t ^ 12 + (1190996471808 : ℝ) * t ^ 10 + (-62031066240 : ℝ) * t ^ 8 + (1847733888 : ℝ) * t ^ 6 + (-27387360 : ℝ) * t ^ 4 + (152152 : ℝ) * t ^ 2 + (-133 : ℝ) * t ^ 0
lemma H26_hom (u : Fin 64 → ℝ) : (H26 u).IsHomogeneous 26 := by
  unfold H26
  exact (((((((((((((radial_term_hom u (1621865684533248 : ℝ) 0 26).add (radial_term_hom u (-4706306673868800 : ℝ) 1 24)).add (radial_term_hom u (5904275645399040 : ℝ) 2 22)).add (radial_term_hom u (-4209529858293760 : ℝ) 3 20)).add (radial_term_hom u (1886345927065600 : ℝ) 4 18)).add (radial_term_hom u (-555021013155840 : ℝ) 5 16)).add (radial_term_hom u (108827649638400 : ℝ) 6 14)).add (radial_term_hom u (-14147594452992 : ℝ) 7 12)).add (radial_term_hom u (1190996471808 : ℝ) 8 10)).add (radial_term_hom u (-62031066240 : ℝ) 9 8)).add (radial_term_hom u (1847733888 : ℝ) 10 6)).add (radial_term_hom u (-27387360 : ℝ) 11 4)).add (radial_term_hom u (152152 : ℝ) 12 2)).add (radial_term_hom u (-133 : ℝ) 13 0)
lemma H26_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H26 u) = 0 := by
  unfold H26
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H26_decomp (u : Fin 64 → ℝ) : C (1621865684533248 : ℝ) * (linear u) ^ 26 = H26 u + radiusSq 64 * H26rem u := by
  unfold H26 H26rem
  ring
lemma H26_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H26 u).eval v = G26 (∑ i, u i * v i) := by
  simp [H26, G26, eval_radius v hv, eval_linear]
lemma G26_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G26 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H26 (u i)) (fun i => H26rem (u i)) 1621865684533248 (by norm_num)
    (fun i => H26_hom (u i)) (fun i => H26_lap (u i) (hu i)) (fun i => H26_decomp (u i))
  simpa only [H26_eval _ _ (hu _)] using h

noncomputable def H28 (u : Fin 64 → ℝ) : MP 64 := C (1289535342247936 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 28) + C (-4202106546290688 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 26) + C (5989844857651200 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 24) + C (-4920229704499200 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 22) + C (2583120594862080 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 20) + C (-908875764858880 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 18) + C (218644641546240 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 16) + C (-36040325529600 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 14) + C (4019202969600 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 12) + C (-294741551104 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 10) + C (13534050816 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 8) + C (-358857408 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 6) + C (4772040 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 4) + C (-23940 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 2) + C (19 : ℝ) * (radiusSq 64 ^ 14 * linear u ^ 0)
noncomputable def H28rem (u : Fin 64 → ℝ) : MP 64 := -(C (-4202106546290688 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 26)) + -(C (5989844857651200 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 24)) + -(C (-4920229704499200 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 22)) + -(C (2583120594862080 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 20)) + -(C (-908875764858880 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 18)) + -(C (218644641546240 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 16)) + -(C (-36040325529600 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 14)) + -(C (4019202969600 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 12)) + -(C (-294741551104 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 10)) + -(C (13534050816 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 8)) + -(C (-358857408 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 6)) + -(C (4772040 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 4)) + -(C (-23940 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 2)) + -(C (19 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 0))
noncomputable def G28 (t : ℝ) : ℝ := (1289535342247936 : ℝ) * t ^ 28 + (-4202106546290688 : ℝ) * t ^ 26 + (5989844857651200 : ℝ) * t ^ 24 + (-4920229704499200 : ℝ) * t ^ 22 + (2583120594862080 : ℝ) * t ^ 20 + (-908875764858880 : ℝ) * t ^ 18 + (218644641546240 : ℝ) * t ^ 16 + (-36040325529600 : ℝ) * t ^ 14 + (4019202969600 : ℝ) * t ^ 12 + (-294741551104 : ℝ) * t ^ 10 + (13534050816 : ℝ) * t ^ 8 + (-358857408 : ℝ) * t ^ 6 + (4772040 : ℝ) * t ^ 4 + (-23940 : ℝ) * t ^ 2 + (19 : ℝ) * t ^ 0
lemma H28_hom (u : Fin 64 → ℝ) : (H28 u).IsHomogeneous 28 := by
  unfold H28
  exact ((((((((((((((radial_term_hom u (1289535342247936 : ℝ) 0 28).add (radial_term_hom u (-4202106546290688 : ℝ) 1 26)).add (radial_term_hom u (5989844857651200 : ℝ) 2 24)).add (radial_term_hom u (-4920229704499200 : ℝ) 3 22)).add (radial_term_hom u (2583120594862080 : ℝ) 4 20)).add (radial_term_hom u (-908875764858880 : ℝ) 5 18)).add (radial_term_hom u (218644641546240 : ℝ) 6 16)).add (radial_term_hom u (-36040325529600 : ℝ) 7 14)).add (radial_term_hom u (4019202969600 : ℝ) 8 12)).add (radial_term_hom u (-294741551104 : ℝ) 9 10)).add (radial_term_hom u (13534050816 : ℝ) 10 8)).add (radial_term_hom u (-358857408 : ℝ) 11 6)).add (radial_term_hom u (4772040 : ℝ) 12 4)).add (radial_term_hom u (-23940 : ℝ) 13 2)).add (radial_term_hom u (19 : ℝ) 14 0)
lemma H28_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H28 u) = 0 := by
  unfold H28
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H28_decomp (u : Fin 64 → ℝ) : C (1289535342247936 : ℝ) * (linear u) ^ 28 = H28 u + radiusSq 64 * H28rem u := by
  unfold H28 H28rem
  ring
lemma H28_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H28 u).eval v = G28 (∑ i, u i * v i) := by
  simp [H28, G28, eval_radius v hv, eval_linear]
lemma G28_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G28 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H28 (u i)) (fun i => H28rem (u i)) 1289535342247936 (by norm_num)
    (fun i => H28_hom (u i)) (fun i => H28_lap (u i) (hu i)) (fun i => H28_decomp (u i))
  simpa only [H28_eval _ _ (hu _)] using h

noncomputable def H30 (u : Fin 64 → ℝ) : MP 64 := C (20988299363483648 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 30) + C (-76082585192628224 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 28) + C (121861089842429952 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 26) + C (-113807052295372800 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 24) + C (68883215862988800 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 22) + C (-28414326543482880 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 20) + C (8179881883729920 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 18) + C (-1655452285992960 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 16) + C (234262115942400 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 14) + C (-22775483494400 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 12) + C (1473707755520 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 10) + C (-60288044544 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 8) + C (1435429632 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 6) + C (-17252760 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 4) + C (78660 : ℝ) * (radiusSq 64 ^ 14 * linear u ^ 2) + C (-57 : ℝ) * (radiusSq 64 ^ 15 * linear u ^ 0)
noncomputable def H30rem (u : Fin 64 → ℝ) : MP 64 := -(C (-76082585192628224 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 28)) + -(C (121861089842429952 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 26)) + -(C (-113807052295372800 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 24)) + -(C (68883215862988800 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 22)) + -(C (-28414326543482880 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 20)) + -(C (8179881883729920 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 18)) + -(C (-1655452285992960 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 16)) + -(C (234262115942400 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 14)) + -(C (-22775483494400 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 12)) + -(C (1473707755520 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 10)) + -(C (-60288044544 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 8)) + -(C (1435429632 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 6)) + -(C (-17252760 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 4)) + -(C (78660 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 2)) + -(C (-57 : ℝ) * (radiusSq 64 ^ 14 * linear u ^ 0))
noncomputable def G30 (t : ℝ) : ℝ := (20988299363483648 : ℝ) * t ^ 30 + (-76082585192628224 : ℝ) * t ^ 28 + (121861089842429952 : ℝ) * t ^ 26 + (-113807052295372800 : ℝ) * t ^ 24 + (68883215862988800 : ℝ) * t ^ 22 + (-28414326543482880 : ℝ) * t ^ 20 + (8179881883729920 : ℝ) * t ^ 18 + (-1655452285992960 : ℝ) * t ^ 16 + (234262115942400 : ℝ) * t ^ 14 + (-22775483494400 : ℝ) * t ^ 12 + (1473707755520 : ℝ) * t ^ 10 + (-60288044544 : ℝ) * t ^ 8 + (1435429632 : ℝ) * t ^ 6 + (-17252760 : ℝ) * t ^ 4 + (78660 : ℝ) * t ^ 2 + (-57 : ℝ) * t ^ 0
lemma H30_hom (u : Fin 64 → ℝ) : (H30 u).IsHomogeneous 30 := by
  unfold H30
  exact (((((((((((((((radial_term_hom u (20988299363483648 : ℝ) 0 30).add (radial_term_hom u (-76082585192628224 : ℝ) 1 28)).add (radial_term_hom u (121861089842429952 : ℝ) 2 26)).add (radial_term_hom u (-113807052295372800 : ℝ) 3 24)).add (radial_term_hom u (68883215862988800 : ℝ) 4 22)).add (radial_term_hom u (-28414326543482880 : ℝ) 5 20)).add (radial_term_hom u (8179881883729920 : ℝ) 6 18)).add (radial_term_hom u (-1655452285992960 : ℝ) 7 16)).add (radial_term_hom u (234262115942400 : ℝ) 8 14)).add (radial_term_hom u (-22775483494400 : ℝ) 9 12)).add (radial_term_hom u (1473707755520 : ℝ) 10 10)).add (radial_term_hom u (-60288044544 : ℝ) 11 8)).add (radial_term_hom u (1435429632 : ℝ) 12 6)).add (radial_term_hom u (-17252760 : ℝ) 13 4)).add (radial_term_hom u (78660 : ℝ) 14 2)).add (radial_term_hom u (-57 : ℝ) 15 0)
lemma H30_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H30 u) = 0 := by
  unfold H30
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H30_decomp (u : Fin 64 → ℝ) : C (20988299363483648 : ℝ) * (linear u) ^ 30 = H30 u + radiusSq 64 * H30rem u := by
  unfold H30 H30rem
  ring
lemma H30_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H30 u).eval v = G30 (∑ i, u i * v i) := by
  simp [H30, G30, eval_radius v hv, eval_linear]
lemma G30_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G30 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H30 (u i)) (fun i => H30rem (u i)) 20988299363483648 (by norm_num)
    (fun i => H30_hom (u i)) (fun i => H30_lap (u i) (hu i)) (fun i => H30_decomp (u i))
  simpa only [H30_eval _ _ (hu _)] using h

noncomputable def H32 (u : Fin 64 → ℝ) : MP 64 := C (2560572522345005056 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 32) + C (-10242290089380020224 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 30) + C (18259820446230773760 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 28) + C (-19172811468542312448 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 26) + C (13201618066263244800 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 24) + C (-6282149286704578560 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 22) + C (2121603048580055040 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 20) + C (-514164004120166400 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 18) + C (89394423443619840 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 16) + C (-11036348573286400 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 14) + C (947460113367040 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 12) + C (-54661160386560 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 10) + C (2009601484800 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 8) + C (-43283724288 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 6) + C (473218560 : ℝ) * (radiusSq 64 ^ 14 * linear u ^ 4) + C (-1971744 : ℝ) * (radiusSq 64 ^ 15 * linear u ^ 2) + C (1311 : ℝ) * (radiusSq 64 ^ 16 * linear u ^ 0)
noncomputable def H32rem (u : Fin 64 → ℝ) : MP 64 := -(C (-10242290089380020224 : ℝ) * (radiusSq 64 ^ 0 * linear u ^ 30)) + -(C (18259820446230773760 : ℝ) * (radiusSq 64 ^ 1 * linear u ^ 28)) + -(C (-19172811468542312448 : ℝ) * (radiusSq 64 ^ 2 * linear u ^ 26)) + -(C (13201618066263244800 : ℝ) * (radiusSq 64 ^ 3 * linear u ^ 24)) + -(C (-6282149286704578560 : ℝ) * (radiusSq 64 ^ 4 * linear u ^ 22)) + -(C (2121603048580055040 : ℝ) * (radiusSq 64 ^ 5 * linear u ^ 20)) + -(C (-514164004120166400 : ℝ) * (radiusSq 64 ^ 6 * linear u ^ 18)) + -(C (89394423443619840 : ℝ) * (radiusSq 64 ^ 7 * linear u ^ 16)) + -(C (-11036348573286400 : ℝ) * (radiusSq 64 ^ 8 * linear u ^ 14)) + -(C (947460113367040 : ℝ) * (radiusSq 64 ^ 9 * linear u ^ 12)) + -(C (-54661160386560 : ℝ) * (radiusSq 64 ^ 10 * linear u ^ 10)) + -(C (2009601484800 : ℝ) * (radiusSq 64 ^ 11 * linear u ^ 8)) + -(C (-43283724288 : ℝ) * (radiusSq 64 ^ 12 * linear u ^ 6)) + -(C (473218560 : ℝ) * (radiusSq 64 ^ 13 * linear u ^ 4)) + -(C (-1971744 : ℝ) * (radiusSq 64 ^ 14 * linear u ^ 2)) + -(C (1311 : ℝ) * (radiusSq 64 ^ 15 * linear u ^ 0))
noncomputable def G32 (t : ℝ) : ℝ := (2560572522345005056 : ℝ) * t ^ 32 + (-10242290089380020224 : ℝ) * t ^ 30 + (18259820446230773760 : ℝ) * t ^ 28 + (-19172811468542312448 : ℝ) * t ^ 26 + (13201618066263244800 : ℝ) * t ^ 24 + (-6282149286704578560 : ℝ) * t ^ 22 + (2121603048580055040 : ℝ) * t ^ 20 + (-514164004120166400 : ℝ) * t ^ 18 + (89394423443619840 : ℝ) * t ^ 16 + (-11036348573286400 : ℝ) * t ^ 14 + (947460113367040 : ℝ) * t ^ 12 + (-54661160386560 : ℝ) * t ^ 10 + (2009601484800 : ℝ) * t ^ 8 + (-43283724288 : ℝ) * t ^ 6 + (473218560 : ℝ) * t ^ 4 + (-1971744 : ℝ) * t ^ 2 + (1311 : ℝ) * t ^ 0
lemma H32_hom (u : Fin 64 → ℝ) : (H32 u).IsHomogeneous 32 := by
  unfold H32
  exact ((((((((((((((((radial_term_hom u (2560572522345005056 : ℝ) 0 32).add (radial_term_hom u (-10242290089380020224 : ℝ) 1 30)).add (radial_term_hom u (18259820446230773760 : ℝ) 2 28)).add (radial_term_hom u (-19172811468542312448 : ℝ) 3 26)).add (radial_term_hom u (13201618066263244800 : ℝ) 4 24)).add (radial_term_hom u (-6282149286704578560 : ℝ) 5 22)).add (radial_term_hom u (2121603048580055040 : ℝ) 6 20)).add (radial_term_hom u (-514164004120166400 : ℝ) 7 18)).add (radial_term_hom u (89394423443619840 : ℝ) 8 16)).add (radial_term_hom u (-11036348573286400 : ℝ) 9 14)).add (radial_term_hom u (947460113367040 : ℝ) 10 12)).add (radial_term_hom u (-54661160386560 : ℝ) 11 10)).add (radial_term_hom u (2009601484800 : ℝ) 12 8)).add (radial_term_hom u (-43283724288 : ℝ) 13 6)).add (radial_term_hom u (473218560 : ℝ) 14 4)).add (radial_term_hom u (-1971744 : ℝ) 15 2)).add (radial_term_hom u (1311 : ℝ) 16 0)
lemma H32_lap (u : Fin 64 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H32 u) = 0 := by
  unfold H32
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H32_decomp (u : Fin 64 → ℝ) : C (2560572522345005056 : ℝ) * (linear u) ^ 32 = H32 u + radiusSq 64 * H32rem u := by
  unfold H32 H32rem
  ring
lemma H32_eval (u v : Fin 64 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H32 u).eval v = G32 (∑ i, u i * v i) := by
  simp [H32, G32, eval_radius v hv, eval_linear]
lemma G32_nonneg {N : ℕ} (u : Fin N → Fin 64 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G32 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H32 (u i)) (fun i => H32rem (u i)) 2560572522345005056 (by norm_num)
    (fun i => H32_hom (u i)) (fun i => H32_lap (u i) (hu i)) (fun i => H32_decomp (u i))
  simpa only [H32_eval _ _ (hu _)] using h

end JointDZ
