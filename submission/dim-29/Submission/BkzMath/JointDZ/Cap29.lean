import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D29
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 29 → ℝ) : MP 29 := C (29 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 29 → ℝ) : MP 29 := -(C (-1 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (29 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 29 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (29 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 29 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 29 → ℝ) : C (29 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 29 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 29 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 29 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 29 → ℝ) : MP 29 := C (341 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 4) + C (-62 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 29 → ℝ) : MP 29 := -(C (-62 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (341 : ℝ) * t ^ 4 + (-62 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 29 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (341 : ℝ) 0 4).add (radial_term_hom u (-62 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 29 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 29 → ℝ) : C (341 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 29 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 29 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 341 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 29 → ℝ) : MP 29 := C (2849 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 6) + C (-1155 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 4) + C (99 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 29 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 29 → ℝ) : MP 29 := -(C (-1155 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 4)) + -(C (99 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (2849 : ℝ) * t ^ 6 + (-1155 : ℝ) * t ^ 4 + (99 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 29 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (2849 : ℝ) 0 6).add (radial_term_hom u (-1155 : ℝ) 1 4)).add (radial_term_hom u (99 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 29 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 29 → ℝ) : C (2849 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 29 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 29 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 2849 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 29 → ℝ) : MP 29 := C (19721 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 8) + C (-13468 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 6) + C (2590 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 4) + C (-140 : ℝ) * (radiusSq 29 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 29 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 29 → ℝ) : MP 29 := -(C (-13468 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 6)) + -(C (2590 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 4)) + -(C (-140 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 29 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (19721 : ℝ) * t ^ 8 + (-13468 : ℝ) * t ^ 6 + (2590 : ℝ) * t ^ 4 + (-140 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 29 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (19721 : ℝ) 0 8).add (radial_term_hom u (-13468 : ℝ) 1 6)).add (radial_term_hom u (2590 : ℝ) 2 4)).add (radial_term_hom u (-140 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0))
lemma H8_lap (u : Fin 29 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 29 → ℝ) : C (19721 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 29 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 29 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 19721 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 29 → ℝ) : MP 29 := C (848003 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 10) + C (-848003 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 8) + C (276094 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 6) + C (-33670 : ℝ) * (radiusSq 29 ^ 3 * linear u ^ 4) + C (1295 : ℝ) * (radiusSq 29 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 29 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 29 → ℝ) : MP 29 := -(C (-848003 : ℝ) * (radiusSq 29 ^ 0 * linear u ^ 8)) + -(C (276094 : ℝ) * (radiusSq 29 ^ 1 * linear u ^ 6)) + -(C (-33670 : ℝ) * (radiusSq 29 ^ 2 * linear u ^ 4)) + -(C (1295 : ℝ) * (radiusSq 29 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 29 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (848003 : ℝ) * t ^ 10 + (-848003 : ℝ) * t ^ 8 + (276094 : ℝ) * t ^ 6 + (-33670 : ℝ) * t ^ 4 + (1295 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 29 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (848003 : ℝ) 0 10).add (radial_term_hom u (-848003 : ℝ) 1 8)).add (radial_term_hom u (276094 : ℝ) 2 6)).add (radial_term_hom u (-33670 : ℝ) 3 4)).add (radial_term_hom u (1295 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0))
lemma H10_lap (u : Fin 29 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 29 → ℝ) : C (848003 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 29 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 29 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 848003 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((6098177 : ℝ) / 700000) * G2 t + ((4999171 : ℝ) / 200000) * G4 t + ((6305316193 : ℝ) / 179200000) * G6 t + ((21924081993 : ℝ) / 870400000) * G8 t + ((3705021999 : ℝ) / 3481600000) * G10 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((74630904466432894702568982946304 : ℝ) / 14756300453631194915625) * (t^2 - (0 : ℝ))^0 * (((2601 : ℝ) / 326432) - t^2)^5 + ((233994403819823672217197371615024 : ℝ) / 14756300453631194915625) * (t^2 - (0 : ℝ))^1 * (((2601 : ℝ) / 326432) - t^2)^4 + ((53735479458614222243633648272357 : ℝ) / 2951260090726238983125) * (t^2 - (0 : ℝ))^2 * (((2601 : ℝ) / 326432) - t^2)^3 + ((124008146669447342381194015312877 : ℝ) / 13491474700462806780000) * (t^2 - (0 : ℝ))^3 * (((2601 : ℝ) / 326432) - t^2)^2 + ((59002919671530068225194078332956333 : ℝ) / 30220903329036687187200000) * (t^2 - (0 : ℝ))^4 * (((2601 : ℝ) / 326432) - t^2)^1 + ((162312388081339633886552543303736143 : ℝ) / 967068906529173989990400000) * (t^2 - (0 : ℝ))^5 * (((2601 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((2601 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 652864)) : f t ≤ 0 := by
  have heq : -(f t) = ((162312388081339633886552543303736143 : ℝ) / 30220903329036687187200000) * (t^2 - ((2601 : ℝ) / 326432))^0 * (((7803 : ℝ) / 652864) - t^2)^5 + ((546592391731132325092077642901439489 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 326432))^1 * (((7803 : ℝ) / 652864) - t^2)^4 + ((419948863359503176599594917554022179 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 326432))^2 * (((7803 : ℝ) / 652864) - t^2)^3 + ((304242375710921744885416330386963119 : ℝ) / 17269087616592392678400000) * (t^2 - ((2601 : ℝ) / 326432))^3 * (((7803 : ℝ) / 652864) - t^2)^2 + ((11509639321059958602313698546092244091 : ℝ) / 483534453264586994995200000) * (t^2 - ((2601 : ℝ) / 326432))^4 * (((7803 : ℝ) / 652864) - t^2)^1 + ((9148532863448574002503181638858882141 : ℝ) / 967068906529173989990400000) * (t^2 - ((2601 : ℝ) / 326432))^5 * (((7803 : ℝ) / 652864) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 652864) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((7803 : ℝ) / 652864) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((9148532863448574002503181638858882141 : ℝ) / 967068906529173989990400000) * (t^2 - ((7803 : ℝ) / 652864))^0 * (((2601 : ℝ) / 163216) - t^2)^5 + ((17116512498091455705101104824101083307 : ℝ) / 241767226632293497497600000) * (t^2 - ((7803 : ℝ) / 652864))^1 * (((2601 : ℝ) / 163216) - t^2)^4 + ((6213270576274851255521606353704666089 : ℝ) / 30220903329036687187200000) * (t^2 - ((7803 : ℝ) / 652864))^2 * (((2601 : ℝ) / 163216) - t^2)^3 + ((2147860922579105958946120072073735219 : ℝ) / 7555225832259171796800000) * (t^2 - ((7803 : ℝ) / 652864))^3 * (((2601 : ℝ) / 163216) - t^2)^2 + ((709317734447179281696393616178952257 : ℝ) / 3777612916129585898400000) * (t^2 - ((7803 : ℝ) / 652864))^4 * (((2601 : ℝ) / 163216) - t^2)^1 + ((6440486961037081100855566886936521 : ℝ) / 134914747004628067800000) * (t^2 - ((7803 : ℝ) / 652864))^5 * (((2601 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 652864) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((2601 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((6440486961037081100855566886936521 : ℝ) / 138152700932739141427200000) * (t^2 - ((2601 : ℝ) / 163216))^0 * (((2601 : ℝ) / 81608) - t^2)^5 + ((208883741867154955476665294517469459 : ℝ) / 483534453264586994995200000) * (t^2 - ((2601 : ℝ) / 163216))^1 * (((2601 : ℝ) / 81608) - t^2)^4 + ((172527417253689776307701234088417131 : ℝ) / 120883613316146748748800000) * (t^2 - ((2601 : ℝ) / 163216))^2 * (((2601 : ℝ) / 81608) - t^2)^3 + ((122867954176315227210472330540902787 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 163216))^3 * (((2601 : ℝ) / 81608) - t^2)^2 + ((78564025534802041850356632708019547 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 163216))^4 * (((2601 : ℝ) / 81608) - t^2)^1 + ((9306240663804047013173698585570967 : ℝ) / 30220903329036687187200000) * (t^2 - ((2601 : ℝ) / 163216))^5 * (((2601 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((2601 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 40804)) : f t ≤ 0 := by
  have heq : -(f t) = ((9306240663804047013173698585570967 : ℝ) / 967068906529173989990400000) * (t^2 - ((2601 : ℝ) / 81608))^0 * (((2601 : ℝ) / 40804) - t^2)^5 + ((4359256030161333096232060433967497 : ℝ) / 69076350466369570713600000) * (t^2 - ((2601 : ℝ) / 81608))^1 * (((2601 : ℝ) / 40804) - t^2)^4 + ((3513231541934254585057448532173951 : ℝ) / 24176722663229349749760000) * (t^2 - ((2601 : ℝ) / 81608))^2 * (((2601 : ℝ) / 40804) - t^2)^3 + ((8549746313379810675671245839407591 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 81608))^3 * (((2601 : ℝ) / 40804) - t^2)^2 + ((3596060714119901852911745584709059 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 81608))^4 * (((2601 : ℝ) / 40804) - t^2)^1 + ((271070150444675902287876809539267 : ℝ) / 30220903329036687187200000) * (t^2 - ((2601 : ℝ) / 81608))^5 * (((2601 : ℝ) / 40804) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 40804) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign5 (t : ℝ) (hl : ((2601 : ℝ) / 40804) ≤ t^2) (hh : t^2 ≤ ((13005 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((271070150444675902287876809539267 : ℝ) / 944403229032396474600000) * (t^2 - ((2601 : ℝ) / 40804))^0 * (((13005 : ℝ) / 163216) - t^2)^5 + ((4536043799220375215724558701468951 : ℝ) / 3777612916129585898400000) * (t^2 - ((2601 : ℝ) / 40804))^1 * (((13005 : ℝ) / 163216) - t^2)^4 + ((14189644823982650852548124539966943 : ℝ) / 7555225832259171796800000) * (t^2 - ((2601 : ℝ) / 40804))^2 * (((13005 : ℝ) / 163216) - t^2)^3 + ((40710481286465893593233613602296871 : ℝ) / 30220903329036687187200000) * (t^2 - ((2601 : ℝ) / 40804))^3 * (((13005 : ℝ) / 163216) - t^2)^2 + ((105210328750962533321413241114761199 : ℝ) / 241767226632293497497600000) * (t^2 - ((2601 : ℝ) / 40804))^4 * (((13005 : ℝ) / 163216) - t^2)^1 + ((49856369245125519114777363876920587 : ℝ) / 967068906529173989990400000) * (t^2 - ((2601 : ℝ) / 40804))^5 * (((13005 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 40804) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((13005 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign6 (t : ℝ) (hl : ((13005 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((28611 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((49856369245125519114777363876920587 : ℝ) / 30220903329036687187200000) * (t^2 - ((13005 : ℝ) / 163216))^0 * (((28611 : ℝ) / 326432) - t^2)^5 + ((327004223673032653436007493694764009 : ℝ) / 60441806658073374374400000) * (t^2 - ((13005 : ℝ) / 163216))^1 * (((28611 : ℝ) / 326432) - t^2)^4 + ((2113465294805724902530293744822329 : ℝ) / 345381752331847853568000) * (t^2 - ((13005 : ℝ) / 163216))^2 * (((28611 : ℝ) / 326432) - t^2)^3 + ((12882655180167620185794978846517393 : ℝ) / 4835344532645869949952000) * (t^2 - ((13005 : ℝ) / 163216))^3 * (((28611 : ℝ) / 326432) - t^2)^2 + ((178403343148293111656681741841935543 : ℝ) / 483534453264586994995200000) * (t^2 - ((13005 : ℝ) / 163216))^4 * (((28611 : ℝ) / 326432) - t^2)^1 + ((60442009278058672905087213011597333 : ℝ) / 967068906529173989990400000) * (t^2 - ((13005 : ℝ) / 163216))^5 * (((28611 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((13005 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((28611 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign7 (t : ℝ) (hl : ((28611 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((60442009278058672905087213011597333 : ℝ) / 967068906529173989990400000) * (t^2 - ((28611 : ℝ) / 326432))^0 * (((7803 : ℝ) / 81608) - t^2)^5 + ((61903351621000126434377161608025561 : ℝ) / 241767226632293497497600000) * (t^2 - ((28611 : ℝ) / 326432))^1 * (((7803 : ℝ) / 81608) - t^2)^4 + ((66867434899474411464236763134262601 : ℝ) / 30220903329036687187200000) * (t^2 - ((28611 : ℝ) / 326432))^2 * (((7803 : ℝ) / 81608) - t^2)^3 + ((45417841108372960693401605959634617 : ℝ) / 7555225832259171796800000) * (t^2 - ((28611 : ℝ) / 326432))^3 * (((7803 : ℝ) / 81608) - t^2)^2 + ((3290834536886510423506766044526671 : ℝ) / 539658988018512271200000) * (t^2 - ((28611 : ℝ) / 326432))^4 * (((7803 : ℝ) / 81608) - t^2)^1 + ((1987700824501562155430679144548741 : ℝ) / 944403229032396474600000) * (t^2 - ((28611 : ℝ) / 326432))^5 * (((7803 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((28611 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign8 (t : ℝ) (hl : ((7803 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 20402)) : f t ≤ 0 := by
  have heq : -(f t) = ((1987700824501562155430679144548741 : ℝ) / 967068906529173989990400000) * (t^2 - ((7803 : ℝ) / 81608))^0 * (((2601 : ℝ) / 20402) - t^2)^5 + ((6664169713583370230304904075507957 : ℝ) / 241767226632293497497600000) * (t^2 - ((7803 : ℝ) / 81608))^1 * (((2601 : ℝ) / 20402) - t^2)^4 + ((3970126661813281279797679744460017 : ℝ) / 30220903329036687187200000) * (t^2 - ((7803 : ℝ) / 81608))^2 * (((2601 : ℝ) / 20402) - t^2)^3 + ((2016016643346537089686087784792461 : ℝ) / 7555225832259171796800000) * (t^2 - ((7803 : ℝ) / 81608))^3 * (((2601 : ℝ) / 20402) - t^2)^2 + ((901855536531450213308882670857161 : ℝ) / 3777612916129585898400000) * (t^2 - ((7803 : ℝ) / 81608))^4 * (((2601 : ℝ) / 20402) - t^2)^1 + ((10369316215870562539639063913879 : ℝ) / 134914747004628067800000) * (t^2 - ((7803 : ℝ) / 81608))^5 * (((2601 : ℝ) / 20402) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 20402) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign9 (t : ℝ) (hl : ((2601 : ℝ) / 20402) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 10201)) : f t ≤ 0 := by
  have heq : -(f t) = ((10369316215870562539639063913879 : ℝ) / 138152700932739141427200000) * (t^2 - ((2601 : ℝ) / 20402))^0 * (((2601 : ℝ) / 10201) - t^2)^5 + ((57048425077868639445497094629479 : ℝ) / 60441806658073374374400000) * (t^2 - ((2601 : ℝ) / 20402))^1 * (((2601 : ℝ) / 10201) - t^2)^4 + ((129413310432423573673840125054061 : ℝ) / 30220903329036687187200000) * (t^2 - ((2601 : ℝ) / 20402))^2 * (((2601 : ℝ) / 10201) - t^2)^3 + ((7806086314374453473141291672579 : ℝ) / 944403229032396474600000) * (t^2 - ((2601 : ℝ) / 20402))^3 * (((2601 : ℝ) / 10201) - t^2)^2 + ((84917555782192336844294198497 : ℝ) / 14756300453631194915625) * (t^2 - ((2601 : ℝ) / 20402))^4 * (((2601 : ℝ) / 10201) - t^2)^1 + ((875540125574711374725929 : ℝ) / 14756300453631194915625) * (t^2 - ((2601 : ℝ) / 20402))^5 * (((2601 : ℝ) / 10201) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 20402) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 10201) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma f_sign (t : ℝ) (ht : |t| ≤ ((51 : ℝ) / 101)) : f t ≤ 0 := by
  have hlo : 0 ≤ t^2 := sq_nonneg _
  have hhi : t^2 ≤ ((2601 : ℝ) / 10201) := by rw [← sq_abs]; nlinarith [abs_nonneg t]

  by_cases h0 : t^2 ≤ ((2601 : ℝ) / 326432)
  · exact sign0 t (by linarith) h0
  ·
    by_cases h1 : t^2 ≤ ((7803 : ℝ) / 652864)
    · exact sign1 t (by linarith) h1
    ·
      by_cases h2 : t^2 ≤ ((2601 : ℝ) / 163216)
      · exact sign2 t (by linarith) h2
      ·
        by_cases h3 : t^2 ≤ ((2601 : ℝ) / 81608)
        · exact sign3 t (by linarith) h3
        ·
          by_cases h4 : t^2 ≤ ((2601 : ℝ) / 40804)
          · exact sign4 t (by linarith) h4
          ·
            by_cases h5 : t^2 ≤ ((13005 : ℝ) / 163216)
            · exact sign5 t (by linarith) h5
            ·
              by_cases h6 : t^2 ≤ ((28611 : ℝ) / 326432)
              · exact sign6 t (by linarith) h6
              ·
                by_cases h7 : t^2 ≤ ((7803 : ℝ) / 81608)
                · exact sign7 t (by linarith) h7
                ·
                  by_cases h8 : t^2 ≤ ((2601 : ℝ) / 20402)
                  · exact sign8 t (by linarith) h8
                  ·
                    exact sign9 t (by linarith) (by linarith)
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 29 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (f : ℝ → ℝ) (c : ℝ) (cap : ℕ) (hc : 0 < c)
    (hoff : ∀ i j, i ≠ j → f (∑ a, u i a * u j a) ≤ 0)
    (hlo : c * (N : ℝ)^2 ≤ ∑ i, ∑ j, f (∑ a, u i a * u j a))
    (hval : f 1 ≤ c * cap) : N ≤ cap := by
  classical
  have hup : (∑ i, ∑ j, f (∑ a, u i a * u j a)) ≤ (N : ℝ)*f 1 := by
    calc
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i=j then f 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : i=j
        · subst j
          simp only [if_true]
          have h1 : ∑ a, u i a * u i a = 1 := by simpa only [← pow_two] using hu i
          rw [h1]
        · simp only [h, if_false]
          exact hoff i j h
      _ = _ := by simp [mul_comm]
  have h := hlo.trans (hup.trans (mul_le_mul_of_nonneg_left hval (by positivity)))
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcN : 0 < c*(N : ℝ) := mul_pos hc hNp
    have h' : c*(N : ℝ)*(N : ℝ) ≤ c*(N : ℝ)*(cap : ℝ) := by nlinarith only [h]
    exact_mod_cast (le_of_mul_le_mul_left h' hcN)


theorem raw_cap (N : ℕ) (u : Fin N → Fin 29 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 548890 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((101 : ℝ) / 100)) (by norm_num : ((101 : ℝ) / 100) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 548890 (by norm_num)
  · intro i j hij
    apply f_sign
    have h := hcorr i j hij
    norm_num at h ⊢
    exact h
  · let u := v
    have hu := hv
    change _ ≤ ∑ i : Fin N, ∑ j : Fin N, f (∑ a, u i a * u j a)
    unfold f
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ ((6098177 : ℝ) / 700000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((4999171 : ℝ) / 200000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((6305316193 : ℝ) / 179200000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((21924081993 : ℝ) / 870400000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ ((3705021999 : ℝ) / 3481600000) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [f, G2 , G4 , G6 , G8 , G10]
end JointDZ.D29
