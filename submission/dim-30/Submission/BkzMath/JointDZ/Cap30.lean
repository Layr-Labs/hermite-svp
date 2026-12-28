import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D30
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 30 → ℝ) : MP 30 := C (30 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 30 → ℝ) : MP 30 := -(C (-1 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (30 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 30 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (30 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 30 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 30 → ℝ) : C (30 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 30 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 30 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 30 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 30 → ℝ) : MP 30 := C (1088 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 4) + C (-192 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 30 → ℝ) : MP 30 := -(C (-192 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (1088 : ℝ) * t ^ 4 + (-192 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 30 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (1088 : ℝ) 0 4).add (radial_term_hom u (-192 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0))
lemma H4_lap (u : Fin 30 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 30 → ℝ) : C (1088 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 30 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 30 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 1088 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 30 → ℝ) : MP 30 := C (15504 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 6) + C (-6120 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 4) + C (510 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 30 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 30 → ℝ) : MP 30 := -(C (-6120 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 4)) + -(C (510 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (15504 : ℝ) * t ^ 6 + (-6120 : ℝ) * t ^ 4 + (510 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 30 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (15504 : ℝ) 0 6).add (radial_term_hom u (-6120 : ℝ) 1 4)).add (radial_term_hom u (510 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0))
lemma H6_lap (u : Fin 30 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 30 → ℝ) : C (15504 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 30 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 30 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 15504 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 30 → ℝ) : MP 30 := C (21888 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 8) + C (-14592 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 6) + C (2736 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 4) + C (-144 : ℝ) * (radiusSq 30 ^ 3 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 30 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 30 → ℝ) : MP 30 := -(C (-14592 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 6)) + -(C (2736 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 4)) + -(C (-144 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 30 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (21888 : ℝ) * t ^ 8 + (-14592 : ℝ) * t ^ 6 + (2736 : ℝ) * t ^ 4 + (-144 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 30 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (21888 : ℝ) 0 8).add (radial_term_hom u (-14592 : ℝ) 1 6)).add (radial_term_hom u (2736 : ℝ) 2 4)).add (radial_term_hom u (-144 : ℝ) 3 2)).add (radial_term_hom u (1 : ℝ) 4 0))
lemma H8_lap (u : Fin 30 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 30 → ℝ) : C (21888 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 30 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 30 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 21888 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 30 → ℝ) : MP 30 := C (1230592 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 10) + C (-1203840 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 8) + C (383040 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 6) + C (-45600 : ℝ) * (radiusSq 30 ^ 3 * linear u ^ 4) + C (1710 : ℝ) * (radiusSq 30 ^ 4 * linear u ^ 2) + C (-9 : ℝ) * (radiusSq 30 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 30 → ℝ) : MP 30 := -(C (-1203840 : ℝ) * (radiusSq 30 ^ 0 * linear u ^ 8)) + -(C (383040 : ℝ) * (radiusSq 30 ^ 1 * linear u ^ 6)) + -(C (-45600 : ℝ) * (radiusSq 30 ^ 2 * linear u ^ 4)) + -(C (1710 : ℝ) * (radiusSq 30 ^ 3 * linear u ^ 2)) + -(C (-9 : ℝ) * (radiusSq 30 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1230592 : ℝ) * t ^ 10 + (-1203840 : ℝ) * t ^ 8 + (383040 : ℝ) * t ^ 6 + (-45600 : ℝ) * t ^ 4 + (1710 : ℝ) * t ^ 2 + (-9 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 30 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (1230592 : ℝ) 0 10).add (radial_term_hom u (-1203840 : ℝ) 1 8)).add (radial_term_hom u (383040 : ℝ) 2 6)).add (radial_term_hom u (-45600 : ℝ) 3 4)).add (radial_term_hom u (1710 : ℝ) 4 2)).add (radial_term_hom u (-9 : ℝ) 5 0))
lemma H10_lap (u : Fin 30 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 30 → ℝ) : C (1230592 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 30 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 30 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1230592 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((1155583 : ℝ) / 116000) * G2 t + ((893650589 : ℝ) / 89900000) * G4 t + ((194707511 : ℝ) / 22475000) * G6 t + ((6313311209 : ℝ) / 197780000) * G8 t + ((7906483451 : ℝ) / 7317860000) * G10 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((1101688967386185880933709010201214976 : ℝ) / 136114967442365011796540625) * (t^2 - (0 : ℝ))^0 * (((2601 : ℝ) / 326432) - t^2)^5 + ((3499134845404747610049503062024388608 : ℝ) / 136114967442365011796540625) * (t^2 - (0 : ℝ))^1 * (((2601 : ℝ) / 326432) - t^2)^4 + ((4092646297530154455030208963197157376 : ℝ) / 136114967442365011796540625) * (t^2 - (0 : ℝ))^2 * (((2601 : ℝ) / 326432) - t^2)^3 + ((6656456674612274161813531142856704 : ℝ) / 426692687907100350459375) * (t^2 - (0 : ℝ))^3 * (((2601 : ℝ) / 326432) - t^2)^2 + ((467258641919756874284139563295072256 : ℝ) / 136114967442365011796540625) * (t^2 - (0 : ℝ))^4 * (((2601 : ℝ) / 326432) - t^2)^1 + ((38868406956926723342268775474169144 : ℝ) / 136114967442365011796540625) * (t^2 - (0 : ℝ))^5 * (((2601 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((2601 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 652864)) : f t ≤ 0 := by
  have heq : -(f t) = ((1243789022621655146952600815173412608 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 326432))^0 * (((7803 : ℝ) / 652864) - t^2)^5 + ((1852279398946303613598273101079438464 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 326432))^1 * (((7803 : ℝ) / 652864) - t^2)^4 + ((115700818301104536104251741645155712 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 326432))^2 * (((7803 : ℝ) / 652864) - t^2)^3 + ((1122176119940115018421887632144827456 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 326432))^3 * (((7803 : ℝ) / 652864) - t^2)^2 + ((107109647509028880448274086030133488 : ℝ) / 4693619566978103855053125) * (t^2 - ((2601 : ℝ) / 326432))^4 * (((7803 : ℝ) / 652864) - t^2)^1 + ((1491033124525071164798871053844575272 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 326432))^5 * (((7803 : ℝ) / 652864) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 652864) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((7803 : ℝ) / 652864) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((1491033124525071164798871053844575272 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 652864))^0 * (((2601 : ℝ) / 163216) - t^2)^5 + ((11804151467488874114988762043571881568 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 652864))^1 * (((2601 : ℝ) / 163216) - t^2)^4 + ((7182812575769652269275428365387373824 : ℝ) / 27222993488473002359308125) * (t^2 - ((7803 : ℝ) / 652864))^2 * (((2601 : ℝ) / 163216) - t^2)^3 + ((51351691197061177966337994481816923136 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 652864))^3 * (((2601 : ℝ) / 163216) - t^2)^2 + ((34740486638650157818155250191838889984 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 652864))^4 * (((2601 : ℝ) / 163216) - t^2)^1 + ((8989559002200330828766737282607931392 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 652864))^5 * (((2601 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 652864) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((2601 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((8778866213086260574967516877546808 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 163216))^0 * (((2601 : ℝ) / 81608) - t^2)^5 + ((83766629394929335397018975876799536 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 163216))^1 * (((2601 : ℝ) / 81608) - t^2)^4 + ((282986209581102469922531461927678144 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 163216))^2 * (((2601 : ℝ) / 81608) - t^2)^3 + ((81750514181389224769190056029039488 : ℝ) / 27222993488473002359308125) * (t^2 - ((2601 : ℝ) / 163216))^3 * (((2601 : ℝ) / 81608) - t^2)^2 + ((263955638929097924752831363835076992 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 163216))^4 * (((2601 : ℝ) / 81608) - t^2)^1 + ((63020539148303776769591821994706688 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 163216))^5 * (((2601 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((2601 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 40804)) : f t ≤ 0 := by
  have heq : -(f t) = ((1969391848384493024049744437334584 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 81608))^0 * (((2601 : ℝ) / 40804) - t^2)^5 + ((1185786390245343187608564210938768 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 81608))^1 * (((2601 : ℝ) / 40804) - t^2)^4 + ((30372608521149194080597261501954496 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 81608))^2 * (((2601 : ℝ) / 40804) - t^2)^3 + ((2725964323013308390789667710761856 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 81608))^3 * (((2601 : ℝ) / 40804) - t^2)^2 + ((1167914814642073950302661979150976 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 81608))^4 * (((2601 : ℝ) / 40804) - t^2)^1 + ((179893655603992177984224722513152 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 81608))^5 * (((2601 : ℝ) / 40804) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 40804) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign5 (t : ℝ) (hl : ((2601 : ℝ) / 40804) ≤ t^2) (hh : t^2 ≤ ((13005 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((5756596979327749695495191120420864 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 40804))^0 * (((13005 : ℝ) / 163216) - t^2)^5 + ((24487840310684939511371341736740864 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 40804))^1 * (((13005 : ℝ) / 163216) - t^2)^4 + ((39211324413341736045903591897070592 : ℝ) / 12374087949305910163321875) * (t^2 - ((2601 : ℝ) / 40804))^2 * (((13005 : ℝ) / 163216) - t^2)^3 + ((320162466814532714963784208447403776 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 40804))^3 * (((13005 : ℝ) / 163216) - t^2)^2 + ((108725678043515005209601309939206752 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 40804))^4 * (((13005 : ℝ) / 163216) - t^2)^1 + ((13663127857704879538349690956461208 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 40804))^5 * (((13005 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 40804) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((13005 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign6 (t : ℝ) (hl : ((13005 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((28611 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((437220091446556145227190110606758656 : ℝ) / 136114967442365011796540625) * (t^2 - ((13005 : ℝ) / 163216))^0 * (((28611 : ℝ) / 326432) - t^2)^5 + ((1539539837152931005850304870523381888 : ℝ) / 136114967442365011796540625) * (t^2 - ((13005 : ℝ) / 163216))^1 * (((28611 : ℝ) / 326432) - t^2)^4 + ((1961086699886334487200325402067451776 : ℝ) / 136114967442365011796540625) * (t^2 - ((13005 : ℝ) / 163216))^2 * (((28611 : ℝ) / 326432) - t^2)^3 + ((1071982160058170128820256746744876096 : ℝ) / 136114967442365011796540625) * (t^2 - ((13005 : ℝ) / 163216))^3 * (((28611 : ℝ) / 326432) - t^2)^2 + ((233997979600437420024609371819704816 : ℝ) / 136114967442365011796540625) * (t^2 - ((13005 : ℝ) / 163216))^4 * (((28611 : ℝ) / 326432) - t^2)^1 + ((664574143519983823993354922647064 : ℝ) / 4390805401366613283759375) * (t^2 - ((13005 : ℝ) / 163216))^5 * (((28611 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((13005 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((28611 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign7 (t : ℝ) (hl : ((28611 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((59823 : ℝ) / 652864)) : f t ≤ 0 := by
  have heq : -(f t) = ((21266372592639482367787357524706048 : ℝ) / 4390805401366613283759375) * (t^2 - ((28611 : ℝ) / 326432))^0 * (((59823 : ℝ) / 652864) - t^2)^5 + ((1200463954181680930116810675378879104 : ℝ) / 136114967442365011796540625) * (t^2 - ((28611 : ℝ) / 326432))^1 * (((59823 : ℝ) / 652864) - t^2)^4 + ((32598142144462333094180556991372928 : ℝ) / 4693619566978103855053125) * (t^2 - ((28611 : ℝ) / 326432))^2 * (((59823 : ℝ) / 652864) - t^2)^3 + ((2453389693903362390709839771713194816 : ℝ) / 136114967442365011796540625) * (t^2 - ((28611 : ℝ) / 326432))^3 * (((59823 : ℝ) / 652864) - t^2)^2 + ((3576969068903346216748087035072188432 : ℝ) / 136114967442365011796540625) * (t^2 - ((28611 : ℝ) / 326432))^4 * (((59823 : ℝ) / 652864) - t^2)^1 + ((138867101646038826346937414488383512 : ℝ) / 12374087949305910163321875) * (t^2 - ((28611 : ℝ) / 326432))^5 * (((59823 : ℝ) / 652864) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((28611 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((59823 : ℝ) / 652864) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign8 (t : ℝ) (hl : ((59823 : ℝ) / 652864) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((138867101646038826346937414488383512 : ℝ) / 12374087949305910163321875) * (t^2 - ((59823 : ℝ) / 652864))^0 * (((7803 : ℝ) / 81608) - t^2)^5 + ((11698412112160924681415028558649997888 : ℝ) / 136114967442365011796540625) * (t^2 - ((59823 : ℝ) / 652864))^1 * (((7803 : ℝ) / 81608) - t^2)^4 + ((6987832373386735249875521173204886528 : ℝ) / 27222993488473002359308125) * (t^2 - ((59823 : ℝ) / 652864))^2 * (((7803 : ℝ) / 81608) - t^2)^3 + ((50130783836064624667878638385574322176 : ℝ) / 136114967442365011796540625) * (t^2 - ((59823 : ℝ) / 652864))^3 * (((7803 : ℝ) / 81608) - t^2)^2 + ((34599795035871487229076082952405417984 : ℝ) / 136114967442365011796540625) * (t^2 - ((59823 : ℝ) / 652864))^4 * (((7803 : ℝ) / 81608) - t^2)^1 + ((318521313703894268956502212722556928 : ℝ) / 4693619566978103855053125) * (t^2 - ((59823 : ℝ) / 652864))^5 * (((7803 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((59823 : ℝ) / 652864) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign9 (t : ℝ) (hl : ((7803 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 20402)) : f t ≤ 0 := by
  have heq : -(f t) = ((9720499075436226469619818503496 : ℝ) / 4693619566978103855053125) * (t^2 - ((7803 : ℝ) / 81608))^0 * (((2601 : ℝ) / 20402) - t^2)^5 + ((4238035708514713231067710082510176 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 81608))^1 * (((2601 : ℝ) / 20402) - t^2)^4 + ((22146449404346436601518491920070144 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 81608))^2 * (((2601 : ℝ) / 20402) - t^2)^3 + ((47355084946337104487892919909405952 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 81608))^3 * (((2601 : ℝ) / 20402) - t^2)^2 + ((43669770906026282842933958014782976 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 81608))^4 * (((2601 : ℝ) / 20402) - t^2)^1 + ((14324018855601133055341530055940096 : ℝ) / 136114967442365011796540625) * (t^2 - ((7803 : ℝ) / 81608))^5 * (((2601 : ℝ) / 20402) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 20402) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign10 (t : ℝ) (hl : ((2601 : ℝ) / 20402) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 10201)) : f t ≤ 0 := by
  have heq : -(f t) = ((13988299663672981499356962945254 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 20402))^0 * (((2601 : ℝ) / 10201) - t^2)^5 + ((179122448990159370128713300136104 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 20402))^1 * (((2601 : ℝ) / 10201) - t^2)^4 + ((28458526419705492598563866896312 : ℝ) / 4693619566978103855053125) * (t^2 - ((2601 : ℝ) / 20402))^2 * (((2601 : ℝ) / 10201) - t^2)^3 + ((1612313135867558347669585016043236 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 20402))^3 * (((2601 : ℝ) / 10201) - t^2)^2 + ((1133133369046433261452508045714554 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 20402))^4 * (((2601 : ℝ) / 10201) - t^2)^1 + ((8076916428572742654208875236 : ℝ) / 136114967442365011796540625) * (t^2 - ((2601 : ℝ) / 20402))^5 * (((2601 : ℝ) / 10201) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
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
                by_cases h7 : t^2 ≤ ((59823 : ℝ) / 652864)
                · exact sign7 t (by linarith) h7
                ·
                  by_cases h8 : t^2 ≤ ((7803 : ℝ) / 81608)
                  · exact sign8 t (by linarith) h8
                  ·
                    by_cases h9 : t^2 ≤ ((2601 : ℝ) / 20402)
                    · exact sign9 t (by linarith) h9
                    ·
                      exact sign10 t (by linarith) (by linarith)
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 30 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


theorem raw_cap (N : ℕ) (u : Fin N → Fin 30 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 805888 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((101 : ℝ) / 100)) (by norm_num : ((101 : ℝ) / 100) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 805888 (by norm_num)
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
    have hg1 : 0 ≤ ((1155583 : ℝ) / 116000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((893650589 : ℝ) / 89900000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((194707511 : ℝ) / 22475000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((6313311209 : ℝ) / 197780000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ ((7906483451 : ℝ) / 7317860000) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [f, G2 , G4 , G6 , G8 , G10]
end JointDZ.D30
