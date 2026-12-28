import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D31
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 31 → ℝ) : MP 31 := C (31 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 31 → ℝ) : MP 31 := -(C (-1 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (31 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 31 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (31 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 31 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 31 → ℝ) : C (31 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 31 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 31 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 31 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 31 → ℝ) : MP 31 := C (385 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 4) + C (-66 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 31 → ℝ) : MP 31 := -(C (-66 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (385 : ℝ) * t ^ 4 + (-66 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 31 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (385 : ℝ) 0 4).add (radial_term_hom u (-66 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 31 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 31 → ℝ) : C (385 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 31 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 31 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 385 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 31 → ℝ) : MP 31 := C (3367 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 6) + C (-1295 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 4) + C (105 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 31 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 31 → ℝ) : MP 31 := -(C (-1295 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 4)) + -(C (105 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (3367 : ℝ) * t ^ 6 + (-1295 : ℝ) * t ^ 4 + (105 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 31 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (3367 : ℝ) 0 6).add (radial_term_hom u (-1295 : ℝ) 1 4)).add (radial_term_hom u (105 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 31 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 31 → ℝ) : C (3367 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 31 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 31 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 3367 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 31 → ℝ) : MP 31 := C (848003 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 8) + C (-552188 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 6) + C (101010 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 4) + C (-5180 : ℝ) * (radiusSq 31 ^ 3 * linear u ^ 2) + C (35 : ℝ) * (radiusSq 31 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 31 → ℝ) : MP 31 := -(C (-552188 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 6)) + -(C (101010 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 4)) + -(C (-5180 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 2)) + -(C (35 : ℝ) * (radiusSq 31 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (848003 : ℝ) * t ^ 8 + (-552188 : ℝ) * t ^ 6 + (101010 : ℝ) * t ^ 4 + (-5180 : ℝ) * t ^ 2 + (35 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 31 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (848003 : ℝ) 0 8).add (radial_term_hom u (-552188 : ℝ) 1 6)).add (radial_term_hom u (101010 : ℝ) 2 4)).add (radial_term_hom u (-5180 : ℝ) 3 2)).add (radial_term_hom u (35 : ℝ) 4 0))
lemma H8_lap (u : Fin 31 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 31 → ℝ) : C (848003 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 31 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 31 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 848003 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def H10 (u : Fin 31 → ℝ) : MP 31 := C (1077193 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 10) + C (-1031355 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 8) + C (320866 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 6) + C (-37310 : ℝ) * (radiusSq 31 ^ 3 * linear u ^ 4) + C (1365 : ℝ) * (radiusSq 31 ^ 4 * linear u ^ 2) + C (-7 : ℝ) * (radiusSq 31 ^ 5 * linear u ^ 0)
noncomputable def H10rem (u : Fin 31 → ℝ) : MP 31 := -(C (-1031355 : ℝ) * (radiusSq 31 ^ 0 * linear u ^ 8)) + -(C (320866 : ℝ) * (radiusSq 31 ^ 1 * linear u ^ 6)) + -(C (-37310 : ℝ) * (radiusSq 31 ^ 2 * linear u ^ 4)) + -(C (1365 : ℝ) * (radiusSq 31 ^ 3 * linear u ^ 2)) + -(C (-7 : ℝ) * (radiusSq 31 ^ 4 * linear u ^ 0))
noncomputable def G10 (t : ℝ) : ℝ := (1077193 : ℝ) * t ^ 10 + (-1031355 : ℝ) * t ^ 8 + (320866 : ℝ) * t ^ 6 + (-37310 : ℝ) * t ^ 4 + (1365 : ℝ) * t ^ 2 + (-7 : ℝ) * t ^ 0
lemma H10_hom (u : Fin 31 → ℝ) : (H10 u).IsHomogeneous 10 := by
  unfold H10
  exact ((((((radial_term_hom u (1077193 : ℝ) 0 10).add (radial_term_hom u (-1031355 : ℝ) 1 8)).add (radial_term_hom u (320866 : ℝ) 2 6)).add (radial_term_hom u (-37310 : ℝ) 3 4)).add (radial_term_hom u (1365 : ℝ) 4 2)).add (radial_term_hom u (-7 : ℝ) 5 0))
lemma H10_lap (u : Fin 31 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H10 u) = 0 := by
  unfold H10
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H10_decomp (u : Fin 31 → ℝ) : C (1077193 : ℝ) * (linear u) ^ 10 = H10 u + radiusSq 31 * H10rem u := by
  unfold H10 H10rem
  ring
lemma H10_eval (u v : Fin 31 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H10 u).eval v = G10 (∑ i, u i * v i) := by
  simp [H10, G10, eval_radius v hv, eval_linear]
lemma G10_nonneg {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H10 (u i)) (fun i => H10rem (u i)) 1077193 (by norm_num)
    (fun i => H10_hom (u i)) (fun i => H10_lap (u i) (hu i)) (fun i => H10_decomp (u i))
  simpa only [H10_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((11997993 : ℝ) / 1000000) * G2 t + ((240805993 : ℝ) / 6400000) * G4 t + ((12277192229 : ℝ) / 217600000) * G6 t + ((703777051 : ℝ) / 576000000) * G8 t + ((63290717403 : ℝ) / 33075200000) * G10 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((71303168543530006364944507048035328 : ℝ) / 5407130094794859279796875) * (t^2 - (0 : ℝ))^0 * (((2601 : ℝ) / 326432) - t^2)^5 + ((228140488500289568582946937132619936 : ℝ) / 5407130094794859279796875) * (t^2 - (0 : ℝ))^1 * (((2601 : ℝ) / 326432) - t^2)^4 + ((269602168217042153240489321456574874 : ℝ) / 5407130094794859279796875) * (t^2 - (0 : ℝ))^2 * (((2601 : ℝ) / 326432) - t^2)^3 + ((2271762667230546819711070643770195957 : ℝ) / 86514081516717748476750000) * (t^2 - (0 : ℝ))^3 * (((2601 : ℝ) / 326432) - t^2)^2 + ((32610386415281609919896448835347738437 : ℝ) / 5536901217069935902512000000) * (t^2 - (0 : ℝ))^4 * (((2601 : ℝ) / 326432) - t^2)^1 + ((85675756258716524499514086232287591281 : ℝ) / 177180838946237948880384000000) * (t^2 - (0 : ℝ))^5 * (((2601 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((2601 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((13005 : ℝ) / 1305728)) : f t ≤ 0 := by
  have heq : -(f t) = ((85675756258716524499514086232287591281 : ℝ) / 173028163033435496953500000) * (t^2 - ((2601 : ℝ) / 326432))^0 * (((13005 : ℝ) / 1305728) - t^2)^5 + ((1098361541178901595051165793076062152041 : ℝ) / 692112652133741987814000000) * (t^2 - ((2601 : ℝ) / 326432))^1 * (((13005 : ℝ) / 1305728) - t^2)^4 + ((2600430850693530331456533490945353270253 : ℝ) / 1384225304267483975628000000) * (t^2 - ((2601 : ℝ) / 326432))^2 * (((13005 : ℝ) / 1305728) - t^2)^3 + ((5759532909615144516514694735910859465729 : ℝ) / 5536901217069935902512000000) * (t^2 - ((2601 : ℝ) / 326432))^3 * (((13005 : ℝ) / 1305728) - t^2)^2 + ((14045770396412487659741253374508242106853 : ℝ) / 44295209736559487220096000000) * (t^2 - ((2601 : ℝ) / 326432))^4 * (((13005 : ℝ) / 1305728) - t^2)^1 + ((11284232019529046242541300009746410910661 : ℝ) / 177180838946237948880384000000) * (t^2 - ((2601 : ℝ) / 326432))^5 * (((13005 : ℝ) / 1305728) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((13005 : ℝ) / 1305728) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((13005 : ℝ) / 1305728) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 652864)) : f t ≤ 0 := by
  have heq : -(f t) = ((11284232019529046242541300009746410910661 : ℝ) / 177180838946237948880384000000) * (t^2 - ((13005 : ℝ) / 1305728))^0 * (((7803 : ℝ) / 652864) - t^2)^5 + ((28329619304820255893223993299715570339599 : ℝ) / 88590419473118974440192000000) * (t^2 - ((13005 : ℝ) / 1305728))^1 * (((7803 : ℝ) / 652864) - t^2)^4 + ((23276210150455858639800265494342523988809 : ℝ) / 22147604868279743610048000000) * (t^2 - ((13005 : ℝ) / 1305728))^2 * (((7803 : ℝ) / 652864) - t^2)^3 + ((20457485829003796800783048705050089338911 : ℝ) / 11073802434139871805024000000) * (t^2 - ((13005 : ℝ) / 1305728))^3 * (((7803 : ℝ) / 652864) - t^2)^2 + ((16643784193778253245338727693492434660537 : ℝ) / 11073802434139871805024000000) * (t^2 - ((13005 : ℝ) / 1305728))^4 * (((7803 : ℝ) / 652864) - t^2)^1 + ((2494221351112238488706017222674941610403 : ℝ) / 5536901217069935902512000000) * (t^2 - ((13005 : ℝ) / 1305728))^5 * (((7803 : ℝ) / 652864) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((13005 : ℝ) / 1305728) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 652864) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((7803 : ℝ) / 652864) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((2494221351112238488706017222674941610403 : ℝ) / 177180838946237948880384000000) * (t^2 - ((7803 : ℝ) / 652864))^0 * (((2601 : ℝ) / 163216) - t^2)^5 + ((5192384018226331021312882661657922373877 : ℝ) / 44295209736559487220096000000) * (t^2 - ((7803 : ℝ) / 652864))^1 * (((2601 : ℝ) / 163216) - t^2)^4 + ((2052171341649063082532591097779240865239 : ℝ) / 5536901217069935902512000000) * (t^2 - ((7803 : ℝ) / 652864))^2 * (((2601 : ℝ) / 163216) - t^2)^3 + ((752794866854963608100216409186400962989 : ℝ) / 1384225304267483975628000000) * (t^2 - ((7803 : ℝ) / 652864))^3 * (((2601 : ℝ) / 163216) - t^2)^2 + ((259180806788907097215858678619056701759 : ℝ) / 692112652133741987814000000) * (t^2 - ((7803 : ℝ) / 652864))^4 * (((2601 : ℝ) / 163216) - t^2)^1 + ((679154163170575509614678632854035017 : ℝ) / 6921126521337419878140000) * (t^2 - ((7803 : ℝ) / 652864))^5 * (((2601 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 652864) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((2601 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((679154163170575509614678632854035017 : ℝ) / 7087233557849517955215360000) * (t^2 - ((2601 : ℝ) / 163216))^0 * (((2601 : ℝ) / 81608) - t^2)^5 + ((82645272596351298146657733457357591933 : ℝ) / 88590419473118974440192000000) * (t^2 - ((2601 : ℝ) / 163216))^1 * (((2601 : ℝ) / 81608) - t^2)^4 + ((70835889718485275871875087666173343381 : ℝ) / 22147604868279743610048000000) * (t^2 - ((2601 : ℝ) / 163216))^2 * (((2601 : ℝ) / 81608) - t^2)^3 + ((51621868943450135688825972741477261037 : ℝ) / 11073802434139871805024000000) * (t^2 - ((2601 : ℝ) / 163216))^3 * (((2601 : ℝ) / 81608) - t^2)^2 + ((33543926046079604150684435389149021317 : ℝ) / 11073802434139871805024000000) * (t^2 - ((2601 : ℝ) / 163216))^4 * (((2601 : ℝ) / 81608) - t^2)^1 + ((4023847685670013906813673376997339001 : ℝ) / 5536901217069935902512000000) * (t^2 - ((2601 : ℝ) / 163216))^5 * (((2601 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign5 (t : ℝ) (hl : ((2601 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 40804)) : f t ≤ 0 := by
  have heq : -(f t) = ((4023847685670013906813673376997339001 : ℝ) / 177180838946237948880384000000) * (t^2 - ((2601 : ℝ) / 81608))^0 * (((2601 : ℝ) / 40804) - t^2)^5 + ((13406894619485302225760332632905531849 : ℝ) / 88590419473118974440192000000) * (t^2 - ((2601 : ℝ) / 81608))^1 * (((2601 : ℝ) / 40804) - t^2)^4 + ((1571572926106156829566733118573169409 : ℝ) / 4429520973655948722009600000) * (t^2 - ((2601 : ℝ) / 81608))^2 * (((2601 : ℝ) / 40804) - t^2)^3 + ((3911795636733563834865602174342399441 : ℝ) / 11073802434139871805024000000) * (t^2 - ((2601 : ℝ) / 81608))^3 * (((2601 : ℝ) / 40804) - t^2)^2 + ((1694363665037106179148619072429847533 : ℝ) / 11073802434139871805024000000) * (t^2 - ((2601 : ℝ) / 81608))^4 * (((2601 : ℝ) / 40804) - t^2)^1 + ((26430310054545695954628429304102913 : ℝ) / 1107380243413987180502400000) * (t^2 - ((2601 : ℝ) / 81608))^5 * (((2601 : ℝ) / 40804) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 40804) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign6 (t : ℝ) (hl : ((2601 : ℝ) / 40804) ≤ t^2) (hh : t^2 ≤ ((13005 : ℝ) / 163216)) : f t ≤ 0 := by
  have heq : -(f t) = ((26430310054545695954628429304102913 : ℝ) / 34605632606687099390700000) * (t^2 - ((2601 : ℝ) / 40804))^0 * (((13005 : ℝ) / 163216) - t^2)^5 + ((2270182843144748214045645323185589417 : ℝ) / 692112652133741987814000000) * (t^2 - ((2601 : ℝ) / 40804))^1 * (((13005 : ℝ) / 163216) - t^2)^4 + ((1473342141075883208849551935775370149 : ℝ) / 276845060853496795125600000) * (t^2 - ((2601 : ℝ) / 40804))^2 * (((13005 : ℝ) / 163216) - t^2)^3 + ((22286855301212655686689831965029539529 : ℝ) / 5536901217069935902512000000) * (t^2 - ((2601 : ℝ) / 40804))^3 * (((13005 : ℝ) / 163216) - t^2)^2 + ((62177840196417081154276658935629594713 : ℝ) / 44295209736559487220096000000) * (t^2 - ((2601 : ℝ) / 40804))^4 * (((13005 : ℝ) / 163216) - t^2)^1 + ((32262126734571968005007552524450278037 : ℝ) / 177180838946237948880384000000) * (t^2 - ((2601 : ℝ) / 40804))^5 * (((13005 : ℝ) / 163216) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((2601 : ℝ) / 40804) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((13005 : ℝ) / 163216) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign7 (t : ℝ) (hl : ((13005 : ℝ) / 163216) ≤ t^2) (hh : t^2 ≤ ((28611 : ℝ) / 326432)) : f t ≤ 0 := by
  have heq : -(f t) = ((32262126734571968005007552524450278037 : ℝ) / 5536901217069935902512000000) * (t^2 - ((13005 : ℝ) / 163216))^0 * (((28611 : ℝ) / 326432) - t^2)^5 + ((235220540232911195458006652124235791703 : ℝ) / 11073802434139871805024000000) * (t^2 - ((13005 : ℝ) / 163216))^1 * (((28611 : ℝ) / 326432) - t^2)^4 + ((316117223161131103509737360585624871017 : ℝ) / 11073802434139871805024000000) * (t^2 - ((13005 : ℝ) / 163216))^2 * (((28611 : ℝ) / 326432) - t^2)^3 + ((378018046184510708065619609268926550487 : ℝ) / 22147604868279743610048000000) * (t^2 - ((13005 : ℝ) / 163216))^3 * (((28611 : ℝ) / 326432) - t^2)^2 + ((384710329010866517493962699353989360617 : ℝ) / 88590419473118974440192000000) * (t^2 - ((13005 : ℝ) / 163216))^4 * (((28611 : ℝ) / 326432) - t^2)^1 + ((71646056568393826657151486186344728491 : ℝ) / 177180838946237948880384000000) * (t^2 - ((13005 : ℝ) / 163216))^5 * (((28611 : ℝ) / 326432) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((13005 : ℝ) / 163216) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((28611 : ℝ) / 326432) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign8 (t : ℝ) (hl : ((28611 : ℝ) / 326432) ≤ t^2) (hh : t^2 ≤ ((117045 : ℝ) / 1305728)) : f t ≤ 0 := by
  have heq : -(f t) = ((71646056568393826657151486186344728491 : ℝ) / 173028163033435496953500000) * (t^2 - ((28611 : ℝ) / 326432))^0 * (((117045 : ℝ) / 1305728) - t^2)^5 + ((1021730756188112631440861755950639491041 : ℝ) / 692112652133741987814000000) * (t^2 - ((28611 : ℝ) / 326432))^1 * (((117045 : ℝ) / 1305728) - t^2)^4 + ((2773622675569940814527160223289010050983 : ℝ) / 1384225304267483975628000000) * (t^2 - ((28611 : ℝ) / 326432))^2 * (((117045 : ℝ) / 1305728) - t^2)^3 + ((7224380989397757692484551634817645275409 : ℝ) / 5536901217069935902512000000) * (t^2 - ((28611 : ℝ) / 326432))^3 * (((117045 : ℝ) / 1305728) - t^2)^2 + ((19179198414016218214777589279981639514103 : ℝ) / 44295209736559487220096000000) * (t^2 - ((28611 : ℝ) / 326432))^4 * (((117045 : ℝ) / 1305728) - t^2)^1 + ((12362427595832420758349975663673632282381 : ℝ) / 177180838946237948880384000000) * (t^2 - ((28611 : ℝ) / 326432))^5 * (((117045 : ℝ) / 1305728) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((28611 : ℝ) / 326432) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((117045 : ℝ) / 1305728) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign9 (t : ℝ) (hl : ((117045 : ℝ) / 1305728) ≤ t^2) (hh : t^2 ≤ ((59823 : ℝ) / 652864)) : f t ≤ 0 := by
  have heq : -(f t) = ((12362427595832420758349975663673632282381 : ℝ) / 177180838946237948880384000000) * (t^2 - ((117045 : ℝ) / 1305728))^0 * (((59823 : ℝ) / 652864) - t^2)^5 + ((23453741151129667362194699758404882383699 : ℝ) / 88590419473118974440192000000) * (t^2 - ((117045 : ℝ) / 1305728))^1 * (((59823 : ℝ) / 652864) - t^2)^4 + ((13992868280688261702577727737712184457129 : ℝ) / 22147604868279743610048000000) * (t^2 - ((117045 : ℝ) / 1305728))^2 * (((59823 : ℝ) / 652864) - t^2)^3 + ((11240537963278360296681680469977987224331 : ℝ) / 11073802434139871805024000000) * (t^2 - ((117045 : ℝ) / 1305728))^3 * (((59823 : ℝ) / 652864) - t^2)^2 + ((9355460893350238731343064264100442134097 : ℝ) / 11073802434139871805024000000) * (t^2 - ((117045 : ℝ) / 1305728))^4 * (((59823 : ℝ) / 652864) - t^2)^1 + ((1476134162684192486261587146874555186663 : ℝ) / 5536901217069935902512000000) * (t^2 - ((117045 : ℝ) / 1305728))^5 * (((59823 : ℝ) / 652864) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((117045 : ℝ) / 1305728) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((59823 : ℝ) / 652864) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign10 (t : ℝ) (hl : ((59823 : ℝ) / 652864) ≤ t^2) (hh : t^2 ≤ ((7803 : ℝ) / 81608)) : f t ≤ 0 := by
  have heq : -(f t) = ((1476134162684192486261587146874555186663 : ℝ) / 177180838946237948880384000000) * (t^2 - ((59823 : ℝ) / 652864))^0 * (((7803 : ℝ) / 81608) - t^2)^5 + ((1598318943364081070322592867377235708231 : ℝ) / 22147604868279743610048000000) * (t^2 - ((59823 : ℝ) / 652864))^1 * (((7803 : ℝ) / 81608) - t^2)^4 + ((336465780061962340474917445230161215931 : ℝ) / 1384225304267483975628000000) * (t^2 - ((59823 : ℝ) / 652864))^2 * (((7803 : ℝ) / 81608) - t^2)^3 + ((66118439903762736067595558963755299103 : ℝ) / 173028163033435496953500000) * (t^2 - ((59823 : ℝ) / 652864))^3 * (((7803 : ℝ) / 81608) - t^2)^2 + ((12200422657513221900137833556156513459 : ℝ) / 43257040758358874238375000) * (t^2 - ((59823 : ℝ) / 652864))^4 * (((7803 : ℝ) / 81608) - t^2)^1 + ((85598669391410910799702398742151503 : ℝ) / 1081426018958971855959375) * (t^2 - ((59823 : ℝ) / 652864))^5 * (((7803 : ℝ) / 81608) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((59823 : ℝ) / 652864) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((7803 : ℝ) / 81608) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign11 (t : ℝ) (hl : ((7803 : ℝ) / 81608) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 20402)) : f t ≤ 0 := by
  have heq : -(f t) = ((85598669391410910799702398742151503 : ℝ) / 35436167789247589776076800000) * (t^2 - ((7803 : ℝ) / 81608))^0 * (((2601 : ℝ) / 20402) - t^2)^5 + ((1764819488888558257448801540206893679 : ℝ) / 44295209736559487220096000000) * (t^2 - ((7803 : ℝ) / 81608))^1 * (((2601 : ℝ) / 20402) - t^2)^4 + ((1240508599133239764656994525362178151 : ℝ) / 5536901217069935902512000000) * (t^2 - ((7803 : ℝ) / 81608))^2 * (((2601 : ℝ) / 20402) - t^2)^3 + ((688517831599725952206957964389222367 : ℝ) / 1384225304267483975628000000) * (t^2 - ((7803 : ℝ) / 81608))^3 * (((2601 : ℝ) / 20402) - t^2)^2 + ((324226296795883301547928903927790359 : ℝ) / 692112652133741987814000000) * (t^2 - ((7803 : ℝ) / 81608))^4 * (((2601 : ℝ) / 20402) - t^2)^1 + ((26925220472238914563726812571592771 : ℝ) / 173028163033435496953500000) * (t^2 - ((7803 : ℝ) / 81608))^5 * (((2601 : ℝ) / 20402) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
  have ha : 0 ≤ t^2 - ((7803 : ℝ) / 81608) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2601 : ℝ) / 20402) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign12 (t : ℝ) (hl : ((2601 : ℝ) / 20402) ≤ t^2) (hh : t^2 ≤ ((2601 : ℝ) / 10201)) : f t ≤ 0 := by
  have heq : -(f t) = ((26925220472238914563726812571592771 : ℝ) / 177180838946237948880384000000) * (t^2 - ((2601 : ℝ) / 20402))^0 * (((2601 : ℝ) / 10201) - t^2)^5 + ((4590844934343283717700544873184591 : ℝ) / 2331326828239973011584000000) * (t^2 - ((2601 : ℝ) / 20402))^1 * (((2601 : ℝ) / 10201) - t^2)^4 + ((2670748100890648872347106896580313 : ℝ) / 291415853529996626448000000) * (t^2 - ((2601 : ℝ) / 20402))^2 * (((2601 : ℝ) / 10201) - t^2)^3 + ((657298277270034335806729030895297 : ℝ) / 36426981691249578306000000) * (t^2 - ((2601 : ℝ) / 20402))^3 * (((2601 : ℝ) / 10201) - t^2)^2 + ((14523076582979627319557225365433 : ℝ) / 1138343177851549322062500) * (t^2 - ((2601 : ℝ) / 20402))^4 * (((2601 : ℝ) / 10201) - t^2)^1 + ((3379123015103414751512348 : ℝ) / 56917158892577466103125) * (t^2 - ((2601 : ℝ) / 20402))^5 * (((2601 : ℝ) / 10201) - t^2)^0 := by unfold f G2 G4 G6 G8 G10; ring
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
    by_cases h1 : t^2 ≤ ((13005 : ℝ) / 1305728)
    · exact sign1 t (by linarith) h1
    ·
      by_cases h2 : t^2 ≤ ((7803 : ℝ) / 652864)
      · exact sign2 t (by linarith) h2
      ·
        by_cases h3 : t^2 ≤ ((2601 : ℝ) / 163216)
        · exact sign3 t (by linarith) h3
        ·
          by_cases h4 : t^2 ≤ ((2601 : ℝ) / 81608)
          · exact sign4 t (by linarith) h4
          ·
            by_cases h5 : t^2 ≤ ((2601 : ℝ) / 40804)
            · exact sign5 t (by linarith) h5
            ·
              by_cases h6 : t^2 ≤ ((13005 : ℝ) / 163216)
              · exact sign6 t (by linarith) h6
              ·
                by_cases h7 : t^2 ≤ ((28611 : ℝ) / 326432)
                · exact sign7 t (by linarith) h7
                ·
                  by_cases h8 : t^2 ≤ ((117045 : ℝ) / 1305728)
                  · exact sign8 t (by linarith) h8
                  ·
                    by_cases h9 : t^2 ≤ ((59823 : ℝ) / 652864)
                    · exact sign9 t (by linarith) h9
                    ·
                      by_cases h10 : t^2 ≤ ((7803 : ℝ) / 81608)
                      · exact sign10 t (by linarith) h10
                      ·
                        by_cases h11 : t^2 ≤ ((2601 : ℝ) / 20402)
                        · exact sign11 t (by linarith) h11
                        ·
                          exact sign12 t (by linarith) (by linarith)
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 31 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


theorem raw_cap (N : ℕ) (u : Fin N → Fin 31 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1246649 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((101 : ℝ) / 100)) (by norm_num : ((101 : ℝ) / 100) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 1246649 (by norm_num)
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
    have hg1 : 0 ≤ ((11997993 : ℝ) / 1000000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((240805993 : ℝ) / 6400000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((12277192229 : ℝ) / 217600000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((703777051 : ℝ) / 576000000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ ((63290717403 : ℝ) / 33075200000) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5]
  · norm_num [f, G2 , G4 , G6 , G8 , G10]
end JointDZ.D31
