import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D17Cap0
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 17 → ℝ) : MP 17 := C (17 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 17 → ℝ) : MP 17 := -(C (-1 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (17 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 17 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (17 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 17 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 17 → ℝ) : C (17 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 17 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 17 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 17 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 17 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 17 → ℝ) : MP 17 := C (133 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 4) + C (-38 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 17 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 17 → ℝ) : MP 17 := -(C (-38 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (133 : ℝ) * t ^ 4 + (-38 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 17 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (133 : ℝ) 0 4).add (radial_term_hom u (-38 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 17 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 17 → ℝ) : C (133 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 17 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 17 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 17 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 133 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 17 → ℝ) : MP 17 := C (805 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 6) + C (-483 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 4) + C (63 : ℝ) * (radiusSq 17 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 17 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 17 → ℝ) : MP 17 := -(C (-483 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 4)) + -(C (63 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 17 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (805 : ℝ) * t ^ 6 + (-483 : ℝ) * t ^ 4 + (63 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 17 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (805 : ℝ) 0 6).add (radial_term_hom u (-483 : ℝ) 1 4)).add (radial_term_hom u (63 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 17 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 17 → ℝ) : C (805 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 17 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 17 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 17 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 805 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 17 → ℝ) : MP 17 := C (30015 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 8) + C (-28980 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 6) + C (8050 : ℝ) * (radiusSq 17 ^ 2 * linear u ^ 4) + C (-644 : ℝ) * (radiusSq 17 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 17 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 17 → ℝ) : MP 17 := -(C (-28980 : ℝ) * (radiusSq 17 ^ 0 * linear u ^ 6)) + -(C (8050 : ℝ) * (radiusSq 17 ^ 1 * linear u ^ 4)) + -(C (-644 : ℝ) * (radiusSq 17 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 17 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (30015 : ℝ) * t ^ 8 + (-28980 : ℝ) * t ^ 6 + (8050 : ℝ) * t ^ 4 + (-644 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 17 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (30015 : ℝ) 0 8).add (radial_term_hom u (-28980 : ℝ) 1 6)).add (radial_term_hom u (8050 : ℝ) 2 4)).add (radial_term_hom u (-644 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0))
lemma H8_lap (u : Fin 17 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 17 → ℝ) : C (30015 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 17 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 17 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 17 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 30015 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((3859223 : ℝ) / 800000) * G2 t + ((10247219 : ℝ) / 1200000) * G4 t + ((129977641 : ℝ) / 19200000) * G6 t + ((49537819 : ℝ) / 168960000) * G8 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((722 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((456734682560170787141051 : ℝ) / 229563424912588800000) * (t^2 - (0 : ℝ))^0 * (((722 : ℝ) / 22801) - t^2)^4 + ((9157732002094145574088511 : ℝ) / 57390856228147200000) * (t^2 - (0 : ℝ))^1 * (((722 : ℝ) / 22801) - t^2)^3 + ((9228026535639940629305607 : ℝ) / 38260570818764800000) * (t^2 - (0 : ℝ))^2 * (((722 : ℝ) / 22801) - t^2)^2 + ((6190318653410383124246899 : ℝ) / 57390856228147200000) * (t^2 - (0 : ℝ))^3 * (((722 : ℝ) / 22801) - t^2)^1 + ((3547110318651665863672147 : ℝ) / 229563424912588800000) * (t^2 - (0 : ℝ))^4 * (((722 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((722 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((722 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((1083 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((3547110318651665863672147 : ℝ) / 14347714057036800000) * (t^2 - ((722 : ℝ) / 22801))^0 * (((1083 : ℝ) / 22801) - t^2)^4 + ((2225506151272307233384771 : ℝ) / 3586928514259200000) * (t^2 - ((722 : ℝ) / 22801))^1 * (((1083 : ℝ) / 22801) - t^2)^3 + ((62657929422541166513649 : ℝ) / 149455354760800000) * (t^2 - ((722 : ℝ) / 22801))^2 * (((1083 : ℝ) / 22801) - t^2)^2 + ((78996305630623564191989 : ℝ) / 896732128564800000) * (t^2 - ((722 : ℝ) / 22801))^3 * (((1083 : ℝ) / 22801) - t^2)^1 + ((29839471970510841481877 : ℝ) / 896732128564800000) * (t^2 - ((722 : ℝ) / 22801))^4 * (((1083 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((722 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1083 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((1083 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((1444 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((29839471970510841481877 : ℝ) / 896732128564800000) * (t^2 - ((1083 : ℝ) / 22801))^0 * (((1444 : ℝ) / 22801) - t^2)^4 + ((159719470133463167663027 : ℝ) / 896732128564800000) * (t^2 - ((1083 : ℝ) / 22801))^1 * (((1444 : ℝ) / 22801) - t^2)^3 + ((6438719479622560515573 : ℝ) / 9340959672550000) * (t^2 - ((1083 : ℝ) / 22801))^2 * (((1444 : ℝ) / 22801) - t^2)^2 + ((1272428271749033793463439 : ℝ) / 1195642838086400000) * (t^2 - ((1083 : ℝ) / 22801))^3 * (((1444 : ℝ) / 22801) - t^2)^1 + ((488738914030665009374741 : ℝ) / 956514270469120000) * (t^2 - ((1083 : ℝ) / 22801))^4 * (((1444 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1083 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1444 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((1444 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((2888 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((488738914030665009374741 : ℝ) / 244867653240094720000) * (t^2 - ((1444 : ℝ) / 22801))^0 * (((2888 : ℝ) / 22801) - t^2)^4 + ((7128759763770490060514769 : ℝ) / 306084566550118400000) * (t^2 - ((1444 : ℝ) / 22801))^1 * (((2888 : ℝ) / 22801) - t^2)^3 + ((56958695140149331171702203 : ℝ) / 612169133100236800000) * (t^2 - ((1444 : ℝ) / 22801))^2 * (((2888 : ℝ) / 22801) - t^2)^2 + ((125906759707210025615614483 : ℝ) / 918253699650355200000) * (t^2 - ((1444 : ℝ) / 22801))^3 * (((2888 : ℝ) / 22801) - t^2)^1 + ((207765726931263871150684027 : ℝ) / 3673014798601420800000) * (t^2 - ((1444 : ℝ) / 22801))^4 * (((2888 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1444 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2888 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((2888 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((5776 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((207765726931263871150684027 : ℝ) / 58768236777622732800000) * (t^2 - ((2888 : ℝ) / 22801))^0 * (((5776 : ℝ) / 22801) - t^2)^4 + ((74296732275874312444164623 : ℝ) / 2938411838881136640000) * (t^2 - ((2888 : ℝ) / 22801))^1 * (((5776 : ℝ) / 22801) - t^2)^3 + ((586845206455451857655591259 : ℝ) / 9794706129603788800000) * (t^2 - ((2888 : ℝ) / 22801))^2 * (((5776 : ℝ) / 22801) - t^2)^2 + ((230044131223222432851403833 : ℝ) / 4897353064801894400000) * (t^2 - ((2888 : ℝ) / 22801))^3 * (((5776 : ℝ) / 22801) - t^2)^1 + ((6086164649627041893841 : ℝ) / 783576490368303104000) * (t^2 - ((2888 : ℝ) / 22801))^4 * (((5776 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((2888 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((5776 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma f_sign (t : ℝ) (ht : |t| ≤ ((76 : ℝ) / 151)) : f t ≤ 0 := by
  have hlo : 0 ≤ t^2 := sq_nonneg _
  have hhi : t^2 ≤ ((5776 : ℝ) / 22801) := by rw [← sq_abs]; nlinarith [abs_nonneg t]

  by_cases h0 : t^2 ≤ ((722 : ℝ) / 22801)
  · exact sign0 t (by linarith) h0
  ·
    by_cases h1 : t^2 ≤ ((1083 : ℝ) / 22801)
    · exact sign1 t (by linarith) h1
    ·
      by_cases h2 : t^2 ≤ ((1444 : ℝ) / 22801)
      · exact sign2 t (by linarith) h2
      ·
        by_cases h3 : t^2 ≤ ((2888 : ℝ) / 22801)
        · exact sign3 t (by linarith) h3
        ·
          exact sign4 t (by linarith) (by linarith)
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 17 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


theorem raw_cap (N : ℕ) (u : Fin N → Fin 17 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((151 : ℝ) / 150))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 5975 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((151 : ℝ) / 150)) (by norm_num : ((151 : ℝ) / 150) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 5975 (by norm_num)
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
    have hg1 : 0 ≤ ((3859223 : ℝ) / 800000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((10247219 : ℝ) / 1200000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((129977641 : ℝ) / 19200000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((49537819 : ℝ) / 168960000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [f, G2 , G4 , G6 , G8]
end JointDZ.D17Cap0
