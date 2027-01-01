import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D18Cap0
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 18 → ℝ) : MP 18 := C (18 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 18 → ℝ) : MP 18 := -(C (-1 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (18 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 18 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (18 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 18 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 18 → ℝ) : C (18 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 18 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 18 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 18 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 18 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 18 → ℝ) : MP 18 := C (440 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 4) + C (-120 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 2) + C (3 : ℝ) * (radiusSq 18 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 18 → ℝ) : MP 18 := -(C (-120 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 2)) + -(C (3 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (440 : ℝ) * t ^ 4 + (-120 : ℝ) * t ^ 2 + (3 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 18 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (440 : ℝ) 0 4).add (radial_term_hom u (-120 : ℝ) 1 2)).add (radial_term_hom u (3 : ℝ) 2 0))
lemma H4_lap (u : Fin 18 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 18 → ℝ) : C (440 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 18 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 18 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 18 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 440 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 18 → ℝ) : MP 18 := C (4576 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 6) + C (-2640 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 4) + C (330 : ℝ) * (radiusSq 18 ^ 2 * linear u ^ 2) + C (-5 : ℝ) * (radiusSq 18 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 18 → ℝ) : MP 18 := -(C (-2640 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 4)) + -(C (330 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 2)) + -(C (-5 : ℝ) * (radiusSq 18 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (4576 : ℝ) * t ^ 6 + (-2640 : ℝ) * t ^ 4 + (330 : ℝ) * t ^ 2 + (-5 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 18 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (4576 : ℝ) 0 6).add (radial_term_hom u (-2640 : ℝ) 1 4)).add (radial_term_hom u (330 : ℝ) 2 2)).add (radial_term_hom u (-5 : ℝ) 3 0))
lemma H6_lap (u : Fin 18 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 18 → ℝ) : C (4576 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 18 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 18 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 18 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 4576 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 18 → ℝ) : MP 18 := C (24960 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 8) + C (-23296 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 6) + C (6240 : ℝ) * (radiusSq 18 ^ 2 * linear u ^ 4) + C (-480 : ℝ) * (radiusSq 18 ^ 3 * linear u ^ 2) + C (5 : ℝ) * (radiusSq 18 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 18 → ℝ) : MP 18 := -(C (-23296 : ℝ) * (radiusSq 18 ^ 0 * linear u ^ 6)) + -(C (6240 : ℝ) * (radiusSq 18 ^ 1 * linear u ^ 4)) + -(C (-480 : ℝ) * (radiusSq 18 ^ 2 * linear u ^ 2)) + -(C (5 : ℝ) * (radiusSq 18 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (24960 : ℝ) * t ^ 8 + (-23296 : ℝ) * t ^ 6 + (6240 : ℝ) * t ^ 4 + (-480 : ℝ) * t ^ 2 + (5 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 18 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (24960 : ℝ) 0 8).add (radial_term_hom u (-23296 : ℝ) 1 6)).add (radial_term_hom u (6240 : ℝ) 2 4)).add (radial_term_hom u (-480 : ℝ) 3 2)).add (radial_term_hom u (5 : ℝ) 4 0))
lemma H8_lap (u : Fin 18 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 18 → ℝ) : C (24960 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 18 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 18 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 18 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 24960 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((175113 : ℝ) / 34000) * G2 t + ((102681991 : ℝ) / 32300000) * G4 t + ((89423947 : ℝ) / 56525000) * G6 t + ((374641263 : ℝ) / 742900000) * G8 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((722 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((351470488889102015337189 : ℝ) / 176639245764224600000) * (t^2 - (0 : ℝ))^0 * (((722 : ℝ) / 22801) - t^2)^4 + ((50185274510482099344038601 : ℝ) / 176639245764224600000) * (t^2 - (0 : ℝ))^1 * (((722 : ℝ) / 22801) - t^2)^3 + ((83437781573737561701748009 : ℝ) / 176639245764224600000) * (t^2 - (0 : ℝ))^2 * (((722 : ℝ) / 22801) - t^2)^2 + ((6125253120446160600617949 : ℝ) / 25234177966317800000) * (t^2 - (0 : ℝ))^3 * (((722 : ℝ) / 22801) - t^2)^1 + ((3524698599785434479633763 : ℝ) / 88319622882112300000) * (t^2 - (0 : ℝ))^4 * (((722 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((722 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((722 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((1083 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((3524698599785434479633763 : ℝ) / 5519976430132018750) * (t^2 - ((722 : ℝ) / 22801))^0 * (((1083 : ℝ) / 22801) - t^2)^4 + ((2453882032454547253346157 : ℝ) / 1298817983560475000) * (t^2 - ((722 : ℝ) / 22801))^1 * (((1083 : ℝ) / 22801) - t^2)^3 + ((39107141881228183831631813 : ℝ) / 22079905720528075000) * (t^2 - ((722 : ℝ) / 22801))^2 * (((1083 : ℝ) / 22801) - t^2)^2 + ((77290675316103949929357 : ℝ) / 126170889831589000) * (t^2 - ((722 : ℝ) / 22801))^3 * (((1083 : ℝ) / 22801) - t^2)^1 + ((103411871485271260903167 : ℝ) / 1298817983560475000) * (t^2 - ((722 : ℝ) / 22801))^4 * (((1083 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((722 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1083 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((1083 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((1444 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((103411871485271260903167 : ℝ) / 1298817983560475000) * (t^2 - ((1083 : ℝ) / 22801))^0 * (((1444 : ℝ) / 22801) - t^2)^4 + ((538146341678700245193237 : ℝ) / 22079905720528075000) * (t^2 - ((1083 : ℝ) / 22801))^1 * (((1444 : ℝ) / 22801) - t^2)^3 + ((20568052187101550614157 : ℝ) / 3154272245789725000) * (t^2 - ((1083 : ℝ) / 22801))^2 * (((1444 : ℝ) / 22801) - t^2)^2 + ((72758091574409269742149 : ℝ) / 185545426222925000) * (t^2 - ((1083 : ℝ) / 22801))^3 * (((1444 : ℝ) / 22801) - t^2)^1 + ((100235091743544567083637 : ℝ) / 315427224578972500) * (t^2 - ((1083 : ℝ) / 22801))^4 * (((1444 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1083 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1444 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((1444 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((2888 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((100235091743544567083637 : ℝ) / 80749369492216960000) * (t^2 - ((1444 : ℝ) / 22801))^0 * (((2888 : ℝ) / 22801) - t^2)^4 + ((3774867030412270768565317 : ℝ) / 201873423730542400000) * (t^2 - ((1444 : ℝ) / 22801))^1 * (((2888 : ℝ) / 22801) - t^2)^3 + ((4779279565275813768643127 : ℝ) / 50468355932635600000) * (t^2 - ((1444 : ℝ) / 22801))^2 * (((2888 : ℝ) / 22801) - t^2)^2 + ((224839798599941459782016093 : ℝ) / 1413113966113796800000) * (t^2 - ((1444 : ℝ) / 22801))^3 * (((2888 : ℝ) / 22801) - t^2)^1 + ((195805498296662025479819897 : ℝ) / 2826227932227593600000) * (t^2 - ((1444 : ℝ) / 22801))^4 * (((2888 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1444 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2888 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((2888 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((5776 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((195805498296662025479819897 : ℝ) / 45219646915641497600000) * (t^2 - ((2888 : ℝ) / 22801))^0 * (((5776 : ℝ) / 22801) - t^2)^4 + ((181288348145022308328721799 : ℝ) / 5652455864455187200000) * (t^2 - ((2888 : ℝ) / 22801))^1 * (((5776 : ℝ) / 22801) - t^2)^3 + ((1774911390521819553966877769 : ℝ) / 22609823457820748800000) * (t^2 - ((2888 : ℝ) / 22801))^2 * (((5776 : ℝ) / 22801) - t^2)^2 + ((89526943611573139823120563 : ℝ) / 1413113966113796800000) * (t^2 - ((2888 : ℝ) / 22801))^3 * (((5776 : ℝ) / 22801) - t^2)^1 + ((351045989848944321107853 : ℝ) / 45219646915641497600000) * (t^2 - ((2888 : ℝ) / 22801))^4 * (((5776 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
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
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 18 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


theorem raw_cap (N : ℕ) (u : Fin N → Fin 18 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((151 : ℝ) / 150))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 8439 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((151 : ℝ) / 150)) (by norm_num : ((151 : ℝ) / 150) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 8439 (by norm_num)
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
    have hg1 : 0 ≤ ((175113 : ℝ) / 34000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((102681991 : ℝ) / 32300000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((89423947 : ℝ) / 56525000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((374641263 : ℝ) / 742900000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [f, G2 , G4 , G6 , G8]
end JointDZ.D18Cap0
