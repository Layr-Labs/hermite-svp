import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
open Finsupp MvPolynomial
namespace JointDZ.D19Cap0
open JointDZ
set_option maxHeartbeats 4000000
noncomputable def H2 (u : Fin 19 → ℝ) : MP 19 := C (19 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 0)
noncomputable def H2rem (u : Fin 19 → ℝ) : MP 19 := -(C (-1 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 0))
noncomputable def G2 (t : ℝ) : ℝ := (19 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H2_hom (u : Fin 19 → ℝ) : (H2 u).IsHomogeneous 2 := by
  unfold H2
  exact ((radial_term_hom u (19 : ℝ) 0 2).add (radial_term_hom u (-1 : ℝ) 1 0))
lemma H2_lap (u : Fin 19 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H2 u) = 0 := by
  unfold H2
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H2_decomp (u : Fin 19 → ℝ) : C (19 : ℝ) * (linear u) ^ 2 = H2 u + radiusSq 19 * H2rem u := by
  unfold H2 H2rem
  ring
lemma H2_eval (u v : Fin 19 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H2 u).eval v = G2 (∑ i, u i * v i) := by
  simp [H2, G2, eval_radius v hv, eval_linear]
lemma G2_nonneg {N : ℕ} (u : Fin N → Fin 19 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H2 (u i)) (fun i => H2rem (u i)) 19 (by norm_num)
    (fun i => H2_hom (u i)) (fun i => H2_lap (u i) (hu i)) (fun i => H2_decomp (u i))
  simpa only [H2_eval _ _ (hu _)] using h

noncomputable def H4 (u : Fin 19 → ℝ) : MP 19 := C (161 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 4) + C (-42 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 2) + C (1 : ℝ) * (radiusSq 19 ^ 2 * linear u ^ 0)
noncomputable def H4rem (u : Fin 19 → ℝ) : MP 19 := -(C (-42 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 2)) + -(C (1 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 0))
noncomputable def G4 (t : ℝ) : ℝ := (161 : ℝ) * t ^ 4 + (-42 : ℝ) * t ^ 2 + (1 : ℝ) * t ^ 0
lemma H4_hom (u : Fin 19 → ℝ) : (H4 u).IsHomogeneous 4 := by
  unfold H4
  exact (((radial_term_hom u (161 : ℝ) 0 4).add (radial_term_hom u (-42 : ℝ) 1 2)).add (radial_term_hom u (1 : ℝ) 2 0))
lemma H4_lap (u : Fin 19 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H4 u) = 0 := by
  unfold H4
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H4_decomp (u : Fin 19 → ℝ) : C (161 : ℝ) * (linear u) ^ 4 = H4 u + radiusSq 19 * H4rem u := by
  unfold H4 H4rem
  ring
lemma H4_eval (u v : Fin 19 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H4 u).eval v = G4 (∑ i, u i * v i) := by
  simp [H4, G4, eval_radius v hv, eval_linear]
lemma G4_nonneg {N : ℕ} (u : Fin N → Fin 19 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H4 (u i)) (fun i => H4rem (u i)) 161 (by norm_num)
    (fun i => H4_hom (u i)) (fun i => H4_lap (u i) (hu i)) (fun i => H4_decomp (u i))
  simpa only [H4_eval _ _ (hu _)] using h

noncomputable def H6 (u : Fin 19 → ℝ) : MP 19 := C (1035 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 6) + C (-575 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 4) + C (69 : ℝ) * (radiusSq 19 ^ 2 * linear u ^ 2) + C (-1 : ℝ) * (radiusSq 19 ^ 3 * linear u ^ 0)
noncomputable def H6rem (u : Fin 19 → ℝ) : MP 19 := -(C (-575 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 4)) + -(C (69 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 2)) + -(C (-1 : ℝ) * (radiusSq 19 ^ 2 * linear u ^ 0))
noncomputable def G6 (t : ℝ) : ℝ := (1035 : ℝ) * t ^ 6 + (-575 : ℝ) * t ^ 4 + (69 : ℝ) * t ^ 2 + (-1 : ℝ) * t ^ 0
lemma H6_hom (u : Fin 19 → ℝ) : (H6 u).IsHomogeneous 6 := by
  unfold H6
  exact ((((radial_term_hom u (1035 : ℝ) 0 6).add (radial_term_hom u (-575 : ℝ) 1 4)).add (radial_term_hom u (69 : ℝ) 2 2)).add (radial_term_hom u (-1 : ℝ) 3 0))
lemma H6_lap (u : Fin 19 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H6 u) = 0 := by
  unfold H6
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H6_decomp (u : Fin 19 → ℝ) : C (1035 : ℝ) * (linear u) ^ 6 = H6 u + radiusSq 19 * H6rem u := by
  unfold H6 H6rem
  ring
lemma H6_eval (u v : Fin 19 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H6 u).eval v = G6 (∑ i, u i * v i) := by
  simp [H6, G6, eval_radius v hv, eval_linear]
lemma G6_nonneg {N : ℕ} (u : Fin N → Fin 19 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H6 (u i)) (fun i => H6rem (u i)) 1035 (by norm_num)
    (fun i => H6_hom (u i)) (fun i => H6_lap (u i) (hu i)) (fun i => H6_decomp (u i))
  simpa only [H6_eval _ _ (hu _)] using h

noncomputable def H8 (u : Fin 19 → ℝ) : MP 19 := C (40455 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 8) + C (-36540 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 6) + C (9450 : ℝ) * (radiusSq 19 ^ 2 * linear u ^ 4) + C (-700 : ℝ) * (radiusSq 19 ^ 3 * linear u ^ 2) + C (7 : ℝ) * (radiusSq 19 ^ 4 * linear u ^ 0)
noncomputable def H8rem (u : Fin 19 → ℝ) : MP 19 := -(C (-36540 : ℝ) * (radiusSq 19 ^ 0 * linear u ^ 6)) + -(C (9450 : ℝ) * (radiusSq 19 ^ 1 * linear u ^ 4)) + -(C (-700 : ℝ) * (radiusSq 19 ^ 2 * linear u ^ 2)) + -(C (7 : ℝ) * (radiusSq 19 ^ 3 * linear u ^ 0))
noncomputable def G8 (t : ℝ) : ℝ := (40455 : ℝ) * t ^ 8 + (-36540 : ℝ) * t ^ 6 + (9450 : ℝ) * t ^ 4 + (-700 : ℝ) * t ^ 2 + (7 : ℝ) * t ^ 0
lemma H8_hom (u : Fin 19 → ℝ) : (H8 u).IsHomogeneous 8 := by
  unfold H8
  exact (((((radial_term_hom u (40455 : ℝ) 0 8).add (radial_term_hom u (-36540 : ℝ) 1 6)).add (radial_term_hom u (9450 : ℝ) 2 4)).add (radial_term_hom u (-700 : ℝ) 3 2)).add (radial_term_hom u (7 : ℝ) 4 0))
lemma H8_lap (u : Fin 19 → ℝ) (hu : ∑ i, u i ^ 2 = 1) : laplace (H8 u) = 0 := by
  unfold H8
  simp only [laplace_add, laplace_C_mul, laplace_radial_monomial u hu]
  norm_num [Nat.reduceSub, map_ofNat, map_neg] <;> ring
lemma H8_decomp (u : Fin 19 → ℝ) : C (40455 : ℝ) * (linear u) ^ 8 = H8 u + radiusSq 19 * H8rem u := by
  unfold H8 H8rem
  ring
lemma H8_eval (u v : Fin 19 → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (H8 u).eval v = G8 (∑ i, u i * v i) := by
  simp [H8, G8, eval_radius v hv, eval_linear]
lemma G8_nonneg {N : ℕ} (u : Fin N → Fin 19 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a) := by
  have h := harmonic_scaled_kernel_nonneg u (fun i => H8 (u i)) (fun i => H8rem (u i)) 40455 (by norm_num)
    (fun i => H8_hom (u i)) (fun i => H8_lap (u i) (hu i)) (fun i => H8_decomp (u i))
  simpa only [H8_eval _ _ (hu _)] using h

noncomputable def f (t : ℝ) : ℝ := 1 + ((10034719 : ℝ) / 1800000) * G2 t + ((43214293 : ℝ) / 4000000) * G4 t + ((10286429 : ℝ) / 1100000) * G6 t + ((564912253 : ℝ) / 1267200000) * G8 t
lemma sign0 (t : ℝ) (hl : (0 : ℝ) ≤ t^2) (hh : t^2 ≤ ((722 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((3425258892976341735106553 : ℝ) / 1721725686844416000000) * (t^2 - (0 : ℝ))^0 * (((722 : ℝ) / 22801) - t^2)^4 + ((40393617725476251500203307 : ℝ) / 86086284342220800000) * (t^2 - (0 : ℝ))^1 * (((722 : ℝ) / 22801) - t^2)^3 + ((78637564305480939083447123 : ℝ) / 95651427046912000000) * (t^2 - (0 : ℝ))^2 * (((722 : ℝ) / 22801) - t^2)^2 + ((39024098476079343450877291 : ℝ) / 86086284342220800000) * (t^2 - (0 : ℝ))^3 * (((722 : ℝ) / 22801) - t^2)^1 + ((138402164770653259564879993 : ℝ) / 1721725686844416000000) * (t^2 - (0 : ℝ))^4 * (((722 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - (0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((722 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign1 (t : ℝ) (hl : ((722 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((1083 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((138402164770653259564879993 : ℝ) / 107607855427776000000) * (t^2 - ((722 : ℝ) / 22801))^0 * (((1083 : ℝ) / 22801) - t^2)^4 + ((55021500482890765360063381 : ℝ) / 13450981928472000000) * (t^2 - ((722 : ℝ) / 22801))^1 * (((1083 : ℝ) / 22801) - t^2)^3 + ((6475192116040455204332137 : ℝ) / 1494553547608000000) * (t^2 - ((722 : ℝ) / 22801))^2 * (((1083 : ℝ) / 22801) - t^2)^2 + ((6091426596211417814615333 : ℝ) / 3362745482118000000) * (t^2 - ((722 : ℝ) / 22801))^3 * (((1083 : ℝ) / 22801) - t^2)^1 + ((1783811649188991970792517 : ℝ) / 6725490964236000000) * (t^2 - ((722 : ℝ) / 22801))^4 * (((1083 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((722 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1083 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign2 (t : ℝ) (hl : ((1083 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((2527 : ℝ) / 45602)) : f t ≤ 0 := by
  have heq : -(f t) = ((1783811649188991970792517 : ℝ) / 420343185264750000) * (t^2 - ((1083 : ℝ) / 22801))^0 * (((2527 : ℝ) / 45602) - t^2)^4 + ((4611443298922534010139769 : ℝ) / 420343185264750000) * (t^2 - ((1083 : ℝ) / 22801))^1 * (((2527 : ℝ) / 45602) - t^2)^3 + ((3515225521462687595381009 : ℝ) / 373638386902000000) * (t^2 - ((1083 : ℝ) / 22801))^2 * (((2527 : ℝ) / 45602) - t^2)^2 + ((882724704691318295463989 : ℝ) / 269019638569440000) * (t^2 - ((1083 : ℝ) / 22801))^3 * (((2527 : ℝ) / 45602) - t^2)^1 + ((12527592519551693130007589 : ℝ) / 21521571085555200000) * (t^2 - ((1083 : ℝ) / 22801))^4 * (((2527 : ℝ) / 45602) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1083 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2527 : ℝ) / 45602) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign3 (t : ℝ) (hl : ((2527 : ℝ) / 45602) ≤ t^2) (hh : t^2 ≤ ((1444 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((12527592519551693130007589 : ℝ) / 21521571085555200000) * (t^2 - ((2527 : ℝ) / 45602))^0 * (((1444 : ℝ) / 22801) - t^2)^4 + ((1233448490879503391789233 : ℝ) / 896732128564800000) * (t^2 - ((2527 : ℝ) / 45602))^1 * (((1444 : ℝ) / 22801) - t^2)^3 + ((16548198386178887248211153 : ℝ) / 4483660642824000000) * (t^2 - ((2527 : ℝ) / 45602))^2 * (((1444 : ℝ) / 22801) - t^2)^2 + ((19885829275337202683037767 : ℝ) / 3362745482118000000) * (t^2 - ((2527 : ℝ) / 45602))^3 * (((1444 : ℝ) / 22801) - t^2)^1 + ((2240451114034566292542273 : ℝ) / 747276773804000000) * (t^2 - ((2527 : ℝ) / 45602))^4 * (((1444 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((2527 : ℝ) / 45602) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((1444 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign4 (t : ℝ) (hl : ((1444 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((2888 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((2240451114034566292542273 : ℝ) / 3060845665501184000000) * (t^2 - ((1444 : ℝ) / 22801))^0 * (((2888 : ℝ) / 22801) - t^2)^4 + ((20386644627090211792754609 : ℝ) / 1377380549475532800000) * (t^2 - ((1444 : ℝ) / 22801))^1 * (((2888 : ℝ) / 22801) - t^2)^3 + ((466280328485782430055976241 : ℝ) / 4591268498251776000000) * (t^2 - ((1444 : ℝ) / 22801))^2 * (((2888 : ℝ) / 22801) - t^2)^2 + ((89018990342532298171113203 : ℝ) / 459126849825177600000) * (t^2 - ((1444 : ℝ) / 22801))^3 * (((2888 : ℝ) / 22801) - t^2)^1 + ((221292217841048194694537387 : ℝ) / 2504328271773696000000) * (t^2 - ((1444 : ℝ) / 22801))^4 * (((2888 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
  have ha : 0 ≤ t^2 - ((1444 : ℝ) / 22801) := sub_nonneg.mpr hl
  have hb : 0 ≤ ((2888 : ℝ) / 22801) - t^2 := sub_nonneg.mpr hh
  have hn : 0 ≤ -(f t) := by rw [heq]; positivity
  linarith

lemma sign5 (t : ℝ) (hl : ((2888 : ℝ) / 22801) ≤ t^2) (hh : t^2 ≤ ((5776 : ℝ) / 22801)) : f t ≤ 0 := by
  have heq : -(f t) = ((221292217841048194694537387 : ℝ) / 40069252348379136000000) * (t^2 - ((2888 : ℝ) / 22801))^0 * (((5776 : ℝ) / 22801) - t^2)^4 + ((1544024492826207159928779227 : ℝ) / 36730147986014208000000) * (t^2 - ((2888 : ℝ) / 22801))^1 * (((5776 : ℝ) / 22801) - t^2)^3 + ((7749632618551087324182729737 : ℝ) / 73460295972028416000000) * (t^2 - ((2888 : ℝ) / 22801))^2 * (((5776 : ℝ) / 22801) - t^2)^2 + ((383561302469788452639234793 : ℝ) / 4407617758321704960000) * (t^2 - ((2888 : ℝ) / 22801))^3 * (((5776 : ℝ) / 22801) - t^2)^1 + ((228258594398411741385143 : ℝ) / 29384118388811366400000) * (t^2 - ((2888 : ℝ) / 22801))^4 * (((5776 : ℝ) / 22801) - t^2)^0 := by unfold f G2 G4 G6 G8; ring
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
      by_cases h2 : t^2 ≤ ((2527 : ℝ) / 45602)
      · exact sign2 t (by linarith) h2
      ·
        by_cases h3 : t^2 ≤ ((1444 : ℝ) / 22801)
        · exact sign3 t (by linarith) h3
        ·
          by_cases h4 : t^2 ≤ ((2888 : ℝ) / 22801)
          · exact sign4 t (by linarith) h4
          ·
            exact sign5 t (by linarith) (by linarith)
lemma spherical_bound {N : ℕ} (u : Fin N → Fin 19 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


theorem raw_cap (N : ℕ) (u : Fin N → Fin 19 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((151 : ℝ) / 150))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 11985 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ ((151 : ℝ) / 150)) (by norm_num : ((151 : ℝ) / 150) ≤ 2) u hn hs
  apply spherical_bound v hv f 1 11985 (by norm_num)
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
    have hg1 : 0 ≤ ((10034719 : ℝ) / 1800000) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ ((43214293 : ℝ) / 4000000) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ ((10286429 : ℝ) / 1100000) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ ((564912253 : ℝ) / 1267200000) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4]
  · norm_num [f, G2 , G4 , G6 , G8]
end JointDZ.D19Cap0
