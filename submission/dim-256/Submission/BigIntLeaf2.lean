import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Submission.BigIntLeaf
import Submission.BigIntDiv

section _mod_Submission_EllipsoidBound

/-!
# Parameterized Wallis-Integral Ellipsoid Cycle-Bound Recurrence

Reusable across all Layer 2 tracks (`dim-32` exact SVP and `dim-64..1024` block enumeration).
Takes an arbitrary `aBound : Nat → Nat` profile (`a_j ≤ aBound j / 1000`) and accounts for both
all tried interval integers (`tryFail` / `tryLeaf`) and descending children (`tryInt`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Real intervalIntegral

/-- Pure rational upper bound for `∫_0^1 (√(1 - y^2))^m dy`. -/
def wallisNum : Nat → Nat
  | 0 => 1
  | 1 => 393
  | m + 2 => (m + 2) * wallisNum m

def wallisDen : Nat → Nat
  | 0 => 1
  | 1 => 500
  | m + 2 => (m + 3) * wallisDen m

theorem wallisDen_pos (m : Nat) : 0 < wallisDen m := by
  match m with
  | 0 => decide
  | 1 => decide
  | m + 2 => exact Nat.mul_pos (by omega) (wallisDen_pos m)

theorem integral_one_sub_sq_sqrt_pow (m : Nat) :
    ∫ x in (0 : ℝ)..1, (√(1 - x ^ 2)) ^ m = ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1) := by
  calc
    _ = ∫ x in sin 0..sin (π / 2), (√(1 - x ^ 2)) ^ m := by rw [sin_zero, sin_pi_div_two]
    _ = ∫ θ in (0 : ℝ)..(π / 2), (√(1 - sin θ ^ 2)) ^ m * cos θ :=
          (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos
            (by fun_prop)).symm
    _ = ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1) := by
          refine integral_congr_ae (MeasureTheory.ae_of_all _ fun θ h => ?_)
          rw [Set.uIoc_of_le (le_of_lt (half_pos Real.pi_pos)), Set.mem_Ioc] at h
          rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos, h.1]) h.2, pow_succ]

theorem integral_one_sub_sq_sqrt_pow_le (m : Nat) :
    ∫ x in (0 : ℝ)..1, (√(1 - x ^ 2)) ^ m ≤ (wallisNum m : ℝ) / (wallisDen m : ℝ) := by
  rw [integral_one_sub_sq_sqrt_pow]
  match m with
  | 0 =>
    simp [wallisNum, wallisDen]
  | 1 =>
    simp only [wallisNum, wallisDen]
    rw [show (1 : Nat) + 1 = 2 from rfl, integral_cos_sq]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, mul_zero, zero_mul, sub_zero, zero_add]
    have hpi : Real.pi < 3.144 := by linarith [Real.pi_lt_d4]
    linarith
  | m + 2 =>
    have ih := integral_one_sub_sq_sqrt_pow_le m
    rw [integral_one_sub_sq_sqrt_pow] at ih
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, integral_cos_pow]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_pow (Nat.succ_ne_zero _),
      mul_zero, zero_mul, sub_zero, zero_div, zero_add]
    have hcoeff : ((↑(m + 1) : ℝ) + 1) / ((↑(m + 1) : ℝ) + 2) = ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) := by
      push_cast; ring
    rw [hcoeff]
    have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ))
    calc ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1)
        ≤ ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) := hmul
      _ = (wallisNum (m + 2) : ℝ) / (wallisDen (m + 2) : ℝ) := by
          simp only [wallisNum, wallisDen, Nat.cast_mul]; ring

/-- Elementary 1D spacing bound: sorting any `S : Finset ℤ` by `|t - c|` places the `k`-th element
at distance at least `k / 2` from `c`! -/
theorem sum_finset_antitone_dist_le (S : Finset ℤ) (c : ℝ) (f : ℝ → ℝ)
    (hf_anti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f y ≤ f x) :
    ∑ t ∈ S, f |(t : ℝ) - c| ≤ ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) := by
  classical
  let cmp : ℤ → ℤ → Bool := fun a b => decide (|(a : ℝ) - c| ≤ |(b : ℝ) - c|)
  let l : List ℤ := S.toList.mergeSort cmp
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hlen : l.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hsorted : l.Pairwise (fun a b : ℤ => |(a : ℝ) - c| ≤ |(b : ℝ) - c|) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (fun a b d h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total |(a : ℝ) - c| |(b : ℝ) - c| with h | h
        · simp [cmp, decide_eq_true h]
        · simp [cmp, decide_eq_true h])
      S.toList
    exact hp.imp (fun {a b} h => of_decide_eq_true h)
  have hsum_eq : ∑ t ∈ S, f |(t : ℝ) - c| = ∑ k : Fin l.length, f |(l[k] : ℝ) - c| := by
    have htoF : l.toFinset = S := by ext x; simp [hperm.mem_iff]
    let g : ℤ → ℝ := fun t => f |(t : ℝ) - c|
    calc ∑ t ∈ S, g t
        = ∑ t ∈ l.toFinset, g t := by rw [htoF]
      _ = (l.map g).sum := List.sum_toFinset g hnodup
      _ = ((List.ofFn fun k : Fin l.length => l[k]).map g).sum := by
          congr 1; exact congrArg (List.map g) (List.ofFn_getElem (xs := l)).symm
      _ = ∑ k : Fin l.length, g l[k] := by
          rw [List.map_ofFn, List.sum_ofFn]; rfl
  have hsum_range : ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) = ∑ k : Fin l.length, f ((k.val : ℝ) / 2) := by
    rw [← hlen, ← Fin.sum_univ_eq_sum_range]
  rw [hsum_eq, hsum_range]
  refine Finset.sum_le_sum fun k _ => ?_
  apply hf_anti (by positivity)
  -- The prefix {l[0], ..., l[k]} has k+1 distinct integers all within |l[k] - c| of c.
  let P : Finset ℤ := (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).image (fun i => l[i])
  have hP_card : P.card = k.val + 1 := by
    rw [Finset.card_image_of_injOn]
    · have hfc : (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).card = k.val + 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).card =
            (Finset.range (k.val + 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < k.val + 1 := Finset.mem_range.mp hm
            exact ⟨⟨m, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ k.val by omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact hfc
    · intro a _ b _ he
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp he)
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let mn := P.min' hP_ne
  let mx := P.max' hP_ne
  have hspan : (k.val : Int) ≤ mx - mn := by
    have hsub : P ⊆ Finset.Icc mn mx := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le P x hx, Finset.le_max' P x hx⟩
    have hcle := Finset.card_le_card hsub
    have hmn_le : mn ≤ mx := Finset.min'_le P mx (Finset.max'_mem P hP_ne)
    have hcard_icc : (Finset.Icc mn mx).card = (mx - mn + 1).toNat := by
      rw [Int.card_Icc]; congr 1; omega
    rw [hP_card, hcard_icc] at hcle
    omega
  have hP_dist : ∀ x ∈ P, |(x : ℝ) - c| ≤ |(l[k] : ℝ) - c| := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hik : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
    rcases lt_or_eq_of_le hik with hlt | heq
    · exact (List.pairwise_iff_getElem.mp hsorted) i.val k.val i.isLt k.isLt hlt
    · have : i = k := Fin.ext heq; rw [this]
  have hmn_d := hP_dist mn (Finset.min'_mem P hP_ne)
  have hmx_d := hP_dist mx (Finset.max'_mem P hP_ne)
  have hspanR : (k.val : ℝ) ≤ (mx : ℝ) - (mn : ℝ) := by exact_mod_cast hspan
  have h1 := le_abs_self ((mx : ℝ) - c)
  have h2 := neg_le_abs ((mn : ℝ) - c)
  linarith

/-- Main 1-step ellipsoid sum bound:
`∑_{t ∈ S} (√(R - (t - c)^2 / a^2))^m ≤ (√R)^m + 2 * a * (wallisNum m / wallisDen m) * (√R)^(m + 1)`. -/
theorem sum_sqrt_sub_sq_le (m : Nat) {c a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (S : Finset ℤ) (hS : ∀ t ∈ S, ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ R) :
    ∑ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
      (√R) ^ m + 2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) * (√R) ^ (m + 1) := by
  let f : ℝ → ℝ := fun x => (√(max 0 (R - x ^ 2 / a ^ 2))) ^ m
  have hf_eq : ∀ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m = f |(t : ℝ) - c| := fun t ht => by
    dsimp only [f]
    rw [sq_abs, max_eq_right (sub_nonneg.mpr (hS t ht))]
  have hf_anti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp only [f]
    apply pow_le_pow_left₀ (sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply max_le_max_left 0
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    have hdiv : x ^ 2 / a ^ 2 ≤ y ^ 2 / a ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg a)
    linarith
  have hstep1 : ∑ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
      ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) := by
    rw [Finset.sum_congr rfl hf_eq]
    exact sum_finset_antitone_dist_le S c f hf_anti
  -- Split off k = 0 and bound k ≥ 1 by Riemann integral on [0, a * √R]
  have hf0 : f 0 = (√R) ^ m := by
    dsimp only [f]; rw [zero_pow (by decide), zero_div, sub_zero, max_eq_right hR.le]
  have hf_cont : Continuous f := by
    dsimp only [f]; fun_prop
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x => pow_nonneg (sqrt_nonneg _) _
  have hB_pos : 0 < a * √R := mul_pos ha (sqrt_pos.mpr hR)
  have hf_zero_after : ∀ x : ℝ, a * √R ≤ x → f x = 0 → True := fun _ _ _ => trivial
  -- Actually for x ≥ a * √R, R - x^2 / a^2 ≤ 0, so f x = 0 if m ≥ 1; wait what if m = 0?!
  -- CAREFUL! If m = 0, f x = 1 even when x > a * √R!
  -- So handle m = 0 separately (trivial counting!) and m ≥ 1 via integral!
  by_cases hm0 : m = 0
  · subst hm0
    simp only [zero_add, pow_zero, pow_one, wallisNum, wallisDen, Nat.cast_one, div_one, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    -- Show S.card ≤ 1 + 2 * a * √R
    by_cases hSne : S.Nonempty
    · let mn := S.min' hSne
      let mx := S.max' hSne
      have hcard_le : (S.card : ℝ) ≤ (mx : ℝ) - (mn : ℝ) + 1 := by
        have hsub : S ⊆ Finset.Icc mn mx := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
        have hc := Finset.card_le_card hsub
        have hle : mn ≤ mx := Finset.min'_le S mx (Finset.max'_mem S hSne)
        have hcard_icc : (Finset.Icc mn mx).card = (mx - mn + 1).toNat := by
          rw [Int.card_Icc]; congr 1; omega
        rw [hcard_icc] at hc
        have hZ : (S.card : Int) ≤ mx - mn + 1 := by omega
        exact_mod_cast hZ
      have hdist : ∀ x ∈ S, |(x : ℝ) - c| ≤ a * √R := fun x hx => by
        have h1 : ((x : ℝ) - c) ^ 2 ≤ R * a ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha)).mp (hS x hx)
        have h2 : ((x : ℝ) - c) ^ 2 ≤ (a * √R) ^ 2 := by
          rw [mul_pow, sq_sqrt hR.le]; linarith
        exact abs_le_of_sq_le_sq h2 hB_pos.le
      have h1 := (abs_le.mp (hdist mx (Finset.max'_mem S hSne))).2
      have h2 := (abs_le.mp (hdist mn (Finset.min'_mem S hSne))).1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
      linarith [hB_pos]
  · -- m ≥ 1: f x = 0 for all x ≥ a * √R!
    have hm_pos : 1 ≤ m := by omega
    have hf_eq0 : ∀ x : ℝ, a * √R ≤ x → f x = 0 := fun x hx => by
      have hsq : (a * √R) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hB_pos.le hx 2
      rw [mul_pow, sq_sqrt hR.le] at hsq
      have hdiv : R ≤ x ^ 2 / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
      dsimp only [f]
      rw [max_eq_left (by linarith), sqrt_zero, zero_pow (by omega)]
    -- Integral of f on [0, a * √R] equals a * (√R)^(m+1) * ∫_0^1 (√(1 - y^2))^m dy
    have hint_eq : ∫ x in (0 : ℝ)..(a * √R), f x =
        a * (√R) ^ (m + 1) * ∫ y in (0 : ℝ)..1, (√(1 - y ^ 2)) ^ m := by
      have hsub := intervalIntegral.integral_comp_mul_left (fun x => f x) (a := (0 : ℝ)) (b := 1) (c := a * √R)
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      have hsub' : ∫ x in (0 : ℝ)..(a * √R), f x = (a * √R) * ∫ y in (0 : ℝ)..1, f ((a * √R) * y) := by
        have hne : a * √R ≠ 0 := hB_pos.ne'
        have := congrArg (fun z => (a * √R) * z) (hsub hne)
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
        exact this.symm
      rw [hsub']
      have hcongr : ∫ y in (0 : ℝ)..1, f ((a * √R) * y) =
          ∫ y in (0 : ℝ)..1, (√R) ^ m * (√(1 - y ^ 2)) ^ m := by
        refine integral_congr_ae (MeasureTheory.ae_of_all _ fun y hy => ?_)
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hy
        dsimp only [f]
        have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hsimp : R - ((a * √R) * y) ^ 2 / a ^ 2 = R * (1 - y ^ 2) := by
          have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
          rw [mul_pow, mul_pow, sq_sqrt hR.le]; field_simp [ha2]
        rw [hsimp, max_eq_right (mul_nonneg hR.le hy1), Real.sqrt_mul hR.le, mul_pow]
      rw [hcongr, intervalIntegral.integral_const_mul]
      rw [pow_succ]; ring
    -- Bound ∑_{k=0}^{N-1} f(k/2) ≤ f(0) + 2 * ∫_0^{a √R} f(x) dx
    have hsum_int : ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) ≤
        f 0 + 2 * ∫ x in (0 : ℝ)..(a * √R), f x := by
      cases hN : S.card with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(a * √R), f x :=
          intervalIntegral.integral_nonneg hB_pos.le fun x _ => hf_nn x
        linarith [hf_nn 0]
      | succ N =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_div]
        have htail : ∑ k ∈ Finset.range N, f (((k + 1 : Nat) : ℝ) / 2) ≤
            2 * ∫ x in (0 : ℝ)..(a * √R), f x := by
          have hstep_each : ∀ k : Nat, (1 / 2 : ℝ) * f (((k + 1 : Nat) : ℝ) / 2) ≤
              ∫ x in ((k : ℝ) / 2)..(((k + 1 : Nat) : ℝ) / 2), f x := fun k => by
            have hle : (k : ℝ) / 2 ≤ ((k + 1 : Nat) : ℝ) / 2 := by push_cast; linarith
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
            have hmono := intervalIntegral.integral_mono_on hle
              (f := fun _ => f (((k + 1 : Nat) : ℝ) / 2)) (g := f)
              (intervalIntegrable_const (μ := MeasureTheory.volume)) (hf_cont.intervalIntegrable _ _)
              (fun x hx => hf_anti (hk0.trans hx.1) hx.2)
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            have hlen : ((k + 1 : Nat) : ℝ) / 2 - (k : ℝ) / 2 = 1 / 2 := by push_cast; ring
            rw [hlen] at hmono; exact hmono
          have hsum_pieces : (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, f (((k + 1 : Nat) : ℝ) / 2) ≤
              ∫ x in (0 : ℝ)..((N : ℝ) / 2), f x := by
            rw [Finset.mul_sum]
            have htel : ∀ M : Nat, ∫ x in (0 : ℝ)..((M : ℝ) / 2), f x =
                ∑ k ∈ Finset.range M, ∫ x in ((k : ℝ) / 2)..(((k + 1 : Nat) : ℝ) / 2), f x := by
              intro M
              induction M with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, ← ih]
                exact (intervalIntegral.integral_add_adjacent_intervals
                  (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
            rw [htel N]
            exact Finset.sum_le_sum fun k _ => hstep_each k
          have hint_le : ∫ x in (0 : ℝ)..((N : ℝ) / 2), f x ≤ ∫ x in (0 : ℝ)..(a * √R), f x := by
            by_cases hNB : (N : ℝ) / 2 ≤ a * √R
            · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) ((N : ℝ) / 2))
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) ((N : ℝ) / 2) (a * √R))).symm
              have hnn_rest : 0 ≤ ∫ x in ((N : ℝ) / 2)..(a * √R), f x :=
                intervalIntegral.integral_nonneg hNB fun x _ => hf_nn x
              linarith
            · push Not at hNB
              have hsplit := (intervalIntegral.integral_add_adjacent_intervals
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (a * √R))
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (a * √R) ((N : ℝ) / 2))).symm
              have hzero_rest : ∫ x in (a * √R)..((N : ℝ) / 2), f x = 0 := by
                have hcongr : ∫ x in (a * √R)..((N : ℝ) / 2), f x = ∫ _ in (a * √R)..((N : ℝ) / 2), (0 : ℝ) := by
                  refine intervalIntegral.integral_congr fun x hx => ?_
                  rw [Set.uIcc_of_le hNB.le] at hx
                  exact hf_eq0 x hx.1
                rw [hcongr, intervalIntegral.integral_zero]
              linarith
          linarith
        linarith
    have hwallis := integral_one_sub_sq_sqrt_pow_le m
    have hmain := hstep1.trans hsum_int
    rw [hf0, hint_eq] at hmain
    have hcoeff_nn : 0 ≤ 2 * (a * (√R) ^ (m + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hwallis hcoeff_nn
    linarith


-- =====================================================================
-- 2. Parameterized Nat-Coefficient Ellipsoid Recurrence (`fpEllipCoeff`)
-- =====================================================================

/-- Ceiling division in `Nat`: `natCdiv a d = ⌈a / d⌉` when `d > 0`. -/
def natCdiv (a d : Nat) : Nat := (a + d - 1) / d

theorem div_le_natCdiv (a d : Nat) (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ (natCdiv a d : ℝ) := by
  have h1 : a ≤ natCdiv a d * d := by
    unfold natCdiv
    have hmod := Nat.div_add_mod (a + d - 1) d
    have hlt := Nat.mod_lt (a + d - 1) hd
    rw [mul_comm] at hmod
    omega
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast h1

/-- Computable `Nat` coefficients `C(j, m)` of the fixed-point ellipsoid cycle-bound polynomial
at level `j`, parameterized by `aBound : Nat → Nat` (`a_j ≤ aBound j / 1000`). -/
def fpEllipCoeff (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) : Nat → Nat → Nat
  | 0, 0 => fresh + tailUp + 5 * tryLeaf
  | 0, 1 => natCdiv (2 * aBound 0 * tryLeaf) 1000
  | 0, _ => 0
  | j + 1, m =>
    let base :=
      if m = 0 then fresh + tailUp + 5 * tryFail
      else if m = 1 then natCdiv (2 * aBound (j + 1) * tryFail) 1000
      else 0
    let cPrev (t : Nat) : Nat :=
      fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j t + if t = 0 then tryInt else 0
    let term0 := if m < j + 2 then cPrev m else 0
    let term1 := if 1 ≤ m ∧ m - 1 < j + 2 then
      natCdiv (2 * aBound (j + 1) * wallisNum (m - 1) * cPrev (m - 1)) (1000 * wallisDen (m - 1))
    else 0
    base + term0 + term1

/-- Real polynomial `∑_{m=0}^{j+1} C(j, m) * (√u)^m`. -/
noncomputable def fpEllipPoly (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 2), (fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m : ℝ) * (√u) ^ m

/-- Exact `Nat` total at `u = 1`. -/
def fpEllipTotal (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) : Nat :=
  ∑ m ∈ Finset.range (j + 2), fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m

theorem fpEllipPoly_one (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) :
    fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j 1 =
      (fpEllipTotal aBound fresh tryLeaf tryInt tryFail tailUp j : ℝ) := by
  unfold fpEllipPoly fpEllipTotal
  simp

theorem fpEllipPoly_nonneg (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) (u : ℝ) :
    0 ≤ fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j u := by
  unfold fpEllipPoly
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sqrt_nonneg _) _)

theorem fpEllipPoly_mono (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat)
    {u1 u2 : ℝ} (hle : u1 ≤ u2) :
    fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j u1 ≤
      fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j u2 := by
  unfold fpEllipPoly
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (sqrt_nonneg _) (Real.sqrt_le_sqrt hle) m

/-- Base case (`j = 0`): leaf interval bound using `(S_all.card : ℝ) ≤ 5 + 2 * a * √u`. -/
theorem fpEllipPoly_base_le {aBound : Nat → Nat} {fresh tryLeaf tryInt tryFail tailUp : Nat}
    {a u : ℝ} (_ha : 0 < a) (ha_le : a ≤ (aBound 0 : ℝ) / 1000) (_hu : 0 < u)
    (cardAll : Nat) (hcard : (cardAll : ℝ) ≤ 5 + 2 * a * √u) :
    (fresh : ℝ) + (tailUp : ℝ) + (cardAll : ℝ) * (tryLeaf : ℝ) ≤
      fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp 0 u := by
  have hcd := div_le_natCdiv (2 * aBound 0 * tryLeaf) 1000 (by decide)
  have h1 : (cardAll : ℝ) * (tryLeaf : ℝ) ≤ 5 * (tryLeaf : ℝ) + 2 * a * (tryLeaf : ℝ) * √u := by
    have := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg tryLeaf)
    linarith
  have h2 : 2 * a * (tryLeaf : ℝ) ≤ (natCdiv (2 * aBound 0 * tryLeaf) 1000 : ℝ) := by
    have ha_mul : 2 * a * (tryLeaf : ℝ) ≤ 2 * ((aBound 0 : ℝ) / 1000) * (tryLeaf : ℝ) := by
      have : (0 : ℝ) ≤ 2 * (tryLeaf : ℝ) := by positivity
      nlinarith
    have heq : 2 * ((aBound 0 : ℝ) / 1000) * (tryLeaf : ℝ) =
        ((2 * aBound 0 * tryLeaf : Nat) : ℝ) / (1000 : ℝ) := by
      push_cast; ring
    linarith
  have h3 : 2 * a * (tryLeaf : ℝ) * √u ≤ (natCdiv (2 * aBound 0 * tryLeaf) 1000 : ℝ) * √u :=
    mul_le_mul_of_nonneg_right h2 (sqrt_nonneg u)
  unfold fpEllipPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    fpEllipCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Inductive step (`j + 1`): bounds `fresh + tailUp + cardAll * tryFail + ∑ t ∈ S_pass, (tryInt + child)`. -/
theorem fpEllipPoly_step_le {aBound : Nat → Nat} {fresh tryLeaf tryInt tryFail tailUp j : Nat}
    {c a u : ℝ} (ha : 0 < a) (ha_le : a ≤ (aBound (j + 1) : ℝ) / 1000) (hu : 0 < u)
    (cardAll : Nat) (hcard : (cardAll : ℝ) ≤ 5 + 2 * a * √u)
    (S : Finset ℤ) (hS : ∀ t ∈ S, ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ u) :
    (fresh : ℝ) + (tailUp : ℝ) + (cardAll : ℝ) * (tryFail : ℝ) +
      ∑ t ∈ S, ((tryInt : ℝ) + fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j
        (u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ≤
      fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp (j + 1) u := by
  let cPrev : Nat → Nat := fun m =>
    fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m + if m = 0 then tryInt else 0
  have hchild_eq : ∀ t ∈ S,
      (tryInt : ℝ) + fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp j (u - ((t : ℝ) - c) ^ 2 / a ^ 2) =
      ∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m := fun t _ => by
    unfold fpEllipPoly
    rw [Finset.sum_range_succ']
    have hsplit := Finset.sum_range_succ'
      (fun m => (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m) (j + 1)
    rw [hsplit]
    simp only [cPrev, ite_true, pow_zero, mul_one, Nat.cast_add, Nat.succ_ne_zero, ite_false, add_zero]
    ring
  rw [Finset.sum_congr rfl hchild_eq, Finset.sum_comm]
  have hterm_le : ∀ m ∈ Finset.range (j + 2),
      ∑ t ∈ S, (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
        (cPrev m : ℝ) * (√u) ^ m +
          (natCdiv (2 * aBound (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
            (√u) ^ (m + 1) := fun m _ => by
    rw [← Finset.mul_sum]
    have hs := sum_sqrt_sub_sq_le m ha hu S hS
    have h1 : (cPrev m : ℝ) * ∑ t ∈ S, (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
        (cPrev m : ℝ) * ((√u) ^ m + 2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) * (√u) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    have h2 : (cPrev m : ℝ) * (2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) ≤
        (natCdiv (2 * aBound (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) := by
      have hd_pos : 0 < 1000 * wallisDen m := Nat.mul_pos (by decide) (wallisDen_pos m)
      have hcd := div_le_natCdiv (2 * aBound (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) hd_pos
      have ha_mul : (cPrev m : ℝ) * (2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) ≤
          (cPrev m : ℝ) * (2 * ((aBound (j + 1) : ℝ) / 1000) * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) := by
        have hfac : 0 ≤ (cPrev m : ℝ) * (2 * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) := by positivity
        nlinarith
      have heq : (cPrev m : ℝ) * (2 * ((aBound (j + 1) : ℝ) / 1000) * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) =
          ((2 * aBound (j + 1) * wallisNum m * cPrev m : Nat) : ℝ) / ((1000 * wallisDen m : Nat) : ℝ) := by
        push_cast; ring
      linarith [ha_mul, heq, hcd]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (sqrt_nonneg u) (m + 1))
    linarith
  have hsum_all := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib] at hsum_all
  have hfail_le : (cardAll : ℝ) * (tryFail : ℝ) ≤
      5 * (tryFail : ℝ) + (natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) * √u := by
    have hcd := div_le_natCdiv (2 * aBound (j + 1) * tryFail) 1000 (by decide)
    have h1 := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg tryFail)
    have h2 : 2 * a * (tryFail : ℝ) ≤ (natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) := by
      have ha_mul : 2 * a * (tryFail : ℝ) ≤ 2 * ((aBound (j + 1) : ℝ) / 1000) * (tryFail : ℝ) := by
        have : (0 : ℝ) ≤ 2 * (tryFail : ℝ) := by positivity
        nlinarith
      have heq : 2 * ((aBound (j + 1) : ℝ) / 1000) * (tryFail : ℝ) =
          ((2 * aBound (j + 1) * tryFail : Nat) : ℝ) / (1000 : ℝ) := by
        push_cast; ring
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg u)
    linarith
  have hrhs : fpEllipPoly aBound fresh tryLeaf tryInt tryFail tailUp (j + 1) u =
      ((fresh : ℝ) + (tailUp : ℝ) + 5 * (tryFail : ℝ)) +
      ((natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) * √u) +
      (∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√u) ^ m) +
      (∑ m ∈ Finset.range (j + 2),
        (natCdiv (2 * aBound (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
          (√u) ^ (m + 1)) := by
    unfold fpEllipPoly
    have hsplit : ∀ m ∈ Finset.range (j + 3),
        (fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp (j + 1) m : ℝ) * (√u) ^ m =
          (if m = 0 then ((fresh : ℝ) + (tailUp : ℝ) + 5 * (tryFail : ℝ)) * (√u) ^ m else 0) +
          (if m = 1 then (natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) * (√u) ^ m else 0) +
          (if m < j + 2 then (cPrev m : ℝ) * (√u) ^ m else 0) +
          (if 1 ≤ m ∧ m - 1 < j + 2 then
            (natCdiv (2 * aBound (j + 1) * wallisNum (m - 1) * cPrev (m - 1))
              (1000 * wallisDen (m - 1)) : ℝ) * (√u) ^ m
          else 0) := fun m _ => by
      have hnot10 : ¬(1 ≤ 0) := by decide
      by_cases h0 : m = 0
      · subst h0; simp only [fpEllipCoeff, cPrev, ite_true, zero_ne_one, ite_false, Nat.zero_lt_succ,
          hnot10, false_and, zero_add, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
      · by_cases h1 : m = 1
        · subst h1; simp only [fpEllipCoeff, cPrev, h0, ite_false, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          split_ifs <;> push_cast <;> ring
        · simp only [fpEllipCoeff, cPrev, h0, h1, ite_false, zero_add, add_zero]
          split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA0 : ∑ m ∈ Finset.range (j + 3),
        (if m = 0 then ((fresh : ℝ) + (tailUp : ℝ) + 5 * (tryFail : ℝ)) * (√u) ^ m else 0) =
        (fresh : ℝ) + (tailUp : ℝ) + 5 * (tryFail : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hA1 : ∑ m ∈ Finset.range (j + 3),
        (if m = 1 then (natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) * (√u) ^ m else 0) =
        (natCdiv (2 * aBound (j + 1) * tryFail) 1000 : ℝ) * √u := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hB : ∑ m ∈ Finset.range (j + 3), (if m < j + 2 then (cPrev m : ℝ) * (√u) ^ m else 0) =
        ∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√u) ^ m := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ite_false, add_zero]
      exact Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
    have hC : ∑ m ∈ Finset.range (j + 3),
        (if 1 ≤ m ∧ m - 1 < j + 2 then
          (natCdiv (2 * aBound (j + 1) * wallisNum (m - 1) * cPrev (m - 1))
            (1000 * wallisDen (m - 1)) : ℝ) * (√u) ^ m
        else 0) =
        ∑ m ∈ Finset.range (j + 2),
          (natCdiv (2 * aBound (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
            (√u) ^ (m + 1) := by
      rw [Finset.sum_range_succ']
      have hnot10 : ¬(1 ≤ 0) := by decide
      simp only [hnot10, false_and, ite_false, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < j + 2 := Finset.mem_range.mp hm
      have hge1 : 1 ≤ m + 1 := by omega
      simp only [hge1, true_and, Nat.add_sub_cancel, hm_lt, ite_true]
    rw [hA0, hA1, hB, hC]
  linarith

end HermiteSVP.Gen

end _mod_Submission_EllipsoidBound

section _mod_Submission_FPEnumMath

/-!
# Fixed-Point `<< 128` Fincke-Pohst Enumeration Mathematics (`FPEnumMath`)

100% pure mathematics (zero RV64IM state), reusable across Milestone A (`dim-32` exact SVP)
and Milestone B (`dim-64..1024` Gama-Nguyen slide tower block SVP oracle).

Proves:
1. Bit-exact fixed-point Fincke-Pohst step functions (`fpRem0`, `fpSj`, `fpQ128`, `fpRad64`,
   `fpLo`, `fpHi`, `fpTerm`, `fpRho`, `fpTailRho`).
2. `fp_interval_sound`: exact integer proof that `fpTerm < rem → fpLo ≤ xr ≤ fpHi`.
3. `fp_term_lower_real`, `fp_card_Icc_le`, `fpPadRem_step`, `fpRTop_div_D_le`: bridge to
   `EllipsoidBound.fpEllipPoly` for worst-case cycle certification.
4. `fp_x_abs_le`: backward-induction coordinate bound `|x t| ≤ U_max * (1502/1000)^(q-1-t)`.
5. `fp_rho_approx`: `|fpRho / 2^P - fpProjQForm| ≤ err` for arbitrary block `[a, a+q)`.
6. `fp_e0_in_tree` & `fp_best_is_exact_svp`: when `a = 0, q = k` and `err < 1/4`, the fixed-point
   minimizer is an **exact global shortest nonzero lattice vector**!
7. `blichfeldt_bound_of_check`: uniform computable `Nat` Blichfeldt (1914) verifier for `1 ≤ k ≤ 64`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Real HermiteSVP.FP

-- =====================================================================
-- 1. Fixed-Point Fincke-Pohst Functional Model
-- =====================================================================

/-- Initial fixed-point radius `rem0 = floor(1001 * D_a / 1000) + 1`. -/
def fpRem0 (D_a : Int) : Int := (1001 * D_a) / 1000 + 1

/-- Fixed-point partial Gram-Schmidt shift `sj_r = ∑_{t=r+1}^{q-1} x_t * MU[a+t, a+r]`. -/
def fpSj (MU : Nat → Nat → Int) (a r q : Nat) (x : Nat → Int) : Int :=
  ∑ t ∈ Finset.Ico (r + 1) q, x t * MU (a + t) (a + r)

/-- Scaled radius quotient `q128 = floor((rem << 128) / D_r) + 1`. -/
def fpQ128 (rem D_r : Int) : Nat := ((rem * (2 : Int) ^ 128) / D_r).toNat + 1

/-- Integer square-root radius `rad64 = isqrt(q128) + 1`. -/
def fpRad64 (rem D_r : Int) : Int := (Nat.sqrt (fpQ128 rem D_r) : Int) + 1

/-- Arithmetic right shift by `P - 64` bits: `sj64 = floor(sj / 2^(P - 64))`. -/
def fpSj64 (P : Nat) (sj : Int) : Int := sj / (2 : Int) ^ (P - 64)

/-- Lower integer endpoint `lo = floor((-sj64 - rad64 - 1) / 2^64)`. -/
def fpLo (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj - fpRad64 rem D_r - 1) / (2 : Int) ^ 64

/-- Upper integer endpoint `hi = floor((-sj64 + rad64) / 2^64)`. -/
def fpHi (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj + fpRad64 rem D_r) / (2 : Int) ^ 64

/-- Fixed-point level contribution `term = floor(floor(u^2 / 2^P) * D_r / 2^P)`. -/
def fpTerm (P : Nat) (D_r sj xr : Int) : Int :=
  let u := sj + xr * (2 : Int) ^ P
  let u2 := (u * u) / (2 : Int) ^ P
  (u2 * D_r) / (2 : Int) ^ P

/-- Tail sum of fixed-point level contributions on `[r, q)`. -/
def fpTailRho (P : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) (a r q : Nat) (x : Nat → Int) : Int :=
  ∑ j ∈ Finset.Ico r q, fpTerm P (D (a + j)) (fpSj MU a j q x) (x j)

/-- Full block fixed-point norm `rho_fp = ∑_{r < q} fpTerm_r`. -/
def fpRho (P : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat) (x : Nat → Int) : Int :=
  fpTailRho P MU D a 0 q x

theorem fpSj_congr_suffix {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ t, r < t → t < q → x t = y t) :
    fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  rw [h t (by omega) ht.2]

theorem fpTailRho_congr_suffix {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    {x y : Nat → Int} (h : ∀ t, r ≤ t → t < q → x t = y t) :
    fpTailRho P MU D a r q x = fpTailRho P MU D a r q y := by
  unfold fpTailRho
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 hj.2, fpSj_congr_suffix (fun t ht1 ht2 => h t (by omega) ht2)]

theorem fpTailRho_split {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    (hrq : r < q) (x : Nat → Int) :
    fpTailRho P MU D a r q x =
      fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho
  rw [Finset.sum_eq_sum_Ico_succ_bot hrq]

theorem fpTailRho_self {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat} (x : Nat → Int) :
    fpTailRho P MU D a q q x = 0 := by
  simp [fpTailRho]

theorem fpTerm_nonneg {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    0 ≤ fpTerm P D_r sj xr := by
  unfold fpTerm
  have hP : (0 : Int) < (2 : Int) ^ P := by positivity
  have hu2 : 0 ≤ (sj + xr * (2 : Int) ^ P) * (sj + xr * (2 : Int) ^ P) / (2 : Int) ^ P :=
    Int.ediv_nonneg (mul_self_nonneg _) hP.le
  exact Int.ediv_nonneg (mul_nonneg hu2 hD.le) hP.le

theorem fpTailRho_nonneg {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    (hD : ∀ j, r ≤ j → j < q → 0 < D (a + j)) (x : Nat → Int) :
    0 ≤ fpTailRho P MU D a r q x := by
  unfold fpTailRho
  refine Finset.sum_nonneg fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  exact fpTerm_nonneg (hD j hj.1 hj.2)

theorem fpRem0_gt {D_a : Int} (hD : 0 < D_a) : D_a < fpRem0 D_a := by
  unfold fpRem0
  have h1 : 1000 * D_a ≤ 1001 * D_a := by omega
  have h2 : D_a ≤ (1001 * D_a) / 1000 := by omega
  omega

theorem fpLo_le_fpHi {P : Nat} {D_r rem sj : Int} :
    fpLo P D_r rem sj ≤ fpHi P D_r rem sj := by
  unfold fpLo fpHi fpRad64
  have hrad : (0 : Int) < (Nat.sqrt (fpQ128 rem D_r) : Int) + 1 := by omega
  exact Int.ediv_le_ediv (by positivity) (by omega)

-- =====================================================================
-- 2. Exact Integer Interval Soundness (`fp_interval_sound`)
-- =====================================================================

/-- Pure integer soundness: if `fpTerm P D_r sj xr < rem`, then `fpLo ≤ xr ≤ fpHi`! -/
theorem fp_interval_sound {P : Nat} {D_r rem sj xr : Int}
    (hP : 128 ≤ P) (hD : 0 < D_r) (hrem : 0 < rem)
    (hlt : fpTerm P D_r sj xr < rem) :
    fpLo P D_r rem sj ≤ xr ∧ xr ≤ fpHi P D_r rem sj := by
  have h2P : (0 : Int) < (2 : Int) ^ P := by positivity
  have h264 : (0 : Int) < (2 : Int) ^ 64 := by positivity
  have h2Pm64 : (0 : Int) < (2 : Int) ^ (P - 64) := by positivity
  have h2P_split : (2 : Int) ^ P = (2 : Int) ^ 64 * (2 : Int) ^ (P - 64) := by
    rw [← pow_add, show 64 + (P - 64) = P by omega]
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hterm_eq : (u2 * D_r) / (2 : Int) ^ P < rem := hlt
  -- Step 1: u2 * D_r < rem * 2^P
  have hu2D_lt : u2 * D_r < rem * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hrem_nn : 0 ≤ (u2 * D_r) % (2 : Int) ^ P := Int.emod_nonneg _ h2P.ne'
    have hrem_lt : (u2 * D_r) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    nlinarith
  -- Step 2: u * u < (u2 + 1) * 2^P
  have huu_lt : u * u < (u2 + 1) * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hrem_lt : (u * u) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    dsimp only [u2] at hmod ⊢
    nlinarith
  -- Step 3: u * u * D_r < rem * 2^(2P) + D_r * 2^P
  have huuD_lt : u * u * D_r < rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P := by
    have h1 : u * u * D_r < (u2 + 1) * (2 : Int) ^ P * D_r :=
      mul_lt_mul_of_pos_right huu_lt hD
    have h2 : (u2 + 1) * (2 : Int) ^ P * D_r = (u2 * D_r) * (2 : Int) ^ P + D_r * (2 : Int) ^ P := by ring
    have h3 : (u2 * D_r) * (2 : Int) ^ P < (rem * (2 : Int) ^ P) * (2 : Int) ^ P :=
      mul_lt_mul_of_pos_right hu2D_lt h2P
    have h4 : (rem * (2 : Int) ^ P) * (2 : Int) ^ P = rem * (2 : Int) ^ (2 * P) := by
      rw [mul_assoc, ← pow_add, show P + P = 2 * P by omega]
    linarith
  -- Step 4: rad64^2 >= q128 + 1 > (rem * 2^128) / D_r + 1
  have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r := Int.ediv_nonneg (by positivity) hD.le
  have hq128_cast : (fpQ128 rem D_r : Int) = (rem * (2 : Int) ^ 128) / D_r + 1 := by
    unfold fpQ128; omega
  have hq128_gt : rem * (2 : Int) ^ 128 < (fpQ128 rem D_r : Int) * D_r := by
    have hmod := Int.mul_ediv_add_emod (rem * (2 : Int) ^ 128) D_r
    have hlt_m : (rem * (2 : Int) ^ 128) % D_r < D_r := Int.emod_lt_of_pos _ hD
    rw [hq128_cast]
    nlinarith
  have hrad_sq : (fpQ128 rem D_r : Int) + 1 ≤ fpRad64 rem D_r * fpRad64 rem D_r := by
    have hnat : fpQ128 rem D_r + 1 ≤ (Nat.sqrt (fpQ128 rem D_r) + 1) * (Nat.sqrt (fpQ128 rem D_r) + 1) := by
      have h1 := Nat.lt_succ_sqrt (fpQ128 rem D_r)
      simpa [Nat.succ_eq_add_one, Nat.pow_two] using Nat.succ_le_of_lt h1
    unfold fpRad64
    exact_mod_cast hnat
  -- Step 5: u^2 < (rad64 * 2^(P-64))^2
  have hpow_ge : (2 : Int) ^ P ≤ (2 : Int) ^ (2 * P - 128) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_eq1 : (2 : Int) ^ 128 * (2 : Int) ^ (2 * P - 128) = (2 : Int) ^ (2 * P) := by
    rw [← pow_add, show 128 + (2 * P - 128) = 2 * P by omega]
  have hpow_eq2 : (2 : Int) ^ (P - 64) * (2 : Int) ^ (P - 64) = (2 : Int) ^ (2 * P - 128) := by
    rw [← pow_add, show (P - 64) + (P - 64) = 2 * P - 128 by omega]
  have hrad_D_gt : u * u * D_r < (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
    have h2m_pos : (0 : Int) < (2 : Int) ^ (2 * P - 128) := by positivity
    have hA : rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P ≤
        (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) := by
      rw [add_mul, mul_assoc, hpow_eq1]
      nlinarith
    have hB : (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) <
        ((fpQ128 rem D_r : Int) + 1) * D_r * (2 : Int) ^ (2 * P - 128) := by
      have : rem * (2 : Int) ^ 128 + D_r < ((fpQ128 rem D_r : Int) + 1) * D_r := by linarith
      exact mul_lt_mul_of_pos_right this h2m_pos
    have hC : ((fpQ128 rem D_r : Int) + 1) * D_r * (2 : Int) ^ (2 * P - 128) ≤
        (fpRad64 rem D_r * fpRad64 rem D_r) * D_r * (2 : Int) ^ (2 * P - 128) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrad_sq hD.le) h2m_pos.le
    have hD_eq : (fpRad64 rem D_r * fpRad64 rem D_r) * D_r * (2 : Int) ^ (2 * P - 128) =
        (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
      rw [← hpow_eq2]; ring
    linarith
  have hu_sq_lt : u * u < (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) :=
    lt_of_mul_lt_mul_right hrad_D_gt hD.le
  have hrad_pos : 0 < fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by
    have : 0 < fpRad64 rem D_r := by unfold fpRad64; omega
    positivity
  have hu_lt : u < fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by nlinarith
  have hu_gt : -(fpRad64 rem D_r * (2 : Int) ^ (P - 64)) < u := by nlinarith
  -- Step 6: Split sj = fpSj64 * 2^(P-64) + r_sj with 0 <= r_sj < 2^(P-64)
  have hsj_mod := Int.mul_ediv_add_emod sj ((2 : Int) ^ (P - 64))
  have hrsj_nn : 0 ≤ sj % (2 : Int) ^ (P - 64) := Int.emod_nonneg _ h2Pm64.ne'
  have hrsj_lt : sj % (2 : Int) ^ (P - 64) < (2 : Int) ^ (P - 64) := Int.emod_lt_of_pos _ h2Pm64
  have hu_eq : u = (fpSj64 P sj + xr * (2 : Int) ^ 64) * (2 : Int) ^ (P - 64) + sj % (2 : Int) ^ (P - 64) := by
    dsimp only [u, fpSj64]
    rw [h2P_split]
    linarith [hsj_mod]
  set M64 : Int := (2 : Int) ^ 64 with hM64_def
  have hM64_pos : 0 < M64 := h264
  constructor
  · -- fpLo <= xr
    have h1 : -(fpRad64 rem D_r) * (2 : Int) ^ (P - 64) <
        (fpSj64 P sj + xr * M64 + 1) * (2 : Int) ^ (P - 64) := by
      linarith
    have h2 : -(fpRad64 rem D_r) < fpSj64 P sj + xr * M64 + 1 :=
      lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : -fpSj64 P sj - fpRad64 rem D_r - 1 < xr * M64 := by linarith
    unfold fpLo
    rw [← hM64_def]
    have hdiv_le : (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 ≤
        -fpSj64 P sj - fpRad64 rem D_r - 1 := by
      have hm := Int.mul_ediv_add_emod (-fpSj64 P sj - fpRad64 rem D_r - 1) M64
      have hnn := Int.emod_nonneg (-fpSj64 P sj - fpRad64 rem D_r - 1) hM64_pos.ne'
      have hcomm : M64 * ((-fpSj64 P sj - fpRad64 rem D_r - 1) / M64) =
          (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 := mul_comm _ _
      linarith
    have hlt_q : (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 < xr * M64 :=
      lt_of_le_of_lt hdiv_le h3
    exact le_of_lt (lt_of_mul_lt_mul_right hlt_q hM64_pos.le)
  · -- xr <= fpHi
    have h1 : (fpSj64 P sj + xr * M64) * (2 : Int) ^ (P - 64) <
        fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by
      linarith
    have h2 : fpSj64 P sj + xr * M64 < fpRad64 rem D_r :=
      lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : xr * M64 ≤ -fpSj64 P sj + fpRad64 rem D_r := by linarith
    unfold fpHi
    rw [← hM64_def]
    have hmod := Int.mul_ediv_add_emod (-fpSj64 P sj + fpRad64 rem D_r) M64
    have hlt_m := Int.emod_lt_of_pos (-fpSj64 P sj + fpRad64 rem D_r) hM64_pos
    have hadd : M64 * ((-fpSj64 P sj + fpRad64 rem D_r) / M64) + M64 =
        ((-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1) * M64 := by ring
    have hlt_q : xr * M64 < ((-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1) * M64 := by linarith
    have hlt_x : xr < (-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1 :=
      lt_of_mul_lt_mul_right hlt_q hM64_pos.le
    omega

-- =====================================================================
-- 3. Real Ellipsoid Bridge (`fp_term_lower_real`, `fp_card_Icc_le`, `fpPadRem`)
-- =====================================================================

/-- Real lower bound for `fpTerm`: loses at most `D_r / 2^P + 1` from the two integer floors. -/
theorem fp_term_lower_real {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D_r : ℝ) - ((D_r : ℝ) / (2 : ℝ) ^ P + 1) <
      (fpTerm P D_r sj xr : ℝ) := by
  have h2P_pos : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_R : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu2_gt : ((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1 < (u2 : ℝ) := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u * u) h2P_pos
    have hI : u * u < (u2 + 1) * (2 : Int) ^ P := by dsimp only [u2] at hm ⊢; nlinarith
    have hR : (u : ℝ) ^ 2 < ((u2 : ℝ) + 1) * (2 : ℝ) ^ P := by
      have : ((u * u : Int) : ℝ) < (((u2 + 1) * (2 : Int) ^ P : Int) : ℝ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℝ)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_R]; linarith
  have ht_gt : ((u2 : ℝ) * (D_r : ℝ)) / (2 : ℝ) ^ P - 1 < (fpTerm P D_r sj xr : ℝ) := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u2 * D_r) h2P_pos
    have hI : u2 * D_r < (fpTerm P D_r sj xr + 1) * (2 : Int) ^ P := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; nlinarith
    have hR : (u2 : ℝ) * (D_r : ℝ) < ((fpTerm P D_r sj xr : ℝ) + 1) * (2 : ℝ) ^ P := by
      exact_mod_cast hI
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_R]; linarith
  have hu_eq : ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 = ((u : ℝ) ^ 2) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by
    have huR : (u : ℝ) = (sj : ℝ) + (xr : ℝ) * (2 : ℝ) ^ P := by dsimp only [u]; push_cast; ring
    rw [huR]; field_simp; ring
  rw [hu_eq]
  have h1 : (((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1) * (D_r : ℝ) / (2 : ℝ) ^ P <
      ((u2 : ℝ) * (D_r : ℝ)) / (2 : ℝ) ^ P := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hu2_gt hDR) h2P_R
  have h2 : (((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1) * (D_r : ℝ) / (2 : ℝ) ^ P =
      ((u : ℝ) ^ 2) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (D_r : ℝ) - (D_r : ℝ) / (2 : ℝ) ^ P := by
    field_simp
  linarith

private theorem fp_card_Icc_le_aux {M64 : Int} {M64R : ℝ} {M128 : Int}
    {D_r rem sj64 rad64 : Int} {q128 : Nat} {R_top R_rem : ℝ}
    (h264_I : 0 < M64) (h264_R : 0 < M64R) (hM64R_ge2 : 2 ≤ M64R)
    (hM64_cast : (M64 : ℝ) = M64R) (hM128_cast : (M128 : ℝ) = M64R ^ 2)
    (hD : 0 < D_r) (hrem : 0 < rem) (hRtop : 0 < R_top) (hRrem : (rem : ℝ) ≤ R_rem)
    (hq128_eq : (q128 : Int) = (rem * M128) / D_r + 1)
    (hrad_eq : rad64 = (Nat.sqrt q128 : Int) + 1)
    (hle : (-sj64 - rad64 - 1) / M64 ≤ (-sj64 + rad64) / M64) :
    ((Finset.Icc ((-sj64 - rad64 - 1) / M64) ((-sj64 + rad64) / M64)).card : ℝ) ≤
      5 + 2 * √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  set lo : Int := (-sj64 - rad64 - 1) / M64
  set hi : Int := (-sj64 + rad64) / M64
  have hcard : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hZ : ((hi + 1 - lo).toNat : Int) = hi + 1 - lo := by omega
    have hR : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : Int) : ℝ) := by exact_mod_cast hZ
    rw [hR]; push_cast; ring
  have hhi_le : (hi : ℝ) ≤ (-(sj64 : ℝ) + (rad64 : ℝ)) / M64R := by
    have hm := Int.mul_ediv_add_emod (-sj64 + rad64) M64
    have hnn := Int.emod_nonneg (-sj64 + rad64) h264_I.ne'
    have hcomm : M64 * hi = hi * M64 := mul_comm _ _
    have hI : hi * M64 ≤ -sj64 + rad64 := by dsimp only [hi] at hm hcomm ⊢; linarith
    have hR : ((hi * M64 : Int) : ℝ) ≤ ((-sj64 + rad64 : Int) : ℝ) := by exact_mod_cast hI
    rw [Int.cast_mul, Int.cast_add, Int.cast_neg, hM64_cast] at hR
    exact (le_div_iff₀ h264_R).mpr hR
  have hlo_gt : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / M64R - 1 < (lo : ℝ) := by
    have hm := Int.mul_ediv_add_emod (-sj64 - rad64 - 1) M64
    have hlt := Int.emod_lt_of_pos (-sj64 - rad64 - 1) h264_I
    have hadd : M64 * lo + M64 = (lo + 1) * M64 := by ring
    have hI : -sj64 - rad64 - 1 < (lo + 1) * M64 := by dsimp only [lo] at hm hadd ⊢; linarith
    have hR : ((-sj64 - rad64 - 1 : Int) : ℝ) < (((lo + 1) * M64 : Int) : ℝ) := by exact_mod_cast hI
    rw [Int.cast_sub, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_add,
        Int.cast_one, hM64_cast] at hR
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h264_R]; linarith
  have hq128_le : (q128 : ℝ) ≤ (rem : ℝ) * M64R ^ 2 / (D_r : ℝ) + 1 := by
    have hm := Int.mul_ediv_add_emod (rem * M128) D_r
    have hnn := Int.emod_nonneg (rem * M128) hD.ne'
    have hcomm : D_r * ((rem * M128) / D_r) = ((rem * M128) / D_r) * D_r := mul_comm _ _
    have hI : ((rem * M128) / D_r) * D_r ≤ rem * M128 := by linarith
    have hR : (((rem * M128) / D_r : Int) : ℝ) * (D_r : ℝ) ≤ (rem : ℝ) * M64R ^ 2 := by
      have h1 : (((rem * M128) / D_r * D_r : Int) : ℝ) ≤ ((rem * M128 : Int) : ℝ) := by
        exact_mod_cast hI
      rw [Int.cast_mul, Int.cast_mul, hM128_cast] at h1; exact h1
    have hdiv := (le_div_iff₀ hDR).mpr hR
    have hcastR : ((q128 : Int) : ℝ) = ((((rem * M128) / D_r + 1 : Int) : ℝ)) := by
      exact_mod_cast hq128_eq
    rw [Int.cast_natCast, Int.cast_add, Int.cast_one] at hcastR
    linarith
  have hsqrt_le : (Nat.sqrt q128 : ℝ) ≤ √((rem : ℝ) / (D_r : ℝ)) * M64R + 1 := by
    set S : ℝ := (Nat.sqrt q128 : ℝ)
    set B : ℝ := √((rem : ℝ) / (D_r : ℝ)) * M64R
    have hS_nn : 0 ≤ S := Nat.cast_nonneg _
    have hB_nn : 0 ≤ B := by positivity
    have h1 : S ^ 2 ≤ (q128 : ℝ) := by
      have hnat := Nat.sqrt_le q128
      have hcast : ((Nat.sqrt q128 * Nat.sqrt q128 : Nat) : ℝ) ≤ (q128 : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      dsimp only [S]; rw [sq]; exact hcast
    have h2 : B ^ 2 = (rem : ℝ) * M64R ^ 2 / (D_r : ℝ) := by
      dsimp only [B]; rw [mul_pow, sq_sqrt (by positivity)]; ring
    have hsq : S ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
    nlinarith
  have hrad_le : (rad64 : ℝ) ≤ √((rem : ℝ) / (D_r : ℝ)) * M64R + 2 := by
    have hr : (rad64 : ℝ) = (((Nat.sqrt q128 : Int) + 1 : Int) : ℝ) := by exact_mod_cast hrad_eq
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hr
    linarith
  have hprod : √((rem : ℝ) / (D_r : ℝ)) ≤ √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have heq : R_top / (D_r : ℝ) * (R_rem / R_top) = R_rem / (D_r : ℝ) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hRrem hDR.le
  have hdiff : (hi : ℝ) - (lo : ℝ) + 1 ≤ (2 * (rad64 : ℝ) + 1) / M64R + 2 := by
    have : (-(sj64 : ℝ) + (rad64 : ℝ)) / M64R -
        ((-(sj64 : ℝ) - (rad64 : ℝ) - 1) / M64R - 1) + 1 =
        (2 * (rad64 : ℝ) + 1) / M64R + 2 := by ring
    linarith
  have h2rad : (2 * (rad64 : ℝ) + 1) / M64R ≤ 2 * √((rem : ℝ) / (D_r : ℝ)) + 5 / M64R := by
    rw [div_le_iff₀ h264_R]
    have : (2 * √((rem : ℝ) / (D_r : ℝ)) + 5 / M64R) * M64R =
        2 * (√((rem : ℝ) / (D_r : ℝ)) * M64R) + 5 := by field_simp
    linarith
  have h5 : (5 : ℝ) / M64R ≤ 3 := by rw [div_le_iff₀ h264_R]; linarith
  rw [hcard]
  linarith

/-- Interval cardinality upper bound: `(Finset.Icc lo hi).card ≤ 5 + 2 * √(R_top / D_r) * √(R_rem / R_top)`. -/
theorem fp_card_Icc_le {P : Nat} {D_r rem sj : Int} {R_top R_rem : ℝ}
    (hD : 0 < D_r) (hrem : 0 < rem) (hRtop : 0 < R_top) (hRrem : (rem : ℝ) ≤ R_rem) :
    ((Finset.Icc (fpLo P D_r rem sj) (fpHi P D_r rem sj)).card : ℝ) ≤
      5 + 2 * √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
  have hM128_nn : (0 : Int) ≤ (2 : Int) ^ 128 := pow_nonneg (by norm_num) 128
  have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r :=
    Int.ediv_nonneg (mul_nonneg hrem.le hM128_nn) hD.le
  exact fp_card_Icc_le_aux
    (M64 := (2 : Int) ^ 64) (M64R := (2 : ℝ) ^ 64) (M128 := (2 : Int) ^ 128)
    (sj64 := fpSj64 P sj) (rad64 := fpRad64 rem D_r) (q128 := fpQ128 rem D_r)
    (pow_pos (by norm_num) 64)
    (pow_pos (by norm_num) 64)
    (le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 64)))
    (by rw [Int.cast_pow, Int.cast_ofNat])
    (by rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul])
    hD hrem hRtop hRrem
    (by unfold fpQ128; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hq_nn])
    rfl
    (fpLo_le_fpHi (P := P) (D_r := D_r) (rem := rem) (sj := sj))

/-- Per-level real floor-loss cushion `D_j / 2^P + 1`. -/
noncomputable def fpDelta (P : Nat) (D_j : Int) : ℝ := (D_j : ℝ) / (2 : ℝ) ^ P + 1

/-- Padded real remainder at level `r`: absorbs all downstream floor losses in `0..r-1`. -/
noncomputable def fpPadRem (P : Nat) (D : Nat → Int) (a r : Nat) (rem : Int) : ℝ :=
  (rem : ℝ) + ∑ j ∈ Finset.range r, fpDelta P (D (a + j))

/-- Top padded real radius at level `q`. -/
noncomputable def fpRTop (P : Nat) (D : Nat → Int) (a q : Nat) : ℝ :=
  fpPadRem P D a q (fpRem0 (D a))

theorem fpPadRem_ge_rem {P : Nat} {D : Nat → Int} {a r : Nat} {rem : Int}
    (hD : ∀ j < r, 0 < D (a + j)) : (rem : ℝ) ≤ fpPadRem P D a r rem := by
  unfold fpPadRem fpDelta
  have hnn : 0 ≤ ∑ j ∈ Finset.range r, ((D (a + j) : ℝ) / (2 : ℝ) ^ P + 1) :=
    Finset.sum_nonneg fun j hj => by
      have : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD j (Finset.mem_range.mp hj)
      positivity
  linarith

theorem fpPadRem_pos {P : Nat} {D : Nat → Int} {a r : Nat} {rem : Int}
    (hrem : 0 < rem) (hD : ∀ j < r, 0 < D (a + j)) : 0 < fpPadRem P D a r rem := by
  have h1 := fpPadRem_ge_rem (P := P) (rem := rem) hD
  have h2 : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  linarith

theorem fpPadRem_step {P : Nat} {D : Nat → Int} {a r : Nat} {rem sj xr : Int}
    (hD : 0 < D (a + r)) :
    fpPadRem P D a r (rem - fpTerm P (D (a + r)) sj xr) <
      fpPadRem P D a (r + 1) rem -
        ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) := by
  unfold fpPadRem
  rw [Finset.sum_range_succ, Int.cast_sub]
  have hlow := fp_term_lower_real (P := P) (sj := sj) (xr := xr) hD
  unfold fpDelta
  linarith

/-- Normalized ellipsoid step: if `rem' = rem - fpTerm >= 1`, then
`(xr - c)^2 / a_r^2 < u(r+1)` AND `u(r) < u(r+1) - (xr - c)^2 / a_r^2`. -/
theorem fpPadRem_u_step {P : Nat} {D : Nat → Int} {a r q : Nat} {rem sj xr : Int}
    (hRtop : 0 < fpRTop P D a q) (hDr : 0 < D (a + r))
    (hD_lo : ∀ j < r, 0 < D (a + j)) (hrem' : 0 < rem - fpTerm P (D (a + r)) sj xr) :
    let aR := √(fpRTop P D a q / (D (a + r) : ℝ))
    let cR := -((sj : ℝ) / (2 : ℝ) ^ P)
    let u_hi := fpPadRem P D a (r + 1) rem / fpRTop P D a q
    let u_lo := fpPadRem P D a r (rem - fpTerm P (D (a + r)) sj xr) / fpRTop P D a q
    0 < aR ∧ ((xr : ℝ) - cR) ^ 2 / aR ^ 2 ≤ u_hi ∧ u_lo ≤ u_hi - ((xr : ℝ) - cR) ^ 2 / aR ^ 2 := by
  intro aR cR u_hi u_lo
  have hDr_R : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hDr
  have haR_pos : 0 < aR := Real.sqrt_pos.mpr (div_pos hRtop hDr_R)
  have haR_sq : aR ^ 2 = fpRTop P D a q / (D (a + r) : ℝ) := Real.sq_sqrt (div_pos hRtop hDr_R).le
  have hstep := fpPadRem_step (P := P) (D := D) (a := a) (r := r) (rem := rem) (sj := sj) (xr := xr) hDr
  have hpos_lo := fpPadRem_pos (P := P) (D := D) (a := a) (r := r) hrem' hD_lo
  have hdiv : u_lo < u_hi - ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) / fpRTop P D a q := by
    dsimp only [u_lo, u_hi]
    rw [← sub_div]
    exact div_lt_div_of_pos_right hstep hRtop
  have hterm_eq : ((xr : ℝ) - cR) ^ 2 / aR ^ 2 =
      ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) / fpRTop P D a q := by
    rw [haR_sq]; dsimp only [cR]; field_simp; ring
  rw [hterm_eq]
  have hu_lo_pos : 0 < u_lo := div_pos hpos_lo hRtop
  exact ⟨haR_pos, by linarith, by linarith⟩

/-- Bound `fpRTop / D[a + r] ≤ (1002 / 1000) * alpha^r` under `FPCholeskyInv` and cushion bound. -/
theorem fpRTop_div_D_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {a q r : Nat} (haq : a + q ≤ k) (hrq : r < q)
    (hcush : ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) ≤ (D a : ℝ) / 2000)
    (h1000 : (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) /
      (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P))) ≤ 1002 / 1000) :
    fpRTop P D a q / (D (a + r) : ℝ) ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := by
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (fp_D_pos inv (by omega)).2
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (fp_D_pos inv (by omega)).2
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hrem0_le : (fpRem0 (D a) : ℝ) ≤ (1001 / 1000 : ℝ) * (D a : ℝ) + 1 := by
    unfold fpRem0
    have hm := Int.mul_ediv_add_emod (1001 * D a) 1000
    have hnn := Int.emod_nonneg (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
    have hI : ((1001 * D a) / 1000) * 1000 ≤ 1001 * D a := by linarith
    have hR : ((((1001 * D a) / 1000 : Int) : ℝ)) * 1000 ≤ 1001 * (D a : ℝ) := by exact_mod_cast hI
    push_cast; linarith
  have hRtop_le : fpRTop P D a q ≤ (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have h1 : (1 / (D a : ℝ)) * (D a : ℝ) = 1 := one_div_mul_cancel hDa_pos.ne'
    linarith
  have heps_lt : 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P) ≤ 1 / 10000 := by
    have hQ : (311 / 100 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ P := inv.hP_big
    have hsmall : (311 / 100 : ℚ) ^ k * (100 * 10000) ≤ (2 : ℚ) ^ P := by
      have hnn : (0 : ℚ) ≤ (311 / 100 : ℚ) ^ k := by positivity
      nlinarith
    have hR : (311 / 100 : ℝ) ^ k * (100 * 10000) ≤ (2 : ℝ) ^ P := by
      have hcast := Rat.cast_le (K := ℝ).mpr hsmall
      push_cast at hcast
      norm_num at hcast ⊢
      exact hcast
    rw [show 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)
        = 100 * (311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P by ring]
    rw [div_le_iff₀ h2P_pos]
    linarith [hR]
  have hDa_err : (D a : ℝ) / (2 : ℝ) ^ P ≤ (1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B a (by omega) : ℝ) := by
    have hQ := (abs_le.mp (inv.hD_err a (by omega))).2
    have h8 : (311 / 100 : ℚ) ^ a ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1.le
    have h1 : (D a : ℚ) / (2 : ℚ) ^ P ≤ (1 + 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B a (by omega) := by
      have hdiv0 : (311 / 100 : ℚ) ^ a / (2 : ℚ) ^ P ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right h8 (by positivity)
      have hdiv : (311 / 100 : ℚ) ^ a / (2 : ℚ) ^ P ≤ 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P) := by
        have hnn : (0 : ℚ) ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P := by positivity
        linarith
      nlinarith
    have h1R : (((D a : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) ≤
        (((1 + 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B a (by omega) : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hDr_err : (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ P := by
    have hQ := (abs_le.mp (inv.hD_err (a + r) (by omega))).1
    have h8 : (311 / 100 : ℚ) ^ (a + r) ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1.le
    have h1 : (1 - 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ P := by
      have hdiv0 : (311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right h8 (by positivity)
      have hdiv : (311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P) := by
        have hnn : (0 : ℚ) ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P := by positivity
        linarith
      nlinarith
    have h1R : (((1 - 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B (a + r) (by omega) : ℚ) : ℝ) ≤
        (((D (a + r) : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hratio : (gsSqQ B a (by omega) : ℝ) ≤ (alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have hQ := fp_gsSqQ_ratio inv (l := a) (j := a + r) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hQ
    exact_mod_cast hQ
  have h1m_pos : (0 : ℝ) < 1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P) := by linarith
  have hDa_div_Dr : (D a : ℝ) / (D (a + r) : ℝ) ≤
      ((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by
    have hDa_le : (D a : ℝ) ≤ (1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ P :=
      (div_le_iff₀ h2P_pos).mp hDa_err
    have hDr_ge : (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P ≤ (D (a + r) : ℝ) :=
      (le_div_iff₀ h2P_pos).mp hDr_err
    rw [div_le_iff₀ hDr_pos]
    have h1 : (D a : ℝ) ≤ (1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P := by
      have : (0 : ℝ) ≤ (1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (2 : ℝ) ^ P := by positivity
      nlinarith
    have h2 : (1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P =
        ((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r *
          ((1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P) := by
      have hsub_ne : (2 : ℝ) ^ P - 100 * (311 / 100 : ℝ) ^ k ≠ 0 := by
        have hlt : 100 * (311 / 100 : ℝ) ^ k < (2 : ℝ) ^ P := by
          have hq : 100 * (311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P ≤ 1 / 10000 := by
            rw [← mul_div_assoc']; exact heps_lt
          rw [div_le_iff₀ h2P_pos] at hq
          linarith
        linarith
      field_simp [h1m_pos.ne', hsub_ne]
    have hcoeff_nn : 0 ≤ ((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by
      have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
      positivity
    nlinarith
  have hc_pos : (0 : ℝ) ≤ 1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ) := by positivity
  have halpha_nn : (0 : ℝ) ≤ (alpha : ℝ) ^ r := by
    have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
    positivity
  calc fpRTop P D a q / (D (a + r) : ℝ)
      ≤ ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * (D a : ℝ)) / (D (a + r) : ℝ) :=
        div_le_div_of_nonneg_right hRtop_le hDr_pos.le
    _ = (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
    _ ≤ (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          (((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hDa_div_Dr hc_pos
    _ = ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          ((1 + 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ P)))) * (alpha : ℝ) ^ r := by ring
    _ ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := mul_le_mul_of_nonneg_right h1000 halpha_nn

-- =====================================================================
-- 4. Coordinate Bounds & Projected Quadratic Form Accuracy
-- =====================================================================

/-- Exact rational projected squared norm of `∑_{t < q} x_t * π_a(b_{a+t})`. -/
noncomputable def fpProjQForm {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat) (haq : a + q ≤ k) (x : Nat → Int) : ℚ :=
  ∑ r ∈ Finset.range q,
    if hr : r < q then
      gsSqQ B (a + r) (by omega) *
        ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
    else 0

theorem fpProjQForm_full {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Nat → Int) :
    fpProjQForm B 0 k (by omega) x = (qform (gramMat B) (fun i => x i.val) : ℚ) := by
  rw [qform_eq_sum_gs B hdet]
  unfold fpProjQForm
  rw [← Fin.sum_univ_eq_sum_range (n := k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, dite_true, zero_add]
  congr 2
  have h1 : (∑ t ∈ Finset.Ioi j, (x t.val : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) =
      ∑ t : Fin k, (fun n => if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0) t.val := by
    have h2 : (∑ t : Fin k, (fun n => if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0) t.val) =
        ∑ t : Fin k, if j < t then (x t.val : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [t.isLt, dite_true, Fin.lt_def]
    rw [h2, ← Finset.sum_filter]
    congr 1; ext t; simp [Finset.mem_Ioi]
  rw [h1]
  have hsum := Fin.sum_univ_eq_sum_range (n := k) (fun n =>
      (if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0 : ℚ))
  rw [hsum]
  have hfilt : (Finset.range k).filter (fun t => j.val < t) = Finset.Ico (j.val + 1) k := by
    ext t; simp [Finset.mem_Ico]; omega
  rw [← hfilt, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have htk : t < k := Finset.mem_range.mp ht
  simp only [htk, dite_true]

/-- General telescoping backward induction for triangular-system coordinates `|x_r + ∑_{t>r} m_{t,r} x_t| ≤ U`. -/
theorem fp_tri_x_bound {q : Nat} {x : Nat → Int} {m : Nat → Nat → ℚ} {U : ℚ}
    (_hU : 0 ≤ U)
    (hm : ∀ t r, r < t → t < q → |m t r| ≤ 502 / 1000)
    (hu : ∀ r, r < q → |(x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| ≤ U) :
    (∀ r, r < q → |(x r : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ (q - 1 - r)) ∧
    (∀ r, r ≤ q → ∑ t ∈ Finset.Ico r q, |(x t : ℚ)| ≤
      U * ((1502 / 1000 : ℚ) ^ (q - r) - 1) / (502 / 1000)) := by
  have hmain : ∀ d, d ≤ q →
      (∀ t, q - d ≤ t → t < q → |(x t : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ (q - 1 - t)) ∧
      ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| ≤ U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000) := by
    intro d
    induction d with
    | zero =>
      intro _; exact ⟨fun t h1 h2 => by omega, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih_x, ih_s⟩ := ih (by omega)
      let r := q - (d + 1)
      have hr_lt : r < q := by omega
      have hico_eq : Finset.Ico (r + 1) q = Finset.Ico (q - d) q := by congr 1; omega
      have hsum_le : |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| ≤
          (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| := by
        rw [hico_eq, Finset.mul_sum]
        calc |∑ t ∈ Finset.Ico (q - d) q, (x t : ℚ) * m t r|
            ≤ ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ) * m t r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| * |m t r| :=
              Finset.sum_congr rfl fun t _ => abs_mul _ _
          _ ≤ ∑ t ∈ Finset.Ico (q - d) q, (502 / 1000 : ℚ) * |(x t : ℚ)| := by
              refine Finset.sum_le_sum fun t ht => ?_
              rw [Finset.mem_Ico] at ht
              have hmt := hm t r (by omega) ht.2
              have habs : (0 : ℚ) ≤ |(x t : ℚ)| := abs_nonneg _
              nlinarith
      have hxr_le : |(x r : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ d := by
        have htri : |(x r : ℚ)| ≤ |(x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| +
            |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| := by
          have := abs_sub ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r)
            (∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r)
          simpa only [add_sub_cancel_right] using this
        have hur := hu r hr_lt
        have hstep : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| ≤
            U * ((1502 / 1000 : ℚ) ^ d - 1) := by
          have := mul_le_mul_of_nonneg_left ih_s (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          have heq : (502 / 1000 : ℚ) * (U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000)) =
              U * ((1502 / 1000 : ℚ) ^ d - 1) := by ring
          linarith
        linarith
      constructor
      · intro t ht1 ht2
        by_cases hteq : t = r
        · subst hteq; rw [show q - 1 - r = d by omega]; exact hxr_le
        · exact ih_x t (by omega) ht2
      · rw [show Finset.Ico (q - (d + 1)) q = Finset.Ico r q from rfl,
            Finset.sum_eq_sum_Ico_succ_bot hr_lt, hico_eq]
        have hcomb : U * (1502 / 1000 : ℚ) ^ d + U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000) =
            U * ((1502 / 1000 : ℚ) ^ (d + 1) - 1) / (502 / 1000) := by
          rw [pow_succ]; ring
        linarith
  exact ⟨fun r hr => (hmain q le_rfl).1 r (by omega) hr,
         fun r hr => by have := (hmain (q - r) (by omega)).2; rwa [show q - (q - r) = r by omega] at this⟩

/-- Rational `fpTerm` bounds: `u^2 * (D_r/2^P) - (D_r/2^P + 1)/2^P < fpTerm/2^P ≤ u^2 * (D_r/2^P)`. -/
theorem fpTerm_div_bounds {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    let uQ : ℚ := (xr : ℚ) + (sj : ℚ) / (2 : ℚ) ^ P
    uQ ^ 2 * ((D_r : ℚ) / (2 : ℚ) ^ P) - ((D_r : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P <
      (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ∧
    (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ≤ uQ ^ 2 * ((D_r : ℚ) / (2 : ℚ) ^ P) := by
  intro uQ
  have h2P_I : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hDQ : (0 : ℚ) < (D_r : ℚ) := by exact_mod_cast hD
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu_eq : uQ ^ 2 = (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) := by
    have huQ : (u : ℚ) = (sj : ℚ) + (xr : ℚ) * (2 : ℚ) ^ P := by dsimp only [u]; push_cast; ring
    dsimp only [uQ]; rw [huQ]; field_simp; ring
  have hu2_le : (u2 : ℚ) ≤ (u : ℚ) ^ 2 / (2 : ℚ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u * u) h2P_I.ne'
    have hI : u2 * (2 : Int) ^ P ≤ u * u := by dsimp only [u2] at hm ⊢; linarith
    have hQ : (u2 : ℚ) * (2 : ℚ) ^ P ≤ (u : ℚ) ^ 2 := by
      have : ((u2 * (2 : Int) ^ P : Int) : ℚ) ≤ ((u * u : Int) : ℚ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℚ)]
    exact (le_div_iff₀ h2P_Q).mpr hQ
  have hu2_gt : (u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1 < (u2 : ℚ) := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u * u) h2P_I
    have hI : u * u < (u2 + 1) * (2 : Int) ^ P := by dsimp only [u2] at hm ⊢; nlinarith
    have hQ : (u : ℚ) ^ 2 < ((u2 : ℚ) + 1) * (2 : ℚ) ^ P := by
      have : ((u * u : Int) : ℚ) < (((u2 + 1) * (2 : Int) ^ P : Int) : ℚ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℚ)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_Q]; linarith
  have ht_le : (fpTerm P D_r sj xr : ℚ) ≤ (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u2 * D_r) h2P_I.ne'
    have hI : fpTerm P D_r sj xr * (2 : Int) ^ P ≤ u2 * D_r := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; linarith
    have hQ : (fpTerm P D_r sj xr : ℚ) * (2 : ℚ) ^ P ≤ (u2 : ℚ) * (D_r : ℚ) := by exact_mod_cast hI
    exact (le_div_iff₀ h2P_Q).mpr hQ
  have ht_gt : (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P - 1 < (fpTerm P D_r sj xr : ℚ) := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u2 * D_r) h2P_I
    have hI : u2 * D_r < (fpTerm P D_r sj xr + 1) * (2 : Int) ^ P := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; nlinarith
    have hQ : (u2 : ℚ) * (D_r : ℚ) < ((fpTerm P D_r sj xr : ℚ) + 1) * (2 : ℚ) ^ P := by exact_mod_cast hI
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_Q]; linarith
  rw [hu_eq]
  constructor
  · have h1 : ((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P < (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hu2_gt hDQ) h2P_Q
    have h2 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P - 1) / (2 : ℚ) ^ P <
        (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P :=
      div_lt_div_of_pos_right (by linarith) h2P_Q
    have h3 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P - 1) / (2 : ℚ) ^ P =
        (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) * ((D_r : ℚ) / (2 : ℚ) ^ P) -
          ((D_r : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by field_simp [h2P_Q.ne']; ring
    linarith
  · have h1 : (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P ≤ ((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu2_le hDQ.le) h2P_Q.le
    have h2 : (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ≤ (((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (ht_le.trans h1) h2P_Q.le
    have h3 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P) / (2 : ℚ) ^ P =
        (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) * ((D_r : ℚ) / (2 : ℚ) ^ P) := by field_simp [h2P_Q.ne']
    linarith

/-- Unified fixed-point accuracy lemma: given `|u_fp r| ≤ U` and `∑ |x_t| ≤ X_sum`,
bounds `|fpRho / 2^P - fpProjQForm|` across the entire block `[a, a+q)`. -/
theorem fp_rho_approx_of_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha M_sq : ℚ}
    (inv : FPCholeskyInv B MU D k P alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ M_sq)
    {a q : Nat} (haq : a + q ≤ k) {x : Nat → Int} {U X_sum : ℚ}
    (hU : 0 ≤ U) (hX : 0 ≤ X_sum) (hM : 0 ≤ M_sq)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum)
    (hu_fp : ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U) :
    let eps8 : ℚ := (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P
    let du : ℚ := 152 * X_sum * eps8
    |(fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x| ≤
      (q : ℚ) * (((2 * U + du) * du + U ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
  intro eps8 du
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have heps_nn : 0 ≤ eps8 := by dsimp only [eps8]; positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    dsimp only [eps8]
    rw [div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith [inv.hP_big]
  have hdu_nn : 0 ≤ du := by dsimp only [du]; positivity
  have hrho_eq : (fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x =
      ∑ r ∈ Finset.range q,
        ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0) := by
    unfold fpRho fpTailRho fpProjQForm
    rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hrho_eq]
  have hterm_err : ∀ r ∈ Finset.range q,
      |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        if hr : r < q then
          gsSqQ B (a + r) (by omega) *
            ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
        else 0| ≤
      ((2 * U + du) * du + U ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    simp only [hr, dite_true]
    let u_fp : ℚ := (x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P
    let u_ex : ℚ := (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
    have hufp_le : |u_fp| ≤ U := hu_fp r hr
    -- 1. |u_fp - u_ex| <= du
    have hdu_bound : |u_fp - u_ex| ≤ du := by
      have hdiff : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) := by
        dsimp only [u_fp, u_ex, fpSj]
        rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq : t < q := (Finset.mem_Ico.mp ht).2
        simp only [htq, dite_true, Int.cast_mul]; ring
      rw [hdiff]
      have h1 : |∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤
          ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (152 * eps8) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [Finset.mem_Ico] at ht
        simp only [ht.2, dite_true, abs_mul]
        have hmu_e := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
        have h8 : (311 / 100 : ℚ) ^ (a + r) ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have he_le : 152 * ((311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 152 * eps8 := by
          dsimp only [eps8]
          have : (311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P :=
            div_le_div_of_nonneg_right h8 h2P_pos.le
          linarith
        exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
          (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (152 * eps8) := h1
        _ ≤ X_sum * (152 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hsumX) (by positivity)
        _ = du := by dsimp only [du]; ring
    -- 2. |u_fp^2 - u_ex^2| <= (2*U + du) * du
    have husq_bound : |u_fp ^ 2 - u_ex ^ 2| ≤ (2 * U + du) * du := by
      have hfac : u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |u_fp + u_ex| ≤ 2 * U + du := by
        have h1 : u_fp + u_ex = 2 * u_fp - (u_fp - u_ex) := by ring
        rw [h1]
        calc |2 * u_fp - (u_fp - u_ex)| ≤ |2 * u_fp| + |u_fp - u_ex| := abs_sub _ _
          _ = 2 * |u_fp| + |u_fp - u_ex| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * U + du := by linarith
      calc |u_fp - u_ex| * |u_fp + u_ex| ≤ du * (2 * U + du) :=
            mul_le_mul hdu_bound hsum_le (abs_nonneg _) hdu_nn
        _ = (2 * U + du) * du := by ring
    -- 3. Combine the 3 error terms via triangle inequality
    have hDr_pos := (fp_D_pos inv (by omega : a + r < k)).2
    have htb := fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos
    have hgs_pos : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1
    have hgs_M : gsSqQ B (a + r) (by omega) ≤ M_sq := hgs_le (a + r) (by omega)
    have hD_err : |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)| ≤
        (100 * eps8) * gsSqQ B (a + r) (by omega) := by
      have h1 := inv.hD_err (a + r) (by omega)
      have h8 : (311 / 100 : ℚ) ^ (a + r) ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : (311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ eps8 := div_le_div_of_nonneg_right h8 h2P_pos.le
      have h100 : 100 * ((311 / 100 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 100 * eps8 :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h100 hgs_pos.le)
    have hD_le_2M : (D (a + r) : ℚ) / (2 : ℚ) ^ P ≤ 2 * M_sq := by
      have := (abs_le.mp hD_err).2
      nlinarith
    have h1_abs : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P := by
      rw [abs_le]
      have hdiv : ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      constructor <;> linarith [htb.1, htb.2]
    have h2_abs : |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| ≤
        U ^ 2 * (100 * eps8) * M_sq := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_fp)]
      have hufp_sq : u_fp ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs u_fp]; exact pow_le_pow_left₀ (abs_nonneg _) hufp_le 2
      calc u_fp ^ 2 * |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)|
          ≤ U ^ 2 * ((100 * eps8) * gsSqQ B (a + r) (by omega)) :=
            mul_le_mul hufp_sq hD_err (abs_nonneg _) (sq_nonneg U)
        _ ≤ U ^ 2 * ((100 * eps8) * M_sq) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgs_M (mul_nonneg (by norm_num) heps_nn)) (sq_nonneg U)
        _ = U ^ 2 * (100 * eps8) * M_sq := by ring
    have h3_abs : |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        (2 * U + du) * du * M_sq := by
      rw [show u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2 =
          (u_fp ^ 2 - u_ex ^ 2) * gsSqQ B (a + r) (by omega) by ring,
          abs_mul, abs_of_nonneg hgs_pos.le]
      exact mul_le_mul husq_bound hgs_M hgs_pos.le (by positivity)
    have htri : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| +
        |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| +
        |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| := by
      have t1 := abs_sub_le ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P)
        (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      have t2 := abs_sub_le (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P))
        (u_fp ^ 2 * gsSqQ B (a + r) (by omega)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      linarith
    have hrhs_eq : (2 * M_sq + 1) / (2 : ℚ) ^ P + U ^ 2 * (100 * eps8) * M_sq + (2 * U + du) * du * M_sq =
        ((2 * U + du) * du + U ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by ring
    linarith
  calc _ ≤ ∑ r ∈ Finset.range q,
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range q,
        (((2 * U + du) * du + U ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) :=
        Finset.sum_le_sum hterm_err
    _ = (q : ℚ) * (((2 * U + du) * du + U ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `e_0 = (1, 0, ..., 0)` has `fpRho = D a < fpRem0 (D a)`. -/
theorem fp_e0_in_tree {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat}
    (hq : 0 < q) (hDa : 0 < D a) :
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    fpRho P MU D a q e0 = D a ∧ fpRho P MU D a q e0 < fpRem0 (D a) := by
  intro e0
  have h2P : (0 : Int) < (2 : Int) ^ P := by positivity
  have hsj0 : ∀ r, fpSj MU a r q e0 = 0 := fun r => by
    unfold fpSj
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    simp [e0, show t ≠ 0 by omega]
  have ht0 : fpTerm P (D (a + 0)) (fpSj MU a 0 q e0) (e0 0) = D a := by
    rw [hsj0 0]; simp only [e0, ite_true, add_zero, fpTerm, zero_add, one_mul]
    rw [Int.mul_ediv_cancel _ h2P.ne', Int.mul_ediv_cancel_left _ h2P.ne']
  have ht_pos : ∀ r, 0 < r → fpTerm P (D (a + r)) (fpSj MU a r q e0) (e0 r) = 0 := fun r hr => by
    rw [hsj0 r]; simp [e0, show r ≠ 0 by omega, fpTerm]
  have hrho : fpRho P MU D a q e0 = D a := by
    unfold fpRho fpTailRho
    rw [Finset.sum_eq_sum_Ico_succ_bot hq, ht0]
    have hrest : ∑ j ∈ Finset.Ico 1 q, fpTerm P (D (a + j)) (fpSj MU a j q e0) (e0 j) = 0 :=
      Finset.sum_eq_zero fun j hj => ht_pos j (by rw [Finset.mem_Ico] at hj; omega)
    linarith
  exact ⟨hrho, hrho.symm ▸ fpRem0_gt hDa⟩

/-- Helper: under `FPCholeskyInv`, `|MU[a+t, a+r] / 2^P| ≤ 502 / 1000`. -/
theorem fp_mu_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {i j : Nat} (hi : i < k) (hj : j < i) :
    |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
  have hmu := inv.hmu i j hi hj
  have herr := inv.hMU_err i j hi hj
  have h8 : (311 / 100 : ℚ) ^ j ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h4 : 152 * ((311 / 100 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
    have hdiv : (311 / 100 : ℚ) ^ j / (2 : ℚ) ^ P ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right h8 h2P_pos.le
    have hbig : (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P ≤ 1 / 100000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith [inv.hP_big]
    linarith
  have htri : |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤
      |(MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| + |gsMuQ B i j hi (by omega)| := by
    have := abs_add_le ((MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega))
      (gsMuQ B i j hi (by omega))
    simpa only [sub_add_cancel] using this
  linarith

/-- Helper: for any vector `x` in the fixed-point tree (`fpRho x < fpRem0 (D a)`),
every level satisfies `|u_fp r| ≤ U` when `(fpRem0 (D a) + D(a+r)/2^P + 1) / D(a+r) ≤ U^2`. -/
theorem fp_u_abs_of_in_tree {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {a q : Nat} (haq : a + q ≤ k) {x : Nat → Int} {U : ℚ} (hU : 0 ≤ U)
    (htree : fpRho P MU D a q x < fpRem0 (D a))
    (hU_sq : ∀ r, r < q → ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (D (a + r) : ℚ) ≤ U ^ 2) :
    ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U := by
  intro r hr
  have hDr_pos := (fp_D_pos inv (by omega : a + r < k)).2
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  -- fpTerm r <= fpRho < fpRem0
  have hterm_le : fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRho P MU D a q x := by
    unfold fpRho fpTailRho
    exact Finset.single_le_sum (fun j hj => fpTerm_nonneg (fp_D_pos inv (by rw [Finset.mem_Ico] at hj; omega)).2)
      (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)
  have hterm_lt : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) < (fpRem0 (D a) : ℚ) := by
    exact_mod_cast lt_of_le_of_lt hterm_le htree
  have htb := (fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos).1
  have hsq_lt : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 ≤ U ^ 2 := by
    have h1 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) <
        ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by
      have : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P < (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P :=
        div_lt_div_of_pos_right hterm_lt h2P_Q
      have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P + ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by ring
      linarith
    have h2 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) <
        (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 h2P_Q
      have hL : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
          ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) := by field_simp
      have hR : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P * (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by field_simp
      linarith
    have h3 := (le_div_iff₀ hDr_Q).mpr h2.le
    exact h3.trans (hU_sq r hr)
  have habs_sq : |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ^ 2 ≤ U ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P)]

/-- **Exact Global SVP Theorem (Milestone A):**
When `a = 0, q = k` and the fixed-point precision error is `< 1 / 4000`, the fixed-point
Fincke-Pohst minimizer `bestX` is an **EXACT global shortest nonzero lattice vector**! -/
theorem fp_best_is_exact_svp {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha M_sq U : ℚ}
    (hk : 0 < k) (inv : FPCholeskyInv B MU D k P alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ M_sq)
    (hU : 0 ≤ U) (hM : 0 ≤ M_sq)
    (hU_sq : ∀ r, r < k → ((fpRem0 (D 0) : ℚ) + (D r : ℚ) / (2 : ℚ) ^ P + 1) / (D r : ℚ) ≤ U ^ 2)
    (hU_ex : ∀ r, r < k → alpha ^ r ≤ U ^ 2)
    (hPrec :
      let X_sum : ℚ := U * ((1502 / 1000 : ℚ) ^ k - 1) / (502 / 1000)
      let eps8 : ℚ := (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P
      let du : ℚ := 152 * X_sum * eps8
      du ≤ 1 ∧
      (k : ℚ) * (((2 * (U + 1) + du) * du + (U + 1) ^ 2 * (100 * eps8) + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) < 1 / 4000)
    {bestX : Nat → Int}
    (hbest_nz : ∃ t < k, bestX t ≠ 0)
    (hbest_tree : fpRho P MU D 0 k bestX < fpRem0 (D 0))
    (hbest_min : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho P MU D 0 k y < fpRem0 (D 0) →
      fpRho P MU D 0 k bestX ≤ fpRho P MU D 0 k y) :
    ∀ y : Fin k → Int, y ≠ 0 →
      qform (gramMat B) (fun i => bestX i.val) ≤ qform (gramMat B) y := by
  intro y hy_ne
  let X_sum : ℚ := U * ((1502 / 1000 : ℚ) ^ k - 1) / (502 / 1000)
  let eps8 : ℚ := (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P
  let du : ℚ := 152 * X_sum * eps8
  have hX_nn : 0 ≤ X_sum := by
    dsimp only [X_sum]
    have h1 : (1 : ℚ) ≤ (1502 / 1000 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have : 0 ≤ U * ((1502 / 1000 : ℚ) ^ k - 1) := mul_nonneg hU (by linarith)
    positivity
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  -- Error bound for bestX
  have hbest_u : ∀ r, r < k → |(bestX r : ℚ) + (fpSj MU 0 r k bestX : ℚ) / (2 : ℚ) ^ P| ≤ U :=
    fp_u_abs_of_in_tree inv (by omega) hU hbest_tree (by simpa using hU_sq)
  have hbest_tri := fp_tri_x_bound (q := k) (x := bestX)
    (m := fun t r => (MU t r : ℚ) / (2 : ℚ) ^ P) (U := U) hU
    (fun t r hrt htk => fp_mu_abs_le inv htk hrt)
    (fun r hr => by
      have h1 := hbest_u r hr
      have h2 : (fpSj MU 0 r k bestX : ℚ) / (2 : ℚ) ^ P =
          ∑ t ∈ Finset.Ico (r + 1) k, (bestX t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul, mul_div_assoc]
      rwa [← h2])
  have hbest_sumX : ∑ t ∈ Finset.range k, |(bestX t : ℚ)| ≤ X_sum := by
    have := hbest_tri.2 0 (Nat.zero_le k)
    rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
  have hbest_err : |(fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) (fun i => bestX i.val) : ℚ)| < 1 / 4000 := by
    rw [← fpProjQForm_full B inv.hdet bestX]
    have h1 := fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := bestX)
      (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM hbest_sumX (fun r hr => (hbest_u r hr).trans (by linarith))
    exact lt_of_le_of_lt h1 hPrec.2
  -- Case split on qform y <= gsSqQ B 0 vs > gsSqQ B 0
  have hgs0_ge1 : (1 : ℚ) ≤ gsSqQ B 0 hk := by
    have h := fp_gsSqQ_lower inv hk; simp only [pow_zero, one_mul] at h; exact h
  by_cases hy_big : gsSqQ B 0 hk < (qform (gramMat B) y : ℚ)
  · -- Compare bestX against e0 = (1, 0, ..., 0)
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have hD0_pos := (fp_D_pos inv hk).2
    have he0 := fp_e0_in_tree (P := P) (MU := MU) (D := D) (a := 0) (q := k) hk hD0_pos
    have hmin_e0 : fpRho P MU D 0 k bestX ≤ D 0 := by
      have := hbest_min e0 ⟨0, hk, by simp [e0]⟩ he0.2
      rwa [he0.1] at this
    have hD0_err : |(D 0 : ℚ) / (2 : ℚ) ^ P - gsSqQ B 0 hk| ≤ (1 / 10000 : ℚ) * gsSqQ B 0 hk := by
      have h1 := inv.hD_err 0 hk
      have h8 : (311 / 100 : ℚ) ^ 0 ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hbase : (311 / 100 : ℚ) ^ 0 ≤ (311 / 100 : ℚ) ^ k := h8
      have hPge : (100000000 : ℚ) ≤ (2 : ℚ) ^ P := by
        have hk1 : (1 : ℚ) ≤ (311 / 100 : ℚ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [inv.hP_big]
      have he : 100 * ((311 / 100 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
        rw [mul_div_assoc', div_le_iff₀ h2P_Q]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right he (by linarith))
    -- Wait: qform e0 = gsSqQ B 0 is an integer! So gsSqQ B 0 + 1 <= qform y!
    have hgs0_int : gsSqQ B 0 hk = (qform (gramMat B) (fun i => e0 i.val) : ℚ) := by
      rw [← fpProjQForm_full B inv.hdet e0]
      unfold fpProjQForm
      have hzero : ∀ r (hr : r < k),
          (∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (e0 t : ℚ) * gsMuQ B (0 + t) (0 + r) (by omega) (by omega) else 0) = 0 := by
        intro r hr
        refine Finset.sum_eq_zero fun t ht => ?_
        have h1 : t ≠ 0 := by rw [Finset.mem_Ico] at ht; omega
        simp [e0, h1]
      rw [Finset.sum_eq_single 0]
      · simp only [hk, dite_true, hzero 0 hk]; simp [e0]
      · intro r hr_mem hr0
        have hr : r < k := Finset.mem_range.mp hr_mem
        simp only [hr, dite_true, hzero r hr]; simp [e0, hr0]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    -- Actually wait: if gsSqQ 0 is large, (1/10000)*gsSqQ 0 could exceed 1!
    -- Instead, use fp_rho_approx directly on e0! (e0 has u_fp = 1 at r=0 and 0 elsewhere, sumX = 1!)
    have he0_u : ∀ r, r < k → |(e0 r : ℚ) + (fpSj MU 0 r k e0 : ℚ) / (2 : ℚ) ^ P| ≤ U :=
      fp_u_abs_of_in_tree inv (by omega) hU he0.2 (by simpa using hU_sq)
    have he0_tri := fp_tri_x_bound (q := k) (x := e0)
      (m := fun t r => (MU t r : ℚ) / (2 : ℚ) ^ P) (U := U) hU
      (fun t r hrt htk => fp_mu_abs_le inv htk hrt)
      (fun r hr => by
        have h1 := he0_u r hr
        have h2 : (fpSj MU 0 r k e0 : ℚ) / (2 : ℚ) ^ P =
            ∑ t ∈ Finset.Ico (r + 1) k, (e0 t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P) := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul, mul_div_assoc]
        rwa [← h2])
    have he0_sumX : ∑ t ∈ Finset.range k, |(e0 t : ℚ)| ≤ X_sum := by
      have := he0_tri.2 0 (Nat.zero_le k)
      rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
    have he0_err : |(fpRho P MU D 0 k e0 : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) (fun i => e0 i.val) : ℚ)| < 1 / 4000 := by
      rw [← fpProjQForm_full B inv.hdet e0]
      exact lt_of_le_of_lt (fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := e0)
        (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM he0_sumX (fun r hr => (he0_u r hr).trans (by linarith))) hPrec.2
    have hrho_le_Q : (fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P ≤ (fpRho P MU D 0 k e0 : ℚ) / (2 : ℚ) ^ P := by
      rw [he0.1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmin_e0) h2P_Q.le
    have hq_lt : (qform (gramMat B) (fun i => bestX i.val) : ℚ) < (qform (gramMat B) y : ℚ) + 1 := by
      have hb := (abs_lt.mp hbest_err).1
      have he := (abs_lt.mp he0_err).2
      linarith
    have hq_int : qform (gramMat B) (fun i => bestX i.val) < qform (gramMat B) y + 1 := by exact_mod_cast hq_lt
    omega
  · -- Case 2: qform y <= gsSqQ B 0 -> show y is inside fpRho < fpRem0!
    push Not at hy_big
    let yN : Nat → Int := fun t => if ht : t < k then y ⟨t, ht⟩ else 0
    have hyN_eq : (fun i : Fin k => yN i.val) = y := by
      funext i; simp [yN, i.isLt]
    have hyN_nz : ∃ t < k, yN t ≠ 0 := by
      by_contra h
      push Not at h
      apply hy_ne
      funext i
      have := h i.val i.isLt
      simpa [yN, i.isLt] using this
    -- Exact GS terms are all <= gsSqQ B 0, so |u_ex r| <= U
    have hy_uex : ∀ r (hr : r < k),
        |(yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)| ≤ U := by
      intro r hr
      have hq := fpProjQForm_full B inv.hdet yN
      rw [hyN_eq] at hq
      have hterm_le : gsSqQ B r hr *
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ (qform (gramMat B) y : ℚ) := by
        rw [← hq]; unfold fpProjQForm
        have h1 := Finset.single_le_sum (f := fun j =>
            if hj : j < k then
              gsSqQ B (0 + j) (by omega) *
                ((yN j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) k,
                  if ht : t < k then (yN t : ℚ) * gsMuQ B (0 + t) (0 + j) (by omega) (by omega) else 0) ^ 2
            else 0)
          (fun j _ => by
            split_ifs with hj
            · exact mul_nonneg (bStar_props B inv.hdet (0 + j) (by omega)).2.1.le (sq_nonneg _)
            · exact le_rfl)
          (Finset.mem_range.mpr hr)
        simpa only [hr, dite_true, zero_add] using h1
      have hgsr_pos : 0 < gsSqQ B r hr := (bStar_props B inv.hdet r hr).2.1
      have hrat := fp_gsSqQ_ratio inv (l := 0) (j := r) (Nat.zero_le r) hr
      simp only [Nat.sub_zero] at hrat
      have hsum_eq : (∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)) =
          ∑ t ∈ Finset.Ico (r + 1) k, if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0 :=
        Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      rw [hsum_eq]
      have hsq : ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ U ^ 2 := by
        have h1 : gsSqQ B r hr * ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ alpha ^ r * gsSqQ B r hr :=
          (hterm_le.trans hy_big).trans hrat
        have h2 : ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ alpha ^ r := by
          nlinarith
        exact h2.trans (hU_ex r hr)
      have habs_sq : |(yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0| ^ 2 ≤ U ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
        if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0)]
    -- Backward induction gives ∑ |yN t| <= X_sum
    have hy_tri := fp_tri_x_bound (q := k) (x := yN)
      (m := fun t r => if ht : t < k then if hr : r < k then gsMuQ B t r ht hr else 0 else 0)
      (U := U) hU
      (fun t r hrt htk => by
        have hrk : r < k := by omega
        simp only [htk, hrk, dite_true]
        exact (inv.hmu t r htk hrt).trans (by norm_num))
      (fun r hr => by
        have h1 := hy_uex r hr
        have hcongr : (∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then if hr' : r < k then gsMuQ B t r ht hr' else 0 else 0)) =
            ∑ t ∈ Finset.Ico (r + 1) k, (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0) :=
          Finset.sum_congr rfl fun t _ => by simp only [hr, dite_true]
        rwa [hcongr])
    have hy_sumX : ∑ t ∈ Finset.range k, |(yN t : ℚ)| ≤ X_sum := by
      have := hy_tri.2 0 (Nat.zero_le k)
      rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
    -- Bound |u_fp(yN) r| <= U + du <= U + 1
    have hy_ufp : ∀ r, r < k → |(yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P| ≤ U + 1 := by
      intro r hr
      have hdiff : ((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)) =
          ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P - if ht : t < k then gsMuQ B t r ht hr else 0) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by
          simp only [zero_add, Int.cast_mul, mul_div_assoc, mul_sub]
      have hdu_y : |((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0))| ≤ du := by
        rw [hdiff]
        have h1 : |∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P - if ht : t < k then gsMuQ B t r ht hr else 0)| ≤
            ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| * (152 * eps8) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          rw [Finset.mem_Ico] at ht
          simp only [ht.2, dite_true, abs_mul]
          have hmu_e := inv.hMU_err t r ht.2 (by omega)
          have h8 : (311 / 100 : ℚ) ^ r ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have he_le : 152 * ((311 / 100 : ℚ) ^ r / (2 : ℚ) ^ P) ≤ 152 * eps8 := by
            dsimp only [eps8]
            have : (311 / 100 : ℚ) ^ r / (2 : ℚ) ^ P ≤ (311 / 100 : ℚ) ^ k / (2 : ℚ) ^ P :=
              div_le_div_of_nonneg_right h8 h2P_Q.le
            linarith
          exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
        rw [← Finset.sum_mul] at h1
        have hsub : ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| ≤ ∑ t ∈ Finset.range k, |(yN t : ℚ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            (fun _ _ _ => abs_nonneg _)
        calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)|) * (152 * eps8) := h1
          _ ≤ X_sum * (152 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hy_sumX) (by dsimp only [eps8]; positivity)
          _ = du := by dsimp only [du]; ring
      have htri := abs_add_le
        (((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)))
        ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0))
      simp only [sub_add_cancel] at htri
      have hdu_le1 : du ≤ 1 := hPrec.1
      linarith [hy_uex r hr, hdu_le1]
    -- Apply unified fp_rho_approx_of_bounds to yN!
    have hy_err : |(fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) y : ℚ)| < 1 / 4000 := by
      have hfull := fpProjQForm_full B inv.hdet yN
      rw [hyN_eq] at hfull
      rw [← hfull]
      exact lt_of_le_of_lt (fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := yN)
        (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM hy_sumX hy_ufp) hPrec.2
    -- Show fpRho yN < fpRem0 (D 0)!
    have hy_in_tree : fpRho P MU D 0 k yN < fpRem0 (D 0) := by
      have hD0_ge : (1 - 1 / 10000 : ℚ) * gsSqQ B 0 hk ≤ (D 0 : ℚ) / (2 : ℚ) ^ P := by
        have h1 := (abs_le.mp (inv.hD_err 0 hk)).1
        have h8k : (311 / 100 : ℚ) ^ 0 ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hPge : (100000000 : ℚ) ≤ (2 : ℚ) ^ P := by
          have hk1 : (1 : ℚ) ≤ (311 / 100 : ℚ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith [inv.hP_big]
        have h8 : 100 * ((311 / 100 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
          rw [mul_div_assoc', div_le_iff₀ h2P_Q]; linarith
        nlinarith
      have hrem0_ge : (1001 / 1000 : ℚ) * (D 0 : ℚ) < (fpRem0 (D 0) : ℚ) := by
        unfold fpRem0
        have hm := Int.mul_ediv_add_emod (1001 * D 0) 1000
        have hlt := Int.emod_lt_of_pos (1001 * D 0) (by norm_num : (0 : Int) < 1000)
        have hI : 1001 * D 0 < ((1001 * D 0) / 1000 + 1) * 1000 := by nlinarith
        have hQ : 1001 * (D 0 : ℚ) < ((((1001 * D 0) / 1000 + 1 : Int) : ℚ)) * 1000 := by exact_mod_cast hI
        push_cast at hQ ⊢; linarith
      have hrem0_div : (1001 / 1000 : ℚ) * ((1 - 1 / 10000 : ℚ) * gsSqQ B 0 hk) < (fpRem0 (D 0) : ℚ) / (2 : ℚ) ^ P := by
        have h1 := div_lt_div_of_pos_right hrem0_ge h2P_Q
        have h2 : (1001 / 1000 : ℚ) * (D 0 : ℚ) / (2 : ℚ) ^ P = (1001 / 1000 : ℚ) * ((D 0 : ℚ) / (2 : ℚ) ^ P) := by ring
        linarith [mul_le_mul_of_nonneg_left hD0_ge (by norm_num : (0 : ℚ) ≤ 1001 / 1000)]
      have hy_rho_lt : (fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P < (fpRem0 (D 0) : ℚ) / (2 : ℚ) ^ P := by
        have hy_up := (abs_lt.mp hy_err).2
        linarith [hgs0_ge1]
      have hQ_lt : (fpRho P MU D 0 k yN : ℚ) < (fpRem0 (D 0) : ℚ) := by
        exact (div_lt_div_iff_of_pos_right h2P_Q).mp hy_rho_lt
      exact_mod_cast hQ_lt
    -- Conclude qform bestX <= qform y!
    have hmin_y := hbest_min yN hyN_nz hy_in_tree
    have hmin_Q : (fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P ≤ (fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin_y) h2P_Q.le
    have hq_lt : (qform (gramMat B) (fun i => bestX i.val) : ℚ) < (qform (gramMat B) y : ℚ) + 1 := by
      have hb := (abs_lt.mp hbest_err).1
      have hy := (abs_lt.mp hy_err).2
      linarith
    have hq_int : qform (gramMat B) (fun i => bestX i.val) < qform (gramMat B) y + 1 := by exact_mod_cast hq_lt
    omega

-- =====================================================================
-- 5. Uniform Computable Blichfeldt (1914) Verifier (`1 ≤ k ≤ 64`)
-- =====================================================================

/-- Double factorial product `∏_{i < m} (2*i + 1)`. -/
def oddProd : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddProd m

/-- Computable `Nat` checker certifying `(2 / π) * Γ(k/2 + 2)^(2/k) ≤ (gNum / gDen)^2`.
Uses `π > 3141592 / 10^6` (`Real.pi_gt_d6`) and `π < 3141593 / 10^6` (`Real.pi_lt_d6`). -/
def blichfeldtCheck (k gNum gDen : Nat) : Bool :=
  let bNum := gNum * gNum * 3141592
  let bDen := gDen * gDen * 2000000
  if k % 2 = 0 then
    let q := k / 2
    decide ((q + 1).factorial * bDen ^ q ≤ bNum ^ q)
  else
    let q := k / 2
    let p := oddProd (q + 2)
    decide (p * p * 3141593 * bDen ^ k ≤ 4 ^ (q + 2) * 1000000 * bNum ^ k)

private theorem gamma_half_eq_oddProd (m : Nat) :
    Real.Gamma ((m : ℝ) + 1 / 2) = ((oddProd m : ℝ) / (2 : ℝ) ^ m) * Real.sqrt Real.pi := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp [oddProd]
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), ih]
    simp only [oddProd, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem blichfeldt_bound_of_check {k gNum gDen : Nat} (hk1 : 1 ≤ k) (hden : 0 < gDen)
    (hchk : blichfeldtCheck k gNum gDen = true) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2 := by
  have hpi_lo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  let bNum : Nat := gNum * gNum * 3141592
  let bDen : Nat := gDen * gDen * 2000000
  have hbDen_pos : (0 : ℝ) < (bDen : ℝ) := by dsimp only [bDen]; positivity
  have hB_le : (bNum : ℝ) / (bDen : ℝ) ≤ ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (Real.pi / 2) := by
    dsimp only [bNum, bDen]
    have hgD : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hden
    have heq : (((gNum * gNum * 3141592 : Nat) : ℝ) / ((gDen * gDen * 2000000 : Nat) : ℝ)) =
        ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * ((3141592 / 1000000 : ℝ) / 2) := by
      push_cast; field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hmain_rpow : (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤ (bNum : ℝ) / (bDen : ℝ) := by
    unfold blichfeldtCheck at hchk
    by_cases hev : k % 2 = 0
    · simp only [hev, ite_true, decide_eq_true_eq] at hchk
      let q := k / 2
      have hk_eq : k = 2 * q := by omega
      have hq_pos : 0 < q := by omega
      have hG : Real.Gamma ((k : ℝ) / 2 + 2) = ((q + 1).factorial : ℝ) := by
        have harg : (k : ℝ) / 2 + 2 = ((q + 1 : Nat) : ℝ) + 1 := by
          rw [hk_eq]; push_cast; ring
        rw [harg, Real.Gamma_nat_eq_factorial]
      rw [hG]
      have hfac_le : ((q + 1).factorial : ℝ) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ q := by
        rw [div_pow, le_div_iff₀ (pow_pos hbDen_pos q)]
        exact_mod_cast hchk
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (k : ℝ))
      rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (by positivity)] at h1
      have hexp : (q : ℝ) * ((2 : ℝ) / (k : ℝ)) = 1 := by
        have hqR : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hk_eq
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hqR]; field_simp
      rwa [hexp, Real.rpow_one] at h1
    · simp only [hev, ite_false, decide_eq_true_eq] at hchk
      let q := k / 2
      have hk_eq : k = 2 * q + 1 := by omega
      have hG : Real.Gamma ((k : ℝ) / 2 + 2) =
          ((oddProd (q + 2) : ℝ) / (2 : ℝ) ^ (q + 2)) * Real.sqrt Real.pi := by
        have harg : (k : ℝ) / 2 + 2 = ((q + 2 : Nat) : ℝ) + 1 / 2 := by
          rw [hk_eq]; push_cast; ring
        rw [harg, gamma_half_eq_oddProd]
      have hG_sq : (Real.Gamma ((k : ℝ) / 2 + 2)) ^ 2 ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ k := by
        rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
        have h1 : ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * Real.pi ≤
            ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * ((3141593 : ℝ) / 1000000) :=
          mul_le_mul_of_nonneg_left hpi_hi.le (by positivity)
        have h2 : ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * ((3141593 : ℝ) / 1000000) ≤
            ((bNum : ℝ) / (bDen : ℝ)) ^ k := by
          rw [div_pow]
          have h4 : ((2 : ℝ) ^ (q + 2)) ^ 2 = (4 : ℝ) ^ (q + 2) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4]
          have hchkR : (((oddProd (q + 2) * oddProd (q + 2) * 3141593 * bDen ^ k : Nat) : ℝ)) ≤
              (((4 ^ (q + 2) * 1000000 * bNum ^ k : Nat) : ℝ)) := by exact_mod_cast hchk
          push_cast at hchkR
          rw [show ((oddProd (q + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (q + 2)) * (3141593 / 1000000) =
              ((oddProd (q + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (q + 2) * 1000000) by ring]
          rw [div_le_div_iff₀ (by positivity) (pow_pos hbDen_pos k)]
          nlinarith [sq (oddProd (q + 2) : ℝ)]
        exact h1.trans h2
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hG_sq (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_pos.le,
          ← Real.rpow_natCast ((bNum : ℝ) / (bDen : ℝ)) k, ← Real.rpow_mul (by positivity)] at h1
      have hexp1 : ((2 : Nat) : ℝ) * ((1 : ℝ) / (k : ℝ)) = (2 : ℝ) / (k : ℝ) := by push_cast; ring
      have hexp2 : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]
      rwa [hexp1, hexp2, Real.rpow_one] at h1
  have hmul := mul_le_mul_of_nonneg_left (hmain_rpow.trans hB_le) (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have hcancel : (2 / Real.pi) * (((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (Real.pi / 2)) =
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2 := by field_simp
  linarith

theorem blichfeldt_dim32_bound {k : Nat} (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((227333 : ℝ) / 100000) ^ 2 := by
  have hall : ∀ j ∈ Finset.Icc 1 32, blichfeldtCheck j 227333 100000 = true := by decide
  exact blichfeldt_bound_of_check hk1 (by decide) (hall k (Finset.mem_Icc.mpr ⟨hk1, hk32⟩))

end HermiteSVP.Gen

end _mod_Submission_FPEnumMath
