import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.BigIntMul

section Submission_EllipsoidBound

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
end Submission_EllipsoidBound

section Submission_Fetch0

/-! Decoded RV64IM instruction lemmas [0..499]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_0 : (image.code[0]?).bind decodeInstruction = some (.base (.JAL .x0 (9984 : BitVec 21))) := by rw [root_getElem?_eq 0 (by unfold codeLen; omega)]; rfl
theorem dec_1 : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1 (by unfold codeLen; omega)]; rfl
theorem dec_2 : (image.code[2]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2 (by unfold codeLen; omega)]; rfl
theorem dec_3 : (image.code[3]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3 (by unfold codeLen; omega)]; rfl
theorem dec_4 : (image.code[4]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 4 (by unfold codeLen; omega)]; rfl
theorem dec_5 : (image.code[5]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 5 (by unfold codeLen; omega)]; rfl
theorem dec_6 : (image.code[6]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 6 (by unfold codeLen; omega)]; rfl
theorem dec_7 : (image.code[7]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 7 (by unfold codeLen; omega)]; rfl
theorem dec_8 : (image.code[8]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 8 (by unfold codeLen; omega)]; rfl
theorem dec_9 : (image.code[9]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 9 (by unfold codeLen; omega)]; rfl
theorem dec_10 : (image.code[10]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 10 (by unfold codeLen; omega)]; rfl
theorem dec_11 : (image.code[11]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 11 (by unfold codeLen; omega)]; rfl
theorem dec_12 : (image.code[12]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 12 (by unfold codeLen; omega)]; rfl
theorem dec_13 : (image.code[13]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 13 (by unfold codeLen; omega)]; rfl
theorem dec_14 : (image.code[14]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 14 (by unfold codeLen; omega)]; rfl
theorem dec_15 : (image.code[15]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 15 (by unfold codeLen; omega)]; rfl
theorem dec_16 : (image.code[16]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 16 (by unfold codeLen; omega)]; rfl
theorem dec_17 : (image.code[17]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 17 (by unfold codeLen; omega)]; rfl
theorem dec_18 : (image.code[18]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 18 (by unfold codeLen; omega)]; rfl
theorem dec_19 : (image.code[19]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 19 (by unfold codeLen; omega)]; rfl
theorem dec_20 : (image.code[20]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 20 (by unfold codeLen; omega)]; rfl
theorem dec_21 : (image.code[21]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 21 (by unfold codeLen; omega)]; rfl
theorem dec_22 : (image.code[22]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 22 (by unfold codeLen; omega)]; rfl
theorem dec_23 : (image.code[23]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 23 (by unfold codeLen; omega)]; rfl
theorem dec_24 : (image.code[24]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 24 (by unfold codeLen; omega)]; rfl
theorem dec_25 : (image.code[25]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 25 (by unfold codeLen; omega)]; rfl
theorem dec_26 : (image.code[26]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 26 (by unfold codeLen; omega)]; rfl
theorem dec_27 : (image.code[27]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 27 (by unfold codeLen; omega)]; rfl
theorem dec_28 : (image.code[28]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 28 (by unfold codeLen; omega)]; rfl
theorem dec_29 : (image.code[29]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 29 (by unfold codeLen; omega)]; rfl
theorem dec_30 : (image.code[30]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 30 (by unfold codeLen; omega)]; rfl
theorem dec_31 : (image.code[31]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 31 (by unfold codeLen; omega)]; rfl
theorem dec_32 : (image.code[32]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 32 (by unfold codeLen; omega)]; rfl
theorem dec_33 : (image.code[33]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 33 (by unfold codeLen; omega)]; rfl
theorem dec_34 : (image.code[34]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 34 (by unfold codeLen; omega)]; rfl
theorem dec_35 : (image.code[35]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 35 (by unfold codeLen; omega)]; rfl
theorem dec_36 : (image.code[36]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 36 (by unfold codeLen; omega)]; rfl
theorem dec_37 : (image.code[37]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 37 (by unfold codeLen; omega)]; rfl
theorem dec_38 : (image.code[38]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 38 (by unfold codeLen; omega)]; rfl
theorem dec_39 : (image.code[39]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 39 (by unfold codeLen; omega)]; rfl
theorem dec_40 : (image.code[40]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 40 (by unfold codeLen; omega)]; rfl
theorem dec_41 : (image.code[41]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 41 (by unfold codeLen; omega)]; rfl
theorem dec_42 : (image.code[42]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 42 (by unfold codeLen; omega)]; rfl
theorem dec_43 : (image.code[43]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 43 (by unfold codeLen; omega)]; rfl
theorem dec_44 : (image.code[44]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 44 (by unfold codeLen; omega)]; rfl
theorem dec_45 : (image.code[45]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 45 (by unfold codeLen; omega)]; rfl
theorem dec_46 : (image.code[46]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 46 (by unfold codeLen; omega)]; rfl
theorem dec_47 : (image.code[47]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 47 (by unfold codeLen; omega)]; rfl
theorem dec_48 : (image.code[48]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 48 (by unfold codeLen; omega)]; rfl
theorem dec_49 : (image.code[49]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 49 (by unfold codeLen; omega)]; rfl
theorem dec_50 : (image.code[50]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 50 (by unfold codeLen; omega)]; rfl
theorem dec_51 : (image.code[51]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 51 (by unfold codeLen; omega)]; rfl
theorem dec_52 : (image.code[52]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 52 (by unfold codeLen; omega)]; rfl
theorem dec_53 : (image.code[53]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 53 (by unfold codeLen; omega)]; rfl
theorem dec_54 : (image.code[54]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 54 (by unfold codeLen; omega)]; rfl
theorem dec_55 : (image.code[55]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 55 (by unfold codeLen; omega)]; rfl
theorem dec_56 : (image.code[56]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 56 (by unfold codeLen; omega)]; rfl
theorem dec_57 : (image.code[57]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 57 (by unfold codeLen; omega)]; rfl
theorem dec_58 : (image.code[58]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 58 (by unfold codeLen; omega)]; rfl
theorem dec_59 : (image.code[59]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 59 (by unfold codeLen; omega)]; rfl
theorem dec_60 : (image.code[60]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 60 (by unfold codeLen; omega)]; rfl
theorem dec_61 : (image.code[61]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 61 (by unfold codeLen; omega)]; rfl
theorem dec_62 : (image.code[62]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 62 (by unfold codeLen; omega)]; rfl
theorem dec_63 : (image.code[63]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 63 (by unfold codeLen; omega)]; rfl
theorem dec_64 : (image.code[64]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 64 (by unfold codeLen; omega)]; rfl
theorem dec_65 : (image.code[65]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 65 (by unfold codeLen; omega)]; rfl
theorem dec_66 : (image.code[66]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 66 (by unfold codeLen; omega)]; rfl
theorem dec_67 : (image.code[67]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 67 (by unfold codeLen; omega)]; rfl
theorem dec_68 : (image.code[68]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 68 (by unfold codeLen; omega)]; rfl
theorem dec_69 : (image.code[69]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 69 (by unfold codeLen; omega)]; rfl
theorem dec_70 : (image.code[70]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 70 (by unfold codeLen; omega)]; rfl
theorem dec_71 : (image.code[71]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 71 (by unfold codeLen; omega)]; rfl
theorem dec_72 : (image.code[72]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 72 (by unfold codeLen; omega)]; rfl
theorem dec_73 : (image.code[73]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 73 (by unfold codeLen; omega)]; rfl
theorem dec_74 : (image.code[74]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 74 (by unfold codeLen; omega)]; rfl
theorem dec_75 : (image.code[75]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 75 (by unfold codeLen; omega)]; rfl
theorem dec_76 : (image.code[76]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 76 (by unfold codeLen; omega)]; rfl
theorem dec_77 : (image.code[77]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 77 (by unfold codeLen; omega)]; rfl
theorem dec_78 : (image.code[78]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 78 (by unfold codeLen; omega)]; rfl
theorem dec_79 : (image.code[79]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 79 (by unfold codeLen; omega)]; rfl
theorem dec_80 : (image.code[80]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 80 (by unfold codeLen; omega)]; rfl
theorem dec_81 : (image.code[81]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 81 (by unfold codeLen; omega)]; rfl
theorem dec_82 : (image.code[82]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 82 (by unfold codeLen; omega)]; rfl
theorem dec_83 : (image.code[83]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 83 (by unfold codeLen; omega)]; rfl
theorem dec_84 : (image.code[84]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 84 (by unfold codeLen; omega)]; rfl
theorem dec_85 : (image.code[85]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 85 (by unfold codeLen; omega)]; rfl
theorem dec_86 : (image.code[86]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 86 (by unfold codeLen; omega)]; rfl
theorem dec_87 : (image.code[87]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 87 (by unfold codeLen; omega)]; rfl
theorem dec_88 : (image.code[88]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 88 (by unfold codeLen; omega)]; rfl
theorem dec_89 : (image.code[89]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 89 (by unfold codeLen; omega)]; rfl
theorem dec_90 : (image.code[90]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 90 (by unfold codeLen; omega)]; rfl
theorem dec_91 : (image.code[91]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 91 (by unfold codeLen; omega)]; rfl
theorem dec_92 : (image.code[92]?).bind decodeInstruction = some (.base (.BGE .x5 .x11 (24 : BitVec 13))) := by rw [root_getElem?_eq 92 (by unfold codeLen; omega)]; rfl
theorem dec_93 : (image.code[93]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 93 (by unfold codeLen; omega)]; rfl
theorem dec_94 : (image.code[94]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 94 (by unfold codeLen; omega)]; rfl
theorem dec_95 : (image.code[95]?).bind decodeInstruction = some (.base (.SD .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 95 (by unfold codeLen; omega)]; rfl
theorem dec_96 : (image.code[96]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 96 (by unfold codeLen; omega)]; rfl
theorem dec_97 : (image.code[97]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 97 (by unfold codeLen; omega)]; rfl
theorem dec_98 : (image.code[98]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 98 (by unfold codeLen; omega)]; rfl
theorem dec_99 : (image.code[99]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 99 (by unfold codeLen; omega)]; rfl
theorem dec_100 : (image.code[100]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (32 : BitVec 13))) := by rw [root_getElem?_eq 100 (by unfold codeLen; omega)]; rfl
theorem dec_101 : (image.code[101]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 101 (by unfold codeLen; omega)]; rfl
theorem dec_102 : (image.code[102]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x6)) := by rw [root_getElem?_eq 102 (by unfold codeLen; omega)]; rfl
theorem dec_103 : (image.code[103]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 103 (by unfold codeLen; omega)]; rfl
theorem dec_104 : (image.code[104]?).bind decodeInstruction = some (.base (.LD .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 104 (by unfold codeLen; omega)]; rfl
theorem dec_105 : (image.code[105]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 105 (by unfold codeLen; omega)]; rfl
theorem dec_106 : (image.code[106]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 106 (by unfold codeLen; omega)]; rfl
theorem dec_107 : (image.code[107]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 107 (by unfold codeLen; omega)]; rfl
theorem dec_108 : (image.code[108]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 108 (by unfold codeLen; omega)]; rfl
theorem dec_109 : (image.code[109]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 109 (by unfold codeLen; omega)]; rfl
theorem dec_110 : (image.code[110]?).bind decodeInstruction = some (.base (.SRAI .x7 .x11 (63 : BitVec 6))) := by rw [root_getElem?_eq 110 (by unfold codeLen; omega)]; rfl
theorem dec_111 : (image.code[111]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 111 (by unfold codeLen; omega)]; rfl
theorem dec_112 : (image.code[112]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (24 : BitVec 13))) := by rw [root_getElem?_eq 112 (by unfold codeLen; omega)]; rfl
theorem dec_113 : (image.code[113]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 113 (by unfold codeLen; omega)]; rfl
theorem dec_114 : (image.code[114]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 114 (by unfold codeLen; omega)]; rfl
theorem dec_115 : (image.code[115]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 115 (by unfold codeLen; omega)]; rfl
theorem dec_116 : (image.code[116]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 116 (by unfold codeLen; omega)]; rfl
theorem dec_117 : (image.code[117]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 117 (by unfold codeLen; omega)]; rfl
theorem dec_118 : (image.code[118]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 118 (by unfold codeLen; omega)]; rfl
theorem dec_119 : (image.code[119]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 119 (by unfold codeLen; omega)]; rfl
theorem dec_120 : (image.code[120]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 120 (by unfold codeLen; omega)]; rfl
theorem dec_121 : (image.code[121]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (44 : BitVec 13))) := by rw [root_getElem?_eq 121 (by unfold codeLen; omega)]; rfl
theorem dec_122 : (image.code[122]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 122 (by unfold codeLen; omega)]; rfl
theorem dec_123 : (image.code[123]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 123 (by unfold codeLen; omega)]; rfl
theorem dec_124 : (image.code[124]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 124 (by unfold codeLen; omega)]; rfl
theorem dec_125 : (image.code[125]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 125 (by unfold codeLen; omega)]; rfl
theorem dec_126 : (image.code[126]?).bind decodeInstruction = some (.base (.XORI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 126 (by unfold codeLen; omega)]; rfl
theorem dec_127 : (image.code[127]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 127 (by unfold codeLen; omega)]; rfl
theorem dec_128 : (image.code[128]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 128 (by unfold codeLen; omega)]; rfl
theorem dec_129 : (image.code[129]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 129 (by unfold codeLen; omega)]; rfl
theorem dec_130 : (image.code[130]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 130 (by unfold codeLen; omega)]; rfl
theorem dec_131 : (image.code[131]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 131 (by unfold codeLen; omega)]; rfl
theorem dec_132 : (image.code[132]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 132 (by unfold codeLen; omega)]; rfl
theorem dec_133 : (image.code[133]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 133 (by unfold codeLen; omega)]; rfl
theorem dec_134 : (image.code[134]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 134 (by unfold codeLen; omega)]; rfl
theorem dec_135 : (image.code[135]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 135 (by unfold codeLen; omega)]; rfl
theorem dec_136 : (image.code[136]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 136 (by unfold codeLen; omega)]; rfl
theorem dec_137 : (image.code[137]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 137 (by unfold codeLen; omega)]; rfl
theorem dec_138 : (image.code[138]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 138 (by unfold codeLen; omega)]; rfl
theorem dec_139 : (image.code[139]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 139 (by unfold codeLen; omega)]; rfl
theorem dec_140 : (image.code[140]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 140 (by unfold codeLen; omega)]; rfl
theorem dec_141 : (image.code[141]?).bind decodeInstruction = some (.base (.ADD .x30 .x28 .x29)) := by rw [root_getElem?_eq 141 (by unfold codeLen; omega)]; rfl
theorem dec_142 : (image.code[142]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x28)) := by rw [root_getElem?_eq 142 (by unfold codeLen; omega)]; rfl
theorem dec_143 : (image.code[143]?).bind decodeInstruction = some (.base (.ADD .x28 .x30 .x7)) := by rw [root_getElem?_eq 143 (by unfold codeLen; omega)]; rfl
theorem dec_144 : (image.code[144]?).bind decodeInstruction = some (.base (.SLTU .x7 .x28 .x30)) := by rw [root_getElem?_eq 144 (by unfold codeLen; omega)]; rfl
theorem dec_145 : (image.code[145]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x7)) := by rw [root_getElem?_eq 145 (by unfold codeLen; omega)]; rfl
theorem dec_146 : (image.code[146]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 146 (by unfold codeLen; omega)]; rfl
theorem dec_147 : (image.code[147]?).bind decodeInstruction = some (.base (.SD .x29 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 147 (by unfold codeLen; omega)]; rfl
theorem dec_148 : (image.code[148]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 148 (by unfold codeLen; omega)]; rfl
theorem dec_149 : (image.code[149]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 149 (by unfold codeLen; omega)]; rfl
theorem dec_150 : (image.code[150]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 150 (by unfold codeLen; omega)]; rfl
theorem dec_151 : (image.code[151]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 151 (by unfold codeLen; omega)]; rfl
theorem dec_152 : (image.code[152]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 152 (by unfold codeLen; omega)]; rfl
theorem dec_153 : (image.code[153]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 153 (by unfold codeLen; omega)]; rfl
theorem dec_154 : (image.code[154]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 154 (by unfold codeLen; omega)]; rfl
theorem dec_155 : (image.code[155]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 155 (by unfold codeLen; omega)]; rfl
theorem dec_156 : (image.code[156]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 156 (by unfold codeLen; omega)]; rfl
theorem dec_157 : (image.code[157]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 157 (by unfold codeLen; omega)]; rfl
theorem dec_158 : (image.code[158]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 158 (by unfold codeLen; omega)]; rfl
theorem dec_159 : (image.code[159]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x29)) := by rw [root_getElem?_eq 159 (by unfold codeLen; omega)]; rfl
theorem dec_160 : (image.code[160]?).bind decodeInstruction = some (.base (.SUB .x30 .x28 .x29)) := by rw [root_getElem?_eq 160 (by unfold codeLen; omega)]; rfl
theorem dec_161 : (image.code[161]?).bind decodeInstruction = some (.base (.SLTU .x28 .x30 .x7)) := by rw [root_getElem?_eq 161 (by unfold codeLen; omega)]; rfl
theorem dec_162 : (image.code[162]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 162 (by unfold codeLen; omega)]; rfl
theorem dec_163 : (image.code[163]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x28)) := by rw [root_getElem?_eq 163 (by unfold codeLen; omega)]; rfl
theorem dec_164 : (image.code[164]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 164 (by unfold codeLen; omega)]; rfl
theorem dec_165 : (image.code[165]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 165 (by unfold codeLen; omega)]; rfl
theorem dec_166 : (image.code[166]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 166 (by unfold codeLen; omega)]; rfl
theorem dec_167 : (image.code[167]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 167 (by unfold codeLen; omega)]; rfl
theorem dec_168 : (image.code[168]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 168 (by unfold codeLen; omega)]; rfl
theorem dec_169 : (image.code[169]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 169 (by unfold codeLen; omega)]; rfl
theorem dec_170 : (image.code[170]?).bind decodeInstruction = some (.base (.BGE .x5 .x11 (28 : BitVec 13))) := by rw [root_getElem?_eq 170 (by unfold codeLen; omega)]; rfl
theorem dec_171 : (image.code[171]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 171 (by unfold codeLen; omega)]; rfl
theorem dec_172 : (image.code[172]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 172 (by unfold codeLen; omega)]; rfl
theorem dec_173 : (image.code[173]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 173 (by unfold codeLen; omega)]; rfl
theorem dec_174 : (image.code[174]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 174 (by unfold codeLen; omega)]; rfl
theorem dec_175 : (image.code[175]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 175 (by unfold codeLen; omega)]; rfl
theorem dec_176 : (image.code[176]?).bind decodeInstruction = some (.base (.JAL .x0 (2097128 : BitVec 21))) := by rw [root_getElem?_eq 176 (by unfold codeLen; omega)]; rfl
theorem dec_177 : (image.code[177]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 177 (by unfold codeLen; omega)]; rfl
theorem dec_178 : (image.code[178]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 178 (by unfold codeLen; omega)]; rfl
theorem dec_179 : (image.code[179]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 179 (by unfold codeLen; omega)]; rfl
theorem dec_180 : (image.code[180]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 180 (by unfold codeLen; omega)]; rfl
theorem dec_181 : (image.code[181]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 181 (by unfold codeLen; omega)]; rfl
theorem dec_182 : (image.code[182]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (92 : BitVec 13))) := by rw [root_getElem?_eq 182 (by unfold codeLen; omega)]; rfl
theorem dec_183 : (image.code[183]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 183 (by unfold codeLen; omega)]; rfl
theorem dec_184 : (image.code[184]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 184 (by unfold codeLen; omega)]; rfl
theorem dec_185 : (image.code[185]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 185 (by unfold codeLen; omega)]; rfl
theorem dec_186 : (image.code[186]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 186 (by unfold codeLen; omega)]; rfl
theorem dec_187 : (image.code[187]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 187 (by unfold codeLen; omega)]; rfl
theorem dec_188 : (image.code[188]?).bind decodeInstruction = some (.base (.BLT .x7 .x28 (52 : BitVec 13))) := by rw [root_getElem?_eq 188 (by unfold codeLen; omega)]; rfl
theorem dec_189 : (image.code[189]?).bind decodeInstruction = some (.base (.BLT .x28 .x7 (56 : BitVec 13))) := by rw [root_getElem?_eq 189 (by unfold codeLen; omega)]; rfl
theorem dec_190 : (image.code[190]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 190 (by unfold codeLen; omega)]; rfl
theorem dec_191 : (image.code[191]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 191 (by unfold codeLen; omega)]; rfl
theorem dec_192 : (image.code[192]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 192 (by unfold codeLen; omega)]; rfl
theorem dec_193 : (image.code[193]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 193 (by unfold codeLen; omega)]; rfl
theorem dec_194 : (image.code[194]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 194 (by unfold codeLen; omega)]; rfl
theorem dec_195 : (image.code[195]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 195 (by unfold codeLen; omega)]; rfl
theorem dec_196 : (image.code[196]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 196 (by unfold codeLen; omega)]; rfl
theorem dec_197 : (image.code[197]?).bind decodeInstruction = some (.base (.BLTU .x7 .x28 (16 : BitVec 13))) := by rw [root_getElem?_eq 197 (by unfold codeLen; omega)]; rfl
theorem dec_198 : (image.code[198]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 (20 : BitVec 13))) := by rw [root_getElem?_eq 198 (by unfold codeLen; omega)]; rfl
theorem dec_199 : (image.code[199]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 199 (by unfold codeLen; omega)]; rfl
theorem dec_200 : (image.code[200]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 200 (by unfold codeLen; omega)]; rfl
theorem dec_201 : (image.code[201]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4095 : BitVec 12))) := by rw [root_getElem?_eq 201 (by unfold codeLen; omega)]; rfl
theorem dec_202 : (image.code[202]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 202 (by unfold codeLen; omega)]; rfl
theorem dec_203 : (image.code[203]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 203 (by unfold codeLen; omega)]; rfl
theorem dec_204 : (image.code[204]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 204 (by unfold codeLen; omega)]; rfl
theorem dec_205 : (image.code[205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 205 (by unfold codeLen; omega)]; rfl
theorem dec_206 : (image.code[206]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 206 (by unfold codeLen; omega)]; rfl
theorem dec_207 : (image.code[207]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 207 (by unfold codeLen; omega)]; rfl
theorem dec_208 : (image.code[208]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 208 (by unfold codeLen; omega)]; rfl
theorem dec_209 : (image.code[209]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 209 (by unfold codeLen; omega)]; rfl
theorem dec_210 : (image.code[210]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 210 (by unfold codeLen; omega)]; rfl
theorem dec_211 : (image.code[211]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 211 (by unfold codeLen; omega)]; rfl
theorem dec_212 : (image.code[212]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 212 (by unfold codeLen; omega)]; rfl
theorem dec_213 : (image.code[213]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 213 (by unfold codeLen; omega)]; rfl
theorem dec_214 : (image.code[214]?).bind decodeInstruction = some (.base (.BLTU .x7 .x28 (16 : BitVec 13))) := by rw [root_getElem?_eq 214 (by unfold codeLen; omega)]; rfl
theorem dec_215 : (image.code[215]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 (20 : BitVec 13))) := by rw [root_getElem?_eq 215 (by unfold codeLen; omega)]; rfl
theorem dec_216 : (image.code[216]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 216 (by unfold codeLen; omega)]; rfl
theorem dec_217 : (image.code[217]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 217 (by unfold codeLen; omega)]; rfl
theorem dec_218 : (image.code[218]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4095 : BitVec 12))) := by rw [root_getElem?_eq 218 (by unfold codeLen; omega)]; rfl
theorem dec_219 : (image.code[219]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 219 (by unfold codeLen; omega)]; rfl
theorem dec_220 : (image.code[220]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 220 (by unfold codeLen; omega)]; rfl
theorem dec_221 : (image.code[221]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 221 (by unfold codeLen; omega)]; rfl
theorem dec_222 : (image.code[222]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 222 (by unfold codeLen; omega)]; rfl
theorem dec_223 : (image.code[223]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 223 (by unfold codeLen; omega)]; rfl
theorem dec_224 : (image.code[224]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (32 : BitVec 12))) := by rw [root_getElem?_eq 224 (by unfold codeLen; omega)]; rfl
theorem dec_225 : (image.code[225]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 225 (by unfold codeLen; omega)]; rfl
theorem dec_226 : (image.code[226]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 226 (by unfold codeLen; omega)]; rfl
theorem dec_227 : (image.code[227]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 227 (by unfold codeLen; omega)]; rfl
theorem dec_228 : (image.code[228]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 228 (by unfold codeLen; omega)]; rfl
theorem dec_229 : (image.code[229]?).bind decodeInstruction = some (.base (.SLLI .x11 .x13 (1 : BitVec 6))) := by rw [root_getElem?_eq 229 (by unfold codeLen; omega)]; rfl
theorem dec_230 : (image.code[230]?).bind decodeInstruction = some (.base (.JAL .x1 (2096596 : BitVec 21))) := by rw [root_getElem?_eq 230 (by unfold codeLen; omega)]; rfl
theorem dec_231 : (image.code[231]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 231 (by unfold codeLen; omega)]; rfl
theorem dec_232 : (image.code[232]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 232 (by unfold codeLen; omega)]; rfl
theorem dec_233 : (image.code[233]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 233 (by unfold codeLen; omega)]; rfl
theorem dec_234 : (image.code[234]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 234 (by unfold codeLen; omega)]; rfl
theorem dec_235 : (image.code[235]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 235 (by unfold codeLen; omega)]; rfl
theorem dec_236 : (image.code[236]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (124 : BitVec 13))) := by rw [root_getElem?_eq 236 (by unfold codeLen; omega)]; rfl
theorem dec_237 : (image.code[237]?).bind decodeInstruction = some (.base (.SLLI .x5 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 237 (by unfold codeLen; omega)]; rfl
theorem dec_238 : (image.code[238]?).bind decodeInstruction = some (.base (.ADD .x5 .x11 .x5)) := by rw [root_getElem?_eq 238 (by unfold codeLen; omega)]; rfl
theorem dec_239 : (image.code[239]?).bind decodeInstruction = some (.base (.LD .x17 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 239 (by unfold codeLen; omega)]; rfl
theorem dec_240 : (image.code[240]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 240 (by unfold codeLen; omega)]; rfl
theorem dec_241 : (image.code[241]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 241 (by unfold codeLen; omega)]; rfl
theorem dec_242 : (image.code[242]?).bind decodeInstruction = some (.base (.BGE .x15 .x13 (76 : BitVec 13))) := by rw [root_getElem?_eq 242 (by unfold codeLen; omega)]; rfl
theorem dec_243 : (image.code[243]?).bind decodeInstruction = some (.base (.SLLI .x5 .x15 (3 : BitVec 6))) := by rw [root_getElem?_eq 243 (by unfold codeLen; omega)]; rfl
theorem dec_244 : (image.code[244]?).bind decodeInstruction = some (.base (.ADD .x5 .x12 .x5)) := by rw [root_getElem?_eq 244 (by unfold codeLen; omega)]; rfl
theorem dec_245 : (image.code[245]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 245 (by unfold codeLen; omega)]; rfl
theorem dec_246 : (image.code[246]?).bind decodeInstruction = some (.base (.MUL .x7 .x17 .x6)) := by rw [root_getElem?_eq 246 (by unfold codeLen; omega)]; rfl
theorem dec_247 : (image.code[247]?).bind decodeInstruction = some (.base (.MULHU .x28 .x17 .x6)) := by rw [root_getElem?_eq 247 (by unfold codeLen; omega)]; rfl
theorem dec_248 : (image.code[248]?).bind decodeInstruction = some (.base (.ADD .x5 .x14 .x15)) := by rw [root_getElem?_eq 248 (by unfold codeLen; omega)]; rfl
theorem dec_249 : (image.code[249]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 249 (by unfold codeLen; omega)]; rfl
theorem dec_250 : (image.code[250]?).bind decodeInstruction = some (.base (.ADD .x5 .x10 .x5)) := by rw [root_getElem?_eq 250 (by unfold codeLen; omega)]; rfl
theorem dec_251 : (image.code[251]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 251 (by unfold codeLen; omega)]; rfl
theorem dec_252 : (image.code[252]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 252 (by unfold codeLen; omega)]; rfl
theorem dec_253 : (image.code[253]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 253 (by unfold codeLen; omega)]; rfl
theorem dec_254 : (image.code[254]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x31)) := by rw [root_getElem?_eq 254 (by unfold codeLen; omega)]; rfl
theorem dec_255 : (image.code[255]?).bind decodeInstruction = some (.base (.ADD .x7 .x30 .x16)) := by rw [root_getElem?_eq 255 (by unfold codeLen; omega)]; rfl
theorem dec_256 : (image.code[256]?).bind decodeInstruction = some (.base (.SLTU .x31 .x7 .x30)) := by rw [root_getElem?_eq 256 (by unfold codeLen; omega)]; rfl
theorem dec_257 : (image.code[257]?).bind decodeInstruction = some (.base (.ADD .x16 .x28 .x31)) := by rw [root_getElem?_eq 257 (by unfold codeLen; omega)]; rfl
theorem dec_258 : (image.code[258]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 258 (by unfold codeLen; omega)]; rfl
theorem dec_259 : (image.code[259]?).bind decodeInstruction = some (.base (.ADDI .x15 .x15 (1 : BitVec 12))) := by rw [root_getElem?_eq 259 (by unfold codeLen; omega)]; rfl
theorem dec_260 : (image.code[260]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 260 (by unfold codeLen; omega)]; rfl
theorem dec_261 : (image.code[261]?).bind decodeInstruction = some (.base (.ADD .x5 .x14 .x13)) := by rw [root_getElem?_eq 261 (by unfold codeLen; omega)]; rfl
theorem dec_262 : (image.code[262]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 262 (by unfold codeLen; omega)]; rfl
theorem dec_263 : (image.code[263]?).bind decodeInstruction = some (.base (.ADD .x5 .x10 .x5)) := by rw [root_getElem?_eq 263 (by unfold codeLen; omega)]; rfl
theorem dec_264 : (image.code[264]?).bind decodeInstruction = some (.base (.SD .x5 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 264 (by unfold codeLen; omega)]; rfl
theorem dec_265 : (image.code[265]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 265 (by unfold codeLen; omega)]; rfl
theorem dec_266 : (image.code[266]?).bind decodeInstruction = some (.base (.JAL .x0 (2097032 : BitVec 21))) := by rw [root_getElem?_eq 266 (by unfold codeLen; omega)]; rfl
theorem dec_267 : (image.code[267]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (32 : BitVec 12))) := by rw [root_getElem?_eq 267 (by unfold codeLen; omega)]; rfl
theorem dec_268 : (image.code[268]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 268 (by unfold codeLen; omega)]; rfl
theorem dec_269 : (image.code[269]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (24 : BitVec 12))) := by rw [root_getElem?_eq 269 (by unfold codeLen; omega)]; rfl
theorem dec_270 : (image.code[270]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 270 (by unfold codeLen; omega)]; rfl
theorem dec_271 : (image.code[271]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 271 (by unfold codeLen; omega)]; rfl
theorem dec_272 : (image.code[272]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 272 (by unfold codeLen; omega)]; rfl
theorem dec_273 : (image.code[273]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 273 (by unfold codeLen; omega)]; rfl
theorem dec_274 : (image.code[274]?).bind decodeInstruction = some (.base (.ADDI .x5 .x13 (4095 : BitVec 12))) := by rw [root_getElem?_eq 274 (by unfold codeLen; omega)]; rfl
theorem dec_275 : (image.code[275]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 275 (by unfold codeLen; omega)]; rfl
theorem dec_276 : (image.code[276]?).bind decodeInstruction = some (.base (.ADD .x6 .x11 .x5)) := by rw [root_getElem?_eq 276 (by unfold codeLen; omega)]; rfl
theorem dec_277 : (image.code[277]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 277 (by unfold codeLen; omega)]; rfl
theorem dec_278 : (image.code[278]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 278 (by unfold codeLen; omega)]; rfl
theorem dec_279 : (image.code[279]?).bind decodeInstruction = some (.base (.ADD .x7 .x12 .x5)) := by rw [root_getElem?_eq 279 (by unfold codeLen; omega)]; rfl
theorem dec_280 : (image.code[280]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 280 (by unfold codeLen; omega)]; rfl
theorem dec_281 : (image.code[281]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (63 : BitVec 6))) := by rw [root_getElem?_eq 281 (by unfold codeLen; omega)]; rfl
theorem dec_282 : (image.code[282]?).bind decodeInstruction = some (.base (.XOR .x28 .x6 .x7)) := by rw [root_getElem?_eq 282 (by unfold codeLen; omega)]; rfl
theorem dec_283 : (image.code[283]?).bind decodeInstruction = some (.base (.SD .x21 .x28 (208 : BitVec 12))) := by rw [root_getElem?_eq 283 (by unfold codeLen; omega)]; rfl
theorem dec_284 : (image.code[284]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 284 (by unfold codeLen; omega)]; rfl
theorem dec_285 : (image.code[285]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 285 (by unfold codeLen; omega)]; rfl
theorem dec_286 : (image.code[286]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 286 (by unfold codeLen; omega)]; rfl
theorem dec_287 : (image.code[287]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 287 (by unfold codeLen; omega)]; rfl
theorem dec_288 : (image.code[288]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 288 (by unfold codeLen; omega)]; rfl
theorem dec_289 : (image.code[289]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 289 (by unfold codeLen; omega)]; rfl
theorem dec_290 : (image.code[290]?).bind decodeInstruction = some (.base (.JAL .x1 (2096388 : BitVec 21))) := by rw [root_getElem?_eq 290 (by unfold codeLen; omega)]; rfl
theorem dec_291 : (image.code[291]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 291 (by unfold codeLen; omega)]; rfl
theorem dec_292 : (image.code[292]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 292 (by unfold codeLen; omega)]; rfl
theorem dec_293 : (image.code[293]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 293 (by unfold codeLen; omega)]; rfl
theorem dec_294 : (image.code[294]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 294 (by unfold codeLen; omega)]; rfl
theorem dec_295 : (image.code[295]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 295 (by unfold codeLen; omega)]; rfl
theorem dec_296 : (image.code[296]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 296 (by unfold codeLen; omega)]; rfl
theorem dec_297 : (image.code[297]?).bind decodeInstruction = some (.base (.JAL .x1 (2096440 : BitVec 21))) := by rw [root_getElem?_eq 297 (by unfold codeLen; omega)]; rfl
theorem dec_298 : (image.code[298]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 298 (by unfold codeLen; omega)]; rfl
theorem dec_299 : (image.code[299]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 299 (by unfold codeLen; omega)]; rfl
theorem dec_300 : (image.code[300]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 300 (by unfold codeLen; omega)]; rfl
theorem dec_301 : (image.code[301]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 301 (by unfold codeLen; omega)]; rfl
theorem dec_302 : (image.code[302]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 302 (by unfold codeLen; omega)]; rfl
theorem dec_303 : (image.code[303]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 303 (by unfold codeLen; omega)]; rfl
theorem dec_304 : (image.code[304]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (63 : BitVec 6))) := by rw [root_getElem?_eq 304 (by unfold codeLen; omega)]; rfl
theorem dec_305 : (image.code[305]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 305 (by unfold codeLen; omega)]; rfl
theorem dec_306 : (image.code[306]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 306 (by unfold codeLen; omega)]; rfl
theorem dec_307 : (image.code[307]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 307 (by unfold codeLen; omega)]; rfl
theorem dec_308 : (image.code[308]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 308 (by unfold codeLen; omega)]; rfl
theorem dec_309 : (image.code[309]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 309 (by unfold codeLen; omega)]; rfl
theorem dec_310 : (image.code[310]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 310 (by unfold codeLen; omega)]; rfl
theorem dec_311 : (image.code[311]?).bind decodeInstruction = some (.base (.JAL .x1 (2096304 : BitVec 21))) := by rw [root_getElem?_eq 311 (by unfold codeLen; omega)]; rfl
theorem dec_312 : (image.code[312]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 312 (by unfold codeLen; omega)]; rfl
theorem dec_313 : (image.code[313]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 313 (by unfold codeLen; omega)]; rfl
theorem dec_314 : (image.code[314]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 314 (by unfold codeLen; omega)]; rfl
theorem dec_315 : (image.code[315]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 315 (by unfold codeLen; omega)]; rfl
theorem dec_316 : (image.code[316]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 316 (by unfold codeLen; omega)]; rfl
theorem dec_317 : (image.code[317]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 317 (by unfold codeLen; omega)]; rfl
theorem dec_318 : (image.code[318]?).bind decodeInstruction = some (.base (.JAL .x1 (2096356 : BitVec 21))) := by rw [root_getElem?_eq 318 (by unfold codeLen; omega)]; rfl
theorem dec_319 : (image.code[319]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 319 (by unfold codeLen; omega)]; rfl
theorem dec_320 : (image.code[320]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 320 (by unfold codeLen; omega)]; rfl
theorem dec_321 : (image.code[321]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 321 (by unfold codeLen; omega)]; rfl
theorem dec_322 : (image.code[322]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 322 (by unfold codeLen; omega)]; rfl
theorem dec_323 : (image.code[323]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 323 (by unfold codeLen; omega)]; rfl
theorem dec_324 : (image.code[324]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 324 (by unfold codeLen; omega)]; rfl
theorem dec_325 : (image.code[325]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 325 (by unfold codeLen; omega)]; rfl
theorem dec_326 : (image.code[326]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 326 (by unfold codeLen; omega)]; rfl
theorem dec_327 : (image.code[327]?).bind decodeInstruction = some (.base (.JAL .x1 (2096740 : BitVec 21))) := by rw [root_getElem?_eq 327 (by unfold codeLen; omega)]; rfl
theorem dec_328 : (image.code[328]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (208 : BitVec 12))) := by rw [root_getElem?_eq 328 (by unfold codeLen; omega)]; rfl
theorem dec_329 : (image.code[329]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 329 (by unfold codeLen; omega)]; rfl
theorem dec_330 : (image.code[330]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 330 (by unfold codeLen; omega)]; rfl
theorem dec_331 : (image.code[331]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 331 (by unfold codeLen; omega)]; rfl
theorem dec_332 : (image.code[332]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 332 (by unfold codeLen; omega)]; rfl
theorem dec_333 : (image.code[333]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 333 (by unfold codeLen; omega)]; rfl
theorem dec_334 : (image.code[334]?).bind decodeInstruction = some (.base (.JAL .x1 (2096292 : BitVec 21))) := by rw [root_getElem?_eq 334 (by unfold codeLen; omega)]; rfl
theorem dec_335 : (image.code[335]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (24 : BitVec 12))) := by rw [root_getElem?_eq 335 (by unfold codeLen; omega)]; rfl
theorem dec_336 : (image.code[336]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 336 (by unfold codeLen; omega)]; rfl
theorem dec_337 : (image.code[337]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (40 : BitVec 12))) := by rw [root_getElem?_eq 337 (by unfold codeLen; omega)]; rfl
theorem dec_338 : (image.code[338]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (160 : BitVec 12))) := by rw [root_getElem?_eq 338 (by unfold codeLen; omega)]; rfl
theorem dec_339 : (image.code[339]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (168 : BitVec 12))) := by rw [root_getElem?_eq 339 (by unfold codeLen; omega)]; rfl
theorem dec_340 : (image.code[340]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (176 : BitVec 12))) := by rw [root_getElem?_eq 340 (by unfold codeLen; omega)]; rfl
theorem dec_341 : (image.code[341]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (184 : BitVec 12))) := by rw [root_getElem?_eq 341 (by unfold codeLen; omega)]; rfl
theorem dec_342 : (image.code[342]?).bind decodeInstruction = some (.base (.SD .x21 .x14 (192 : BitVec 12))) := by rw [root_getElem?_eq 342 (by unfold codeLen; omega)]; rfl
theorem dec_343 : (image.code[343]?).bind decodeInstruction = some (.base (.SD .x21 .x15 (200 : BitVec 12))) := by rw [root_getElem?_eq 343 (by unfold codeLen; omega)]; rfl
theorem dec_344 : (image.code[344]?).bind decodeInstruction = some (.base (.ADDI .x11 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 344 (by unfold codeLen; omega)]; rfl
theorem dec_345 : (image.code[345]?).bind decodeInstruction = some (.base (.JAL .x1 (2096136 : BitVec 21))) := by rw [root_getElem?_eq 345 (by unfold codeLen; omega)]; rfl
theorem dec_346 : (image.code[346]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 346 (by unfold codeLen; omega)]; rfl
theorem dec_347 : (image.code[347]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 347 (by unfold codeLen; omega)]; rfl
theorem dec_348 : (image.code[348]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (1 : BitVec 12))) := by rw [root_getElem?_eq 348 (by unfold codeLen; omega)]; rfl
theorem dec_349 : (image.code[349]?).bind decodeInstruction = some (.base (.JAL .x1 (2096120 : BitVec 21))) := by rw [root_getElem?_eq 349 (by unfold codeLen; omega)]; rfl
theorem dec_350 : (image.code[350]?).bind decodeInstruction = some (.base (.LD .x14 .x21 (192 : BitVec 12))) := by rw [root_getElem?_eq 350 (by unfold codeLen; omega)]; rfl
theorem dec_351 : (image.code[351]?).bind decodeInstruction = some (.base (.SLLI .x16 .x14 (6 : BitVec 6))) := by rw [root_getElem?_eq 351 (by unfold codeLen; omega)]; rfl
theorem dec_352 : (image.code[352]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (4095 : BitVec 12))) := by rw [root_getElem?_eq 352 (by unfold codeLen; omega)]; rfl
theorem dec_353 : (image.code[353]?).bind decodeInstruction = some (.base (.BLT .x16 .x0 (292 : BitVec 13))) := by rw [root_getElem?_eq 353 (by unfold codeLen; omega)]; rfl
theorem dec_354 : (image.code[354]?).bind decodeInstruction = some (.base (.SRLI .x5 .x16 (6 : BitVec 6))) := by rw [root_getElem?_eq 354 (by unfold codeLen; omega)]; rfl
theorem dec_355 : (image.code[355]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 355 (by unfold codeLen; omega)]; rfl
theorem dec_356 : (image.code[356]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (176 : BitVec 12))) := by rw [root_getElem?_eq 356 (by unfold codeLen; omega)]; rfl
theorem dec_357 : (image.code[357]?).bind decodeInstruction = some (.base (.ADD .x5 .x6 .x5)) := by rw [root_getElem?_eq 357 (by unfold codeLen; omega)]; rfl
theorem dec_358 : (image.code[358]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 358 (by unfold codeLen; omega)]; rfl
theorem dec_359 : (image.code[359]?).bind decodeInstruction = some (.base (.ANDI .x6 .x16 (63 : BitVec 12))) := by rw [root_getElem?_eq 359 (by unfold codeLen; omega)]; rfl
theorem dec_360 : (image.code[360]?).bind decodeInstruction = some (.base (.SRL .x5 .x5 .x6)) := by rw [root_getElem?_eq 360 (by unfold codeLen; omega)]; rfl
theorem dec_361 : (image.code[361]?).bind decodeInstruction = some (.base (.ANDI .x17 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 361 (by unfold codeLen; omega)]; rfl
theorem dec_362 : (image.code[362]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 362 (by unfold codeLen; omega)]; rfl
theorem dec_363 : (image.code[363]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 363 (by unfold codeLen; omega)]; rfl
theorem dec_364 : (image.code[364]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 364 (by unfold codeLen; omega)]; rfl
theorem dec_365 : (image.code[365]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 365 (by unfold codeLen; omega)]; rfl
theorem dec_366 : (image.code[366]?).bind decodeInstruction = some (.base (.BGE .x5 .x28 (44 : BitVec 13))) := by rw [root_getElem?_eq 366 (by unfold codeLen; omega)]; rfl
theorem dec_367 : (image.code[367]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 367 (by unfold codeLen; omega)]; rfl
theorem dec_368 : (image.code[368]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x6)) := by rw [root_getElem?_eq 368 (by unfold codeLen; omega)]; rfl
theorem dec_369 : (image.code[369]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 369 (by unfold codeLen; omega)]; rfl
theorem dec_370 : (image.code[370]?).bind decodeInstruction = some (.base (.SRLI .x30 .x29 (63 : BitVec 6))) := by rw [root_getElem?_eq 370 (by unfold codeLen; omega)]; rfl
theorem dec_371 : (image.code[371]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (1 : BitVec 6))) := by rw [root_getElem?_eq 371 (by unfold codeLen; omega)]; rfl
theorem dec_372 : (image.code[372]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x17)) := by rw [root_getElem?_eq 372 (by unfold codeLen; omega)]; rfl
theorem dec_373 : (image.code[373]?).bind decodeInstruction = some (.base (.SD .x6 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 373 (by unfold codeLen; omega)]; rfl
theorem dec_374 : (image.code[374]?).bind decodeInstruction = some (.base (.ADDI .x17 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 374 (by unfold codeLen; omega)]; rfl
theorem dec_375 : (image.code[375]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 375 (by unfold codeLen; omega)]; rfl
theorem dec_376 : (image.code[376]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 376 (by unfold codeLen; omega)]; rfl
theorem dec_377 : (image.code[377]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 377 (by unfold codeLen; omega)]; rfl
theorem dec_378 : (image.code[378]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 378 (by unfold codeLen; omega)]; rfl
theorem dec_379 : (image.code[379]?).bind decodeInstruction = some (.base (.SLLI .x5 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 379 (by unfold codeLen; omega)]; rfl
theorem dec_380 : (image.code[380]?).bind decodeInstruction = some (.base (.ADD .x5 .x7 .x5)) := by rw [root_getElem?_eq 380 (by unfold codeLen; omega)]; rfl
theorem dec_381 : (image.code[381]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 381 (by unfold codeLen; omega)]; rfl
theorem dec_382 : (image.code[382]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 382 (by unfold codeLen; omega)]; rfl
theorem dec_383 : (image.code[383]?).bind decodeInstruction = some (.base (.ADDI .x10 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 383 (by unfold codeLen; omega)]; rfl
theorem dec_384 : (image.code[384]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (184 : BitVec 12))) := by rw [root_getElem?_eq 384 (by unfold codeLen; omega)]; rfl
theorem dec_385 : (image.code[385]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 385 (by unfold codeLen; omega)]; rfl
theorem dec_386 : (image.code[386]?).bind decodeInstruction = some (.base (.JAL .x1 (2096436 : BitVec 21))) := by rw [root_getElem?_eq 386 (by unfold codeLen; omega)]; rfl
theorem dec_387 : (image.code[387]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (148 : BitVec 13))) := by rw [root_getElem?_eq 387 (by unfold codeLen; omega)]; rfl
theorem dec_388 : (image.code[388]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 388 (by unfold codeLen; omega)]; rfl
theorem dec_389 : (image.code[389]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 389 (by unfold codeLen; omega)]; rfl
theorem dec_390 : (image.code[390]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (184 : BitVec 12))) := by rw [root_getElem?_eq 390 (by unfold codeLen; omega)]; rfl
theorem dec_391 : (image.code[391]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 391 (by unfold codeLen; omega)]; rfl
theorem dec_392 : (image.code[392]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 392 (by unfold codeLen; omega)]; rfl
theorem dec_393 : (image.code[393]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 393 (by unfold codeLen; omega)]; rfl
theorem dec_394 : (image.code[394]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 394 (by unfold codeLen; omega)]; rfl
theorem dec_395 : (image.code[395]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 395 (by unfold codeLen; omega)]; rfl
theorem dec_396 : (image.code[396]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 396 (by unfold codeLen; omega)]; rfl
theorem dec_397 : (image.code[397]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 397 (by unfold codeLen; omega)]; rfl
theorem dec_398 : (image.code[398]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 398 (by unfold codeLen; omega)]; rfl
theorem dec_399 : (image.code[399]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 399 (by unfold codeLen; omega)]; rfl
theorem dec_400 : (image.code[400]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x29)) := by rw [root_getElem?_eq 400 (by unfold codeLen; omega)]; rfl
theorem dec_401 : (image.code[401]?).bind decodeInstruction = some (.base (.SUB .x30 .x28 .x29)) := by rw [root_getElem?_eq 401 (by unfold codeLen; omega)]; rfl
theorem dec_402 : (image.code[402]?).bind decodeInstruction = some (.base (.SLTU .x28 .x30 .x7)) := by rw [root_getElem?_eq 402 (by unfold codeLen; omega)]; rfl
theorem dec_403 : (image.code[403]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 403 (by unfold codeLen; omega)]; rfl
theorem dec_404 : (image.code[404]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x28)) := by rw [root_getElem?_eq 404 (by unfold codeLen; omega)]; rfl
theorem dec_405 : (image.code[405]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 405 (by unfold codeLen; omega)]; rfl
theorem dec_406 : (image.code[406]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 406 (by unfold codeLen; omega)]; rfl
theorem dec_407 : (image.code[407]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 407 (by unfold codeLen; omega)]; rfl
theorem dec_408 : (image.code[408]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 408 (by unfold codeLen; omega)]; rfl
theorem dec_409 : (image.code[409]?).bind decodeInstruction = some (.base (.SLLI .x6 .x13 (3 : BitVec 6))) := by rw [root_getElem?_eq 409 (by unfold codeLen; omega)]; rfl
theorem dec_410 : (image.code[410]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 410 (by unfold codeLen; omega)]; rfl
theorem dec_411 : (image.code[411]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 411 (by unfold codeLen; omega)]; rfl
theorem dec_412 : (image.code[412]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x7)) := by rw [root_getElem?_eq 412 (by unfold codeLen; omega)]; rfl
theorem dec_413 : (image.code[413]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 413 (by unfold codeLen; omega)]; rfl
theorem dec_414 : (image.code[414]?).bind decodeInstruction = some (.base (.SRLI .x5 .x16 (6 : BitVec 6))) := by rw [root_getElem?_eq 414 (by unfold codeLen; omega)]; rfl
theorem dec_415 : (image.code[415]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 415 (by unfold codeLen; omega)]; rfl
theorem dec_416 : (image.code[416]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (160 : BitVec 12))) := by rw [root_getElem?_eq 416 (by unfold codeLen; omega)]; rfl
theorem dec_417 : (image.code[417]?).bind decodeInstruction = some (.base (.ADD .x5 .x6 .x5)) := by rw [root_getElem?_eq 417 (by unfold codeLen; omega)]; rfl
theorem dec_418 : (image.code[418]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 418 (by unfold codeLen; omega)]; rfl
theorem dec_419 : (image.code[419]?).bind decodeInstruction = some (.base (.ANDI .x28 .x16 (63 : BitVec 12))) := by rw [root_getElem?_eq 419 (by unfold codeLen; omega)]; rfl
theorem dec_420 : (image.code[420]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 420 (by unfold codeLen; omega)]; rfl
theorem dec_421 : (image.code[421]?).bind decodeInstruction = some (.base (.SLL .x29 .x29 .x28)) := by rw [root_getElem?_eq 421 (by unfold codeLen; omega)]; rfl
theorem dec_422 : (image.code[422]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x29)) := by rw [root_getElem?_eq 422 (by unfold codeLen; omega)]; rfl
theorem dec_423 : (image.code[423]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 423 (by unfold codeLen; omega)]; rfl
theorem dec_424 : (image.code[424]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (4095 : BitVec 12))) := by rw [root_getElem?_eq 424 (by unfold codeLen; omega)]; rfl
theorem dec_425 : (image.code[425]?).bind decodeInstruction = some (.base (.JAL .x0 (2096864 : BitVec 21))) := by rw [root_getElem?_eq 425 (by unfold codeLen; omega)]; rfl
theorem dec_426 : (image.code[426]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (40 : BitVec 12))) := by rw [root_getElem?_eq 426 (by unfold codeLen; omega)]; rfl
theorem dec_427 : (image.code[427]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 427 (by unfold codeLen; omega)]; rfl
theorem dec_428 : (image.code[428]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (24 : BitVec 12))) := by rw [root_getElem?_eq 428 (by unfold codeLen; omega)]; rfl
theorem dec_429 : (image.code[429]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 429 (by unfold codeLen; omega)]; rfl
theorem dec_430 : (image.code[430]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 430 (by unfold codeLen; omega)]; rfl
theorem dec_431 : (image.code[431]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 431 (by unfold codeLen; omega)]; rfl
theorem dec_432 : (image.code[432]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 432 (by unfold codeLen; omega)]; rfl
theorem dec_433 : (image.code[433]?).bind decodeInstruction = some (.base (.SLLI .x5 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 433 (by unfold codeLen; omega)]; rfl
theorem dec_434 : (image.code[434]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 434 (by unfold codeLen; omega)]; rfl
theorem dec_435 : (image.code[435]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 435 (by unfold codeLen; omega)]; rfl
theorem dec_436 : (image.code[436]?).bind decodeInstruction = some (.base (.ADD .x6 .x12 .x5)) := by rw [root_getElem?_eq 436 (by unfold codeLen; omega)]; rfl
theorem dec_437 : (image.code[437]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 437 (by unfold codeLen; omega)]; rfl
theorem dec_438 : (image.code[438]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 438 (by unfold codeLen; omega)]; rfl
theorem dec_439 : (image.code[439]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (208 : BitVec 12))) := by rw [root_getElem?_eq 439 (by unfold codeLen; omega)]; rfl
theorem dec_440 : (image.code[440]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 440 (by unfold codeLen; omega)]; rfl
theorem dec_441 : (image.code[441]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 441 (by unfold codeLen; omega)]; rfl
theorem dec_442 : (image.code[442]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 442 (by unfold codeLen; omega)]; rfl
theorem dec_443 : (image.code[443]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 443 (by unfold codeLen; omega)]; rfl
theorem dec_444 : (image.code[444]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 444 (by unfold codeLen; omega)]; rfl
theorem dec_445 : (image.code[445]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 445 (by unfold codeLen; omega)]; rfl
theorem dec_446 : (image.code[446]?).bind decodeInstruction = some (.base (.JAL .x1 (2095764 : BitVec 21))) := by rw [root_getElem?_eq 446 (by unfold codeLen; omega)]; rfl
theorem dec_447 : (image.code[447]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 447 (by unfold codeLen; omega)]; rfl
theorem dec_448 : (image.code[448]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 448 (by unfold codeLen; omega)]; rfl
theorem dec_449 : (image.code[449]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 449 (by unfold codeLen; omega)]; rfl
theorem dec_450 : (image.code[450]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 450 (by unfold codeLen; omega)]; rfl
theorem dec_451 : (image.code[451]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 451 (by unfold codeLen; omega)]; rfl
theorem dec_452 : (image.code[452]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 452 (by unfold codeLen; omega)]; rfl
theorem dec_453 : (image.code[453]?).bind decodeInstruction = some (.base (.JAL .x1 (2095816 : BitVec 21))) := by rw [root_getElem?_eq 453 (by unfold codeLen; omega)]; rfl
theorem dec_454 : (image.code[454]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 454 (by unfold codeLen; omega)]; rfl
theorem dec_455 : (image.code[455]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 455 (by unfold codeLen; omega)]; rfl
theorem dec_456 : (image.code[456]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 456 (by unfold codeLen; omega)]; rfl
theorem dec_457 : (image.code[457]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 457 (by unfold codeLen; omega)]; rfl
theorem dec_458 : (image.code[458]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 458 (by unfold codeLen; omega)]; rfl
theorem dec_459 : (image.code[459]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 459 (by unfold codeLen; omega)]; rfl
theorem dec_460 : (image.code[460]?).bind decodeInstruction = some (.base (.SLLI .x14 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 460 (by unfold codeLen; omega)]; rfl
theorem dec_461 : (image.code[461]?).bind decodeInstruction = some (.base (.ADDI .x15 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 461 (by unfold codeLen; omega)]; rfl
theorem dec_462 : (image.code[462]?).bind decodeInstruction = some (.base (.JAL .x1 (2096652 : BitVec 21))) := by rw [root_getElem?_eq 462 (by unfold codeLen; omega)]; rfl
theorem dec_463 : (image.code[463]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (208 : BitVec 12))) := by rw [root_getElem?_eq 463 (by unfold codeLen; omega)]; rfl
theorem dec_464 : (image.code[464]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (36 : BitVec 13))) := by rw [root_getElem?_eq 464 (by unfold codeLen; omega)]; rfl
theorem dec_465 : (image.code[465]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 465 (by unfold codeLen; omega)]; rfl
theorem dec_466 : (image.code[466]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 466 (by unfold codeLen; omega)]; rfl
theorem dec_467 : (image.code[467]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 467 (by unfold codeLen; omega)]; rfl
theorem dec_468 : (image.code[468]?).bind decodeInstruction = some (.base (.JAL .x1 (2095756 : BitVec 21))) := by rw [root_getElem?_eq 468 (by unfold codeLen; omega)]; rfl
theorem dec_469 : (image.code[469]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 469 (by unfold codeLen; omega)]; rfl
theorem dec_470 : (image.code[470]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 470 (by unfold codeLen; omega)]; rfl
theorem dec_471 : (image.code[471]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (1 : BitVec 12))) := by rw [root_getElem?_eq 471 (by unfold codeLen; omega)]; rfl
theorem dec_472 : (image.code[472]?).bind decodeInstruction = some (.base (.JAL .x1 (2095740 : BitVec 21))) := by rw [root_getElem?_eq 472 (by unfold codeLen; omega)]; rfl
theorem dec_473 : (image.code[473]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (24 : BitVec 12))) := by rw [root_getElem?_eq 473 (by unfold codeLen; omega)]; rfl
theorem dec_474 : (image.code[474]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 474 (by unfold codeLen; omega)]; rfl
theorem dec_475 : (image.code[475]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 475 (by unfold codeLen; omega)]; rfl
theorem dec_476 : (image.code[476]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 476 (by unfold codeLen; omega)]; rfl
theorem dec_477 : (image.code[477]?).bind decodeInstruction = some (.base (.ADDI .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 477 (by unfold codeLen; omega)]; rfl
theorem dec_478 : (image.code[478]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 478 (by unfold codeLen; omega)]; rfl
theorem dec_479 : (image.code[479]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 479 (by unfold codeLen; omega)]; rfl
theorem dec_480 : (image.code[480]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 480 (by unfold codeLen; omega)]; rfl
theorem dec_481 : (image.code[481]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 481 (by unfold codeLen; omega)]; rfl
theorem dec_482 : (image.code[482]?).bind decodeInstruction = some (.base (.JAL .x1 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 482 (by unfold codeLen; omega)]; rfl
theorem dec_483 : (image.code[483]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 483 (by unfold codeLen; omega)]; rfl
theorem dec_484 : (image.code[484]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 484 (by unfold codeLen; omega)]; rfl
theorem dec_485 : (image.code[485]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 485 (by unfold codeLen; omega)]; rfl
theorem dec_486 : (image.code[486]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 486 (by unfold codeLen; omega)]; rfl
theorem dec_487 : (image.code[487]?).bind decodeInstruction = some (.base (.JAL .x1 (2095880 : BitVec 21))) := by rw [root_getElem?_eq 487 (by unfold codeLen; omega)]; rfl
theorem dec_488 : (image.code[488]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (84 : BitVec 13))) := by rw [root_getElem?_eq 488 (by unfold codeLen; omega)]; rfl
theorem dec_489 : (image.code[489]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 489 (by unfold codeLen; omega)]; rfl
theorem dec_490 : (image.code[490]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 490 (by unfold codeLen; omega)]; rfl
theorem dec_491 : (image.code[491]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 491 (by unfold codeLen; omega)]; rfl
theorem dec_492 : (image.code[492]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 492 (by unfold codeLen; omega)]; rfl
theorem dec_493 : (image.code[493]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 493 (by unfold codeLen; omega)]; rfl
theorem dec_494 : (image.code[494]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 494 (by unfold codeLen; omega)]; rfl
theorem dec_495 : (image.code[495]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 495 (by unfold codeLen; omega)]; rfl
theorem dec_496 : (image.code[496]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 496 (by unfold codeLen; omega)]; rfl
theorem dec_497 : (image.code[497]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 497 (by unfold codeLen; omega)]; rfl
theorem dec_498 : (image.code[498]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 498 (by unfold codeLen; omega)]; rfl
theorem dec_499 : (image.code[499]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 499 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
end Submission_Fetch0

section Submission_Fetch1

/-! Decoded RV64IM instruction lemmas [500..999]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_500 : (image.code[500]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (36 : BitVec 13))) := by rw [root_getElem?_eq 500 (by unfold codeLen; omega)]; rfl
theorem dec_501 : (image.code[501]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 501 (by unfold codeLen; omega)]; rfl
theorem dec_502 : (image.code[502]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 502 (by unfold codeLen; omega)]; rfl
theorem dec_503 : (image.code[503]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 503 (by unfold codeLen; omega)]; rfl
theorem dec_504 : (image.code[504]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 504 (by unfold codeLen; omega)]; rfl
theorem dec_505 : (image.code[505]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 505 (by unfold codeLen; omega)]; rfl
theorem dec_506 : (image.code[506]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 506 (by unfold codeLen; omega)]; rfl
theorem dec_507 : (image.code[507]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 507 (by unfold codeLen; omega)]; rfl
theorem dec_508 : (image.code[508]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 508 (by unfold codeLen; omega)]; rfl
theorem dec_509 : (image.code[509]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 509 (by unfold codeLen; omega)]; rfl
theorem dec_510 : (image.code[510]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 510 (by unfold codeLen; omega)]; rfl
theorem dec_511 : (image.code[511]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 511 (by unfold codeLen; omega)]; rfl
theorem dec_512 : (image.code[512]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 512 (by unfold codeLen; omega)]; rfl
theorem dec_513 : (image.code[513]?).bind decodeInstruction = some (.base (.ADDI .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 513 (by unfold codeLen; omega)]; rfl
theorem dec_514 : (image.code[514]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 514 (by unfold codeLen; omega)]; rfl
theorem dec_515 : (image.code[515]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 515 (by unfold codeLen; omega)]; rfl
theorem dec_516 : (image.code[516]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 516 (by unfold codeLen; omega)]; rfl
theorem dec_517 : (image.code[517]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 517 (by unfold codeLen; omega)]; rfl
theorem dec_518 : (image.code[518]?).bind decodeInstruction = some (.base (.JAL .x1 (2096792 : BitVec 21))) := by rw [root_getElem?_eq 518 (by unfold codeLen; omega)]; rfl
theorem dec_519 : (image.code[519]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 519 (by unfold codeLen; omega)]; rfl
theorem dec_520 : (image.code[520]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 520 (by unfold codeLen; omega)]; rfl
theorem dec_521 : (image.code[521]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 521 (by unfold codeLen; omega)]; rfl
theorem dec_522 : (image.code[522]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 522 (by unfold codeLen; omega)]; rfl
theorem dec_523 : (image.code[523]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 523 (by unfold codeLen; omega)]; rfl
theorem dec_524 : (image.code[524]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 524 (by unfold codeLen; omega)]; rfl
theorem dec_525 : (image.code[525]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 525 (by unfold codeLen; omega)]; rfl
theorem dec_526 : (image.code[526]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 526 (by unfold codeLen; omega)]; rfl
theorem dec_527 : (image.code[527]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 527 (by unfold codeLen; omega)]; rfl
theorem dec_528 : (image.code[528]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 528 (by unfold codeLen; omega)]; rfl
theorem dec_529 : (image.code[529]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 529 (by unfold codeLen; omega)]; rfl
theorem dec_530 : (image.code[530]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (40 : BitVec 13))) := by rw [root_getElem?_eq 530 (by unfold codeLen; omega)]; rfl
theorem dec_531 : (image.code[531]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 531 (by unfold codeLen; omega)]; rfl
theorem dec_532 : (image.code[532]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 532 (by unfold codeLen; omega)]; rfl
theorem dec_533 : (image.code[533]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 533 (by unfold codeLen; omega)]; rfl
theorem dec_534 : (image.code[534]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 534 (by unfold codeLen; omega)]; rfl
theorem dec_535 : (image.code[535]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 535 (by unfold codeLen; omega)]; rfl
theorem dec_536 : (image.code[536]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 536 (by unfold codeLen; omega)]; rfl
theorem dec_537 : (image.code[537]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 537 (by unfold codeLen; omega)]; rfl
theorem dec_538 : (image.code[538]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 538 (by unfold codeLen; omega)]; rfl
theorem dec_539 : (image.code[539]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 539 (by unfold codeLen; omega)]; rfl
theorem dec_540 : (image.code[540]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 540 (by unfold codeLen; omega)]; rfl
theorem dec_541 : (image.code[541]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 541 (by unfold codeLen; omega)]; rfl
theorem dec_542 : (image.code[542]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 542 (by unfold codeLen; omega)]; rfl
theorem dec_543 : (image.code[543]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 543 (by unfold codeLen; omega)]; rfl
theorem dec_544 : (image.code[544]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (232 : BitVec 12))) := by rw [root_getElem?_eq 544 (by unfold codeLen; omega)]; rfl
theorem dec_545 : (image.code[545]?).bind decodeInstruction = some (.base (.ADDI .x5 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 545 (by unfold codeLen; omega)]; rfl
theorem dec_546 : (image.code[546]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 546 (by unfold codeLen; omega)]; rfl
theorem dec_547 : (image.code[547]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 547 (by unfold codeLen; omega)]; rfl
theorem dec_548 : (image.code[548]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 548 (by unfold codeLen; omega)]; rfl
theorem dec_549 : (image.code[549]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 549 (by unfold codeLen; omega)]; rfl
theorem dec_550 : (image.code[550]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 550 (by unfold codeLen; omega)]; rfl
theorem dec_551 : (image.code[551]?).bind decodeInstruction = some (.base (.JAL .x1 (2095344 : BitVec 21))) := by rw [root_getElem?_eq 551 (by unfold codeLen; omega)]; rfl
theorem dec_552 : (image.code[552]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 552 (by unfold codeLen; omega)]; rfl
theorem dec_553 : (image.code[553]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 553 (by unfold codeLen; omega)]; rfl
theorem dec_554 : (image.code[554]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 554 (by unfold codeLen; omega)]; rfl
theorem dec_555 : (image.code[555]?).bind decodeInstruction = some (.base (.ADDI .x6 .x9 (4095 : BitVec 12))) := by rw [root_getElem?_eq 555 (by unfold codeLen; omega)]; rfl
theorem dec_556 : (image.code[556]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 556 (by unfold codeLen; omega)]; rfl
theorem dec_557 : (image.code[557]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 557 (by unfold codeLen; omega)]; rfl
theorem dec_558 : (image.code[558]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 558 (by unfold codeLen; omega)]; rfl
theorem dec_559 : (image.code[559]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 559 (by unfold codeLen; omega)]; rfl
theorem dec_560 : (image.code[560]?).bind decodeInstruction = some (.base (.ADDI .x7 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 560 (by unfold codeLen; omega)]; rfl
theorem dec_561 : (image.code[561]?).bind decodeInstruction = some (.base (.SLLI .x28 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 561 (by unfold codeLen; omega)]; rfl
theorem dec_562 : (image.code[562]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (24 : BitVec 13))) := by rw [root_getElem?_eq 562 (by unfold codeLen; omega)]; rfl
theorem dec_563 : (image.code[563]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 563 (by unfold codeLen; omega)]; rfl
theorem dec_564 : (image.code[564]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 564 (by unfold codeLen; omega)]; rfl
theorem dec_565 : (image.code[565]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 565 (by unfold codeLen; omega)]; rfl
theorem dec_566 : (image.code[566]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 566 (by unfold codeLen; omega)]; rfl
theorem dec_567 : (image.code[567]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 567 (by unfold codeLen; omega)]; rfl
theorem dec_568 : (image.code[568]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 568 (by unfold codeLen; omega)]; rfl
theorem dec_569 : (image.code[569]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 569 (by unfold codeLen; omega)]; rfl
theorem dec_570 : (image.code[570]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 570 (by unfold codeLen; omega)]; rfl
theorem dec_571 : (image.code[571]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 571 (by unfold codeLen; omega)]; rfl
theorem dec_572 : (image.code[572]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 572 (by unfold codeLen; omega)]; rfl
theorem dec_573 : (image.code[573]?).bind decodeInstruction = some (.base (.JAL .x1 (2095256 : BitVec 21))) := by rw [root_getElem?_eq 573 (by unfold codeLen; omega)]; rfl
theorem dec_574 : (image.code[574]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 574 (by unfold codeLen; omega)]; rfl
theorem dec_575 : (image.code[575]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 575 (by unfold codeLen; omega)]; rfl
theorem dec_576 : (image.code[576]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 576 (by unfold codeLen; omega)]; rfl
theorem dec_577 : (image.code[577]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 577 (by unfold codeLen; omega)]; rfl
theorem dec_578 : (image.code[578]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 578 (by unfold codeLen; omega)]; rfl
theorem dec_579 : (image.code[579]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 579 (by unfold codeLen; omega)]; rfl
theorem dec_580 : (image.code[580]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 580 (by unfold codeLen; omega)]; rfl
theorem dec_581 : (image.code[581]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 581 (by unfold codeLen; omega)]; rfl
theorem dec_582 : (image.code[582]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 582 (by unfold codeLen; omega)]; rfl
theorem dec_583 : (image.code[583]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 583 (by unfold codeLen; omega)]; rfl
theorem dec_584 : (image.code[584]?).bind decodeInstruction = some (.base (.JAL .x1 (2096528 : BitVec 21))) := by rw [root_getElem?_eq 584 (by unfold codeLen; omega)]; rfl
theorem dec_585 : (image.code[585]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 585 (by unfold codeLen; omega)]; rfl
theorem dec_586 : (image.code[586]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 586 (by unfold codeLen; omega)]; rfl
theorem dec_587 : (image.code[587]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 587 (by unfold codeLen; omega)]; rfl
theorem dec_588 : (image.code[588]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 588 (by unfold codeLen; omega)]; rfl
theorem dec_589 : (image.code[589]?).bind decodeInstruction = some (.base (.JAL .x1 (2095472 : BitVec 21))) := by rw [root_getElem?_eq 589 (by unfold codeLen; omega)]; rfl
theorem dec_590 : (image.code[590]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (424 : BitVec 13))) := by rw [root_getElem?_eq 590 (by unfold codeLen; omega)]; rfl
theorem dec_591 : (image.code[591]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 591 (by unfold codeLen; omega)]; rfl
theorem dec_592 : (image.code[592]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 592 (by unfold codeLen; omega)]; rfl
theorem dec_593 : (image.code[593]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 593 (by unfold codeLen; omega)]; rfl
theorem dec_594 : (image.code[594]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 594 (by unfold codeLen; omega)]; rfl
theorem dec_595 : (image.code[595]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 595 (by unfold codeLen; omega)]; rfl
theorem dec_596 : (image.code[596]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 596 (by unfold codeLen; omega)]; rfl
theorem dec_597 : (image.code[597]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (184 : BitVec 13))) := by rw [root_getElem?_eq 597 (by unfold codeLen; omega)]; rfl
theorem dec_598 : (image.code[598]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 598 (by unfold codeLen; omega)]; rfl
theorem dec_599 : (image.code[599]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 599 (by unfold codeLen; omega)]; rfl
theorem dec_600 : (image.code[600]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 600 (by unfold codeLen; omega)]; rfl
theorem dec_601 : (image.code[601]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 601 (by unfold codeLen; omega)]; rfl
theorem dec_602 : (image.code[602]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 602 (by unfold codeLen; omega)]; rfl
theorem dec_603 : (image.code[603]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 603 (by unfold codeLen; omega)]; rfl
theorem dec_604 : (image.code[604]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 604 (by unfold codeLen; omega)]; rfl
theorem dec_605 : (image.code[605]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 605 (by unfold codeLen; omega)]; rfl
theorem dec_606 : (image.code[606]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 606 (by unfold codeLen; omega)]; rfl
theorem dec_607 : (image.code[607]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 607 (by unfold codeLen; omega)]; rfl
theorem dec_608 : (image.code[608]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 608 (by unfold codeLen; omega)]; rfl
theorem dec_609 : (image.code[609]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 609 (by unfold codeLen; omega)]; rfl
theorem dec_610 : (image.code[610]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 610 (by unfold codeLen; omega)]; rfl
theorem dec_611 : (image.code[611]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 611 (by unfold codeLen; omega)]; rfl
theorem dec_612 : (image.code[612]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))) := by rw [root_getElem?_eq 612 (by unfold codeLen; omega)]; rfl
theorem dec_613 : (image.code[613]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 613 (by unfold codeLen; omega)]; rfl
theorem dec_614 : (image.code[614]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := by rw [root_getElem?_eq 614 (by unfold codeLen; omega)]; rfl
theorem dec_615 : (image.code[615]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 615 (by unfold codeLen; omega)]; rfl
theorem dec_616 : (image.code[616]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 616 (by unfold codeLen; omega)]; rfl
theorem dec_617 : (image.code[617]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 617 (by unfold codeLen; omega)]; rfl
theorem dec_618 : (image.code[618]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 618 (by unfold codeLen; omega)]; rfl
theorem dec_619 : (image.code[619]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 619 (by unfold codeLen; omega)]; rfl
theorem dec_620 : (image.code[620]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 620 (by unfold codeLen; omega)]; rfl
theorem dec_621 : (image.code[621]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 621 (by unfold codeLen; omega)]; rfl
theorem dec_622 : (image.code[622]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 622 (by unfold codeLen; omega)]; rfl
theorem dec_623 : (image.code[623]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 623 (by unfold codeLen; omega)]; rfl
theorem dec_624 : (image.code[624]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 624 (by unfold codeLen; omega)]; rfl
theorem dec_625 : (image.code[625]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 625 (by unfold codeLen; omega)]; rfl
theorem dec_626 : (image.code[626]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 626 (by unfold codeLen; omega)]; rfl
theorem dec_627 : (image.code[627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 627 (by unfold codeLen; omega)]; rfl
theorem dec_628 : (image.code[628]?).bind decodeInstruction = some (.base (.JAL .x1 (2095468 : BitVec 21))) := by rw [root_getElem?_eq 628 (by unfold codeLen; omega)]; rfl
theorem dec_629 : (image.code[629]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (268 : BitVec 13))) := by rw [root_getElem?_eq 629 (by unfold codeLen; omega)]; rfl
theorem dec_630 : (image.code[630]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 630 (by unfold codeLen; omega)]; rfl
theorem dec_631 : (image.code[631]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 631 (by unfold codeLen; omega)]; rfl
theorem dec_632 : (image.code[632]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 632 (by unfold codeLen; omega)]; rfl
theorem dec_633 : (image.code[633]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 633 (by unfold codeLen; omega)]; rfl
theorem dec_634 : (image.code[634]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (248 : BitVec 13))) := by rw [root_getElem?_eq 634 (by unfold codeLen; omega)]; rfl
theorem dec_635 : (image.code[635]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 635 (by unfold codeLen; omega)]; rfl
theorem dec_636 : (image.code[636]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 636 (by unfold codeLen; omega)]; rfl
theorem dec_637 : (image.code[637]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 637 (by unfold codeLen; omega)]; rfl
theorem dec_638 : (image.code[638]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 638 (by unfold codeLen; omega)]; rfl
theorem dec_639 : (image.code[639]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 639 (by unfold codeLen; omega)]; rfl
theorem dec_640 : (image.code[640]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 640 (by unfold codeLen; omega)]; rfl
theorem dec_641 : (image.code[641]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 641 (by unfold codeLen; omega)]; rfl
theorem dec_642 : (image.code[642]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 642 (by unfold codeLen; omega)]; rfl
theorem dec_643 : (image.code[643]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 643 (by unfold codeLen; omega)]; rfl
theorem dec_644 : (image.code[644]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 644 (by unfold codeLen; omega)]; rfl
theorem dec_645 : (image.code[645]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 645 (by unfold codeLen; omega)]; rfl
theorem dec_646 : (image.code[646]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 646 (by unfold codeLen; omega)]; rfl
theorem dec_647 : (image.code[647]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 647 (by unfold codeLen; omega)]; rfl
theorem dec_648 : (image.code[648]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 648 (by unfold codeLen; omega)]; rfl
theorem dec_649 : (image.code[649]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 649 (by unfold codeLen; omega)]; rfl
theorem dec_650 : (image.code[650]?).bind decodeInstruction = some (.base (.JAL .x1 (2095028 : BitVec 21))) := by rw [root_getElem?_eq 650 (by unfold codeLen; omega)]; rfl
theorem dec_651 : (image.code[651]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 651 (by unfold codeLen; omega)]; rfl
theorem dec_652 : (image.code[652]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 652 (by unfold codeLen; omega)]; rfl
theorem dec_653 : (image.code[653]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 653 (by unfold codeLen; omega)]; rfl
theorem dec_654 : (image.code[654]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 654 (by unfold codeLen; omega)]; rfl
theorem dec_655 : (image.code[655]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 655 (by unfold codeLen; omega)]; rfl
theorem dec_656 : (image.code[656]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 656 (by unfold codeLen; omega)]; rfl
theorem dec_657 : (image.code[657]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 657 (by unfold codeLen; omega)]; rfl
theorem dec_658 : (image.code[658]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 658 (by unfold codeLen; omega)]; rfl
theorem dec_659 : (image.code[659]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 659 (by unfold codeLen; omega)]; rfl
theorem dec_660 : (image.code[660]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 660 (by unfold codeLen; omega)]; rfl
theorem dec_661 : (image.code[661]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 661 (by unfold codeLen; omega)]; rfl
theorem dec_662 : (image.code[662]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 662 (by unfold codeLen; omega)]; rfl
theorem dec_663 : (image.code[663]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 663 (by unfold codeLen; omega)]; rfl
theorem dec_664 : (image.code[664]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))) := by rw [root_getElem?_eq 664 (by unfold codeLen; omega)]; rfl
theorem dec_665 : (image.code[665]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 665 (by unfold codeLen; omega)]; rfl
theorem dec_666 : (image.code[666]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := by rw [root_getElem?_eq 666 (by unfold codeLen; omega)]; rfl
theorem dec_667 : (image.code[667]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 667 (by unfold codeLen; omega)]; rfl
theorem dec_668 : (image.code[668]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 668 (by unfold codeLen; omega)]; rfl
theorem dec_669 : (image.code[669]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 669 (by unfold codeLen; omega)]; rfl
theorem dec_670 : (image.code[670]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 670 (by unfold codeLen; omega)]; rfl
theorem dec_671 : (image.code[671]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 671 (by unfold codeLen; omega)]; rfl
theorem dec_672 : (image.code[672]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 672 (by unfold codeLen; omega)]; rfl
theorem dec_673 : (image.code[673]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 673 (by unfold codeLen; omega)]; rfl
theorem dec_674 : (image.code[674]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 674 (by unfold codeLen; omega)]; rfl
theorem dec_675 : (image.code[675]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 675 (by unfold codeLen; omega)]; rfl
theorem dec_676 : (image.code[676]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 676 (by unfold codeLen; omega)]; rfl
theorem dec_677 : (image.code[677]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 677 (by unfold codeLen; omega)]; rfl
theorem dec_678 : (image.code[678]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 678 (by unfold codeLen; omega)]; rfl
theorem dec_679 : (image.code[679]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 679 (by unfold codeLen; omega)]; rfl
theorem dec_680 : (image.code[680]?).bind decodeInstruction = some (.base (.JAL .x1 (2095260 : BitVec 21))) := by rw [root_getElem?_eq 680 (by unfold codeLen; omega)]; rfl
theorem dec_681 : (image.code[681]?).bind decodeInstruction = some (.base (.BGE .x0 .x10 (60 : BitVec 13))) := by rw [root_getElem?_eq 681 (by unfold codeLen; omega)]; rfl
theorem dec_682 : (image.code[682]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 682 (by unfold codeLen; omega)]; rfl
theorem dec_683 : (image.code[683]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 683 (by unfold codeLen; omega)]; rfl
theorem dec_684 : (image.code[684]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 684 (by unfold codeLen; omega)]; rfl
theorem dec_685 : (image.code[685]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 685 (by unfold codeLen; omega)]; rfl
theorem dec_686 : (image.code[686]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (40 : BitVec 13))) := by rw [root_getElem?_eq 686 (by unfold codeLen; omega)]; rfl
theorem dec_687 : (image.code[687]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 687 (by unfold codeLen; omega)]; rfl
theorem dec_688 : (image.code[688]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 688 (by unfold codeLen; omega)]; rfl
theorem dec_689 : (image.code[689]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 689 (by unfold codeLen; omega)]; rfl
theorem dec_690 : (image.code[690]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 690 (by unfold codeLen; omega)]; rfl
theorem dec_691 : (image.code[691]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 691 (by unfold codeLen; omega)]; rfl
theorem dec_692 : (image.code[692]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 692 (by unfold codeLen; omega)]; rfl
theorem dec_693 : (image.code[693]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 693 (by unfold codeLen; omega)]; rfl
theorem dec_694 : (image.code[694]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 694 (by unfold codeLen; omega)]; rfl
theorem dec_695 : (image.code[695]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 695 (by unfold codeLen; omega)]; rfl
theorem dec_696 : (image.code[696]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 696 (by unfold codeLen; omega)]; rfl
theorem dec_697 : (image.code[697]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 697 (by unfold codeLen; omega)]; rfl
theorem dec_698 : (image.code[698]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (48 : BitVec 12))) := by rw [root_getElem?_eq 698 (by unfold codeLen; omega)]; rfl
theorem dec_699 : (image.code[699]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (224 : BitVec 12))) := by rw [root_getElem?_eq 699 (by unfold codeLen; omega)]; rfl
theorem dec_700 : (image.code[700]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (216 : BitVec 12))) := by rw [root_getElem?_eq 700 (by unfold codeLen; omega)]; rfl
theorem dec_701 : (image.code[701]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 701 (by unfold codeLen; omega)]; rfl
theorem dec_702 : (image.code[702]?).bind decodeInstruction = some (.base (.JAL .x1 (2094708 : BitVec 21))) := by rw [root_getElem?_eq 702 (by unfold codeLen; omega)]; rfl
theorem dec_703 : (image.code[703]?).bind decodeInstruction = some (.base (.SLLI .x5 .x9 (6 : BitVec 6))) := by rw [root_getElem?_eq 703 (by unfold codeLen; omega)]; rfl
theorem dec_704 : (image.code[704]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 704 (by unfold codeLen; omega)]; rfl
theorem dec_705 : (image.code[705]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 705 (by unfold codeLen; omega)]; rfl
theorem dec_706 : (image.code[706]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 706 (by unfold codeLen; omega)]; rfl
theorem dec_707 : (image.code[707]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (192 : BitVec 13))) := by rw [root_getElem?_eq 707 (by unfold codeLen; omega)]; rfl
theorem dec_708 : (image.code[708]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 708 (by unfold codeLen; omega)]; rfl
theorem dec_709 : (image.code[709]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 709 (by unfold codeLen; omega)]; rfl
theorem dec_710 : (image.code[710]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 710 (by unfold codeLen; omega)]; rfl
theorem dec_711 : (image.code[711]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 711 (by unfold codeLen; omega)]; rfl
theorem dec_712 : (image.code[712]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 712 (by unfold codeLen; omega)]; rfl
theorem dec_713 : (image.code[713]?).bind decodeInstruction = some (.base (.JAL .x1 (2094696 : BitVec 21))) := by rw [root_getElem?_eq 713 (by unfold codeLen; omega)]; rfl
theorem dec_714 : (image.code[714]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 714 (by unfold codeLen; omega)]; rfl
theorem dec_715 : (image.code[715]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (6 : BitVec 6))) := by rw [root_getElem?_eq 715 (by unfold codeLen; omega)]; rfl
theorem dec_716 : (image.code[716]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 716 (by unfold codeLen; omega)]; rfl
theorem dec_717 : (image.code[717]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 717 (by unfold codeLen; omega)]; rfl
theorem dec_718 : (image.code[718]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x18)) := by rw [root_getElem?_eq 718 (by unfold codeLen; omega)]; rfl
theorem dec_719 : (image.code[719]?).bind decodeInstruction = some (.base (.ADD .x7 .x22 .x7)) := by rw [root_getElem?_eq 719 (by unfold codeLen; omega)]; rfl
theorem dec_720 : (image.code[720]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x6)) := by rw [root_getElem?_eq 720 (by unfold codeLen; omega)]; rfl
theorem dec_721 : (image.code[721]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 721 (by unfold codeLen; omega)]; rfl
theorem dec_722 : (image.code[722]?).bind decodeInstruction = some (.base (.ANDI .x29 .x5 (63 : BitVec 12))) := by rw [root_getElem?_eq 722 (by unfold codeLen; omega)]; rfl
theorem dec_723 : (image.code[723]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 723 (by unfold codeLen; omega)]; rfl
theorem dec_724 : (image.code[724]?).bind decodeInstruction = some (.base (.SLL .x30 .x30 .x29)) := by rw [root_getElem?_eq 724 (by unfold codeLen; omega)]; rfl
theorem dec_725 : (image.code[725]?).bind decodeInstruction = some (.base (.OR .x28 .x28 .x30)) := by rw [root_getElem?_eq 725 (by unfold codeLen; omega)]; rfl
theorem dec_726 : (image.code[726]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 726 (by unfold codeLen; omega)]; rfl
theorem dec_727 : (image.code[727]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (26 : BitVec 12))) := by rw [root_getElem?_eq 727 (by unfold codeLen; omega)]; rfl
theorem dec_728 : (image.code[728]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 728 (by unfold codeLen; omega)]; rfl
theorem dec_729 : (image.code[729]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 729 (by unfold codeLen; omega)]; rfl
theorem dec_730 : (image.code[730]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 730 (by unfold codeLen; omega)]; rfl
theorem dec_731 : (image.code[731]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 731 (by unfold codeLen; omega)]; rfl
theorem dec_732 : (image.code[732]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 732 (by unfold codeLen; omega)]; rfl
theorem dec_733 : (image.code[733]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 733 (by unfold codeLen; omega)]; rfl
theorem dec_734 : (image.code[734]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 734 (by unfold codeLen; omega)]; rfl
theorem dec_735 : (image.code[735]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 735 (by unfold codeLen; omega)]; rfl
theorem dec_736 : (image.code[736]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 736 (by unfold codeLen; omega)]; rfl
theorem dec_737 : (image.code[737]?).bind decodeInstruction = some (.base (.JAL .x1 (2095100 : BitVec 21))) := by rw [root_getElem?_eq 737 (by unfold codeLen; omega)]; rfl
theorem dec_738 : (image.code[738]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (26 : BitVec 12))) := by rw [root_getElem?_eq 738 (by unfold codeLen; omega)]; rfl
theorem dec_739 : (image.code[739]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 739 (by unfold codeLen; omega)]; rfl
theorem dec_740 : (image.code[740]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 740 (by unfold codeLen; omega)]; rfl
theorem dec_741 : (image.code[741]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (216 : BitVec 12))) := by rw [root_getElem?_eq 741 (by unfold codeLen; omega)]; rfl
theorem dec_742 : (image.code[742]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 742 (by unfold codeLen; omega)]; rfl
theorem dec_743 : (image.code[743]?).bind decodeInstruction = some (.base (.JAL .x1 (2095008 : BitVec 21))) := by rw [root_getElem?_eq 743 (by unfold codeLen; omega)]; rfl
theorem dec_744 : (image.code[744]?).bind decodeInstruction = some (.base (.BLT .x0 .x10 (28 : BitVec 13))) := by rw [root_getElem?_eq 744 (by unfold codeLen; omega)]; rfl
theorem dec_745 : (image.code[745]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 745 (by unfold codeLen; omega)]; rfl
theorem dec_746 : (image.code[746]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 746 (by unfold codeLen; omega)]; rfl
theorem dec_747 : (image.code[747]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 747 (by unfold codeLen; omega)]; rfl
theorem dec_748 : (image.code[748]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 748 (by unfold codeLen; omega)]; rfl
theorem dec_749 : (image.code[749]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 749 (by unfold codeLen; omega)]; rfl
theorem dec_750 : (image.code[750]?).bind decodeInstruction = some (.base (.JAL .x1 (2094548 : BitVec 21))) := by rw [root_getElem?_eq 750 (by unfold codeLen; omega)]; rfl
theorem dec_751 : (image.code[751]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 751 (by unfold codeLen; omega)]; rfl
theorem dec_752 : (image.code[752]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 752 (by unfold codeLen; omega)]; rfl
theorem dec_753 : (image.code[753]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 753 (by unfold codeLen; omega)]; rfl
theorem dec_754 : (image.code[754]?).bind decodeInstruction = some (.base (.JAL .x0 (2096960 : BitVec 21))) := by rw [root_getElem?_eq 754 (by unfold codeLen; omega)]; rfl
theorem dec_755 : (image.code[755]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (48 : BitVec 12))) := by rw [root_getElem?_eq 755 (by unfold codeLen; omega)]; rfl
theorem dec_756 : (image.code[756]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 756 (by unfold codeLen; omega)]; rfl
theorem dec_757 : (image.code[757]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 757 (by unfold codeLen; omega)]; rfl
theorem dec_758 : (image.code[758]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 758 (by unfold codeLen; omega)]; rfl
theorem dec_759 : (image.code[759]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (52 : BitVec 13))) := by rw [root_getElem?_eq 759 (by unfold codeLen; omega)]; rfl
theorem dec_760 : (image.code[760]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 760 (by unfold codeLen; omega)]; rfl
theorem dec_761 : (image.code[761]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 761 (by unfold codeLen; omega)]; rfl
theorem dec_762 : (image.code[762]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 762 (by unfold codeLen; omega)]; rfl
theorem dec_763 : (image.code[763]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x12)) := by rw [root_getElem?_eq 763 (by unfold codeLen; omega)]; rfl
theorem dec_764 : (image.code[764]?).bind decodeInstruction = some (.base (.MULHU .x30 .x28 .x12)) := by rw [root_getElem?_eq 764 (by unfold codeLen; omega)]; rfl
theorem dec_765 : (image.code[765]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x7)) := by rw [root_getElem?_eq 765 (by unfold codeLen; omega)]; rfl
theorem dec_766 : (image.code[766]?).bind decodeInstruction = some (.base (.SLTU .x29 .x31 .x29)) := by rw [root_getElem?_eq 766 (by unfold codeLen; omega)]; rfl
theorem dec_767 : (image.code[767]?).bind decodeInstruction = some (.base (.ADD .x7 .x30 .x29)) := by rw [root_getElem?_eq 767 (by unfold codeLen; omega)]; rfl
theorem dec_768 : (image.code[768]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 768 (by unfold codeLen; omega)]; rfl
theorem dec_769 : (image.code[769]?).bind decodeInstruction = some (.base (.SD .x28 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 769 (by unfold codeLen; omega)]; rfl
theorem dec_770 : (image.code[770]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 770 (by unfold codeLen; omega)]; rfl
theorem dec_771 : (image.code[771]?).bind decodeInstruction = some (.base (.JAL .x0 (2097104 : BitVec 21))) := by rw [root_getElem?_eq 771 (by unfold codeLen; omega)]; rfl
theorem dec_772 : (image.code[772]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 772 (by unfold codeLen; omega)]; rfl
theorem dec_773 : (image.code[773]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 773 (by unfold codeLen; omega)]; rfl
theorem dec_774 : (image.code[774]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 774 (by unfold codeLen; omega)]; rfl
theorem dec_775 : (image.code[775]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (36 : BitVec 13))) := by rw [root_getElem?_eq 775 (by unfold codeLen; omega)]; rfl
theorem dec_776 : (image.code[776]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 776 (by unfold codeLen; omega)]; rfl
theorem dec_777 : (image.code[777]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 777 (by unfold codeLen; omega)]; rfl
theorem dec_778 : (image.code[778]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x7)) := by rw [root_getElem?_eq 778 (by unfold codeLen; omega)]; rfl
theorem dec_779 : (image.code[779]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 779 (by unfold codeLen; omega)]; rfl
theorem dec_780 : (image.code[780]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x7)) := by rw [root_getElem?_eq 780 (by unfold codeLen; omega)]; rfl
theorem dec_781 : (image.code[781]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 781 (by unfold codeLen; omega)]; rfl
theorem dec_782 : (image.code[782]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 782 (by unfold codeLen; omega)]; rfl
theorem dec_783 : (image.code[783]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 783 (by unfold codeLen; omega)]; rfl
theorem dec_784 : (image.code[784]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 784 (by unfold codeLen; omega)]; rfl
theorem dec_785 : (image.code[785]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (24 : BitVec 13))) := by rw [root_getElem?_eq 785 (by unfold codeLen; omega)]; rfl
theorem dec_786 : (image.code[786]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 786 (by unfold codeLen; omega)]; rfl
theorem dec_787 : (image.code[787]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x7)) := by rw [root_getElem?_eq 787 (by unfold codeLen; omega)]; rfl
theorem dec_788 : (image.code[788]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 788 (by unfold codeLen; omega)]; rfl
theorem dec_789 : (image.code[789]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 789 (by unfold codeLen; omega)]; rfl
theorem dec_790 : (image.code[790]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 790 (by unfold codeLen; omega)]; rfl
theorem dec_791 : (image.code[791]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 791 (by unfold codeLen; omega)]; rfl
theorem dec_792 : (image.code[792]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (16 : BitVec 12))) := by rw [root_getElem?_eq 792 (by unfold codeLen; omega)]; rfl
theorem dec_793 : (image.code[793]?).bind decodeInstruction = some (.base (.MUL .x5 .x10 .x27)) := by rw [root_getElem?_eq 793 (by unfold codeLen; omega)]; rfl
theorem dec_794 : (image.code[794]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 794 (by unfold codeLen; omega)]; rfl
theorem dec_795 : (image.code[795]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 795 (by unfold codeLen; omega)]; rfl
theorem dec_796 : (image.code[796]?).bind decodeInstruction = some (.base (.MUL .x5 .x11 .x27)) := by rw [root_getElem?_eq 796 (by unfold codeLen; omega)]; rfl
theorem dec_797 : (image.code[797]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 797 (by unfold codeLen; omega)]; rfl
theorem dec_798 : (image.code[798]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 798 (by unfold codeLen; omega)]; rfl
theorem dec_799 : (image.code[799]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 799 (by unfold codeLen; omega)]; rfl
theorem dec_800 : (image.code[800]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 800 (by unfold codeLen; omega)]; rfl
theorem dec_801 : (image.code[801]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 801 (by unfold codeLen; omega)]; rfl
theorem dec_802 : (image.code[802]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 802 (by unfold codeLen; omega)]; rfl
theorem dec_803 : (image.code[803]?).bind decodeInstruction = some (.base (.JAL .x1 (2094304 : BitVec 21))) := by rw [root_getElem?_eq 803 (by unfold codeLen; omega)]; rfl
theorem dec_804 : (image.code[804]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 804 (by unfold codeLen; omega)]; rfl
theorem dec_805 : (image.code[805]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 805 (by unfold codeLen; omega)]; rfl
theorem dec_806 : (image.code[806]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 806 (by unfold codeLen; omega)]; rfl
theorem dec_807 : (image.code[807]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (136 : BitVec 13))) := by rw [root_getElem?_eq 807 (by unfold codeLen; omega)]; rfl
theorem dec_808 : (image.code[808]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 808 (by unfold codeLen; omega)]; rfl
theorem dec_809 : (image.code[809]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 809 (by unfold codeLen; omega)]; rfl
theorem dec_810 : (image.code[810]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (216 : BitVec 12))) := by rw [root_getElem?_eq 810 (by unfold codeLen; omega)]; rfl
theorem dec_811 : (image.code[811]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x6)) := by rw [root_getElem?_eq 811 (by unfold codeLen; omega)]; rfl
theorem dec_812 : (image.code[812]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 812 (by unfold codeLen; omega)]; rfl
theorem dec_813 : (image.code[813]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x6)) := by rw [root_getElem?_eq 813 (by unfold codeLen; omega)]; rfl
theorem dec_814 : (image.code[814]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 814 (by unfold codeLen; omega)]; rfl
theorem dec_815 : (image.code[815]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 815 (by unfold codeLen; omega)]; rfl
theorem dec_816 : (image.code[816]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 816 (by unfold codeLen; omega)]; rfl
theorem dec_817 : (image.code[817]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 817 (by unfold codeLen; omega)]; rfl
theorem dec_818 : (image.code[818]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 818 (by unfold codeLen; omega)]; rfl
theorem dec_819 : (image.code[819]?).bind decodeInstruction = some (.base (.JAL .x1 (2094952 : BitVec 21))) := by rw [root_getElem?_eq 819 (by unfold codeLen; omega)]; rfl
theorem dec_820 : (image.code[820]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 820 (by unfold codeLen; omega)]; rfl
theorem dec_821 : (image.code[821]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 821 (by unfold codeLen; omega)]; rfl
theorem dec_822 : (image.code[822]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 822 (by unfold codeLen; omega)]; rfl
theorem dec_823 : (image.code[823]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 823 (by unfold codeLen; omega)]; rfl
theorem dec_824 : (image.code[824]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 824 (by unfold codeLen; omega)]; rfl
theorem dec_825 : (image.code[825]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 825 (by unfold codeLen; omega)]; rfl
theorem dec_826 : (image.code[826]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 826 (by unfold codeLen; omega)]; rfl
theorem dec_827 : (image.code[827]?).bind decodeInstruction = some (.base (.JAL .x1 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 827 (by unfold codeLen; omega)]; rfl
theorem dec_828 : (image.code[828]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 828 (by unfold codeLen; omega)]; rfl
theorem dec_829 : (image.code[829]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 829 (by unfold codeLen; omega)]; rfl
theorem dec_830 : (image.code[830]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 830 (by unfold codeLen; omega)]; rfl
theorem dec_831 : (image.code[831]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 831 (by unfold codeLen; omega)]; rfl
theorem dec_832 : (image.code[832]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 832 (by unfold codeLen; omega)]; rfl
theorem dec_833 : (image.code[833]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 833 (by unfold codeLen; omega)]; rfl
theorem dec_834 : (image.code[834]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 834 (by unfold codeLen; omega)]; rfl
theorem dec_835 : (image.code[835]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 835 (by unfold codeLen; omega)]; rfl
theorem dec_836 : (image.code[836]?).bind decodeInstruction = some (.base (.JAL .x1 (2094340 : BitVec 21))) := by rw [root_getElem?_eq 836 (by unfold codeLen; omega)]; rfl
theorem dec_837 : (image.code[837]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 837 (by unfold codeLen; omega)]; rfl
theorem dec_838 : (image.code[838]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 838 (by unfold codeLen; omega)]; rfl
theorem dec_839 : (image.code[839]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 839 (by unfold codeLen; omega)]; rfl
theorem dec_840 : (image.code[840]?).bind decodeInstruction = some (.base (.JAL .x0 (2097016 : BitVec 21))) := by rw [root_getElem?_eq 840 (by unfold codeLen; omega)]; rfl
theorem dec_841 : (image.code[841]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 841 (by unfold codeLen; omega)]; rfl
theorem dec_842 : (image.code[842]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 842 (by unfold codeLen; omega)]; rfl
theorem dec_843 : (image.code[843]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 843 (by unfold codeLen; omega)]; rfl
theorem dec_844 : (image.code[844]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 844 (by unfold codeLen; omega)]; rfl
theorem dec_845 : (image.code[845]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 845 (by unfold codeLen; omega)]; rfl
theorem dec_846 : (image.code[846]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 846 (by unfold codeLen; omega)]; rfl
theorem dec_847 : (image.code[847]?).bind decodeInstruction = some (.base (.JAL .x1 (2096856 : BitVec 21))) := by rw [root_getElem?_eq 847 (by unfold codeLen; omega)]; rfl
theorem dec_848 : (image.code[848]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (16 : BitVec 12))) := by rw [root_getElem?_eq 848 (by unfold codeLen; omega)]; rfl
theorem dec_849 : (image.code[849]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 849 (by unfold codeLen; omega)]; rfl
theorem dec_850 : (image.code[850]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 850 (by unfold codeLen; omega)]; rfl
theorem dec_851 : (image.code[851]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 851 (by unfold codeLen; omega)]; rfl
theorem dec_852 : (image.code[852]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 852 (by unfold codeLen; omega)]; rfl
theorem dec_853 : (image.code[853]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 853 (by unfold codeLen; omega)]; rfl
theorem dec_854 : (image.code[854]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 854 (by unfold codeLen; omega)]; rfl
theorem dec_855 : (image.code[855]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 855 (by unfold codeLen; omega)]; rfl
theorem dec_856 : (image.code[856]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 856 (by unfold codeLen; omega)]; rfl
theorem dec_857 : (image.code[857]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (432 : BitVec 13))) := by rw [root_getElem?_eq 857 (by unfold codeLen; omega)]; rfl
theorem dec_858 : (image.code[858]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 858 (by unfold codeLen; omega)]; rfl
theorem dec_859 : (image.code[859]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 859 (by unfold codeLen; omega)]; rfl
theorem dec_860 : (image.code[860]?).bind decodeInstruction = some (.base (.JAL .x1 (2096880 : BitVec 21))) := by rw [root_getElem?_eq 860 (by unfold codeLen; omega)]; rfl
theorem dec_861 : (image.code[861]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 861 (by unfold codeLen; omega)]; rfl
theorem dec_862 : (image.code[862]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 862 (by unfold codeLen; omega)]; rfl
theorem dec_863 : (image.code[863]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 863 (by unfold codeLen; omega)]; rfl
theorem dec_864 : (image.code[864]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 864 (by unfold codeLen; omega)]; rfl
theorem dec_865 : (image.code[865]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 865 (by unfold codeLen; omega)]; rfl
theorem dec_866 : (image.code[866]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 866 (by unfold codeLen; omega)]; rfl
theorem dec_867 : (image.code[867]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 867 (by unfold codeLen; omega)]; rfl
theorem dec_868 : (image.code[868]?).bind decodeInstruction = some (.base (.ADD .x5 .x24 .x5)) := by rw [root_getElem?_eq 868 (by unfold codeLen; omega)]; rfl
theorem dec_869 : (image.code[869]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 869 (by unfold codeLen; omega)]; rfl
theorem dec_870 : (image.code[870]?).bind decodeInstruction = some (.base (.ADD .x10 .x5 .x6)) := by rw [root_getElem?_eq 870 (by unfold codeLen; omega)]; rfl
theorem dec_871 : (image.code[871]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 871 (by unfold codeLen; omega)]; rfl
theorem dec_872 : (image.code[872]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 872 (by unfold codeLen; omega)]; rfl
theorem dec_873 : (image.code[873]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 873 (by unfold codeLen; omega)]; rfl
theorem dec_874 : (image.code[874]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (47 : BitVec 12))) := by rw [root_getElem?_eq 874 (by unfold codeLen; omega)]; rfl
theorem dec_875 : (image.code[875]?).bind decodeInstruction = some (.base (.JAL .x1 (2094048 : BitVec 21))) := by rw [root_getElem?_eq 875 (by unfold codeLen; omega)]; rfl
theorem dec_876 : (image.code[876]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 876 (by unfold codeLen; omega)]; rfl
theorem dec_877 : (image.code[877]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 877 (by unfold codeLen; omega)]; rfl
theorem dec_878 : (image.code[878]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 878 (by unfold codeLen; omega)]; rfl
theorem dec_879 : (image.code[879]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 879 (by unfold codeLen; omega)]; rfl
theorem dec_880 : (image.code[880]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (200 : BitVec 13))) := by rw [root_getElem?_eq 880 (by unfold codeLen; omega)]; rfl
theorem dec_881 : (image.code[881]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 881 (by unfold codeLen; omega)]; rfl
theorem dec_882 : (image.code[882]?).bind decodeInstruction = some (.base (.BEQ .x6 .x7 (60 : BitVec 13))) := by rw [root_getElem?_eq 882 (by unfold codeLen; omega)]; rfl
theorem dec_883 : (image.code[883]?).bind decodeInstruction = some (.base (.ADDI .x28 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 883 (by unfold codeLen; omega)]; rfl
theorem dec_884 : (image.code[884]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x28)) := by rw [root_getElem?_eq 884 (by unfold codeLen; omega)]; rfl
theorem dec_885 : (image.code[885]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 885 (by unfold codeLen; omega)]; rfl
theorem dec_886 : (image.code[886]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 886 (by unfold codeLen; omega)]; rfl
theorem dec_887 : (image.code[887]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 887 (by unfold codeLen; omega)]; rfl
theorem dec_888 : (image.code[888]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x11)) := by rw [root_getElem?_eq 888 (by unfold codeLen; omega)]; rfl
theorem dec_889 : (image.code[889]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x28)) := by rw [root_getElem?_eq 889 (by unfold codeLen; omega)]; rfl
theorem dec_890 : (image.code[890]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 890 (by unfold codeLen; omega)]; rfl
theorem dec_891 : (image.code[891]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 891 (by unfold codeLen; omega)]; rfl
theorem dec_892 : (image.code[892]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 892 (by unfold codeLen; omega)]; rfl
theorem dec_893 : (image.code[893]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 893 (by unfold codeLen; omega)]; rfl
theorem dec_894 : (image.code[894]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 894 (by unfold codeLen; omega)]; rfl
theorem dec_895 : (image.code[895]?).bind decodeInstruction = some (.base (.JAL .x1 (2096664 : BitVec 21))) := by rw [root_getElem?_eq 895 (by unfold codeLen; omega)]; rfl
theorem dec_896 : (image.code[896]?).bind decodeInstruction = some (.base (.JAL .x0 (32 : BitVec 21))) := by rw [root_getElem?_eq 896 (by unfold codeLen; omega)]; rfl
theorem dec_897 : (image.code[897]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 897 (by unfold codeLen; omega)]; rfl
theorem dec_898 : (image.code[898]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 898 (by unfold codeLen; omega)]; rfl
theorem dec_899 : (image.code[899]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 899 (by unfold codeLen; omega)]; rfl
theorem dec_900 : (image.code[900]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 900 (by unfold codeLen; omega)]; rfl
theorem dec_901 : (image.code[901]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 901 (by unfold codeLen; omega)]; rfl
theorem dec_902 : (image.code[902]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 902 (by unfold codeLen; omega)]; rfl
theorem dec_903 : (image.code[903]?).bind decodeInstruction = some (.base (.JAL .x1 (2093936 : BitVec 21))) := by rw [root_getElem?_eq 903 (by unfold codeLen; omega)]; rfl
theorem dec_904 : (image.code[904]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 904 (by unfold codeLen; omega)]; rfl
theorem dec_905 : (image.code[905]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 905 (by unfold codeLen; omega)]; rfl
theorem dec_906 : (image.code[906]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 906 (by unfold codeLen; omega)]; rfl
theorem dec_907 : (image.code[907]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 907 (by unfold codeLen; omega)]; rfl
theorem dec_908 : (image.code[908]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 908 (by unfold codeLen; omega)]; rfl
theorem dec_909 : (image.code[909]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 909 (by unfold codeLen; omega)]; rfl
theorem dec_910 : (image.code[910]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 910 (by unfold codeLen; omega)]; rfl
theorem dec_911 : (image.code[911]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 911 (by unfold codeLen; omega)]; rfl
theorem dec_912 : (image.code[912]?).bind decodeInstruction = some (.base (.ADD .x12 .x24 .x5)) := by rw [root_getElem?_eq 912 (by unfold codeLen; omega)]; rfl
theorem dec_913 : (image.code[913]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 913 (by unfold codeLen; omega)]; rfl
theorem dec_914 : (image.code[914]?).bind decodeInstruction = some (.base (.JAL .x1 (2094572 : BitVec 21))) := by rw [root_getElem?_eq 914 (by unfold codeLen; omega)]; rfl
theorem dec_915 : (image.code[915]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 915 (by unfold codeLen; omega)]; rfl
theorem dec_916 : (image.code[916]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 916 (by unfold codeLen; omega)]; rfl
theorem dec_917 : (image.code[917]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 917 (by unfold codeLen; omega)]; rfl
theorem dec_918 : (image.code[918]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 918 (by unfold codeLen; omega)]; rfl
theorem dec_919 : (image.code[919]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 919 (by unfold codeLen; omega)]; rfl
theorem dec_920 : (image.code[920]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 920 (by unfold codeLen; omega)]; rfl
theorem dec_921 : (image.code[921]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 921 (by unfold codeLen; omega)]; rfl
theorem dec_922 : (image.code[922]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 922 (by unfold codeLen; omega)]; rfl
theorem dec_923 : (image.code[923]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 923 (by unfold codeLen; omega)]; rfl
theorem dec_924 : (image.code[924]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 924 (by unfold codeLen; omega)]; rfl
theorem dec_925 : (image.code[925]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 925 (by unfold codeLen; omega)]; rfl
theorem dec_926 : (image.code[926]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 926 (by unfold codeLen; omega)]; rfl
theorem dec_927 : (image.code[927]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 927 (by unfold codeLen; omega)]; rfl
theorem dec_928 : (image.code[928]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 928 (by unfold codeLen; omega)]; rfl
theorem dec_929 : (image.code[929]?).bind decodeInstruction = some (.base (.JAL .x0 (2096948 : BitVec 21))) := by rw [root_getElem?_eq 929 (by unfold codeLen; omega)]; rfl
theorem dec_930 : (image.code[930]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 930 (by unfold codeLen; omega)]; rfl
theorem dec_931 : (image.code[931]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 931 (by unfold codeLen; omega)]; rfl
theorem dec_932 : (image.code[932]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (116 : BitVec 13))) := by rw [root_getElem?_eq 932 (by unfold codeLen; omega)]; rfl
theorem dec_933 : (image.code[933]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 933 (by unfold codeLen; omega)]; rfl
theorem dec_934 : (image.code[934]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 934 (by unfold codeLen; omega)]; rfl
theorem dec_935 : (image.code[935]?).bind decodeInstruction = some (.base (.JAL .x1 (2093776 : BitVec 21))) := by rw [root_getElem?_eq 935 (by unfold codeLen; omega)]; rfl
theorem dec_936 : (image.code[936]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 936 (by unfold codeLen; omega)]; rfl
theorem dec_937 : (image.code[937]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 937 (by unfold codeLen; omega)]; rfl
theorem dec_938 : (image.code[938]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x7)) := by rw [root_getElem?_eq 938 (by unfold codeLen; omega)]; rfl
theorem dec_939 : (image.code[939]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 939 (by unfold codeLen; omega)]; rfl
theorem dec_940 : (image.code[940]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 940 (by unfold codeLen; omega)]; rfl
theorem dec_941 : (image.code[941]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 941 (by unfold codeLen; omega)]; rfl
theorem dec_942 : (image.code[942]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 942 (by unfold codeLen; omega)]; rfl
theorem dec_943 : (image.code[943]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (133 : BitVec 12))) := by rw [root_getElem?_eq 943 (by unfold codeLen; omega)]; rfl
theorem dec_944 : (image.code[944]?).bind decodeInstruction = some (.base (.JAL .x1 (2096468 : BitVec 21))) := by rw [root_getElem?_eq 944 (by unfold codeLen; omega)]; rfl
theorem dec_945 : (image.code[945]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 945 (by unfold codeLen; omega)]; rfl
theorem dec_946 : (image.code[946]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 946 (by unfold codeLen; omega)]; rfl
theorem dec_947 : (image.code[947]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 947 (by unfold codeLen; omega)]; rfl
theorem dec_948 : (image.code[948]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 948 (by unfold codeLen; omega)]; rfl
theorem dec_949 : (image.code[949]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 949 (by unfold codeLen; omega)]; rfl
theorem dec_950 : (image.code[950]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 950 (by unfold codeLen; omega)]; rfl
theorem dec_951 : (image.code[951]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 951 (by unfold codeLen; omega)]; rfl
theorem dec_952 : (image.code[952]?).bind decodeInstruction = some (.base (.JAL .x1 (2095388 : BitVec 21))) := by rw [root_getElem?_eq 952 (by unfold codeLen; omega)]; rfl
theorem dec_953 : (image.code[953]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 953 (by unfold codeLen; omega)]; rfl
theorem dec_954 : (image.code[954]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 954 (by unfold codeLen; omega)]; rfl
theorem dec_955 : (image.code[955]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x5)) := by rw [root_getElem?_eq 955 (by unfold codeLen; omega)]; rfl
theorem dec_956 : (image.code[956]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 956 (by unfold codeLen; omega)]; rfl
theorem dec_957 : (image.code[957]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 957 (by unfold codeLen; omega)]; rfl
theorem dec_958 : (image.code[958]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 958 (by unfold codeLen; omega)]; rfl
theorem dec_959 : (image.code[959]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 959 (by unfold codeLen; omega)]; rfl
theorem dec_960 : (image.code[960]?).bind decodeInstruction = some (.base (.JAL .x1 (2093708 : BitVec 21))) := by rw [root_getElem?_eq 960 (by unfold codeLen; omega)]; rfl
theorem dec_961 : (image.code[961]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 961 (by unfold codeLen; omega)]; rfl
theorem dec_962 : (image.code[962]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 962 (by unfold codeLen; omega)]; rfl
theorem dec_963 : (image.code[963]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 963 (by unfold codeLen; omega)]; rfl
theorem dec_964 : (image.code[964]?).bind decodeInstruction = some (.base (.JAL .x0 (2096708 : BitVec 21))) := by rw [root_getElem?_eq 964 (by unfold codeLen; omega)]; rfl
theorem dec_965 : (image.code[965]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (8 : BitVec 12))) := by rw [root_getElem?_eq 965 (by unfold codeLen; omega)]; rfl
theorem dec_966 : (image.code[966]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 966 (by unfold codeLen; omega)]; rfl
theorem dec_967 : (image.code[967]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 967 (by unfold codeLen; omega)]; rfl
theorem dec_968 : (image.code[968]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 968 (by unfold codeLen; omega)]; rfl
theorem dec_969 : (image.code[969]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 969 (by unfold codeLen; omega)]; rfl
theorem dec_970 : (image.code[970]?).bind decodeInstruction = some (.base (.JAL .x1 (2096440 : BitVec 21))) := by rw [root_getElem?_eq 970 (by unfold codeLen; omega)]; rfl
theorem dec_971 : (image.code[971]?).bind decodeInstruction = some (.base (.ADDI .x10 .x23 (0 : BitVec 12))) := by rw [root_getElem?_eq 971 (by unfold codeLen; omega)]; rfl
theorem dec_972 : (image.code[972]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 972 (by unfold codeLen; omega)]; rfl
theorem dec_973 : (image.code[973]?).bind decodeInstruction = some (.base (.JAL .x1 (2093624 : BitVec 21))) := by rw [root_getElem?_eq 973 (by unfold codeLen; omega)]; rfl
theorem dec_974 : (image.code[974]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 974 (by unfold codeLen; omega)]; rfl
theorem dec_975 : (image.code[975]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 975 (by unfold codeLen; omega)]; rfl
theorem dec_976 : (image.code[976]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 976 (by unfold codeLen; omega)]; rfl
theorem dec_977 : (image.code[977]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 977 (by unfold codeLen; omega)]; rfl
theorem dec_978 : (image.code[978]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 978 (by unfold codeLen; omega)]; rfl
theorem dec_979 : (image.code[979]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (47 : BitVec 12))) := by rw [root_getElem?_eq 979 (by unfold codeLen; omega)]; rfl
theorem dec_980 : (image.code[980]?).bind decodeInstruction = some (.base (.JAL .x1 (2093628 : BitVec 21))) := by rw [root_getElem?_eq 980 (by unfold codeLen; omega)]; rfl
theorem dec_981 : (image.code[981]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 981 (by unfold codeLen; omega)]; rfl
theorem dec_982 : (image.code[982]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 982 (by unfold codeLen; omega)]; rfl
theorem dec_983 : (image.code[983]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 983 (by unfold codeLen; omega)]; rfl
theorem dec_984 : (image.code[984]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (1340 : BitVec 13))) := by rw [root_getElem?_eq 984 (by unfold codeLen; omega)]; rfl
theorem dec_985 : (image.code[985]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 985 (by unfold codeLen; omega)]; rfl
theorem dec_986 : (image.code[986]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 986 (by unfold codeLen; omega)]; rfl
theorem dec_987 : (image.code[987]?).bind decodeInstruction = some (.base (.JAL .x1 (2096604 : BitVec 21))) := by rw [root_getElem?_eq 987 (by unfold codeLen; omega)]; rfl
theorem dec_988 : (image.code[988]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 988 (by unfold codeLen; omega)]; rfl
theorem dec_989 : (image.code[989]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 989 (by unfold codeLen; omega)]; rfl
theorem dec_990 : (image.code[990]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 990 (by unfold codeLen; omega)]; rfl
theorem dec_991 : (image.code[991]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (68 : BitVec 13))) := by rw [root_getElem?_eq 991 (by unfold codeLen; omega)]; rfl
theorem dec_992 : (image.code[992]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (248 : BitVec 12))) := by rw [root_getElem?_eq 992 (by unfold codeLen; omega)]; rfl
theorem dec_993 : (image.code[993]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 993 (by unfold codeLen; omega)]; rfl
theorem dec_994 : (image.code[994]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 994 (by unfold codeLen; omega)]; rfl
theorem dec_995 : (image.code[995]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 995 (by unfold codeLen; omega)]; rfl
theorem dec_996 : (image.code[996]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x27)) := by rw [root_getElem?_eq 996 (by unfold codeLen; omega)]; rfl
theorem dec_997 : (image.code[997]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 997 (by unfold codeLen; omega)]; rfl
theorem dec_998 : (image.code[998]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 998 (by unfold codeLen; omega)]; rfl
theorem dec_999 : (image.code[999]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
end Submission_Fetch1
