import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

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
