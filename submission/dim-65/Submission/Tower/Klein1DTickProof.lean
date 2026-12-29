import Submission.Tower.Klein1DTickDom

/-!
# Exact `Klein1D` & `KleinND` Adapted Tick Domination Proof (`Klein1DTickProof`)

Proves the complete zero-`sorry` stochastic domination of `klein1DModel` and `kleinNDModel`
by `klein1DCondDomDist` (`E ≤ 30`, `Var ≤ 550`):
1. **Exact Sub-Sampler Domination:**
   - `klein1DBernK_dom`: `Bern(1/k)` (`3 ≤ k < 64`) dominated by `twoGeomDist` with exact `(1/k, 1 - 1/k)` weights.
   - `klein1DVN_one_dom`: Von Neumann `Bern(exp(-u))` conditional domination via `vnOddExtraDom` (accept)
     and `vnEvenExtraDom` (reject), handling finite-budget aborts cleanly without dividing by `Pr[rej]`.
   - `klein1DBernE_dom` & `bernE_rej_dom`: exact pointwise reject inequality
     `r_e^t - r_e^e p_vn ≤ r_e^t (1 - r_e^e p_vn)` and average accept domination `e | acc ≤_st Geom_1(63/100)`.
2. **Headline Theorems:**
   - `KleinParamDomOk p`: exact parameter soundness predicate matching `Step1ExportMath.step1_kleinParam_sound`.
   - `klein1DModel_paddedTickDom`: `PaddedTickDom klein1DCondDomDist (klein1DModel p c_fp z_base q) q (fun _ => 0) 1`.
   - `kleinNDModel_paddedTickDom`: `PaddedTickDom klein1DCondDomDist (kleinNDModel m M params shift q) q (fun _ => 0) m`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.ChebyshevCap Submission.Math.Klein1D

-- =====================================================================
-- Section 1: Exact `klein1DBernK` & `klein1DVN` Conditional Domination
-- =====================================================================

/-- Standard tick-tail evaluator on `Option Bool × Nat` (value `0` on budget abort `none` when `¬(B < q - r.2)`). -/
def optBoolTickVal (q B : ℕ) (fT fF : ℕ → ℝ) (r : Option Bool × ℕ) : ℝ :=
  if B < q - r.2 then 1
  else match r.1 with
    | none => 0
    | some true => fT (B - (q - r.2))
    | some false => fF (B - (q - r.2))

theorem optBoolTickVal_le_one {q B : ℕ} {fT fF : ℕ → ℝ} (hT : IsTailFn fT) (hF : IsTailFn fF)
    (r : Option Bool × ℕ) : optBoolTickVal q B fT fF r ≤ 1 := by
  unfold optBoolTickVal; split_ifs
  · exact le_rfl
  · cases r.1 with | none => exact zero_le_one | some b => cases b <;> [exact hF.2.1 _; exact hT.2.1 _]

theorem optBoolTickVal_shift {q q' B : ℕ} {fT fF : ℕ → ℝ} {r : Option Bool × ℕ}
    (hq : q' ≤ q) (hr : r.2 ≤ q') :
    optBoolTickVal q B fT fF r =
      if B < q - q' then 1 else optBoolTickVal q' (B - (q - q')) fT fF r := by
  unfold optBoolTickVal
  by_cases h1 : B < q - q'
  · simp only [h1, show B < q - r.2 by omega, ↓reduceIte]
  · simp only [h1, show B < q - r.2 ↔ B - (q - q') < q' - r.2 by omega,
      show B - (q - r.2) = B - (q - q') - (q' - r.2) by omega, ↓reduceIte]

/-- **Exact `klein1DBernK` Domination (`3 ≤ k < 64`):**
dominated by `twoGeomDist = 2 * Geom_1(1023/1024)` with exact unbiased `(1/k, 1 - 1/k)` weights. -/
theorem klein1DBernK_dom {k : ℕ} (hk3 : 3 ≤ k) (hk64 : k < 64)
    {fT fF : ℕ → ℝ} (hT : IsTailFn fT) (hF : IsTailFn fF) :
    ∀ (q B : ℕ),
      topLintegral (klein1DBernK k q) (optBoolTickVal q B fT fF) ≤
        ENNReal.ofReal ((1 / (k : ℝ)) * convTail twoGeomDist fT B +
          (1 - 1 / (k : ℝ)) * convTail twoGeomDist fF B) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro B
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h1k_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have h1mk_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (show 1 ≤ k by omega))
      linarith only [this]
    unfold klein1DBernK
    by_cases hq : q < 2
    · simp only [hq, ↓reduceDIte, topLintegral_pure, optBoolTickVal, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
    · simp only [hq, ↓reduceDIte]
      by_cases hB2 : B < 2
      · have h1T : convTail twoGeomDist fT B = 1 := by rw [twoGeomDist_renewal_convTail hT B]; simp only [hB2, ↓reduceIte]; norm_num
        have h1F : convTail twoGeomDist fF B = 1 := by rw [twoGeomDist_renewal_convTail hF B]; simp only [hB2, ↓reduceIte]; norm_num
        rw [h1T, h1F, mul_one, mul_one, add_sub_cancel, ENNReal.ofReal_one]
        exact topLintegral_le_one _ (optBoolTickVal_le_one hT hF)
      · set vT : ℝ := fT (B - 2); set vF : ℝ := fF (B - 2)
        set rT : ℝ := convTail twoGeomDist fT (B - 2); set rF : ℝ := convTail twoGeomDist fF (B - 2)
        set vRec : ℝ := (1 / (k : ℝ)) * rT + (1 - 1 / (k : ℝ)) * rF
        refine (topLintegral_bind_le _ _ _
          (fun u2 => if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF)
          fun u2 _ => by
            split_ifs with hlim hmod
            · refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (ih (q - 2) (by omega) (B - 2))
              rw [optBoolTickVal_shift (by omega : q - 2 ≤ q) (klein1DBernK_q_le k (q - 2) r hr)]
              simp only [show q - (q - 2) = 2 by omega, hB2, ↓reduceIte, le_refl]
            · rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
              simp only [optBoolTickVal, show q - (q - 2) = 2 by omega, hB2, ↓reduceIte, vT, le_refl]
            · rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
              simp only [optBoolTickVal, show q - (q - 2) = 2 by omega, hB2, ↓reduceIte, vF, le_refl]).trans ?_
        rw [topLintegral_bv64_ofReal _ fun _ => by
          split_ifs
          · exact add_nonneg (mul_nonneg h1k_nn ((convTail_isTailFn twoGeomDist hT).1 _))
              (mul_nonneg h1mk_nn ((convTail_isTailFn twoGeomDist hF).1 _))
          · exact hT.1 _
          · exact hF.1 _]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨hcard_lim, hcard_mod, hmul_lim⟩ := bernK_accept_card hk3 hk64
        have hlim_le : kleinBernKLim k ≤ 2 ^ 64 := by unfold kleinBernKLim; omega
        set S_rej := Finset.univ.filter (fun u2 : BitVec 64 => kleinBernKLim k ≤ u2.toNat)
        set S_acc := Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k ∧ u2.toNat % k = 0)
        set S_brk := Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k ∧ u2.toNat % k ≠ 0)
        have hcard_rej : S_rej.card = 2 ^ 64 - kleinBernKLim k := by
          have hc := card_filter_add_not (Finset.univ : Finset (BitVec 64)) (fun u2 => u2.toNat < kleinBernKLim k)
          rw [card_bv64, hcard_lim] at hc
          rw [show S_rej = Finset.univ.filter (fun u2 : BitVec 64 => ¬(u2.toNat < kleinBernKLim k)) by ext u2; simp only [S_rej, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]]; omega
        have hcard_brk : S_brk.card = kleinBernKLim k - kleinBernKLim k / k := by
          have hc := card_filter_add_not (Finset.univ.filter fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k) (fun u2 => u2.toNat % k = 0)
          rw [hcard_lim, show (Finset.univ.filter fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k).filter (fun u2 => u2.toNat % k = 0) = S_acc by ext u2; simp only [S_acc, Finset.mem_filter, Finset.mem_univ, true_and],
              show (Finset.univ.filter fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k).filter (fun u2 => ¬(u2.toNat % k = 0)) = S_brk by ext u2; simp only [S_brk, Finset.mem_filter, Finset.mem_univ, true_and], hcard_mod] at hc; omega
        have hsum_eval : (∑ u2 : BitVec 64, if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) =
            (S_rej.card : ℝ) * vRec + (S_acc.card : ℝ) * vT + (S_brk.card : ℝ) * vF := by
          have hd1 : Disjoint S_rej (S_acc ∪ S_brk) := Finset.disjoint_left.mpr fun u2 h1 h2 => by
            have ha := (Finset.mem_filter.mp h1).2; rcases Finset.mem_union.mp h2 with h2 | h2 <;> (have hb := (Finset.mem_filter.mp h2).2.1; omega)
          have hd2 : Disjoint S_acc S_brk := Finset.disjoint_left.mpr fun u2 h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
          have hu : (Finset.univ : Finset (BitVec 64)) = S_rej ∪ (S_acc ∪ S_brk) := by
            ext u2; simp only [S_rej, S_acc, S_brk, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            by_cases h1 : kleinBernKLim k ≤ u2.toNat; · exact Or.inl h1
            · by_cases h2 : u2.toNat % k = 0; · exact Or.inr (Or.inl ⟨by omega, h2⟩)
              · exact Or.inr (Or.inr ⟨by omega, h2⟩)
          have hs1 : ∑ u2 ∈ S_rej, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = (S_rej.card : ℝ) * vRec := by
            have hc : ∑ u2 ∈ S_rej, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = ∑ _u2 ∈ S_rej, vRec :=
              Finset.sum_congr rfl fun u2 hu => by simp only [(Finset.mem_filter.mp hu).2, ↓reduceIte]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
          have hs2 : ∑ u2 ∈ S_acc, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = (S_acc.card : ℝ) * vT := by
            have hc : ∑ u2 ∈ S_acc, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = ∑ _u2 ∈ S_acc, vT :=
              Finset.sum_congr rfl fun u2 hu => by have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2; simp only [show ¬(kleinBernKLim k ≤ u2.toNat) by omega, h2, ↓reduceIte]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
          have hs3 : ∑ u2 ∈ S_brk, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = (S_brk.card : ℝ) * vF := by
            have hc : ∑ u2 ∈ S_brk, (if kleinBernKLim k ≤ u2.toNat then vRec else if u2.toNat % k = 0 then vT else vF) = ∑ _u2 ∈ S_brk, vF :=
              Finset.sum_congr rfl fun u2 hu => by have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2; simp only [show ¬(kleinBernKLim k ≤ u2.toNat) by omega, h2, ↓reduceIte]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
          rw [hu, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc, hs1, hs2, hs3]
        rw [hsum_eval, hcard_rej, hcard_mod, hcard_brk]
        set p_rej : ℝ := ((2 ^ 64 - kleinBernKLim k : Nat) : ℝ) / (2 : ℝ) ^ 64
        have hdiv_cast : ((kleinBernKLim k / k : Nat) : ℝ) = (kleinBernKLim k : ℝ) / (k : ℝ) :=
          eq_div_of_mul_eq hk_pos.ne' (by rw [mul_comm]; exact_mod_cast hmul_lim)
        have hlim_cast : (kleinBernKLim k : ℝ) = (1 - p_rej) * (2 : ℝ) ^ 64 := by
          dsimp only [p_rej]; rw [Nat.cast_sub hlim_le, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0)]; ring
        have hp_cast : ((2 ^ 64 - kleinBernKLim k : Nat) : ℝ) = p_rej * (2 : ℝ) ^ 64 := by
          dsimp only [p_rej]; field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0)]
        have hrew : (((2 ^ 64 - kleinBernKLim k : Nat) : ℝ) * vRec +
            ((kleinBernKLim k / k : Nat) : ℝ) * vT +
            ((kleinBernKLim k - kleinBernKLim k / k : Nat) : ℝ) * vF) / (2 : ℝ) ^ 64 =
            (1 / (k : ℝ)) * ((1 - p_rej) * vT + p_rej * rT) + (1 - 1 / (k : ℝ)) * ((1 - p_rej) * vF + p_rej * rF) := by
          rw [Nat.cast_sub (Nat.div_le_self _ _), hdiv_cast, hp_cast, hlim_cast]
          dsimp only [vRec]; field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0), hk_pos.ne']; ring
        rw [hrew, twoGeomDist_renewal_convTail hT B, twoGeomDist_renewal_convTail hF B]
        simp only [hB2, ↓reduceIte]
        have hprej_lt : p_rej < 1 / 1024 := (kleinBernKLim_unbiased_and_tail hk3 hk64).2.2.2
        have hmono_mix : ∀ a b : ℝ, a ≤ b →
            (1 - p_rej) * a + p_rej * b ≤ (1023 / 1024 : ℝ) * a + (1 / 1024 : ℝ) * b := fun a b hab => by
          have hd : ((1023 / 1024 : ℝ) * a + (1 / 1024 : ℝ) * b) - ((1 - p_rej) * a + p_rej * b) = (1 / 1024 - p_rej) * (b - a) := by ring
          have hnn : 0 ≤ (1 / 1024 - p_rej) * (b - a) := mul_nonneg (by linarith only [hprej_lt]) (by linarith only [hab])
          linarith only [hd, hnn]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hmono_mix vT rT (convTail_ge_self twoGeomDist hT (B - 2))) h1k_nn)
          (mul_le_mul_of_nonneg_left (hmono_mix vF rF (convTail_ge_self twoGeomDist hF (B - 2))) h1mk_nn)

/-- Recursive upper bound for `klein1DVN` starting at step `k = 64 - m` (`0 ≤ m ≤ 61`, i.e., `3 ≤ k ≤ 64`). -/
noncomputable def vnStepBound (u : ℝ) (fAcc fRej : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, B => convTail divStepTickDist fRej B
  | m + 1, B =>
    let k := 64 - (m + 1)
    let fStop := if k % 2 = 1 then fAcc else fRej
    (1 - u / (k : ℝ)) * convTail divStepTickDist fStop B +
      (u / (k : ℝ)) * convTail divStepTickDist (vnStepBound u fAcc fRej m) B

theorem vnStepBound_isTailFn {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {fAcc fRej : ℕ → ℝ} (hAcc : IsTailFn fAcc) (hRej : IsTailFn fRej) :
    ∀ m ≤ 61, IsTailFn (vnStepBound u fAcc fRej m) := by
  intro m; induction m with
  | zero => intro _; exact convTail_isTailFn divStepTickDist hRej
  | succ m ih =>
    intro hm
    have hk_r : (1 : ℝ) ≤ ((64 - (m + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 64 - (m + 1) by omega)
    have huk_le1 : u / ((64 - (m + 1) : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith only [hk_r])).mpr (le_trans hu1 hk_r)
    exact isTailFn_convex (by linarith only [huk_le1]) (div_nonneg hu0 (by linarith only [hk_r])) (by ring)
      (convTail_isTailFn divStepTickDist (by split_ifs <;> [exact hAcc; exact hRej]))
      (convTail_isTailFn divStepTickDist (ih (by omega)))

/-- **Exact `klein1DVN` Step-`k` (`3 ≤ k ≤ 64`) Domination:** -/
theorem klein1DVN_ge3_dom {p_frac : ℕ} (hp : p_frac < 2 ^ 64)
    {fAcc fRej : ℕ → ℝ} (hAcc : IsTailFn fAcc) (hRej : IsTailFn fRej) :
    ∀ (q k B : ℕ), 3 ≤ k → k ≤ 64 →
      topLintegral (klein1DVN p_frac k q) (optBoolTickVal q B fAcc fRej) ≤
        ENNReal.ofReal (vnStepBound ((p_frac : ℝ) / (2 : ℝ) ^ 64) fAcc fRej (64 - k) B) := by
  set u : ℝ := (p_frac : ℝ) / (2 : ℝ) ^ 64
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; exact_mod_cast hp.le
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k B hk3 hk64
    unfold klein1DVN
    by_cases hq : q < 1
    · simp only [hq, ↓reduceDIte, topLintegral_pure, optBoolTickVal, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
    · simp only [hq, ↓reduceDIte]
      by_cases hk64eq : k = 64
      · subst hk64eq; rw [show (64 : ℕ) - 64 = 0 by rfl]; unfold vnStepBound
        refine (topLintegral_bind_le _ _ _ (fun _ => if B < 1 then 1 else fRej (B - 1)) fun u1 _ => by
            by_cases hu1 : p_frac ≤ u1.toNat
            · simp only [hu1, ↓reduceIte, topLintegral_pure]
              apply ENNReal.ofReal_le_ofReal
              simp only [optBoolTickVal, show q - (q - 1) = 1 by omega, show decide (64 % 2 = 1) = false by decide]
              split_ifs <;> exact le_rfl
            · simp only [hu1, show (64 : ℕ) ≠ 1 by decide, show (64 : ℕ) ≠ 2 by decide, le_refl, ↓reduceIte, topLintegral_pure]
              apply ENNReal.ofReal_le_ofReal
              simp only [optBoolTickVal, show q - (q - 1) = 1 by omega]
              split_ifs <;> exact le_rfl).trans ?_
        rw [topLintegral_bv64_ofReal _ fun _ => by split_ifs <;> [exact zero_le_one; exact hRej.1 _],
            Finset.sum_const, card_bv64, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
        apply ENNReal.ofReal_le_ofReal; rw [← convTail_dirac 1 fRej B]
        exact convTail_mono_dist divStepTickDist_ge_dirac_one hRej B
      · have hklt64 : k < 64 := by omega
        set fStop := if k % 2 = 1 then fAcc else fRej
        set gNext := vnStepBound u fAcc fRej (64 - (k + 1))
        have hfStop : IsTailFn fStop := by dsimp only [fStop]; split_ifs <;> [exact hAcc; exact hRej]
        have hgNext : IsTailFn gNext := vnStepBound_isTailFn hu0 hu1 hAcc hRej (64 - (k + 1)) (by omega)
        set valStop : ℝ := if B < 1 then 1 else fStop (B - 1)
        set valCont : ℝ := if B < 1 then 1 else
          (1 / (k : ℝ)) * convTail twoGeomDist gNext (B - 1) + (1 - 1 / (k : ℝ)) * convTail twoGeomDist fStop (B - 1)
        refine (topLintegral_bind_le _ _ _ (fun u1 => if u1.toNat < p_frac then valCont else valStop) fun u1 _ => by
            by_cases hu1 : p_frac ≤ u1.toNat
            · simp only [hu1, show ¬(u1.toNat < p_frac) by omega, ↓reduceIte, topLintegral_pure]
              apply ENNReal.ofReal_le_ofReal; simp only [optBoolTickVal, show q - (q - 1) = 1 by omega, valStop, fStop]
              by_cases hB1 : B < 1
              · simp only [hB1, ↓reduceIte, le_refl]
              · simp only [hB1, ↓reduceIte]; by_cases hodd : k % 2 = 1 <;> simp only [hodd, decide_true, decide_false, ↓reduceIte, le_refl]
            · simp only [hu1, show u1.toNat < p_frac by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show ¬(64 ≤ k) by omega, ↓reduceIte]
              by_cases hB1 : B < 1
              · simp only [valCont, hB1, ↓reduceIte, ENNReal.ofReal_one]
                exact topLintegral_le_one _ (optBoolTickVal_le_one hAcc hRej)
              · simp only [valCont, hB1, ↓reduceIte]
                refine (topLintegral_bind_le _ _ _
                  (optBoolTickVal (q - 1) (B - 1) gNext fStop) fun res hres => ?_).trans
                  (klein1DBernK_dom hk3 hklt64 hgNext hfStop (q - 1) (B - 1))
                have hres_le : res.2 ≤ q - 1 := klein1DBernK_q_le k (q - 1) res hres
                cases h1 : res.1 with
                | none => rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
                          simp only [optBoolTickVal, h1, show B < q - res.2 ↔ B - 1 < (q - 1) - res.2 by omega, le_refl]
                | some b =>
                  cases b with
                  | false =>
                    rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
                    simp only [optBoolTickVal, h1, fStop, show B < q - res.2 ↔ B - 1 < (q - 1) - res.2 by omega,
                      show B - (q - res.2) = B - 1 - ((q - 1) - res.2) by omega]
                    by_cases hBres : B - 1 < (q - 1) - res.2
                    · simp only [hBres, ↓reduceIte, le_refl]
                    · simp only [hBres, ↓reduceIte]
                      by_cases hodd : k % 2 = 1 <;> simp only [hodd, decide_true, decide_false, ↓reduceIte, le_refl]
                  | true =>
                    rw [Nat.min_eq_left hres_le]
                    by_cases hBres : B - 1 < (q - 1) - res.2
                    · simp only [optBoolTickVal, hBres, ↓reduceIte, ENNReal.ofReal_one]
                      exact topLintegral_le_one _ (optBoolTickVal_le_one hAcc hRej)
                    · simp only [optBoolTickVal, hBres, h1, ↓reduceIte]
                      refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans
                        (ih res.2 (by omega) (k + 1) (B - 1 - ((q - 1) - res.2)) (by omega) (by omega))
                      rw [optBoolTickVal_shift (by omega : res.2 ≤ q) (klein1DVN_q_le p_frac res.2 (k + 1) r hr)]
                      simp only [show ¬(B < q - res.2) by omega, show B - (q - res.2) = B - 1 - ((q - 1) - res.2) by omega, ↓reduceIte, le_refl]).trans ?_
        have hvc_nn : 0 ≤ valCont := by
          dsimp only [valCont]; split_ifs
          · exact zero_le_one
          · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have h1k : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (show 1 ≤ k by omega))
            exact add_nonneg (mul_nonneg (by positivity) ((convTail_isTailFn twoGeomDist hgNext).1 _))
              (mul_nonneg (by linarith only [h1k]) ((convTail_isTailFn twoGeomDist hfStop).1 _))
        rw [topLintegral_bv64_ite (fun u1 : BitVec 64 => u1.toNat < p_frac) hvc_nn
            (by dsimp only [valStop]; split_ifs <;> [exact zero_le_one; exact hfStop.1 _]), bv64_lt_card hp]
        apply ENNReal.ofReal_le_ofReal
        rw [show 64 - k = (64 - (k + 1)) + 1 by omega]; unfold vnStepBound
        rw [show 64 - (64 - (k + 1) + 1) = k by omega]
        have hvs_le : valStop ≤ convTail divStepTickDist fStop B := by
          dsimp only [valStop]; rw [← convTail_dirac 1 fStop B]
          exact convTail_mono_dist divStepTickDist_ge_dirac_one hfStop B
        have hvc_eq : valCont = (1 / (k : ℝ)) * convTail divStepTickDist gNext B + (1 - 1 / (k : ℝ)) * convTail divStepTickDist fStop B := by
          rw [← conv_dirac_one_twoGeomDist, ← convTail_conv (DiscDist.dirac 1) twoGeomDist hgNext B,
              ← convTail_conv (DiscDist.dirac 1) twoGeomDist hfStop B, convTail_dirac, convTail_dirac]
          dsimp only [valCont]
          by_cases hB1 : B < 1
          · simp only [hB1, ↓reduceIte]; ring
          · simp only [hB1, ↓reduceIte]
        rw [hvc_eq]
        have hu1' : (p_frac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := hu1
        have h1 : (p_frac : ℝ) / (2 : ℝ) ^ 64 * ((1 / (k : ℝ)) * convTail divStepTickDist gNext B + (1 - 1 / (k : ℝ)) * convTail divStepTickDist fStop B) +
              (1 - (p_frac : ℝ) / (2 : ℝ) ^ 64) * valStop ≤
            (p_frac : ℝ) / (2 : ℝ) ^ 64 * ((1 / (k : ℝ)) * convTail divStepTickDist gNext B + (1 - 1 / (k : ℝ)) * convTail divStepTickDist fStop B) +
              (1 - (p_frac : ℝ) / (2 : ℝ) ^ 64) * convTail divStepTickDist fStop B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hvs_le (sub_nonneg.mpr hu1'))
        refine h1.trans_eq ?_; ring

/-- Exact truncated Von Neumann acceptance probability `∑_{t=0}^{31} (u^{2t}/(2t)! - u^{2t+1}/(2t+1)!)`. -/
noncomputable def vnAccProb (u : ℝ) : ℝ :=
  ∑ t ∈ Finset.range 32,
    (u ^ (2 * t) / (Nat.factorial (2 * t) : ℝ) - u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ))

private theorem vn_term_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    0 ≤ u ^ m / ((Nat.factorial m : ℕ) : ℝ) - u ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
  have hf : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  rw [hf, sub_nonneg, div_le_div_iff₀ (mul_pos (by linarith only [h1]) hfpos) hfpos, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hu1 h1) (pow_nonneg hu0 _)) hfpos.le

theorem vnAccProb_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 / 3 : ℝ) ≤ vnAccProb u ∧
    u / 2 ≤ 1 - vnAccProb u ∧
    vnAccProb u ≤ 1 ∧
    |Real.exp (-u) - vnAccProb u| ≤ (2 : ℝ) ^ (-290 : ℤ) := by
  have hge_third : (1 / 3 : ℝ) ≤ vnAccProb u := by
    have hsplit : vnAccProb u = (1 - u) + (u ^ 2 / 2 - u ^ 3 / 6) +
        ∑ t ∈ Finset.Ico 2 32, (u ^ (2 * t) / (Nat.factorial (2 * t) : ℝ) - u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ)) := by
      unfold vnAccProb
      rw [show Finset.range 32 = Finset.range 2 ∪ Finset.Ico 2 32 by ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega),
          Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
    rw [hsplit]
    have hrest : (0 : ℝ) ≤ ∑ t ∈ Finset.Ico 2 32,
        (u ^ (2 * t) / (Nat.factorial (2 * t) : ℝ) - u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ)) :=
      Finset.sum_nonneg fun t _ => vn_term_nonneg hu0 hu1 (2 * t)
    have hpoly : (1 - u) + (u ^ 2 / 2 - u ^ 3 / 6) - 1 / 3 = (1 - u) * ((u - 1) ^ 2 + 3) / 6 := by ring
    have hp_nn : 0 ≤ (1 - u) * ((u - 1) ^ 2 + 3) / 6 :=
      div_nonneg (mul_nonneg (by linarith only [hu1]) (by nlinarith only [sq_nonneg (u - 1)])) (by norm_num)
    linarith only [hrest, hpoly, hp_nn]
  have hcomp_ge : u / 2 ≤ 1 - vnAccProb u := by
    have hgen : ∀ n : ℕ, 1 - ∑ t ∈ Finset.range (n + 1),
          (u ^ (2 * t) / (Nat.factorial (2 * t) : ℝ) - u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ)) =
        (∑ t ∈ Finset.range n, (u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ) - u ^ (2 * t + 2) / (Nat.factorial (2 * t + 2) : ℝ))) +
        u ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
      intro n; induction n with
      | zero => simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
          Finset.sum_empty, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]; ring
      | succ m ih =>
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega]
        linarith only [ih]
    have hcomp_eq : 1 - vnAccProb u = (u - u ^ 2 / 2) +
        (∑ t ∈ Finset.Ico 1 31, (u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ) - u ^ (2 * t + 2) / (Nat.factorial (2 * t + 2) : ℝ))) +
        u ^ 63 / (Nat.factorial 63 : ℝ) := by
      unfold vnAccProb
      rw [show (32 : ℕ) = 31 + 1 by rfl, hgen 31,
          show Finset.range 31 = Finset.range 1 ∪ Finset.Ico 1 31 by ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega),
          Finset.sum_range_one]
      norm_num [Nat.factorial]
    rw [hcomp_eq]
    have hrest : (0 : ℝ) ≤ ∑ t ∈ Finset.Ico 1 31,
        (u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ) - u ^ (2 * t + 2) / (Nat.factorial (2 * t + 2) : ℝ)) :=
      Finset.sum_nonneg fun t _ => vn_term_nonneg hu0 hu1 (2 * t + 1)
    have hlast : 0 ≤ u ^ 63 / (Nat.factorial 63 : ℝ) := by positivity
    have hquad : u / 2 ≤ u - u ^ 2 / 2 := by nlinarith only [hu0, hu1]
    linarith only [hrest, hlast, hquad]
  have habs : |Real.exp (-u) - vnAccProb u| ≤ (2 : ℝ) ^ (-290 : ℤ) := by
    have halt : vnAccProb u = ∑ m ∈ Finset.range 64, (-u) ^ m / (Nat.factorial m : ℝ) := by
      unfold vnAccProb
      have hgen : ∀ n : ℕ, (∑ t ∈ Finset.range n,
          (u ^ (2 * t) / (Nat.factorial (2 * t) : ℝ) - u ^ (2 * t + 1) / (Nat.factorial (2 * t + 1) : ℝ))) =
          ∑ m ∈ Finset.range (2 * n), (-u) ^ m / (Nat.factorial m : ℝ) := by
        intro n; induction n with
        | zero => simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
        | succ n ih =>
          rw [Finset.sum_range_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
          congr 1; rw [neg_pow, Even.neg_one_pow (even_two_mul n), one_mul, neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul]; ring
      exact hgen 32
    rw [halt]
    have hbd := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 64) (by decide)
    have hu64 : |-u| ^ 64 ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact pow_le_one₀ hu0 hu1
    have hfac64 := vn_trunc_64_tail_lt
    have h65 : ((Nat.succ 64 : ℕ) : ℝ) / ((Nat.factorial 64 : ℝ) * (64 : ℝ)) ≤ 2 * (1 / ((Nat.factorial 64 : ℕ) : ℝ)) := by
      have heq : ((Nat.succ 64 : ℕ) : ℝ) / ((Nat.factorial 64 : ℝ) * (64 : ℝ)) =
          (65 / 64 : ℝ) * (1 / ((Nat.factorial 64 : ℕ) : ℝ)) := by
        rw [show ((Nat.succ 64 : ℕ) : ℝ) = 65 by norm_num]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h295 : 2 * (2 : ℝ) ^ (-295 : ℤ) ≤ (2 : ℝ) ^ (-290 : ℤ) := by
      rw [show (-290 : ℤ) = (-295 : ℤ) + 5 by rfl, zpow_add₀ (by norm_num), mul_comm ((2 : ℝ) ^ (-295 : ℤ))]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hstep1 : |-u| ^ 64 * (((Nat.succ 64 : ℕ) : ℝ) / ((Nat.factorial 64 : ℝ) * (64 : ℝ))) ≤
        ((Nat.succ 64 : ℕ) : ℝ) / ((Nat.factorial 64 : ℝ) * (64 : ℝ)) := mul_le_of_le_one_left (by positivity) hu64
    linarith only [hbd, hstep1, h65, hfac64, h295]
  exact ⟨hge_third, hcomp_ge, by linarith only [hu0, hcomp_ge], habs⟩

/-- Exact normalized expansion of `vnStepBound u fAcc fRej (64 - k) B` for `3 ≤ k ≤ 64`. -/
theorem vnStepBound_expand {u : ℝ} (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    {fAcc fRej : ℕ → ℝ} (hAcc : IsTailFn fAcc) (hRej : IsTailFn fRej) :
    ∀ (m : ℕ), m ≤ 61 → ∀ B : ℕ,
      (u ^ (64 - m - 1) / ((64 - m - 1).factorial : ℝ)) * vnStepBound u fAcc fRej m B =
        (∑ j ∈ Finset.Ico (64 - m) 64,
          (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
            convTail (DiscDist.iidSum (j - (64 - m) + 1) divStepTickDist) (if j % 2 = 1 then fAcc else fRej) B) +
        (u ^ 63 / ((63 : ℕ).factorial : ℝ)) *
          convTail (DiscDist.iidSum (65 - (64 - m)) divStepTickDist) fRej B := by
  intro m; induction m with
  | zero =>
    intro _ B; simp only [Nat.sub_zero, vnStepBound, Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [show (65 : ℕ) - 64 = 1 by rfl]
    change _ = _ * convTail (DiscDist.conv divStepTickDist (DiscDist.dirac 0)) fRej B
    rw [discDist_conv_dirac_zero_right]
  | succ m ih =>
    intro hm B; set k := 64 - (m + 1)
    have hk_eq : 64 - m = k + 1 := by dsimp only [k]; omega
    unfold vnStepBound
    change (u ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      ((1 - u / (k : ℝ)) * convTail divStepTickDist (if k % 2 = 1 then fAcc else fRej) B +
        (u / (k : ℝ)) * convTail divStepTickDist (vnStepBound u fAcc fRej m) B) = _
    have hcoeff_fac : (u ^ (k - 1) / ((k - 1).factorial : ℝ)) * (u / (k : ℝ)) = u ^ k / (k.factorial : ℝ) := by
      have hf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by dsimp only [k]; omega, Nat.factorial_succ]
        push_cast; rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (show k - 1 + 1 = k by dsimp only [k]; omega)]
      rw [div_mul_div_comm, ← pow_succ, show k - 1 + 1 = k by dsimp only [k]; omega, mul_comm _ (k : ℝ), ← hf]
    have hcoeff_stop : (u ^ (k - 1) / ((k - 1).factorial : ℝ)) * (1 - u / (k : ℝ)) =
        u ^ (k - 1) / ((k - 1).factorial : ℝ) - u ^ k / (k.factorial : ℝ) := by rw [mul_sub, mul_one, hcoeff_fac]
    have hconv_vn : (u ^ k / (k.factorial : ℝ)) * convTail divStepTickDist (vnStepBound u fAcc fRej m) B =
        (∑ j ∈ Finset.Ico (k + 1) 64,
          (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
            convTail (DiscDist.iidSum (j - k + 1) divStepTickDist) (if j % 2 = 1 then fAcc else fRej) B) +
        (u ^ 63 / ((63 : ℕ).factorial : ℝ)) * convTail (DiscDist.iidSum (65 - k) divStepTickDist) fRej B := by
      have htel : (∑ j ∈ Finset.Ico (k + 1) 64, (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ))) +
          u ^ 63 / ((63 : ℕ).factorial : ℝ) = u ^ k / (k.factorial : ℝ) := by
        have hshift : (∑ j ∈ Finset.Ico (k + 1) 64, (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ))) =
            ∑ i ∈ Finset.Ico k 63, (u ^ i / (i.factorial : ℝ) - u ^ (i + 1) / ((i + 1).factorial : ℝ)) :=
          Finset.sum_bij (fun j _ => j - 1)
            (fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun a ha b hb _ => by have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
            (fun i hi => by have := Finset.mem_Ico.mp hi; exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun j hj => by have := (Finset.mem_Ico.mp hj).1; rw [show j - 1 + 1 = j by omega])
        rw [hshift, telescoping_Ico_sum (fun i => u ^ i / (i.factorial : ℝ)) (by dsimp only [k]; omega)]; ring
      have hpt_i : ∀ i : ℕ,
          (u ^ k / (k.factorial : ℝ)) * ((if B < i then (1 : ℝ) else vnStepBound u fAcc fRej m (B - i)) * divStepTickDist.pmf i) =
          (∑ j ∈ Finset.Ico (k + 1) 64,
            (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
              ((if B < i then (1 : ℝ) else convTail (DiscDist.iidSum (j - (k + 1) + 1) divStepTickDist)
                (if j % 2 = 1 then fAcc else fRej) (B - i)) * divStepTickDist.pmf i)) +
          (u ^ 63 / ((63 : ℕ).factorial : ℝ)) * ((if B < i then (1 : ℝ) else
            convTail (DiscDist.iidSum (65 - (k + 1)) divStepTickDist) fRej (B - i)) * divStepTickDist.pmf i) := fun i => by
        by_cases hi : B < i
        · simp only [hi, ↓reduceIte, one_mul, ← Finset.sum_mul, ← add_mul, htel]
        · simp only [hi, ↓reduceIte]
          have hih := ih (by omega) (B - i)
          rw [hk_eq, Nat.add_sub_cancel] at hih
          rw [← mul_assoc, hih, add_mul, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · ring
      unfold convTail; rw [← tsum_mul_left]; simp_rw [hpt_i]
      have hsum_j : ∀ j ∈ Finset.Ico (k + 1) 64, Summable (fun i : ℕ =>
          (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
            ((if B < i then (1 : ℝ) else convTail (DiscDist.iidSum (j - (k + 1) + 1) divStepTickDist)
              (if j % 2 = 1 then fAcc else fRej) (B - i)) * divStepTickDist.pmf i)) := fun j _ =>
        (convTail_summable divStepTickDist (convTail_isTailFn _ (by split_ifs <;> [exact hAcc; exact hRej])) B).mul_left _
      have hsum_last : Summable (fun i : ℕ => (u ^ 63 / ((63 : ℕ).factorial : ℝ)) *
          ((if B < i then (1 : ℝ) else convTail (DiscDist.iidSum (65 - (k + 1)) divStepTickDist) fRej (B - i)) *
            divStepTickDist.pmf i)) :=
        (convTail_summable divStepTickDist (convTail_isTailFn _ hRej) B).mul_left _
      rw [(summable_sum hsum_j).tsum_add hsum_last, Summable.tsum_finsetSum hsum_j]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
      · have hjk := (Finset.mem_Ico.mp hj).1
        rw [tsum_mul_left]; congr 1
        have hf : IsTailFn (if j % 2 = 1 then fAcc else fRej) := by split_ifs <;> [exact hAcc; exact hRej]
        change convTail divStepTickDist (convTail (DiscDist.iidSum (j - (k + 1) + 1) divStepTickDist) _) B = _
        rw [convTail_conv divStepTickDist _ hf B, show j - k + 1 = (j - (k + 1) + 1) + 1 by omega]; rfl
      · rw [tsum_mul_left]; congr 1
        change convTail divStepTickDist (convTail (DiscDist.iidSum (65 - (k + 1)) divStepTickDist) fRej) B = _
        rw [convTail_conv divStepTickDist _ hRej B, show 65 - k = (65 - (k + 1)) + 1 by dsimp only [k]; omega]; rfl
    rw [mul_add, ← mul_assoc, hcoeff_stop, ← mul_assoc, hcoeff_fac, hconv_vn]
    have hsplit : Finset.Ico k 64 = insert k (Finset.Ico (k + 1) 64) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp only [k]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), add_assoc]
    congr 1; congr 1; rw [show k - k + 1 = 1 by omega]
    change _ = convTail (DiscDist.conv divStepTickDist (DiscDist.dirac 0)) _ B
    rw [discDist_conv_dirac_zero_right]

private theorem fact_step_le {a : ℕ} (ha : 3 ≤ a) {c r : ℝ} (hc : 0 ≤ c) (h0 : c / ((Nat.factorial a : ℕ) : ℝ) ≤ r) :
    ∀ m : ℕ, c / ((Nat.factorial (2 * m + a) : ℕ) : ℝ) ≤ r * (1 / 4 : ℝ) ^ m := by
  intro m; induction m with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one]; exact h0
  | succ m ih =>
    have hf : ((Nat.factorial (2 * (m + 1) + a) : ℕ) : ℝ) =
        ((2 * m + a + 2 : ℕ) : ℝ) * ((2 * m + a + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * m + a) : ℕ) : ℝ) := by
      rw [show 2 * (m + 1) + a = (2 * m + a + 1) + 1 by omega, Nat.factorial_succ,
          show 2 * m + a + 1 = (2 * m + a) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfpos : (0 : ℝ) < ((Nat.factorial (2 * m + a) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h4 : (4 : ℝ) ≤ ((2 * m + a + 2 : ℕ) : ℝ) * ((2 * m + a + 1 : ℕ) : ℝ) := by
      have h1 : (5 : ℝ) ≤ ((2 * m + a + 2 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 2 * m + a + 2 by omega)
      have h2 : (4 : ℝ) ≤ ((2 * m + a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + a + 1 by omega)
      nlinarith only [h1, h2]
    rw [hf, pow_succ]
    calc c / (((2 * m + a + 2 : ℕ) : ℝ) * ((2 * m + a + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * m + a) : ℕ) : ℝ))
        ≤ c / (4 * ((Nat.factorial (2 * m + a) : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_right h4 hfpos.le)
      _ = c / ((Nat.factorial (2 * m + a) : ℕ) : ℝ) * (1 / 4 : ℝ) := by ring
      _ ≤ r * (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = r * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ)) := by ring

/-- **Master `klein1DVN p_frac 1 q` Conditional Tick Domination (`vnOddExtraDom` + `vnEvenExtraDom`):** -/
theorem klein1DVN_one_dom {p_frac : ℕ} (hp : p_frac < 2 ^ 64)
    {fAcc fRej : ℕ → ℝ} (hAcc : IsTailFn fAcc) (hRej : IsTailFn fRej) (q B : ℕ) :
    topLintegral (klein1DVN p_frac 1 q) (optBoolTickVal q B fAcc fRej) ≤
      ENNReal.ofReal (
        vnAccProb ((p_frac : ℝ) / (2 : ℝ) ^ 64) * convTail (DiscDist.conv (DiscDist.dirac 2)
          (compoundDist vnOddExtraDom divStepTickDist)) fAcc B +
        (1 - vnAccProb ((p_frac : ℝ) / (2 : ℝ) ^ 64)) * convTail (DiscDist.conv (DiscDist.dirac 2)
          (compoundDist vnEvenExtraDom divStepTickDist)) fRej B) := by
  set u : ℝ := (p_frac : ℝ) / (2 : ℝ) ^ 64
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; exact_mod_cast hp.le
  obtain ⟨hvn_third, hvn_comp, hvn_le1, _⟩ := vnAccProb_bounds hu0 hu1
  by_cases hB2 : B < 2
  · have h1A : convTail (DiscDist.conv (DiscDist.dirac 2) (compoundDist vnOddExtraDom divStepTickDist)) fAcc B = 1 := by
      rw [← convTail_conv (DiscDist.dirac 2) _ hAcc B, convTail_dirac]; simp only [hB2, ↓reduceIte]
    have h1R : convTail (DiscDist.conv (DiscDist.dirac 2) (compoundDist vnEvenExtraDom divStepTickDist)) fRej B = 1 := by
      rw [← convTail_conv (DiscDist.dirac 2) _ hRej B, convTail_dirac]; simp only [hB2, ↓reduceIte]
    rw [h1A, h1R, mul_one, mul_one, add_sub_cancel, ENNReal.ofReal_one]; exact topLintegral_le_one _ (optBoolTickVal_le_one hAcc hRej)
  have hvn_nn : 0 ≤ vnStepBound u fAcc fRej 61 (B - 2) := (vnStepBound_isTailFn hu0 hu1 hAcc hRej 61 le_rfl).1 _
  have hpeel : topLintegral (klein1DVN p_frac 1 q) (optBoolTickVal q B fAcc fRej) ≤
      ENNReal.ofReal ((1 - u) * fAcc (B - 2) + (u - u ^ 2 / 2) * fRej (B - 2) + (u ^ 2 / 2) * vnStepBound u fAcc fRej 61 (B - 2)) := by
    unfold klein1DVN
    by_cases hq1 : q < 1
    · simp only [hq1, ↓reduceDIte, topLintegral_pure, optBoolTickVal, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
    · simp only [hq1, ↓reduceDIte]
      have hk2_bound : topLintegral (klein1DVN p_frac 2 (q - 1)) (optBoolTickVal q B fAcc fRej) ≤
          ENNReal.ofReal ((1 - u / 2) * fRej (B - 2) + (u / 2) * vnStepBound u fAcc fRej 61 (B - 2)) := by
        unfold klein1DVN
        by_cases hq2 : q - 1 < 1
        · simp only [hq2, ↓reduceDIte, topLintegral_pure, optBoolTickVal, show q - (q - 1) = 1 by omega, show ¬(B < 1) by omega, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
        · simp only [hq2, ↓reduceDIte]
          have hstep2_u2 : topLintegral (do
              let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
              if u2.toNat % 2 = 1 then pure (some false, q - 1 - 1) else klein1DVN p_frac 3 (q - 1 - 1)) (optBoolTickVal q B fAcc fRej) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) * fRej (B - 2) + (1 / 2 : ℝ) * vnStepBound u fAcc fRej 61 (B - 2)) := by
            refine (topLintegral_bind_le ($ᵗ BitVec 64 : ProbComp (BitVec 64)) _ (optBoolTickVal q B fAcc fRej)
              (fun u2 => if u2.toNat % 2 = 1 then fRej (B - 2) else vnStepBound u fAcc fRej 61 (B - 2)) fun u2 _ => by
                split_ifs
                · rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal; simp only [optBoolTickVal, show q - (q - 1 - 1) = 2 by omega, hB2, ↓reduceIte, le_refl]
                · refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (klein1DVN_ge3_dom hp hAcc hRej (q - 1 - 1) 3 (B - 2) (by decide) (by decide))
                  rw [optBoolTickVal_shift (by omega : q - 1 - 1 ≤ q) (klein1DVN_q_le p_frac _ 3 r hr)]; simp only [show q - (q - 1 - 1) = 2 by omega, hB2, ↓reduceIte, le_refl]).trans ?_
            rw [topLintegral_bv64_ite (fun u2 : BitVec 64 => u2.toNat % 2 = 1) (hRej.1 _) hvn_nn]
            have hcard_odd : (Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat % 2 = 1)).card = 2 ^ 63 := by
              have hw := w2_proposal_prob_card (m_j := 0) (by decide) true (r := 0) (by decide)
              rw [show Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat % 2 = 1) = Finset.univ.filter (fun u2 : BitVec 64 => decide (u2.toNat % 2 = 1) = true ∧ (u2.toNat / 2) % 2 ^ 0 = 0) by
                ext u2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Nat.pow_zero, Nat.mod_one, and_true], hw]
            rw [hcard_odd, show ((2 ^ 63 : Nat) : ℝ) / (2 : ℝ) ^ 64 = 1 / 2 by norm_num]; apply ENNReal.ofReal_le_ofReal; norm_num
          refine (topLintegral_bind_le ($ᵗ BitVec 64 : ProbComp (BitVec 64)) _ (optBoolTickVal q B fAcc fRej)
            (fun u1 => if u1.toNat < p_frac then (1 / 2 : ℝ) * fRej (B - 2) + (1 / 2 : ℝ) * vnStepBound u fAcc fRej 61 (B - 2) else fRej (B - 2)) fun u1 _ => by
              by_cases hu1 : p_frac ≤ u1.toNat
              · simp only [hu1, show ¬(u1.toNat < p_frac) by omega, ↓reduceIte, topLintegral_pure, optBoolTickVal, show q - (q - 1 - 1) = 2 by omega, hB2, show decide (2 % 2 = 1) = false by decide, le_refl]
              · simp only [hu1, show u1.toNat < p_frac by omega, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hstep2_u2).trans ?_
          rw [topLintegral_bv64_ite (fun u1 : BitVec 64 => u1.toNat < p_frac) (add_nonneg (mul_nonneg (by norm_num) (hRej.1 _)) (mul_nonneg (by norm_num) hvn_nn)) (hRej.1 _), bv64_lt_card hp]
          apply ENNReal.ofReal_le_ofReal; dsimp only [u]; ring_nf; exact le_rfl
      refine (topLintegral_bind_le ($ᵗ BitVec 64 : ProbComp (BitVec 64)) _ (optBoolTickVal q B fAcc fRej)
        (fun u1 => if u1.toNat < p_frac then (1 - u / 2) * fRej (B - 2) + (u / 2) * vnStepBound u fAcc fRej 61 (B - 2) else fAcc (B - 2)) fun u1 _ => by
          by_cases hu1 : p_frac ≤ u1.toNat
          · simp only [hu1, show ¬(u1.toNat < p_frac) by omega, ↓reduceIte, topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
            simp only [optBoolTickVal, show q - (q - 1) = 1 by omega, show ¬(B < 1) by omega, ↓reduceIte]; exact hAcc.2.2 (B - 2) (B - 1) (by omega)
          · simp only [hu1, show u1.toNat < p_frac by omega, ↓reduceIte]; exact hk2_bound).trans ?_
      rw [topLintegral_bv64_ite (fun u1 : BitVec 64 => u1.toNat < p_frac) (add_nonneg (mul_nonneg (by linarith only [hu1]) (hRej.1 _)) (mul_nonneg (by positivity) hvn_nn)) (hAcc.1 _), bv64_lt_card hp]
      apply ENNReal.ofReal_le_ofReal; dsimp only [u]; ring_nf; exact le_rfl
  refine hpeel.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp := vnStepBound_expand hu0 hu1 hAcc hRej 61 le_rfl (B - 2)
  rw [show (64 : ℕ) - 61 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at hexp
  rw [hexp]
  let φAcc : ℕ → ℝ := fun n => convTail (DiscDist.iidSum n divStepTickDist) fAcc (B - 2)
  let φRej : ℕ → ℝ := fun n => convTail (DiscDist.iidSum n divStepTickDist) fRej (B - 2)
  let wOdd : ℕ → ℝ := fun n =>
    if n = 0 then 1 - u else if n % 2 = 1 ∧ n ≤ 61 then
      u ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) - u ^ (n + 2) / ((Nat.factorial (n + 2) : ℕ) : ℝ) else 0
  let wEven : ℕ → ℝ := fun n =>
    if n = 0 then u - u ^ 2 / 2 else if n % 2 = 0 ∧ n ≤ 60 then
      u ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) - u ^ (n + 2) / ((Nat.factorial (n + 2) : ℕ) : ℝ)
    else if n = 62 then u ^ 63 / ((Nat.factorial 63 : ℕ) : ℝ) else 0
  have hsplit_lhs :
      (1 - u) * fAcc (B - 2) + (u - u ^ 2 / 2) * fRej (B - 2) +
        ((∑ j ∈ Finset.Ico 3 64, (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
            convTail (DiscDist.iidSum (j - 3 + 1) divStepTickDist) (if j % 2 = 1 then fAcc else fRej) (B - 2)) +
        (u ^ 63 / ((63 : ℕ).factorial : ℝ)) * convTail (DiscDist.iidSum (65 - 3) divStepTickDist) fRej (B - 2)) =
      (∑ n ∈ Finset.range 63, wOdd n * φAcc n) + (∑ n ∈ Finset.range 63, wEven n * φRej n) := by
    rw [← Finset.sum_add_distrib, show (Finset.range 63 : Finset ℕ) = insert 0 (Finset.Ico 1 62 ∪ {62}) by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega,
        Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega),
        Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by have := (Finset.mem_Ico.mp h1).2; have := Finset.mem_singleton.mp h2; omega),
        Finset.sum_singleton]
    have h0v : wOdd 0 * φAcc 0 + wEven 0 * φRej 0 = (1 - u) * fAcc (B - 2) + (u - u ^ 2 / 2) * fRej (B - 2) := by
      simp only [wOdd, wEven, ↓reduceIte, φAcc, φRej, DiscDist.iidSum, convTail_dirac, Nat.not_lt_zero, Nat.sub_zero]
    have h62v : wOdd 62 * φAcc 62 + wEven 62 * φRej 62 =
        (u ^ 63 / ((63 : ℕ).factorial : ℝ)) * convTail (DiscDist.iidSum (65 - 3) divStepTickDist) fRej (B - 2) := by
      simp only [wOdd, wEven, show (62 : ℕ) ≠ 0 by decide, show ¬(62 % 2 = 1) by decide,
        show ¬(62 ≤ 60) by decide, false_and, and_false, ↓reduceIte, zero_mul, zero_add]; rfl
    have hmid : (∑ j ∈ Finset.Ico 3 64, (u ^ (j - 1) / ((j - 1).factorial : ℝ) - u ^ j / (j.factorial : ℝ)) *
          convTail (DiscDist.iidSum (j - 3 + 1) divStepTickDist) (if j % 2 = 1 then fAcc else fRej) (B - 2)) =
        ∑ n ∈ Finset.Ico 1 62, (wOdd n * φAcc n + wEven n * φRej n) :=
      Finset.sum_bij (fun j _ => j - 2)
        (fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb _ => by have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
        (fun n hn => by have := Finset.mem_Ico.mp hn; exact ⟨n + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj => by
          have ⟨hj3, hj64⟩ := Finset.mem_Ico.mp hj
          by_cases hodd : j % 2 = 1
          · simp only [hodd, show j - 3 + 1 = j - 2 by omega, wOdd, wEven, show j - 2 ≠ 0 by omega,
              show (j - 2) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, show j - 2 ≤ 61 by omega,
              show j - 2 ≠ 62 by omega, false_and, and_self, ↓reduceIte, zero_mul, add_zero,
              show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega]; rfl
          · simp only [hodd, show j - 3 + 1 = j - 2 by omega, wOdd, wEven, show j - 2 ≠ 0 by omega,
              show (j - 2) % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, show j - 2 ≤ 60 by omega,
              false_and, and_self, ↓reduceIte, zero_mul, zero_add,
              show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega]; rfl)
    rw [h0v, h62v, ← hmid]
  rw [hsplit_lhs]
  have hwOdd_nn : ∀ n < 63, 0 ≤ wOdd n := fun n _ => by
    dsimp only [wOdd]; split_ifs
    · linarith only [hu1]
    · exact vn_term_nonneg hu0 hu1 (n + 1)
    · exact le_rfl
  have hwEven_nn : ∀ n < 63, 0 ≤ wEven n := fun n _ => by
    dsimp only [wEven]; split_ifs
    · nlinarith only [hu0, hu1]
    · exact vn_term_nonneg hu0 hu1 (n + 1)
    · positivity
    · exact le_rfl
  have htot_tail : ∀ M : ℕ, 1 ≤ M → M ≤ 62 → (∑ n ∈ Finset.Ico M 63, (wOdd n + wEven n)) = u ^ (M + 1) / ((Nat.factorial (M + 1) : ℕ) : ℝ) := by
    intro M hM1 hM62
    rw [show Finset.Ico M 63 = Finset.Ico M 62 ∪ {62} by ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by have := (Finset.mem_Ico.mp h1).2; have := Finset.mem_singleton.mp h2; omega),
        Finset.sum_singleton]
    have h62v : wOdd 62 + wEven 62 = u ^ 63 / ((63 : ℕ).factorial : ℝ) := by
      simp only [wOdd, wEven, show (62 : ℕ) ≠ 0 by decide, show ¬(62 % 2 = 1) by decide, show ¬(62 ≤ 60) by decide, false_and, and_false, ↓reduceIte, zero_add]
    have hmid : ∑ n ∈ Finset.Ico M 62, (wOdd n + wEven n) =
        ∑ n ∈ Finset.Ico M 62, (u ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) - u ^ (n + 2) / ((Nat.factorial (n + 2) : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun n hn => by
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        by_cases hodd : n % 2 = 1
        · simp only [wOdd, wEven, show n ≠ 0 by omega, hodd, show (1 : ℕ) ≠ 0 by decide, show n ≠ 62 by omega, show n ≤ 61 by omega, false_and, and_self, ↓reduceIte, add_zero]
        · simp only [wOdd, wEven, show n ≠ 0 by omega, show n % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, show n ≤ 60 by omega, false_and, and_self, ↓reduceIte, zero_add]
    rw [h62v, hmid, telescoping_Ico_sum (fun n => u ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ)) hM62]; ring
  have hwOdd_sum : (∑ n ∈ Finset.range 63, wOdd n) = vnAccProb u := by
    unfold vnAccProb
    rw [show Finset.range 32 = insert 0 (Finset.Ico 1 32) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        show (Finset.range 63 : Finset ℕ) = insert 0 (Finset.Ico 1 63) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    rw [show wOdd 0 = u ^ (2 * 0) / ((2 * 0).factorial : ℝ) - u ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ) by
      simp only [wOdd, ↓reduceIte, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.zero_add, pow_one, Nat.factorial_one]]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := fun n => n % 2 = 1 ∧ n ≤ 61) fun n hn hne => by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      dsimp only [wOdd] at hne
      simp only [hn0, ↓reduceIte] at hne
      split_ifs at hne with h2
      · exact h2
      · exact absurd rfl hne]
    exact Finset.sum_bij (fun n _ => (n + 1) / 2)
      (fun n hn => by have ⟨h1, h2⟩ := Finset.mem_filter.mp hn; have := Finset.mem_Ico.mp h1; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb _ => by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
      (fun t ht => by have := Finset.mem_Ico.mp ht; exact ⟨2 * t - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩)
      (fun n hn => by have ⟨h1, h2⟩ := Finset.mem_filter.mp hn; have := Finset.mem_Ico.mp h1
                      simp only [wOdd, show n ≠ 0 by omega, h2.1, h2.2, and_self, ↓reduceIte, show 2 * ((n + 1) / 2) = n + 1 by omega])
  have hwEven_sum : (∑ n ∈ Finset.range 63, wEven n) = 1 - vnAccProb u := by
    have htot : (∑ n ∈ Finset.range 63, wOdd n) + (∑ n ∈ Finset.range 63, wEven n) = 1 := by
      rw [← Finset.sum_add_distrib, show (Finset.range 63 : Finset ℕ) = insert 0 (Finset.Ico 1 63) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), htot_tail 1 le_rfl (by decide)]
      simp only [wOdd, wEven, ↓reduceIte]; norm_num [Nat.factorial]
    linarith only [hwOdd_sum, htot]
  have hwOdd_tail : ∀ t : ℕ, (∑ n ∈ Finset.range 63, if t < n then wOdd n else 0) ≤ vnAccProb u * vnOddExtraDom.tail t := fun t => by
    rw [vnOddExtraDom_tail]
    by_cases ht0 : t = 0
    · subst ht0; simp only [↓reduceIte, mul_one, ← hwOdd_sum]
      exact Finset.sum_le_sum fun n hn => by split_ifs <;> [exact le_rfl; exact hwOdd_nn n (Finset.mem_range.mp hn)]
    · simp only [ht0, ↓reduceIte]; set m := (t - 1) / 2
      by_cases hbig : 62 < 2 * m + 3
      · rw [Finset.sum_eq_zero fun n hn => by
          split_ifs with htn
          · have := Finset.mem_range.mp hn
            simp only [wOdd, show n ≠ 0 by omega, show ¬(n % 2 = 1 ∧ n ≤ 61) by omega, ↓reduceIte]
          · rfl]
        positivity
      · have hsub : (∑ n ∈ Finset.range 63, if t < n then wOdd n else 0) ≤ ∑ n ∈ Finset.Ico (2 * m + 3) 63, (wOdd n + wEven n) := by
          have h1 : (∑ n ∈ Finset.range 63, if t < n then wOdd n else 0) = ∑ n ∈ Finset.Ico (2 * m + 3) 63, wOdd n := by
            rw [← Finset.sum_filter]
            refine (Finset.sum_subset (fun n hn => by have := Finset.mem_Ico.mp hn; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr this.2, by omega⟩)
              fun n hn hnot => by
                have ⟨h1, _⟩ := Finset.mem_filter.mp hn; have hlt := Finset.mem_range.mp h1
                have hle : n < 2 * m + 3 := by by_contra h; exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
                simp only [wOdd, show n ≠ 0 by omega, show ¬(n % 2 = 1 ∧ n ≤ 61) by omega, ↓reduceIte]).symm
          rw [h1]; exact Finset.sum_le_sum fun n hn => by have := hwEven_nn n (Finset.mem_Ico.mp hn).2; linarith only [this]
        rw [htot_tail (2 * m + 3) (by omega) (by omega)] at hsub
        have h1 : u ^ (2 * m + 4) / ((Nat.factorial (2 * m + 4) : ℕ) : ℝ) ≤ 1 / ((Nat.factorial (2 * m + 4) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_one₀ hu0 hu1) (by positivity)
        have h3 : (1 / 3 : ℝ) * ((3 : ℝ) / ((Nat.factorial (2 * m + 4) : ℕ) : ℝ)) = 1 / ((Nat.factorial (2 * m + 4) : ℕ) : ℝ) := by ring
        calc _ ≤ 1 / ((Nat.factorial (2 * m + 4) : ℕ) : ℝ) := hsub.trans h1
          _ ≤ (1 / 3 : ℝ) * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m) := by
              rw [← h3]; exact mul_le_mul_of_nonneg_left (fact_step_le (a := 4) (by decide) (c := 3) (by norm_num) (by norm_num [Nat.factorial]) m) (by norm_num)
          _ ≤ vnAccProb u * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m) := mul_le_mul_of_nonneg_right hvn_third (by positivity)
  have hwEven_tail : ∀ t : ℕ, (∑ n ∈ Finset.range 63, if t < n then wEven n else 0) ≤ (1 - vnAccProb u) * vnEvenExtraDom.tail t := fun t => by
    rw [vnEvenExtraDom_tail]; set m := t / 2
    by_cases hbig : 62 < 2 * m + 2
    · rw [Finset.sum_eq_zero fun n hn => by
        split_ifs with htn
        · have := Finset.mem_range.mp hn; omega
        · rfl]
      exact mul_nonneg (by linarith only [hvn_le1]) (by positivity)
    · have hsub : (∑ n ∈ Finset.range 63, if t < n then wEven n else 0) ≤ ∑ n ∈ Finset.Ico (2 * m + 2) 63, (wOdd n + wEven n) := by
        have h1 : (∑ n ∈ Finset.range 63, if t < n then wEven n else 0) = ∑ n ∈ Finset.Ico (2 * m + 2) 63, wEven n := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_subset (fun n hn => by have := Finset.mem_Ico.mp hn; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr this.2, by omega⟩)
            fun n hn hnot => by
              have ⟨h1, _⟩ := Finset.mem_filter.mp hn; have hlt := Finset.mem_range.mp h1
              have hle : n < 2 * m + 2 := by by_contra h; exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
              simp only [wEven, show n ≠ 0 by omega, show ¬(n % 2 = 0 ∧ n ≤ 60) by omega, show n ≠ 62 by omega, ↓reduceIte]).symm
        rw [h1]; exact Finset.sum_le_sum fun n hn => by have := hwOdd_nn n (Finset.mem_Ico.mp hn).2; linarith only [this]
      rw [htot_tail (2 * m + 2) (by omega) (by omega)] at hsub
      have hu_pow : u ^ (2 * m + 3) ≤ u := by
        rw [show 2 * m + 3 = 1 + (2 * m + 2) by omega, pow_add, pow_one]; exact mul_le_of_le_one_right hu0 (pow_le_one₀ hu0 hu1)
      have h1 : u ^ (2 * m + 3) / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ) ≤ u / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hu_pow (by positivity)
      have h3 : (u / 2) * ((2 : ℝ) / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ)) = u / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ) := by ring
      calc _ ≤ u / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ) := hsub.trans h1
        _ ≤ (u / 2) * ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left (fact_step_le (a := 3) (by decide) (c := 2) (by norm_num) (by norm_num [Nat.factorial]) m) (by positivity)
        _ ≤ (1 - vnAccProb u) * ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) := mul_le_mul_of_nonneg_right hvn_comp (by positivity)
  have hdom_odd := finite_abel_dom hwOdd_nn hwOdd_sum hwOdd_tail
    (fun n => convTail_mono_dist (discDist_stochDom_iidSum_mono divStepTickDist (Nat.le_succ n)) hAcc (B - 2))
    ⟨1, fun n => (convTail_isTailFn _ hAcc).2.1 _⟩
  have hdom_even := finite_abel_dom hwEven_nn hwEven_sum hwEven_tail
    (fun n => convTail_mono_dist (discDist_stochDom_iidSum_mono divStepTickDist (Nat.le_succ n)) hRej (B - 2))
    ⟨1, fun n => (convTail_isTailFn _ hRej).2.1 _⟩
  have hrhs_odd : (∑' n : ℕ, φAcc n * vnOddExtraDom.pmf n) =
      convTail (DiscDist.conv (DiscDist.dirac 2) (compoundDist vnOddExtraDom divStepTickDist)) fAcc B := by
    rw [← convTail_conv (DiscDist.dirac 2) _ hAcc B, convTail_dirac]
    simp only [hB2, ↓reduceIte, convTail_compoundDist_eq _ _ hAcc (B - 2)]; exact tsum_congr fun _ => mul_comm _ _
  have hrhs_even : (∑' n : ℕ, φRej n * vnEvenExtraDom.pmf n) =
      convTail (DiscDist.conv (DiscDist.dirac 2) (compoundDist vnEvenExtraDom divStepTickDist)) fRej B := by
    rw [← convTail_conv (DiscDist.dirac 2) _ hRej B, convTail_dirac]
    simp only [hB2, ↓reduceIte, convTail_compoundDist_eq _ _ hRej (B - 2)]; exact tsum_congr fun _ => mul_comm _ _
  rw [hrhs_odd] at hdom_odd; rw [hrhs_even] at hdom_even
  exact add_le_add hdom_odd hdom_even

-- =====================================================================
-- Section 2: `klein1DBernE` Domination & Per-Proposal Reject Inequality
-- =====================================================================

/-- Exact 128-bit `Bern(1/e)` acceptance probability `r_e = INV_E_128 / 2^128`. -/
noncomputable def rEProb : ℝ := (INV_E_128 : ℝ) / (2 : ℝ) ^ 128

theorem rEProb_bounds :
    Real.exp (-1) - (2 : ℝ) ^ (-128 : ℤ) < rEProb ∧ rEProb ≤ Real.exp (-1) ∧
    0 ≤ rEProb ∧ rEProb ≤ 3679 / 10000 ∧ rEProb ≤ 37 / 100 := by
  have hfl := INV_E_128_eq_floor
  have h2128 : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hle_e : rEProb ≤ Real.exp (-1) := by
    dsimp only [rEProb]; rw [Real.exp_neg, div_le_iff₀ h2128, inv_mul_eq_div, hfl]
    exact Nat.floor_le (div_nonneg h2128.le he1_pos.le)
  have hgt_e : Real.exp (-1) - (2 : ℝ) ^ (-128 : ℤ) < rEProb := by
    dsimp only [rEProb]
    have hdiv := div_lt_div_of_pos_right (show (2 : ℝ) ^ 128 / Real.exp 1 < (INV_E_128 : ℝ) + 1 by rw [hfl]; exact Nat.lt_floor_add_one _) h2128
    have h1 : ((2 : ℝ) ^ 128 / Real.exp 1) / (2 : ℝ) ^ 128 = Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]; field_simp [h2128.ne', he1_pos.ne']
    have h2 : ((INV_E_128 : ℝ) + 1) / (2 : ℝ) ^ 128 = (INV_E_128 : ℝ) / (2 : ℝ) ^ 128 + (2 : ℝ) ^ (-128 : ℤ) := by
      rw [add_div, zpow_neg, one_div]; rfl
    rw [h1, h2] at hdiv; linarith only [hdiv]
  have hinv_e : Real.exp (-1) ≤ 3679 / 10000 := by
    have he_lo : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ he1_pos]; linarith only [he_lo]
  exact ⟨hgt_e, hle_e, by dsimp only [rEProb]; positivity, le_trans hle_e hinv_e, le_trans hle_e (le_trans hinv_e (by norm_num))⟩

/-- Exact `klein1DBernE` tick-tail upper bound (for all `e, q, B : ℕ`). -/
theorem klein1DBernE_dom {fAcc fRej : ℕ → ℝ} (hAcc : IsTailFn fAcc) (hRej : IsTailFn fRej) :
    ∀ (e q B : ℕ),
      topLintegral (klein1DBernE e q) (optBoolTickVal q B fAcc fRej) ≤
        ENNReal.ofReal (
          rEProb ^ e * (if B < e then 1 else fAcc (B - e)) +
          ∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * (if B < k + 1 then 1 else fRej (B - (k + 1)))) := by
  have ⟨_, _, hre0, _, hre37⟩ := rEProb_bounds
  have hre1 : rEProb ≤ 1 := le_trans hre37 (by norm_num)
  intro e; induction e with
  | zero =>
    intro q B; unfold klein1DBernE; rw [topLintegral_pure]
    simp only [optBoolTickVal, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | succ e ih =>
    intro q B; unfold klein1DBernE
    by_cases hq : q < 1
    · simp only [hq, ↓reduceIte, topLintegral_pure, optBoolTickVal, Nat.sub_self, Nat.not_lt_zero, ENNReal.ofReal_zero, zero_le]
    · simp only [hq, ↓reduceIte]
      by_cases hB0 : B = 0
      · subst hB0
        have hrhs1 : rEProb ^ (e + 1) * (if (0 : ℕ) < e + 1 then (1 : ℝ) else fAcc (0 - (e + 1))) +
            ∑ k ∈ Finset.range (e + 1), rEProb ^ k * (1 - rEProb) * (if (0 : ℕ) < k + 1 then (1 : ℝ) else fRej (0 - (k + 1))) = 1 := by
          simp only [Nat.zero_lt_succ, ↓reduceIte, mul_one]
          have hgeom : ∑ k ∈ Finset.range (e + 1), rEProb ^ k * (1 - rEProb) = 1 - rEProb ^ (e + 1) := by
            rw [show Finset.range (e + 1) = Finset.Ico 0 (e + 1) by ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega,
                Finset.sum_congr rfl fun k _ => show rEProb ^ k * (1 - rEProb) = rEProb ^ k - rEProb ^ (k + 1) by rw [pow_succ]; ring,
                telescoping_Ico_sum (fun k => rEProb ^ k) (Nat.zero_le _), pow_zero]
          rw [hgeom]; ring
        rw [hrhs1, ENNReal.ofReal_one]; exact topLintegral_le_one _ (optBoolTickVal_le_one hAcc hRej)
      · set valAcc : ℝ := rEProb ^ e * (if B - 1 < e then 1 else fAcc (B - 1 - e)) +
          ∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * (if B - 1 < k + 1 then 1 else fRej (B - 1 - (k + 1)))
        set valRej : ℝ := fRej (B - 1)
        have hva_nn : 0 ≤ valAcc :=
          add_nonneg (mul_nonneg (pow_nonneg hre0 e) (by split_ifs <;> [exact zero_le_one; exact hAcc.1 _]))
            (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hre0 k) (by linarith only [hre1]))
              (by split_ifs <;> [exact zero_le_one; exact hRej.1 _]))
        let rowVal : BitVec 64 → ℝ := fun uLo =>
          (∑ uHi : BitVec 64, if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then valAcc else valRej) / (2 : ℝ) ^ 64
        refine (topLintegral_bind_le _ _ _ rowVal ?_).trans ?_
        · intro uLo _
          refine (topLintegral_bind_le _ _ _
            (fun uHi => if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then valAcc else valRej) ?_).trans ?_
          · intro uHi _
            split_ifs
            · refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (ih (q - 1) (B - 1))
              rw [optBoolTickVal_shift (by omega : q - 1 ≤ q) (klein1DBernE_q_le e (q - 1) r hr)]
              simp only [show q - (q - 1) = 1 by omega, show ¬(B < 1) by omega, ↓reduceIte, le_refl]
            · rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
              simp only [optBoolTickVal, show q - (q - 1) = 1 by omega, show ¬(B < 1) by omega, ↓reduceIte, valRej, le_refl]
          · exact le_of_eq (topLintegral_bv64_ofReal _ fun _ => by split_ifs <;> [exact hva_nn; exact hRej.1 _])
        · rw [topLintegral_bv64_ofReal rowVal fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hva_nn; exact hRej.1 _]) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hdbl : (∑ uLo : BitVec 64, rowVal uLo) / (2 : ℝ) ^ 64 = rEProb * valAcc + (1 - rEProb) * valRej := by
            dsimp only [rowVal]; rw [← Finset.sum_div, div_div, Finset.sum_comm]
            set qE : ℕ := INV_E_128 / 2 ^ 64; set rE : ℕ := INV_E_128 % 2 ^ 64
            have hqE_lt : qE < 2 ^ 64 := by dsimp only [qE, INV_E_128]; decide
            have hrE_lt : rE < 2 ^ 64 := Nat.mod_lt _ (by decide)
            have hdivmod : qE * 2 ^ 64 + rE = INV_E_128 := by have h := Nat.div_add_mod INV_E_128 (2 ^ 64); rw [Nat.mul_comm] at h; exact h
            have hinner_uHi : ∀ uHi : BitVec 64,
                (∑ uLo : BitVec 64, if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then valAcc else valRej) =
                  if uHi.toNat < qE then (2 : ℝ) ^ 64 * valAcc
                  else if uHi.toNat = qE then (rE : ℝ) * valAcc + ((2 : ℝ) ^ 64 - (rE : ℝ)) * valRej
                  else (2 : ℝ) ^ 64 * valRej := fun uHi => by
              by_cases hlt : uHi.toNat < qE
              · simp only [hlt, ↓reduceIte]
                have hc : (∑ uLo : BitVec 64, if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then valAcc else valRej) = ∑ _uLo : BitVec 64, valAcc :=
                  Finset.sum_congr rfl fun uLo _ => by
                    have := uLo.isLt; have hm := Nat.mul_le_mul_right (2 ^ 64) hlt
                    simp only [show uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 by omega, ↓reduceIte]
                rw [hc, Finset.sum_const, card_bv64, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              · by_cases heq : uHi.toNat = qE
                · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
                  have hc : (∑ uLo : BitVec 64, if uLo.toNat + qE * 2 ^ 64 < INV_E_128 then valAcc else valRej) =
                      ∑ uLo : BitVec 64, if uLo.toNat < rE then valAcc else valRej :=
                    Finset.sum_congr rfl fun uLo _ => by simp only [show uLo.toNat + qE * 2 ^ 64 < INV_E_128 ↔ uLo.toNat < rE by omega]
                  rw [hc, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, bv64_lt_card hrE_lt]
                  have hcf := card_filter_add_not (Finset.univ : Finset (BitVec 64)) (fun w => w.toNat < rE)
                  rw [bv64_lt_card hrE_lt, card_bv64] at hcf
                  have hR : (rE : ℝ) + ((Finset.univ.filter fun w : BitVec 64 => ¬(w.toNat < rE)).card : ℝ) = (2 : ℝ) ^ 64 := by
                    have := congrArg (Nat.cast (R := ℝ)) hcf; rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
                  rw [show ((Finset.univ.filter fun w : BitVec 64 => ¬(w.toNat < rE)).card : ℝ) = (2 : ℝ) ^ 64 - (rE : ℝ) by linarith only [hR]]
                · simp only [hlt, heq, ↓reduceIte]
                  have hc : (∑ uLo : BitVec 64, if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then valAcc else valRej) = ∑ _uLo : BitVec 64, valRej :=
                    Finset.sum_congr rfl fun uLo _ => by
                      have hm : (qE + 1) * 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
                      simp only [show ¬(uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128) by omega, ↓reduceIte]
                  rw [hc, Finset.sum_const, card_bv64, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [Finset.sum_congr rfl fun uHi _ => hinner_uHi uHi, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, bv64_lt_card hqE_lt,
                Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have hS1 : (Finset.univ.filter (fun w : BitVec 64 => ¬(w.toNat < qE))).filter (fun w : BitVec 64 => w.toNat = qE) = {BitVec.ofNat 64 qE} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨_, h⟩ => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqE_lt, h]),
                     fun h => by subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqE_lt]; exact ⟨Nat.lt_irrefl _, rfl⟩⟩
            have hc1 : ((Finset.univ.filter (fun w : BitVec 64 => ¬(w.toNat < qE))).filter (fun w : BitVec 64 => w.toNat = qE)).card = 1 := by
              rw [hS1, Finset.card_singleton]
            have hc2 : ((Finset.univ.filter (fun w : BitVec 64 => ¬(w.toNat < qE))).filter (fun w : BitVec 64 => ¬(w.toNat = qE))).card + 1 + qE = 2 ^ 64 := by
              have hA := card_filter_add_not (Finset.univ.filter fun w : BitVec 64 => ¬(w.toNat < qE)) (fun w => w.toNat = qE)
              have hB := card_filter_add_not (Finset.univ : Finset (BitVec 64)) (fun w => w.toNat < qE)
              rw [hc1] at hA; rw [bv64_lt_card hqE_lt, card_bv64] at hB; omega
            have hR2 : (((Finset.univ.filter (fun w : BitVec 64 => ¬(w.toNat < qE))).filter (fun w : BitVec 64 => ¬(w.toNat = qE))).card : ℝ) = (2 : ℝ) ^ 64 - (qE : ℝ) - 1 := by
              have := congrArg (Nat.cast (R := ℝ)) hc2; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at this; linarith only [this]
            rw [hc1, hR2, Nat.cast_one, one_mul]
            have hINV : (qE : ℝ) * (2 : ℝ) ^ 64 + (rE : ℝ) = (INV_E_128 : ℝ) := by exact_mod_cast hdivmod
            have h2128 : (2 : ℝ) ^ 128 ≠ 0 := by positivity
            have hnum : (qE : ℝ) * ((2 : ℝ) ^ 64 * valAcc) + (((rE : ℝ) * valAcc + ((2 : ℝ) ^ 64 - (rE : ℝ)) * valRej) + ((2 : ℝ) ^ 64 - (qE : ℝ) - 1) * ((2 : ℝ) ^ 64 * valRej)) =
                (INV_E_128 : ℝ) * valAcc + ((2 : ℝ) ^ 128 - (INV_E_128 : ℝ)) * valRej := by
              rw [← hINV, show (2 : ℝ) ^ 128 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 by rw [← pow_add]]; ring
            rw [hnum, ← pow_add, show (64 : ℕ) + 64 = 128 by decide, add_div, sub_mul, sub_div,
                mul_div_right_comm, mul_div_right_comm, mul_div_right_comm, div_self h2128]; dsimp only [rEProb]; ring
          rw [hdbl, Finset.sum_range_succ']
          have hsum_shift : rEProb * (∑ k ∈ Finset.range e,
                rEProb ^ k * (1 - rEProb) * (if B - 1 < k + 1 then 1 else fRej (B - 1 - (k + 1)))) =
              ∑ k ∈ Finset.range e, rEProb ^ (k + 1) * (1 - rEProb) * (if B < k + 1 + 1 then 1 else fRej (B - (k + 1 + 1))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [show B < k + 1 + 1 ↔ B - 1 < k + 1 by omega, show B - (k + 1 + 1) = B - 1 - (k + 1) by omega, pow_succ]; ring
          dsimp only [valAcc, valRej]
          rw [mul_add, ← mul_assoc, ← pow_succ', hsum_shift]
          simp only [show B < e + 1 ↔ B - 1 < e by omega, show B - (e + 1) = B - 1 - e by omega,
            show ¬(B < 1) by omega, ↓reduceIte, pow_zero, one_mul, add_assoc]
          linarith only []

/-- **Exact Pointwise Reject Inequality (`bernE_rej_dom`):**
For ANY `e : ℕ`, `p_vn ∈ [0, 1]`, and ANY bounded monotone `φ : ℕ → ℝ`,
`(∑_{k=0}^{e-1} r_e^k (1 - r_e) φ(k+1)) + r_e^e (1 - p_vn) φ(e) ≤ (1 - r_e^e p_vn) * E_{G ~ Geom_1(63/100)}[φ(G)]`. -/
theorem bernE_rej_dom (e : ℕ) {p_vn : ℝ} (hp0 : 0 ≤ p_vn) (hp1 : p_vn ≤ 1)
    {φ : ℕ → ℝ} (hmono : ∀ t, φ t ≤ φ (t + 1)) (hbd : ∃ C : ℝ, ∀ n, φ n ≤ C) :
    (∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * φ (k + 1)) + rEProb ^ e * (1 - p_vn) * φ e ≤
    (1 - rEProb ^ e * p_vn) * ∑' n : ℕ, φ n * (geom1Dist (63 / 100) (by norm_num) (by norm_num)).pmf n := by
  have ⟨_, _, hre0, _, hre37⟩ := rEProb_bounds; have hre1 : rEProb ≤ 1 := le_trans hre37 (by norm_num)
  let w : ℕ → ℝ := fun k => (if 1 ≤ k ∧ k ≤ e then rEProb ^ (k - 1) * (1 - rEProb) else 0) + (if k = e then rEProb ^ e * (1 - p_vn) else 0)
  have hw_nn : ∀ k < e + 1, 0 ≤ w k := fun _ _ =>
    add_nonneg (by split_ifs <;> [exact mul_nonneg (pow_nonneg hre0 _) (by linarith only [hre1]); exact le_rfl])
      (by split_ifs <;> [exact mul_nonneg (pow_nonneg hre0 _) (by linarith only [hp1]); exact le_rfl])
  have hgeom_Ico : ∀ a b : ℕ, a ≤ b → (∑ k ∈ Finset.Ico a b, rEProb ^ k * (1 - rEProb)) = rEProb ^ a - rEProb ^ b := fun a b hab => by
    rw [Finset.sum_congr rfl fun k _ => show rEProb ^ k * (1 - rEProb) = rEProb ^ k - rEProb ^ (k + 1) by rw [pow_succ]; ring]
    exact telescoping_Ico_sum (fun k => rEProb ^ k) hab
  have hw_eval : ∀ g : ℕ → ℝ, (∑ k ∈ Finset.range (e + 1), w k * g k) =
        (∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * g (k + 1)) + rEProb ^ e * (1 - p_vn) * g e := fun g => by
    have hsplit : ∀ k : ℕ, w k * g k = (if 1 ≤ k ∧ k ≤ e then rEProb ^ (k - 1) * (1 - rEProb) * g k else 0) + (if k = e then rEProb ^ e * (1 - p_vn) * g k else 0) := fun k => by
      dsimp only [w]; rw [add_mul]; refine congrArg₂ (· + ·) (by split_ifs <;> simp only [zero_mul]) (by split_ifs <;> simp only [zero_mul])
    simp_rw [hsplit, Finset.sum_add_distrib]; refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_range_succ']; simp only [show ¬(1 ≤ 0 ∧ 0 ≤ e) by omega, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k hk => by have := Finset.mem_range.mp hk; simp only [show 1 ≤ k + 1 by omega, show k + 1 ≤ e by omega, and_self, ↓reduceIte, Nat.add_sub_cancel]
    · rw [Finset.sum_eq_single e (fun k _ hne => by simp only [hne, ↓reduceIte]) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) h)]; simp only [↓reduceIte]
  have hW : (∑ k ∈ Finset.range (e + 1), w k) = 1 - rEProb ^ e * p_vn := by
    have h1 := hw_eval (fun _ => 1); simp only [mul_one] at h1
    rw [h1, show Finset.range e = Finset.Ico 0 e by ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega, hgeom_Ico 0 e (Nat.zero_le e), pow_zero]; ring
  have hre_p_le1 : rEProb ^ e * p_vn ≤ 1 := (mul_le_of_le_one_right (pow_nonneg hre0 e) hp1).trans (pow_le_one₀ hre0 hre1)
  have htail : ∀ t : ℕ, (∑ k ∈ Finset.range (e + 1), if t < k then w k else 0) ≤
      (1 - rEProb ^ e * p_vn) * (geom1Dist (63 / 100) (by norm_num) (by norm_num)).tail t := fun t => by
    rw [geom1Dist_tail (by norm_num) (by norm_num) t, show (1 : ℝ) - 63 / 100 = 37 / 100 by norm_num]
    by_cases ht0 : t = 0
    · subst ht0; rw [pow_zero, mul_one, ← hW]; exact Finset.sum_le_sum fun k hk => by split_ifs <;> [exact le_rfl; exact hw_nn k (Finset.mem_range.mp hk)]
    · by_cases hte : e ≤ t
      · rw [Finset.sum_eq_zero fun k hk => by have := Finset.mem_range.mp hk; simp only [show ¬(t < k) by omega, ↓reduceIte]]; exact mul_nonneg (by linarith only [hre_p_le1]) (by positivity)
      · have heval : (∑ k ∈ Finset.range (e + 1), if t < k then w k else 0) = rEProb ^ t - rEProb ^ e * p_vn := by
          have hL : (∑ k ∈ Finset.range (e + 1), if t < k then w k else 0) = ∑ k ∈ Finset.range (e + 1), w k * (if t < k then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [hL, hw_eval (fun k => if t < k then (1 : ℝ) else 0), show (if t < e then (1 : ℝ) else 0) = 1 by simp only [show t < e by omega, ↓reduceIte], mul_one]
          have hcongr : (∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * (if t < k + 1 then (1 : ℝ) else 0)) =
              ∑ k ∈ Finset.range e, (if t < k + 1 then rEProb ^ k * (1 - rEProb) else 0) := Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [hcongr, ← Finset.sum_filter, show (Finset.range e).filter (fun k => t < k + 1) = Finset.Ico t e by ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, hgeom_Ico t e (by omega)]; ring
        rw [heval]
        have hmagic : rEProb ^ t - rEProb ^ e * p_vn ≤ rEProb ^ t * (1 - rEProb ^ e * p_vn) := by
          have hd : rEProb ^ t * (1 - rEProb ^ e * p_vn) - (rEProb ^ t - rEProb ^ e * p_vn) = rEProb ^ e * p_vn * (1 - rEProb ^ t) := by ring
          have hnn : 0 ≤ rEProb ^ e * p_vn * (1 - rEProb ^ t) := mul_nonneg (mul_nonneg (pow_nonneg hre0 e) hp0) (by linarith only [pow_le_one₀ hre0 hre1 (n := t)])
          linarith only [hd, hnn]
        calc rEProb ^ t - rEProb ^ e * p_vn ≤ (1 - rEProb ^ e * p_vn) * rEProb ^ t := by rw [mul_comm (1 - rEProb ^ e * p_vn)]; exact hmagic
          _ ≤ (1 - rEProb ^ e * p_vn) * (37 / 100 : ℝ) ^ t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hre0 hre37 t) (by linarith only [hre_p_le1])
  rw [← hw_eval φ]; exact finite_abel_dom hw_nn hW htail hmono hbd

-- =====================================================================
-- Section 3: `KleinParamDomOk`, `klein1DModel_paddedTickDom` & `kleinNDModel_paddedTickDom`
-- =====================================================================

/-- Exact per-coordinate Klein parameter soundness predicate (matching `Step1ExportMath.step1_kleinParam_sound`). -/
def KleinParamDomOk (p : KleinCoordParam) : Prop :=
  ∃ σ : ℝ,
    (23 / 10 : ℝ) ≤ σ ∧
    p.invSig2 = Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104) ∧
    1 / Real.sqrt 2 ≤ alphaOf σ p.m_j ∧
    alphaOf σ p.m_j ≤ Real.sqrt 2 ∧
    Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 2 ≤ p.cMaxFp.toNat ∧
    p.cMaxFp.toNat ≤ Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 3

/-- Pointwise acceptance-probability approximation: `|r_e^e * vnAccProb u - exp(-(e + u))| ≤ 2^{-120}` (`e < 96`). -/
theorem rE_vnAccProb_approx {e : ℕ} (he : e < 96) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |rEProb ^ e * vnAccProb u - Real.exp (-((e : ℝ) + u))| ≤ (2 : ℝ) ^ (-120 : ℤ) := by
  have ⟨hre_gt, hre_le, hre0, _, _⟩ := rEProb_bounds
  have ⟨hvn_third, _, hvn1, hvn_abs⟩ := vnAccProb_bounds hu0 hu1
  have hvn0 : 0 ≤ vnAccProb u := by linarith only [hvn_third]
  have he1_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp_add : Real.exp (-((e : ℝ) + u)) = (Real.exp (-1)) ^ e * Real.exp (-u) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hpow_diff : |(Real.exp (-1)) ^ e - rEProb ^ e| ≤ (e : ℝ) * (2 : ℝ) ^ (-128 : ℤ) := by
    have hstep : ∀ n : ℕ, (Real.exp (-1)) ^ n - rEProb ^ n ≤ (n : ℝ) * (2 : ℝ) ^ (-128 : ℤ) := by
      intro n; induction n with
      | zero => simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
      | succ n ihn =>
        rw [show (Real.exp (-1)) ^ (n + 1) - rEProb ^ (n + 1) =
            Real.exp (-1) * ((Real.exp (-1)) ^ n - rEProb ^ n) + (Real.exp (-1) - rEProb) * rEProb ^ n by rw [pow_succ', pow_succ']; ring,
            Nat.cast_succ, add_mul, one_mul]
        have h1 : Real.exp (-1) * ((Real.exp (-1)) ^ n - rEProb ^ n) ≤ (Real.exp (-1)) ^ n - rEProb ^ n :=
          mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ hre0 hre_le n)) he1_le1
        have h2 : (Real.exp (-1) - rEProb) * rEProb ^ n ≤ (2 : ℝ) ^ (-128 : ℤ) :=
          (mul_le_of_le_one_right (by linarith only [hre_le]) (pow_le_one₀ hre0 (le_trans hre_le he1_le1))).trans (by linarith only [hre_gt])
        linarith only [h1, ihn, h2]
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hre0 hre_le e))]; exact hstep e
  rw [hexp_add, show rEProb ^ e * vnAccProb u - (Real.exp (-1)) ^ e * Real.exp (-u) =
      (rEProb ^ e - (Real.exp (-1)) ^ e) * vnAccProb u + (Real.exp (-1)) ^ e * (vnAccProb u - Real.exp (-u)) by ring]
  have h1 := abs_add_le ((rEProb ^ e - (Real.exp (-1)) ^ e) * vnAccProb u) ((Real.exp (-1)) ^ e * (vnAccProb u - Real.exp (-u)))
  rw [abs_mul, abs_mul, abs_sub_comm (rEProb ^ e), abs_sub_comm (vnAccProb u),
      abs_of_nonneg hvn0, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le e)] at h1
  have hterm1 : |(Real.exp (-1)) ^ e - rEProb ^ e| * vnAccProb u ≤ 96 * (2 : ℝ) ^ (-128 : ℤ) :=
    (mul_le_of_le_one_right (abs_nonneg _) hvn1).trans (hpow_diff.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he.le) (by positivity)))
  have hterm2 : (Real.exp (-1)) ^ e * |Real.exp (-u) - vnAccProb u| ≤ (2 : ℝ) ^ (-290 : ℤ) :=
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (Real.exp_pos _).le he1_le1)).trans hvn_abs
  have h290 : (2 : ℝ) ^ (-290 : ℤ) ≤ (2 : ℝ) ^ (-128 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h97 : (97 : ℝ) * (2 : ℝ) ^ (-128 : ℤ) ≤ (2 : ℝ) ^ (-120 : ℤ) := by
    rw [show (-120 : ℤ) = (-128 : ℤ) + 8 by rfl, zpow_add₀ (by norm_num), mul_comm ((2 : ℝ) ^ (-128 : ℤ))]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [h1, hterm1, hterm2, h290, h97]

/-- Exact average acceptance probability over `(w0, w2) ∈ (BitVec 64)^2` for `klein1DModel`. -/
noncomputable def actual1DPAcc (p : KleinCoordParam) (c_fp : ℕ) (z_base : ℤ) : ℝ :=
  (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
    if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
      rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
        vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64)
    else 0) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64)

theorem actual1DPAcc_ge_3929 {p : KleinCoordParam} (hp : KleinParamDomOk p)
    {c_fp : ℕ} (hcfp : c_fp < 2 ^ 46) (z_base : ℤ) :
    (3929 / 10000 : ℝ) ≤ actual1DPAcc p c_fp z_base ∧ actual1DPAcc p c_fp z_base ≤ 1 := by
  obtain ⟨σ, hσ, hinv, hα_lo, hα_hi, hcMax_lo2, hcMax_hi⟩ := hp
  have hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) ≤ p.cMaxFp.toNat := by omega
  have hσ_pos : 0 < σ := by linarith only [hσ]
  have ⟨_, _, hre0, _, hre37⟩ := rEProb_bounds
  have hre1 : rEProb ≤ 1 := le_trans hre37 (by norm_num)
  have hle1 : actual1DPAcc p c_fp z_base ≤ 1 := by
    unfold actual1DPAcc; rw [div_le_one (by positivity)]
    calc (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, _)
        ≤ ∑ _w0 : BitVec 64, ∑ _w2 : BitVec 64, (1 : ℝ) :=
          Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w2 _ => by
            split_ifs
            · have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
              have hu1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := by
                rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
              exact (mul_le_of_le_one_right (pow_nonneg hre0 _) (vnAccProb_bounds (by positivity) hu1).2.2.1).trans (pow_le_one₀ hre0 hre1)
            · exact zero_le_one
      _ = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 := by simp only [Finset.sum_const, card_bv64, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hideal_eq : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
        if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
          Real.exp (-(((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) +
            ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64))
        else 0) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) = quantPAcc σ p.m_j p.cMaxFp.toNat c_fp := by
    let S : Finset (Bool × ℕ × Fin (2 ^ p.m_j)) := Finset.univ ×ˢ (Finset.range 24 ×ˢ Finset.univ)
    have hquant_fin : quantPAcc σ p.m_j p.cMaxFp.toNat c_fp = ∑ x ∈ S, quantAcceptWeight σ p.m_j p.cMaxFp.toNat c_fp x := by
      unfold quantPAcc
      rw [tsum_eq_sum (s := S) fun x hx => by
        unfold quantAcceptWeight
        have hgt : ¬(x.2.1 ≤ 23) := fun hle => hx (by simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]; omega)
        simp only [hgt, false_and, ↓reduceIte]]
    rw [hquant_fin]
    have hS_eq : ∑ x ∈ S, quantAcceptWeight σ p.m_j p.cMaxFp.toNat c_fp x =
        ∑ G ∈ Finset.range 24, ∑ sBit : Bool, ∑ r : Fin (2 ^ p.m_j), quantAcceptWeight σ p.m_j p.cMaxFp.toNat c_fp (sBit, G, r) := by
      dsimp only [S]; rw [Finset.sum_product]; simp_rw [Finset.sum_product]; rw [Finset.sum_comm]
    rw [hS_eq]
    have h1 : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
        if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
          Real.exp (-(((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) + ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64))
        else 0) =
        ∑ G ∈ Finset.range 24, ∑ w0 ∈ Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = G),
          ∑ sBit : Bool, ∑ r : Fin (2 ^ p.m_j),
            ∑ w2 ∈ Finset.univ.filter (fun w2 : BitVec 64 => decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ p.m_j = r.val),
              if quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r < 96 then Real.exp (-quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r) else 0 := by
      rw [← Finset.sum_filter_of_ne (p := fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0) fun w0 _ hne h0 =>
            hne (Finset.sum_eq_zero fun _ _ => by simp only [h0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]),
          ← Finset.sum_fiberwise_of_maps_to (g := ctz24) (t := Finset.range 24)
            fun w hw => Finset.mem_range.mpr (ctzNat_lt (Finset.mem_filter.mp hw).2)]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [show (Finset.univ.filter fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0).filter (fun w => ctz24 w = G) =
            Finset.univ.filter fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = G by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
      refine Finset.sum_congr rfl fun w0 hw0 => ?_
      have ⟨hw0_ne, hw0_G⟩ := (Finset.mem_filter.mp hw0).2
      let key : BitVec 64 → Bool × Fin (2 ^ p.m_j) := fun w2 =>
        (decide (w2.toNat % 2 = 1), ⟨(w2.toNat / 2) % 2 ^ p.m_j, Nat.mod_lt _ (by positivity)⟩)
      rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun sBit _ => Finset.sum_congr rfl fun r _ => ?_
      rw [show Finset.univ.filter (fun w2 : BitVec 64 => key w2 = (sBit, r)) =
            Finset.univ.filter (fun w2 : BitVec 64 => decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ p.m_j = r.val) by
          ext w2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq, Fin.ext_iff]]
      refine Finset.sum_congr rfl fun w2 hw2 => ?_
      have ⟨hsb, hr⟩ := (Finset.mem_filter.mp hw2).2
      have hqe := (kleinProposalEval_eq_quantExp hσ hcfp hinv hcMax_lo2 z_base w0 w2 hw0_ne).2.2
      have hq_eq : ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) +
          ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 = quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r := by
        rw [show (⟨(w2.toNat / 2) % 2 ^ p.m_j, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ p.m_j)) = r from Fin.ext hr] at hqe
        have hGeq : (kleinProposalEval p c_fp z_base w0 w2).G = G := hw0_G
        have hSeq : (kleinProposalEval p c_fp z_base w0 w2).sBit = sBit := hsb
        rwa [hGeq, hSeq] at hqe
      have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have hfrac0 : 0 ≤ ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 := by positivity
      have hfrac1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hp64
      have hiff96 : (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 ↔ quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r < 96 := by
        rw [← hq_eq]
        exact ⟨fun hlt => by have h95 : ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) ≤ 95 := by exact_mod_cast (show _ ≤ 95 by omega)
                             linarith only [h95, hfrac1],
               fun hlt => by exact_mod_cast (show ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) < 96 by linarith only [hlt, hfrac0])⟩
      simp only [hw0_ne, ne_eq, not_false_eq_true, true_and, hiff96, hq_eq]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.sum_const, ctz24_prob_card.2 G (Finset.mem_range.mp hG), nsmul_eq_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun sBit _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_const, w2_proposal_prob_card p.hm_j sBit r.isLt, nsmul_eq_mul]
    unfold quantAcceptWeight proposalProb
    have hG24 := Finset.mem_range.mp hG
    simp only [show G ≤ 23 by omega, true_and]
    split_ifs
    · have hpow_G : (2 : ℝ) ^ (63 - G) * (2 : ℝ) ^ (63 - p.m_j) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) =
          1 / (4 * (2 : ℝ) ^ p.m_j) * (1 / 2 : ℝ) ^ G := by
        have h1 : (2 : ℝ) ^ (63 - G) = (2 : ℝ) ^ 63 / (2 : ℝ) ^ G :=
          eq_div_of_mul_eq (by positivity) (by rw [← pow_add, show 63 - G + G = 63 by omega])
        have h2 : (2 : ℝ) ^ (63 - p.m_j) = (2 : ℝ) ^ 63 / (2 : ℝ) ^ p.m_j :=
          eq_div_of_mul_eq (by positivity) (by rw [← pow_add, show 63 - p.m_j + p.m_j = 63 by have := p.hm_j; omega])
        rw [h1, h2, one_div_pow, show (2 : ℝ) ^ 64 = 2 * (2 : ℝ) ^ 63 by norm_num]
        field_simp [(by positivity : (2 : ℝ) ^ 63 ≠ 0), (by positivity : (2 : ℝ) ^ G ≠ 0), (by positivity : (2 : ℝ) ^ p.m_j ≠ 0)]
        ring
      push_cast; rw [← mul_assoc, mul_div_right_comm, hpow_G]
    · simp only [mul_zero, zero_div]
  have hdiff_le : quantPAcc σ p.m_j p.cMaxFp.toNat c_fp - actual1DPAcc p c_fp z_base ≤ (2 : ℝ) ^ (-120 : ℤ) := by
    rw [← hideal_eq]; unfold actual1DPAcc
    rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ (by positivity)]
    calc (∑ w0 : BitVec 64, ((∑ w2 : BitVec 64, _) - (∑ w2 : BitVec 64, _)))
        = ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (_ - _) := Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ _w0 : BitVec 64, ∑ _w2 : BitVec 64, (2 : ℝ) ^ (-120 : ℤ) :=
          Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w2 _ => by
            split_ifs with h
            · have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
              have hu1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := by
                rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
              have hab := (abs_le.mp (rE_vnAccProb_approx h.2 (by positivity) hu1)).1
              linarith only [hab]
            · simp only [sub_self]; positivity
      _ = (2 : ℝ) ^ (-120 : ℤ) * ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by
          simp only [Finset.sum_const, card_bv64, nsmul_eq_mul]; push_cast; ring
  have hq_tight : (39295 / 100000 : ℝ) ≤ quantPAcc σ p.m_j p.cMaxFp.toNat c_fp := by
    have hZ := (klein1D_quant_p_acc_and_Z_bounds hσ p.hm_j hcfp hα_lo hα_hi hcMax_lo hcMax_hi).2.2.1
    set D : ℝ := 4 * (2 : ℝ) ^ p.m_j * Real.exp (cMaxOf (alphaOf σ p.m_j))
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hsig_div : σ / D = Real.sqrt (2 * Real.pi) / (4 * alphaOf σ p.m_j * Real.exp (cMaxOf (alphaOf σ p.m_j))) := by
      dsimp only [D]; unfold alphaOf tauOfSigma
      have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      field_simp [hσ_pos.ne', hsq.ne', (Real.exp_pos _).ne', (pow_pos (by norm_num : (0 : ℝ) < 2) p.m_j).ne']
    have hfac_lo : (1 - 2 / 10 ^ 7 : ℝ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) ≤
        (1 - 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))) *
          (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [delta_smooth_le_of_cK hσ]) (by norm_num)) _
    have hdiv_Z : (σ / D) * ((1 - 2 / 10 ^ 7 : ℝ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) ≤
        quantPAcc σ p.m_j p.cMaxFp.toNat c_fp := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos, mul_comm (quantPAcc _ _ _ _) D]
      exact (mul_le_mul_of_nonneg_left hfac_lo hσ_pos.le).trans hZ
    rw [hsig_div] at hdiv_Z
    have hnum : (39295 / 100000 : ℝ) ≤
        (392961 / 1000000 : ℝ) * ((1 - 2 / 10 ^ 7 : ℝ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) := by
      have h55 : (2 : ℝ) ^ (-55 : ℤ) ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h130 : (2 : ℝ) ^ (-130 : ℤ) ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h20 : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 1000000 := by norm_num
      linarith only [h55, h130, h20]
    have hfac_nn : 0 ≤ (1 - 2 / 10 ^ 7 : ℝ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
      have h55 : (2 : ℝ) ^ (-55 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by norm_num) (by omega : (-55 : ℤ) ≤ -1)).trans (by norm_num)
      have h130 : (2 : ℝ) ^ (-130 : ℤ) ≤ 1 / 4 := (zpow_le_zpow_right₀ (by norm_num) (by omega : (-130 : ℤ) ≤ -2)).trans (by norm_num)
      linarith only [h55, h130]
    exact le_trans hnum (le_trans (mul_le_mul_of_nonneg_right (envelope_factor_bounds hα_lo hα_hi).1 hfac_nn) hdiv_Z)
  have h120 : (2 : ℝ) ^ (-120 : ℤ) ≤ 5 / 100000 := by
    have h1 : (2 : ℝ) ^ (-120 : ℤ) ≤ (2 : ℝ) ^ (-15 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-15 : ℤ) ≤ 5 / 100000 := by norm_num
    exact h1.trans h2
  refine ⟨?_, hle1⟩
  calc (3929 / 10000 : ℝ) = 39295 / 100000 - 5 / 100000 := by norm_num
    _ ≤ quantPAcc σ p.m_j p.cMaxFp.toNat c_fp - (2 : ℝ) ^ (-120 : ℤ) := sub_le_sub hq_tight h120
    _ ≤ actual1DPAcc p c_fp z_base := by linarith only [hdiff_le]

/-- **Master Single-Coordinate `Klein1D` Tick Domination (`klein1DModel_paddedTickDom`):**
For EVERY valid coordinate parameter `KleinParamDomOk p`, `c_fp < 2^46`, `z_base`, and budget `q`:
`PaddedTickDom klein1DCondDomDist (klein1DModel p c_fp z_base q) q (fun _ => 0) 1`. -/
theorem klein1DModel_paddedTickDom {p : KleinCoordParam} (hp : KleinParamDomOk p)
    {c_fp : ℕ} (hcfp : c_fp < 2 ^ 46) (z_base : ℤ) (q : ℕ) :
    PaddedTickDom klein1DCondDomDist (klein1DModel p c_fp z_base q) q (fun _ => 0) 1 := by
  set dom := klein1DCondDomDist
  set accDom := klein1DAccDomDist
  set rejDom := klein1DRejDomDist
  set stepDom := DiscDist.conv rejDom dom
  set dVnAcc := DiscDist.conv (DiscDist.dirac 2) (compoundDist vnOddExtraDom divStepTickDist)
  set dVnRej := DiscDist.conv (DiscDist.dirac 2) (compoundDist vnEvenExtraDom divStepTickDist)
  set g63 := geom1Dist (63 / 100) (by norm_num) (by norm_num)
  have haccDom_eq : accDom = DiscDist.conv (DiscDist.dirac 5) (DiscDist.conv g63 dVnAcc) := by
    dsimp only [accDom, dVnAcc, g63]; unfold klein1DAccDomDist
    rw [← discDist_conv_dirac_add 5 2, discDist_conv_assoc (DiscDist.dirac 5) (DiscDist.dirac 2),
        ← discDist_conv_assoc (DiscDist.dirac 2), discDist_conv_comm (DiscDist.dirac 2) _, discDist_conv_assoc]
  have hrejDom_eq : rejDom = DiscDist.conv (DiscDist.dirac 5) (DiscDist.conv g63 dVnRej) := by
    dsimp only [rejDom, dVnRej, g63]; unfold klein1DRejDomDist
    rw [← discDist_conv_dirac_add 5 2, discDist_conv_assoc (DiscDist.dirac 5) (DiscDist.dirac 2),
        ← discDist_conv_assoc (DiscDist.dirac 2), discDist_conv_comm (DiscDist.dirac 2) _, discDist_conv_assoc]
  have hdom_tail_eq : ∀ q0 B : ℕ,
      topLintegral (klein1DModel p c_fp z_base q0) (fun r => if B < q0 - r.2 then 1 else 0) ≤ ENNReal.ofReal (dom.tail B) := by
    intro q0; induction q0 using Nat.strong_induction_on with
    | ind q0 ih =>
      intro B; unfold klein1DModel
      by_cases hq5 : q0 < 5
      · simp only [hq5, ↓reduceDIte, topLintegral_pure, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
      · simp only [hq5, ↓reduceDIte]
        by_cases hB5 : B < 5
        · have h1A : accDom.tail B = 1 := by rw [haccDom_eq, ← convTail_tail, convTail_dirac]; simp only [hB5, ↓reduceIte]
          have h1S : stepDom.tail B = 1 := by
            dsimp only [stepDom]; rw [hrejDom_eq, discDist_conv_assoc, ← convTail_tail, convTail_dirac]; simp only [hB5, ↓reduceIte]
          have h1D : dom.tail B = 1 := by dsimp only [dom]; rw [klein1DCondDomDist_renewal B, h1A, h1S]; ring
          rw [h1D, ENNReal.ofReal_one]; exact topLintegral_le_one _ fun _ => by split_ifs <;> norm_num
        · let φAcc : ℕ → ℝ := fun e => if B - 5 < e then 1 else dVnAcc.tail (B - 5 - e)
          let φRej : ℕ → ℝ := fun e => if B - 5 < e then 1 else (DiscDist.conv dVnRej dom).tail (B - 5 - e)
          have hφ_mono : ∀ d : DiscDist, ∀ t, (if B - 5 < t then (1 : ℝ) else d.tail (B - 5 - t)) ≤
              if B - 5 < t + 1 then 1 else d.tail (B - 5 - (t + 1)) := fun d t => by
            by_cases h1 : B - 5 < t
            · simp only [h1, show B - 5 < t + 1 by omega, ↓reduceIte, le_refl]
            · by_cases h2 : B - 5 < t + 1
              · simp only [h1, h2, ↓reduceIte]; exact d.tail_le_one _
              · simp only [h1, h2, ↓reduceIte]; exact d.tail_antitone (by omega)
          have hstepDom_eq : (∑' n : ℕ, φRej n * g63.pmf n) = stepDom.tail B := by
            dsimp only [stepDom]; rw [hrejDom_eq, discDist_conv_assoc, discDist_conv_assoc, ← convTail_tail, convTail_dirac]
            simp only [hB5, ↓reduceIte, DiscDist.tail_conv_eq g63 (DiscDist.conv dVnRej dom) (B - 5)]; rfl
          have haccDom_tail_eq : (∑' n : ℕ, φAcc n * g63.pmf n) = accDom.tail B := by
            rw [haccDom_eq, ← convTail_tail, convTail_dirac]
            simp only [hB5, ↓reduceIte, DiscDist.tail_conv_eq g63 dVnAcc (B - 5)]; rfl
          have hrec_bound : ∀ q' : ℕ, q' ≤ q0 - 5 →
              topLintegral (klein1DModel p c_fp z_base q') (fun r => if B < q0 - r.2 then 1 else 0) ≤
                ENNReal.ofReal (if B < q0 - q' then 1 else dom.tail (B - (q0 - q'))) := fun q' hq' => by
            by_cases hBq : B < q0 - q'
            · simp only [hBq, ↓reduceIte, ENNReal.ofReal_one]; exact topLintegral_le_one _ fun _ => by split_ifs <;> norm_num
            · simp only [hBq, ↓reduceIte]
              refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (ih q' (by omega) (B - (q0 - q')))
              have hr2 := (klein1DModel_support p c_fp z_base q' r hr).1
              simp only [show B < q0 - r.2 ↔ B - (q0 - q') < q' - r.2 by omega, le_refl]
          have hdom5_le_step : dom.tail (B - 5) ≤ stepDom.tail B := by
            have h1 : dom.tail (B - 5) ≤ (DiscDist.conv (DiscDist.dirac 5) dom).tail B := by
              rw [← convTail_tail, convTail_dirac]; simp only [hB5, ↓reduceIte, le_refl]
            exact h1.trans (discDist_conv_mono_stochDom (by rw [hrejDom_eq]; exact discDist_stochDom_conv_left _ _)
              (DiscDist.stochDom_refl dom) B)
          let accW : BitVec 64 → BitVec 64 → ℝ := fun w0 w2 =>
            if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
              rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
                vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64) else 0
          have ⟨_, _, hre0, hre3679, hre37⟩ := rEProb_bounds
          have hre1 : rEProb ≤ 1 := le_trans hre37 (by norm_num)
          have haccW_bounds : ∀ w0 w2, 0 ≤ accW w0 w2 ∧ accW w0 w2 ≤ 1 := fun w0 w2 => by
            dsimp only [accW]; split_ifs
            · have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
              have hu1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := by
                rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
              have hvn := vnAccProb_bounds (by positivity) hu1
              exact ⟨mul_nonneg (pow_nonneg hre0 _) (by linarith only [hvn.1]),
                (mul_le_of_le_one_right (pow_nonneg hre0 _) hvn.2.2.1).trans (pow_le_one₀ hre0 hre1)⟩
            · exact ⟨le_rfl, zero_le_one⟩
          let cellBound : BitVec 64 → BitVec 64 → ℝ := fun w0 w2 =>
            accW w0 w2 * φAcc (kleinProposalEval p c_fp z_base w0 w2).eInt + (1 - accW w0 w2) * stepDom.tail B
          have hcell_nn : ∀ w0 w2, 0 ≤ cellBound w0 w2 := fun w0 w2 =>
            add_nonneg (mul_nonneg (haccW_bounds w0 w2).1 (by dsimp only [φAcc]; split_ifs <;> [exact zero_le_one; exact dVnAcc.tail_nonneg _]))
              (mul_nonneg (by linarith only [(haccW_bounds w0 w2).2]) (stepDom.tail_nonneg B))
          refine (topLintegral_bind_le _ _ _
            (fun w0 => (∑ w2 : BitVec 64, cellBound w0 w2) / (2 : ℝ) ^ 64) fun w0 _ => by
            by_cases hw0 : w0.toNat % 2 ^ 24 = 0
            · simp only [hw0, ↓reduceIte]
              refine (hrec_bound (q0 - 5) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
              simp only [show q0 - (q0 - 5) = 5 by omega, hB5, ↓reduceIte]
              have hcell0 : ∀ w2 : BitVec 64, cellBound w0 w2 = stepDom.tail B := fun w2 => by
                dsimp only [cellBound, accW]; simp only [hw0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
              simp_rw [hcell0]; rw [Finset.sum_const, card_bv64, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
              exact hdom5_le_step
            · simp only [hw0, ↓reduceIte]
              refine (topLintegral_bind_le _ _ _
                (fun w2 => cellBound w0 w2) fun w2 _ => by
                  by_cases he96 : 96 ≤ (kleinProposalEval p c_fp z_base w0 w2).eInt
                  · simp only [he96, ↓reduceIte]
                    refine (hrec_bound (q0 - 5) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
                    simp only [show q0 - (q0 - 5) = 5 by omega, hB5, ↓reduceIte]
                    have hc0 : cellBound w0 w2 = stepDom.tail B := by
                      dsimp only [cellBound, accW]
                      simp only [show ¬((kleinProposalEval p c_fp z_base w0 w2).eInt < 96) by omega, and_false, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
                    rw [hc0]; exact hdom5_le_step
                  · simp only [he96, ↓reduceIte]
                    set prop := kleinProposalEval p c_fp z_base w0 w2
                    have hp64 : prop.pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
                    set u : ℝ := (prop.pFrac : ℝ) / (2 : ℝ) ^ 64
                    have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
                    have hvn := vnAccProb_bounds (by dsimp only [u]; positivity) hu1
                    have hvn0 : 0 ≤ vnAccProb u := by linarith only [hvn.1]
                    let fVn : ℕ → ℝ := fun t => vnAccProb u * dVnAcc.tail t + (1 - vnAccProb u) * (DiscDist.conv dVnRej dom).tail t
                    have hfVn : IsTailFn fVn := isTailFn_convex hvn0 (by linarith only [hvn.2.2.1]) (by ring) (isTailFn_tail dVnAcc) (isTailFn_tail _)
                    refine ((topLintegral_bind_le _ _ _
                      (optBoolTickVal (q0 - 5) (B - 5) fVn dom.tail) fun re hre => by
                        have hre_le : re.2 ≤ q0 - 5 := klein1DBernE_q_le prop.eInt (q0 - 5) re hre
                        cases h1 : re.1 with
                        | none => rw [topLintegral_pure]; apply ENNReal.ofReal_le_ofReal
                                  simp only [optBoolTickVal, h1, show B < q0 - re.2 ↔ B - 5 < (q0 - 5) - re.2 by omega, le_refl]
                        | some b =>
                          cases b with
                          | false =>
                            rw [Nat.min_eq_left hre_le]
                            refine (hrec_bound re.2 hre_le).trans (ENNReal.ofReal_le_ofReal ?_)
                            simp only [optBoolTickVal, h1, show B < q0 - re.2 ↔ B - 5 < (q0 - 5) - re.2 by omega,
                              show B - (q0 - re.2) = B - 5 - ((q0 - 5) - re.2) by omega, le_refl]
                          | true =>
                            rw [Nat.min_eq_left hre_le]
                            by_cases hBre : B - 5 < (q0 - 5) - re.2
                            · simp only [optBoolTickVal, hBre, ↓reduceIte, ENNReal.ofReal_one]
                              exact topLintegral_le_one _ fun _ => by split_ifs <;> norm_num
                            · simp only [optBoolTickVal, hBre, h1, ↓reduceIte]
                              set B' := B - 5 - ((q0 - 5) - re.2)
                              refine ((topLintegral_bind_le _ _ _
                                (optBoolTickVal re.2 B' (fun _ => 0) dom.tail) fun rvn hrvn => by
                                  have hrvn_le : rvn.2 ≤ re.2 := klein1DVN_q_le prop.pFrac re.2 1 rvn hrvn
                                  have hiff : B < q0 - rvn.2 ↔ B' < re.2 - rvn.2 := by dsimp only [B']; omega
                                  have hsub : B - (q0 - rvn.2) = B' - (re.2 - rvn.2) := by dsimp only [B']; omega
                                  cases h2 : rvn.1 with
                                  | none => rw [topLintegral_pure]; simp only [optBoolTickVal, h2, hiff, le_refl]
                                  | some bvn =>
                                    cases bvn with
                                    | false =>
                                      rw [show min rvn.2 (q0 - 5) = rvn.2 by omega]
                                      refine (hrec_bound rvn.2 (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
                                      simp only [optBoolTickVal, h2, hiff, hsub, le_refl]
                                    | true =>
                                      have hpure : topLintegral (if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then
                                          pure (some prop.zCand, rvn.2) else pure (none, rvn.2)) (fun r => if B < q0 - r.2 then 1 else 0) =
                                          ENNReal.ofReal (if B < q0 - rvn.2 then 1 else 0) := by
                                        by_cases hzc : -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56
                                        · rw [ite_eq_left_iff.mpr fun h => absurd hzc h, topLintegral_pure]
                                        · rw [ite_eq_right_iff.mpr fun h => absurd h hzc, topLintegral_pure]
                                      rw [hpure]; simp only [optBoolTickVal, h2, hiff, le_refl]).trans
                                (klein1DVN_one_dom hp64 isTailFn_zero (isTailFn_tail dom) re.2 B')).trans (ENNReal.ofReal_le_ofReal ?_)
                              have h0eq : convTail dVnAcc (fun _ => 0) B' = dVnAcc.tail B' := by
                                rw [show (fun _ : ℕ => (0 : ℝ)) = (DiscDist.dirac 0).tail by funext t; rw [discDist_tail_dirac]; simp only [Nat.not_lt_zero, ↓reduceIte],
                                    convTail_tail, discDist_conv_dirac_zero_right]
                              dsimp only [fVn]; rw [h0eq, convTail_tail]).trans
                      (klein1DBernE_dom hfVn (isTailFn_tail dom) prop.eInt (q0 - 5) (B - 5))).trans (ENNReal.ofReal_le_ofReal ?_)
                    have hsplit_e : rEProb ^ prop.eInt * (if B - 5 < prop.eInt then 1 else fVn (B - 5 - prop.eInt)) =
                        (rEProb ^ prop.eInt * vnAccProb u) * φAcc prop.eInt + (rEProb ^ prop.eInt * (1 - vnAccProb u)) * φRej prop.eInt := by
                      dsimp only [fVn, φAcc, φRej]; split_ifs <;> ring
                    rw [hsplit_e]
                    have hsum_le : (∑ k ∈ Finset.range prop.eInt, rEProb ^ k * (1 - rEProb) * (if B - 5 < k + 1 then (1 : ℝ) else dom.tail (B - 5 - (k + 1)))) ≤
                        ∑ k ∈ Finset.range prop.eInt, rEProb ^ k * (1 - rEProb) * φRej (k + 1) :=
                      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                        (by dsimp only [φRej]; split_ifs <;> [exact le_rfl; exact discDist_stochDom_conv_right dom dVnRej _])
                        (mul_nonneg (pow_nonneg hre0 k) (by linarith only [hre1]))
                    have hrej_dom := bernE_rej_dom prop.eInt hvn0 hvn.2.2.1 (hφ_mono (DiscDist.conv dVnRej dom))
                      ⟨1, fun _ => by split_ifs <;> [exact le_rfl; exact (DiscDist.conv dVnRej dom).tail_le_one _]⟩
                    rw [hstepDom_eq] at hrej_dom
                    have haccW_eq : accW w0 w2 = rEProb ^ prop.eInt * vnAccProb u := by
                      have he96' : (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 := by dsimp only [prop] at he96; omega
                      dsimp only [accW, u, prop]
                      simp only [hw0, ne_eq, not_false_eq_true, he96', and_self, ↓reduceIte]
                    dsimp only [cellBound]; rw [haccW_eq]; linarith only [hsum_le, hrej_dom]).trans ?_
              exact le_of_eq (topLintegral_bv64_ofReal _ fun w2 => hcell_nn w0 w2)).trans ?_
          rw [topLintegral_bv64_ofReal _ fun w0 => div_nonneg (Finset.sum_nonneg fun w2 _ => hcell_nn w0 w2) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          set pAcc := actual1DPAcc p c_fp z_base
          obtain ⟨hpAcc_lo, _⟩ := actual1DPAcc_ge_3929 hp hcfp z_base
          have havg_split : (∑ w0 : BitVec 64, (∑ w2 : BitVec 64, cellBound w0 w2) / (2 : ℝ) ^ 64) / (2 : ℝ) ^ 64 =
              (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * φAcc (kleinProposalEval p c_fp z_base w0 w2).eInt) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) +
              (1 - pAcc) * stepDom.tail B := by
            rw [← Finset.sum_div, div_div]
            have hsum_cell : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, cellBound w0 w2) =
                (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * φAcc (kleinProposalEval p c_fp z_base w0 w2).eInt) +
                (((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) - ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2) * stepDom.tail B := by
              simp_rw [show ∀ w0 : BitVec 64, (∑ w2 : BitVec 64, cellBound w0 w2) =
                (∑ w2 : BitVec 64, accW w0 w2 * φAcc (kleinProposalEval p c_fp z_base w0 w2).eInt) +
                (∑ w2 : BitVec 64, (1 - accW w0 w2) * stepDom.tail B) from fun _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
              refine congrArg (_ + ·) ?_
              rw [show (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2) * stepDom.tail B) =
                  (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2)) * stepDom.tail B by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm]
              refine congrArg (· * stepDom.tail B) ?_
              have hsub_sum : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2)) =
                  (∑ _w0 : BitVec 64, ∑ _w2 : BitVec 64, (1 : ℝ)) - ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 := by
                rw [Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _, Finset.sum_sub_distrib]
              rw [hsub_sum, Finset.sum_const, Finset.sum_const, card_bv64, nsmul_eq_mul, nsmul_eq_mul, mul_one,
                  Nat.cast_pow, Nat.cast_ofNat]
            have htail_div : ((((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) - ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2) * stepDom.tail B) /
                  ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) = (1 - pAcc) * stepDom.tail B := by
              dsimp only [pAcc, actual1DPAcc, accW]; rw [mul_div_right_comm, sub_div, div_self (by positivity)]
            rw [hsum_cell, add_div, htail_div]
          rw [havg_split]
          have hacc_dom : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * φAcc (kleinProposalEval p c_fp z_base w0 w2).eInt) /
                ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) ≤ pAcc * accDom.tail B := by
            let wE : ℕ → ℝ := fun e => (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
              if (kleinProposalEval p c_fp z_base w0 w2).eInt = e then accW w0 w2 else 0) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64)
            have hwE_nn : ∀ e < 96, 0 ≤ wE e := fun _ _ => div_nonneg (Finset.sum_nonneg fun w0 _ =>
              Finset.sum_nonneg fun w2 _ => by split_ifs <;> [exact (haccW_bounds w0 w2).1; exact le_rfl]) (by positivity)
            have hwE_sum_fn : ∀ F : ℕ → ℝ, (∑ e ∈ Finset.range 96, wE e * F e) =
                (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * F (kleinProposalEval p c_fp z_base w0 w2).eInt) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := fun F => by
              dsimp only [wE]; simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div]; refine congrArg (· / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64)) ?_
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w0 _ => ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w2 _ => ?_
              by_cases he : (kleinProposalEval p c_fp z_base w0 w2).eInt < 96
              · rw [Finset.sum_eq_single (kleinProposalEval p c_fp z_base w0 w2).eInt
                  (fun e _ hne => by simp only [Ne.symm hne, ↓reduceIte, zero_mul])
                  (fun hm => absurd (Finset.mem_range.mpr he) hm)]; simp only [↓reduceIte]
              · have h0 : accW w0 w2 = 0 := by dsimp only [accW]; simp only [he, and_false, ↓reduceIte]
                rw [h0, zero_mul]
                exact Finset.sum_eq_zero fun e he' => by
                  have := Finset.mem_range.mp he'; simp only [show (kleinProposalEval p c_fp z_base w0 w2).eInt ≠ e by omega, ↓reduceIte, zero_mul]
            have hwE_W : (∑ e ∈ Finset.range 96, wE e) = pAcc := by have h := hwE_sum_fn (fun _ => 1); simp only [mul_one] at h; exact h
            have hwE_tail : ∀ t : ℕ, (∑ e ∈ Finset.range 96, if t < e then wE e else 0) ≤ pAcc * g63.tail t := fun t => by
              dsimp only [g63]; rw [geom1Dist_tail (by norm_num) (by norm_num) t, show (1 : ℝ) - 63 / 100 = 37 / 100 by norm_num]
              have hsum_t : (∑ e ∈ Finset.range 96, if t < e then wE e else 0) =
                  (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, if t < (kleinProposalEval p c_fp z_base w0 w2).eInt then accW w0 w2 else 0) /
                  ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by
                have hcongr : (∑ e ∈ Finset.range 96, if t < e then wE e else 0) =
                    ∑ e ∈ Finset.range 96, wE e * (if t < e then (1 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
                have hnum_eq : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * (if t < (kleinProposalEval p c_fp z_base w0 w2).eInt then (1 : ℝ) else 0)) =
                    (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, if t < (kleinProposalEval p c_fp z_base w0 w2).eInt then accW w0 w2 else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
                rw [hcongr, hwE_sum_fn, hnum_eq]
              rw [hsum_t]
              have havg_le : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, if t < (kleinProposalEval p c_fp z_base w0 w2).eInt then accW w0 w2 else 0) /
                  ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) ≤ rEProb ^ (t + 1) := by
                rw [div_le_iff₀ (by positivity)]
                calc (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, _)
                    ≤ ∑ _w0 : BitVec 64, ∑ _w2 : BitVec 64, rEProb ^ (t + 1) :=
                      Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w2 _ => by
                        split_ifs with hte
                        · dsimp only [accW]; split_ifs
                          · have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
                            have hu1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := by
                              rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
                            exact (mul_le_of_le_one_right (pow_nonneg hre0 _) (vnAccProb_bounds (by positivity) hu1).2.2.1).trans
                              (pow_le_pow_of_le_one hre0 hre1 (by omega))
                          · exact pow_nonneg hre0 _
                        · exact pow_nonneg hre0 _
                  _ = rEProb ^ (t + 1) * ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by
                      simp only [Finset.sum_const, card_bv64, nsmul_eq_mul]; push_cast; ring
              calc _ ≤ rEProb ^ (t + 1) := havg_le
                _ = rEProb * rEProb ^ t := pow_succ' rEProb t
                _ ≤ (3679 / 10000 : ℝ) * (37 / 100 : ℝ) ^ t :=
                    mul_le_mul hre3679 (pow_le_pow_left₀ hre0 hre37 t) (pow_nonneg hre0 t) (by norm_num)
                _ ≤ pAcc * (37 / 100 : ℝ) ^ t := mul_le_mul_of_nonneg_right (by linarith only [hpAcc_lo]) (by positivity)
            rw [← hwE_sum_fn φAcc, ← haccDom_tail_eq]
            exact finite_abel_dom hwE_nn hwE_W hwE_tail (hφ_mono dVnAcc)
              ⟨1, fun _ => by dsimp only [φAcc]; split_ifs <;> [exact le_rfl; exact dVnAcc.tail_le_one _]⟩
          have hmon : pAcc * accDom.tail B + (1 - pAcc) * stepDom.tail B ≤
              (3929 / 10000 : ℝ) * accDom.tail B + (1 - 3929 / 10000 : ℝ) * stepDom.tail B := by
            have hd : ((3929 / 10000 : ℝ) * accDom.tail B + (1 - 3929 / 10000 : ℝ) * stepDom.tail B) -
                (pAcc * accDom.tail B + (1 - pAcc) * stepDom.tail B) = (pAcc - 3929 / 10000) * (stepDom.tail B - accDom.tail B) := by ring
            have hnn : 0 ≤ (pAcc - 3929 / 10000) * (stepDom.tail B - accDom.tail B) :=
              mul_nonneg (by linarith only [hpAcc_lo]) (by linarith only [klein1DAccDomDist_stochDom_step B])
            linarith only [hd, hnn]
          have hren : dom.tail B = (3929 / 10000 : ℝ) * accDom.tail B + (1 - 3929 / 10000 : ℝ) * stepDom.tail B :=
            klein1DCondDomDist_renewal B
          linarith only [hacc_dom, hmon, hren]
  refine ⟨fun r hr => (klein1DModel_support p c_fp z_base q r hr).1, fun B => ?_⟩
  have h1 : (DiscDist.iidSum 1 klein1DCondDomDist).tail B = klein1DCondDomDist.tail B := by
    change (DiscDist.conv klein1DCondDomDist (DiscDist.dirac 0)).tail B = _; rw [discDist_conv_dirac_zero_right]
  have hzero : ∀ t : ℕ, (DiscDist.iidSum 0 klein1DCondDomDist).tail t = 0 := fun t => by
    change (DiscDist.dirac 0).tail t = 0; rw [discDist_tail_dirac]; simp only [Nat.not_lt_zero, ↓reduceIte]
  rw [h1]
  change topLintegral (klein1DModel p c_fp z_base q)
      (fun r => if B < q - r.2 then (1 : ℝ) else (DiscDist.iidSum 0 klein1DCondDomDist).tail (B - (q - r.2))) ≤ _
  simp only [hzero]
  exact hdom_tail_eq q B

/-- **Coordinate-Loop `PaddedTickDom` Lifting (`kleinNDCoordLoop_paddedTickDom`):** -/
theorem kleinNDCoordLoop_paddedTickDom {m : ℕ} (M : ℕ → ℕ → ℤ)
    (params : ℕ → KleinCoordParam)
    (hparams : ∀ j, j < m → KleinParamDomOk (params j)) :
    ∀ (rem : ℕ), rem ≤ m → ∀ (zSuff : List ℤ) (q : ℕ),
      PaddedTickDom klein1DCondDomDist (kleinNDCoordLoop m M params rem zSuff q) q (fun _ => 0) rem := by
  intro rem; induction rem with
  | zero => intro _ zSuff q; unfold kleinNDCoordLoop; exact paddedTickDom_pure_const klein1DCondDomDist (some zSuff) q 0
  | succ rem ih =>
    intro hrem zSuff q; unfold kleinNDCoordLoop; dsimp only
    set acc : ℤ := ∑ t ∈ Finset.range (m - 1 - rem), M (rem + 1 + t) rem * zSuff.getD t 0
    set z_base : ℤ := acc / (2 ^ 126 : ℤ)
    set c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
    have hcfp : c_fp < 2 ^ 46 := by
      have hpos : (0 : ℤ) < (2 ^ 126 : ℤ) := by positivity
      have hnn := Int.emod_nonneg acc hpos.ne'
      have hlt := Int.emod_lt_of_pos acc hpos
      have hnat : (acc % (2 ^ 126 : ℤ)).toNat < 2 ^ 46 * 2 ^ 80 := by omega
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 80)).mpr hnat
    have h1 := paddedTickDom_add_const (klein1DModel_paddedTickDom (hparams rem (by omega)) hcfp z_base q) rem
    have h1' : PaddedTickDom klein1DCondDomDist (klein1DModel (params rem) c_fp z_base q) q (fun _ => rem) (rem + 1) := by
      simp only [Nat.zero_add, Nat.add_comm 1 rem] at h1; exact h1
    exact paddedTickDom_bind (c2 := fun o q' => match o with
      | none => pure (none, q')
      | some zj => kleinNDCoordLoop m M params rem (zj :: zSuff) q') h1' fun res _ => by
      cases res.1 with
      | none => exact paddedTickDom_mono (paddedTickDom_pure_const klein1DCondDomDist none res.2 0) (fun _ => le_rfl) (Nat.zero_le rem)
      | some zj => exact ih (by omega) (zj :: zSuff) res.2

/-- **Master `N`-Dimensional `KleinND` Tick Domination (`kleinNDModel_paddedTickDom`):**
For EVERY `m`, `M`, `shift`, `q`, and valid coordinate parameters `∀ j < m, KleinParamDomOk (params j)`:
`PaddedTickDom klein1DCondDomDist (kleinNDModel m M params shift q) q (fun _ => 0) m`. -/
theorem kleinNDModel_paddedTickDom {m shift : ℕ} (M : ℕ → ℕ → ℤ)
    (params : ℕ → KleinCoordParam)
    (hparams : ∀ j, j < m → KleinParamDomOk (params j)) (q : ℕ) :
    PaddedTickDom klein1DCondDomDist (kleinNDModel m M params shift q) q (fun _ => 0) m := by
  unfold kleinNDModel
  exact paddedTickDom_bind (c2 := fun o q' => match o with
    | none => pure (none, q')
    | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : ℤ))), q'))
    (kleinNDCoordLoop_paddedTickDom M params hparams m le_rfl [] q) fun res _ => by
    cases res.1 with
    | none => exact paddedTickDom_pure_const klein1DCondDomDist none res.2 0
    | some _ => exact paddedTickDom_pure_const klein1DCondDomDist _ res.2 0

end Submission.Tower
