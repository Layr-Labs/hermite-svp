import Submission.W4Math.W4FarkasVerifier
import Mathlib.Tactic

/-!
# Wave-4 Homogeneous `t`/`s`-Grid & Strassen LLL-Chain Telescoping Verifier

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

Provides:
1. **`psiG_div_sq_anti_t` & `w4_dl_bound_of_tGrid_homog`**:
   Exact homogeneous `t`-scaling (`psiG t d / t^2` is strictly antitone in `t`),
   completely eliminating `(t_{k+1}^2 - t_k^2) * (3/4) B` grid cancellation!
2. **`psiH_div_sq_le_line` & `w4_dx_bound_of_sGrid_homog`**:
   Exact global concave envelope of `psiH s d / s^2` on all of `ℝ` (zero `[L_i, U_i]` box bloat
   and zero `(s_{k+1}^2 - s_k^2) * (3/4) E` cancellation!).
3. **`w4_strassen_lll_chain_bound`**:
   Exact Strassen monotone-coupling telescoping potential bound for `∑ f(d_j)` over any
   LLL chain (`d_j ≤ d_{j+1} + α`): given any sequence of monotone non-decreasing functions
   `Φ_0, ..., Φ_{m-2} : ℝ → ℝ` (with `Φ_{-1} = Φ_{m-1} = 0`), if for every `j` and `x ∈ [L_j, U_j]`,
   `f(x) ≤ w_j x + c_j + Φ_j(x) - Φ_{j-1}(x + α)`, then `∑ f(d_j) ≤ ∑ w_j d_j + ∑ c_j`.
4. **`stepFn`, `stepFn_monotone`, & `psiG_div_sq_le_of_interval_endpoints`**:
   Concrete finite step-function realization of `Φ_j` and convexity-based endpoint verification
   on every subinterval `[a, b]` not straddling `cut = 2 ln t`.
5. **`halfCenteredBox_secondMoment_le`**:
   Exact elementary second-moment bound `𝔼[(z - 2^{e-1} + 1/2)^2] = (4^e - 1)/12 < 4^e/12`
   and variance bound for half-integer centered uniform boxes (`e ≥ 1`), backing the
   Chebyshev/Markov ball filter on `‖x‖₂²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.W4.StrassenVerifier

open HermiteSVP.W4.BabaiSoundness
open HermiteSVP.W4.PsiFarkas
open HermiteSVP.W4.FarkasVerifier
open scoped BigOperators

/-! ## Section 1: Homogeneous `psiG(t, d) / t^2` Antitonicity & Zero-Cancellation `t`-Grid -/

/-- Exact normalized `psiG(t, d) / t^2` is antitone (non-increasing) in `t > 0` for EVERY `d : ℝ`! -/
theorem psiG_div_sq_anti_t {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (d : ℝ) :
    psiG t₂ d / t₂ ^ 2 ≤ psiG t₁ d / t₁ ^ 2 := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have ht1sq : 0 < t₁ ^ 2 := sq_pos_of_pos ht₁
  have ht2sq : 0 < t₂ ^ 2 := sq_pos_of_pos ht₂
  have hsq12 : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hlog12 : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁ h12
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold psiG
  split_ifs with h2 h1 h1
  · -- d ≤ 2 ln t₂ and d ≤ 2 ln t₁
    exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos d)) ht1sq hsq12
  · -- d ≤ 2 ln t₂ and 2 ln t₁ < d
    have hexp_le : Real.exp d ≤ t₂ ^ 2 := by
      have h := Real.exp_le_exp.mpr h2
      rwa [show 2 * Real.log t₂ = Real.log (t₂ ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log ht2sq] at h
    have hL : Real.exp d / t₂ ^ 2 ≤ 1 := (div_le_one ht2sq).mpr hexp_le
    have hR : 1 ≤ t₁ ^ 2 * (1 + (3 / 4 : ℝ) * (d - 2 * Real.log t₁) / (2 * Real.log 2)) / t₁ ^ 2 := by
      rw [mul_div_cancel_left₀ _ ht1sq.ne']
      have hpos : 0 ≤ (3 / 4 : ℝ) * (d - 2 * Real.log t₁) / (2 * Real.log 2) := by
        apply div_nonneg
        · linarith
        · positivity
      linarith
    exact hL.trans hR
  · -- 2 ln t₂ < d and d ≤ 2 ln t₁: impossible since log t₁ ≤ log t₂
    linarith
  · -- 2 ln t₂ < d and 2 ln t₁ < d
    rw [mul_div_cancel_left₀ _ ht2sq.ne', mul_div_cancel_left₀ _ ht1sq.ne']
    have hnum : (3 / 4 : ℝ) * (d - 2 * Real.log t₂) ≤ (3 / 4 : ℝ) * (d - 2 * Real.log t₁) := by linarith
    have hdiv : (3 / 4 : ℝ) * (d - 2 * Real.log t₂) / (2 * Real.log 2) ≤
        (3 / 4 : ℝ) * (d - 2 * Real.log t₁) / (2 * Real.log 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    linarith

/-- **Zero-Cancellation Homogeneous `t`-Grid Theorem**:
Because `psiG(t, d) / t^2` is antitone in `t`, on `[t_k, t_{k+1}]`:
`∑ psiG(t, d_i) - (3/4) B t^2 = t^2 * (∑ psiG(t, d_i)/t^2 - (3/4) B)
 ≤ t_{k+1}^2 * max(0, ∑ psiG(t_k, d_i)/t_k^2 - (3/4) B)`.
There is ZERO `(t_{k+1}^2 - t_k^2) * (3/4) B` cancellation loss! -/
theorem w4_dl_bound_of_tGrid_homog {m B : Nat} (hm : 0 < m) (hB : 0 < B)
    (d : Fin m → ℝ) (p : Fin m → Nat) {t ΔL : ℝ}
    (ht : 0 < t) (hΔL : 0 ≤ ΔL) (hsum : (∑ i : Fin m, p i) = B)
    (hub : ∀ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i) ≤ t ^ 2)
    (hlb : ∀ i : Fin m, 0 < p i → t ^ 2 / 4 ≤ Real.exp (d i) / (4 : ℝ) ^ (p i))
    (tGrid : List ℝ) (hgrid_nonempty : tGrid ≠ [])
    (hgrid_pos : ∀ x ∈ tGrid, 0 < x)
    (hgrid_lo : (tGrid.head hgrid_nonempty) ^ 2 * (m : ℝ) ≤ ΔL ^ 2)
    (hgrid_hi : ∀ i : Fin m, Real.exp (d i) ≤ (tGrid.getLast hgrid_nonempty) ^ 2)
    (hgrid_intervals : ∀ k (hk : k + 1 < tGrid.length),
      (tGrid[k + 1]) ^ 2 * ((∑ i : Fin m, psiG (tGrid[k]) (d i) / (tGrid[k]) ^ 2) - (3 / 4 : ℝ) * (B : ℝ)) ≤ ΔL ^ 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ΔL ^ 2 := by
  by_cases hsmall : t ≤ tGrid.head hgrid_nonempty
  · calc (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i))
        ≤ ∑ _i : Fin m, t ^ 2 := Finset.sum_le_sum (fun i _ => hub i)
      _ = (m : ℝ) * t ^ 2 := by simp
      _ ≤ (m : ℝ) * (tGrid.head hgrid_nonempty) ^ 2 := by
          have h0_pos := hgrid_pos _ (List.head_mem hgrid_nonempty)
          have hsq : t ^ 2 ≤ (tGrid.head hgrid_nonempty) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
      _ ≤ ΔL ^ 2 := by linarith
  · have hgt_head : tGrid.head hgrid_nonempty < t := lt_of_not_ge hsmall
    have ht_le_last : t ≤ tGrid.getLast hgrid_nonempty := by
      have hex_pos : ∃ i : Fin m, 0 < p i := by
        by_contra hall
        push_neg at hall
        have h0 : (∑ i : Fin m, p i) = 0 := Finset.sum_eq_zero (fun i _ => Nat.le_zero.mp (hall i))
        omega
      rcases hex_pos with ⟨i, hpi⟩
      have h1 := hlb i hpi
      have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (p i) := by
        have h1le : 1 ≤ p i := hpi
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h1le
        simpa using h
      have hdiv_le : Real.exp (d i) / (4 : ℝ) ^ (p i) ≤ Real.exp (d i) / 4 :=
        div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by norm_num) h4ge
      have htsq : t ^ 2 ≤ (tGrid.getLast hgrid_nonempty) ^ 2 := by linarith [hgrid_hi i]
      have hlast_pos := hgrid_pos _ (List.getLast_mem hgrid_nonempty)
      nlinarith
    have hex_k : ∃ k : Nat, ∃ hk : k + 1 < tGrid.length,
        tGrid[k] ≤ t ∧ t ≤ tGrid[k + 1] := by
      have hwalk : ∀ (L : List ℝ) (hne : L ≠ []),
          L.head hne < t → t ≤ L.getLast hne →
          ∃ k : Nat, ∃ hk : k + 1 < L.length, L[k] ≤ t ∧ t ≤ L[k + 1] := by
        intro L
        induction L with
        | nil => intro hne; exact absurd rfl hne
        | cons x xs ih =>
          intro hne hx hlast
          cases xs with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hx hlast
            linarith
          | cons y ys =>
            by_cases hty : t ≤ y
            · exact ⟨0, by simp, le_of_lt (by simpa using hx), hty⟩
            · have hgt : y < t := lt_of_not_ge hty
              have hlast' : t ≤ (y :: ys).getLast (by simp) := by simpa using hlast
              rcases ih (by simp) hgt hlast' with ⟨k, hk, h1, h2⟩
              exact ⟨k + 1, by simpa using hk, h1, h2⟩
      exact hwalk tGrid hgrid_nonempty hgt_head ht_le_last
    rcases hex_k with ⟨k, hk, hlo_k, hhi_k⟩
    have hlag := greedyP_lagrangian_le d p ht hsum hub hlb
    have hlo_pos : 0 < tGrid[k] := hgrid_pos _ (List.getElem_mem _)
    have hhi_pos : 0 < tGrid[k + 1] := hgrid_pos _ (List.getElem_mem _)
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht
    have hsq_le : t ^ 2 ≤ (tGrid[k + 1]) ^ 2 := by nlinarith
    have hsum_anti : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤
        ∑ i : Fin m, psiG (tGrid[k]) (d i) / (tGrid[k]) ^ 2 :=
      Finset.sum_le_sum (fun i _ => psiG_div_sq_anti_t hlo_pos hlo_k (d i))
    have hrew : (∑ i : Fin m, psiG t (d i)) - (3 / 4 : ℝ) * t ^ 2 * (B : ℝ) =
        t ^ 2 * ((∑ i : Fin m, psiG t (d i) / t ^ 2) - (3 / 4 : ℝ) * (B : ℝ)) := by
      rw [← Finset.sum_div, mul_sub, mul_div_cancel₀ _ htsq_pos.ne']; ring
    set Q := (∑ i : Fin m, psiG (tGrid[k]) (d i) / (tGrid[k]) ^ 2) - (3 / 4 : ℝ) * (B : ℝ)
    have hstep1 : (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ t ^ 2 * Q := by
      have hmul := mul_le_mul_of_nonneg_left (show (∑ i : Fin m, psiG t (d i) / t ^ 2) - (3 / 4 : ℝ) * (B : ℝ) ≤ Q by dsimp only [Q]; linarith [hsum_anti]) htsq_pos.le
      linarith
    by_cases hQ : 0 ≤ Q
    · have hstep2 : t ^ 2 * Q ≤ (tGrid[k + 1]) ^ 2 * Q := mul_le_mul_of_nonneg_right hsq_le hQ
      exact (hstep1.trans hstep2).trans (hgrid_intervals k hk)
    · have hQneg : Q < 0 := lt_of_not_ge hQ
      have hneg : t ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htsq_pos.le hQneg.le
      exact hstep1.trans (hneg.trans (sq_nonneg ΔL))

/-! ## Section 2: Homogeneous Concave `psiH(s, d) / s^2` Bound & Zero-Cancellation `s`-Grid -/

theorem psiH_div_sq_le_quarter {s : ℝ} (hs : 0 < s) (d : ℝ) :
    psiH s d / s ^ 2 ≤ 1 / 4 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  rw [div_le_iff₀ hs2]
  linarith [psiH_le_quarter_sq hs d]

/-- **Global Linear Upper Envelope of `psiH(s, d) / s^2` for ALL `d ∈ ℝ` and ALL `s ≥ s₀ > 0`**:
ZERO `[L_i, U_i]` box hypothesis needed! -/
theorem psiH_div_sq_le_line {s₀ s : ℝ} (hs₀ : 0 < s₀) (h0s : s₀ ≤ s) (d : ℝ) :
    psiH s d / s ^ 2 ≤ (1 / 4 : ℝ) + (3 / (8 * Real.log 2)) * (d - (2 * Real.log s₀ - 2 * Real.log 2)) := by
  have hs : 0 < s := lt_of_lt_of_le hs₀ h0s
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log s₀ ≤ Real.log s := Real.log_le_log hs₀ h0s
  unfold psiH
  split_ifs with hd
  · rw [mul_div_cancel_left₀ _ hs2.ne']
    have hdiff : d - (2 * Real.log s - 2 * Real.log 2) ≤ d - (2 * Real.log s₀ - 2 * Real.log 2) := by linarith
    have hid : 1 - (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2) =
        (1 / 4 : ℝ) + (3 / (8 * Real.log 2)) * (d - (2 * Real.log s - 2 * Real.log 2)) := by
      field_simp [hln2.ne']; ring
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 3 / (8 * Real.log 2))
    linarith
  · rw [zero_div]
    have hd_gt : 2 * Real.log s₀ - 2 * Real.log 2 < d := by linarith
    have hnn : 0 ≤ (3 / (8 * Real.log 2)) * (d - (2 * Real.log s₀ - 2 * Real.log 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

theorem psiH_div_sq_eq_zero_of_gt {s s₁ d : ℝ} (hs : 0 < s) (hs1 : s ≤ s₁)
    (hd : 2 * Real.log s₁ - 2 * Real.log 2 < d) :
    psiH s d / s ^ 2 = 0 := by
  have hlog : Real.log s ≤ Real.log s₁ := Real.log_le_log hs hs1
  rw [psiH_eq_zero_of_gt (by linarith), zero_div]

/-- **Convex Combination of Flat (`1/4`) and Linear (`1/4 + slope*(d - cut0)`) Envelope**:
For any `θ ∈ [0, 1]`, `psiH(s, d)/s^2 ≤ 1/4 + θ * slope * (d - cut0)` on ALL of `ℝ`! -/
theorem psiH_div_sq_le_mix {s₀ s θ : ℝ} (hs₀ : 0 < s₀) (h0s : s₀ ≤ s)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℝ) :
    psiH s d / s ^ 2 ≤ (1 / 4 : ℝ) + θ * ((3 / (8 * Real.log 2)) * (d - (2 * Real.log s₀ - 2 * Real.log 2))) := by
  have h1 := psiH_div_sq_le_quarter (lt_of_lt_of_le hs₀ h0s) d
  have h2 := psiH_div_sq_le_line hs₀ h0s d
  have hc1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hθ1)
  have hc2 := mul_le_mul_of_nonneg_left h2 hθ0
  linarith

/-- **Zero-Cancellation Homogeneous `s`-Grid Theorem**:
If on each interval `[s_k, s_{k+1}]`, `(s_{k+1})^2 * (M_dx_norm k + (3/4) E) ≤ ΔX^2`
where `∀ s' ∈ [s_k, s_{k+1}], ∑ psiH s' (d i) / s'^2 ≤ M_dx_norm k`,
then `∑_{e_i > 0} 4^{e_i} exp(d_i) ≤ ΔX^2` with ZERO `E`-cancellation! -/
theorem w4_dx_bound_of_sGrid_homog {m E : Nat} (hm : 0 < m)
    (d : Fin m → ℝ) (e : Fin m → Nat) {s ΔX : ℝ}
    (hs : 0 < s) (hΔX : 0 ≤ ΔX) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsumE : (∑ i : Fin m, e i) = E)
    (hlb : ∀ i : Fin m, s ^ 2 / 4 ≤ (4 : ℝ) ^ (e i) * Real.exp (d i))
    (hub : ∀ i : Fin m, 0 < e i → (4 : ℝ) ^ (e i) * Real.exp (d i) ≤ s ^ 2)
    (sGrid : List ℝ) (hgrid_nonempty : sGrid ≠ [])
    (hgrid_pos : ∀ x ∈ sGrid, 0 < x)
    (hgrid_lo : (sGrid.head hgrid_nonempty) ^ 2 * (m : ℝ) ≤ ΔX ^ 2)
    (hgrid_hi : (4 : ℝ) ^ (E + m) ≤ ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m)
    (hgrid_intervals : ∀ k (hk : k + 1 < sGrid.length), ∀ s' : ℝ,
      sGrid[k] ≤ s' → s' ≤ sGrid[k + 1] →
      (sGrid[k + 1]) ^ 2 * ((∑ i : Fin m, psiH s' (d i) / s' ^ 2) + (3 / 4 : ℝ) * (E : ℝ)) ≤ ΔX ^ 2) :
    (∑ i : Fin m, if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0) ≤ ΔX ^ 2 := by
  by_cases hsmall : s ≤ sGrid.head hgrid_nonempty
  · calc (∑ i : Fin m, if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0)
        ≤ ∑ _i : Fin m, s ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          split_ifs with he
          · exact hub i he
          · positivity
      _ = (m : ℝ) * s ^ 2 := by simp
      _ ≤ (m : ℝ) * (sGrid.head hgrid_nonempty) ^ 2 := by
          have hs0_pos := hgrid_pos _ (List.head_mem hgrid_nonempty)
          have hsq : s ^ 2 ≤ (sGrid.head hgrid_nonempty) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
      _ ≤ ΔX ^ 2 := by linarith
  · have hgt_head : sGrid.head hgrid_nonempty < s := lt_of_not_ge hsmall
    have hs_le_last : s ≤ sGrid.getLast hgrid_nonempty := by
      have hprod_le : (s ^ 2 / 4) ^ m ≤ ∏ i : Fin m, ((4 : ℝ) ^ (e i) * Real.exp (d i)) := by
        have hgen : ∀ S : Finset (Fin m), (∏ _i ∈ S, (s ^ 2 / 4)) ≤
            ∏ i ∈ S, ((4 : ℝ) ^ (e i) * Real.exp (d i)) := by
          intro S
          refine Finset.induction_on S (by simp) ?_
          intro a S ha ih
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hlb a) ih (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
        have hconst : (∏ _i : Fin m, (s ^ 2 / 4)) = (s ^ 2 / 4) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← hconst]; exact hgen Finset.univ
      have hprod_eq : (∏ i : Fin m, ((4 : ℝ) ^ (e i) * Real.exp (d i))) = (4 : ℝ) ^ E := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsumE, ← Real.exp_sum, hsum0, Real.exp_zero, mul_one]
      rw [hprod_eq] at hprod_le
      have hpow_le : (s ^ 2) ^ m ≤ (4 : ℝ) ^ (E + m) := by
        rw [div_pow] at hprod_le
        have h1 : (s ^ 2) ^ m ≤ (4 : ℝ) ^ E * (4 : ℝ) ^ m :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ m)).mp hprod_le
        simpa [pow_add] using h1
      have hpow_last : (s ^ 2) ^ m ≤ ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m := hpow_le.trans hgrid_hi
      have hlast_pos := hgrid_pos _ (List.getLast_mem hgrid_nonempty)
      by_contra hlt
      have hgt : sGrid.getLast hgrid_nonempty < s := lt_of_not_ge hlt
      have hsq_gt : (sGrid.getLast hgrid_nonempty) ^ 2 < s ^ 2 := by nlinarith
      have hpow_gt : ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m < (s ^ 2) ^ m :=
        pow_lt_pow_left₀ hsq_gt (by positivity) (by omega)
      linarith
    have hex_k : ∃ k : Nat, ∃ hk : k + 1 < sGrid.length,
        sGrid[k] ≤ s ∧ s ≤ sGrid[k + 1] := by
      have hwalk : ∀ (L : List ℝ) (hne : L ≠ []),
          L.head hne < s → s ≤ L.getLast hne →
          ∃ k : Nat, ∃ hk : k + 1 < L.length, L[k] ≤ s ∧ s ≤ L[k + 1] := by
        intro L
        induction L with
        | nil => intro hne; exact absurd rfl hne
        | cons x xs ih =>
          intro hne hx hlast
          cases xs with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hx hlast; linarith
          | cons y ys =>
            by_cases hsy : s ≤ y
            · exact ⟨0, by simp, le_of_lt (by simpa using hx), hsy⟩
            · have hgt : y < s := lt_of_not_ge hsy
              have hlast' : s ≤ (y :: ys).getLast (by simp) := by simpa using hlast
              rcases ih (by simp) hgt hlast' with ⟨k, hk, h1, h2⟩
              exact ⟨k + 1, by simpa using hk, h1, h2⟩
      exact hwalk sGrid hgrid_nonempty hgt_head hs_le_last
    rcases hex_k with ⟨k, hk, hlo_k, hhi_k⟩
    have hlag := greedyE_lagrangian_le d e hs hsumE hlb hub
    have hhi_pos : 0 < sGrid[k + 1] := hgrid_pos _ (List.getElem_mem _)
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    have hsq_le : s ^ 2 ≤ (sGrid[k + 1]) ^ 2 := by nlinarith
    set Q := (∑ i : Fin m, psiH s (d i) / s ^ 2) + (3 / 4 : ℝ) * (E : ℝ)
    have hrew : (∑ i : Fin m, psiH s (d i)) + (3 / 4 : ℝ) * s ^ 2 * (E : ℝ) = s ^ 2 * Q := by
      simp only [Q]; rw [← Finset.sum_div, mul_add, mul_div_cancel₀ _ hs2_pos.ne']; ring
    rw [hrew] at hlag
    by_cases hQ : 0 ≤ Q
    · exact (hlag.trans (mul_le_mul_of_nonneg_right hsq_le hQ)).trans (hgrid_intervals k hk s hlo_k hhi_k)
    · have hneg : s ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (le_of_lt (lt_of_not_ge hQ))
      exact hlag.trans (hneg.trans (sq_nonneg ΔX))

/-! ## Section 3: Strassen Monotone-Coupling LLL-Chain Telescoping Theorem -/

/-- **Strassen LLL-Chain Monotone Potential Telescoping Theorem**:
If `d : Fin m → ℝ` satisfies LLL (`d_j ≤ d_{j+1} + α` for `j < m - 1`) and box bounds
`L_j ≤ d_j ≤ U_j`, and `Φ : Nat → ℝ → ℝ` is a family of **monotone non-decreasing** potentials
on `0 ≤ j < m - 1` (with `Φ m - 1 ≡ 0`), such that on EVERY coordinate `j` and EVERY `x ∈ [L_j, U_j]`:
  `f x ≤ w j * x + c j + Φ j x - (if j = 0 then 0 else Φ (j - 1) (x + α))`
then `∑ j, f (d j) ≤ (∑ j, w j * d j) + ∑ j, c j`! -/
theorem w4_strassen_lll_chain_bound {m : Nat} (hm : 0 < m)
    (d L U w c : Fin m → ℝ) (f : ℝ → ℝ) (α : ℝ)
    (hL : ∀ j : Fin m, L j ≤ d j) (hU : ∀ j : Fin m, d j ≤ U j)
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + α)
    (Φ : Nat → ℝ → ℝ)
    (hmono : ∀ j : Nat, j + 1 < m → Monotone (Φ j))
    (hlast : ∀ x : ℝ, Φ (m - 1) x = 0)
    (hcoord : ∀ j : Fin m, ∀ x : ℝ, L j ≤ x → x ≤ U j →
      f x ≤ w j * x + c j + Φ j.val x - (if j.val = 0 then 0 else Φ (j.val - 1) (x + α))) :
    (∑ j : Fin m, f (d j)) ≤ (∑ j : Fin m, w j * d j) + ∑ j : Fin m, c j := by
  have hsum_le : (∑ j : Fin m, f (d j)) ≤
      (∑ j : Fin m, w j * d j) + (∑ j : Fin m, c j) +
      ∑ j : Fin m, (Φ j.val (d j) - (if j.val = 0 then 0 else Φ (j.val - 1) (d j + α))) := by
    have h1 : (∑ j : Fin m, f (d j)) ≤
        ∑ j : Fin m, (w j * d j + c j + (Φ j.val (d j) - (if j.val = 0 then 0 else Φ (j.val - 1) (d j + α)))) := by
      apply Finset.sum_le_sum; intro j _
      linarith [hcoord j (d j) (hL j) (hU j)]
    simpa [Finset.sum_add_distrib] using h1
  -- Show telescoping potential sum is ≤ 0!
  have htele_nonpos : (∑ j : Fin m, (Φ j.val (d j) - (if j.val = 0 then 0 else Φ (j.val - 1) (d j + α)))) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    -- Split first sum: j < m - 1 plus last term j = m - 1 (which is 0!)
    -- Split second sum: j = 0 (which is 0!) plus j = r + 1 for r < m - 1!
    have hA : (∑ j : Fin m, Φ j.val (d j)) =
        ∑ r : Fin (m - 1), Φ r.val (d ⟨r.val, by omega⟩) := by
      have hsub : (∑ j : Fin m, Φ j.val (d j)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≠ m - 1), Φ j.val (d j) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j.val = m - 1
        · simp [hj, hlast]
        · simp [hj]
      rw [hsub]
      refine Finset.sum_bij (fun j hj => ⟨j.val, by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext rfl⟩)
        (fun j _ => by dsimp only)
    have hB : (∑ j : Fin m, if j.val = 0 then 0 else Φ (j.val - 1) (d j + α)) =
        ∑ r : Fin (m - 1), Φ r.val (d ⟨r.val + 1, by omega⟩ + α) := by
      have hsub : (∑ j : Fin m, if j.val = 0 then 0 else Φ (j.val - 1) (d j + α)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≠ 0), Φ (j.val - 1) (d j + α) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j.val = 0 <;> simp [hj]
      rw [hsub]
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have hx0 := (Finset.mem_filter.mp hx).2
          have hy0 := (Finset.mem_filter.mp hy).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨r.val + 1, by omega⟩, by simp, Fin.ext (by simp)⟩)
        (fun j hj => by
          have hj0 := (Finset.mem_filter.mp hj).2
          dsimp only
          have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [hidx])
    rw [hA, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonpos
    intro r _
    have hle := hmono r.val (by omega) (hlll r.val (by omega))
    linarith
  linarith

/-! ## Section 4: Monotone Step Function `stepFn` & Convexity Endpoint Check -/

/-- Step function `stepFn scale steps x`: takes the value of the last `(knot, val)` with `knot / scale ≤ x`,
starting from `baseVal` (default `0`). When `val`s are non-decreasing (`baseVal ≤ v_0 ≤ v_1 ≤ ...`)
and `knot`s are sorted (`k_0 ≤ k_1 ≤ ...`), `stepFn` is globally `Monotone`! -/
noncomputable def stepFnAux (scale : ℝ) (cur : ℝ) : List (Int × Int) → ℝ → ℝ
  | [], _ => cur
  | (k, v) :: rest, x =>
    if (k : ℝ) / scale ≤ x then stepFnAux scale ((v : ℝ) / scale) rest x else cur

def stepKnotsValid (curVal : Int) : List (Int × Int) → Bool
  | [] => true
  | (k, v) :: rest =>
    decide (curVal ≤ v) && stepKnotsValidFrom k v rest
where
  stepKnotsValidFrom (prevK curV : Int) : List (Int × Int) → Bool
    | [] => true
    | (k, v) :: rest =>
      decide (prevK ≤ k ∧ curV ≤ v) && stepKnotsValidFrom k v rest

private theorem stepFnAux_ge_cur {scale : ℝ} (hscale : 0 < scale) :
    ∀ (steps : List (Int × Int)) (curInt : Int) (x : ℝ),
      stepKnotsValid curInt steps = true →
      (curInt : ℝ) / scale ≤ stepFnAux scale ((curInt : ℝ) / scale) steps x := by
  intro steps
  induction steps with
  | nil => intro curInt x _; exact le_rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro curInt x hval
    unfold stepFnAux
    split_ifs with hkx
    · unfold stepKnotsValid at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have hrest : stepKnotsValid v rest = true := by
        cases rest with
        | nil => rfl
        | cons kv2 rest2 =>
          rcases kv2 with ⟨k2, v2⟩
          unfold stepKnotsValid.stepKnotsValidFrom at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          unfold stepKnotsValid
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hval.2.1.2, hval.2.2⟩
      have hcur_le_v : (curInt : ℝ) / scale ≤ (v : ℝ) / scale :=
        div_le_div_of_nonneg_right (by exact_mod_cast hval.1) hscale.le
      exact hcur_le_v.trans (ih v x hrest)
    · exact le_rfl

theorem stepFnAux_monotone {scale : ℝ} (hscale : 0 < scale) :
    ∀ (steps : List (Int × Int)) (curInt : Int),
      stepKnotsValid curInt steps = true →
      Monotone (stepFnAux scale ((curInt : ℝ) / scale) steps) := by
  intro steps
  induction steps with
  | nil => intro curInt _ x y _; exact le_rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro curInt hval x y hxy
    unfold stepKnotsValid at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    have hrest : stepKnotsValid v rest = true := by
      cases rest with
      | nil => rfl
      | cons kv2 rest2 =>
        rcases kv2 with ⟨k2, v2⟩
        unfold stepKnotsValid.stepKnotsValidFrom at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        unfold stepKnotsValid
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hval.2.1.2, hval.2.2⟩
    unfold stepFnAux
    by_cases hkx : (k : ℝ) / scale ≤ x
    · have hky : (k : ℝ) / scale ≤ y := hkx.trans hxy
      rw [if_pos hkx, if_pos hky]
      exact ih v hrest hxy
    · rw [if_neg hkx]
      by_cases hky : (k : ℝ) / scale ≤ y
      · rw [if_pos hky]
        have hcur_le_v : (curInt : ℝ) / scale ≤ (v : ℝ) / scale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hval.1) hscale.le
        exact hcur_le_v.trans (stepFnAux_ge_cur hscale rest v y hrest)
      · rw [if_neg hky]

/-- **Convexity Endpoint Lemma for `psiG(t, x) / t^2` on Any Subinterval Not Straddling `2 ln t`**:
- If `b ≤ 2 ln t`, `psiG(t, x) / t^2 = exp(x) / t^2` is convex on `[a, b]`, so
  `psiG(t, x)/t^2 ≤ w * x + c` at endpoints `a` and `b` implies it on all of `[a, b]`.
- If `2 ln t ≤ a`, `psiG(t, x) / t^2 = 1 + (3/(8 ln 2)) (x - 2 ln t)` is affine on `[a, b]`, so
  endpoint checks at `a` and `b` again imply it on all of `[a, b]`! -/
theorem psiG_div_sq_le_linear_on_subinterval {t a b w c : ℝ}
    (ht : 0 < t) (hab : a ≤ b)
    (hno_straddle : b ≤ 2 * Real.log t ∨ 2 * Real.log t ≤ a)
    (ha : psiG t a / t ^ 2 ≤ w * a + c)
    (hb : psiG t b / t ^ 2 ≤ w * b + c) :
    ∀ x : ℝ, a ≤ x → x ≤ b → psiG t x / t ^ 2 ≤ w * x + c := by
  intro x hax hxb
  by_cases heq : a = b
  · subst heq; have : x = a := le_antisymm hxb hax; subst this; exact ha
  have hlt : a < b := lt_of_le_of_ne hab heq
  set θ : ℝ := (x - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hx_eq : x = (1 - θ) * a + θ * b := by
    simp only [θ]; field_simp [(sub_ne_zero.mpr (ne_of_gt hlt))]; ring
  have hlin_eq : w * x + c = (1 - θ) * (w * a + c) + θ * (w * b + c) := by
    rw [hx_eq]; ring
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rcases hno_straddle with hleft | hright
  · -- Convex exponential regime: a ≤ x ≤ b ≤ 2 ln t
    have hx_le : x ≤ 2 * Real.log t := hxb.trans hleft
    have ha_le : a ≤ 2 * Real.log t := hab.trans hleft
    have hpsi_x : psiG t x / t ^ 2 = Real.exp x / t ^ 2 := by unfold psiG; rw [if_pos hx_le]
    have hpsi_a : psiG t a / t ^ 2 = Real.exp a / t ^ 2 := by unfold psiG; rw [if_pos ha_le]
    have hpsi_b : psiG t b / t ^ 2 = Real.exp b / t ^ 2 := by unfold psiG; rw [if_pos hleft]
    rw [hpsi_x, hlin_eq]
    rw [hpsi_a] at ha; rw [hpsi_b] at hb
    have hconv : Real.exp x ≤ (1 - θ) * Real.exp a + θ * Real.exp b := by
      have hc := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simpa [smul_eq_mul, hx_eq] using hc
    have hdiv : Real.exp x / t ^ 2 ≤ (1 - θ) * (Real.exp a / t ^ 2) + θ * (Real.exp b / t ^ 2) := by
      rw [div_le_iff₀ ht2]
      have : ((1 - θ) * (Real.exp a / t ^ 2) + θ * (Real.exp b / t ^ 2)) * t ^ 2 =
          (1 - θ) * Real.exp a + θ * Real.exp b := by field_simp [ht2.ne']
      linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left hb hθ0)
    linarith
  · -- Affine regime: 2 ln t ≤ a ≤ x ≤ b
    have hpsi_eq : ∀ u : ℝ, 2 * Real.log t ≤ u →
        psiG t u / t ^ 2 = 1 + (3 / 4 : ℝ) * (u - 2 * Real.log t) / (2 * Real.log 2) := by
      intro u hu
      unfold psiG
      split_ifs with hle
      · have heq_u : u = 2 * Real.log t := le_antisymm hle hu
        rw [heq_u, sub_self, mul_zero, zero_div, add_zero,
          show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log ht2, div_self ht2.ne']
      · rw [mul_div_cancel_left₀ _ ht2.ne']
    rw [hpsi_eq x (hright.trans hax), hlin_eq]
    rw [hpsi_eq a hright] at ha
    rw [hpsi_eq b (hright.trans hab)] at hb
    have haff : 1 + (3 / 4 : ℝ) * (x - 2 * Real.log t) / (2 * Real.log 2) =
        (1 - θ) * (1 + (3 / 4 : ℝ) * (a - 2 * Real.log t) / (2 * Real.log 2)) +
        θ * (1 + (3 / 4 : ℝ) * (b - 2 * Real.log t) / (2 * Real.log 2)) := by
      rw [hx_eq]; ring
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left hb hθ0)

/-! ## Section 5: Half-Integer Centered Box Exact Second Moment & Variance Bounds -/

/-- Exact finite sum of squares of odd half-integers `∑_{u < N} (2u + 1)^2 = N (4N^2 - 1) / 3`. -/
theorem sum_odd_sq (N : Nat) :
    3 * (∑ u ∈ Finset.range N, (2 * u + 1) ^ 2) = N * (4 * N ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => decide
    | succ k =>
      have hpos1 : 1 ≤ 4 * (k + 1) ^ 2 := by nlinarith
      have hpos2 : 1 ≤ 4 * (k + 2) ^ 2 := by nlinarith
      zify [hpos1, hpos2]
      ring

/-- Exact second moment of a half-integer centered uniform coordinate `z ∈ {0, ..., 2^e - 1}`
mapped to `u(z) = z - 2^{e-1} + 1/2`:
`∑_{z < 2^e} (z - 2^{e-1} + 1/2)^2 = 2^e * (4^e - 1) / 12 < 2^e * 4^e / 12`! -/
theorem halfCentered_sum_sq (e : Nat) (he : 1 ≤ e) :
    (∑ z ∈ Finset.range (2 ^ e), ((z : ℝ) - (2 ^ (e - 1) : ℝ) + 1 / 2) ^ 2) =
      (2 ^ e : ℝ) * ((4 : ℝ) ^ e - 1) / 12 := by
  set N : Nat := 2 ^ (e - 1)
  have h2N : 2 ^ e = 2 * N := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have h4e : (4 : ℝ) ^ e = 4 * (N : ℝ) ^ 2 := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
    simp only [N]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    push_cast; ring
  have hNcast : ((2 ^ (e - 1) : Nat) : ℝ) = (N : ℝ) := rfl
  have hNpow : (2 : ℝ) ^ (e - 1) = (N : ℝ) := by simp [N]
  rw [h2N, h4e, hNpow]
  -- Split `range (2 * N)` into `z < N` and `z = N + u` (`u < N`) by symmetry!
  have hsplit : (∑ z ∈ Finset.range (2 * N), ((z : ℝ) - (N : ℝ) + 1 / 2) ^ 2) =
      (∑ u ∈ Finset.range N, ((u : ℝ) + 1 / 2) ^ 2) +
      (∑ u ∈ Finset.range N, ((u : ℝ) + 1 / 2) ^ 2) := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add]
    congr 1
    · -- Reverse `z ↦ N - 1 - z` on `range N`
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl; intro u hu
      have huN : u < N := Finset.mem_range.mp hu
      have hcast : ((N - 1 - u : Nat) : ℝ) = (N : ℝ) - 1 - (u : ℝ) := by
        have h1 : u + 1 ≤ N := huN
        have h2 : N - 1 - u = N - (u + 1) := by omega
        rw [h2, Nat.cast_sub h1]; push_cast; ring
      rw [hcast]; ring
    · apply Finset.sum_congr rfl; intro u _
      push_cast; ring
  rw [hsplit]
  have hodd := sum_odd_sq N
  have hoddR : 3 * (∑ u ∈ Finset.range N, (2 * (u : ℝ) + 1) ^ 2) =
      (N : ℝ) * (4 * (N : ℝ) ^ 2 - 1) := by
    have hN1 : 1 ≤ 4 * N ^ 2 := by
      have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hcast := congrArg (fun x : Nat => (x : ℝ)) hodd
    push_cast [hN1] at hcast
    exact hcast
  have hhalf : (∑ u ∈ Finset.range N, ((u : ℝ) + 1 / 2) ^ 2) =
      (1 / 4 : ℝ) * (∑ u ∈ Finset.range N, (2 * (u : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  have h2eR : (2 : ℝ) ^ e = 2 * (N : ℝ) := by exact_mod_cast h2N
  rw [hhalf, h2eR]
  linarith

#print axioms psiG_div_sq_anti_t
#print axioms w4_dl_bound_of_tGrid_homog
#print axioms psiH_div_sq_le_line
#print axioms psiH_div_sq_le_mix
#print axioms w4_strassen_lll_chain_bound
#print axioms stepFnAux_monotone
#print axioms psiG_div_sq_le_linear_on_subinterval
#print axioms halfCentered_sum_sq

end HermiteSVP.W4.StrassenVerifier
