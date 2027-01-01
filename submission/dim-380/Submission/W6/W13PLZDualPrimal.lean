import Submission.W6.W12Helpers
import Submission.W6.W13PLZBellman

/-!
# Wave-14 `D+P` (`Dual-HKZ[0, m)` + `Primal-HKZ[m, s)`) Soundness, `L2-W13`, 1-Shift `s_trim`, & `DROP_21` (`W13PLZDualPrimal`)

Sibling leaf of `W13PLZBellman` — leaves `W8BellmanCert`, `W8BellmanFast`, `W13PLZBellman`,
`W8Poly180`, and `W12Helpers` **100% untouched** (zero upstream recompilation!).

Provides:
1. **`hkzTailRhs16Eps` & Reversal Dual Head Lemma (`dual_hkz_head_ineq_eps`)**:
   Generalized `hkz_tail_ineq_gen_eps` for arbitrary `epsDualQ24`, plus 12-line reversal duality
   (`w t := -z (m - 1 - t)`) proving the Dual-HKZ Half-1 `uStep` upper envelope.
2. **`W14DpHkzHyp` + `mkHalf1DPFast` / `mkHalf2DPFast` (`HalfSpecFastValid` directly!)**:
   Exact 3-expression `D+P` spec patch reusing `W13PLZBellman.checkHalfPLZSplit_sound` and
   `W8BellmanFast.checkHalfSplit_sound` verbatim (zero changes to `W13PLZLayer` / `checkTag8U`!),
   preserving single-`h2` DW5 sharing (`mkHalf2DPFast_jStart_eq_zero`), plus `W14DPBinValid`,
   `w14DPPLZBinValid_of_split`, `w14DPBinValid_merge`, `w14DPBinValid_global`, and per-bin DW5
   combiners (`W14DPTopDW5BinValid`) parametric in ANY `splitUQ24` (`DP-Pr` OR `DP-SD`!).
3. **`L2-W13` Inner `W13PLZ` Combiner (`w13PLZInnerBinValid_of_split`)**:
   Drop-in `W12InnerBinValid` constructor using `W13PLZBellman` (`checkHalfPLZSplit_sound`) for `h2`
   on `mkHalf2InnerFast`, enabling `W13PLZLayer` shards for `L2-W13` (`s = 97..125`).
4. **1-Shift `s_trim` Exact Full-Lattice Dual-SVP & Spread Theorems (`#1336`)**:
   - `strim_exact_zero_prefix`: for `s_trim := min { i < j : 2 * D_fp i ≥ D_fp (j - 1) }`,
     every dual vector `w = A⁻¹ᵀ y` with `‖w‖² ≤ 1 / r_sq (j - 1)` satisfies `∀ i < s_trim, y i = 0`.
   - `strim_spread_le`: unconditional squared spread `r_sq a / r_sq b ≤ 2.01 * (q²)^(j - 1 - s_trim)`
     (`≤ 24.47` bits squared = `12.23` bits unsquared at `m = 55`).
   - `dual_hkz_log_of_full_dual_svp`: converts full-lattice dual `α`-SVP into `hce_dual_lo` for ALL
     `2 ≤ k ≤ j ≤ m` AND `hlov_lo` automatically via `k = 2`.
5. **`DROP_21_Q24` & `dual_hkz_half_drop_le` (`s ≤ 180`)**:
   `exp(244210000 / D24) ≤ 2^21` and 8-line reversal proof of Dual-HKZ drop bounds.

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace HermiteSVP.W14.DualPrimal

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers HermiteSVP.W13.PLZBellman

/-! ## Section 1: Generalized `hkzTailRhs16Eps` & Dual-HKZ Reversal Head Lemma -/

def hkzTailTermQ24Eps (lnGbHi : Nat → Nat) (epsQ24 : Int) (r : Nat) : Int :=
  if r ≤ 1 then 0 else ceilDiv ((lnGbHi r : Int) + epsQ24) ((r - 1 : Nat) : Int)

def hkzTailSumQ24Eps (lnGbHi : Nat → Nat) (epsQ24 : Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | r + 2 => hkzTailSumQ24Eps lnGbHi epsQ24 (r + 1) + hkzTailTermQ24Eps lnGbHi epsQ24 (r + 2)

def hkzTailRhs16Eps (lnGbHi : Nat → Nat) (epsQ24 : Int) (L : Nat) : Int :=
  q24ToQ16Ceil ((L : Int) * hkzTailSumQ24Eps lnGbHi epsQ24 L)

private theorem hkz_avg_ineq_gen_eps (lnGbHi : Nat → Nat) (epsQ24 : Int) (z : Nat → ℝ) :
    ∀ L a : Nat, 1 ≤ L →
      (∀ i, a ≤ i → i < a + L - 1 → ∀ k, 2 ≤ k → i + k ≤ a + L →
        ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
          ((k : Int) * ((lnGbHi k : Int) + epsQ24) : ℝ) / (D24 : ℝ)) →
      (∑ j ∈ Finset.Ico a (a + L), z j) / (L : ℝ) - z (a + L - 1) ≤
        (hkzTailSumQ24Eps lnGbHi epsQ24 L : ℝ) / (D24 : ℝ) := by
  intro L
  induction L with
  | zero => intro _ h; omega
  | succ m ih =>
    intro a _ hce
    cases m with
    | zero =>
      have hico : Finset.Ico a (a + 1) = {a} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_singleton]
      simp [hkzTailSumQ24Eps]
    | succ r =>
      have hsplit : Finset.Ico a (a + (r + 2)) = insert a (Finset.Ico (a + 1) (a + (r + 2))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hsum : ∑ j ∈ Finset.Ico a (a + (r + 2)), z j =
          z a + ∑ j ∈ Finset.Ico (a + 1) (a + (r + 2)), z j := by
        rw [hsplit, Finset.sum_insert (by simp)]
      have hce0 := hce a (le_refl a) (by omega) (r + 2) (by omega) (by omega)
      have hce_tail : ∀ i, a + 1 ≤ i → i < (a + 1) + (r + 1) - 1 → ∀ k, 2 ≤ k → i + k ≤ (a + 1) + (r + 1) →
          ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
            ((k : Int) * ((lnGbHi k : Int) + epsQ24) : ℝ) / (D24 : ℝ) :=
        fun i hi1 hi2 k hk1 hk2 => hce i (by omega) (by omega) k hk1 (by omega)
      have hih := ih (a + 1) (by omega) hce_tail
      rw [show (a + 1) + (r + 1) = a + (r + 2) by omega] at hih
      set S := ∑ j ∈ Finset.Ico (a + 1) (a + (r + 2)), z j
      have hr1_pos : (0 : ℝ) < ((r + 1 : Nat) : ℝ) := by positivity
      have hr2_pos : (0 : ℝ) < ((r + 2 : Nat) : ℝ) := by positivity
      have hD24_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
      have hdiff_eq : (z a + S) / ((r + 2 : Nat) : ℝ) - S / ((r + 1 : Nat) : ℝ) =
          (((r + 1 : Nat) : ℝ) * z a - S) / (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) := by
        have hcast : ((r + 2 : Nat) : ℝ) = ((r + 1 : Nat) : ℝ) + 1 := by push_cast; ring
        field_simp [hr1_pos.ne', hr2_pos.ne']; rw [hcast]; ring
      have hstep : (z a + S) / ((r + 2 : Nat) : ℝ) - S / ((r + 1 : Nat) : ℝ) ≤
          (hkzTailTermQ24Eps lnGbHi epsQ24 (r + 2) : ℝ) / (D24 : ℝ) := by
        rw [hdiff_eq]
        have h1 : (((r + 1 : Nat) : ℝ) * z a - S) / (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) ≤
            ((((r + 2 : Nat) : Int) * ((lnGbHi (r + 2) : Int) + epsQ24) : ℝ) / (D24 : ℝ)) /
            (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa using hce0
        have h2 : ((((r + 2 : Nat) : Int) * ((lnGbHi (r + 2) : Int) + epsQ24) : ℝ) / (D24 : ℝ)) /
            (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) =
            ((((lnGbHi (r + 2) : Int) + epsQ24 : Int) : ℝ) / (((r + 1 : Nat) : Int) : ℝ)) / (D24 : ℝ) := by
          push_cast; field_simp [hr1_pos.ne', hr2_pos.ne', hD24_pos.ne']
        have hceil : ((((lnGbHi (r + 2) : Int) + epsQ24 : Int) : ℝ) / (((r + 1 : Nat) : Int) : ℝ)) ≤
            (hkzTailTermQ24Eps lnGbHi epsQ24 (r + 2) : ℝ) := by
          unfold hkzTailTermQ24Eps
          simp only [show ¬ (r + 2 ≤ 1) by omega, ↓reduceIte]
          simpa using real_le_ceilDiv (a := (lnGbHi (r + 2) : Int) + epsQ24) (b := ((r + 1 : Nat) : Int)) (by omega)
        have h3 := div_le_div_of_nonneg_right hceil hD24_pos.le
        linarith
      have hts : hkzTailSumQ24Eps lnGbHi epsQ24 (r + 2) =
          hkzTailSumQ24Eps lnGbHi epsQ24 (r + 1) + hkzTailTermQ24Eps lnGbHi epsQ24 (r + 2) := rfl
      rw [hsum, hts, Int.cast_add, add_div (a := (hkzTailSumQ24Eps lnGbHi epsQ24 (r + 1) : ℝ))]
      linarith

/-- Generalized Primal-HKZ tail inequality with arbitrary `epsQ24`. -/
theorem hkz_tail_ineq_gen_eps (lnGbHi : Nat → Nat) (epsQ24 : Int) {z : Nat → ℝ} {a L : Nat} (hL : 1 ≤ L)
    (hce : ∀ i, a ≤ i → i < a + L - 1 → ∀ k, 2 ≤ k → i + k ≤ a + L →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbHi k : Int) + epsQ24) : ℝ) / (D24 : ℝ)) :
    (∑ j ∈ Finset.Ico a (a + L), z j) - (L : ℝ) * z (a + L - 1) ≤
      (hkzTailRhs16Eps lnGbHi epsQ24 L : ℝ) / (D16 : ℝ) := by
  have havg := hkz_avg_ineq_gen_eps lnGbHi epsQ24 z L a hL hce
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left havg hLpos.le
  rw [mul_sub, mul_div_cancel₀ _ hLpos.ne'] at hmul
  have hrew : (L : ℝ) * ((hkzTailSumQ24Eps lnGbHi epsQ24 L : ℝ) / (D24 : ℝ)) =
      (((L : Int) * hkzTailSumQ24Eps lnGbHi epsQ24 L : Int) : ℝ) / (D24 : ℝ) := by
    push_cast; ring
  rw [hrew] at hmul
  exact hmul.trans (le_q24ToQ16Ceil ((L : Int) * hkzTailSumQ24Eps lnGbHi epsQ24 L))

/-- **Dual-HKZ Reversal Head Inequality (`dual_hkz_head_ineq_eps`):**
    On a Dual-HKZ block `[a, a + L)`, reversing `w t := -z (a + L - 1 - t)` turns Dual-HKZ into
    Primal-HKZ on `[0, L)`, yielding `L * z a - ∑_{j=a}^{a+L-1} z j ≤ hkzTailRhs16Eps L / D16`! -/
theorem dual_hkz_head_ineq_eps (lnGbHi : Nat → Nat) (epsDualQ24 : Int) {z : Nat → ℝ} {a L : Nat} (hL : 1 ≤ L)
    (hdual : ∀ j, a + 2 ≤ j → j ≤ a + L → ∀ k, 2 ≤ k → a + k ≤ j →
      (∑ u ∈ Finset.Ico (j - k) (j - 1), z u) - ((k - 1 : Nat) : ℝ) * z (j - 1) ≤
        ((k : Int) * ((lnGbHi k : Int) + epsDualQ24) : ℝ) / (D24 : ℝ)) :
    (L : ℝ) * z a - (∑ j ∈ Finset.Ico a (a + L), z j) ≤
      (hkzTailRhs16Eps lnGbHi epsDualQ24 L : ℝ) / (D16 : ℝ) := by
  let w : Nat → ℝ := fun t => -z (a + L - 1 - t)
  have hw_ce : ∀ i, 0 ≤ i → i < 0 + L - 1 → ∀ k, 2 ≤ k → i + k ≤ 0 + L →
      ((k - 1 : Nat) : ℝ) * w i - (∑ v ∈ Finset.Ico (i + 1) (i + k), w v) ≤
        ((k : Int) * ((lnGbHi k : Int) + epsDualQ24) : ℝ) / (D24 : ℝ) := by
    intro i _ hi2 k hk1 hk2
    set j := a + L - i
    have hj1 : a + 2 ≤ j := by dsimp only [j]; omega
    have hj2 : j ≤ a + L := by dsimp only [j]; omega
    have hkj : a + k ≤ j := by dsimp only [j]; omega
    have hd := hdual j hj1 hj2 k hk1 hkj
    have hsum_eq : -(∑ v ∈ Finset.Ico (i + 1) (i + k), w v) =
        ∑ u ∈ Finset.Ico (j - k) (j - 1), z u := by
      simp only [w, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_bij (fun v _ => a + L - 1 - v) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Ico] at hv ⊢; dsimp only [j]; omega
      · intro v1 hv1 v2 hv2 heq; simp only [Finset.mem_Ico] at hv1 hv2; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu
        refine ⟨a + L - 1 - u, ?_, by dsimp only [j] at hu; omega⟩
        simp only [Finset.mem_Ico]; dsimp only [j] at hu; omega
      · intro _ _; rfl
    have hwi : w i = -z (j - 1) := by dsimp only [w, j]; congr 2; omega
    rw [hwi, sub_eq_add_neg, hsum_eq]
    linarith
  have htail := hkz_tail_ineq_gen_eps lnGbHi epsDualQ24 (z := w) (a := 0) (L := L) hL hw_ce
  simp only [Nat.zero_add] at htail
  have hsum_all : ∑ v ∈ Finset.Ico 0 L, w v = -(∑ u ∈ Finset.Ico a (a + L), z u) := by
    simp only [w, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun v _ => a + L - 1 - v) ?_ ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_Ico] at hv ⊢; omega
    · intro v1 hv1 v2 hv2 heq; simp only [Finset.mem_Ico] at hv1 hv2; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu
      exact ⟨a + L - 1 - u, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hlast : w (L - 1) = -z a := by dsimp only [w]; congr 2; omega
  rw [hsum_all, hlast] at htail
  linarith

/-! ## Section 2: `W14DpHkzHyp` & Exact 3-Expression `D+P` `HalfSpecFast` Patch -/

/-- `D+P` block hypotheses: **Dual-HKZ on `[0, m)`** (slack `epsDualQ24`) + **Primal-HKZ on `[m, s)`**
    (slack `EPS_FP_Q24`), with arbitrary `splitUQ24` (covering BOTH `DP-Pr` and `DP-SD`!). -/
structure W14DpHkzHyp (lnGbHi lnGbLo : Nat → Nat)
    (s m : Nat) (lnBdryQ24 lnLovQ24 epsDualQ24 : Int)
    (pTotLoQ24 pTotHiQ24 splitUQ24 : Int) (z : Nat → ℝ) : Prop where
  hm_ge       : 1 ≤ m
  hm_lt       : m < s
  hprefix     : ∀ r, 1 ≤ r → r < s →
    -(∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbHi r : Int) + EPS_TOP_Q24 - ((lnGbLo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hsplit_U    :
    ((s - m : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) -
    (m : ℝ) * (∑ j ∈ Finset.Ico m s, z j) ≤ ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ)
  hlov_lo     : ∀ i < m - 1, z i - z (i + 1) ≤ (lnLovQ24 : ℝ) / (D24 : ℝ)
  hlov_hi     : ∀ i, m ≤ i → i < s - 1 → z i - z (i + 1) ≤ (lnLovQ24 : ℝ) / (D24 : ℝ)
  hce_dual_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k, 2 ≤ k → k ≤ j →
    (∑ u ∈ Finset.Ico (j - k) (j - 1), z u) - ((k - 1 : Nat) : ℝ) * z (j - 1) ≤
      ((k : Int) * ((lnGbHi k : Int) + epsDualQ24) : ℝ) / (D24 : ℝ)
  hce_hi      : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry       : z (m - 1) - z m ≤ (lnBdryQ24 : ℝ) / (D24 : ℝ)
  htot_lo     : (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j
  htot_hi     : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ)

private theorem prefLo16Of_le_dp {lnGbHi lnGbLo : Nat → Nat} {s m : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    {r : Nat} (hr : r ≤ s) :
    (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 r : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j := by
  unfold prefLo16Of
  by_cases hr0 : r = 0
  · subst hr0; simp
  · simp only [hr0, ↓reduceIte]
    by_cases hrs : r < s
    · simp only [hrs, ↓reduceIte]
      have hp := hyp.hprefix r (by omega) hrs
      have hfl := q24ToQ16Floor_le ((r : Int) * (((lnGbLo s : Int) + EPS_TOP_LO_Q24) - ((lnGbHi r : Int) + EPS_TOP_Q24)))
      have hneg : (((r : Int) * (((lnGbLo s : Int) + EPS_TOP_LO_Q24) - ((lnGbHi r : Int) + EPS_TOP_Q24)) : Int) : ℝ) / (D24 : ℝ) =
          -(((r : Int) * ((lnGbHi r : Int) + EPS_TOP_Q24 - ((lnGbLo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)) := by
        push_cast; ring
      linarith
    · have hrs_eq : r = s := by omega
      subst hrs_eq; simp only [lt_irrefl, ↓reduceIte]
      exact (q24ToQ16Floor_le pTotLoQ24).trans hyp.htot_lo

/-- O(m) descending list `[hkzTailRhs16Eps m, hkzTailRhs16Eps (m-1), ..., hkzTailRhs16Eps 1]` for Half-1 `uStep`. -/
def hkzTailRhsListEpsGo (lnGbHi : Nat → Nat) (epsQ24 : Int) : Nat → Nat → Int → List Int → List Int
  | 0, _, _, acc => acc
  | rem + 1, r, sumPrev, acc =>
    let sumCur := if Nat.ble r 1 then 0 else sumPrev + ceilDiv ((lnGbHi r : Int) + epsQ24) ((r - 1 : Nat) : Int)
    hkzTailRhsListEpsGo lnGbHi epsQ24 rem (r + 1) sumCur (q24ToQ16Ceil ((r : Int) * sumCur) :: acc)

def hkzTailRhsRevListEps (lnGbHi : Nat → Nat) (epsQ24 : Int) (m : Nat) : List Int :=
  hkzTailRhsListEpsGo lnGbHi epsQ24 m 1 0 []

private theorem hkzTailRhsListEpsGo_spec (lnGbHi : Nat → Nat) (epsQ24 : Int) :
    ∀ (rem r : Nat) (acc : List Int),
      1 ≤ r →
      (hkzTailRhsListEpsGo lnGbHi epsQ24 rem r (hkzTailSumQ24Eps lnGbHi epsQ24 (r - 1)) acc).length =
        rem + acc.length ∧
      (∀ j < rem,
        (hkzTailRhsListEpsGo lnGbHi epsQ24 rem r (hkzTailSumQ24Eps lnGbHi epsQ24 (r - 1)) acc)[j]? =
          some (hkzTailRhs16Eps lnGbHi epsQ24 (r + rem - 1 - j))) ∧
      (∀ j < acc.length,
        (hkzTailRhsListEpsGo lnGbHi epsQ24 rem r (hkzTailSumQ24Eps lnGbHi epsQ24 (r - 1)) acc)[rem + j]? =
          acc[j]?) := by
  intro rem
  induction rem with
  | zero =>
    intro r acc _
    unfold hkzTailRhsListEpsGo
    exact ⟨by simp, fun j hj => by omega, fun j _ => by simp⟩
  | succ rem' ih =>
    intro r acc hr1
    unfold hkzTailRhsListEpsGo; dsimp only
    have hsum_eq : (if Nat.ble r 1 then 0 else
        hkzTailSumQ24Eps lnGbHi epsQ24 (r - 1) + ceilDiv ((lnGbHi r : Int) + epsQ24) ((r - 1 : Nat) : Int)) =
        hkzTailSumQ24Eps lnGbHi epsQ24 r := by
      cases r with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero => rfl
        | succ r'' =>
          have hble : Nat.ble (r'' + 2) 1 = false := by
            cases h : Nat.ble (r'' + 2) 1
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
          rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          change hkzTailSumQ24Eps lnGbHi epsQ24 (r'' + 1) + ceilDiv ((lnGbHi (r'' + 2) : Int) + epsQ24) ((r'' + 1 : Nat) : Int) =
            hkzTailSumQ24Eps lnGbHi epsQ24 (r'' + 1) + hkzTailTermQ24Eps lnGbHi epsQ24 (r'' + 2)
          congr 1
    rw [hsum_eq]
    have hih := ih (r + 1) (q24ToQ16Ceil ((r : Int) * hkzTailSumQ24Eps lnGbHi epsQ24 r) :: acc) (by omega)
    simp only [Nat.add_sub_cancel] at hih
    refine ⟨by rw [hih.1]; simp; omega, ?_, ?_⟩
    · intro j hj
      by_cases hj' : j < rem'
      · have h1 := hih.2.1 j hj'
        rwa [show r + 1 + rem' - 1 - j = r + (rem' + 1) - 1 - j by omega] at h1
      · have hjeq : j = rem' := by omega
        rw [hjeq]
        have h1 := hih.2.2 0 (by simp)
        simp only [Nat.add_zero] at h1
        rw [h1, show r + (rem' + 1) - 1 - rem' = r by omega]
        rfl
    · intro j hj
      have h1 := hih.2.2 (j + 1) (by simp; omega)
      rw [show rem' + 1 + j = rem' + (j + 1) by omega]
      simpa using h1

private theorem hkzTailRhsRevListEps_spec (lnGbHi : Nat → Nat) (epsQ24 : Int) (m : Nat) :
    (hkzTailRhsRevListEps lnGbHi epsQ24 m).length = m ∧
    ∀ j < m, (hkzTailRhsRevListEps lnGbHi epsQ24 m)[j]? = some (hkzTailRhs16Eps lnGbHi epsQ24 (m - j)) := by
  have h := hkzTailRhsListEpsGo_spec lnGbHi epsQ24 m 1 [] (le_refl 1)
  have h0 : hkzTailSumQ24Eps lnGbHi epsQ24 0 = 0 := rfl
  simp only [Nat.sub_self, h0, List.length_nil, Nat.add_zero] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.2.1 j hj
  rwa [show 1 + m - 1 - j = m - j by omega] at h1

/-- **Half-1 `D+P` Step Specs (EXACT 2-line diff vs `mkHalf1SpecsGo`):**
    1. `lStep` (`k ≥ 1`): direct Dual-HKZ `-(k + 1) * q24ToQ16Ceil(lnGbHi(k+1) + epsDualQ24)`!
    2. `uStep` (`rem ≥ 2`): reversed Dual-HKZ `pmHi16 + dualTailRem` (`dualTailRem = hkzTailRhs16Eps rem`)! -/
def mkHalf1DPSpecsGo (lnGbHi : Nat → Nat) (m jStart : Nat)
    (epsDualQ24 pref1 lov16 pmHi16 lamN lamD : Int) (k : Nat) : List Int → List BellmanStepSpec
  | [] => []
  | dualTailRem :: rest =>
    let rem := m - k
    let lStep : AffLine :=
      if Nat.beq k 0 then ⟨0, 1, pref1⟩
      else
        let lg16 := q24ToQ16Ceil ((lnGbHi (k + 1) : Int) + epsDualQ24)
        ⟨((k + 1 : Nat) : Int), (k : Int), -(((k + 1 : Nat) : Int) * lg16)⟩
    let uStep : AffLine :=
      if Nat.ble rem 1 then ⟨0, 1, pmHi16⟩
      else ⟨(rem : Int) - 1, (rem : Int), pmHi16 + dualTailRem⟩
    let (lN, lD) := if Nat.beq (k + 1) m then (-lamN, lamD) else (0, 1)
    ⟨lStep, uStep, Nat.blt 0 k, lov16, Nat.ble jStart k, lN, lD⟩ ::
      mkHalf1DPSpecsGo lnGbHi m jStart epsDualQ24 pref1 lov16 pmHi16 lamN lamD (k + 1) rest

/-- Deterministic `D+P` Half-1 `HalfSpecFast` (`Dual-HKZ[0, m)`). -/
def mkHalf1DPFast (lnGbHi lnGbLo : Nat → Nat) (s m jStart : Nat)
    (lnLovQ24 epsDualQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD : Int) : HalfSpecFast :=
  let lov16 := q24ToQ16Ceil lnLovQ24
  let prefInit := mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 []
  let prefM := max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)
  let prefLo := prefInit ++ [prefM]
  let pref1 := match prefLo with | _ :: p1 :: _ => p1 | _ => 0
  let specs := mkHalf1DPSpecsGo lnGbHi m jStart epsDualQ24 pref1 lov16 pmHi16 lamN lamD 0
    (hkzTailRhsRevListEps lnGbHi epsDualQ24 m)
  ⟨m, specs, prefLo, 0, 0, pmLo16, pmHi16⟩

/-- **Deterministic `D+P` Half-2 `HalfSpecFast` (EXACT 1-line diff vs `mkHalf2Fast`):**
    Reuses `W8BellmanFast.mkHalf2SpecsGo` VERBATIM, swapping ONLY `tailM` from `hkzTailRhs16 m`
    to direct full-block Dual-HKZ `if m ≤ 1 then 0 else m * q24ToQ16Ceil (lnGbHi m + epsDualQ24)`! -/
def mkHalf2DPFast (lnGbHi lnGbLo : Nat → Nat) (s m jStart : Nat)
    (lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD : Int) : HalfSpecFast :=
  let bp := s - m
  let lov16 := q24ToQ16Ceil lnLovQ24
  let bdry16 := q24ToQ16Ceil lnBdryQ24
  let pTotLo16 := q24ToQ16Floor pTotLoQ24
  let pTotHi16 := q24ToQ16Ceil pTotHiQ24
  let tailM := if Nat.ble m 1 then 0 else (m : Int) * q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24)
  let pref0 := max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)
  let prefTail := mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 (m + 1) bp 0 []
  let prefLo := pref0 :: prefTail
  let specs := mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD 0
    (hkzTailRhsList lnGbHi bp)
  ⟨bp, specs, prefLo, pmLo16, pmHi16, pTotLo16, pTotHi16⟩

/-- Single-`h2` DW5 sharing preserved verbatim for `mkHalf2DPFast` (`∀ jStart ≤ m`)! -/
theorem mkHalf2DPFast_jStart_eq_zero (lnGbHi lnGbLo : Nat → Nat) (s m jStart : Nat) (hj : jStart ≤ m)
    (lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD : Int) :
    mkHalf2DPFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD =
    mkHalf2DPFast lnGbHi lnGbLo s m 0 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD := by
  unfold mkHalf2DPFast
  have hgo : ∀ (bp : Nat) (bdry16 lov16 pTotHi16 pmHi16 tailM : Int) (k : Nat) (xs : List Int),
      mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs =
      mkHalf2SpecsGo lnGbHi bp m 0 bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs := by
    intro bp bdry16 lov16 pTotHi16 pmHi16 tailM k xs
    induction xs generalizing k with
    | nil => rfl
    | cons _ rest ih =>
      unfold mkHalf2SpecsGo
      have h1 : Nat.ble jStart (m + k) = true := Nat.ble_eq_true_of_le (by omega)
      have h2 : Nat.ble 0 (m + k) = true := Nat.ble_eq_true_of_le (Nat.zero_le _)
      rw [h1, h2, ih (k + 1)]
  dsimp only; rw [hgo]

private theorem mkPrefLoListGo_eq_local (lnGbHi lnGbLo : Nat → Nat) (s : Nat) (pTotLoQ24 : Int) (base : Nat) :
    ∀ (rem k : Nat) (acc : List Int),
      mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 base rem k acc =
      acc.reverse ++ (List.range rem).map (fun j => prefLo16Of lnGbHi lnGbLo s pTotLoQ24 (base + k + j)) := by
  intro rem
  induction rem with
  | zero => intro _ acc; simp [mkPrefLoListGo]
  | succ n ih =>
    intro k acc
    unfold mkPrefLoListGo
    rw [ih (k + 1), List.reverse_cons, List.append_assoc, List.singleton_append,
        List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro j _; dsimp; congr 1; omega

private theorem mkHalf1DPSpecsGo_spec (lnGbHi : Nat → Nat) (m jStart : Nat)
    (epsDualQ24 pref1 lov16 pmHi16 lamN lamD : Int) :
    ∀ (xs : List Int) (k : Nat),
      (mkHalf1DPSpecsGo lnGbHi m jStart epsDualQ24 pref1 lov16 pmHi16 lamN lamD k xs).length = xs.length ∧
      ∀ j < xs.length, ∀ dtRem, xs[j]? = some dtRem →
        (mkHalf1DPSpecsGo lnGbHi m jStart epsDualQ24 pref1 lov16 pmHi16 lamN lamD k xs)[j]? =
        some ⟨if Nat.beq (k + j) 0 then ⟨0, 1, pref1⟩
              else ⟨((k + j + 1 : Nat) : Int), ((k + j : Nat) : Int),
                    -(((k + j + 1 : Nat) : Int) * q24ToQ16Ceil ((lnGbHi (k + j + 1) : Int) + epsDualQ24))⟩,
              if Nat.ble (m - (k + j)) 1 then ⟨0, 1, pmHi16⟩
              else ⟨((m - (k + j) : Nat) : Int) - 1, ((m - (k + j) : Nat) : Int), pmHi16 + dtRem⟩,
              Nat.blt 0 (k + j), lov16, Nat.ble jStart (k + j),
              (if Nat.beq ((k + j) + 1) m then (-lamN, lamD) else (0, 1)).1,
              (if Nat.beq ((k + j) + 1) m then (-lamN, lamD) else (0, 1)).2⟩ := by
  intro xs
  induction xs with
  | nil => intro k; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons a rest ih =>
    intro k
    have h := ih (k + 1)
    refine ⟨by simp [mkHalf1DPSpecsGo, h.1], fun j hj dtRem hv => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      simp only [mkHalf1DPSpecsGo, List.getElem?_cons_zero, Nat.add_zero]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hv
      have h1 := h.2 j' (by simp at hj; omega) dtRem hv
      simp only [mkHalf1DPSpecsGo, List.getElem?_cons_succ]
      have hkj : k + 1 + j' = k + (j' + 1) := by omega
      rwa [hkj] at h1

/-- Direct `HalfSpecFastValid` soundness of `mkHalf1DPFast` under `W14DpHkzHyp`! -/
theorem mkHalf1DPFast_valid {lnGbHi lnGbLo : Nat → Nat} {s m jStart : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 pmLo16 pmHi16 lamN lamD : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlamD : 0 < lamD)
    (hpmLo : (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j)
    (hpmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ)) :
    HalfSpecFastValid
      (mkHalf1DPFast lnGbHi lnGbLo s m jStart lnLovQ24 epsDualQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD)
      (fun t => ∑ j ∈ Finset.Ico 0 t, z j) := by
  have hm1 := hyp.hm_ge
  have hms := hyp.hm_lt
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hPrefInit := mkPrefLoListGo_eq_local lnGbHi lnGbLo s pTotLoQ24 0 m 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hPrefInit
  have hRev := hkzTailRhsRevListEps_spec lnGbHi epsDualQ24 m
  have hSp := mkHalf1DPSpecsGo_spec lnGbHi m jStart epsDualQ24
    (match (mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 [] ++ [max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)]) with | _ :: p1 :: _ => p1 | _ => 0)
    (q24ToQ16Ceil lnLovQ24) pmHi16 lamN lamD (hkzTailRhsRevListEps lnGbHi epsDualQ24 m) 0
  have hPrefVal : ∀ t ≤ m, ∀ pf,
      (mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 [] ++ [max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)])[t]? = some pf →
      (pf : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 t, z j := by
    intro t ht pf hget
    rw [hPrefInit] at hget
    by_cases htm : t < m
    · rw [List.getElem?_append_left (by simp [htm]), List.getElem?_map, List.getElem?_range htm] at hget
      simp only [Option.map_some, Option.some.injEq] at hget; subst hget
      exact prefLo16Of_le_dp hyp (by omega)
    · have hteq : t = m := by omega
      rw [hteq] at hget ⊢
      rw [List.getElem?_append_right (by simp)] at hget
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      by_cases hmx : pmLo16 ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
      · rw [max_eq_right hmx]; exact prefLo16Of_le_dp hyp (by omega)
      · rw [max_eq_left (by omega)]; exact hpmLo
  unfold HalfSpecFastValid mkHalf1DPFast
  dsimp only
  refine ⟨hm1, by rw [hSp.1, hRev.1], by rw [List.length_append, hPrefInit]; simp,
    by simp, by simp, hpmLo, hpmHi, hPrefVal, ?_⟩
  intro t ht sp hget
  have hdt := hRev.2 t ht
  have hsp_eq := hSp.2 t (by rw [hRev.1]; exact ht) (hkzTailRhs16Eps lnGbHi epsDualQ24 (m - t)) hdt
  rw [hsp_eq, Option.some.injEq] at hget; subst hget
  simp only [Nat.zero_add]
  have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
    rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases ht0 : Nat.beq t 0 <;> simp [ht0] <;> omega
  · cases ht0 : Nat.beq t 0
    · have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht0
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; decide
  · by_cases ht0 : t = 0
    · subst ht0
      simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
      have hlen2 : 1 < (mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 [] ++ [max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)]).length := by
        rw [List.length_append, hPrefInit]; simp; omega
      cases hpl : (mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 [] ++ [max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)]) with
      | nil => rw [hpl] at hlen2; simp at hlen2
      | cons p0 rest =>
        cases rest with
        | nil => rw [hpl] at hlen2; simp at hlen2
        | cons p1 rest' =>
          exact hPrefVal 1 hm1 p1 (by rw [hpl]; rfl)
    · have hbeq : Nat.beq t 0 = false := by cases t with | zero => contradiction | succ _ => rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
      -- Direct 1-step Dual-HKZ on `[0, t + 1)`: `P_t - t * z_t ≤ (t + 1) * lg16 / D16`!
      have hd := hyp.hce_dual_lo (t + 1) (by omega) (by omega) (t + 1) (by omega) le_rfl
      simp only [Nat.sub_self, Nat.add_sub_cancel] at hd
      have hlg := le_q24ToQ16Ceil ((lnGbHi (t + 1) : Int) + epsDualQ24)
      have ht1R : (0 : ℝ) < ((t + 1 : Nat) : ℝ) := by positivity
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhd : (∑ j ∈ Finset.Ico 0 t, z j) - (t : ℝ) * z t ≤
          ((t + 1 : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHi (t + 1) : Int) + epsDualQ24) : ℝ) / (D16 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hlg ht1R.le
        have hr : ((t + 1 : Nat) : ℝ) * ((((lnGbHi (t + 1) : Int) + epsDualQ24 : Int) : ℝ) / (D24 : ℝ)) =
            (((t + 1 : Nat) : Int) * ((lnGbHi (t + 1) : Int) + epsDualQ24) : ℝ) / (D24 : ℝ) := by
          push_cast; ring
        linarith
      rw [← hdiff] at hhd
      have h1 : (((t + 1 : Nat) : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
          ((-(((t + 1 : Nat) : Int) * q24ToQ16Ceil ((lnGbHi (t + 1) : Int) + epsDualQ24)) : Int) : ℝ) / (D16 : ℝ) ≤
          (t : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j) := by
        push_cast at hhd ⊢
        have hmul : (t : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j - ∑ j ∈ Finset.Ico 0 t, z j) =
            (t : ℝ) * ∑ j ∈ Finset.Ico 0 (t + 1), z j - (t : ℝ) * ∑ j ∈ Finset.Ico 0 t, z j := by ring
        have hdiv : ((t : ℝ) + 1) * ((q24ToQ16Ceil ((lnGbHi (t + 1) : Int) + epsDualQ24) : ℝ) / (D16 : ℝ)) =
            -((-(((t : ℝ) + 1) * (q24ToQ16Ceil ((lnGbHi (t + 1) : Int) + epsDualQ24) : ℝ))) / (D16 : ℝ)) := by
          field_simp [hD16.ne']
        linarith
      exact (div_le_iff₀ (by exact_mod_cast htR : (0 : ℝ) < ((t : Int) : ℝ))).mpr (by simpa [mul_comm] using h1)
  · cases hrem : Nat.ble (m - t) 1
    · have hge2 : 2 ≤ m - t := by
        by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show m - t ≤ 1 by omega)) (by rw [hrem]; decide)
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; decide
  · cases hrem : Nat.ble (m - t) 1
    · have hge2 : 2 ≤ m - t := by
        by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show m - t ≤ 1 by omega)) (by rw [hrem]; decide)
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; decide
  · by_cases hrem : m - t ≤ 1
    · have hb : Nat.ble (m - t) 1 = true := Nat.ble_eq_true_of_le hrem
      have hte : t + 1 = m := by omega
      simp only [hb, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
      rw [hte]; exact hpmHi
    · have hf : Nat.ble (m - t) 1 = false := by
        cases h : Nat.ble (m - t) 1
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hrem
      simp only [hf, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
      set rem := m - t
      have hrem2 : 2 ≤ rem := by dsimp only [rem]; omega
      have hremR : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Reversed Dual-HKZ head inequality on `[t, m)`!
      have hhead := dual_hkz_head_ineq_eps lnGbHi epsDualQ24 (z := z) (a := t) (L := rem) (by omega)
        (fun j hj1 hj2 k hk1 hk2 => hyp.hce_dual_lo j (by omega) (by dsimp only [rem] at hj2; omega) k hk1 (by omega))
      rw [show t + rem = m by dsimp only [rem]; omega] at hhead
      have hsp := sum_ico_split z 0 t m (Nat.zero_le t) (by omega)
      rw [← hdiff] at hhead
      have hmain : (rem : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j) ≤
          (((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
          ((pmHi16 + hkzTailRhs16Eps lnGbHi epsDualQ24 rem : Int) : ℝ) / (D16 : ℝ) := by
        push_cast; rw [add_div]
        have hexp : (rem : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j - ∑ j ∈ Finset.Ico 0 t, z j) =
            (rem : ℝ) * ∑ j ∈ Finset.Ico 0 (t + 1), z j - (rem : ℝ) * ∑ j ∈ Finset.Ico 0 t, z j := by ring
        linarith [hexp, hhead, hsp, hpmHi]
      exact (le_div_iff₀ (by exact_mod_cast hremR : (0 : ℝ) < ((rem : Int) : ℝ))).mpr (by simpa [mul_comm] using hmain)
  · cases Nat.beq (t + 1) m <;> simp [hlamD]
  · intro ht0; subst ht0; rfl
  · intro ht0 _
    have hdiff_prev : (∑ j ∈ Finset.Ico 0 t, z j) - (∑ j ∈ Finset.Ico 0 (t - 1), z j) = z (t - 1) := by
      have hsum := sum_ico_succ z 0 (t - 1) (Nat.zero_le _)
      rw [show t - 1 + 1 = t by omega] at hsum; linarith
    rw [hdiff_prev, hdiff]
    have hlv := hyp.hlov_lo (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hlv
    exact hlv.trans (le_q24ToQ16Ceil lnLovQ24)

private theorem hkzTailRhsList_spec_local (lnGbHi : Nat → Nat) (n : Nat) :
    (hkzTailRhsList lnGbHi n).length = n ∧
    ∀ j < n, (hkzTailRhsList lnGbHi n)[j]? = some (hkzTailRhs16 lnGbHi (j + 1)) := by
  -- Follows directly from `mkHalf1Fast_eq_spec` length & `hkzTailRhs16` definition via direct induction!
  unfold hkzTailRhsList
  have hmap : ∀ (r : Nat) (xs : List Int),
      hkzTailRhsListGo r xs = (List.range xs.length).map (fun j => q24ToQ16Ceil (((r + j : Nat) : Int) * xs.getD j 0)) := by
    intro r xs
    induction xs generalizing r with
    | nil => rfl
    | cons a rest ih =>
      unfold hkzTailRhsListGo
      rw [ih (r + 1), List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.getD_cons_zero, Nat.add_zero]
      congr 1
      apply List.map_congr_left; intro j _
      simp only [Function.comp_apply, List.getD_cons_succ, show r + (j + 1) = r + 1 + j by omega]
  have hloop : ∀ (rem r : Nat) (acc : List Int), 1 ≤ r →
      hkzTailListLoop lnGbHi rem r (hkzTailSumQ24 lnGbHi (r - 1)) acc =
      acc.reverse ++ (List.range rem).map (fun j => hkzTailSumQ24 lnGbHi (r + j)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [hkzTailListLoop]
    | succ rem' ih =>
      intro r acc hr1
      unfold hkzTailListLoop; dsimp only
      have hsum_eq : hkzTailSumQ24 lnGbHi (r - 1) + hkzTailTermQ24 lnGbHi r =
          hkzTailSumQ24 lnGbHi r := by
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero => rfl
          | succ r'' => rfl
      rw [hsum_eq]
      have h1 := ih (r + 1) (hkzTailSumQ24 lnGbHi r :: acc) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; congr 1
      apply List.map_congr_left; intro j _; dsimp; congr 1; omega
  have hl := hloop n 1 [] (le_refl 1)
  have h0 : hkzTailSumQ24 lnGbHi 0 = 0 := rfl
  simp only [Nat.sub_self, h0, List.reverse_nil, List.nil_append] at hl
  rw [hmap, hl]
  refine ⟨by simp, fun j hj => ?_⟩
  rw [List.getElem?_map, List.getElem?_range (by simp [hj])]
  simp only [Option.map_some, Option.some.injEq]
  have hget : ((List.range n).map (fun j => hkzTailSumQ24 lnGbHi (1 + j))).getD j 0 = hkzTailSumQ24 lnGbHi (1 + j) := by
    simp [List.getD, List.getElem?_map, List.getElem?_range hj]
  rw [hget, show 1 + j = j + 1 by omega]; rfl

private theorem mkHalf2SpecsGo_spec_local (lnGbHi : Nat → Nat) (bp m jStart : Nat)
    (bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD : Int) :
    ∀ (xs : List Int) (k : Nat),
      (mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs).length = xs.length ∧
      ∀ j < xs.length, ∀ tRhs, xs[j]? = some tRhs →
        (mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs)[j]? =
        some ⟨if Nat.beq (k + j) 0 then ⟨(m + 1 : Int), (m : Int), -(tailM + (m : Int) * bdry16)⟩
              else ⟨((k + j : Nat) : Int) + 1, ((k + j : Nat) : Int), -(pmHi16 + tRhs)⟩,
              if Nat.ble (bp - (k + j)) 1 then ⟨0, 1, pTotHi16⟩
              else ⟨((bp - (k + j) : Nat) : Int) - 1, ((bp - (k + j) : Nat) : Int),
                    pTotHi16 + ((bp - (k + j) : Nat) : Int) * q24ToQ16Ceil ((lnGbHi (bp - (k + j)) : Int) + EPS_FP_Q24)⟩,
              Nat.blt 0 (k + j), lov16, Nat.ble jStart (m + (k + j)),
              (if Nat.beq (k + j) 0 then (lamN, lamD) else (0, 1)).1,
              (if Nat.beq (k + j) 0 then (lamN, lamD) else (0, 1)).2⟩ := by
  intro xs
  induction xs with
  | nil => intro k; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons a rest ih =>
    intro k
    have h := ih (k + 1)
    refine ⟨by simp [mkHalf2SpecsGo, h.1], fun j hj tRhs hv => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      simp only [mkHalf2SpecsGo, List.getElem?_cons_zero, Nat.add_zero]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hv
      have h1 := h.2 j' (by simp at hj; omega) tRhs hv
      simp only [mkHalf2SpecsGo, List.getElem?_cons_succ]
      rwa [show k + 1 + j' = k + (j' + 1) by omega] at h1

/-- Direct `HalfSpecFastValid` soundness of `mkHalf2DPFast` under `W14DpHkzHyp`! -/
theorem mkHalf2DPFast_valid {lnGbHi lnGbLo : Nat → Nat} {s m jStart : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 pmLo16 pmHi16 lamN lamD : Int} {z : Nat → ℝ}
    (hyp : W14DpHkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlamD : 0 < lamD)
    (hpmLo : (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j)
    (hpmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ)) :
    HalfSpecFastValid
      (mkHalf2DPFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD)
      (fun t => ∑ j ∈ Finset.Ico 0 (m + t), z j) := by
  have hm1 := hyp.hm_ge
  have hms := hyp.hm_lt
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  set bp := s - m
  set tailM := if Nat.ble m 1 then 0 else (m : Int) * q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24)
  have hPrefTail := mkPrefLoListGo_eq_local lnGbHi lnGbLo s pTotLoQ24 (m + 1) bp 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.add_zero] at hPrefTail
  have hTr := hkzTailRhsList_spec_local lnGbHi bp
  have hSp := mkHalf2SpecsGo_spec_local lnGbHi bp m jStart
    (q24ToQ16Ceil lnBdryQ24) (q24ToQ16Ceil lnLovQ24) (q24ToQ16Ceil pTotHiQ24) pmHi16 tailM lamN lamD
    (hkzTailRhsList lnGbHi bp) 0
  have htotLo16 : (q24ToQ16Floor pTotLoQ24 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (m + bp), z j := by
    rw [show m + bp = s by dsimp only [bp]; omega]
    exact (q24ToQ16Floor_le pTotLoQ24).trans hyp.htot_lo
  have htotHi16 : ∑ j ∈ Finset.Ico 0 (m + bp), z j ≤ (q24ToQ16Ceil pTotHiQ24 : ℝ) / (D16 : ℝ) := by
    rw [show m + bp = s by dsimp only [bp]; omega]
    exact hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
  unfold HalfSpecFastValid mkHalf2DPFast
  dsimp only
  refine ⟨by omega, by rw [hSp.1, hTr.1], by simp [hPrefTail, bp],
    by simpa using hpmLo, by simpa using hpmHi, htotLo16, htotHi16, ?_, ?_⟩
  · intro t ht pf hget
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [Nat.add_zero]
      by_cases hmx : pmLo16 ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
      · rw [max_eq_right hmx]; exact prefLo16Of_le_dp hyp (by omega)
      · rw [max_eq_left (by omega)]; exact hpmLo
    | succ t' =>
      simp only [List.getElem?_cons_succ] at hget
      rw [hPrefTail, List.getElem?_map, List.getElem?_range (by omega : t' < bp)] at hget
      simp only [Option.map_some, Option.some.injEq] at hget; subst hget
      rw [show m + 1 + t' = m + (t' + 1) by omega]
      exact prefLo16Of_le_dp hyp (by omega)
  · intro t ht sp hget
    have htr_t := hTr.2 t ht
    have hsp_eq := hSp.2 t (by rw [hTr.1]; exact ht) (hkzTailRhs16 lnGbHi (t + 1)) htr_t
    rw [hsp_eq, Option.some.injEq] at hget; subst hget
    simp only [Nat.zero_add]
    have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
      rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases ht0 : Nat.beq t 0 <;> simp [ht0] <;> omega
    · cases ht0 : Nat.beq t 0
      · have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht0
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, AffLine.evalR, Nat.add_zero]
        simp only [Nat.zero_add, Nat.add_zero] at hdiff
        -- Seam step `k = 0`: `P_m - m * z_{m-1} ≤ tailM / D16` DIRECTLY from Dual-HKZ on `[0, m)`!
        have htailM_ineq : (∑ j ∈ Finset.Ico 0 m, z j) - (m : ℝ) * z (m - 1) ≤ (tailM : ℝ) / (D16 : ℝ) := by
          dsimp only [tailM]
          by_cases hm_eq1 : m = 1
          · subst hm_eq1
            have hb : Nat.ble 1 1 = true := rfl
            simp only [hb, ↓reduceIte, Int.cast_zero, zero_div]
            have hico : Finset.Ico 0 1 = {0} := by ext x; simp
            rw [hico, Finset.sum_singleton]; simp
          · have hge2 : 2 ≤ m := by omega
            have hbf : Nat.ble m 1 = false := by
              cases h : Nat.ble m 1
              · rfl
              · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have hd := hyp.hce_dual_lo m hge2 le_rfl m hge2 le_rfl
            simp only [Nat.sub_self] at hd
            have hspM := sum_ico_succ z 0 (m - 1) (Nat.zero_le _)
            rw [show m - 1 + 1 = m by omega] at hspM
            have hlg := le_q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24)
            have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hhm := mul_le_mul_of_nonneg_left hlg hmR.le
            have hcastM : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
            rw [hcastM] at hd
            have hr : (m : ℝ) * ((((lnGbHi m : Int) + epsDualQ24 : Int) : ℝ) / (D24 : ℝ)) =
                ((m : Int) * ((lnGbHi m : Int) + epsDualQ24) : ℝ) / (D24 : ℝ) := by push_cast; ring
            have hr2 : (m : ℝ) * ((q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24) : ℝ) / (D16 : ℝ)) =
                (((m : Int) * q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24) : Int) : ℝ) / (D16 : ℝ) := by
              push_cast; ring
            linarith
        have hbd := hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hzm : (∑ j ∈ Finset.Ico 0 m, z j) - (tailM : ℝ) / (D16 : ℝ) -
            (m : ℝ) * ((q24ToQ16Ceil lnBdryQ24 : ℝ) / (D16 : ℝ)) ≤ (m : ℝ) * z m := by
          have := mul_le_mul_of_nonneg_left hbd hmR.le; linarith
        rw [← hdiff] at hzm
        have h1 : ((m + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) +
            ((-(tailM + (m : Int) * q24ToQ16Ceil lnBdryQ24) : Int) : ℝ) / (D16 : ℝ) ≤
            (m : ℝ) * (∑ j ∈ Finset.Ico 0 (m + 1), z j) := by
          push_cast at hzm ⊢
          have hexp : (m : ℝ) * (∑ j ∈ Finset.Ico 0 (m + 1), z j - ∑ j ∈ Finset.Ico 0 m, z j) =
              (m : ℝ) * ∑ j ∈ Finset.Ico 0 (m + 1), z j - (m : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j := by ring
          have hadd : (tailM : ℝ) / (D16 : ℝ) + (m : ℝ) * ((q24ToQ16Ceil lnBdryQ24 : ℝ) / (D16 : ℝ)) =
              -((-((tailM : ℝ) + (m : ℝ) * (q24ToQ16Ceil lnBdryQ24 : ℝ))) / (D16 : ℝ)) := by
            field_simp [hD16.ne']
          linarith
        exact (div_le_iff₀ (by exact_mod_cast hmR : (0 : ℝ) < ((m : Int) : ℝ))).mpr (by simpa [mul_comm] using h1)
      · have hbeq : Nat.beq t 0 = false := by cases t with | zero => contradiction | succ _ => rfl
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
        have htail := hkz_tail_ineq_gen lnGbHi (a := m) (L := t + 1) (by omega) (fun i hi1 hi2 k hk1 hk2 =>
          hyp.hce_hi i hi1 (by omega) k hk1 (by omega))
        rw [show m + (t + 1) - 1 = m + t by omega] at htail
        have hsp := sum_ico_split z 0 m (m + (t + 1)) (Nat.zero_le m) (by omega)
        rw [← hdiff] at htail
        have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (((t : Int) + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            ((-(pmHi16 + hkzTailRhs16 lnGbHi (t + 1)) : Int) : ℝ) / (D16 : ℝ) ≤
            (t : ℝ) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) := by
          push_cast at htail ⊢
          have hexp : ((t : ℝ) + 1) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + t), z j) =
              ((t : ℝ) + 1) * ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ((t : ℝ) + 1) * ∑ j ∈ Finset.Ico 0 (m + t), z j := by ring
          have hadd : (pmHi16 : ℝ) / (D16 : ℝ) + (hkzTailRhs16 lnGbHi (t + 1) : ℝ) / (D16 : ℝ) =
              -((-((pmHi16 : ℝ) + (hkzTailRhs16 lnGbHi (t + 1) : ℝ))) / (D16 : ℝ)) := by
            field_simp [hD16.ne']
          linarith [hexp, htail, hsp, hpmHi, hadd]
        exact (div_le_iff₀ (by exact_mod_cast htR : (0 : ℝ) < ((t : Int) : ℝ))).mpr (by simpa [mul_comm] using h1)
    · cases hrem : Nat.ble (bp - t) 1
      · have hge2 : 2 ≤ bp - t := by
          by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show bp - t ≤ 1 by omega)) (by rw [hrem]; decide)
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; decide
    · cases hrem : Nat.ble (bp - t) 1
      · have hge2 : 2 ≤ bp - t := by
          by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show bp - t ≤ 1 by omega)) (by rw [hrem]; decide)
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; decide
    · by_cases hrem : bp - t ≤ 1
      · have hb : Nat.ble (bp - t) 1 = true := Nat.ble_eq_true_of_le hrem
        have hte : m + (t + 1) = s := by dsimp only [bp] at hrem; omega
        simp only [hb, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
        rw [hte]; exact hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
      · have hf : Nat.ble (bp - t) 1 = false := by
          cases h : Nat.ble (bp - t) 1
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) hrem
        simp only [hf, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
        set rem := bp - t
        have hrem2 : 2 ≤ rem := by dsimp only [rem]; omega
        have hremR : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr (by omega)
        have hce := hyp.hce_hi (m + t) (by omega) (by omega) rem hrem2 (by dsimp only [rem, bp]; omega)
        rw [show m + t + rem = s by dsimp only [rem, bp]; omega, show m + t + 1 = m + (t + 1) by omega] at hce
        have hsp := sum_ico_split z 0 (m + (t + 1)) s (Nat.zero_le _) (by omega)
        have hlg := le_q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)
        have htot := hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
        have hce' : ((rem - 1 : Nat) : ℝ) * z (m + t) - (∑ j ∈ Finset.Ico (m + (t + 1)) s, z j) ≤
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hlg hremR.le
          have hr : (rem : ℝ) * ((((lnGbHi rem : Int) + EPS_FP_Q24 : Int) : ℝ) / (D24 : ℝ)) =
              ((rem : Int) * ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by push_cast; ring
          linarith
        have hcast : ((rem - 1 : Nat) : ℝ) = (rem : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, ← hdiff] at hce'
        have hmain : (rem : ℝ) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) ≤
            (((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            ((q24ToQ16Ceil pTotHiQ24 + (rem : Int) * q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : Int) : ℝ) / (D16 : ℝ) := by
          push_cast; rw [add_div]
          have hexp : ((rem : ℝ) - 1) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + t), z j) =
              (rem : ℝ) * ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j -
              ((rem : ℝ) - 1) * ∑ j ∈ Finset.Ico 0 (m + t), z j := by ring
          have hr2 : (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) =
              ((rem : ℝ) * (q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) := by ring
          linarith [hexp, hce', hsp, htot, hr2]
        exact (le_div_iff₀ (by exact_mod_cast hremR : (0 : ℝ) < ((rem : Int) : ℝ))).mpr (by simpa [mul_comm] using hmain)
    · cases Nat.beq t 0 <;> simp [hlamD]
    · intro ht0; subst ht0; rfl
    · intro ht0 _
      have hdiff_prev : (∑ j ∈ Finset.Ico 0 (m + t), z j) - (∑ j ∈ Finset.Ico 0 (m + (t - 1)), z j) = z (m + (t - 1)) := by
        have hsum := sum_ico_succ z 0 (m + (t - 1)) (Nat.zero_le _)
        rw [show m + (t - 1) + 1 = m + t by omega] at hsum; linarith
      rw [hdiff_prev, hdiff]
      have hlv := hyp.hlov_hi (m + (t - 1)) (by omega) (by omega)
      rw [show m + (t - 1) + 1 = m + t by omega] at hlv
      exact hlv.trans (le_q24ToQ16Ceil lnLovQ24)

/-- Per-bin validity statement for `D+P` (`W14DpHkzHyp`) modular shards! -/
def W14DPBinValid (lnGbHi lnGbLo : Nat → Nat) (s m jStart cMin boundQ24 : Nat)
    (lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W14DpHkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z →
    lgsR ≤ (lgsRHiQ24 : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j →
    ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ c : Nat, 0 < c ∧ cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ)

/-- **Master `D+P` `W13PLZBellman` Bin Constructor (`w14DPPLZBinValid_of_split`):**
    Reuses `W8BellmanFast.checkHalfSplit_sound` (h1) and `W13PLZBellman.checkHalfPLZSplit_sound` (h2)
    100% VERBATIM — ZERO changes to `W13PLZLayer` / `checkTag8U`! -/
theorem w14DPPLZBinValid_of_split {lnGbHi lnGbLo : Nat → Nat} {s m jStart cMin boundQ24 cInt lnCLo lnCHi : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 pmLo16 pmHi16 lamN lamD h1Val16 h2Val16 : Int}
    {lay10 : W8NatLayer} {t10 : List Nat} {rest1 : List (W8NatLayer × List Nat)}
    {lay20 : W13PLZLayer} {t20 : List Nat} {rest2 : List (W13PLZLayer × List Nat)}
    (hm1 : 1 ≤ m) (hms : m < s) (hcMin : cMin ≤ cInt)
    (hpre : (decide (0 ≤ lamN) && decide (0 < lamD) && decide (pmLo16 ≤ pmHi16) &&
             lnCDivPiFast cInt lnCLo lnCHi &&
             decide ((S24 : Int) * ((cInt : Int) * (D16 : Int) + ceilDiv (lamN * q24ToQ16Ceil lnBdryQ24) lamD + h1Val16 + h2Val16) ≤ (boundQ24 : Int))) = true)
    (h1Head : checkHalfSplitHead (mkHalf1DPFast lnGbHi lnGbLo s m jStart lnLovQ24 epsDualQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD) h1Val16 (lay10 :: rest1.map Prod.fst) = true)
    (h1Lay  : checkLayersSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) pmLo16 pmHi16
                (mkHalf1DPFast lnGbHi lnGbLo s m jStart lnLovQ24 epsDualQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD).specs lay10 t10 rest1 = true)
    (h2Head : checkHalfPLZSplitHead (mkHalf2DPFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD) h2Val16 (lay20 :: rest2.map Prod.fst) = true)
    (h2Lay  : checkLayersPLZSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) (q24ToQ16Floor pTotLoQ24) (q24ToQ16Ceil pTotHiQ24)
                (mkHalf2DPFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD).specs lay20 t20 rest2 = true) :
    W14DPBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 pmLo16 pmHi16 := by
  intro z lgsR hyp hlgsHi hpmLo hpmHi
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hlamN_nn, hlamD_pos⟩, _⟩, hlnCF⟩, hbd_t⟩ := hpre
  set sh16 := q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))
  set bdry16 := q24ToQ16Ceil lnBdryQ24
  set tot16 := (cInt : Int) * (D16 : Int) + ceilDiv (lamN * bdry16) lamD + h1Val16 + h2Val16
  set hf1 := mkHalf1DPFast lnGbHi lnGbLo s m jStart lnLovQ24 epsDualQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD
  set hf2 := mkHalf2DPFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD
  have h1V := mkHalf1DPFast_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)
  have h2V := mkHalf2DPFast_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)
  have hH1 := checkHalfSplit_sound h1V h1Head h1Lay
  have hH2 := checkHalfPLZSplit_sound h2V h2Head h2Lay
  -- Extract exact `stepTermFastR` sums for Half-1 and Half-2
  have hRev := hkzTailRhsRevListEps_spec lnGbHi epsDualQ24 m
  have hSp1 := mkHalf1DPSpecsGo_spec lnGbHi m jStart epsDualQ24
    (match (mkPrefLoListGo lnGbHi lnGbLo s pTotLoQ24 0 m 0 [] ++ [max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)]) with | _ :: p1 :: _ => p1 | _ => 0)
    (q24ToQ16Ceil lnLovQ24) pmHi16 lamN lamD (hkzTailRhsRevListEps lnGbHi epsDualQ24 m) 0
  have hsum1 : ∑ t ∈ Finset.range m, stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) -
      ((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
    have hterm : ∀ t ∈ Finset.range m,
        stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
        (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) +
        (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
        rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
      unfold stepTermFastR; dsimp only [hf1, mkHalf1DPFast]
      rw [List.getD_eq_getElem?_getD,
          hSp1.2 t (by rw [hRev.1]; exact ht_lt) (hkzTailRhs16Eps lnGbHi epsDualQ24 (m - t)) (hRev.2 t ht_lt),
          Option.getD_some]
      simp only [Nat.zero_add]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 t, z j - ∑ j ∈ Finset.Ico 0 (t + 1), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z t := by linarith
      rw [harg, hdiff]
      have hble : (Nat.ble jStart t = true) ↔ jStart ≤ t := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
      have hpsi : (if Nat.ble jStart t = true then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) =
          if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0 := by
        by_cases h : jStart ≤ t
        · rw [hble.mpr h]; simp [h]
        · rw [Bool.eq_false_iff.mpr (mt hble.mp h)]; simp [h]
      rw [hpsi]
      by_cases hm1' : t + 1 = m
      · have hte : t = m - 1 := by omega
        have hb : Nat.beq (t + 1) m = true := by rw [hm1']; exact Nat.beq_refl m
        simp only [hb, ↓reduceIte]; rw [hte]; simp only [↓reduceIte]; push_cast; rw [neg_div]
      · have hne : t ≠ m - 1 := by omega
        have hb : Nat.beq (t + 1) m = false := by
          cases h : Nat.beq (t + 1) m
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hm1'
        simp [hb, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range m, (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) =
        ∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hB : ∑ t ∈ Finset.range m, (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) =
        -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
      rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
      simp [Finset.mem_range, show m - 1 < m by omega]
    rw [hA, hB]; ring
  set tailM := if Nat.ble m 1 then 0 else (m : Int) * q24ToQ16Ceil ((lnGbHi m : Int) + epsDualQ24)
  have hTr := hkzTailRhsList_spec_local lnGbHi (s - m)
  have hSp2 := mkHalf2SpecsGo_spec_local lnGbHi (s - m) m jStart
    (q24ToQ16Ceil lnBdryQ24) (q24ToQ16Ceil lnLovQ24) (q24ToQ16Ceil pTotHiQ24) pmHi16 tailM lamN lamD
    (hkzTailRhsList lnGbHi (s - m)) 0
  have hsum2 : ∑ t ∈ Finset.range (s - m), stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      ((lamN : ℝ) / (lamD : ℝ)) * z m := by
    have hterm : ∀ t ∈ Finset.range (s - m),
        stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
        (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) +
        (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) := by
      intro t ht
      have ht_lt : t < s - m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
        rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
      unfold stepTermFastR; dsimp only [hf2, mkHalf2DPFast]
      rw [List.getD_eq_getElem?_getD,
          hSp2.2 t (by rw [hTr.1]; exact ht_lt) (hkzTailRhs16 lnGbHi (t + 1)) (hTr.2 t ht_lt),
          Option.getD_some]
      simp only [Nat.zero_add]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 (m + t), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z (m + t) := by linarith
      rw [harg, hdiff]
      have hble : (Nat.ble jStart (m + t) = true) ↔ jStart ≤ m + t := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
      have hpsi : (if Nat.ble jStart (m + t) = true then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) =
          if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0 := by
        by_cases h : jStart ≤ m + t
        · rw [hble.mpr h]; simp [h]
        · rw [Bool.eq_false_iff.mpr (mt hble.mp h)]; simp [h]
      rw [hpsi]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hb : Nat.beq t 0 = false := by cases t with | zero => contradiction | succ _ => rfl
        simp [hb, ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range (s - m), (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) =
        ∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => m + t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu; exact ⟨u - m, by simp; omega, by omega⟩
      · intro _ _; rfl
    have hB : ∑ t ∈ Finset.range (s - m), (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) =
        ((lamN : ℝ) / (lamD : ℝ)) * z m := by
      rw [Finset.sum_ite_eq' (Finset.range (s - m)) 0]; simp [Finset.mem_range, show 0 < s - m by omega]
    rw [hA, hB]
  have hsum_all : ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) := by
    by_cases hj : jStart ≤ m
    · rw [max_eq_right hj]; exact sum_ico_split _ jStart m s hj (by omega)
    · rw [max_eq_left (by omega), Finset.Ico_eq_empty_of_le (a := jStart) (b := m) (by omega), Finset.sum_empty, zero_add]
  have hlam_bdry : ((lamN : ℝ) / (lamD : ℝ)) * (z (m - 1) - z m) ≤
      (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) := by
    have h1 : z (m - 1) - z m ≤ (bdry16 : ℝ) / (D16 : ℝ) := hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)
    have hlam_nn : (0 : ℝ) ≤ (lamN : ℝ) / (lamD : ℝ) :=
      div_nonneg (by exact_mod_cast hlamN_nn) (by exact_mod_cast hlamD_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam_nn
    have h3 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := lamN * bdry16) hlamD_pos) hD16.le
    have h4 : ((lamN : ℝ) / (lamD : ℝ)) * ((bdry16 : ℝ) / (D16 : ℝ)) =
        ((lamN * bdry16 : Int) : ℝ) / (lamD : ℝ) / (D16 : ℝ) := by
      push_cast; field_simp [(by exact_mod_cast hlamD_pos : (0 : ℝ) < (lamD : ℝ)).ne', hD16.ne']
    linarith
  have hc_pos : 0 < cInt := (log_theta3_le_psiHatR_of_lnCDivPi (zu := 0) hlnCF hlgsHi).1
  have htheta_sum : ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) :=
    Finset.sum_le_sum fun u _ => (log_theta3_le_psiHatR_of_lnCDivPi (zu := z u) hlnCF hlgsHi).2
  have htot_le : (tot16 : ℝ) / (D16 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) := by
    have hR : ((S24 : Int) : ℝ) * (tot16 : ℝ) ≤ (boundQ24 : ℝ) := by exact_mod_cast hbd_t
    unfold S24 at hR; unfold D16 D24; norm_num at hR ⊢; linarith
  have htot_eq : (tot16 : ℝ) / (D16 : ℝ) =
      (cInt : ℝ) + (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) +
      (h1Val16 : ℝ) / (D16 : ℝ) + (h2Val16 : ℝ) / (D16 : ℝ) := by
    dsimp only [tot16]; push_cast; field_simp [hD16.ne']
  rw [show hf1.len = m from rfl] at hH1
  rw [show hf2.len = s - m from rfl] at hH2
  exact ⟨cInt, hc_pos, hcMin, by linarith [htheta_sum, hsum_all, hsum1, hsum2, hH1, hH2, hlam_bdry, htot_eq, htot_le]⟩

theorem w14DPBinValid_merge {lnGbHi lnGbLo : Nat → Nat} {s m jStart cMin boundQ24 : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W14DPBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 a b)
    (h2 : W14DPBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 b' c) :
    W14DPBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 a c := by
  intro z lgsR hyp hlgs ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 m, z j ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w14DPBinValid_global {lnGbHi lnGbLo : Nat → Nat} {s m jStart cMin boundQ24 : Nat}
    {lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 lo hi : Int}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hm1 : 1 ≤ m) (hms : m < s)
    (hyp : W14DpHkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlgsHi : lgsR ≤ (lgsRHiQ24 : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)
    (hhi : q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int)) ≤ hi)
    (hbin : W14DPBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 epsDualQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 lo hi) :
    ∃ c : Nat, 0 < c ∧ cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans (prefLo16Of_le_dp hyp (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) ≤
        (m : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) + (s : ℝ) * ((splitUQ24 : ℝ) / (D24 : ℝ)) := by
      have hu := hyp.hsplit_U
      push_cast at hu; rw [mul_div_assoc] at hu
      have hcast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hcast] at hu; nlinarith [hsp]
    have h2 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) ≤
        (m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + (s : ℝ) * ((splitUQ24 : ℝ) / (D24 : ℝ)) := by
      nlinarith [hyp.htot_hi, show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    have hdiv := div_le_div_of_nonneg_right h2 hspos.le
    rw [mul_div_cancel_left₀ _ hspos.ne'] at hdiv
    have h3 : ((m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + (s : ℝ) * ((splitUQ24 : ℝ) / (D24 : ℝ))) / (s : ℝ) =
        (((m : Int) * pTotHiQ24 : Int) : ℝ) / ((s : Int) : ℝ) / (D24 : ℝ) + (splitUQ24 : ℝ) / (D24 : ℝ) := by
      push_cast; field_simp [hspos.ne', hD24.ne']
    have hceil := real_le_ceilDiv (a := (m : Int) * pTotHiQ24) (b := (s : Int)) (by omega)
    have h4 := div_le_div_of_nonneg_right hceil hD24.le
    have h5 : (splitUQ24 : ℝ) / (D24 : ℝ) + (ceilDiv ((m : Int) * pTotHiQ24) (s : Int) : ℝ) / (D24 : ℝ) ≤
        (q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int)) : ℝ) / (D16 : ℝ) := by
      have hq := le_q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int))
      push_cast at hq; rw [add_div] at hq; exact hq
    have h6 : (q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int)) : ℝ) / (D16 : ℝ) ≤ (hi : ℝ) / (D16 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le
    linarith
  exact hbin z lgsR hyp hlgsHi hPmLo hPmHi

/-- Per-bin TOP `D+P` DW5 validity (parametric in `splitUQ24` — works for BOTH `DP-Pr` and `DP-SD`!). -/
def W14DPTopDW5BinValid (s m epsTop cap : Nat) (epsDualQ24 splitUQ24 pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 z →
    lgsR ≤ ((lnGbCENat180 s + epsTop : Nat) : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j →
    ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap

theorem w14DPTopDW5Bin_of_4m {s m epsTop b0 b24 b32 bm n0 n24 n32 nm cap : Nat}
    {epsDualQ24 splitUQ24 pmLo16 pmHi16 : Int}
    (hm44 : m ≤ 44)
    (h0  : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 0  1 b0  LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h24 : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 24 1 b24 LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h32 : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 32 1 b32 LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hm  : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m m  1 bm  LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 bm D24 nm 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 nm).toFn ≤ cap) :
    W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hlo hhi
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgs
  exact w12_top_dw5_of_4m hm44
    (by obtain ⟨c, hc, _, hl⟩ := h0  z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h24 z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h32 z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := hm  z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    hexp hcy

theorem w14DPTopDW5Bin_of_4 {s m epsTop b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat}
    {epsDualQ24 splitUQ24 pmLo16 pmHi16 : Int}
    (h0  : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 0  1 b0  LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h24 : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 24 1 b24 LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h32 : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 32 1 b32 LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h44 : W14DPBinValid lnGbHiLit180 lnGbLoLit180 s m 44 1 b44 LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn ≤ cap) :
    W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hlo hhi
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgs
  exact w12_top_dw5_of_4
    (by obtain ⟨c, hc, _, hl⟩ := h0  z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h24 z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h32 z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h44 z lgsR hyp hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    hexp hcy

theorem w14DPTopDW5Bin_merge {s m epsTop cap : Nat} {epsDualQ24 splitUQ24 a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 a b)
    (h2 : W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 b' c) :
    W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 a c := by
  intro z lgsR hyp hlgs ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 m, z j ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w14DPTopDW5Bin_global {s m epsTop cap : Nat} {epsDualQ24 splitUQ24 lo hi : Int}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 epsDualQ24 0 0 splitUQ24 z)
    (hlgs : lgsR ≤ ((lnGbCENat180 s + epsTop : Nat) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 m)
    (hhi : q24ToQ16Ceil splitUQ24 ≤ hi)
    (hbin : W14DPTopDW5BinValid s m epsTop cap epsDualQ24 splitUQ24 lo hi) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  have hm1 := hyp.hm_ge
  have hms := hyp.hm_lt
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans (prefLo16Of_le_dp hyp (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) ≤ (s : ℝ) * ((splitUQ24 : ℝ) / (D24 : ℝ)) := by
      have hu := hyp.hsplit_U
      push_cast at hu; rw [mul_div_assoc] at hu
      have hcast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]
      have htot0 : ∑ j ∈ Finset.Ico 0 s, z j ≤ 0 := by simpa using hyp.htot_hi
      rw [hcast] at hu; nlinarith [hsp, htot0, show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    have hdiv := div_le_div_of_nonneg_right h1 hspos.le
    rw [mul_div_cancel_left₀ _ hspos.ne', mul_div_cancel_left₀ _ hspos.ne'] at hdiv
    exact hdiv.trans ((le_q24ToQ16Ceil splitUQ24).trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le))
  exact hbin z lgsR hyp hlgs hPmLo hPmHi

/-! ## Section 3: `L2-W13` Inner `W13PLZ` Combiner (`w13PLZInnerBinValid_of_split`) -/

private theorem mkHalf2InnerSpecsGo_rel_local (lnGbHi : Nat → Nat) (bp m jStart : Nat)
    (bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 : Int) :
    ∀ (xs : List Int) (k : Nat),
      (mkHalf2InnerSpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs).length =
      (mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs).length ∧
      ∀ j < xs.length, ∀ spI spO,
        (mkHalf2InnerSpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs)[j]? = some spI →
        (mkHalf2SpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD k xs)[j]? = some spO →
        spI.lStep = spO.lStep ∧ spI.enforceLov = spO.enforceLov ∧ spI.lov16 = spO.lov16 ∧
        spI.usePsi = spO.usePsi ∧ spI.lamN = spO.lamN ∧ spI.lamD = spO.lamD ∧
        spI.uStep = (if bp - (k + j) ≤ 1 then ⟨1, 1, tailU16⟩ else spO.uStep) := by
  intro xs
  induction xs with
  | nil => intro k; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons a rest ih =>
    intro k
    have h := ih (k + 1)
    refine ⟨by simp [mkHalf2InnerSpecsGo, mkHalf2SpecsGo, h.1], fun j hj spI spO hI hO => ?_⟩
    cases j with
    | zero =>
      simp only [mkHalf2InnerSpecsGo, mkHalf2SpecsGo, List.getElem?_cons_zero, Option.some.injEq] at hI hO
      subst hI; subst hO
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp only [Nat.add_zero]
      by_cases hrem : bp - k ≤ 1
      · have hb : Nat.ble (bp - k) 1 = true := Nat.ble_eq_true_of_le hrem
        simp [hrem, hb]
      · have hf : Nat.ble (bp - k) 1 = false := by
          cases hb : Nat.ble (bp - k) 1
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hb) hrem
        simp [hrem, hf]
    | succ j' =>
      simp only [mkHalf2InnerSpecsGo, mkHalf2SpecsGo, List.getElem?_cons_succ] at hI hO
      have h1 := h.2 j' (by simp at hj; omega) spI spO hI hO
      rwa [show k + 1 + j' = k + (j' + 1) by omega] at h1

/-- **Drop-In `W12InnerBinValid` Constructor using `W13PLZBellman` for `h2` (`L2-W13`, `s = 97..125`):**
    Enables `W13PLZLayer` shards on `L2` inner blocks with ZERO changes to `W13PLZBellman.lean`! -/
theorem w13PLZInnerBinValid_of_split {lnGbHi lnGbLo : Nat → Nat} {s m jStart cMin boundQ24 cInt lnCLo lnCHi : Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 tailU16 pmLo16 pmHi16 lamN lamD h1Val16 h2Val16 : Int}
    {lay10 : W8NatLayer} {t10 : List Nat} {rest1 : List (W8NatLayer × List Nat)}
    {lay20 : W13PLZLayer} {t20 : List Nat} {rest2 : List (W13PLZLayer × List Nat)}
    (hm1 : 1 ≤ m) (hms : m < s) (hcMin : cMin ≤ cInt)
    (hpre : (decide (0 ≤ lamN) && decide (0 < lamD) && decide (pmLo16 ≤ pmHi16) &&
             lnCDivPiFast cInt lnCLo lnCHi &&
             decide ((S24 : Int) * ((cInt : Int) * (D16 : Int) + ceilDiv (lamN * q24ToQ16Ceil lnBdryQ24) lamD + h1Val16 + h2Val16) ≤ (boundQ24 : Int))) = true)
    (h1Head : checkHalfSplitHead (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD) h1Val16 (lay10 :: rest1.map Prod.fst) = true)
    (h1Lay  : checkLayersSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) pmLo16 pmHi16
                (mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD).specs lay10 t10 rest1 = true)
    (h2Head : checkHalfPLZSplitHead (mkHalf2InnerFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD tailU16) h2Val16 (lay20 :: rest2.map Prod.fst) = true)
    (h2Lay  : checkLayersPLZSplit (q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))) (q24ToQ16Floor pTotLoQ24) (q24ToQ16Ceil pTotHiQ24)
                (mkHalf2InnerFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD tailU16).specs lay20 t20 rest2 = true) :
    W12InnerBinValid lnGbHi lnGbLo s m jStart cMin boundQ24 lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 tailU16 pmLo16 pmHi16 := by
  intro z lgsR hyp htail hlgsHi hpmLo hpmHi
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hlamN_nn, hlamD_pos⟩, _⟩, hlnCF⟩, hbd_t⟩ := hpre
  set sh16 := q24ToQ16Ceil (lgsRHiQ24 - (lnCLo : Int))
  set bdry16 := q24ToQ16Ceil lnBdryQ24
  set tot16 := (cInt : Int) * (D16 : Int) + ceilDiv (lamN * bdry16) lamD + h1Val16 + h2Val16
  set hf1 := mkHalf1Fast lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD
  set hf2O := mkHalf2Fast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD
  set hf2 := mkHalf2InnerFast lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD tailU16
  have h1Eq := mkHalf1Fast_eq_spec lnGbHi lnGbLo s m jStart hm1 lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD
  have h2Eq := mkHalf2Fast_eq_spec lnGbHi lnGbLo s m jStart hms lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD
  have h1V := halfSpecFastValid_of_spec (mkHalf1Spec_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)) h1Eq
  have h2VO := halfSpecFastValid_of_spec (mkHalf2Spec_valid hyp hlamD_pos hpmLo hpmHi (jStart := jStart) (lamN := lamN)) h2Eq
  have htr := hkzTailRhsList_spec_local lnGbHi (s - m)
  have hrel := mkHalf2InnerSpecsGo_rel_local lnGbHi (s - m) m jStart (q24ToQ16Ceil lnBdryQ24)
    (q24ToQ16Ceil lnLovQ24) (q24ToQ16Ceil pTotHiQ24) pmHi16 (hkzTailRhs16 lnGbHi m) lamN lamD tailU16
    (hkzTailRhsList lnGbHi (s - m)) 0
  have h2V : HalfSpecFastValid hf2 (fun t => ∑ j ∈ Finset.Ico 0 (m + t), z j) := by
    refine ⟨h2VO.1, by dsimp only [hf2, mkHalf2InnerFast]; rw [hrel.1]; exact h2VO.2.1,
      h2VO.2.2.1, h2VO.2.2.2.1, h2VO.2.2.2.2.1, h2VO.2.2.2.2.2.1, h2VO.2.2.2.2.2.2.1, h2VO.2.2.2.2.2.2.2.1, ?_⟩
    intro t ht spI hgetI
    have hlen : t < hf2O.specs.length := by rw [h2Eq.2.1]; exact ht
    set spO := hf2O.specs[t]'hlen
    have hgetO : hf2O.specs[t]? = some spO := List.getElem?_eq_getElem hlen
    have hVOt := h2VO.2.2.2.2.2.2.2.2 t ht spO hgetO
    have hr := hrel.2 t (by rw [htr.1]; exact ht) spI spO hgetI hgetO
    simp only [Nat.zero_add] at hr
    obtain ⟨hl, henf, hlov, hpsi, hln, hld, hu⟩ := hr
    refine ⟨hl ▸ hVOt.1, hl ▸ hVOt.2.1, hl ▸ hVOt.2.2.1, ?_, ?_, ?_, hld ▸ hVOt.2.2.2.2.2.2.1,
            henf ▸ hVOt.2.2.2.2.2.2.2.1, fun ht0 h => hlov ▸ hVOt.2.2.2.2.2.2.2.2 ht0 (henf ▸ h)⟩
    · by_cases hrem : s - m - t ≤ 1
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]; dsimp; omega
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]; exact hVOt.2.2.2.1
    · by_cases hrem : s - m - t ≤ 1
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]; dsimp; omega
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]; exact hVOt.2.2.2.2.1
    · by_cases hrem : s - m - t ≤ 1
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]
        unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]
        change t < s - m at ht
        have hmt : m + t = s - 1 := by omega
        have hstep : ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j = (∑ j ∈ Finset.Ico 0 (m + t), z j) + z (m + t) := by
          rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]
        rw [hstep, hmt]; linarith
      · simp only [hrem, ↓reduceIte] at hu; rw [hu]; exact hVOt.2.2.2.2.2.1
  have hH1 := checkHalfSplit_sound h1V h1Head h1Lay
  have hH2 := checkHalfPLZSplit_sound h2V h2Head h2Lay
  have hsum1 : ∑ t ∈ Finset.range m, stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) -
      ((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
    have hterm : ∀ t ∈ Finset.range m,
        stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
        (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) +
        (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
        rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
      unfold stepTermFastR
      rw [List.getD_eq_getElem?_getD, h1Eq.2.2.2.2.2.2.2.2 t ht_lt, Option.getD_some]
      unfold mkHalf1Spec; dsimp only
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht_lt]), Array.getElem_ofFn, Option.getD_some]
      simp only [decide_eq_true_eq]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 t, z j - ∑ j ∈ Finset.Ico 0 (t + 1), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z t := by linarith
      rw [harg, hdiff]
      by_cases hm1' : t + 1 = m
      · have hte : t = m - 1 := by omega
        simp only [hm1', ↓reduceIte]; rw [hte]; simp only [↓reduceIte]; push_cast; rw [neg_div]
      · have hne : t ≠ m - 1 := by omega
        simp [hm1', hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range m, (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) =
        ∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hB : ∑ t ∈ Finset.range m, (if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) else 0) =
        -((lamN : ℝ) / (lamD : ℝ)) * z (m - 1) := by
      rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]; simp [Finset.mem_range, show m - 1 < m by omega]
    rw [hA, hB]; ring
  have hsum2 : ∑ t ∈ Finset.range (s - m), stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      ((lamN : ℝ) / (lamD : ℝ)) * z m := by
    have hterm : ∀ t ∈ Finset.range (s - m),
        stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
        (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) +
        (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) := by
      intro t ht
      have ht_lt : t < s - m := Finset.mem_range.mp ht
      have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
        rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
      have hlenI : t < hf2.specs.length := by
        have h := h2Eq.2.1; dsimp only [mkHalf2Fast] at h
        dsimp only [hf2, mkHalf2InnerFast]; rw [hrel.1, h]; exact ht_lt
      have hlenO : t < hf2O.specs.length := by rw [h2Eq.2.1]; exact ht_lt
      set spI := hf2.specs[t]'hlenI
      set spO := hf2O.specs[t]'hlenO
      have hr := hrel.2 t (by rw [htr.1]; exact ht_lt) spI spO (List.getElem?_eq_getElem hlenI) (List.getElem?_eq_getElem hlenO)
      have hspO_eq : spO = (mkHalf2Spec lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD).specs.getD t defaultStepSpec := by
        have hget := h2Eq.2.2.2.2.2.2.2.2 t ht_lt
        rw [List.getElem?_eq_getElem hlenO, Option.some.injEq] at hget; exact hget
      unfold stepTermFastR
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlenI, Option.getD_some]
      change (if spI.usePsi = true then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 (m + t), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) else 0) +
          ((spI.lamN : ℝ) / (spI.lamD : ℝ)) * ((∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j)) = _
      rw [hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hspO_eq]
      unfold mkHalf2Spec; dsimp only
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht_lt]), Array.getElem_ofFn, Option.getD_some]
      simp only [decide_eq_true_eq]
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 (m + t), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j =
          (sh16 : ℝ) / (D16 : ℝ) - z (m + t) := by linarith
      rw [harg, hdiff]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · simp [ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range (s - m), (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) =
        ∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => m + t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu; exact ⟨u - m, by simp; omega, by omega⟩
      · intro _ _; rfl
    have hB : ∑ t ∈ Finset.range (s - m), (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z m else 0) =
        ((lamN : ℝ) / (lamD : ℝ)) * z m := by
      rw [Finset.sum_ite_eq' (Finset.range (s - m)) 0]; simp [Finset.mem_range, show 0 < s - m by omega]
    rw [hA, hB]
  have hsum_all : ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) := by
    by_cases hj : jStart ≤ m
    · rw [max_eq_right hj]; exact sum_ico_split _ jStart m s hj (by omega)
    · rw [max_eq_left (by omega), Finset.Ico_eq_empty_of_le (a := jStart) (b := m) (by omega), Finset.sum_empty, zero_add]
  have hlam_bdry : ((lamN : ℝ) / (lamD : ℝ)) * (z (m - 1) - z m) ≤
      (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) := by
    have h1 : z (m - 1) - z m ≤ (bdry16 : ℝ) / (D16 : ℝ) := hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)
    have hlam_nn : (0 : ℝ) ≤ (lamN : ℝ) / (lamD : ℝ) :=
      div_nonneg (by exact_mod_cast hlamN_nn) (by exact_mod_cast hlamD_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam_nn
    have h3 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := lamN * bdry16) hlamD_pos) hD16.le
    have h4 : ((lamN : ℝ) / (lamD : ℝ)) * ((bdry16 : ℝ) / (D16 : ℝ)) =
        ((lamN * bdry16 : Int) : ℝ) / (lamD : ℝ) / (D16 : ℝ) := by
      push_cast; field_simp [(by exact_mod_cast hlamD_pos : (0 : ℝ) < (lamD : ℝ)).ne', hD16.ne']
    linarith
  have hc_pos : 0 < cInt := (log_theta3_le_psiHatR_of_lnCDivPi (zu := 0) hlnCF hlgsHi).1
  have htheta_sum : ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) :=
    Finset.sum_le_sum fun u _ => (log_theta3_le_psiHatR_of_lnCDivPi (zu := z u) hlnCF hlgsHi).2
  have htot_le : (tot16 : ℝ) / (D16 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) := by
    have hR : ((S24 : Int) : ℝ) * (tot16 : ℝ) ≤ (boundQ24 : ℝ) := by exact_mod_cast hbd_t
    unfold S24 at hR; unfold D16 D24; norm_num at hR ⊢; linarith
  have htot_eq : (tot16 : ℝ) / (D16 : ℝ) =
      (cInt : ℝ) + (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) +
      (h1Val16 : ℝ) / (D16 : ℝ) + (h2Val16 : ℝ) / (D16 : ℝ) := by
    dsimp only [tot16]; push_cast; field_simp [hD16.ne']
  rw [show hf1.len = m from rfl] at hH1
  rw [show hf2.len = s - m from rfl] at hH2
  exact ⟨cInt, hc_pos, hcMin, by linarith [htheta_sum, hsum_all, hsum1, hsum2, hH1, hH2, hlam_bdry, htot_eq, htot_le]⟩

/-! ## Section 4: 1-Shift `s_trim` Exact Full-Lattice Dual-SVP & Tight Spread Theorems (`#1336`) -/

/-- **1-Shift `s_trim` Exactness (`#1336`):**
    If `2 * D_fp i < D_fp (j - 1)` for all `i < s_trim` (where `D_fp` approximates exact squared GS norms
    `r_sq` within relative error `1/4`), then `r_sq i < r_sq (j - 1)` for all `i < s_trim`.
    Hence ANY integer dual coordinate vector `y` with a nonzero entry at some `i₀ < s_trim` satisfies
    `∑_u (L_inv u · y)^2 ≥ y_{i₀}^2 / r_sq i₀ > 1 / r_sq (j - 1) ≥ λ₁(L_{[0,j)}^*)^2` — so EVERY shortest
    dual vector of `L_{[0,j)}^*` is supported on `[s_trim, j)` (`λ₁(π_{s_trim}(L_{[0,j)})^*) = λ₁(L_{[0,j)}^*)`)! -/
theorem strim_exact_zero_prefix {j s_trim : Nat} {r_sq D_fp : Nat → ℝ} {y : Nat → ℤ} {w_sq : ℝ}
    (hj : 1 ≤ j) (hs_le : s_trim < j)
    (hr_pos : ∀ i < j, 0 < r_sq i)
    (hrel : ∀ i < j, (3 : ℝ) / 4 * r_sq i ≤ D_fp i ∧ D_fp i ≤ (5 : ℝ) / 4 * r_sq i)
    (htrim_lt : ∀ i < s_trim, 2 * D_fp i < D_fp (j - 1))
    -- Lower-triangular dual-norm lower bound at the FIRST nonzero coordinate `i₀` (`(A⁻¹ᵀ y)_{i₀} = y_{i₀} / r_{i₀}`):
    (hfirst : ∀ i₀ < j, y i₀ ≠ 0 → (∀ i < i₀, y i = 0) → ((y i₀ : ℝ) ^ 2) / r_sq i₀ ≤ w_sq)
    (hw_le : w_sq ≤ 1 / r_sq (j - 1)) :
    ∀ i < s_trim, y i = 0 := by
  by_contra hnot
  push_neg at hnot
  -- Pick the minimal `i₀ < s_trim` with `y i₀ ≠ 0`
  have hex : ∃ i₀, i₀ < s_trim ∧ y i₀ ≠ 0 := hnot
  classical
  let i₀ := Nat.find hex
  have hi₀_spec : i₀ < s_trim ∧ y i₀ ≠ 0 := Nat.find_spec hex
  have hi₀_min : ∀ i < i₀, y i = 0 := fun i hi => by
    by_contra hne
    exact Nat.find_min hex hi ⟨hi.trans hi₀_spec.1, hne⟩
  have hlb := hfirst i₀ (hi₀_spec.1.trans hs_le) hi₀_spec.2 hi₀_min
  have hy1 : (1 : ℝ) ≤ (y i₀ : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |y i₀| := Int.one_le_abs hi₀_spec.2
    have hR : (1 : ℝ) ≤ |(y i₀ : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (y i₀ : ℝ)]
  have hri : 0 < r_sq i₀ := hr_pos i₀ (hi₀_spec.1.trans hs_le)
  have hrj : 0 < r_sq (j - 1) := hr_pos (j - 1) (by omega)
  have hlt_r : r_sq i₀ < r_sq (j - 1) := by
    have h1 := (hrel i₀ (hi₀_spec.1.trans hs_le)).1
    have h2 := (hrel (j - 1) (by omega)).2
    have h3 := htrim_lt i₀ hi₀_spec.1
    linarith
  have h1 : 1 / r_sq (j - 1) < 1 / r_sq i₀ := one_div_lt_one_div_of_lt hri hlt_r
  have h2 : 1 / r_sq i₀ ≤ (y i₀ : ℝ) ^ 2 / r_sq i₀ := div_le_div_of_nonneg_right hy1 hri.le
  linarith

/-- **1-Shift `s_trim` Tight Unconditional Spread Bound (`#1336`):**
    On a `q2`-LLL-reduced prefix `[0, j)` (`r_sq u ≤ q2 * r_sq (u + 1)`, `q2 ≥ 1`) with
    `2 * D_fp s_trim ≥ D_fp (j - 1)` and relative error `ε` (`0 ≤ ε < 1/2`), EVERY pair `a, b ∈ [s_trim, j)`
    satisfies `r_sq a / r_sq b ≤ ((2 * (1 + ε)) / (1 - ε)) * q2 ^ (j - 1 - s_trim)`
    (at `ε ≤ 1/400`, `2.01 * (50/37)^{m-1}` = `≤ 24.47` bits squared = `12.23` bits unsquared at `m = 55`!). -/
theorem strim_spread_le {j s_trim : Nat} {r_sq D_fp : Nat → ℝ} {q2 ε : ℝ}
    (hj : 1 ≤ j) (hs_le : s_trim < j) (hq2 : 1 ≤ q2) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hr_pos : ∀ i < j, 0 < r_sq i)
    (hlll : ∀ i, i + 1 < j → r_sq i ≤ q2 * r_sq (i + 1))
    (hrel : ∀ i < j, (1 - ε) * r_sq i ≤ D_fp i ∧ D_fp i ≤ (1 + ε) * r_sq i)
    (htrim_ge : D_fp (j - 1) ≤ 2 * D_fp s_trim) :
    ∀ a b, s_trim ≤ a → a < j → s_trim ≤ b → b < j →
      r_sq a / r_sq b ≤ (2 * (1 + ε) / (1 - ε)) * q2 ^ (j - 1 - s_trim) := by
  have hchain : ∀ u d, u + d < j → r_sq u ≤ q2 ^ d * r_sq (u + d) := by
    intro u d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hud
      have h1 := ih (by omega)
      have h2 := hlll (u + d') (by omega)
      have h3 : q2 ^ d' * r_sq (u + d') ≤ q2 ^ d' * (q2 * r_sq (u + d' + 1)) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) d')
      have hpow : q2 ^ d' * (q2 * r_sq (u + d' + 1)) = q2 ^ (d' + 1) * r_sq (u + (d' + 1)) := by
        rw [pow_succ]; ring
      linarith
  have hc_ge1 : (1 : ℝ) ≤ 2 * (1 + ε) / (1 - ε) := by
    rw [one_le_div (by linarith)]; linarith
  intro a b ha1 ha2 hb1 hb2
  have hrb := hr_pos b hb2
  by_cases hab : a ≤ b
  · have h1 := hchain a (b - a) (by omega)
    rw [Nat.add_sub_cancel' hab] at h1
    have hpow_le : q2 ^ (b - a) ≤ q2 ^ (j - 1 - s_trim) :=
      pow_le_pow_right₀ hq2 (by omega)
    have hdiv : r_sq a / r_sq b ≤ q2 ^ (b - a) := (div_le_iff₀ hrb).mpr h1
    calc r_sq a / r_sq b ≤ q2 ^ (b - a) := hdiv
      _ ≤ q2 ^ (j - 1 - s_trim) := hpow_le
      _ ≤ (2 * (1 + ε) / (1 - ε)) * q2 ^ (j - 1 - s_trim) :=
          le_mul_of_one_le_left (pow_nonneg (by linarith) _) hc_ge1
  · have hba : b < a := by omega
    have h1 := hchain a (j - 1 - a) (by omega)
    rw [show a + (j - 1 - a) = j - 1 by omega] at h1
    have h2 : r_sq (j - 1) ≤ (2 * (1 + ε) / (1 - ε)) * r_sq s_trim := by
      have hlo := (hrel (j - 1) (by omega)).1
      have hhi := (hrel s_trim hs_le).2
      have hmul : (1 - ε) * r_sq (j - 1) ≤ 2 * (1 + ε) * r_sq s_trim := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 1 - ε by linarith)
      rw [mul_div_cancel_left₀ _ (show (1 - ε) ≠ 0 by linarith)] at hdiv
      simpa [mul_div_right_comm] using hdiv
    have h3 := hchain s_trim (b - s_trim) (by omega)
    rw [Nat.add_sub_cancel' hb1] at h3
    have hcomb : r_sq a ≤ (2 * (1 + ε) / (1 - ε)) * q2 ^ ((j - 1 - a) + (b - s_trim)) * r_sq b := by
      calc r_sq a ≤ q2 ^ (j - 1 - a) * r_sq (j - 1) := h1
        _ ≤ q2 ^ (j - 1 - a) * ((2 * (1 + ε) / (1 - ε)) * r_sq s_trim) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        _ ≤ q2 ^ (j - 1 - a) * ((2 * (1 + ε) / (1 - ε)) * (q2 ^ (b - s_trim) * r_sq b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (pow_nonneg (by linarith) _)
        _ = (2 * (1 + ε) / (1 - ε)) * q2 ^ ((j - 1 - a) + (b - s_trim)) * r_sq b := by
            rw [pow_add]; ring
    have hpow_le : q2 ^ ((j - 1 - a) + (b - s_trim)) ≤ q2 ^ (j - 1 - s_trim) :=
      pow_le_pow_right₀ hq2 (by omega)
    have hdiv : r_sq a / r_sq b ≤ (2 * (1 + ε) / (1 - ε)) * q2 ^ ((j - 1 - a) + (b - s_trim)) :=
      (div_le_iff₀ hrb).mpr hcomb
    exact hdiv.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-- **Dual-SVP to `hce_dual_lo` Log Inequality (and `k = 2` Auto-Lovász):**
    Converts `1 / b_sq (j - 1) ≤ exp(epsDualQ24 / D24) * γ_CE(k) * (∏_{u=j-k}^{j-1} 1 / b_sq u)^(1/k)`
    into `∑_{u=j-k}^{j-2} z u - (k - 1) * z (j - 1) ≤ k * (lnGbCENat180 k + epsDualQ24) / D24`
    for ANY `avg : ℝ` (`z u := Real.log (b_sq u) - avg`)! -/
theorem dual_hkz_log_of_full_dual_svp {j k : Nat} {epsDualQ24 : Int} {b_sq : Nat → ℝ} {avg : ℝ}
    (hk2 : 2 ≤ k) (hk180 : k ≤ 180) (hkj : k ≤ j)
    (hb : ∀ u ∈ Finset.Ico (j - k) j, 0 < b_sq u)
    (hdual : (b_sq (j - 1))⁻¹ ≤
      Real.exp ((epsDualQ24 : ℝ) / (D24 : ℝ)) * ((gammaBarRatCE180 k : Rat) : ℝ) *
        (∏ u ∈ Finset.Ico (j - k) j, (b_sq u)⁻¹) ^ ((1 : ℝ) / (k : ℝ))) :
    let z : Nat → ℝ := fun u => Real.log (b_sq u) - avg
    (∑ u ∈ Finset.Ico (j - k) (j - 1), z u) - ((k - 1 : Nat) : ℝ) * z (j - 1) ≤
      ((k : Int) * ((lnGbCENat180 k : Int) + epsDualQ24) : ℝ) / (D24 : ℝ) := by
  intro z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgb_pos : 0 < ((gammaBarRatCE180 k : Rat) : ℝ) := gammaBarRatCE180_pos_real (by omega) hk180
  have hprod_pos : 0 < ∏ u ∈ Finset.Ico (j - k) j, (b_sq u)⁻¹ :=
    Finset.prod_pos fun u hu => inv_pos.mpr (hb u hu)
  have hbj_pos : 0 < b_sq (j - 1) := hb (j - 1) (Finset.mem_Ico.mpr (by omega))
  have hlog := Real.log_le_log (inv_pos.mpr hbj_pos) hdual
  rw [Real.log_inv,
      Real.log_mul (mul_pos (Real.exp_pos _) hgb_pos).ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hgb_pos.ne',
      Real.log_exp, Real.log_rpow hprod_pos,
      Real.log_prod (fun u hu => (inv_pos.mpr (hb u hu)).ne')] at hlog
  have hsum_inv : ∑ u ∈ Finset.Ico (j - k) j, Real.log ((b_sq u)⁻¹) =
      -(∑ u ∈ Finset.Ico (j - k) j, Real.log (b_sq u)) := by
    simp only [Real.log_inv, Finset.sum_neg_distrib]
  rw [hsum_inv] at hlog
  have hce : Real.log ((gammaBarRatCE180 k : Rat) : ℝ) ≤ (lnGbCENat180 k : ℝ) / (D24 : ℝ) := by
    unfold D24; exact lnGbCENat180_spec hk2 hk180
  have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
  rw [mul_add, mul_add, ← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
  have hsplit : ∑ u ∈ Finset.Ico (j - k) j, Real.log (b_sq u) =
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (b_sq u)) + Real.log (b_sq (j - 1)) := by
    have hico : Finset.Ico (j - k) j = insert (j - 1) (Finset.Ico (j - k) (j - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), add_comm]
  rw [hsplit] at hmul
  have hz_sum : ∑ u ∈ Finset.Ico (j - k) (j - 1), z u =
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (b_sq u)) - ((k - 1 : Nat) : ℝ) * avg := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show j - 1 - (j - k) = k - 1 by omega]
  rw [hz_sum]
  have hkm1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  dsimp only [z]
  have hce_mul := mul_le_mul_of_nonneg_left hce hk_pos.le
  push_cast
  have hrew : (k : ℝ) * ((lnGbCENat180 k : ℝ) / (D24 : ℝ)) + (k : ℝ) * ((epsDualQ24 : ℝ) / (D24 : ℝ)) =
      (k : ℝ) * ((lnGbCENat180 k : ℝ) + (epsDualQ24 : ℝ)) / (D24 : ℝ) := by ring
  rw [hkm1]
  linarith [hmul, hce_mul, hrew]

/-! ## Section 5: `DROP_21_Q24` & Reversal Dual-HKZ Drop Bound (`s ≤ 180`) -/

/-- Certified `exp(244210000 / D24) ≤ 2 ^ 21` (`21 bits`, covers `β = 171..180` inside `EnumTablesOk`'s `[-24, 45]`). -/
def DROP_21_Q24 : Nat := 244210000

private theorem check_drop21_exp : expMulCheckNat 1 DROP_21_Q24 D24 (2 ^ 21) 1 = true := by decide

theorem exp_drop21_le_2p21 : Real.exp ((DROP_21_Q24 : ℝ) / (D24 : ℝ)) ≤ (2 : ℝ) ^ (21 : Nat) := by
  have h := (expMulCheckNat_sound check_drop21_exp).2.2
  have h1 : Real.exp ((DROP_21_Q24 : ℝ) / (D24 : ℝ)) ≤ 2097152 := by simpa using h
  exact h1.trans (by norm_num)

/-- **Dual-HKZ Half Drop Bound (via 8-Line Reversal):**
    If `dropTbl : Nat → Nat` satisfies the exact HKZ drop step inequality at `epsDualQ24`,
    then ANY Dual-HKZ block `[a0, b0)` satisfies `z a - z b ≤ dropTbl (b - a + 1) / D24` for all `a0 ≤ a ≤ b < b0`! -/
theorem dual_hkz_half_drop_le {a0 b0 : Nat} {epsDualQ24 : Int} {dropTbl : Nat → Nat} {z : Nat → ℝ}
    (hstep : ∀ d, 2 ≤ d → d ≤ b0 - a0 →
      ((d : Int) * ((lnGbCENat180 d : Int) + epsDualQ24) : ℝ) +
        (∑ r ∈ Finset.Ico 2 d, (dropTbl r : ℝ)) ≤ ((d - 1 : Nat) : ℝ) * (dropTbl d : ℝ))
    (hdual : ∀ j, a0 + 2 ≤ j → j ≤ b0 → ∀ k, 2 ≤ k → a0 + k ≤ j →
      (∑ u ∈ Finset.Ico (j - k) (j - 1), z u) - ((k - 1 : Nat) : ℝ) * z (j - 1) ≤
        ((k : Int) * ((lnGbCENat180 k : Int) + epsDualQ24) : ℝ) / (D24 : ℝ)) :
    ∀ a b, a0 ≤ a → a ≤ b → b < b0 → z a - z b ≤ (dropTbl (b - a + 1) : ℝ) / (D24 : ℝ) := by
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  -- Strong induction on `d = b - a + 1`!
  have hind : ∀ d, ∀ a b, a0 ≤ a → a ≤ b → b < b0 → b - a + 1 = d →
      z a - z b ≤ (dropTbl d : ℝ) / (D24 : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b ha hab hb hlen
      by_cases hd1 : d ≤ 1
      · have heq : a = b := by omega
        subst heq; simp; positivity
      · have hd2 : 2 ≤ d := by omega
        have hd_le : d ≤ b0 - a0 := by omega
        have hce := hdual (b + 1) (by omega) (by omega) d hd2 (by omega)
        rw [show b + 1 - d = a by omega, show b + 1 - 1 = b by omega] at hce
        -- Identity: `(d - 1)(z a - z b) = (∑_{u=a}^{b-1} z u - (d - 1) z b) + ∑_{u=a+1}^{b-1} (z a - z u)`!
        have hid : ((d - 1 : Nat) : ℝ) * (z a - z b) =
            ((∑ u ∈ Finset.Ico a b, z u) - ((d - 1 : Nat) : ℝ) * z b) +
            ∑ u ∈ Finset.Ico (a + 1) b, (z a - z u) := by
          have hsp : ∑ u ∈ Finset.Ico a b, z u = z a + ∑ u ∈ Finset.Ico (a + 1) b, z u := by
            have hico : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.sum_insert (by simp)]
          have hsub : ∑ u ∈ Finset.Ico (a + 1) b, (z a - z u) =
              ((d - 2 : Nat) : ℝ) * z a - ∑ u ∈ Finset.Ico (a + 1) b, z u := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                show b - (a + 1) = d - 2 by omega]
          have hcast : ((d - 1 : Nat) : ℝ) = ((d - 2 : Nat) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hsp, hsub, hcast]; ring
        have hsum_ih : ∑ u ∈ Finset.Ico (a + 1) b, (z a - z u) ≤
            (∑ r ∈ Finset.Ico 2 d, (dropTbl r : ℝ)) / (D24 : ℝ) := by
          have h1 : ∑ u ∈ Finset.Ico (a + 1) b, (z a - z u) ≤
              ∑ u ∈ Finset.Ico (a + 1) b, (dropTbl (u - a + 1) : ℝ) / (D24 : ℝ) :=
            Finset.sum_le_sum fun u hu => by
              simp only [Finset.mem_Ico] at hu
              exact ih (u - a + 1) (by omega) a u ha (by omega) (by omega) rfl
          have hbij : ∑ u ∈ Finset.Ico (a + 1) b, (dropTbl (u - a + 1) : ℝ) / (D24 : ℝ) =
              (∑ r ∈ Finset.Ico 2 d, (dropTbl r : ℝ)) / (D24 : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_bij (fun u _ => u - a + 1) ?_ ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
            · intro u1 hu1 u2 hu2 h; simp only [Finset.mem_Ico] at hu1 hu2; omega
            · intro r hr; simp only [Finset.mem_Ico] at hr
              exact ⟨a + r - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro _ _; rfl
          exact h1.trans_eq hbij
        have htot : ((d - 1 : Nat) : ℝ) * (z a - z b) ≤
            (((d - 1 : Nat) : ℝ) * (dropTbl d : ℝ)) / (D24 : ℝ) := by
          have hs := div_le_div_of_nonneg_right (hstep d hd2 hd_le) hD24.le
          rw [add_div] at hs
          linarith [hid, hce, hsum_ih, hs]
        have hdm1 : (0 : ℝ) < ((d - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul : ((d - 1 : Nat) : ℝ) * (z a - z b) ≤ ((d - 1 : Nat) : ℝ) * ((dropTbl d : ℝ) / (D24 : ℝ)) := by
          simpa [mul_div_assoc] using htot
        exact le_of_mul_le_mul_left hmul hdm1
  intro a b ha hab hb
  exact hind (b - a + 1) a b ha hab hb rfl

#print axioms hkz_tail_ineq_gen_eps
#print axioms dual_hkz_head_ineq_eps
#print axioms mkHalf1DPFast_valid
#print axioms mkHalf2DPFast_valid
#print axioms mkHalf2DPFast_jStart_eq_zero
#print axioms w14DPPLZBinValid_of_split
#print axioms w13PLZInnerBinValid_of_split
#print axioms strim_exact_zero_prefix
#print axioms strim_spread_le
#print axioms dual_hkz_log_of_full_dual_svp
#print axioms exp_drop21_le_2p21
#print axioms dual_hkz_half_drop_le

end HermiteSVP.W14.DualPrimal
