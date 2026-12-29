import Submission.Tower.FullStep0S8

/-!
# Projected Sub-Block `subHalfDev`, `UVecOptValid` & Core-10 `fpRTop` (`FullStep0UVec`)

Pure mathematical layer powering `FullStep0S8Top.lean` and `FullStep0Bridge.lean`:
1. `subHalfDev B off n m` and `subHalfDevRev B off n m := subHalfDev B off n (n - m)`.
2. `subHalfDev_le_of_lll` (`0.99-LLL` initial bound for `uvecOptValid_initLLL`).
3. `subHalfDev_le_of_bD_le` (exact monotonicity under `fpLLLRange` via `bD`!).
4. `uvecOptValid_sub_{primal,dual}` and `uvecOptValid_subRev_{primal,dual}`.
5. `subHalfDev_{one,last}_exp` (extracting `√gsSq off` and `√gsSq (off + n - 1)` bounds).
6. `step0_uvec28_eval_le` / `step0_core10_ratio_bound` (exact `18`-point Core-10 ratio bound!).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: `subHalfDev` & `subHalfDevRev`
-- =====================================================================

noncomputable def subHalfDev {k : Nat} (B : Fin k → Fin k → Int) (off n m : Nat) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i ∈ Finset.range m, Real.log (gsSq (rowToCol B) (off + i))) -
      ((m : ℝ) / (n : ℝ)) * (∑ i ∈ Finset.range n, Real.log (gsSq (rowToCol B) (off + i))))

noncomputable def subHalfDevRev {k : Nat} (B : Fin k → Fin k → Int) (off n m : Nat) : ℝ :=
  subHalfDev B off n (n - m)

theorem subHalfDev_congr {k off n m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (h : ∀ i < n, gsSq (rowToCol B1) (off + i) = gsSq (rowToCol B2) (off + i)) (hm : m ≤ n) :
    subHalfDev B1 off n m = subHalfDev B2 off n m := by
  unfold subHalfDev
  congr 2
  · exact Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.mp hi; omega)]
  · congr 1; exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem subHalfDev_zero {k off n : Nat} (B : Fin k → Fin k → Int) :
    subHalfDev B off n 0 = 0 := by
  unfold subHalfDev; simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, zero_mul, sub_zero, mul_zero]

theorem subHalfDev_self {k off n : Nat} (hn : 1 ≤ n) (B : Fin k → Fin k → Int) :
    subHalfDev B off n n = 0 := by
  unfold subHalfDev
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [div_self hnp, one_mul, sub_self, mul_zero]

theorem subHalfDev_eq_dev {k off n m : Nat} (hn : 1 ≤ n) (hm : m ≤ n) (hmk : off + n ≤ k)
    (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) :
    subHalfDev B off n m =
      (1 / 2 : ℝ) * (dev (rowToCol B) (off + m) -
        (((n - m : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off -
        ((m : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n)) := by
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdetC : (rowToCol B).det ≠ 0 := by
    have : rowToCol B = (Matrix.of B).transpose := rfl
    rwa [this, Matrix.det_transpose]
  have hgs_pos : ∀ i < n, 0 < gsSq (rowToCol B) (off + i) := fun i hi => by
    rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
    exact_mod_cast (bStar_props B hdet (off + i) (by omega)).2.1
  have hsum_log : ∀ r ≤ n,
      ∑ i ∈ Finset.range r, Real.log (gsSq (rowToCol B) (off + i)) =
        logVol (rowToCol B) (off + r) - logVol (rowToCol B) off := fun r hr => by
    rw [logVol_sub_eq_log_prod_gsSq hdetC off r,
        Real.log_prod fun i hi => (hgs_pos i (by have := Finset.mem_range.mp hi; omega)).ne']
  have hsub : ((n - m : Nat) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm
  unfold subHalfDev dev
  rw [hsum_log m hm, hsum_log n le_rfl, hsub]
  simp only [Nat.cast_add]
  field_simp [hnp]
  ring

theorem subHalfDev_one_exp {k off n : Nat} (hn : 1 ≤ n) (hoff : off + n ≤ k)
    {B : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0) :
    Real.exp (subHalfDev B off n 1) =
      Real.sqrt (gsSq (rowToCol B) off) /
        (∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i)) ^ ((1 : ℝ) / (2 * (n : ℝ))) := by
  have hgs_pos : ∀ i < n, 0 < gsSq (rowToCol B) (off + i) := fun i hi => by
    rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
    exact_mod_cast (bStar_props B hdet (off + i) (by omega)).2.1
  have hprod_pos : 0 < ∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i) :=
    Finset.prod_pos fun i hi => hgs_pos i (Finset.mem_range.mp hi)
  have h0_pos : 0 < gsSq (rowToCol B) off := by simpa only [Nat.add_zero] using hgs_pos 0 (by omega)
  have hlog : subHalfDev B off n 1 =
      Real.log (Real.sqrt (gsSq (rowToCol B) off) /
        (∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i)) ^ ((1 : ℝ) / (2 * (n : ℝ)))) := by
    unfold subHalfDev
    rw [Finset.sum_range_one, Nat.add_zero, Nat.cast_one,
        Real.log_div (Real.sqrt_pos.mpr h0_pos).ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
        Real.log_sqrt h0_pos.le, Real.log_rpow hprod_pos,
        Real.log_prod fun i hi => (hgs_pos i (Finset.mem_range.mp hi)).ne']
    ring
  rw [hlog, Real.exp_log (div_pos (Real.sqrt_pos.mpr h0_pos) (Real.rpow_pos_of_pos hprod_pos _))]

theorem subHalfDev_last_exp {k off n : Nat} (hn : 1 ≤ n) (hoff : off + n ≤ k)
    {B : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0) :
    Real.exp (subHalfDev B off n (n - 1)) =
      (∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i)) ^ ((1 : ℝ) / (2 * (n : ℝ))) /
        Real.sqrt (gsSq (rowToCol B) (off + (n - 1))) := by
  have hgs_pos : ∀ i < n, 0 < gsSq (rowToCol B) (off + i) := fun i hi => by
    rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
    exact_mod_cast (bStar_props B hdet (off + i) (by omega)).2.1
  have hprod_pos : 0 < ∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i) :=
    Finset.prod_pos fun i hi => hgs_pos i (Finset.mem_range.mp hi)
  have hlast_pos : 0 < gsSq (rowToCol B) (off + (n - 1)) := hgs_pos (n - 1) (by omega)
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsplit : ∑ i ∈ Finset.range n, Real.log (gsSq (rowToCol B) (off + i)) =
      (∑ i ∈ Finset.range (n - 1), Real.log (gsSq (rowToCol B) (off + i))) +
      Real.log (gsSq (rowToCol B) (off + (n - 1))) := by
    have := Finset.sum_range_succ (fun i => Real.log (gsSq (rowToCol B) (off + i))) (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  have hsub : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
    have := Nat.cast_sub (R := ℝ) hn; push_cast at this; exact this
  have hlog : subHalfDev B off n (n - 1) =
      Real.log ((∏ i ∈ Finset.range n, gsSq (rowToCol B) (off + i)) ^ ((1 : ℝ) / (2 * (n : ℝ))) /
        Real.sqrt (gsSq (rowToCol B) (off + (n - 1)))) := by
    unfold subHalfDev
    rw [Real.log_div (Real.rpow_pos_of_pos hprod_pos _).ne' (Real.sqrt_pos.mpr hlast_pos).ne',
        Real.log_sqrt hlast_pos.le, Real.log_rpow hprod_pos,
        Real.log_prod fun i hi => (hgs_pos i (Finset.mem_range.mp hi)).ne',
        hsub, hsplit]
    field_simp [hnp]; ring
  rw [hlog, Real.exp_log (div_pos (Real.rpow_pos_of_pos hprod_pos _) (Real.sqrt_pos.mpr hlast_pos))]

/-- Initial `0.99-LLL` bound on `subHalfDev B off n` (identical to `halfDev_le_of_lll`, shifted by `off`). -/
theorem subHalfDev_le_of_lll {k off n : Nat} (hn : 1 ≤ n) (hoff : off + n ≤ k)
    {B : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0)
    (hlov : ∀ r (hr : r + 1 < n),
      gsSqQ B (off + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (off + r + 1) (by omega)) :
    ∀ m ≤ n, subHalfDev B off n m ≤ ((m : ℝ) * ((n - m : Nat) : ℝ) / 4) * Real.log (136 / 100) := by
  intro m hm
  have hgs_pos : ∀ i < n, 0 < gsSq (rowToCol B) (off + i) := fun i hi => by
    rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
    exact_mod_cast (bStar_props B hdet (off + i) (by omega)).2.1
  have hlog_step : ∀ i, i + 1 < n →
      Real.log (gsSq (rowToCol B) (off + i)) ≤
        Real.log (gsSq (rowToCol B) (off + (i + 1))) + Real.log (136 / 100) := fun i hi => by
    have h1 : gsSq (rowToCol B) (off + i) ≤ (136 / 100 : ℝ) * gsSq (rowToCol B) (off + (i + 1)) := by
      rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega), gsSq_rowToCol_eq_gsSqQ B hdet (by omega)]
      have hQ := Rat.cast_le (K := ℝ).mpr (hlov i hi); push_cast at hQ
      simpa only [Nat.add_assoc] using hQ
    exact (Real.log_le_log (hgs_pos i (by omega)) h1).trans_eq
      (by rw [Real.log_mul (by norm_num) (hgs_pos (i + 1) hi).ne', add_comm])
  have hlog_diff : ∀ i j, i ≤ j → j < n →
      Real.log (gsSq (rowToCol B) (off + i)) - Real.log (gsSq (rowToCol B) (off + j)) ≤
        ((j - i : Nat) : ℝ) * Real.log (136 / 100) := by
    intro i j; induction j with
    | zero =>
      intro hi _
      have hi0 : i = 0 := by omega
      simp only [hi0, sub_self, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
    | succ j ih =>
      intro hij hjn
      by_cases heq : i = j + 1
      · subst heq; simp only [sub_self, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
      · have h1 := ih (by omega) (by omega)
        have h2 := hlog_step j hjn
        have hsub : ((j + 1 - i : Nat) : ℝ) = ((j - i : Nat) : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 - i = (j - i) + 1)
        rw [hsub]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let f : Nat → ℝ := fun i => Real.log (gsSq (rowToCol B) (off + i))
  have hsum_le : (n : ℝ) * (∑ i ∈ Finset.range m, f i) - (m : ℝ) * (∑ j ∈ Finset.range n, f j) ≤
      (n : ℝ) * (((m : ℝ) * ((n - m : Nat) : ℝ) / 2) * Real.log (136 / 100)) := by
    have hnum : (n : ℝ) * (∑ i ∈ Finset.range m, f i) - (m : ℝ) * (∑ j ∈ Finset.range n, f j) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (f i - f j) := by
      have hsplit : ∑ j ∈ Finset.range n, f j = (∑ j ∈ Finset.range m, f j) + ∑ j ∈ Finset.Ico m n, f j :=
        (Finset.sum_range_add_sum_Ico f hm).symm
      rw [hsplit]
      have hcard_Ico : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.card_Ico]; exact Nat.cast_sub hm
      have hcard_rng : ((Finset.range m).card : ℝ) = (m : ℝ) := by rw [Finset.card_range]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Ico, hcard_rng,
        ← Finset.mul_sum]
      ring
    rw [hnum]
    have hstep1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (f i - f j) ≤
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (((j - i : Nat) : ℝ) * Real.log (136 / 100)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hlog_diff i j (by have := Finset.mem_range.mp hi; have := (Finset.mem_Ico.mp hj).1; omega)
          (Finset.mem_Ico.mp hj).2
    have hji_sum : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ) =
        (n : ℝ) * ((m : ℝ) * ((n - m : Nat) : ℝ) / 2) := by
      have h1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j : ℝ) - (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
          Nat.cast_sub (by have := Finset.mem_range.mp hi; have := (Finset.mem_Ico.mp hj).1; omega)
      rw [h1]
      have hsum_rng : ∀ r : Nat, ∑ t ∈ Finset.range r, (t : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := fun r => by
        induction r with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
        | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hsum_Ico : ∑ j ∈ Finset.Ico m n, (j : ℝ) =
          (n : ℝ) * ((n : ℝ) - 1) / 2 - (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have := Finset.sum_range_add_sum_Ico (fun t : Nat => (t : ℝ)) hm
        rw [hsum_rng n, hsum_rng m] at this; linarith
      have hcard_Ico : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.card_Ico]; exact Nat.cast_sub hm
      have hcard_rng : ((Finset.range m).card : ℝ) = (m : ℝ) := by rw [Finset.card_range]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Ico, hcard_rng,
        ← Finset.mul_sum, hsum_Ico, hsum_rng m]
      rw [Nat.cast_sub hm]; ring
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (((j - i : Nat) : ℝ) * Real.log (136 / 100)) := hstep1
      _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ)) * Real.log (136 / 100) := by
            simp only [← Finset.sum_mul]
      _ = _ := by rw [hji_sum]; ring
  unfold subHalfDev
  have hdiv : (∑ i ∈ Finset.range m, f i) - (m : ℝ) / (n : ℝ) * (∑ j ∈ Finset.range n, f j) ≤
      ((m : ℝ) * ((n - m : Nat) : ℝ) / 2) * Real.log (136 / 100) := by
    have hrew : (∑ i ∈ Finset.range m, f i) - (m : ℝ) / (n : ℝ) * (∑ j ∈ Finset.range n, f j) =
        ((n : ℝ) * (∑ i ∈ Finset.range m, f i) - (m : ℝ) * (∑ j ∈ Finset.range n, f j)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hrew, div_le_iff₀ hn_pos]; linarith [hsum_le]
  linarith

/-- Monotonicity of `subHalfDev` under `fpLLLRange` (`bD` never increases on `≤ off + n`,
and is fixed at `off` and `off + n`)! -/
theorem subHalfDev_le_of_bD_le {k off n : Nat} (hn : 1 ≤ n) (hoff : off + n ≤ k)
    {B B' : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hbD_off : bD (gramMat B') off = bD (gramMat B) off)
    (hbD_end : bD (gramMat B') (off + n) = bD (gramMat B) (off + n))
    (hbD_le : ∀ t ≤ off + n, bD (gramMat B') t ≤ bD (gramMat B) t) :
    ∀ m ≤ n, subHalfDev B' off n m ≤ subHalfDev B off n m := by
  have hsum_eq : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 → ∀ r ≤ n,
      ∑ i ∈ Finset.range r, Real.log (gsSq (rowToCol M) (off + i)) =
        Real.log (bD (gramMat M) (off + r) : ℝ) - Real.log (bD (gramMat M) off : ℝ) := by
    intro M hM r hr
    have hprod : ∀ t (ht : t ≤ k), (bD (gramMat M) t : ℝ) = ∏ j ∈ Finset.range t, gsSq (rowToCol M) j := fun t ht => by
      have h1 := bD_eq_prod_gsSqQ M hM ht
      have hR := congrArg (fun x : ℚ => (x : ℝ)) h1
      push_cast at hR
      rw [hR, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun j _ => (gsSq_rowToCol_eq_gsSqQ M hM (by omega)).symm
    have hgs_p : ∀ j < k, 0 < gsSq (rowToCol M) j := fun j hj => by
      rw [gsSq_rowToCol_eq_gsSqQ M hM hj]; exact_mod_cast (bStar_props M hM j hj).2.1
    rw [hprod (off + r) (by omega), hprod off (by omega),
        Real.log_prod fun j hj => (hgs_p j (by have := Finset.mem_range.mp hj; omega)).ne',
        Real.log_prod fun j hj => (hgs_p j (by have := Finset.mem_range.mp hj; omega)).ne',
        Finset.sum_range_add]
    ring
  intro m hm
  unfold subHalfDev
  rw [hsum_eq B' hdet' m hm, hsum_eq B hdet m hm, hsum_eq B' hdet' n le_rfl, hsum_eq B hdet n le_rfl,
      hbD_off, hbD_end]
  have hbD_pos : (0 : ℝ) < (bD (gramMat B') (off + m) : ℝ) := by
    have h1 := bD_eq_prod_gsSqQ B' hdet' (by omega : off + m ≤ k)
    have hp : (0 : ℚ) < ∏ j : Fin (off + m), gsSqQ B' j.val (by omega) :=
      Finset.prod_pos fun j _ => (bStar_props B' hdet' j.val (by omega)).2.1
    exact_mod_cast (h1.symm ▸ hp)
  have hlog_le : Real.log (bD (gramMat B') (off + m) : ℝ) ≤ Real.log (bD (gramMat B) (off + m) : ℝ) :=
    Real.log_le_log hbD_pos (by exact_mod_cast hbD_le (off + m) (by omega))
  linarith

theorem uvecOptValid_sub_primal {k off n beta logH a : Nat} {h : ℝ} {B B' : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n) (hoff : off + n ≤ k)
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hdev_off : dev (rowToCol B') off = dev (rowToCol B) off)
    (hdev_end : dev (rowToCol B') (off + n) = dev (rowToCol B) (off + n))
    (hvalid : UVecOptValid n (subHalfDev B off n) U)
    (hstep : BlockStep h (beta - 1) (off + a) (off + a + 1) (off + a) (off + a + beta) (rowToCol B) (rowToCol B')) :
    UVecOptValid n (subHalfDev B' off n) (stepPrimalOpt beta logH a U) := by
  have hn1 : 1 ≤ n := by omega
  have hka_le : (beta - 1) + 1 + (off + a) ≤ k := by omega
  refine stepPrimalOpt_valid hbeta ha hvalid (fun m hm hout => by
    rw [subHalfDev_eq_dev hn1 hm hoff B' hdet', subHalfDev_eq_dev hn1 hm hoff B hdet, hdev_off, hdev_end]
    have hle := hstep.dev_outside hka_le (by omega : off + m ≤ k) (by omega)
    linarith) ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  have havg : ((off + a + 1 : Nat) : ℝ) = ((off + a : Nat) : ℝ) + (((off + a + beta : Nat) : ℝ) - ((off + a : Nat) : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    rw [h1]; push_cast; field_simp [hb_pos.ne']; ring
  have hgain := hstep.dev_gain hka_le havg; rw [h1] at hgain
  rw [subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, subHalfDev_eq_dev hn1 ha hoff B hdet,
      hdev_off, hdev_end]
  have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
  have halg : (1 / 2 : ℝ) * (dev (rowToCol B) (off + a) + (2 * Real.log h + (dev (rowToCol B) (off + a + beta) - dev (rowToCol B) (off + a)) / (beta : ℝ)) -
      (((n - (a + 1) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + 1 : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n)) =
    (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a) - (((n - a : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - ((a : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) +
    (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + (a + beta)) - (((n - (a + beta) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) + Real.log h := by
    rw [hbm1, Nat.cast_sub (by omega : a + 1 ≤ n), Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub ha,
        show off + (a + beta) = off + a + beta by omega]
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast; field_simp [hb_pos.ne', hnp]; ring
  rw [show off + (a + 1) = off + a + 1 by omega]
  linarith [hgain, halg]

theorem uvecOptValid_sub_dual {k off n beta logH a : Nat} {h : ℝ} {B B' : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n) (hoff : off + n ≤ k)
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hdev_off : dev (rowToCol B') off = dev (rowToCol B) off)
    (hdev_end : dev (rowToCol B') (off + n) = dev (rowToCol B) (off + n))
    (hvalid : UVecOptValid n (subHalfDev B off n) U)
    (hstep : BlockStep h (beta - 1) (off + a) (off + a + beta - 1) (off + a + beta) (off + a) (rowToCol B) (rowToCol B')) :
    UVecOptValid n (subHalfDev B' off n) (stepDualOpt beta logH a U) := by
  have hn1 : 1 ≤ n := by omega
  have hka_le : (beta - 1) + 1 + (off + a) ≤ k := by omega
  refine stepDualOpt_valid hbeta ha hvalid (fun m hm hout => by
    rw [subHalfDev_eq_dev hn1 hm hoff B' hdet', subHalfDev_eq_dev hn1 hm hoff B hdet, hdev_off, hdev_end]
    have hle := hstep.dev_outside hka_le (by omega : off + m ≤ k) (by omega)
    linarith) ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  have havg : ((off + a + beta - 1 : Nat) : ℝ) = ((off + a + beta : Nat) : ℝ) + (((off + a : Nat) : ℝ) - ((off + a + beta : Nat) : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    rw [h1]
    have hsub := Nat.cast_sub (R := ℝ) (show 1 ≤ off + a + beta by omega)
    push_cast at hsub ⊢; field_simp [hb_pos.ne']; rw [hsub]; ring
  have hgain := hstep.dev_gain hka_le havg; rw [h1] at hgain
  have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
  have hlin : subHalfDev B' off n (a + beta - 1) ≤ (1 / (beta : ℝ)) * subHalfDev B off n a +
      (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * subHalfDev B off n (a + beta) + Real.log h := by
    rw [subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, subHalfDev_eq_dev hn1 ha hoff B hdet,
        hdev_off, hdev_end, show off + (a + beta - 1) = off + a + beta - 1 by omega,
        show off + (a + beta) = off + a + beta by omega]
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hsub1 := Nat.cast_sub (R := ℝ) (by omega : a + beta - 1 ≤ n)
    have hsub2 := Nat.cast_sub (R := ℝ) (by omega : a ≤ n)
    have hsub3 := Nat.cast_sub (R := ℝ) ha
    have hsub4 := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ a + beta)
    have halg : (1 / 2 : ℝ) * (dev (rowToCol B) (off + a + beta) + (2 * Real.log h + (dev (rowToCol B) (off + a) - dev (rowToCol B) (off + a + beta)) / (beta : ℝ)) -
        (((n - (a + beta - 1) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta - 1 : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n)) =
      (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a) - (((n - a : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - ((a : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) +
      (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a + beta) - (((n - (a + beta) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) + Real.log h := by
      rw [hbm1, hsub1, hsub2, hsub3, hsub4]; push_cast; field_simp [hb_pos.ne', hnp]; ring
    linarith [hgain, halg]
  linarith [hlin]

/-- Dual-mirror step: a `Dual` `BlockStep` on `[off + a, off + a + beta)` advances `subHalfDevRev`
by `stepPrimalOpt beta logH (n - (a + beta))`! -/
theorem uvecOptValid_subRev_of_dual {k off n beta logH a : Nat} {h : ℝ} {B B' : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n) (hoff : off + n ≤ k)
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hdev_off : dev (rowToCol B') off = dev (rowToCol B) off)
    (hdev_end : dev (rowToCol B') (off + n) = dev (rowToCol B) (off + n))
    (hvalid : UVecOptValid n (subHalfDevRev B off n) U)
    (hstep : BlockStep h (beta - 1) (off + a) (off + a + beta - 1) (off + a + beta) (off + a) (rowToCol B) (rowToCol B')) :
    UVecOptValid n (subHalfDevRev B' off n) (stepPrimalOpt beta logH (n - (a + beta)) U) := by
  have hn1 : 1 ≤ n := by omega
  have hka_le : (beta - 1) + 1 + (off + a) ≤ k := by omega
  set a' := n - (a + beta)
  have ha'_le : a' + beta ≤ n := by omega
  refine stepPrimalOpt_valid hbeta ha'_le hvalid (fun m hm hout => by
    unfold subHalfDevRev
    rw [subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, hdev_off, hdev_end]
    have hle := hstep.dev_outside hka_le (by omega : off + (n - m) ≤ k) (by omega)
    linarith) ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  have havg : ((off + a + beta - 1 : Nat) : ℝ) = ((off + a + beta : Nat) : ℝ) + (((off + a : Nat) : ℝ) - ((off + a + beta : Nat) : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    rw [h1]; have hsub := Nat.cast_sub (R := ℝ) (show 1 ≤ off + a + beta by omega)
    push_cast at hsub ⊢; field_simp [hb_pos.ne']; rw [hsub]; ring
  have hgain := hstep.dev_gain hka_le havg; rw [h1] at hgain
  have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
  have heq1 : n - (a' + 1) = a + beta - 1 := by omega
  have heq2 : n - a' = a + beta := by omega
  have heq3 : n - (a' + beta) = a := by omega
  unfold subHalfDevRev
  rw [heq1, heq2, heq3,
      subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, subHalfDev_eq_dev hn1 (by omega) hoff B hdet,
      hdev_off, hdev_end, show off + (a + beta - 1) = off + a + beta - 1 by omega,
      show off + (a + beta) = off + a + beta by omega]
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsub1 := Nat.cast_sub (R := ℝ) (by omega : a + beta - 1 ≤ n)
  have hsub2 := Nat.cast_sub (R := ℝ) (by omega : a ≤ n)
  have hsub3 := Nat.cast_sub (R := ℝ) ha
  have hsub4 := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ a + beta)
  have halg : (1 / 2 : ℝ) * (dev (rowToCol B) (off + a + beta) + (2 * Real.log h + (dev (rowToCol B) (off + a) - dev (rowToCol B) (off + a + beta)) / (beta : ℝ)) -
      (((n - (a + beta - 1) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta - 1 : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n)) =
    (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a + beta) - (((n - (a + beta) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) +
    (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a) - (((n - a : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - ((a : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) + Real.log h := by
    rw [hbm1, hsub1, hsub2, hsub3, hsub4]; push_cast; field_simp [hb_pos.ne', hnp]; ring
  linarith [hgain, halg]

/-- Dual-mirror step: a `Primal` `BlockStep` on `[off + a, off + a + beta)` advances `subHalfDevRev`
by `stepDualOpt beta logH (n - (a + beta))`! -/
theorem uvecOptValid_subRev_of_primal {k off n beta logH a : Nat} {h : ℝ} {B B' : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n) (hoff : off + n ≤ k)
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hdev_off : dev (rowToCol B') off = dev (rowToCol B) off)
    (hdev_end : dev (rowToCol B') (off + n) = dev (rowToCol B) (off + n))
    (hvalid : UVecOptValid n (subHalfDevRev B off n) U)
    (hstep : BlockStep h (beta - 1) (off + a) (off + a + 1) (off + a) (off + a + beta) (rowToCol B) (rowToCol B')) :
    UVecOptValid n (subHalfDevRev B' off n) (stepDualOpt beta logH (n - (a + beta)) U) := by
  have hn1 : 1 ≤ n := by omega
  have hka_le : (beta - 1) + 1 + (off + a) ≤ k := by omega
  set a' := n - (a + beta)
  have ha'_le : a' + beta ≤ n := by omega
  refine stepDualOpt_valid hbeta ha'_le hvalid (fun m hm hout => by
    unfold subHalfDevRev
    rw [subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, hdev_off, hdev_end]
    have hle := hstep.dev_outside hka_le (by omega : off + (n - m) ≤ k) (by omega)
    linarith) ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  have havg : ((off + a + 1 : Nat) : ℝ) = ((off + a : Nat) : ℝ) + (((off + a + beta : Nat) : ℝ) - ((off + a : Nat) : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    rw [h1]; push_cast; field_simp [hb_pos.ne']; ring
  have hgain := hstep.dev_gain hka_le havg; rw [h1] at hgain
  have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
  have heq1 : n - (a' + beta - 1) = a + 1 := by omega
  have heq2 : n - a' = a + beta := by omega
  have heq3 : n - (a' + beta) = a := by omega
  unfold subHalfDevRev
  rw [heq1, heq2, heq3,
      subHalfDev_eq_dev hn1 (by omega) hoff B' hdet', subHalfDev_eq_dev hn1 (by omega) hoff B hdet, subHalfDev_eq_dev hn1 (by omega) hoff B hdet,
      hdev_off, hdev_end, show off + (a + 1) = off + a + 1 by omega,
      show off + (a + beta) = off + a + beta by omega]
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsub1 := Nat.cast_sub (R := ℝ) (by omega : a + 1 ≤ n)
  have hsub2 := Nat.cast_sub (R := ℝ) (by omega : a ≤ n)
  have hsub3 := Nat.cast_sub (R := ℝ) ha
  have halg : (1 / 2 : ℝ) * (dev (rowToCol B) (off + a) + (2 * Real.log h + (dev (rowToCol B) (off + a + beta) - dev (rowToCol B) (off + a)) / (beta : ℝ)) -
      (((n - (a + 1) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + 1 : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n)) =
    (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a + beta) - (((n - (a + beta) : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - (((a + beta : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) +
    (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * (dev (rowToCol B) (off + a) - (((n - a : Nat) : ℝ) / (n : ℝ)) * dev (rowToCol B) off - ((a : ℝ) / (n : ℝ)) * dev (rowToCol B) (off + n))) + Real.log h := by
    rw [hbm1, hsub1, hsub2, hsub3]; push_cast; field_simp [hb_pos.ne', hnp]; ring
  linarith [hgain, halg]

theorem subHalfDevRev_le_of_bD_le {k off n : Nat} (hn : 1 ≤ n) (hoff : off + n ≤ k)
    {B B' : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hbD_off : bD (gramMat B') off = bD (gramMat B) off)
    (hbD_end : bD (gramMat B') (off + n) = bD (gramMat B) (off + n))
    (hbD_le : ∀ t ≤ off + n, bD (gramMat B') t ≤ bD (gramMat B) t) :
    ∀ m ≤ n, subHalfDevRev B' off n m ≤ subHalfDevRev B off n m := fun m hm =>
  subHalfDev_le_of_bD_le hn hoff hdet hdet' hbD_off hbD_end hbD_le (n - m) (by omega)

end Submission.Tower
