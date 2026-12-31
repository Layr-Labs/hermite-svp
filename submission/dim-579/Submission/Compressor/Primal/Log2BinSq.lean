import Submission.Compressor.Common.StepLib
import Submission.Compressor.Primal.Layout
import Submission.Compressor.Primal.Math
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Relocatable RV64IM Table-Free 24-bit Binary-Squaring `log2`

100% relocatable over abstract `(image : Image)` and `(base : Nat)` via `SliceAt`:
1. Pure-math reference `intLog2BinSq` + exact accuracy bound:
   `0 ≤ Real.logb 2 (val : ℝ) - (intLog2BinSq val 24 : ℝ) / 2^24 ≤ 2^(-24) + 2^(-60)`.
2. `intLog2BinSqCore` (48 instrs, fall-through) & `intLog2BinSqCode` (49 instrs, callable):
   - Zero lookup tables, zero memory writes (`s'.mem = s.mem`), preserves `Log2Preserved`
     (`ra, s0..s11, x11..x17`).
   - Computes exact `intLog2BinSq (getU s ptr L) 24` in `≤ 588 + 6 * L` cycles.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure-Math `intLog2BinSq` and Exact Error Bound
-- =====================================================================

/-- One binary-squaring iteration on normalized mantissa `m ∈ [2^62, 2^63)`. -/
def binSqStep (m frac : Nat) : Nat × Nat :=
  let m2 := (m * m) / 2 ^ 62
  let bit := m2 / 2 ^ 63
  (m2 / 2 ^ bit, frac * 2 + bit)

/-- Iterate `binSqStep` `n` times. -/
def binSqIter : Nat → Nat → Nat → Nat × Nat
  | 0, m, frac => (m, frac)
  | n + 1, m, frac =>
    let p := binSqStep m frac
    binSqIter n p.1 p.2

/-- Normalized top-63-bit mantissa `m₀ ∈ [2^62, 2^63)` for `val > 0` with `e = Nat.log 2 val`. -/
def normMant63 (val : Nat) : Nat :=
  let e := Nat.log 2 val
  if 62 ≤ e then val / 2 ^ (e - 62) else val * 2 ^ (62 - e)

/-- Exact integer reference for RV64IM table-free binary-squaring `log2(val) * 2^fb`. -/
def intLog2BinSq (val fb : Nat) : Nat :=
  let e := Nat.log 2 val
  let m0 := normMant63 val
  let frac := (binSqIter fb m0 0).2
  e * 2 ^ fb + frac

theorem normMant63_bounds {val : Nat} (hval : 0 < val) :
    2 ^ 62 ≤ normMant63 val ∧ normMant63 val < 2 ^ 63 := by
  unfold normMant63
  set e := Nat.log 2 val
  have hlo : 2 ^ e ≤ val := Nat.pow_log_le_self 2 (by omega)
  have hhi : val < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) val
  by_cases he : 62 ≤ e
  · simp only [he, ↓reduceIte]
    have hp1 : 2 ^ e = 2 ^ 62 * 2 ^ (e - 62) := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (e + 1) = 2 ^ 63 * 2 ^ (e - 62) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (e - 62) := by positivity
    exact ⟨by rw [Nat.le_div_iff_mul_le hpos, ← hp1]; exact hlo,
      by rw [Nat.div_lt_iff_lt_mul hpos, ← hp2]; exact hhi⟩
  · simp only [he, ↓reduceIte]
    have hp1 : 2 ^ 62 = 2 ^ e * 2 ^ (62 - e) := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ 63 = 2 ^ (e + 1) * 2 ^ (62 - e) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (62 - e) := by positivity
    exact ⟨by rw [hp1]; exact Nat.mul_le_mul_right _ hlo,
      by rw [hp2]; exact Nat.mul_lt_mul_of_pos_right hhi hpos⟩

theorem binSqStep_in_range {m frac : Nat} (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63) :
    let p := binSqStep m frac
    2 ^ 62 ≤ p.1 ∧ p.1 < 2 ^ 63 ∧ (m * m) / 2 ^ 62 / 2 ^ 63 ≤ 1 := by
  dsimp only [binSqStep]
  have hsq_lo : 2 ^ 62 * 2 ^ 62 ≤ m * m := Nat.mul_le_mul hlo hlo
  have hsq_hi : m * m < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hhi hhi
  have hm2_lo : 2 ^ 62 ≤ (m * m) / 2 ^ 62 := by rw [Nat.le_div_iff_mul_le (by positivity)]; exact hsq_lo
  have hm2_hi : (m * m) / 2 ^ 62 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hsq_hi (by decide)
  set m2 := (m * m) / 2 ^ 62
  by_cases hb : m2 < 2 ^ 63
  · have hb0 : m2 / 2 ^ 63 = 0 := Nat.div_eq_of_lt hb
    rw [hb0, Nat.pow_zero, Nat.div_one]; exact ⟨hm2_lo, hb, by omega⟩
  · have hb1 : m2 / 2 ^ 63 = 1 := by omega
    rw [hb1, Nat.pow_one]; exact ⟨by omega, by omega, by omega⟩

theorem binSqIter_frac_lt : ∀ (n m frac : Nat),
    2 ^ 62 ≤ m → m < 2 ^ 63 → (binSqIter n m frac).2 < (frac + 1) * 2 ^ n := by
  intro n
  induction n with
  | zero => intro m frac _ _; simp only [binSqIter, Nat.pow_zero, Nat.mul_one]; omega
  | succ n ih =>
    intro m frac hlo hhi
    have hs := binSqStep_in_range (frac := frac) hlo hhi
    simp only [binSqIter]
    have hlt := ih (binSqStep m frac).1 (binSqStep m frac).2 hs.1 hs.2.1
    have hf : (binSqStep m frac).2 + 1 ≤ (frac + 1) * 2 := by dsimp only [binSqStep]; have := hs.2.2; omega
    have hmul := Nat.mul_le_mul_right (2 ^ n) hf
    rw [Nat.mul_assoc, ← Nat.pow_succ'] at hmul
    exact lt_of_lt_of_le hlt hmul

theorem intLog2BinSq_lt {val fb : Nat} (hval : 0 < val) :
    intLog2BinSq val fb < (Nat.log 2 val + 1) * 2 ^ fb := by
  unfold intLog2BinSq
  have hm := normMant63_bounds hval
  have hf := binSqIter_frac_lt fb (normMant63 val) 0 hm.1 hm.2
  rw [Nat.zero_add, Nat.one_mul] at hf; rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left hf _

/-- Pure-real elementary inequality: `Real.logb 2 (1 + x) ≤ 2 * x` for `0 ≤ x`. -/
private theorem logb2_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 (1 + x) ≤ 2 * x := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hlog : Real.log (1 + x) ≤ x := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith); linarith
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

/-- Pure-real elementary inequality: `-Real.logb 2 (1 - x) ≤ 2 * x` for `0 ≤ x ≤ 1/4`. -/
private theorem neg_logb2_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    -Real.logb 2 (1 - x) ≤ 2 * x := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [hpos.ne']; ring
  have hneg : -Real.logb 2 (1 - x) = Real.logb 2 (1 + x / (1 - x)) := by rw [← hinv, Real.logb_inv]
  rw [hneg, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hlog : Real.log (1 + x / (1 - x)) ≤ x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x / (1 - x) by positivity); linarith
  have hfrac : x / (1 - x) ≤ (4 / 3 : ℝ) * x := by rw [div_le_iff₀ hpos]; nlinarith
  have hln2 : (2 / 3 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

private theorem two_pow_real_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n

/-- Single binary-squaring step bounds in `logb 2`. -/
private theorem pow_two_eq_P62_mul {e : Nat} (he : 62 ≤ e) :
    (2 : ℝ) ^ e = ((2 ^ 62 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 62) := by
  have hnat : 2 ^ e = 2 ^ 62 * 2 ^ (e - 62) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : ((2 ^ e : ℕ) : ℝ) = ((2 ^ 62 : ℕ) : ℝ) * ((2 ^ (e - 62) : ℕ) : ℝ) := by
    rw [hnat, Nat.cast_mul]
  rw [show ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ e by rw [Nat.cast_pow, Nat.cast_ofNat],
      show ((2 ^ (e - 62) : ℕ) : ℝ) = (2 : ℝ) ^ (e - 62) by rw [Nat.cast_pow, Nat.cast_ofNat]] at h1
  exact h1

private theorem P62_eq_pow_two_mul {e : Nat} (he : e ≤ 62) :
    ((2 ^ 62 : ℕ) : ℝ) = (2 : ℝ) ^ e * (2 : ℝ) ^ (62 - e) := by
  have hnat : 2 ^ 62 = 2 ^ e * 2 ^ (62 - e) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : ((2 ^ 62 : ℕ) : ℝ) = ((2 ^ e : ℕ) : ℝ) * ((2 ^ (62 - e) : ℕ) : ℝ) := by
    rw [hnat, Nat.cast_mul]
  rw [show ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ e by rw [Nat.cast_pow, Nat.cast_ofNat],
      show ((2 ^ (62 - e) : ℕ) : ℝ) = (2 : ℝ) ^ (62 - e) by rw [Nat.cast_pow, Nat.cast_ofNat]] at h1
  exact h1

private theorem binSqStep_logb2_bounds {m frac : Nat} (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63) :
    let p := binSqStep m frac
    let bit : Nat := (m * m) / 2 ^ 62 / 2 ^ 63
    (bit : ℝ) + Real.logb 2 ((p.1 : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) ≤ 2 * Real.logb 2 ((m : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) ∧
    2 * Real.logb 2 ((m : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) ≤
      (bit : ℝ) + Real.logb 2 ((p.1 : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) + 2 / ((2 ^ 62 : ℕ) : ℝ) := by
  dsimp only [binSqStep]
  set P62 : ℝ := ((2 ^ 62 : ℕ) : ℝ)
  have hP62 : (0 : ℝ) < P62 := Nat.cast_pos.mpr (by positivity)
  have hP62_ge4 : (4 : ℝ) ≤ P62 := by dsimp only [P62]; exact_mod_cast (show 4 ≤ 2 ^ 62 by decide)
  have hinv_le : (1 : ℝ) / P62 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hP62_ge4
  set m2 := (m * m) / 2 ^ 62; set bit := m2 / 2 ^ 63; set m' := m2 / 2 ^ bit
  have hstep := binSqStep_in_range (frac := frac) hlo hhi
  have hm'_ge : 2 ^ 62 ≤ m' := hstep.1
  have hm_pos : (0 : ℝ) < (m : ℝ) / P62 := div_pos (by exact_mod_cast (show 0 < m by omega)) hP62
  have hm'_pos : (0 : ℝ) < (m' : ℝ) / P62 := div_pos (by exact_mod_cast (show 0 < m' by omega)) hP62
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ bit := pow_pos (by norm_num) bit
  have hprod_pos : (0 : ℝ) < (2 : ℝ) ^ bit * ((m' : ℝ) / P62) := mul_pos h2b_pos hm'_pos
  have hsq_pos : (0 : ℝ) < ((m : ℝ) / P62) ^ 2 := sq_pos_of_pos hm_pos
  have hlhs_eq : (bit : ℝ) + Real.logb 2 ((m' : ℝ) / P62) = Real.logb 2 ((2 : ℝ) ^ bit * ((m' : ℝ) / P62)) := by
    rw [Real.logb_mul h2b_pos.ne' hm'_pos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hrhs_eq : 2 * Real.logb 2 ((m : ℝ) / P62) = Real.logb 2 (((m : ℝ) / P62) ^ 2) := by
    rw [Real.logb_pow]; norm_num
  have hm2_le : (m2 : ℝ) * P62 ≤ (m : ℝ) * (m : ℝ) := by
    dsimp only [P62]; exact_mod_cast Nat.div_mul_le_self (m * m) (2 ^ 62)
  have hm2_gt : (m : ℝ) * (m : ℝ) < ((m2 : ℝ) + 1) * P62 := by
    have hlt : m * m < (m2 + 1) * 2 ^ 62 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    dsimp only [P62]; exact_mod_cast hlt
  have h2bm'_le : (2 : ℝ) ^ bit * (m' : ℝ) ≤ (m2 : ℝ) := by
    have : 2 ^ bit * m' ≤ m2 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self m2 (2 ^ bit)
    exact_mod_cast this
  have hupper : (2 : ℝ) ^ bit * ((m' : ℝ) / P62) ≤ ((m : ℝ) / P62) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hP62 (sq_pos_of_pos hP62)]
    have h1 : (2 : ℝ) ^ bit * (m' : ℝ) * P62 ≤ (m : ℝ) * (m : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h2bm'_le hP62.le) hm2_le
    nlinarith [show P62 ^ 2 = P62 * P62 by ring]
  have hlower : ((m : ℝ) / P62) ^ 2 * (1 - 1 / P62) ≤ (2 : ℝ) ^ bit * ((m' : ℝ) / P62) := by
    have hx_ge1 : (1 : ℝ) ≤ (m : ℝ) / P62 := by
      rw [le_div_iff₀ hP62, one_mul]; dsimp only [P62]; exact_mod_cast hlo
    by_cases hbm : m2 < 2 ^ 63
    · have hb0 : bit = 0 := Nat.div_eq_of_lt hbm
      have hm'eq : m' = m2 := by simp only [m', hb0, Nat.pow_zero, Nat.div_one]
      rw [hb0, pow_zero, one_mul, hm'eq]
      have hdiff : ((m : ℝ) / P62) ^ 2 - 1 / P62 ≤ (m2 : ℝ) / P62 := by
        rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hP62)]
        have hadd : ((m2 : ℝ) / P62 + 1 / P62) * P62 ^ 2 = ((m2 : ℝ) + 1) * P62 := by
          field_simp [hP62.ne']
        rw [hadd, sq]; exact hm2_gt.le
      have hsq_ge1 : (1 : ℝ) ≤ ((m : ℝ) / P62) ^ 2 := by nlinarith
      nlinarith [div_pos zero_lt_one hP62]
    · have hm2_ge : 2 ^ 63 ≤ m2 := Nat.le_of_not_lt hbm
      have hb1 : bit = 1 := by have := hstep.2.2; omega
      have h2m'_r : (m2 : ℝ) ≤ 2 * (m' : ℝ) + 1 := by
        have hm'2 : m' = m2 / 2 := by simp only [m', hb1, Nat.pow_one]
        have : m2 ≤ 2 * m' + 1 := by omega
        exact_mod_cast this
      rw [hb1, pow_one]
      have hdiff : ((m : ℝ) / P62) ^ 2 - 2 / P62 ≤ 2 * ((m' : ℝ) / P62) := by
        rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hP62)]
        have hadd : (2 * ((m' : ℝ) / P62) + 2 / P62) * P62 ^ 2 = (2 * (m' : ℝ) + 2) * P62 := by
          field_simp [hP62.ne']
        rw [hadd, sq]
        have hm2_p : ((m2 : ℝ) + 1) * P62 ≤ (2 * (m' : ℝ) + 2) * P62 :=
          mul_le_mul_of_nonneg_right (by linarith) hP62.le
        linarith [hm2_gt, hm2_p]
      have hsq_ge2 : (2 : ℝ) ≤ ((m : ℝ) / P62) ^ 2 := by
        have h263 : 2 * P62 ≤ (m2 : ℝ) := by
          have : 2 * 2 ^ 62 ≤ m2 := by omega
          dsimp only [P62]; exact_mod_cast this
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hP62)]
        nlinarith [show P62 ^ 2 = P62 * P62 by ring, hm2_le]
      nlinarith [div_pos zero_lt_one hP62]
  rw [hlhs_eq, hrhs_eq]
  refine ⟨Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hupper, ?_⟩
  have h1m_pos : (0 : ℝ) < 1 - 1 / P62 := by linarith
  have hlog_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hsq_pos h1m_pos) hlower
  rw [Real.logb_mul hsq_pos.ne' h1m_pos.ne'] at hlog_lo
  have herr := neg_logb2_one_sub_le (x := 1 / P62) (div_nonneg zero_le_one hP62.le) hinv_le
  linarith

/-- Telescoping induction for `n` iterations of `binSqIter`. -/
private theorem binSqIter_logb2_bounds : ∀ (n m frac : Nat),
    2 ^ 62 ≤ m → m < 2 ^ 63 →
    let p := binSqIter n m frac
    ((p.2 : ℝ) - (frac : ℝ) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n ≤ Real.logb 2 ((m : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) ∧
    Real.logb 2 ((m : ℝ) / ((2 ^ 62 : ℕ) : ℝ)) ≤
      ((p.2 : ℝ) - (frac : ℝ) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n +
        1 / (2 : ℝ) ^ n + 2 / ((2 ^ 62 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro m frac hlo hhi
    set P62 : ℝ := ((2 ^ 62 : ℕ) : ℝ)
    have hP62 : (0 : ℝ) < P62 := Nat.cast_pos.mpr (by positivity)
    simp only [binSqIter, pow_zero, mul_one, sub_self, zero_add, div_one, mul_zero, add_zero]
    have hx_lo : (1 : ℝ) ≤ (m : ℝ) / P62 := by
      rw [le_div_iff₀ hP62, one_mul]; dsimp only [P62]; exact_mod_cast hlo
    have hx_hi : (m : ℝ) / P62 ≤ 2 := by
      rw [div_le_iff₀ hP62]
      have : m ≤ 2 * 2 ^ 62 := by omega
      dsimp only [P62]; exact_mod_cast this
    exact ⟨Real.logb_nonneg (by norm_num) hx_lo,
      le_trans (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hx_hi)
        (le_of_eq (Real.logb_self_eq_one (by norm_num)))⟩
  | succ n ih =>
    intro m frac hlo hhi
    have hs := binSqStep_in_range (frac := frac) hlo hhi
    have h1 := binSqStep_logb2_bounds (frac := frac) hlo hhi
    set p1 := binSqStep m frac
    have hrec := ih p1.1 p1.2 hs.1 hs.2.1
    set bit := (m * m) / 2 ^ 62 / 2 ^ 63
    have hp2_eq : (p1.2 : ℝ) = (frac : ℝ) * 2 + (bit : ℝ) := by dsimp only [p1, binSqStep, bit]; push_cast; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hpow_s : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
    set pf := binSqIter n p1.1 p1.2
    have hshift : ((pf.2 : ℝ) - (frac : ℝ) * (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) =
        ((bit : ℝ) + ((pf.2 : ℝ) - (p1.2 : ℝ) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n) / 2 := by
      rw [hp2_eq, hpow_s]; field_simp [hpow_pos.ne']; ring
    simp only [binSqIter]
    change ((pf.2 : ℝ) - (frac : ℝ) * (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) ≤ _ ∧ _
    rw [hshift]
    have hpow_inv : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = (1 / (2 : ℝ) ^ n) / 2 := by rw [hpow_s]; field_simp [hpow_pos.ne']
    rw [hpow_inv]
    exact ⟨by linarith [h1.1, hrec.1], by linarith [h1.2, hrec.2]⟩

/-- **Exact Accuracy Theorem for `intLog2BinSq` (`primal-design.md` §4.1):**
For EVERY positive integer `val > 0`, the table-free 24-bit binary-squaring fixed-point
logarithm `intLog2BinSq val 24` satisfies:
`0 ≤ Real.logb 2 (val : ℝ) - (intLog2BinSq val 24 : ℝ) / 2^24 ≤ 2^(-24) + 2^(-60)`. -/
theorem intLog2BinSq_err {val : Nat} (hval : 0 < val) :
    0 ≤ Real.logb 2 (val : ℝ) - (intLog2BinSq val 24 : ℝ) / (2 : ℝ) ^ 24 ∧
    Real.logb 2 (val : ℝ) - (intLog2BinSq val 24 : ℝ) / (2 : ℝ) ^ 24 ≤
      1 / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60 := by
  unfold intLog2BinSq
  set P62 : ℝ := ((2 ^ 62 : ℕ) : ℝ)
  have hP62 : (0 : ℝ) < P62 := Nat.cast_pos.mpr (by positivity)
  have hP24 : (0 : ℝ) < (2 : ℝ) ^ 24 := two_pow_real_pos 24
  have hP60 : (0 : ℝ) < (2 : ℝ) ^ 60 := two_pow_real_pos 60
  set P24 : ℝ := (2 : ℝ) ^ 24; set P60 : ℝ := (2 : ℝ) ^ 60
  set e := Nat.log 2 val; set m0 := normMant63 val; set frac := (binSqIter 24 m0 0).2
  have hm0 := normMant63_bounds hval
  have hiter := binSqIter_logb2_bounds 24 m0 0 hm0.1 hm0.2
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hiter
  have hval_pos : (0 : ℝ) < (val : ℝ) := by exact_mod_cast hval
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := pow_pos (by norm_num) e
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) / P62 := div_pos (by exact_mod_cast (show 0 < m0 by omega)) hP62
  have hnorm_lo : (m0 : ℝ) / P62 ≤ (val : ℝ) / (2 : ℝ) ^ e := by
    have hm0_def : m0 = if 62 ≤ e then val / 2 ^ (e - 62) else val * 2 ^ (62 - e) := rfl
    rw [hm0_def]
    by_cases he : 62 ≤ e
    · rw [ite_eq_left he]
      have hdiv : ((val / 2 ^ (e - 62) : Nat) : ℝ) * (2 : ℝ) ^ (e - 62) ≤ (val : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self val (2 ^ (e - 62))
      have hp : (2 : ℝ) ^ e = P62 * (2 : ℝ) ^ (e - 62) := pow_two_eq_P62_mul he
      rw [div_le_div_iff₀ hP62 h2e_pos, hp]; nlinarith
    · rw [ite_eq_right he]
      have hp : P62 = (2 : ℝ) ^ e * (2 : ℝ) ^ (62 - e) := P62_eq_pow_two_mul (by omega)
      rw [div_le_div_iff₀ hP62 h2e_pos, hp]; push_cast; nlinarith
  have hnorm_hi : (val : ℝ) / (2 : ℝ) ^ e ≤ ((m0 : ℝ) / P62) * (1 + 1 / P62) := by
    have hm0_ge1 : (1 : ℝ) ≤ (m0 : ℝ) / P62 := by
      rw [le_div_iff₀ hP62, one_mul]; dsimp only [P62]; exact_mod_cast hm0.1
    have hm0_def : m0 = if 62 ≤ e then val / 2 ^ (e - 62) else val * 2 ^ (62 - e) := rfl
    by_cases he : 62 ≤ e
    · have hm0_eq : m0 = val / 2 ^ (e - 62) := by rw [hm0_def, ite_eq_left he]
      have hlt : val < (val / 2 ^ (e - 62) + 1) * 2 ^ (e - 62) := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
      have hlt_r : (val : ℝ) ≤ (((val / 2 ^ (e - 62) : Nat) : ℝ) + 1) * (2 : ℝ) ^ (e - 62) := by exact_mod_cast hlt.le
      have hp : (2 : ℝ) ^ e = P62 * (2 : ℝ) ^ (e - 62) := pow_two_eq_P62_mul he
      have hsub : (val : ℝ) / (2 : ℝ) ^ e ≤ (m0 : ℝ) / P62 + 1 / P62 := by
        rw [hm0_eq, ← add_div, div_le_div_iff₀ h2e_pos hP62, hp]; nlinarith
      nlinarith [div_pos zero_lt_one hP62]
    · have hm0_eq : m0 = val * 2 ^ (62 - e) := by rw [hm0_def, ite_eq_right he]
      have hp : P62 = (2 : ℝ) ^ e * (2 : ℝ) ^ (62 - e) := P62_eq_pow_two_mul (by omega)
      have heq : (val : ℝ) / (2 : ℝ) ^ e = (m0 : ℝ) / P62 := by
        rw [hm0_eq, div_eq_div_iff h2e_pos.ne' hP62.ne', hp]; push_cast; ring
      rw [heq]; nlinarith [div_pos zero_lt_one hP62]
  have hlog_val : Real.logb 2 (val : ℝ) = (e : ℝ) + Real.logb 2 ((val : ℝ) / (2 : ℝ) ^ e) := by
    rw [Real.logb_div hval_pos.ne' h2e_pos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; ring
  have hlog_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm0_pos hnorm_lo
  have hlog_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hval_pos h2e_pos) hnorm_hi
  rw [Real.logb_mul hm0_pos.ne' (by positivity)] at hlog_hi
  have hlog_eps := logb2_one_add_le (x := 1 / P62) (div_nonneg zero_le_one hP62.le)
  have hcast : ((e * 2 ^ 24 + frac : Nat) : ℝ) / P24 = (e : ℝ) + (frac : ℝ) / P24 := by
    dsimp only [P24]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hP24.ne']
  rw [hcast, hlog_val]
  refine ⟨by linarith [hiter.1, hlog_lo], ?_⟩
  have hP62_eq : P62 = 4 * P60 := by
    dsimp only [P62, P60]
    have hnat : 2 ^ 62 = 4 * 2 ^ 60 := by decide
    have h1 : ((2 ^ 62 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) * ((2 ^ 60 : ℕ) : ℝ) := by rw [hnat, Nat.cast_mul]
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num,
        show ((2 ^ 60 : ℕ) : ℝ) = (2 : ℝ) ^ 60 by rw [Nat.cast_pow, Nat.cast_ofNat]] at h1
    exact h1
  have hinv62 : (1 : ℝ) / P62 = (1 / 4) * (1 / P60) := by rw [hP62_eq]; field_simp [hP60.ne']
  have hbound : 2 / P62 * (1 - 1 / P24) + 2 * (1 / P62) ≤ 1 / P60 := by
    have h1 : (2 : ℝ) / P62 = (1 / 2) * (1 / P60) := by rw [hP62_eq]; field_simp [hP60.ne']; ring
    rw [h1, hinv62]; nlinarith [div_pos zero_lt_one hP24, div_pos zero_lt_one hP60]
  linarith [hiter.2, hlog_hi, hlog_eps, hbound]

-- =====================================================================
-- Section 2: Relocatable RV64IM `intLog2BinSqCore` (48 instrs) & `intLog2BinSqCode`
-- =====================================================================

/-- Registers preserved by `intLog2BinSqCore`: every register except `{x5, x6, x7, x10, x28..x31}`.
Notably preserves ALL `IsCalleeSaved` registers (`ra, s0..s11`) AND `x11..x17`! -/
def Log2Preserved (r : Reg) : Prop :=
  IsNotTemp r ∧ r ≠ .x10

instance instDecLog2Preserved (r : Reg) : Decidable (Log2Preserved r) := by
  unfold Log2Preserved; infer_instance

/-- Relocatable 48-instruction table-free 24-bit binary-squaring `log2` core (falls through to
`base + 48`). Inputs: `x10 = ptr`, `x11 = L`. Output: `x10 = intLog2BinSq (getU s ptr L) 24`.
Zero memory writes (`s'.mem = s.mem`); preserves `Log2Preserved` (`ra, s0..s11, x11..x17`). -/
def intLog2BinSqCore : List Instruction :=
  [ .base (.ADDI  .x5  .x11 (0 : BitVec 12))            -- 0:  idx = L
  , .base (.ADDI  .x5  .x5  (BitVec.ofInt 12 (-1)))     -- 1:  idx--
  , .base (.SLLI  .x7  .x5  (3#6))                      -- 2:  8 * idx
  , .base (.ADD   .x7  .x10 .x7)                        -- 3:  ptr + 8 * idx
  , .base (.LD    .x6  .x7  (0 : BitVec 12))            -- 4:  hi = ptr[idx]
  , .base (.BNE   .x6  .x0  (relBranchOff 5 7))         -- 5:  if hi != 0 goto 7
  , .base (.BNE   .x5  .x0  (relBranchOff 6 1))         -- 6:  if idx != 0 goto 1
  , .base (.ADDI  .x7  .x0  (0 : BitVec 12))            -- 7:  b = 0
  , .base (.SRLI  .x28 .x6  (1#6))                      -- 8:  tmp = hi >>> 1
  , .base (.BEQ   .x28 .x0  (relBranchOff 9 13))        -- 9:  if tmp == 0 goto 13
  , .base (.SRLI  .x28 .x28 (1#6))                      -- 10: tmp >>>= 1
  , .base (.ADDI  .x7  .x7  (1 : BitVec 12))            -- 11: b++
  , .base (.JAL   .x0  (relJalOff 12 9))                -- 12: goto 9
  , .base (.SLLI  .x28 .x5  (6#6))                      -- 13: 64 * idx
  , .base (.ADD   .x28 .x28 .x7)                        -- 14: e = 64 * idx + b
  , .base (.ADDI  .x30 .x0  (63 : BitVec 12))           -- 15: 63
  , .base (.BNE   .x7  .x30 (relBranchOff 16 19))       -- 16: if b != 63 goto 19
  , .base (.SRLI  .x29 .x6  (1#6))                      -- 17: m = hi >>> 1
  , .base (.JAL   .x0  (relJalOff 18 33))               -- 18: goto 33
  , .base (.ADDI  .x30 .x0  (62 : BitVec 12))           -- 19: 62
  , .base (.BNE   .x7  .x30 (relBranchOff 20 23))       -- 20: if b != 62 goto 23
  , .base (.ADDI  .x29 .x6  (0 : BitVec 12))            -- 21: m = hi
  , .base (.JAL   .x0  (relJalOff 22 33))               -- 22: goto 33
  , .base (.SUB   .x30 .x30 .x7)                        -- 23: sh = 62 - b
  , .base (.SLL   .x29 .x6  .x30)                       -- 24: hi <<< sh
  , .base (.BEQ   .x5  .x0  (relBranchOff 25 33))       -- 25: if idx == 0 goto 33
  , .base (.ADDI  .x31 .x5  (BitVec.ofInt 12 (-1)))     -- 26: idx - 1
  , .base (.SLLI  .x31 .x31 (3#6))                      -- 27: 8 * (idx - 1)
  , .base (.ADD   .x31 .x10 .x31)                       -- 28: ptr + 8 * (idx - 1)
  , .base (.LD    .x31 .x31 (0 : BitVec 12))            -- 29: lo = ptr[idx - 1]
  , .base (.ADDI  .x30 .x7  (2 : BitVec 12))            -- 30: b + 2 = 64 - sh
  , .base (.SRL   .x31 .x31 .x30)                       -- 31: lo >>> (b + 2)
  , .base (.OR    .x29 .x29 .x31)                       -- 32: m = (hi <<< sh) | (lo >>> (b + 2))
  , .base (.ADDI  .x30 .x0  (0 : BitVec 12))            -- 33: frac = 0
  , .base (.ADDI  .x31 .x0  (24 : BitVec 12))           -- 34: cnt = 24
  , .base (.MUL   .x5  .x29 .x29)                       -- 35: lo = m * m
  , .base (.MULHU .x6  .x29 .x29)                       -- 36: hi = mulhu(m, m)
  , .base (.SLLI  .x6  .x6  (2#6))                      -- 37: hi << 2
  , .base (.SRLI  .x5  .x5  (62#6))                     -- 38: lo >>> 62
  , .base (.OR    .x29 .x6  .x5)                        -- 39: m2 = (m*m) >> 62
  , .base (.SRLI  .x5  .x29 (63#6))                     -- 40: bit = m2 >>> 63
  , .base (.SLLI  .x30 .x30 (1#6))                      -- 41: frac <<= 1
  , .base (.OR    .x30 .x30 .x5)                        -- 42: frac |= bit
  , .base (.SRL   .x29 .x29 .x5)                        -- 43: m = m2 >>> bit
  , .base (.ADDI  .x31 .x31 (BitVec.ofInt 12 (-1)))     -- 44: cnt--
  , .base (.BNE   .x31 .x0  (relBranchOff 45 35))       -- 45: if cnt != 0 goto 35
  , .base (.SLLI  .x28 .x28 (24#6))                     -- 46: e << 24
  , .base (.OR    .x10 .x28 .x30)                       -- 47: x10 = (e << 24) | frac
  ]

/-- Callable relocatable `intLog2BinSqCode` (49 instructions). -/
def intLog2BinSqCode : List Instruction :=
  intLog2BinSqCore ++ [.base (.JALR .x0 .x1 (0 : BitVec 12))]

theorem intLog2BinSqCore_encodable : intLog2BinSqCore.all isEncodable = true := by decide
theorem intLog2BinSqCode_encodable : intLog2BinSqCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 3: BitVec Helpers for `intLog2BinSqCore`
-- =====================================================================

private theorem bv64_or_add_disjoint_shift {a b k : Nat} (hk : k < 64)
    (ha : a * 2 ^ k < 2 ^ 64) (hb : b < 2 ^ k) :
    (BitVec.ofNat 64 (a * 2 ^ k) ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * 2 ^ k + b) := by
  apply BitVec.eq_of_toNat_eq
  have hsum : a * 2 ^ k + b < 2 ^ 64 := by
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show k ≤ 64 by omega)
    have hlt_a : a < c := by nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := k)]
    nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := k)]
  rw [BitVec.toNat_or, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq hsum]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ k by omega)
    have hdiv1 : (a * 2 ^ k) / 2 ^ i = 2 * (a * c) := by
      rw [hc, show a * (2 ^ (i + 1) * c) = 2 * (a * c) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (by positivity)]
    have hdiv2 : (a * 2 ^ k + b) / 2 ^ i = 2 * (a * c) + b / 2 ^ i := by
      rw [hc, show a * (2 ^ (i + 1) * c) + b = b + (2 * (a * c)) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
    rw [hdiv1, hdiv2, Nat.mul_mod_right, Nat.add_comm (2 * (a * c)), Nat.add_mul_mod_self_left]; rfl
  · have hb0 : b / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv2 : (a * 2 ^ k + b) / 2 ^ i = (a * 2 ^ k) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_comm (a * 2 ^ k) b,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb, Nat.zero_add,
          Nat.mul_div_cancel _ (by positivity)]
    rw [hb0, Nat.zero_mod, hdiv2, show decide (0 = 1) = false from rfl, Bool.or_false]

private theorem bv64_slli_nat {n k : Nat} (_hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq hn, bv64_toNat_eq h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_srli_nat {n k : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hn,
      bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hn), Nat.shiftRight_eq_div_pow]

private theorem bv64_binSq_m2 {m : Nat} (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63) :
    let mv := BitVec.ofNat 64 m
    ((rv64_mulhu mv mv <<< (2#6).toNat) ||| ((mv * mv) >>> (62#6).toNat)) =
      BitVec.ofNat 64 ((m * m) / 2 ^ 62) := by
  dsimp only
  set mv := BitVec.ofNat 64 m
  have hm64 : m < 2 ^ 64 := by omega
  have hcomb := rv64_mul_mulhu_combine mv mv
  rw [bv64_toNat_eq hm64] at hcomb
  have hhi_eq : (rv64_mulhu mv mv).toNat = (m * m) / 2 ^ 64 := by have hlt := (mv * mv).isLt; omega
  have hhi_lt : (m * m) / 2 ^ 64 < 2 ^ 62 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul'' hhi hhi) (by decide)
  have hmulhu_bv : rv64_mulhu mv mv = BitVec.ofNat 64 ((m * m) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [hhi_eq, bv64_toNat_eq (by omega)]
  have hlo_bv : (mv * mv) >>> (62#6).toNat = BitVec.ofNat 64 ((mv * mv).toNat / 2 ^ 62) := by
    apply BitVec.eq_of_toNat_eq; have hlt := (mv * mv).isLt
    rw [BitVec.toNat_ushiftRight, show (62#6).toNat = 62 from rfl, Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  rw [hmulhu_bv, show (2#6).toNat = 2 from rfl, bv64_slli_nat (by decide) (by omega), hlo_bv]
  have hlo_div_lt : (mv * mv).toNat / 2 ^ 62 < 2 ^ 2 := by have hlt := (mv * mv).isLt; omega
  rw [bv64_or_add_disjoint_shift (by decide) (by omega) hlo_div_lt]
  congr 1
  set q := (m * m) / 2 ^ 64
  have hsplit : m * m = (mv * mv).toNat + q * 2 ^ 64 := by omega
  have h64 : 2 ^ 64 = 2 ^ 2 * 2 ^ 62 := by decide
  rw [hsplit, h64, show q * (2 ^ 2 * 2 ^ 62) = (q * 2 ^ 2) * 2 ^ 62 by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

-- =====================================================================
-- Section 4: Chunked Relocatable Proofs for `intLog2BinSqCore`
-- =====================================================================

/-- Chunk 1 (indices 0..6): scans down from `L - 1` to find highest nonzero limb `idx`. -/
private theorem log2_phase1_spec {regions : MemoryRegions} {image : Image}
    {base ptr L : Nat} {s : State}
    (hslice : SliceAt image base intLog2BinSqCore)
    (hbuf : BufOk regions image ptr L false) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hval : 0 < getU s ptr L) (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, ∃ idx : Nat,
      GuardedRunsLe regions image s s' (1 + 6 * L) (1 + 6 * L) ∧
      s'.pc = pcAt (base + 7) ∧ s'.mem = s.mem ∧
      (∀ r, Log2Preserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 ptr ∧ idx < L ∧
      s'.getReg .x5 = BitVec.ofNat 64 idx ∧ s'.getReg .x6 = rdW s (ptr + 8 * idx) ∧
      0 < (rdW s (ptr + 8 * idx)).toNat ∧ getU s ptr L = getU s ptr (idx + 1) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hloop : ∀ rem (hrem_pos : 0 < rem) (hrem_le : rem ≤ L) (st : State),
      st.pc = pcAt (base + 1) → st.mem = s.mem → st.getReg .x5 = BitVec.ofNat 64 rem →
      st.getReg .x10 = BitVec.ofNat 64 ptr → (∀ r, Log2Preserved r → st.getReg r = s.getReg r) →
      getU s ptr L = getU s ptr rem →
      ∃ sf : State, ∃ idx : Nat, GuardedRunsLe regions image st sf (6 * rem) (6 * rem) ∧
        sf.pc = pcAt (base + 7) ∧ sf.mem = s.mem ∧ (∀ r, Log2Preserved r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x10 = BitVec.ofNat 64 ptr ∧ idx < rem ∧ sf.getReg .x5 = BitVec.ofNat 64 idx ∧
        sf.getReg .x6 = rdW s (ptr + 8 * idx) ∧ 0 < (rdW s (ptr + 8 * idx)).toNat ∧
        getU s ptr L = getU s ptr (idx + 1) := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk_le st hpc_k hm_k hx5_k hx10_k hreg_k hgu_k
      obtain ⟨t1, rt1, hpct1, hmt1, hx5_1', hrt1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k (by decide)
      have hx5_t1 : t1.getReg .x5 = BitVec.ofNat 64 k := by rw [hx5_1', hx5_k, bv64_sub_one (by omega) (by omega)]; rfl
      obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
      have haddr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x10 (by decide), hrt1 .x10 (by decide),
            hx10_k, hx7_2, hx5_t1, slli3_eq_mul8' (by omega), bv64_add]
      obtain ⟨t4, rt4, hpct4, hmt4, hx6_4, hrt4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3) hpct3 hbuf (by omega) haddr (by decide)
      have hm4 : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k)))
      have hx6_val : t4.getReg .x6 = rdW s (ptr + 8 * k) := by rw [hx6_4]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1, hm_k]
      have hx5_t4 : t4.getReg .x5 = BitVec.ofNat 64 k := by rw [hrt4 .x5 (by decide), hrt3 .x5 (by decide), hrt2 .x5 (by decide), hx5_t1]
      have hx10_t4 : t4.getReg .x10 = BitVec.ofNat 64 ptr := by rw [hrt4 .x10 (by decide), hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10 (by decide), hx10_k]
      have hreg_t4 : ∀ r, Log2Preserved r → t4.getReg r = s.getReg r := fun r hr =>
        (hrt4 r hr.1.2.1).trans ((hrt3 r hr.1.2.2.1).trans ((hrt2 r hr.1.2.2.1).trans ((hrt1 r hr.1.1).trans (hreg_k r hr))))
      have r4 := ((rt1.thenDo rt2).thenDo rt3).thenDo rt4
      by_cases hnz : (rdW s (ptr + 8 * k)).toNat ≠ 0
      · have hne0 : t4.getReg .x6 ≠ t4.getReg .x0 := by rw [hx6_val, getReg_x0]; intro h; exact hnz (congrArg BitVec.toNat h)
        obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4) hpct4 hne0 (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨t5, k, (GuardedRunsLe.of_exact (r4.thenDo rt5)).mono (by omega) (by omega),
          hpct5, hmt5.trans hm4, fun r hr => (hrt5 r).trans (hreg_t4 r hr),
          (hrt5 .x10).trans hx10_t4, Nat.lt_succ_self k, (hrt5 .x5).trans hx5_t4, (hrt5 .x6).trans hx6_val, by omega, hgu_k⟩
      · have hz : (rdW s (ptr + 8 * k)).toNat = 0 := Classical.not_not.mp hnz
        have heq0 : t4.getReg .x6 = t4.getReg .x0 := by rw [hx6_val, getReg_x0]; exact BitVec.eq_of_toNat_eq hz
        have hgu_prev : getU s ptr L = getU s ptr k := by rw [hgu_k, getU_succ, hz, Nat.zero_mul, Nat.add_zero]
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', getU_zero] at hgu_prev; omega
        obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4) hpct4 heq0
        have hne_k : t5.getReg .x5 ≠ t5.getReg .x0 := by
          rw [hrt5 .x5, hx5_t4, getReg_x0]; intro h; have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5) hpct5 hne_k (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨sf, idx, rrest, hpcf, hmf, hregf, hx10f, hidx, hx5f, hx6f, hposf, hguf⟩ :=
          ih hk_pos (by omega) t6 hpct6 (hmt6.trans (hmt5.trans hm4))
            ((hrt6 .x5).trans ((hrt5 .x5).trans hx5_t4)) ((hrt6 .x10).trans ((hrt5 .x10).trans hx10_t4))
            (fun r hr => (hrt6 r).trans ((hrt5 r).trans (hreg_t4 r hr))) hgu_prev
        exact ⟨sf, idx, ((GuardedRunsLe.of_exact ((r4.thenDo rt5).thenDo rt6)).thenDo rrest).mono (by omega) (by omega),
          hpcf, hmf, hregf, hx10f, by omega, hx5f, hx6f, hposf, hguf⟩
  obtain ⟨sf, idx, rloop, hpcf, hmf, hregf, hx10f, hidx, hx5f, hx6f, hposf, hguf⟩ :=
    hloop L hLpos le_rfl s1 hpc1 hm1 (hx5_1.trans hx11) ((hr1 .x10 (by decide)).trans hx10) (fun r hr => hr1 r hr.1.1) rfl
  exact ⟨sf, idx, ((GuardedRunsLe.of_exact r1).thenDo rloop).mono (by omega) (by omega),
    hpcf, hmf, hregf, hx10f, hidx, hx5f, hx6f, hposf, hguf⟩

/-- Chunk 2 (indices 7..12): computes `b = Nat.log 2 (hi.toNat)` in `x7`. -/
private theorem log2_phase2_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {s : State} {hi : BitVec 64}
    (hslice : SliceAt image base intLog2BinSqCore) (hhi : 0 < hi.toNat)
    (hpc : s.pc = pcAt (base + 7)) (hx6 : s.getReg .x6 = hi) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 4 * 63) (3 + 4 * 63) ∧
      s'.pc = pcAt (base + 13) ∧ s'.mem = s.mem ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x7 = BitVec.ofNat 64 (Nat.log 2 hi.toNat) := by
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx7_1
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc1) hpc1 (by decide)
  have hlog_lt : Nat.log 2 hi.toNat ≤ 63 := by have := Nat.log_lt_of_lt_pow (by omega : hi.toNat ≠ 0) hi.isLt; omega
  set b_tot := Nat.log 2 hi.toNat
  have hpow_div : ∀ k, k ≤ b_tot → (hi.toNat / 2 ^ (k + 1) = 0 ↔ k = b_tot) := fun k hk =>
    ⟨fun h0 => by
      have hlt : hi.toNat < 2 ^ (k + 1) := by
        by_contra hge; have := Nat.div_pos (Nat.le_of_not_lt hge) (show 0 < 2 ^ (k + 1) by positivity); omega
      have := Nat.log_lt_of_lt_pow (by omega : hi.toNat ≠ 0) hlt; omega,
     fun heq => by subst heq; exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) hi.toNat)⟩
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 9) ∧ st.mem = s.mem ∧ st.getReg .x7 = BitVec.ofNat 64 k ∧
    st.getReg .x28 = BitVec.ofNat 64 (hi.toNat / 2 ^ (k + 1)) ∧ (∀ r, r ≠ .x7 → r ≠ .x28 → st.getReg r = s.getReg r)
  have h0 : Inv 0 s2 := ⟨hpc2, hm2.trans hm1, (hr2 .x7 (by decide)).trans hx7_1,
    by rw [hx28_2, hr1 .x6 (by decide), hx6, show (1#6).toNat = 1 from rfl]; apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)],
    fun r h7 h28 => (hr2 r h28).trans (hr1 r h7)⟩
  have hstep : ∀ k st, k < b_tot → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 4 4 ∧ st'.mem = st.mem ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hm_k, hx7_k, hx28_k, hreg_k⟩
    have hnz : hi.toNat / 2 ^ (k + 1) ≠ 0 := fun h => by have := (hpow_div k (by omega)).mp h; omega
    have hne0 : st.getReg .x28 ≠ st.getReg .x0 := by
      rw [hx28_k, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt), show (0#64).toNat = 0 from rfl] at this; exact hnz this
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc_k) hpc_k hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx28_t2, hrt2⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct2) hpct2 (by decide) ((hrt2 .x7 (by decide)).trans ((hrt1 .x7).trans hx7_k)) (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct3) hpct3 (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t4, GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4),
      hmt4.trans (hmt3.trans (hmt2.trans hmt1)), hpct4, hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))),
      (hrt4 .x7).trans hx7_t3, ?_, fun r h7 h28 => (hrt4 r).trans ((hrt3 r h7).trans ((hrt2 r h28).trans ((hrt1 r).trans (hreg_k r h7 h28))))⟩
    rw [hrt4 .x28, hrt3 .x28 (by decide), hx28_t2, hrt1 .x28, hx28_k, show (1#6).toNat = 1 from rfl,
        bv64_srli_nat (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt), Nat.div_div_eq_div_mul, Nat.pow_one, ← Nat.pow_succ]
  obtain ⟨s3, rloop, _, hpc3, hm3, hx7_3, hx28_3, hreg3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => b.mem = a.mem) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) b_tot hstep h0
  have heq0 : s3.getReg .x28 = s3.getReg .x0 := by rw [hx28_3, (hpow_div b_tot le_rfl).mpr rfl, getReg_x0]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3 heq0 (pcAt_br base (by omega) (by decide) (by decide))
  exact ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    hpcf, hmf.trans hm3, fun r h7 h28 => (hrf r).trans (hreg3 r h7 h28), (hrf .x7).trans hx7_3⟩

/-- Arithmetic identity connecting `(idx, b)` normalization to `Nat.log 2` and `normMant63`. -/
private theorem log2_norm_arith {s : State} {ptr L idx : Nat}
    (_hidx : idx < L) (hhi_pos : 0 < (rdW s (ptr + 8 * idx)).toNat)
    (hgu : getU s ptr L = getU s ptr (idx + 1)) :
    let val := getU s ptr L
    let b := Nat.log 2 (rdW s (ptr + 8 * idx)).toNat
    Nat.log 2 val = 64 * idx + b ∧
    (b = 63 → normMant63 val = (rdW s (ptr + 8 * idx)).toNat / 2) ∧
    (b = 62 → normMant63 val = (rdW s (ptr + 8 * idx)).toNat) ∧
    (b < 62 → idx = 0 → normMant63 val = (rdW s (ptr + 8 * idx)).toNat * 2 ^ (62 - b)) ∧
    (b < 62 → 0 < idx → normMant63 val = (rdW s (ptr + 8 * idx)).toNat * 2 ^ (62 - b) + (rdW s (ptr + 8 * (idx - 1))).toNat / 2 ^ (b + 2)) := by
  dsimp only
  set hi := (rdW s (ptr + 8 * idx)).toNat; set b := Nat.log 2 hi
  have hval_eq : getU s ptr L = getU s ptr idx + hi * 2 ^ (64 * idx) := by rw [hgu, getU_succ]
  have hlow_lt : getU s ptr idx < 2 ^ (64 * idx) := getU_lt s ptr idx
  have hhi_lo : 2 ^ b ≤ hi := Nat.pow_log_le_self 2 (by omega)
  have hhi_hi : hi < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) hi
  have hval_lo : 2 ^ (64 * idx + b) ≤ getU s ptr L := by
    rw [hval_eq, Nat.pow_add, Nat.mul_comm (2 ^ (64 * idx))]; have := Nat.mul_le_mul_right (2 ^ (64 * idx)) hhi_lo; omega
  have hval_hi : getU s ptr L < 2 ^ (64 * idx + b + 1) := by
    rw [hval_eq, show 64 * idx + b + 1 = (b + 1) + 64 * idx by omega, Nat.pow_add]
    have hmul : (hi + 1) * 2 ^ (64 * idx) ≤ 2 ^ (b + 1) * 2 ^ (64 * idx) := Nat.mul_le_mul_right _ (by omega); nlinarith
  have he : Nat.log 2 (getU s ptr L) = 64 * idx + b := by
    have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) hval_lo
    have h2 := Nat.log_lt_of_lt_pow (by omega : getU s ptr L ≠ 0) hval_hi; omega
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · intro hb63; unfold normMant63; rw [he, hb63]
    simp only [show 62 ≤ 64 * idx + 63 by omega, ↓reduceIte, show 64 * idx + 63 - 62 = 64 * idx + 1 by omega]
    rw [hval_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  · intro hb62; unfold normMant63; rw [he, hb62]
    simp only [show 62 ≤ 64 * idx + 62 by omega, ↓reduceIte, show 64 * idx + 62 - 62 = 64 * idx by omega]
    rw [hval_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  · intro hb hidx0; unfold normMant63; rw [he, hidx0, Nat.mul_zero, Nat.zero_add]
    simp only [show ¬(62 ≤ b) by omega, ↓reduceIte]
    rw [hval_eq, hidx0, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
  · intro hb hidx_pos; unfold normMant63; rw [he]; simp only [show 62 ≤ 64 * idx + b by omega, ↓reduceIte]
    have hsplit : getU s ptr idx = getU s ptr (idx - 1) + (rdW s (ptr + 8 * (idx - 1))).toNat * 2 ^ (64 * (idx - 1)) := by
      conv_lhs => rw [show idx = (idx - 1) + 1 by omega, getU_succ]
    have hlow2 : getU s ptr (idx - 1) < 2 ^ (64 * (idx - 1)) := getU_lt s ptr (idx - 1)
    have hexp : 64 * idx + b - 62 = 64 * (idx - 1) + (b + 2) := by omega
    have hpow1 : 2 ^ (64 * idx) = 2 ^ (64 * (idx - 1)) * 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (64 * (idx - 1) + (b + 2)) = 2 ^ (64 * (idx - 1)) * 2 ^ (b + 2) := Nat.pow_add _ _ _
    have hpow3 : 2 ^ 64 = 2 ^ (62 - b) * 2 ^ (b + 2) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hexp, hval_eq, hsplit, hpow1, hpow2, ← Nat.div_div_eq_div_mul]
    have hdiv1 : (getU s ptr (idx - 1) + (rdW s (ptr + 8 * (idx - 1))).toNat * 2 ^ (64 * (idx - 1)) +
        hi * (2 ^ (64 * (idx - 1)) * 2 ^ 64)) / 2 ^ (64 * (idx - 1)) =
        (rdW s (ptr + 8 * (idx - 1))).toNat + hi * 2 ^ 64 := by
      rw [show getU s ptr (idx - 1) + (rdW s (ptr + 8 * (idx - 1))).toNat * 2 ^ (64 * (idx - 1)) +
          hi * (2 ^ (64 * (idx - 1)) * 2 ^ 64) =
          getU s ptr (idx - 1) + ((rdW s (ptr + 8 * (idx - 1))).toNat + hi * 2 ^ 64) * 2 ^ (64 * (idx - 1)) by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow2, Nat.zero_add]
    rw [hdiv1, hpow3, show hi * (2 ^ (62 - b) * 2 ^ (b + 2)) = (hi * 2 ^ (62 - b)) * 2 ^ (b + 2) by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

/-- Helper for Chunk 3 (`b < 62`, indices 23..32): shifts `hi` left and blends top bits of `lo`. -/
private theorem log2_phase3_lt62 {regions : MemoryRegions} {image : Image}
    {base ptr L idx : Nat} {t6 s0 : State}
    (hslice : SliceAt image base intLog2BinSqCore) (hbuf : BufOk regions image ptr L false) (hL : L < 2 ^ 20)
    (hidx : idx < L) (hhi_pos : 0 < (rdW s0 (ptr + 8 * idx)).toNat) (hgu : getU s0 ptr L = getU s0 ptr (idx + 1))
    (hblt : Nat.log 2 (rdW s0 (ptr + 8 * idx)).toNat < 62)
    (hpc : t6.pc = pcAt (base + 23)) (hmem : t6.mem = s0.mem)
    (hx5 : t6.getReg .x5 = BitVec.ofNat 64 idx) (hx6 : t6.getReg .x6 = rdW s0 (ptr + 8 * idx))
    (hx7 : t6.getReg .x7 = BitVec.ofNat 64 (Nat.log 2 (rdW s0 (ptr + 8 * idx)).toNat))
    (hx10 : t6.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx28 : t6.getReg .x28 = BitVec.ofNat 64 (Nat.log 2 (getU s0 ptr L)))
    (hx30 : t6.getReg .x30 = BitVec.ofNat 64 62) :
    ∃ s' : State, GuardedRunsLe regions image t6 s' 10 10 ∧
      s'.pc = pcAt (base + 33) ∧ s'.mem = s0.mem ∧
      (∀ r, Log2Preserved r → s'.getReg r = t6.getReg r) ∧
      s'.getReg .x28 = BitVec.ofNat 64 (Nat.log 2 (getU s0 ptr L)) ∧
      s'.getReg .x29 = BitVec.ofNat 64 (normMant63 (getU s0 ptr L)) := by
  set hi := rdW s0 (ptr + 8 * idx); set b := Nat.log 2 hi.toNat
  have hb62 : b < 62 := hblt
  have harith := log2_norm_arith hidx hhi_pos hgu
  obtain ⟨t7, rt7, hpct7, hmt7, hx30_7, hrt7⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc) hpc (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx29_8, hrt8⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpct7) hpct7 (by decide)
  have hsh_val : (t7.getReg .x30).toNat % 64 = 62 - b := by
    rw [hx30_7, hx30, hx7]
    have hsub : BitVec.ofNat 64 62 - BitVec.ofNat 64 b = BitVec.ofNat 64 (62 - b) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    rw [hsub, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  have hhi_shift_lt : hi.toNat * 2 ^ (62 - b) < 2 ^ 63 := by
    have hlt : hi.toNat < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) hi.toNat
    have hp : 2 ^ 63 = 2 ^ (b + 1) * 2 ^ (62 - b) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp]; exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  have hx29_val : t8.getReg .x29 = BitVec.ofNat 64 (hi.toNat * 2 ^ (62 - b)) := by
    rw [hx29_8, hrt7 .x6 (by decide), hx6, hsh_val]; conv_lhs => rw [← bv64_ofNat_toNat hi]
    exact bv64_slli_nat (by omega) (by omega)
  have hm8 : t8.mem = s0.mem := hmt8.trans (hmt7.trans hmem)
  have hx5_t8 : t8.getReg .x5 = BitVec.ofNat 64 idx := (hrt8 .x5 (by decide)).trans ((hrt7 .x5 (by decide)).trans hx5)
  have hx28_t8 : t8.getReg .x28 = BitVec.ofNat 64 (Nat.log 2 (getU s0 ptr L)) := (hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans hx28)
  have hreg_t8 : ∀ r, Log2Preserved r → t8.getReg r = t6.getReg r := fun r hr => (hrt8 r hr.1.2.2.2.2.1).trans (hrt7 r hr.1.2.2.2.2.2.1)
  by_cases hidx0 : idx = 0
  · have heq0 : t8.getReg .x5 = t8.getReg .x0 := by rw [hx5_t8, hidx0, getReg_x0]
    obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct8) hpct8 heq0 (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨t9, (GuardedRunsLe.of_exact ((rt7.thenDo rt8).thenDo rt9)).mono (by omega) (by omega),
      hpct9, hmt9.trans hm8, fun r hr => (hrt9 r).trans (hreg_t8 r hr),
      (hrt9 .x28).trans hx28_t8, (hrt9 .x29).trans (hx29_val.trans (by rw [harith.2.2.2.1 hblt hidx0]))⟩
  · have hidx_pos : 0 < idx := by omega
    have hne0 : t8.getReg .x5 ≠ t8.getReg .x0 := by
      rw [hx5_t8, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct8) hpct8 hne0
    obtain ⟨t10, rt10, hpct10, hmt10, hx31_10, hrt10⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpct9) hpct9 (by decide)
    have hx31_idx : t10.getReg .x31 = BitVec.ofNat 64 (idx - 1) := by rw [hx31_10, hrt9 .x5, hx5_t8, bv64_sub_one hidx_pos (by omega)]
    obtain ⟨t11, rt11, hpct11, hmt11, hx31_11, hrt11⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpct10) hpct10 (by decide)
    obtain ⟨t12, rt12, hpct12, hmt12, hx31_12, hrt12⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpct11) hpct11 (by decide)
    have hx10_t11 : t11.getReg .x10 = BitVec.ofNat 64 ptr :=
      (hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10).trans ((hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans hx10))))
    have haddr_lo : t12.getReg .x31 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * (idx - 1)) := by
      rw [sext12_zero, BitVec.add_zero, hx31_12, hx10_t11, hx31_11, hx31_idx, slli3_eq_mul8' (by omega), bv64_add]
    obtain ⟨t13, rt13, hpct13, hmt13, hx31_13, hrt13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpct12) hpct12 hbuf (by omega) haddr_lo (by decide)
    have hx7_t13 : t13.getReg .x7 = BitVec.ofNat 64 b :=
      (hrt13 .x7 (by decide)).trans ((hrt12 .x7 (by decide)).trans ((hrt11 .x7 (by decide)).trans ((hrt10 .x7 (by decide)).trans
        ((hrt9 .x7).trans ((hrt8 .x7 (by decide)).trans ((hrt7 .x7 (by decide)).trans hx7))))))
    obtain ⟨t14, rt14, hpct14, hmt14, hx30_14, hrt14⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpct13) hpct13 (by decide) hx7_t13 (by decide)
    obtain ⟨t15, rt15, hpct15, hmt15, hx31_15, hrt15⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpct14) hpct14 (by decide)
    obtain ⟨t16, rt16, hpct16, hmt16, hx29_16, hrt16⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpct15) hpct15 (by decide)
    have hlo_mem : t13.getReg .x31 = rdW s0 (ptr + 8 * (idx - 1)) := by rw [hx31_13]; unfold rdW MachineState.getMem; rw [hmt12, hmt11, hmt10, hmt9, hm8]
    have hlo_shr : t15.getReg .x31 = BitVec.ofNat 64 ((rdW s0 (ptr + 8 * (idx - 1))).toNat / 2 ^ (b + 2)) := by
      have hb2_64 : b + 2 < 2 ^ 64 := by omega
      have hb2_lt : b + 2 < 64 := by omega
      rw [hx31_15, hrt14 .x31 (by decide), hlo_mem, hx30_14, bv64_toNat_eq hb2_64, Nat.mod_eq_of_lt hb2_lt]
      conv_lhs => rw [← bv64_ofNat_toNat (rdW s0 (ptr + 8 * (idx - 1)))]
      exact bv64_srli_nat (rdW s0 (ptr + 8 * (idx - 1))).isLt
    have hlo_div_lt : (rdW s0 (ptr + 8 * (idx - 1))).toNat / 2 ^ (b + 2) < 2 ^ (62 - b) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 62 - b + (b + 2) = 64 by omega]; exact (rdW s0 (ptr + 8 * (idx - 1))).isLt
    refine ⟨t16, GuardedRunsLe.of_exact (((((((((rt7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15).thenDo rt16),
      hpct16, hmt16.trans (hmt15.trans (hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans hm8))))))),
      fun r hr => (hrt16 r hr.1.2.2.2.2.1).trans ((hrt15 r hr.1.2.2.2.2.2.2).trans ((hrt14 r hr.1.2.2.2.2.2.1).trans
        ((hrt13 r hr.1.2.2.2.2.2.2).trans ((hrt12 r hr.1.2.2.2.2.2.2).trans ((hrt11 r hr.1.2.2.2.2.2.2).trans
          ((hrt10 r hr.1.2.2.2.2.2.2).trans ((hrt9 r).trans (hreg_t8 r hr)))))))),
      (hrt16 .x28 (by decide)).trans ((hrt15 .x28 (by decide)).trans ((hrt14 .x28 (by decide)).trans ((hrt13 .x28 (by decide)).trans
        ((hrt12 .x28 (by decide)).trans ((hrt11 .x28 (by decide)).trans ((hrt10 .x28 (by decide)).trans ((hrt9 .x28).trans hx28_t8))))))), ?_⟩
    rw [hx29_16, hrt15 .x29 (by decide), hrt14 .x29 (by decide), hrt13 .x29 (by decide), hrt12 .x29 (by decide),
        hrt11 .x29 (by decide), hrt10 .x29 (by decide), hrt9 .x29, hx29_val, hlo_shr,
        bv64_or_add_disjoint_shift (by omega) (by omega) hlo_div_lt, harith.2.2.2.2 hblt hidx_pos]

/-- Chunk 3 (indices 13..32): computes `e = Nat.log 2 val` in `x28` and `m = normMant63 val` in `x29`. -/
private theorem log2_phase3_spec {regions : MemoryRegions} {image : Image}
    {base ptr L idx : Nat} {s s0 : State}
    (hslice : SliceAt image base intLog2BinSqCore) (hbuf : BufOk regions image ptr L false) (hL : L < 2 ^ 20)
    (hidx : idx < L) (hhi_pos : 0 < (rdW s0 (ptr + 8 * idx)).toNat) (hgu : getU s0 ptr L = getU s0 ptr (idx + 1))
    (hpc : s.pc = pcAt (base + 13)) (hmem : s.mem = s0.mem)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 idx) (hx6 : s.getReg .x6 = rdW s0 (ptr + 8 * idx))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (Nat.log 2 (rdW s0 (ptr + 8 * idx)).toNat))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr) :
    ∃ s' : State, GuardedRunsLe regions image s s' 16 16 ∧
      s'.pc = pcAt (base + 33) ∧ s'.mem = s0.mem ∧
      (∀ r, Log2Preserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x28 = BitVec.ofNat 64 (Nat.log 2 (getU s0 ptr L)) ∧
      s'.getReg .x29 = BitVec.ofNat 64 (normMant63 (getU s0 ptr L)) := by
  set hi := rdW s0 (ptr + 8 * idx); set b := Nat.log 2 hi.toNat
  have hb_le : b ≤ 63 := by have := Nat.log_lt_of_lt_pow (by omega : hi.toNat ≠ 0) hi.isLt; omega
  have harith := log2_norm_arith hidx hhi_pos hgu
  obtain ⟨t1, rt1, hpct1, hmt1, hx28_1, hrt1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx28_2, hrt2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx30_3, hrt3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct2) hpct2 (by decide)
  have he_val : t3.getReg .x28 = BitVec.ofNat 64 (Nat.log 2 (getU s0 ptr L)) := by
    rw [hrt3 .x28 (by decide), hx28_2, hx28_1, hx5, hrt1 .x7 (by decide), hx7,
        show (6#6).toNat = 6 from rfl, bv64_slli_nat (by decide) (by omega), bv64_add, harith.1,
        show idx * 2 ^ 6 = 64 * idx by ring]
  have hx7_t3 : t3.getReg .x7 = BitVec.ofNat 64 b := (hrt3 .x7 (by decide)).trans ((hrt2 .x7 (by decide)).trans ((hrt1 .x7 (by decide)).trans hx7))
  have hx6_t3 : t3.getReg .x6 = hi := (hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6 (by decide)).trans hx6))
  have hx5_t3 : t3.getReg .x5 = BitVec.ofNat 64 idx := (hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5 (by decide)).trans hx5))
  have hx10_t3 : t3.getReg .x10 = BitVec.ofNat 64 ptr := (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10 (by decide)).trans hx10))
  have hreg_t3 : ∀ r, Log2Preserved r → t3.getReg r = s.getReg r := fun r hr =>
    (hrt3 r hr.1.2.2.2.2.2.1).trans ((hrt2 r hr.1.2.2.2.1).trans (hrt1 r hr.1.2.2.2.1))
  have hm3 : t3.mem = s0.mem := hmt3.trans (hmt2.trans (hmt1.trans hmem))
  have r3 := (rt1.thenDo rt2).thenDo rt3
  by_cases hb63 : b = 63
  · have heq63 : t3.getReg .x7 = t3.getReg .x30 := by rw [hx7_t3, hx30_3, hb63, show signExtend12 63 = BitVec.ofNat 64 63 by decide]
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct3) hpct3 heq63
    obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct5) hpct5 (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t6, (GuardedRunsLe.of_exact (((r3.thenDo rt4).thenDo rt5).thenDo rt6)).mono (by omega) (by omega),
      hpct6, hmt6.trans (hmt5.trans (hmt4.trans hm3)),
      fun r hr => (hrt6 r).trans ((hrt5 r hr.1.2.2.2.2.1).trans ((hrt4 r).trans (hreg_t3 r hr))),
      (hrt6 .x28).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28).trans he_val)), ?_⟩
    rw [hrt6 .x29, hx29_5, hrt4 .x6, hx6_t3, harith.2.1 hb63, show (1#6).toNat = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)]
  · have hne63 : t3.getReg .x7 ≠ t3.getReg .x30 := by
      rw [hx7_t3, hx30_3, show signExtend12 63 = BitVec.ofNat 64 63 by decide]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)] at this; exact hb63 this
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct3) hpct3 hne63 (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t5, rt5, hpct5, hmt5, hx30_5, hrt5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct4) hpct4 (by decide)
    have r5 := (r3.thenDo rt4).thenDo rt5
    by_cases hb62 : b = 62
    · have heq62 : t5.getReg .x7 = t5.getReg .x30 := by rw [hrt5 .x7 (by decide), hrt4 .x7, hx7_t3, hx30_5, hb62, show signExtend12 62 = BitVec.ofNat 64 62 by decide]
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct5) hpct5 heq62
      obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct6) hpct6 (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct7) hpct7 (pcAt_jl base (by omega) (by decide) (by decide))
      refine ⟨t8, (GuardedRunsLe.of_exact (((r5.thenDo rt6).thenDo rt7).thenDo rt8)).mono (by omega) (by omega),
        hpct8, hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans hm3)))),
        fun r hr => (hrt8 r).trans ((hrt7 r hr.1.2.2.2.2.1).trans ((hrt6 r).trans ((hrt5 r hr.1.2.2.2.2.2.1).trans ((hrt4 r).trans (hreg_t3 r hr))))),
        (hrt8 .x28).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28).trans he_val)))), ?_⟩
      rw [hrt8 .x29, hx29_7, hrt6 .x6, hrt5 .x6 (by decide), hrt4 .x6, hx6_t3, harith.2.2.1 hb62]; exact (bv64_ofNat_toNat hi).symm
    · have hblt : b < 62 := by omega
      have hne62 : t5.getReg .x7 ≠ t5.getReg .x30 := by
        rw [hrt5 .x7 (by decide), hrt4 .x7, hx7_t3, hx30_5, show signExtend12 62 = BitVec.ofNat 64 62 by decide]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)] at this; exact hb62 this
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct5) hpct5 hne62 (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨sf, rrest, hpcf, hmf, hregf, hx28f, hx29f⟩ :=
        log2_phase3_lt62 hslice hbuf hL hidx hhi_pos hgu hblt hpct6 (hmt6.trans (hmt5.trans (hmt4.trans hm3)))
          ((hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5).trans hx5_t3)))
          ((hrt6 .x6).trans ((hrt5 .x6 (by decide)).trans ((hrt4 .x6).trans hx6_t3)))
          ((hrt6 .x7).trans ((hrt5 .x7 (by decide)).trans ((hrt4 .x7).trans hx7_t3)))
          ((hrt6 .x10).trans ((hrt5 .x10 (by decide)).trans ((hrt4 .x10).trans hx10_t3)))
          ((hrt6 .x28).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28).trans he_val)))
          ((hrt6 .x30).trans (hx30_5.trans (by decide : signExtend12 62 = BitVec.ofNat 64 62)))
      exact ⟨sf, ((GuardedRunsLe.of_exact (r5.thenDo rt6)).thenDo rrest).mono (by omega) (by omega),
        hpcf, hmf, fun r hr => (hregf r hr).trans ((hrt6 r).trans ((hrt5 r hr.1.2.2.2.2.2.1).trans ((hrt4 r).trans (hreg_t3 r hr)))), hx28f, hx29f⟩

/-- Helper: one binary-squaring loop body (`35..44` in `intLog2BinSqCore`). -/
private theorem log2_binSq_body_step {regions : MemoryRegions} {image : Image}
    {base e m0 k : Nat} {s st : State}
    (hslice : SliceAt image base intLog2BinSqCore) (hk : k < 24)
    (hpc_k : st.pc = pcAt (base + 35)) (hm_k : st.mem = s.mem)
    (hx28_k : st.getReg .x28 = BitVec.ofNat 64 e)
    (hx29_k : st.getReg .x29 = BitVec.ofNat 64 (binSqIter k m0 0).1)
    (hx30_k : st.getReg .x30 = BitVec.ofNat 64 (binSqIter k m0 0).2)
    (hx31_k : st.getReg .x31 = BitVec.ofNat 64 (24 - k))
    (hm_lo : 2 ^ 62 ≤ (binSqIter k m0 0).1) (hm_hi : (binSqIter k m0 0).1 < 2 ^ 63)
    (hfr_lt : (binSqIter k m0 0).2 < 2 ^ k)
    (hreg_k : ∀ r, Log2Preserved r → st.getReg r = s.getReg r) :
    ∃ t10 : State, GuardedRuns regions image st t10 10 12 ∧
      t10.pc = pcAt (base + 45) ∧ t10.mem = s.mem ∧
      t10.getReg .x28 = BitVec.ofNat 64 e ∧
      t10.getReg .x29 = BitVec.ofNat 64 (binSqIter (k + 1) m0 0).1 ∧
      t10.getReg .x30 = BitVec.ofNat 64 (binSqIter (k + 1) m0 0).2 ∧
      t10.getReg .x31 = BitVec.ofNat 64 (24 - (k + 1)) ∧
      2 ^ 62 ≤ (binSqIter (k + 1) m0 0).1 ∧ (binSqIter (k + 1) m0 0).1 < 2 ^ 63 ∧
      (binSqIter (k + 1) m0 0).2 < 2 ^ (k + 1) ∧
      (∀ r, Log2Preserved r → t10.getReg r = s.getReg r) := by
  have hiter_succ : ∀ n m f, binSqIter (n + 1) m f = binSqStep (binSqIter n m f).1 (binSqIter n m f).2 := by
    intro n; induction n with
    | zero => intro m f; rfl
    | succ n ih => intro m f; exact ih (binSqStep m f).1 (binSqStep m f).2
  set m := (binSqIter k m0 0).1; set fr := (binSqIter k m0 0).2
  have hstep_rng := binSqStep_in_range (frac := fr) hm_lo hm_hi
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc_k) hpc_k (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ := step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpct4) hpct4 (by decide)
  have hm2_eq : t5.getReg .x29 = BitVec.ofNat 64 ((m * m) / 2 ^ 62) := by
    rw [hx29_5, hrt4 .x6 (by decide), hx6_3, hx6_2, hrt1 .x29 (by decide), hx29_k,
        hx5_4, hrt3 .x5 (by decide), hrt2 .x5 (by decide), hx5_1, hx29_k]; exact bv64_binSq_m2 hm_lo hm_hi
  obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpct5) hpct5 (by decide)
  set m2 := (m * m) / 2 ^ 62
  have hm2_lt64 : m2 < 2 ^ 64 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (Nat.mul_lt_mul'' hm_hi hm_hi) (by decide)
  have hbit_eq : t6.getReg .x5 = BitVec.ofNat 64 (m2 / 2 ^ 63) := by
    rw [hx5_6, hm2_eq, show (63#6).toNat = 63 from rfl, bv64_srli_nat hm2_lt64]
  obtain ⟨t7, rt7, hpct7, hmt7, hx30_7, hrt7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx30_8, hrt8⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx29_9, hrt9⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx31_10, hrt10⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpct9) hpct9 (by decide)
  have hfr_lt24 : fr < 2 ^ 24 := lt_of_lt_of_le hfr_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hfr_new : t10.getReg .x30 = BitVec.ofNat 64 (fr * 2 + m2 / 2 ^ 63) := by
    rw [hrt10 .x30 (by decide), hrt9 .x30 (by decide), hx30_8, hx30_7, hrt6 .x30 (by decide), hrt5 .x30 (by decide),
        hrt4 .x30 (by decide), hrt3 .x30 (by decide), hrt2 .x30 (by decide), hrt1 .x30 (by decide), hx30_k,
        hrt7 .x5 (by decide), hbit_eq, show (1#6).toNat = 1 from rfl, bv64_slli_nat (by decide) (by omega),
        bv64_or_add_disjoint_shift (k := 1) (by decide) (by omega) (by have := hstep_rng.2.2; omega), Nat.pow_one]
  have hm_new : t10.getReg .x29 = BitVec.ofNat 64 (m2 / 2 ^ (m2 / 2 ^ 63)) := by
    rw [hrt10 .x29 (by decide), hx29_9, hrt8 .x29 (by decide), hrt7 .x29 (by decide), hrt6 .x29 (by decide),
        hm2_eq, hrt8 .x5 (by decide), hrt7 .x5 (by decide), hbit_eq,
        bv64_toNat_eq (by have := hstep_rng.2.2; omega), Nat.mod_eq_of_lt (by have := hstep_rng.2.2; omega), bv64_srli_nat hm2_lt64]
  have hx31_new : t10.getReg .x31 = BitVec.ofNat 64 (24 - (k + 1)) := by
    rw [hx31_10, hrt9 .x31 (by decide), hrt8 .x31 (by decide), hrt7 .x31 (by decide), hrt6 .x31 (by decide),
        hrt5 .x31 (by decide), hrt4 .x31 (by decide), hrt3 .x31 (by decide), hrt2 .x31 (by decide), hrt1 .x31 (by decide),
        hx31_k, bv64_sub_one (by omega) (by omega), show 24 - k - 1 = 24 - (k + 1) by omega]
  refine ⟨t10, ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10,
    hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))))))))),
    (hrt10 .x28 (by decide)).trans ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans
      ((hrt6 .x28 (by decide)).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28 (by decide)).trans ((hrt3 .x28 (by decide)).trans
        ((hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans hx28_k))))))))),
    by rw [hiter_succ]; exact hm_new, by rw [hiter_succ]; exact hfr_new, hx31_new,
    by rw [hiter_succ]; exact hstep_rng.1, by rw [hiter_succ]; exact hstep_rng.2.1,
    by rw [hiter_succ]; dsimp only [binSqStep]; rw [Nat.pow_succ]; have := hstep_rng.2.2; change fr * 2 + m2 / 2 ^ 63 < 2 ^ k * 2; omega,
    fun r hr => (hrt10 r hr.1.2.2.2.2.2.2).trans ((hrt9 r hr.1.2.2.2.2.1).trans ((hrt8 r hr.1.2.2.2.2.2.1).trans
      ((hrt7 r hr.1.2.2.2.2.2.1).trans ((hrt6 r hr.1.1).trans ((hrt5 r hr.1.2.2.2.2.1).trans ((hrt4 r hr.1.1).trans
        ((hrt3 r hr.1.2.1).trans ((hrt2 r hr.1.2.1).trans ((hrt1 r hr.1.1).trans (hreg_k r hr))))))))))⟩

/-- Chunk 4 (indices 33..47): 24-step binary-squaring loop + final `(e << 24) | frac`. -/
private theorem log2_phase45_spec {regions : MemoryRegions} {image : Image}
    {base e m0 : Nat} {s : State}
    (hslice : SliceAt image base intLog2BinSqCore) (he : e < 2 ^ 39) (hm0_lo : 2 ^ 62 ≤ m0) (hm0_hi : m0 < 2 ^ 63)
    (hpc : s.pc = pcAt (base + 33)) (hx28 : s.getReg .x28 = BitVec.ofNat 64 e) (hx29 : s.getReg .x29 = BitVec.ofNat 64 m0) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 24 * 11) (4 + 24 * 13) ∧
      s'.pc = pcAt (base + 48) ∧ s'.mem = s.mem ∧
      (∀ r, Log2Preserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (e * 2 ^ 24 + (binSqIter 24 m0 0).2) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx30_1
  obtain ⟨s2, r2, hpc2, hm2, hx31_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc1) hpc1 (by decide)
  rw [show signExtend12 24 = BitVec.ofNat 64 24 by decide] at hx31_2
  let Inv : Nat → State → Prop := fun k st =>
    let p := binSqIter k m0 0
    k ≤ 24 ∧ st.pc = pcAt (base + 35) ∧ st.mem = s.mem ∧ st.getReg .x28 = BitVec.ofNat 64 e ∧
    st.getReg .x29 = BitVec.ofNat 64 p.1 ∧ st.getReg .x30 = BitVec.ofNat 64 p.2 ∧
    st.getReg .x31 = BitVec.ofNat 64 (24 - k) ∧ 2 ^ 62 ≤ p.1 ∧ p.1 < 2 ^ 63 ∧ p.2 < 2 ^ k ∧
    (∀ r, Log2Preserved r → st.getReg r = s.getReg r)
  have h0 : Inv 0 s2 := ⟨by decide, hpc2, hm2.trans hm1,
    (hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28),
    (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29),
    (hr2 .x30 (by decide)).trans hx30_1, hx31_2, hm0_lo, hm0_hi, by dsimp only [binSqIter]; decide,
    fun r hr => (hr2 r hr.1.2.2.2.2.2.2).trans (hr1 r hr.1.2.2.2.2.2.1)⟩
  have hstep23 : ∀ k st, k < 23 → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 11 13 ∧ st'.mem = st.mem ∧ Inv (k + 1) st' := by
    intro k st hk ⟨_, hpc_k, hm_k, hx28_k, hx29_k, hx30_k, hx31_k, hlo_k, hhi_k, hfr_k, hreg_k⟩
    obtain ⟨t10, r10, hpct10, hmt10, hx28', hx29', hx30', hx31', hlo', hhi', hfr', hreg'⟩ :=
      log2_binSq_body_step hslice (by omega) hpc_k hm_k hx28_k hx29_k hx30_k hx31_k hlo_k hhi_k hfr_k hreg_k
    have hne0 : t10.getReg .x31 ≠ t10.getReg .x0 := by
      rw [hx31', getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpct10) hpct10 hne0 (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨t11, GuardedRunsLe.of_exact (r10.thenDo rt11), (hmt11.trans hmt10).trans hm_k.symm,
      by omega, hpct11, hmt11.trans hmt10, (hrt11 .x28).trans hx28', (hrt11 .x29).trans hx29',
      (hrt11 .x30).trans hx30', (hrt11 .x31).trans hx31', hlo', hhi', hfr', fun r hr => (hrt11 r).trans (hreg' r hr)⟩
  obtain ⟨s23, r23, _, _, hpc23, hm23, hx28_23, hx29_23, hx30_23, hx31_23, hlo23, hhi23, hfr23, hreg23⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => b.mem = a.mem) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) 23 hstep23 h0
  obtain ⟨t10, r10, hpct10, hmt10, hx28_f, _, hx30_f, hx31_f, _, _, hfr_f, hreg_f⟩ :=
    log2_binSq_body_step hslice (by decide) hpc23 hm23 hx28_23 hx29_23 hx30_23 hx31_23 hlo23 hhi23 hfr23 hreg23
  have heq0 : t10.getReg .x31 = t10.getReg .x0 := by rw [hx31_f, getReg_x0]
  obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpct10) hpct10 heq0
  obtain ⟨t12, rt12, hpct12, hmt12, hx28_12, hrt12⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpct11) hpct11 (by decide)
  obtain ⟨sf, rsf, hpcf, hmf, hx10_f, hrf⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpct12) hpct12 (by decide)
  have hrun := (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r23).thenDo (GuardedRunsLe.of_exact (((r10.thenDo rt11).thenDo rt12).thenDo rsf)))
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, hmf.trans (hmt12.trans (hmt11.trans hmt10)),
    fun r hr => (hrf r hr.2).trans ((hrt12 r hr.1.2.2.2.1).trans ((hrt11 r).trans (hreg_f r hr))), ?_⟩
  rw [hx10_f, hx28_12, hrt11 .x28, hx28_f, show (24#6).toNat = 24 from rfl, bv64_slli_nat (by decide) (by omega),
      hrt12 .x30 (by decide), hrt11 .x30, hx30_f, bv64_or_add_disjoint_shift (k := 24) (by decide) (by omega) hfr_f]

/-- **Master Relocatable Spec for `intLog2BinSqCore` (48 instrs, fall-through to `base + 48`):**
Computes exact `intLog2BinSq (getU s ptr L) 24` with ZERO memory writes, preserving all
`Log2Preserved` registers (`ra, s0..s11, x11..x17`). -/
theorem intLog2BinSqCore_spec {regions : MemoryRegions} {image : Image}
    {base ptr L : Nat} {s : State}
    (hslice : SliceAt image base intLog2BinSqCore) (hbuf : BufOk regions image ptr L false)
    (hLpos : 0 < L) (hL : L < 2 ^ 20) (hval : 0 < getU s ptr L)
    (hpc : s.pc = pcAt base) (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (540 + 6 * L) (588 + 6 * L) ∧
      s'.pc = pcAt (base + 48) ∧ s'.mem = s.mem ∧
      (∀ r, Log2Preserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (intLog2BinSq (getU s ptr L) 24) := by
  obtain ⟨s1, idx, r1, hpc1, hm1, hreg1, hx10_1, hidx, hx5_1, hx6_1, hhi_pos, hgu⟩ :=
    log2_phase1_spec hslice hbuf hLpos hL hval hpc hx10 hx11
  obtain ⟨s2, r2, hpc2, hm2, hreg2, hx7_2⟩ := log2_phase2_spec hslice hhi_pos hpc1 hx6_1
  obtain ⟨s3, r3, hpc3, hm3, hreg3, hx28_3, hx29_3⟩ :=
    log2_phase3_spec hslice hbuf hL hidx hhi_pos hgu hpc2 (hm2.trans hm1)
      ((hreg2 .x5 (by decide) (by decide)).trans hx5_1) ((hreg2 .x6 (by decide) (by decide)).trans hx6_1)
      hx7_2 ((hreg2 .x10 (by decide) (by decide)).trans hx10_1)
  have he_lt : Nat.log 2 (getU s ptr L) < 2 ^ 39 := by
    have := Nat.log_lt_of_lt_pow (by omega : getU s ptr L ≠ 0) (getU_lt s ptr L); omega
  have hm0 := normMant63_bounds hval
  obtain ⟨sf, r4, hpcf, hmf, hreg4, hx10_f⟩ := log2_phase45_spec hslice he_lt hm0.1 hm0.2 hpc3 hx28_3 hx29_3
  exact ⟨sf, (((r1.thenDo r2).thenDo r3).thenDo r4).mono (by omega) (by omega), hpcf, hmf.trans hm3,
    fun r hr => (hreg4 r hr).trans ((hreg3 r hr).trans ((hreg2 r hr.1.2.2.1 hr.1.2.2.2.1).trans (hreg1 r hr))), hx10_f⟩

/-- Callable `intLog2BinSqCode` spec (49 instrs, returns via `ret`). -/
theorem intLog2BinSq_spec {regions : MemoryRegions} {image : Image}
    {base ptr L ret : Nat} {s : State}
    (hslice : SliceAt image base intLog2BinSqCode) (hbuf : BufOk regions image ptr L false)
    (hLpos : 0 < L) (hL : L < 2 ^ 20) (hval : 0 < getU s ptr L) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (541 + 6 * L) (589 + 6 * L) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧ (∀ r, Log2Preserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (intLog2BinSq (getU s ptr L) 24) := by
  obtain ⟨s1, r1, hpc1, hm1, hreg1, hx10_1⟩ := intLog2BinSqCore_spec hslice.left hbuf hLpos hL hval hpc hx10 hx11
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc1) hpc1 ((hreg1 .x1 (by decide)).trans hra) hret
  exact ⟨sf, (r1.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    hpcf, hmf.trans hm1, fun r hr => (hrf r).trans (hreg1 r hr), (hrf .x10).trans hx10_1⟩

end Compressor.Primal
