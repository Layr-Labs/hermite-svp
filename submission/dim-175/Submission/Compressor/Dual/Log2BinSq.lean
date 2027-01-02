import Submission.Compressor.Dual.Layout
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Table-Free 24-Bit Binary-Squaring Fixed-Point `log2` (`Compressor.Dual.Log2BinSq`)

Relocatable RV64IM implementation and full Lean verification of `int_log2_bin_sq(val, 24)`
matching `primal_params.py:803` bit-for-bit, with ZERO lookup tables and ZERO divisions:
1. `intLog2BinSqSpec`: exact functional specification on arbitrary `x : Nat`.
2. `intLog2BinSqSpec_bounds`: unconditional real-valued error bound
   `2^(res / 2^24) ≤ x ≤ 2^(res / 2^24 + 2^(-24) + 2^(-60))` for every `x ≥ 1`.
3. `intLog2BinSqCode` (52 instructions, 100% relocatable via `SliceAt`):
   returns `BitVec.ofNat 64 (intLog2BinSqSpec (getU s ptr L))` in `x10`,
   leaves memory untouched, preserves `IsCalleeSaved`, in `≤ 690 + 7 * L` cycles.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure Functional Specification & Exact Error Bounds
-- =====================================================================

/-- One binary-squaring step on normalized 63-bit mantissa `m ∈ [2^62, 2^63)`. -/
def binSqStep (m frac : Nat) : Nat × Nat :=
  let m2 := (m * m) / 2 ^ 62
  if 2 ^ 63 ≤ m2 then (m2 / 2, 2 * frac + 1) else (m2, 2 * frac)

/-- `n` iterations of binary-squaring fractional `log2`. -/
def binSqIter : Nat → Nat → Nat → Nat × Nat
  | 0, m, frac => (m, frac)
  | n + 1, m, frac =>
      let p := binSqStep m frac
      binSqIter n p.1 p.2

/-- Normalized 63-bit mantissa of `x > 0` with `e = Nat.log 2 x`: sits in `[2^62, 2^63)`. -/
def normMant63 (x e : Nat) : Nat :=
  if 62 ≤ e then x / 2 ^ (e - 62) else x * 2 ^ (62 - e)

/-- Exact functional spec matching `int_log2_bin_sq(x, 24)` bit-for-bit. -/
def intLog2BinSqSpec (x : Nat) : Nat :=
  let e := Nat.log 2 x
  let m := normMant63 x e
  e * 2 ^ 24 + (binSqIter 24 m 0).2

theorem normMant63_bounds {x : Nat} (hx : 0 < x) :
    let e := Nat.log 2 x
    2 ^ 62 ≤ normMant63 x e ∧ normMant63 x e < 2 ^ 63 := by
  intro e
  have hlo : 2 ^ e ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hhi : x < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) x
  unfold normMant63
  by_cases he : 62 ≤ e
  · simp only [he, ↓reduceIte]
    have hpow1 : 2 ^ e = 2 ^ 62 * 2 ^ (e - 62) := by
      rw [← Nat.pow_add, show 62 + (e - 62) = e by omega]
    have hpow2 : 2 ^ (e + 1) = 2 ^ 63 * 2 ^ (e - 62) := by
      rw [← Nat.pow_add, show 63 + (e - 62) = e + 1 by omega]
    have hp : 0 < 2 ^ (e - 62) := by positivity
    rw [hpow1] at hlo; rw [hpow2] at hhi
    exact ⟨(Nat.le_div_iff_mul_le hp).mpr hlo, Nat.div_lt_of_lt_mul (by linarith)⟩
  · simp only [he, ↓reduceIte]
    have hpow1 : 2 ^ 62 = 2 ^ e * 2 ^ (62 - e) := by
      rw [← Nat.pow_add, show e + (62 - e) = 62 by omega]
    have hpow2 : 2 ^ 63 = 2 ^ (e + 1) * 2 ^ (62 - e) := by
      rw [← Nat.pow_add, show e + 1 + (62 - e) = 63 by omega]
    have hp : 0 < 2 ^ (62 - e) := by positivity
    rw [hpow1, hpow2]
    exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_lt_mul_of_pos_right hhi hp⟩

private theorem two_pow_pos (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n :=
  pow_pos (by norm_num : (0 : ℝ) < 2) n

private theorem two_pow_nonneg (n : Nat) : (0 : ℝ) ≤ (2 : ℝ) ^ n :=
  (two_pow_pos n).le

private theorem binSqStep_invariants {m frac : Nat} (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63) :
    let p := binSqStep m frac
    2 ^ 62 ≤ p.1 ∧ p.1 < 2 ^ 63 ∧
    (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)) ≤
      ((2 : ℝ) ^ frac * ((m : ℝ) / ((2 ^ 62 : Nat) : ℝ))) ^ 2 ∧
    ((2 : ℝ) ^ frac * ((m : ℝ) / ((2 ^ 62 : Nat) : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)) * (1 + 1 / ((2 ^ 62 : Nat) : ℝ)) := by
  dsimp only [binSqStep]
  set m2 := m * m / 2 ^ 62
  set P62 : ℝ := ((2 ^ 62 : Nat) : ℝ)
  have hP62_pos : (0 : ℝ) < P62 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hm2_lo : 2 ^ 62 ≤ m2 := by
    have hmul : 2 ^ 62 * 2 ^ 62 ≤ m * m := Nat.mul_le_mul hlo hlo
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hmul
  have hm2_hi : m2 < 2 ^ 64 := by
    have hmul : m * m < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hhi hhi
    have h63 : 2 ^ 63 * 2 ^ 63 = 2 ^ 64 * 2 ^ 62 := by decide
    exact Nat.div_lt_of_lt_mul (h63 ▸ hmul)
  have hdiv_le : (m2 : ℝ) * P62 ≤ (m : ℝ) * (m : ℝ) := by
    dsimp only [P62]
    have : m2 * 2 ^ 62 ≤ m * m := Nat.div_mul_le_self (m * m) (2 ^ 62)
    exact_mod_cast this
  have hdiv_gt : (m : ℝ) * (m : ℝ) ≤ ((m2 + 1 : Nat) : ℝ) * P62 := by
    dsimp only [P62]
    have : m * m < (m2 + 1) * 2 ^ 62 := by
      have hdm := Nat.div_add_mod (m * m) (2 ^ 62)
      have hmod := Nat.mod_lt (m * m) (Nat.pow_pos (n := 62) (by decide : 0 < 2))
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact_mod_cast this.le
  by_cases hge : 2 ^ 63 ≤ m2
  · simp only [hge, ↓reduceIte]
    have hp_lo : 2 ^ 62 ≤ m2 / 2 := by omega
    have hp_hi : m2 / 2 < 2 ^ 63 := by omega
    have h2p_le : (2 : ℝ) * ((m2 / 2 : Nat) : ℝ) ≤ (m2 : ℝ) := by
      have : 2 * (m2 / 2) ≤ m2 := by omega
      exact_mod_cast this
    have h2p_ge : ((m2 + 1 : Nat) : ℝ) ≤ (2 : ℝ) * (((m2 / 2 : Nat) + 1 : Nat) : ℝ) := by
      have : m2 + 1 ≤ 2 * (m2 / 2 + 1) := by omega
      exact_mod_cast this
    have hp_pos : P62 ≤ ((m2 / 2 : Nat) : ℝ) := by dsimp only [P62]; exact_mod_cast hp_lo
    have hplus1 : (((m2 / 2 : Nat) + 1 : Nat) : ℝ) ≤
        ((m2 / 2 : Nat) : ℝ) * (1 + 1 / P62) := by
      push_cast
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add le_rfl ((one_le_div hP62_pos).mpr hp_pos)
    refine ⟨hp_lo, hp_hi, ?_, ?_⟩
    · rw [pow_add, pow_one, mul_pow, ← pow_mul, mul_comm frac 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      rw [div_pow, le_div_iff₀ (pow_pos hP62_pos 2)]
      calc (2 : ℝ) * (((m2 / 2 : Nat) : ℝ) / P62) * P62 ^ 2
          = ((2 : ℝ) * ((m2 / 2 : Nat) : ℝ)) * P62 := by field_simp [hP62_pos.ne']
        _ ≤ (m2 : ℝ) * P62 := mul_le_mul_of_nonneg_right h2p_le hP62_pos.le
        _ ≤ (m : ℝ) ^ 2 := by rw [sq]; exact hdiv_le
    · rw [pow_add, pow_one, mul_pow, ← pow_mul, mul_comm frac 2, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      rw [div_pow, div_le_iff₀ (pow_pos hP62_pos 2)]
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq _
        _ ≤ ((m2 + 1 : Nat) : ℝ) * P62 := hdiv_gt
        _ ≤ ((2 : ℝ) * (((m2 / 2 : Nat) + 1 : Nat) : ℝ)) * P62 :=
              mul_le_mul_of_nonneg_right h2p_ge hP62_pos.le
        _ ≤ ((2 : ℝ) * (((m2 / 2 : Nat) : ℝ) * (1 + 1 / P62))) * P62 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplus1 (by norm_num)) hP62_pos.le
        _ = (2 : ℝ) * (((m2 / 2 : Nat) : ℝ) / P62 * (1 + 1 / P62)) * P62 ^ 2 := by
              field_simp [hP62_pos.ne']
  · simp only [hge, ↓reduceIte]
    have hp_hi : m2 < 2 ^ 63 := by omega
    have hp_pos : P62 ≤ (m2 : ℝ) := by dsimp only [P62]; exact_mod_cast hm2_lo
    have hplus1 : ((m2 + 1 : Nat) : ℝ) ≤ (m2 : ℝ) * (1 + 1 / P62) := by
      push_cast
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add le_rfl ((one_le_div hP62_pos).mpr hp_pos)
    refine ⟨hm2_lo, hp_hi, ?_, ?_⟩
    · rw [mul_pow, ← pow_mul, mul_comm frac 2]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      rw [div_pow, le_div_iff₀ (pow_pos hP62_pos 2)]
      calc ((m2 : ℝ) / P62) * P62 ^ 2
          = (m2 : ℝ) * P62 := by field_simp [hP62_pos.ne']
        _ ≤ (m : ℝ) ^ 2 := by rw [sq]; exact hdiv_le
    · rw [mul_pow, ← pow_mul, mul_comm frac 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      rw [div_pow, div_le_iff₀ (pow_pos hP62_pos 2)]
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq _
        _ ≤ ((m2 + 1 : Nat) : ℝ) * P62 := hdiv_gt
        _ ≤ ((m2 : ℝ) * (1 + 1 / P62)) * P62 :=
              mul_le_mul_of_nonneg_right hplus1 hP62_pos.le
        _ = ((m2 : ℝ) / P62 * (1 + 1 / P62)) * P62 ^ 2 := by field_simp [hP62_pos.ne']

private theorem binSqIter_bounds (n : Nat) :
    ∀ m frac : Nat, 2 ^ 62 ≤ m → m < 2 ^ 63 →
      let p := binSqIter n m frac
      2 ^ 62 ≤ p.1 ∧ p.1 < 2 ^ 63 ∧
      p.2 < (frac + 1) * 2 ^ n ∧
      (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)) ≤
        ((2 : ℝ) ^ frac * ((m : ℝ) / ((2 ^ 62 : Nat) : ℝ))) ^ (2 ^ n) ∧
      ((2 : ℝ) ^ frac * ((m : ℝ) / ((2 ^ 62 : Nat) : ℝ))) ^ (2 ^ n) ≤
        (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)) *
          (1 + 1 / ((2 ^ 62 : Nat) : ℝ)) ^ (2 ^ n - 1) := by
  induction n with
  | zero =>
    intro m frac hlo hhi
    simp only [binSqIter, pow_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨hlo, hhi, by omega, le_rfl, le_rfl⟩
  | succ k ih =>
    intro m frac hlo hhi
    dsimp only [binSqIter]
    obtain ⟨h1lo, h1hi, h1le, h1ge⟩ := binSqStep_invariants (m := m) (frac := frac) hlo hhi
    generalize hp1 : binSqStep m frac = p1 at h1lo h1hi h1le h1ge ⊢
    obtain ⟨h2lo, h2hi, h2frac, h2le, h2ge⟩ := ih p1.1 p1.2 h1lo h1hi
    have hp1_frac : p1.2 ≤ 2 * frac + 1 := by
      rw [← hp1]; dsimp only [binSqStep]; split_ifs <;> omega
    have hfrac_lt : (binSqIter k p1.1 p1.2).2 < (frac + 1) * 2 ^ (k + 1) := by
      calc (binSqIter k p1.1 p1.2).2 < (p1.2 + 1) * 2 ^ k := h2frac
        _ ≤ (2 * frac + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = (frac + 1) * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hP62_nn : (0 : ℝ) ≤ ((2 ^ 62 : Nat) : ℝ) := Nat.cast_nonneg _
    have hE_nn : (0 : ℝ) ≤ (1 : ℝ) + 1 / ((2 ^ 62 : Nat) : ℝ) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one hP62_nn)
    refine ⟨h2lo, h2hi, hfrac_lt, ?_, ?_⟩
    · rw [hpow_succ, pow_mul]
      have h1nn : (0 : ℝ) ≤ (2 : ℝ) ^ p1.2 * ((p1.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)) :=
        mul_nonneg (two_pow_nonneg _) (div_nonneg (Nat.cast_nonneg _) hP62_nn)
      exact h2le.trans (pow_le_pow_left₀ h1nn h1le _)
    · rw [hpow_succ, pow_mul]
      have h0nn : (0 : ℝ) ≤ ((2 : ℝ) ^ frac * ((m : ℝ) / ((2 ^ 62 : Nat) : ℝ))) ^ 2 := sq_nonneg _
      have h1pow := pow_le_pow_left₀ h0nn h1ge (2 ^ k)
      rw [mul_pow ((2 : ℝ) ^ p1.2 * ((p1.1 : ℝ) / ((2 ^ 62 : Nat) : ℝ)))] at h1pow
      have hmul2 := mul_le_mul_of_nonneg_right h2ge (pow_nonneg hE_nn (2 ^ k))
      have hstep := le_trans h1pow hmul2
      refine hstep.trans_eq ?_
      rw [mul_assoc, ← pow_add]
      congr 2
      have hposk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

private theorem one_add_inv2p62_sq_le :
    (1 + 1 / ((2 ^ 62 : Nat) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ 60)) := by
  set P62 : ℝ := ((2 ^ 62 : Nat) : ℝ)
  have hP62_pos : (0 : ℝ) < P62 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hP60_nat : ((2 ^ 60 : Nat) : ℝ) = (2 : ℝ) ^ (60 : Nat) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  set P60 : ℝ := ((2 ^ 60 : Nat) : ℝ)
  have hP60_pos : (0 : ℝ) < P60 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hP62_eq : P62 = 4 * P60 := by
    dsimp only [P62, P60]
    have hnat : 2 ^ 62 = 4 * 2 ^ 60 := by decide
    exact_mod_cast hnat
  have h1 : (1 : ℝ) + 1 / P62 ≤ Real.exp (1 / P62) := by
    have := Real.add_one_le_exp (1 / P62); linarith
  have hsq : ((1 : ℝ) + 1 / P62) ^ 2 ≤ Real.exp (2 * (1 / P62)) := by
    have hnn : (0 : ℝ) ≤ (1 : ℝ) + 1 / P62 :=
      add_nonneg zero_le_one (div_nonneg zero_le_one hP62_pos.le)
    calc ((1 : ℝ) + 1 / P62) ^ 2
        ≤ (Real.exp (1 / P62)) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = Real.exp (2 * (1 / P62)) := by rw [← Real.exp_nat_mul]; norm_num
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hinv : (1 : ℝ) / 2 ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ := by
      rw [← Real.exp_neg]
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    have hlt : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hpos := Real.exp_pos ((1 : ℝ) / 2)
      have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hlt
  have hexp_le : 2 * (1 / P62) ≤ (1 / P60) * Real.log 2 := by
    have hlhs : 2 * (1 / P62) = (1 / P60) * ((1 : ℝ) / 2) := by
      rw [hP62_eq]; field_simp [hP60_pos.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hlog2 (div_nonneg zero_le_one hP60_pos.le)
  rw [← hP60_nat]
  calc ((1 : ℝ) + 1 / P62) ^ 2
      ≤ Real.exp (2 * (1 / P62)) := hsq
    _ ≤ Real.exp ((1 / P60) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (1 / P60) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private theorem intLog2BinSqSpec_bounds_gen (F : Nat) {x : Nat} (hx : 0 < x) :
    let e := Nat.log 2 x
    let m := normMant63 x e
    let res := e * 2 ^ F + (binSqIter F m 0).2
    (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ F)) ≤ (x : ℝ) ∧
    (x : ℝ) ≤ (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ F) + 1 / ((2 : ℝ) ^ F) + 1 / ((2 : ℝ) ^ 60)) := by
  intro e m res
  set P62 : ℝ := ((2 ^ 62 : Nat) : ℝ)
  have hP62_pos : (0 : ℝ) < P62 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hPF_pos : (0 : ℝ) < (2 : ℝ) ^ F := two_pow_pos F
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := two_pow_pos e
  set PF : ℝ := (2 : ℝ) ^ F
  have hE_ge1 : (1 : ℝ) ≤ 1 + 1 / P62 := le_add_of_nonneg_right (div_nonneg zero_le_one hP62_pos.le)
  have hE_nn : (0 : ℝ) ≤ 1 + 1 / P62 := zero_le_one.trans hE_ge1
  obtain ⟨hmlo, hmhi⟩ := normMant63_bounds hx
  obtain ⟨hplo, hphi, _, hle, hge⟩ := binSqIter_bounds F m 0 hmlo hmhi
  set p := binSqIter F m 0
  have hres_eq : res = e * 2 ^ F + p.2 := rfl
  have hm_le_x : (m : ℝ) / P62 ≤ (x : ℝ) / ((2 : ℝ) ^ e) := by
    unfold m normMant63
    by_cases he : 62 ≤ e
    · simp only [he, ↓reduceIte]
      have hdiv : (x / 2 ^ (e - 62) : Nat) * 2 ^ (e - 62) ≤ x := Nat.div_mul_le_self x _
      have hdivR : ((x / 2 ^ (e - 62) : Nat) : ℝ) * ((2 : ℝ) ^ (e - 62)) ≤ (x : ℝ) := by exact_mod_cast hdiv
      have hpow : (2 : ℝ) ^ e = P62 * ((2 : ℝ) ^ (e - 62)) := by
        dsimp only [P62]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show 62 + (e - 62) = e by omega]
      rw [hpow, div_le_div_iff₀ hP62_pos (mul_pos hP62_pos (two_pow_pos _))]
      calc ((x / 2 ^ (e - 62) : Nat) : ℝ) * (P62 * (2 : ℝ) ^ (e - 62))
          = (((x / 2 ^ (e - 62) : Nat) : ℝ) * (2 : ℝ) ^ (e - 62)) * P62 := by ring
        _ ≤ (x : ℝ) * P62 := mul_le_mul_of_nonneg_right hdivR hP62_pos.le
    · simp only [he, ↓reduceIte]
      have hpow : P62 = (2 : ℝ) ^ e * (2 : ℝ) ^ (62 - e) := by
        dsimp only [P62]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show e + (62 - e) = 62 by omega]
      push_cast
      rw [hpow, div_le_div_iff₀ (mul_pos h2e_pos (two_pow_pos _)) h2e_pos]
      exact le_of_eq (by ring)
  have hx_le_m : (x : ℝ) / ((2 : ℝ) ^ e) ≤ ((m : ℝ) / P62) * (1 + 1 / P62) := by
    have hm_pos : P62 ≤ (m : ℝ) := by dsimp only [P62]; exact_mod_cast hmlo
    unfold m normMant63 at hm_pos ⊢
    by_cases he : 62 ≤ e
    · simp only [he, ↓reduceIte] at hm_pos ⊢
      have hlt : x ≤ (x / 2 ^ (e - 62) + 1) * 2 ^ (e - 62) := by
        have hdm := Nat.div_add_mod x (2 ^ (e - 62))
        have hmod := Nat.mod_lt x (Nat.pow_pos (n := e - 62) (by decide : 0 < 2))
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ (e - 62))]; omega
      have hltR : (x : ℝ) ≤ (((x / 2 ^ (e - 62) : Nat) : ℝ) + 1) * ((2 : ℝ) ^ (e - 62)) := by
        exact_mod_cast hlt
      have hpow : (2 : ℝ) ^ e = P62 * ((2 : ℝ) ^ (e - 62)) := by
        dsimp only [P62]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show 62 + (e - 62) = e by omega]
      have h2 : (((x / 2 ^ (e - 62) : Nat) : ℝ) + 1) ≤
          ((x / 2 ^ (e - 62) : Nat) : ℝ) * (1 + 1 / P62) := by
        rw [mul_add, mul_one, mul_one_div]
        exact add_le_add le_rfl ((one_le_div hP62_pos).mpr hm_pos)
      have h3 : (x : ℝ) ≤ ((x / 2 ^ (e - 62) : Nat) : ℝ) * (1 + 1 / P62) * ((2 : ℝ) ^ (e - 62)) :=
        hltR.trans (mul_le_mul_of_nonneg_right h2 (two_pow_nonneg _))
      rw [hpow, div_le_iff₀ (mul_pos hP62_pos (two_pow_pos _))]
      calc (x : ℝ) ≤ ((x / 2 ^ (e - 62) : Nat) : ℝ) * (1 + 1 / P62) * ((2 : ℝ) ^ (e - 62)) := h3
        _ = ((x / 2 ^ (e - 62) : Nat) : ℝ) / P62 * (1 + 1 / P62) * (P62 * ((2 : ℝ) ^ (e - 62))) := by
              field_simp [hP62_pos.ne']
    · simp only [he, ↓reduceIte]
      have hpow : P62 = (2 : ℝ) ^ e * (2 : ℝ) ^ (62 - e) := by
        dsimp only [P62]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show e + (62 - e) = 62 by omega]
      have heq : (x : ℝ) / ((2 : ℝ) ^ e) = ((x * 2 ^ (62 - e) : Nat) : ℝ) / P62 := by
        push_cast; rw [hpow, div_eq_div_iff h2e_pos.ne' (mul_pos h2e_pos (two_pow_pos _)).ne']; ring
      rw [heq]
      exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hP62_pos.le) hE_ge1
  have hp1_ge1 : (1 : ℝ) ≤ (p.1 : ℝ) / P62 := (one_le_div hP62_pos).mpr (by dsimp only [P62]; exact_mod_cast hplo)
  have hp1_lt2 : (p.1 : ℝ) / P62 ≤ 2 := by
    rw [div_le_iff₀ hP62_pos]
    dsimp only [P62]
    have : p.1 ≤ 2 * 2 ^ 62 := by omega
    exact_mod_cast this
  have hxdiv_nn : (0 : ℝ) ≤ (x : ℝ) / ((2 : ℝ) ^ e) := div_nonneg (Nat.cast_nonneg _) h2e_pos.le
  have hmdiv_nn : (0 : ℝ) ≤ (m : ℝ) / P62 := div_nonneg (Nat.cast_nonneg _) hP62_pos.le
  constructor
  · have hpow_le : (2 : ℝ) ^ p.2 ≤ ((x : ℝ) / ((2 : ℝ) ^ e)) ^ (2 ^ F) := by
      have h1 : (2 : ℝ) ^ p.2 ≤ (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / P62) :=
        le_mul_of_one_le_right (pow_nonneg (by norm_num) _) hp1_ge1
      have hle0 : (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / P62) ≤ ((m : ℝ) / P62) ^ (2 ^ F) := by
        simpa only [pow_zero, one_mul] using hle
      exact h1.trans (hle0.trans (pow_le_pow_left₀ hmdiv_nn hm_le_x (2 ^ F)))
    have hrpow : (2 : ℝ) ^ ((p.2 : ℝ) / PF) ≤ (x : ℝ) / ((2 : ℝ) ^ e) := by
      have h := Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hpow_le (inv_nonneg.mpr hPF_pos.le)
      rw [← Real.rpow_natCast (2 : ℝ) p.2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((x : ℝ) / ((2 : ℝ) ^ e)) (2 ^ F), ← Real.rpow_mul hxdiv_nn] at h
      have hinv : ((2 ^ F : Nat) : ℝ) * PF⁻¹ = 1 := by
        dsimp only [PF]; push_cast; exact mul_inv_cancel₀ hPF_pos.ne'
      rw [hinv, Real.rpow_one, ← div_eq_mul_inv] at h
      exact h
    have hsplit : (res : ℝ) / PF = (e : ℝ) + (p.2 : ℝ) / PF := by
      rw [hres_eq]; dsimp only [PF]; push_cast; field_simp [hPF_pos.ne']
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
    exact (le_div_iff₀ h2e_pos).mp hrpow
  · have hpow_ge : ((x : ℝ) / ((2 : ℝ) ^ e)) ^ (2 ^ F) ≤
        (2 : ℝ) ^ (p.2 + 1) * ((1 + 1 / P62) ^ 2) ^ (2 ^ F) := by
      have hxpow := pow_le_pow_left₀ hxdiv_nn hx_le_m (2 ^ F)
      rw [mul_pow] at hxpow
      have hge0 : ((m : ℝ) / P62) ^ (2 ^ F) ≤
          (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / P62) * (1 + 1 / P62) ^ (2 ^ F - 1) := by
        simpa only [pow_zero, one_mul] using hge
      have hstep1 : ((m : ℝ) / P62) ^ (2 ^ F) ≤
          (2 : ℝ) ^ (p.2 + 1) * (1 + 1 / P62) ^ (2 ^ F) := by
        have h1 : (2 : ℝ) ^ p.2 * ((p.1 : ℝ) / P62) ≤ (2 : ℝ) ^ (p.2 + 1) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left hp1_lt2 (pow_nonneg (by norm_num) _)
        have h2 : (1 + 1 / P62) ^ (2 ^ F - 1) ≤ (1 + 1 / P62) ^ (2 ^ F) :=
          pow_le_pow_right₀ hE_ge1 (Nat.sub_le _ _)
        exact hge0.trans (mul_le_mul h1 h2 (pow_nonneg hE_nn _) (pow_nonneg (by norm_num) _))
      calc ((x : ℝ) / ((2 : ℝ) ^ e)) ^ (2 ^ F)
          ≤ ((m : ℝ) / P62) ^ (2 ^ F) * (1 + 1 / P62) ^ (2 ^ F) := hxpow
        _ ≤ ((2 : ℝ) ^ (p.2 + 1) * (1 + 1 / P62) ^ (2 ^ F)) * (1 + 1 / P62) ^ (2 ^ F) :=
            mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hE_nn _)
        _ = (2 : ℝ) ^ (p.2 + 1) * ((1 + 1 / P62) ^ 2) ^ (2 ^ F) := by
            rw [mul_assoc, ← pow_add, ← pow_mul, show 2 ^ F + 2 ^ F = 2 * 2 ^ F by omega]
    have hrpow : (x : ℝ) / ((2 : ℝ) ^ e) ≤
        (2 : ℝ) ^ (((p.2 : ℝ) + 1) / PF) * (1 + 1 / P62) ^ 2 := by
      have h := Real.rpow_le_rpow (pow_nonneg hxdiv_nn _) hpow_ge (inv_nonneg.mpr hPF_pos.le)
      rw [Real.mul_rpow (pow_nonneg (by norm_num) _) (pow_nonneg (sq_nonneg _) _),
          ← Real.rpow_natCast ((x : ℝ) / ((2 : ℝ) ^ e)) (2 ^ F), ← Real.rpow_mul hxdiv_nn,
          ← Real.rpow_natCast (2 : ℝ) (p.2 + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((1 + 1 / P62) ^ 2) (2 ^ F), ← Real.rpow_mul (sq_nonneg _)] at h
      have hinv : ((2 ^ F : Nat) : ℝ) * PF⁻¹ = 1 := by
        dsimp only [PF]; push_cast; exact mul_inv_cancel₀ hPF_pos.ne'
      rw [hinv, Real.rpow_one, Real.rpow_one, ← div_eq_mul_inv] at h
      push_cast at h
      exact h
    have hsplit : (res : ℝ) / PF + 1 / PF + 1 / ((2 : ℝ) ^ 60) =
        (e : ℝ) + (((p.2 : ℝ) + 1) / PF + 1 / ((2 : ℝ) ^ 60)) := by
      rw [hres_eq]; dsimp only [PF]; push_cast; field_simp [hPF_pos.ne']; ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hmul := hrpow.trans (mul_le_mul_of_nonneg_left one_add_inv2p62_sq_le
      (Real.rpow_nonneg (by norm_num) _))
    rw [mul_comm ((2 : ℝ) ^ e)]
    exact (div_le_iff₀ h2e_pos).mp hmul

/-- **Unconditional Exact Analytic Error Bound for `intLog2BinSqSpec`:**
For every positive integer `x ≥ 1`, with `res = intLog2BinSqSpec x`:
`2^(res / 2^24) ≤ x ≤ 2^(res / 2^24 + 2^(-24) + 2^(-60))`. -/
theorem intLog2BinSqSpec_bounds {x : Nat} (hx : 0 < x) :
    let res := intLog2BinSqSpec x
    (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ 24)) ≤ (x : ℝ) ∧
    (x : ℝ) ≤ (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ 24) + 1 / ((2 : ℝ) ^ 24) + 1 / ((2 : ℝ) ^ 60)) :=
  intLog2BinSqSpec_bounds_gen 24 hx

theorem intLog2BinSqSpec_lt {x : Nat} (hx : 0 < x) :
    intLog2BinSqSpec x < (Nat.log 2 x + 1) * 2 ^ 24 := by
  unfold intLog2BinSqSpec
  dsimp only
  obtain ⟨hlo, hhi⟩ := normMant63_bounds hx
  have h2 := (binSqIter_bounds 24 (normMant63 x (Nat.log 2 x)) 0 hlo hhi).2.2.1
  rw [Nat.zero_add, Nat.one_mul] at h2
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- =====================================================================
-- Section 2: Relocatable RV64IM `intLog2BinSqCode` (52 Instructions)
-- =====================================================================

/-- Sub-block 1 (8 instrs): find highest nonzero limb `x12 = top_i` and `x13 = rdW ptr top_i`.
Inputs: `x10 = ptr`, `x11 = L` (`getU ptr L > 0`). Falls through to `base + 8`. -/
def log2ScanLimbCode : List Instruction :=
  [ .base (.ADDI .x12 .x11 (0 : BitVec 12))          -- 0: top_i = L
  , .base (.BEQ  .x12 .x0  (relBranchOff 1 8))       -- 1: if top_i == 0 goto 8
  , .base (.ADDI .x12 .x12 (BitVec.ofInt 12 (-1)))   -- 2: top_i--
  , .base (.SLLI .x5  .x12 (3 : BitVec 6))           -- 3: off = 8 * top_i
  , .base (.ADD  .x5  .x10 .x5)                      -- 4: addr = ptr + off
  , .base (.LD   .x13 .x5  (0 : BitVec 12))          -- 5: w_hi = mem[addr]
  , .base (.BNE  .x13 .x0  (relBranchOff 6 8))       -- 6: if w_hi != 0 goto 8
  , .base (.JAL  .x0  (relJalOff 7 1))               -- 7: goto 1
  ]

/-- Sub-block 2 (7 instrs): find `x14 = Nat.log 2 x13.toNat` (`x13 ≠ 0`).
Falls through to `base + 7`. -/
def log2FindMsbCode : List Instruction :=
  [ .base (.ADDI .x14 .x0  (0 : BitVec 12))          -- 0: b = 0
  , .base (.ADDI .x5  .x13 (0 : BitVec 12))          -- 1: t = w_hi
  , .base (.SRLI .x6  .x5  (1 : BitVec 6))           -- 2: next = t >>> 1
  , .base (.BEQ  .x6  .x0  (relBranchOff 3 7))       -- 3: if next == 0 goto 7
  , .base (.ADDI .x5  .x6  (0 : BitVec 12))          -- 4: t = next
  , .base (.ADDI .x14 .x14 (1 : BitVec 12))          -- 5: b++
  , .base (.JAL  .x0  (relJalOff 6 2))               -- 6: goto 2
  ]

/-- Sub-block 3 (20 instrs): compute `x16 = e = 64 * top_i + b` and normalized 63-bit mantissa
`x15 = normMant63 (getU ptr L) e ∈ [2^62, 2^63)`. Falls through to `base + 20`. -/
def log2NormMantCode : List Instruction :=
  [ .base (.SLLI .x16 .x12 (6 : BitVec 6))           -- 0:  64 * top_i
  , .base (.ADD  .x16 .x16 .x14)                     -- 1:  e = 64 * top_i + b
  , .base (.ADDI .x5  .x0  (62 : BitVec 12))         -- 2:  const 62
  , .base (.BLTU .x14 .x5  (relBranchOff 3 9))       -- 3:  if b < 62 goto 9
  , .base (.BEQ  .x14 .x5  (relBranchOff 4 7))       -- 4:  if b == 62 goto 7
  , .base (.SRLI .x15 .x13 (1 : BitVec 6))           -- 5:  b == 63: m = w_hi >>> 1
  , .base (.JAL  .x0  (relJalOff 6 20))              -- 6:  goto 20
  , .base (.ADDI .x15 .x13 (0 : BitVec 12))          -- 7:  b == 62: m = w_hi
  , .base (.JAL  .x0  (relJalOff 8 20))              -- 8:  goto 20
  , .base (.SUB  .x6  .x5  .x14)                     -- 9:  shift = 62 - b ∈ [1, 62]
  , .base (.SLL  .x15 .x13 .x6)                      -- 10: m = w_hi << shift
  , .base (.BEQ  .x12 .x0  (relBranchOff 11 20))     -- 11: if top_i == 0 goto 20
  , .base (.ADDI .x7  .x12 (BitVec.ofInt 12 (-1)))   -- 12: top_i - 1
  , .base (.SLLI .x7  .x7  (3 : BitVec 6))           -- 13: 8 * (top_i - 1)
  , .base (.ADD  .x7  .x10 .x7)                      -- 14: ptr + 8 * (top_i - 1)
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 15: w_lo = mem[top_i - 1]
  , .base (.ADDI .x29 .x0  (64 : BitVec 12))         -- 16: const 64
  , .base (.SUB  .x29 .x29 .x6)                      -- 17: rsh = 64 - shift = b + 2
  , .base (.SRL  .x28 .x28 .x29)                     -- 18: w_lo >>> rsh
  , .base (.ADD  .x15 .x15 .x28)                     -- 19: m += w_lo >>> rsh
  ]

/-- Sub-block 4 (17 instrs): 24-iteration binary squaring on `x15 = m`, packs `(e << 24) + frac`
into `x10`, and returns via `JALR x0, x1, 0`. -/
def log2BinSqLoopCode : List Instruction :=
  [ .base (.ADDI .x17 .x0  (0 : BitVec 12))          -- 0:  frac = 0
  , .base (.ADDI .x5  .x0  (24 : BitVec 12))         -- 1:  rem = 24
  , .base (.BEQ  .x5  .x0  (relBranchOff 2 14))      -- 2:  if rem == 0 goto 14
  , .base (.MUL  .x6  .x15 .x15)                     -- 3:  lo = (m * m) mod 2^64
  , .base (.MULHU .x7 .x15 .x15)                     -- 4:  hi = (m * m) / 2^64
  , .base (.SLLI .x7  .x7  (2 : BitVec 6))           -- 5:  hi << 2
  , .base (.SRLI .x6  .x6  (62 : BitVec 6))          -- 6:  lo >>> 62
  , .base (.ADD  .x15 .x7  .x6)                      -- 7:  m2 = (m * m) >> 62
  , .base (.SLLI .x17 .x17 (1 : BitVec 6))           -- 8:  frac <<= 1
  , .base (.BGE  .x15 .x0  (relBranchOff 9 12))      -- 9:  if m2 < 2^63 (m2 >=s 0) goto 12
  , .base (.ADDI .x17 .x17 (1 : BitVec 12))          -- 10: frac++
  , .base (.SRLI .x15 .x15 (1 : BitVec 6))           -- 11: m = m2 >>> 1
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 12: rem--
  , .base (.JAL  .x0  (relJalOff 13 2))              -- 13: goto 2
  , .base (.SLLI .x10 .x16 (24 : BitVec 6))          -- 14: e << 24
  , .base (.ADD  .x10 .x10 .x17)                     -- 15: res = (e << 24) + frac
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 16: ret
  ]

/-- Full relocatable 24-bit table-free binary-squaring `log2` subroutine (52 instructions).
Args: `x10 = ptr`, `x11 = L` (`0 < L < 2^32`, `getU s ptr L > 0`).
Returns `BitVec.ofNat 64 (intLog2BinSqSpec (getU s ptr L))` in `x10`. -/
def intLog2BinSqCode : List Instruction :=
  log2ScanLimbCode ++ log2FindMsbCode ++ log2NormMantCode ++ log2BinSqLoopCode

theorem log2ScanLimbCode_encodable : log2ScanLimbCode.all isEncodable = true := by decide
theorem log2FindMsbCode_encodable : log2FindMsbCode.all isEncodable = true := by decide
theorem log2NormMantCode_encodable : log2NormMantCode.all isEncodable = true := by decide
theorem log2BinSqLoopCode_encodable : log2BinSqLoopCode.all isEncodable = true := by decide
theorem intLog2BinSqCode_encodable : intLog2BinSqCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 3: Sub-Block Verification (Each <= 15 Steps)
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem log2ScanLimb_spec {regions : MemoryRegions} {image : Image}
    {base ptr L : Nat} {s : State}
    (hslice : SliceAt image base log2ScanLimbCode)
    (hbuf : BufOk regions image ptr L false) (hL : L < 2 ^ 61)
    (hpos : 0 < getU s ptr L)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ (s' : State) (top_i : Nat),
      GuardedRunsLe regions image s s' (8 + 7 * L) (8 + 7 * L) ∧
      s'.pc = pcAt (base + 8) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 ptr ∧
      top_i < L ∧
      s'.getReg .x12 = BitVec.ofNat 64 top_i ∧
      s'.getReg .x13 = rdW s (ptr + 8 * top_i) ∧
      rdW s (ptr + 8 * top_i) ≠ 0#64 ∧
      getU s ptr L = getU s ptr (top_i + 1) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx12_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  let Inv : Nat → State → Prop := fun rem st =>
    rem ≤ L ∧
    st.pc = pcAt (base + 1) ∧ st.mem = s.mem ∧
    st.getReg .x12 = BitVec.ofNat 64 rem ∧
    st.getReg .x10 = BitVec.ofNat 64 ptr ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    getU s ptr L = getU s ptr rem
  let Post : State → Prop := fun st =>
    ∃ top_i, top_i < L ∧
      st.pc = pcAt (base + 8) ∧ st.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
      st.getReg .x10 = BitVec.ofNat 64 ptr ∧
      st.getReg .x12 = BitVec.ofNat 64 top_i ∧
      st.getReg .x13 = rdW s (ptr + 8 * top_i) ∧
      rdW s (ptr + 8 * top_i) ≠ 0#64 ∧
      getU s ptr L = getU s ptr (top_i + 1)
  have h0 : Inv L s1 :=
    ⟨le_rfl, hpc1, hm1, hx12_1.trans hx11, (hr1 .x10 (by decide)).trans hx10,
     fun r hr => hr1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
     rfl⟩
  have hzero : ∀ st, Inv 0 st →
      ∃ sf, GuardedRunsLe regions image st sf 0 0 ∧ True ∧ Post sf := fun _ h => by
    exfalso
    have heq := h.2.2.2.2.2.2
    rw [getU_zero] at heq; omega
  have hstep : ∀ k st, Inv (k + 1) st →
      (∃ sf, GuardedRunsLe regions image st sf 7 7 ∧ True ∧ Post sf) ∨
      (∃ st', GuardedRunsLe regions image st st' 7 7 ∧ True ∧ Inv k st') := by
    intro k st ⟨hkL, hpc_k, hm_k, hx12_k, hx10_k, hcs_k, hu_k⟩
    have hne0 : st.getReg .x12 ≠ st.getReg .x0 := by
      rw [hx12_k, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx12_2, hrt2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
    have hx12_val : t2.getReg .x12 = BitVec.ofNat 64 k := by
      rw [hx12_2, hrt1 .x12, hx12_k, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3) hpct3 (by decide)
    have haddr : t4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx5_4, hrt3 .x10 (by decide), hrt2 .x10 (by decide),
          hrt1 .x10, hx10_k, hx5_3, hx12_val, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t5, rt5, hpct5, hmt5, hx13_5, hrt5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4)
        hpct4 hbuf (by omega) haddr (by decide)
    have hm_t5 : t5.mem = s.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))))
    have hw_eq : t5.getReg .x13 = rdW s (ptr + 8 * k) := by
      rw [hx13_5]; unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1, hm_k]
    have hcs_t5 : ∀ r, IsCalleeSaved r → t5.getReg r = s.getReg r := fun r hr => by
      have hne : r ≠ .x12 ∧ r ≠ .x5 ∧ r ≠ .x13 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrt5 r hne.2.2).trans ((hrt4 r hne.2.1).trans ((hrt3 r hne.2.1).trans
        ((hrt2 r hne.1).trans ((hrt1 r).trans (hcs_k r hr)))))
    have hx10_t5 : t5.getReg .x10 = BitVec.ofNat 64 ptr :=
      (hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans
        ((hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10).trans hx10_k))))
    have hx12_t5 : t5.getReg .x12 = BitVec.ofNat 64 k :=
      (hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans
        ((hrt3 .x12 (by decide)).trans hx12_val))
    by_cases hw0 : rdW s (ptr + 8 * k) = 0#64
    · right
      have hbeq : t5.getReg .x13 = t5.getReg .x0 := by rw [hw_eq, hw0, getReg_x0]
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5) hpct5 hbeq
      obtain ⟨t7, rt7, hpct7, hmt7, hrt7⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct6) hpct6
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hu_next : getU s ptr L = getU s ptr k := by
        rw [hu_k, getU_succ, hw0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
      exact ⟨t7, GuardedRunsLe.of_exact ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7),
        trivial, by omega, hpct7, hmt7.trans (hmt6.trans hm_t5),
        (hrt7 .x12).trans ((hrt6 .x12).trans hx12_t5),
        (hrt7 .x10).trans ((hrt6 .x10).trans hx10_t5),
        fun r hr => (hrt7 r).trans ((hrt6 r).trans (hcs_t5 r hr)), hu_next⟩
    · left
      have hne_x0 : t5.getReg .x13 ≠ t5.getReg .x0 := by rw [hw_eq, getReg_x0]; exact hw0
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5) hpct5 hne_x0
          (pcAt_br base (by omega) (by decide) (by decide))
      have hrun := GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6)
      exact ⟨t6, hrun.mono (by omega) (by omega), trivial, k, by omega, hpct6, hmt6.trans hm_t5,
        fun r hr => (hrt6 r).trans (hcs_t5 r hr),
        (hrt6 .x10).trans hx10_t5, (hrt6 .x12).trans hx12_t5,
        (hrt6 .x13).trans hw_eq, hw0, hu_k⟩
  obtain ⟨sf, rf, _, top_i, htop_lt, hpcf, hmf, hcsf, hx10f, hx12f, hx13f, hwnz, huf⟩ :=
    GuardedRunsLe.loop_while (R := fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (stExit := 7) (cyExit := 7) (stStep := 7) (cyStep := 7)
      (fun st h => by obtain ⟨sf, r, _, hp⟩ := hzero st h; exact ⟨sf, r.mono (by omega) (by omega), trivial, hp⟩)
      hstep L s1 h0
  exact ⟨sf, top_i, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by omega),
    hpcf, hmf, hcsf, hx10f, htop_lt, hx12f, hx13f, hwnz, huf⟩

private theorem log2FindMsb_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {s : State} {w : BitVec 64}
    (hslice : SliceAt image base log2FindMsbCode)
    (hw : w ≠ 0#64)
    (hpc : s.pc = pcAt base)
    (hx13 : s.getReg .x13 = w) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 320 320 ∧
      s'.pc = pcAt (base + 7) ∧ s'.mem = s.mem ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (Nat.log 2 w.toNat) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx14_1
  have hw_pos : 0 < w.toNat := by
    by_contra h0; exact hw (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
  have hw_lt : w.toNat < 2 ^ 64 := w.isLt
  have hlog_le : Nat.log 2 w.toNat ≤ 63 := by
    by_contra hgt
    have h64 : 2 ^ 64 ≤ w.toNat := (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ Nat.log 2 w.toNat)).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  let B := Nat.log 2 w.toNat
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧ st.mem = s.mem ∧
    st.getReg .x14 = BitVec.ofNat 64 k ∧
    st.getReg .x5 = BitVec.ofNat 64 (w.toNat / 2 ^ k) ∧
    (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → st.getReg r = s.getReg r)
  have h0 : Inv 0 s2 := ⟨hpc2, hm2.trans hm1, (hr2 .x14 (by decide)).trans hx14_1,
    by rw [hx5_2, hr1 .x13 (by decide), hx13, Nat.pow_zero, Nat.div_one]
       exact BitVec.eq_of_toNat_eq (bv64_toNat_eq w.isLt).symm,
    fun r h5 _ h14 => (hr2 r h5).trans (hr1 r h14)⟩
  have hstep : ∀ k st, k < B → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 5 5 ∧ True ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hm_k, hx14_k, hx5_k, hreg_k⟩
    obtain ⟨t1, rt1, hpct1, hmt1, hx6_1, hrt1⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k (by decide)
    have hx6_val : t1.getReg .x6 = BitVec.ofNat 64 (w.toNat / 2 ^ (k + 1)) := by
      rw [hx6_1, hx5_k]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw_lt),
          bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw_lt),
          show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hdiv_pos : 0 < w.toNat / 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1) ≤ w.toNat :=
        (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ B)).trans
          (Nat.pow_log_le_self 2 (by omega))
      exact Nat.div_pos hpow (by positivity)
    have hne0 : t1.getReg .x6 ≠ t1.getReg .x0 := by
      rw [hx6_val, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw_lt),
          show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 hne0
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx14_4, hrt4⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
        hpct3 (by decide) ((hrt3 .x14 (by decide)).trans ((hrt2 .x14).trans ((hrt1 .x14 (by decide)).trans hx14_k)))
        (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t5, GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5),
      trivial, hpct5, hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k)))),
      (hrt5 .x14).trans hx14_4,
      (hrt5 .x5).trans ((hrt4 .x5 (by decide)).trans (hx5_3.trans ((hrt2 .x6).trans hx6_val))),
      fun r h5 h6 h14 => (hrt5 r).trans ((hrt4 r h14).trans ((hrt3 r h5).trans
        ((hrt2 r).trans ((hrt1 r h6).trans (hreg_k r h5 h6 h14)))))⟩
  obtain ⟨s3, rloop, _, hpc3, hm3, hx14_3, hx5_3, hreg3⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      B hstep h0
  obtain ⟨t1, rt1, hpct1, hmt1, hx6_1, hrt1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 (by decide)
  have hx6_zero : t1.getReg .x6 = t1.getReg .x0 := by
    rw [hx6_1, hx5_3, getReg_x0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw_lt),
        show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (0#64).toNat = 0 from rfl]
    exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) w.toNat)
  obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 hx6_zero
      (pcAt_br base (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (rt1.thenDo rt2))
  exact ⟨t2, hrun.mono (by omega) (by omega), hpct2, hmt2.trans (hmt1.trans hm3),
    fun r h5 h6 h14 => (hrt2 r).trans ((hrt1 r h6).trans (hreg3 r h5 h6 h14)),
    (hrt2 .x14).trans ((hrt1 .x14 (by decide)).trans hx14_3)⟩

private theorem nat_log2_getU_top {s : State} {ptr top_i : Nat}
    (hwnz : rdW s (ptr + 8 * top_i) ≠ 0#64) :
    Nat.log 2 (getU s ptr (top_i + 1)) =
      64 * top_i + Nat.log 2 (rdW s (ptr + 8 * top_i)).toNat := by
  set w := rdW s (ptr + 8 * top_i)
  set b := Nat.log 2 w.toNat
  have hw_pos : 0 < w.toNat := by
    by_contra h0; exact hwnz (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
  have hb_lo : 2 ^ b ≤ w.toNat := Nat.pow_log_le_self 2 (by omega)
  have hb_hi : w.toNat < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) w.toNat
  have hlow := getU_lt s ptr top_i
  have hval : getU s ptr (top_i + 1) = getU s ptr top_i + w.toNat * 2 ^ (64 * top_i) :=
    getU_succ s ptr top_i
  have hge : 2 ^ (64 * top_i + b) ≤ getU s ptr (top_i + 1) := by
    rw [hval, Nat.pow_add, Nat.mul_comm (2 ^ (64 * top_i)) (2 ^ b)]
    exact (Nat.mul_le_mul_right _ hb_lo).trans (Nat.le_add_left _ _)
  have hlt : getU s ptr (top_i + 1) < 2 ^ (64 * top_i + b + 1) := by
    rw [hval, show 64 * top_i + b + 1 = 64 * top_i + (b + 1) by omega, Nat.pow_add,
        Nat.mul_comm (2 ^ (64 * top_i)) (2 ^ (b + 1))]
    have h1 : w.toNat + 1 ≤ 2 ^ (b + 1) := by omega
    have h2 : (w.toNat + 1) * 2 ^ (64 * top_i) ≤ 2 ^ (b + 1) * 2 ^ (64 * top_i) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have hpos_u : getU s ptr (top_i + 1) ≠ 0 := by
    have : 0 < 2 ^ (64 * top_i + b) := Nat.pow_pos (by decide)
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, hpos_u⟩)).mpr ⟨hge, hlt⟩

private theorem normMant63_getU_eq {s : State} {ptr top_i : Nat}
    (hwnz : rdW s (ptr + 8 * top_i) ≠ 0#64) :
    let w := rdW s (ptr + 8 * top_i)
    let b := Nat.log 2 w.toNat
    let e := 64 * top_i + b
    normMant63 (getU s ptr (top_i + 1)) e =
      if b = 63 then w.toNat / 2
      else if b = 62 then w.toNat
      else if top_i = 0 then w.toNat * 2 ^ (62 - b)
      else w.toNat * 2 ^ (62 - b) + (rdW s (ptr + 8 * (top_i - 1))).toNat / 2 ^ (b + 2) := by
  intro w b e
  have hw_lt : w.toNat < 2 ^ 64 := w.isLt
  have hb_le : b ≤ 63 := by
    by_contra hgt
    have : 2 ^ 64 ≤ w.toNat :=
      (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ b)).trans
        (Nat.pow_log_le_self 2 (by by_contra h0; exact hwnz (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))))
    omega
  have hval : getU s ptr (top_i + 1) = getU s ptr top_i + w.toNat * 2 ^ (64 * top_i) :=
    getU_succ s ptr top_i
  have hlow := getU_lt s ptr top_i
  unfold normMant63
  by_cases h63 : b = 63
  · have he : 62 ≤ e := by omega
    simp only [he, h63, ↓reduceIte]
    have hexp : e - 62 = 64 * top_i + 1 := by omega
    rw [hexp, hval, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  · by_cases h62 : b = 62
    · have he : 62 ≤ e := by omega
      simp only [he, h62, show (62 : Nat) ≠ 63 by decide, ↓reduceIte]
      have hexp : e - 62 = 64 * top_i := by omega
      rw [hexp, hval, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hlow, Nat.zero_add]
    · by_cases ht0 : top_i = 0
      · subst ht0
        have he : ¬(62 ≤ e) := by omega
        simp only [he, h63, h62, ↓reduceIte]
        rw [hval, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        congr 2; omega
      · have he : 62 ≤ e := by omega
        simp only [he, h63, h62, ht0, ↓reduceIte]
        set p := top_i - 1
        have htp : top_i = p + 1 := by omega
        have hval2 : getU s ptr (top_i + 1) =
            getU s ptr p + (rdW s (ptr + 8 * p)).toNat * 2 ^ (64 * p) +
              w.toNat * 2 ^ (64 * top_i) := by
          rw [hval, htp, getU_succ]
        have hexp : e - 62 = 64 * p + (b + 2) := by omega
        have hlow_p := getU_lt s ptr p
        have hpow_hi : 2 ^ (64 * top_i) = 2 ^ (62 - b) * 2 ^ (64 * p + (b + 2)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hexp, hval2, hpow_hi, ← Nat.mul_assoc w.toNat (2 ^ (62 - b)),
            Nat.add_mul_div_right _ _ (by positivity), Nat.pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow_p, Nat.zero_add,
            Nat.add_comm]

private theorem log2NormMant_b62_63 {regions : MemoryRegions} {image : Image}
    {base ptr top_i b : Nat} {s : State} {w : BitVec 64}
    (hslice : SliceAt image base log2NormMantCode)
    (hb : b = 62 ∨ b = 63) (_htop : top_i < 2 ^ 32)
    (hpc : s.pc = pcAt (base + 3))
    (_hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (_hx12 : s.getReg .x12 = BitVec.ofNat 64 top_i)
    (hx13 : s.getReg .x13 = w)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 b)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 62) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 5 5 ∧
      s'.pc = pcAt (base + 20) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (if b = 63 then w.toNat / 2 else w.toNat) := by
  have hge62 : (s.getReg .x5).toNat ≤ (s.getReg .x14).toNat := by
    rw [hx5, hx14, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc) hpc hge62
  rcases hb with rfl | rfl
  · have heq : t1.getReg .x14 = t1.getReg .x5 := by rw [hrt1 .x14, hrt1 .x5, hx14, hx5]
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 heq
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t3, rt3, hpct3, hmt3, hx15_3, hrt3⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct3) hpct3
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t4, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).mono (by omega) (by omega),
      hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)),
      fun r hr => (hrt4 r).trans ((hrt3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hrt2 r).trans (hrt1 r))),
      (hrt4 .x16).trans ((hrt3 .x16 (by decide)).trans ((hrt2 .x16).trans ((hrt1 .x16).trans hx16))),
      ?_⟩
    simp only [show (62 : Nat) ≠ 63 by decide, ↓reduceIte]
    rw [hrt4 .x15, hx15_3, hrt2 .x13, hrt1 .x13, hx13]
    exact BitVec.eq_of_toNat_eq (bv64_toNat_eq w.isLt).symm
  · have hne : t1.getReg .x14 ≠ t1.getReg .x5 := by
      rw [hrt1 .x14, hrt1 .x5, hx14, hx5]; decide
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 hne
    obtain ⟨t3, rt3, hpct3, hmt3, hx15_3, hrt3⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3) hpct3
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t4, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).mono (by omega) (by omega),
      hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)),
      fun r hr => (hrt4 r).trans ((hrt3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hrt2 r).trans (hrt1 r))),
      (hrt4 .x16).trans ((hrt3 .x16 (by decide)).trans ((hrt2 .x16).trans ((hrt1 .x16).trans hx16))),
      ?_⟩
    simp only [↓reduceIte]
    rw [hrt4 .x15, hx15_3, hrt2 .x13, hrt1 .x13, hx13]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow,
        Nat.pow_one, bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)]

private theorem log2NormMant_blt62 {regions : MemoryRegions} {image : Image}
    {base ptr L top_i b : Nat} {s : State} {w : BitVec 64}
    (hslice : SliceAt image base log2NormMantCode)
    (hbuf : BufOk regions image ptr L false) (htop : top_i < L) (hL : L < 2 ^ 32)
    (hb : b < 62) (hw_lt : w.toNat < 2 ^ (b + 1))
    (hpc : s.pc = pcAt (base + 3))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 top_i)
    (hx13 : s.getReg .x13 = w)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 b)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 62) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 12 12 ∧
      s'.pc = pcAt (base + 20) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b) ∧
      s'.getReg .x15 = BitVec.ofNat 64
        (if top_i = 0 then w.toNat * 2 ^ (62 - b)
         else w.toNat * 2 ^ (62 - b) + (rdW s (ptr + 8 * (top_i - 1))).toNat / 2 ^ (b + 2)) := by
  have hlt62 : (s.getReg .x14).toNat < (s.getReg .x5).toNat := by
    rw [hx5, hx14, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; exact hb
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc) hpc hlt62
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct1) hpct1 (by decide)
  have hx6_val : t2.getReg .x6 = BitVec.ofNat 64 (62 - b) := by
    rw [hx6_2, hrt1 .x5, hrt1 .x14, hx5, hx14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    omega
  obtain ⟨t3, rt3, hpct3, hmt3, hx15_3, hrt3⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct2) hpct2 (by decide)
  have hpow63 : w.toNat * 2 ^ (62 - b) < 2 ^ 63 := by
    calc w.toNat * 2 ^ (62 - b) < 2 ^ (b + 1) * 2 ^ (62 - b) :=
          Nat.mul_lt_mul_of_pos_right hw_lt (by positivity)
      _ = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
  have hx15_val : t3.getReg .x15 = BitVec.ofNat 64 (w.toNat * 2 ^ (62 - b)) := by
    rw [hx15_3, hrt2 .x13 (by decide), hrt1 .x13, hx13, hx6_val]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega),
        show (62 - b) % 64 = 62 - b by omega, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  have hx12_t3 : t3.getReg .x12 = BitVec.ofNat 64 top_i :=
    (hrt3 .x12 (by decide)).trans ((hrt2 .x12 (by decide)).trans ((hrt1 .x12).trans hx12))
  have hx16_t3 : t3.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b) :=
    (hrt3 .x16 (by decide)).trans ((hrt2 .x16 (by decide)).trans ((hrt1 .x16).trans hx16))
  have hx10_t3 : t3.getReg .x10 = BitVec.ofNat 64 ptr :=
    (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10).trans hx10))
  have hcs_t3 : ∀ r, IsCalleeSaved r → t3.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x15 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt3 r hne.2).trans ((hrt2 r hne.1).trans (hrt1 r))
  have hm_t3 : t3.mem = s.mem := hmt3.trans (hmt2.trans hmt1)
  by_cases ht0 : top_i = 0
  · subst ht0
    have heq0 : t3.getReg .x12 = t3.getReg .x0 := by rw [hx12_t3, getReg_x0]
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct3) hpct3 heq0
        (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t4, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).mono (by omega) (by omega),
      hpct4, hmt4.trans hm_t3, fun r hr => (hrt4 r).trans (hcs_t3 r hr),
      (hrt4 .x16).trans hx16_t3, ?_⟩
    simp only [↓reduceIte]
    exact (hrt4 .x15).trans hx15_val
  · have hne0 : t3.getReg .x12 ≠ t3.getReg .x0 := by
      rw [hx12_t3, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct3) hpct3 hne0
    obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct4) hpct4 (by decide)
    have hx7_val : t5.getReg .x7 = BitVec.ofNat 64 (top_i - 1) := by
      rw [hx7_5, hrt4 .x12, hx12_t3, bv64_sub_one (by omega) (by omega)]
    obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx7_7, hrt7⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct6) hpct6 (by decide)
    have haddr : t7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * (top_i - 1)) := by
      rw [sext12_zero, BitVec.add_zero, hx7_7, hrt6 .x10 (by decide), hrt5 .x10 (by decide),
          hrt4 .x10, hx10_t3, hx7_6, hx7_val, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t8, rt8, hpct8, hmt8, hx28_8, hrt8⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct7)
        hpct7 hbuf (by omega) haddr (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hx29_9, hrt9⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct8) hpct8 (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hx29_10, hrt10⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct9) hpct9 (by decide)
    have hx29_val : t10.getReg .x29 = BitVec.ofNat 64 (b + 2) := by
      rw [hx29_10, hx29_9, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 from rfl,
          hrt9 .x6 (by decide), hrt8 .x6 (by decide),
          hrt7 .x6 (by decide), hrt6 .x6 (by decide), hrt5 .x6 (by decide), hrt4 .x6,
          hrt3 .x6 (by decide), hx6_val]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
      omega
    obtain ⟨t11, rt11, hpct11, hmt11, hx28_11, hrt11⟩ :=
      step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct10) hpct10 (by decide)
    have hx28_orig : t10.getReg .x28 = rdW s (ptr + 8 * (top_i - 1)) := by
      rw [hrt10 .x28 (by decide), hrt9 .x28 (by decide), hx28_8]
      unfold rdW MachineState.getMem; rw [hmt7, hmt6, hmt5, hmt4, hm_t3]
    have hx28_val : t11.getReg .x28 = BitVec.ofNat 64 ((rdW s (ptr + 8 * (top_i - 1))).toNat / 2 ^ (b + 2)) := by
      rw [hx28_11, hx28_orig, hx29_val]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.shiftRight_eq_div_pow,
          bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (rdW s _).isLt)]
    obtain ⟨t12, rt12, hpct12, hmt12, hx15_12, hrt12⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct11) hpct11 (by decide)
    have hx15_t11 : t11.getReg .x15 = BitVec.ofNat 64 (w.toNat * 2 ^ (62 - b)) :=
      (hrt11 .x15 (by decide)).trans ((hrt10 .x15 (by decide)).trans ((hrt9 .x15 (by decide)).trans
        ((hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans ((hrt6 .x15 (by decide)).trans
          ((hrt5 .x15 (by decide)).trans ((hrt4 .x15).trans hx15_val)))))))
    have hrun := GuardedRunsLe.of_exact
      (((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12)
    refine ⟨t12, hrun.mono (by omega) (by omega), hpct12,
      hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans hm_t3)))))))),
      fun r hr => by
        have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x15 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt12 r hne.2.2.2).trans ((hrt11 r hne.2.1).trans ((hrt10 r hne.2.2.1).trans
          ((hrt9 r hne.2.2.1).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans
            ((hrt6 r hne.1).trans ((hrt5 r hne.1).trans ((hrt4 r).trans (hcs_t3 r hr))))))))),
      (hrt12 .x16 (by decide)).trans ((hrt11 .x16 (by decide)).trans ((hrt10 .x16 (by decide)).trans
        ((hrt9 .x16 (by decide)).trans ((hrt8 .x16 (by decide)).trans ((hrt7 .x16 (by decide)).trans
          ((hrt6 .x16 (by decide)).trans ((hrt5 .x16 (by decide)).trans ((hrt4 .x16).trans hx16_t3)))))))),
      ?_⟩
    simp only [ht0, ↓reduceIte]
    rw [hx15_12, hx15_t11, hx28_val, bv64_add]

private theorem log2NormMant_spec {regions : MemoryRegions} {image : Image}
    {base ptr L top_i : Nat} {s : State}
    (hslice : SliceAt image base log2NormMantCode)
    (hbuf : BufOk regions image ptr L false) (htop : top_i < L) (hL : L < 2 ^ 32)
    (hwnz : rdW s (ptr + 8 * top_i) ≠ 0#64)
    (hgetU : getU s ptr L = getU s ptr (top_i + 1))
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 top_i)
    (hx13 : s.getReg .x13 = rdW s (ptr + 8 * top_i))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (Nat.log 2 (rdW s (ptr + 8 * top_i)).toNat)) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 15 15 ∧
      s'.pc = pcAt (base + 20) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (Nat.log 2 (getU s ptr L)) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (normMant63 (getU s ptr L) (Nat.log 2 (getU s ptr L))) := by
  set w := rdW s (ptr + 8 * top_i)
  set b := Nat.log 2 w.toNat
  have hb_le : b ≤ 63 := by
    by_contra hgt
    have hw_pos : 0 < w.toNat := by
      by_contra h0; exact hwnz (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
    have : 2 ^ 64 ≤ w.toNat :=
      (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ b)).trans (Nat.pow_log_le_self 2 (by omega))
    have := w.isLt; omega
  have hlog_eq : Nat.log 2 (getU s ptr L) = 64 * top_i + b := by
    rw [hgetU]; exact nat_log2_getU_top hwnz
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx16_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx16_64 : s1.getReg .x16 = BitVec.ofNat 64 (64 * top_i) := by
    rw [hx16_1, hx12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (6 : BitVec 6).toNat = 6 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; ring
  obtain ⟨s2, r2, hpc2, hm2, hx16_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx16_e : s2.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b) := by
    rw [hx16_2, hx16_64, hr1 .x14 (by decide), hx14, bv64_add]
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  have hx5_62 : s3.getReg .x5 = BitVec.ofNat 64 62 := hx5_3
  have hm_s3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx10_3 : s3.getReg .x10 = BitVec.ofNat 64 ptr :=
    (hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
  have hx12_3 : s3.getReg .x12 = BitVec.ofNat 64 top_i :=
    (hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))
  have hx13_3 : s3.getReg .x13 = w :=
    (hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
  have hx14_3 : s3.getReg .x14 = BitVec.ofNat 64 b :=
    (hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14))
  have hx16_3 : s3.getReg .x16 = BitVec.ofNat 64 (64 * top_i + b) :=
    (hr3 .x16 (by decide)).trans hx16_e
  have hcs_3 : ∀ r, IsCalleeSaved r → s3.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x16 ∧ r ≠ .x5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr3 r hne.2).trans ((hr2 r hne.1).trans (hr1 r hne.1))
  have hnorm_eq : normMant63 (getU s ptr (top_i + 1)) (64 * top_i + b) =
      if b = 63 then w.toNat / 2
      else if b = 62 then w.toNat
      else if top_i = 0 then w.toNat * 2 ^ (62 - b)
      else w.toNat * 2 ^ (62 - b) + (rdW s (ptr + 8 * (top_i - 1))).toNat / 2 ^ (b + 2) :=
    normMant63_getU_eq hwnz
  by_cases hlt : b < 62
  · have hw_lt : w.toNat < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) w.toNat
    obtain ⟨sf, rf, hpcf, hmf, hcsf, hx16f, hx15f⟩ :=
      log2NormMant_blt62 hslice hbuf htop hL hlt hw_lt hpc3 hx10_3 hx12_3 hx13_3 hx14_3 hx16_3 hx5_62
    have hrw_s3 : rdW s3 (ptr + 8 * (top_i - 1)) = rdW s (ptr + 8 * (top_i - 1)) := by
      unfold rdW MachineState.getMem; rw [hm_s3]
    rw [hrw_s3] at hx15f
    refine ⟨sf, ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rf).mono (by omega) (by omega),
      hpcf, hmf.trans hm_s3, fun r hr => (hcsf r hr).trans (hcs_3 r hr),
      by rw [hlog_eq]; exact hx16f, ?_⟩
    rw [hlog_eq, hgetU, hnorm_eq]
    simp only [show b ≠ 63 by omega, show b ≠ 62 by omega, ↓reduceIte]
    exact hx15f
  · have hb623 : b = 62 ∨ b = 63 := by omega
    obtain ⟨sf, rf, hpcf, hmf, hcsf, hx16f, hx15f⟩ :=
      log2NormMant_b62_63 hslice hb623 (by omega) hpc3 hx10_3 hx12_3 hx13_3 hx14_3 hx16_3 hx5_62
    refine ⟨sf, ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rf).mono (by omega) (by omega),
      hpcf, hmf.trans hm_s3, fun r hr => (hcsf r hr).trans (hcs_3 r hr),
      by rw [hlog_eq]; exact hx16f, ?_⟩
    rw [hlog_eq, hgetU, hnorm_eq]
    rcases hb623 with h62 | h63
    · simp only [h62, show (62 : Nat) ≠ 63 by decide, ↓reduceIte] at hx15f ⊢; exact hx15f
    · simp only [h63, ↓reduceIte] at hx15f ⊢; exact hx15f

private theorem log2BinSq_body_step {regions : MemoryRegions} {image : Image}
    {base e rem m frac : Nat} {s : State}
    (hslice : SliceAt image base log2BinSqLoopCode)
    (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63) (hfrac : frac < 2 ^ 24) (hrem : rem < 24)
    (hpc : s.pc = pcAt (base + 2))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (rem + 1))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 m)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 e)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 frac) :
    let p := binSqStep m frac
    ∃ s' : State,
      GuardedRunsLe regions image s s' 12 14 ∧
      s'.pc = pcAt (base + 2) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x5 = BitVec.ofNat 64 rem ∧
      s'.getReg .x15 = BitVec.ofNat 64 p.1 ∧
      s'.getReg .x16 = BitVec.ofNat 64 e ∧
      s'.getReg .x17 = BitVec.ofNat 64 p.2 := by
  have hne0 : s.getReg .x5 ≠ s.getReg .x0 := by
    rw [hx5, getReg_x0]; intro h
    have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hne0
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx15_6, hrt6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx17_7, hrt7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
  set m2 := (m * m) / 2 ^ 62
  have hm2_lt : m2 < 2 ^ 64 := by
    have : m * m < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hhi hhi
    exact Nat.div_lt_of_lt_mul (by norm_num at this ⊢; omega)
  have hm2_eq : t7.getReg .x15 = BitVec.ofNat 64 m2 := by
    have hbv : BitVec.ofNat 64 m = s.getReg .x15 := hx15.symm
    have hcomb := rv64_mul_mulhu_combine (BitVec.ofNat 64 m) (BitVec.ofNat 64 m)
    rw [bv64_toNat_eq (by omega)] at hcomb
    have hhi_lt : (rv64_mulhu (BitVec.ofNat 64 m) (BitVec.ofNat 64 m)).toNat < 2 ^ 62 := by
      have hmul : m * m < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hhi hhi
      have h63 : 2 ^ 63 * 2 ^ 63 = 2 ^ 62 * 2 ^ 64 := by decide
      omega
    have hlo_lt := (BitVec.ofNat 64 m * BitVec.ofNat 64 m).isLt
    have hmul_val : t6.getReg .x15 = BitVec.ofNat 64 m2 := by
      rw [hx15_6, hrt5 .x7 (by decide), hx7_4, hx7_3, hrt2 .x15 (by decide), hrt1 .x15, hx15,
          hx6_5, hrt4 .x6 (by decide), hrt3 .x6 (by decide), hx6_2, hrt1 .x15, hx15]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
          show (2 : BitVec 6).toNat = 2 from rfl, show (62 : BitVec 6).toNat = 62 from rfl,
          Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega), bv64_toNat_eq hm2_lt]
      have hdiv_eq : (BitVec.ofNat 64 m * BitVec.ofNat 64 m).toNat / 2 ^ 62 +
          (rv64_mulhu (BitVec.ofNat 64 m) (BitVec.ofNat 64 m)).toNat * 4 = m2 := by
        dsimp only [m2]
        rw [← hcomb, show 2 ^ 64 = 4 * 2 ^ 62 by decide, ← Nat.mul_assoc,
            Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 62)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact (hrt7 .x15 (by decide)).trans hmul_val
  have hx17_2f : t7.getReg .x17 = BitVec.ofNat 64 (2 * frac) := by
    rw [hx17_7, hrt6 .x17 (by decide), hrt5 .x17 (by decide), hrt4 .x17 (by decide),
        hrt3 .x17 (by decide), hrt2 .x17 (by decide), hrt1 .x17, hx17, slli1_eq_mul2 (by omega)]
  have hx5_t7 : t7.getReg .x5 = BitVec.ofNat 64 (rem + 1) :=
    (hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans
      ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
        ((hrt1 .x5).trans hx5))))))
  have hx16_t7 : t7.getReg .x16 = BitVec.ofNat 64 e :=
    (hrt7 .x16 (by decide)).trans ((hrt6 .x16 (by decide)).trans ((hrt5 .x16 (by decide)).trans
      ((hrt4 .x16 (by decide)).trans ((hrt3 .x16 (by decide)).trans ((hrt2 .x16 (by decide)).trans
        ((hrt1 .x16).trans hx16))))))
  have hcs_t7 : ∀ r, IsCalleeSaved r → t7.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x17 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt7 r hne.2.2.2).trans ((hrt6 r hne.2.2.1).trans ((hrt5 r hne.1).trans
      ((hrt4 r hne.2.1).trans ((hrt3 r hne.2.1).trans ((hrt2 r hne.1).trans (hrt1 r))))))
  have hm_t7 : t7.mem = s.mem :=
    hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))
  have r1_7 := ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7)
  dsimp only [binSqStep]
  change ∃ s' : State,
    GuardedRunsLe regions image s s' 12 14 ∧
    s'.pc = pcAt (base + 2) ∧ s'.mem = s.mem ∧
    (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
    s'.getReg .x5 = BitVec.ofNat 64 rem ∧
    s'.getReg .x15 = BitVec.ofNat 64 (if 2 ^ 63 ≤ m2 then (m2 / 2, 2 * frac + 1) else (m2, 2 * frac)).1 ∧
    s'.getReg .x16 = BitVec.ofNat 64 e ∧
    s'.getReg .x17 = BitVec.ofNat 64 (if 2 ^ 63 ≤ m2 then (m2 / 2, 2 * frac + 1) else (m2, 2 * frac)).2
  by_cases hge : 2 ^ 63 ≤ m2
  · simp only [hge, ↓reduceIte]
    have hlt_s : (t7.getReg .x15).toInt < (t7.getReg .x0).toInt := by
      rw [hm2_eq, getReg_x0, bv64_toInt_eq, bv64_toNat_eq hm2_lt]
      simp only [show ¬(m2 < 2 ^ 63) by omega, ↓reduceIte]
      have : (0#64).toInt = 0 := rfl; push_cast; omega
    obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
      step_bge_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 hlt_s
    obtain ⟨t9, rt9, hpct9, hmt9, hx17_9, hrt9⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8)
        hpct8 (by decide) ((hrt8 .x17).trans hx17_2f) (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hx15_10, hrt10⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9 (by decide)
    have hx15_half : t10.getReg .x15 = BitVec.ofNat 64 (m2 / 2) := by
      rw [hx15_10, hrt9 .x15 (by decide), hrt8 .x15, hm2_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hm2_lt, bv64_toNat_eq (by omega),
          show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    obtain ⟨t11, rt11, hpct11, hmt11, hx5_11, hrt11⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10 (by decide)
    have hx5_dec : t11.getReg .x5 = BitVec.ofNat 64 rem := by
      rw [hx5_11, hrt10 .x5 (by decide), hrt9 .x5 (by decide), hrt8 .x5, hx5_t7,
          bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct11) hpct11
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t12, (GuardedRunsLe.of_exact (((((r1_7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12)).mono (by omega) (by omega),
      hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans hm_t7)))),
      fun r hr => by
        have hne : r ≠ .x17 ∧ r ≠ .x15 ∧ r ≠ .x5 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt12 r).trans ((hrt11 r hne.2.2).trans ((hrt10 r hne.2.1).trans
          ((hrt9 r hne.1).trans ((hrt8 r).trans (hcs_t7 r hr))))),
      (hrt12 .x5).trans hx5_dec,
      (hrt12 .x15).trans ((hrt11 .x15 (by decide)).trans hx15_half),
      (hrt12 .x16).trans ((hrt11 .x16 (by decide)).trans ((hrt10 .x16 (by decide)).trans
        ((hrt9 .x16 (by decide)).trans ((hrt8 .x16).trans hx16_t7)))),
      (hrt12 .x17).trans ((hrt11 .x17 (by decide)).trans ((hrt10 .x17 (by decide)).trans hx17_9))⟩
  · simp only [hge, ↓reduceIte]
    have hge_s : (t7.getReg .x0).toInt ≤ (t7.getReg .x15).toInt := by
      rw [hm2_eq, getReg_x0, show (0#64).toInt = 0 from rfl, bv64_toInt_eq, bv64_toNat_eq hm2_lt]
      simp only [show m2 < 2 ^ 63 by omega, ↓reduceIte]
      omega
    obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
      step_bge_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 hge_s
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct8) hpct8 (by decide)
    have hx5_dec : t9.getReg .x5 = BitVec.ofNat 64 rem := by
      rw [hx5_9, hrt8 .x5, hx5_t7, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct9) hpct9
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t10, (GuardedRunsLe.of_exact (((r1_7.thenDo rt8).thenDo rt9).thenDo rt10)).mono (by omega) (by omega),
      hpct10, hmt10.trans (hmt9.trans (hmt8.trans hm_t7)),
      fun r hr => by
        have hne : r ≠ .x5 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt10 r).trans ((hrt9 r hne).trans ((hrt8 r).trans (hcs_t7 r hr))),
      (hrt10 .x5).trans hx5_dec,
      (hrt10 .x15).trans ((hrt9 .x15 (by decide)).trans ((hrt8 .x15).trans hm2_eq)),
      (hrt10 .x16).trans ((hrt9 .x16 (by decide)).trans ((hrt8 .x16).trans hx16_t7)),
      (hrt10 .x17).trans ((hrt9 .x17 (by decide)).trans ((hrt8 .x17).trans hx17_2f))⟩

private theorem log2BinSqLoop_spec {regions : MemoryRegions} {image : Image}
    {base e m ret : Nat} {s : State}
    (hslice : SliceAt image base log2BinSqLoopCode)
    (he : e < 2 ^ 39) (hlo : 2 ^ 62 ≤ m) (hhi : m < 2 ^ 63)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 m)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 e) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 294 342 ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (e * 2 ^ 24 + (binSqIter 24 m 0).2) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx17_1
  have hx5_24 : s2.getReg .x5 = BitVec.ofNat 64 24 := hx5_2
  let Inv : Nat → State → Prop := fun rem st =>
    rem ≤ 24 ∧
    let p := binSqIter (24 - rem) m 0
    st.pc = pcAt (base + 2) ∧ st.mem = s.mem ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x5 = BitVec.ofNat 64 rem ∧
    st.getReg .x15 = BitVec.ofNat 64 p.1 ∧
    st.getReg .x16 = BitVec.ofNat 64 e ∧
    st.getReg .x17 = BitVec.ofNat 64 p.2
  have h0 : Inv 24 s2 := ⟨le_rfl, hpc2, hm2.trans hm1,
    fun r hr => by
      have hne : r ≠ .x17 ∧ r ≠ .x5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr2 r hne.2).trans (hr1 r hne.1),
    hx5_24, (hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15),
    (hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16),
    (hr2 .x17 (by decide)).trans hx17_1⟩
  have hiter_succ : ∀ k m0 f0, binSqIter (k + 1) m0 f0 =
      binSqStep (binSqIter k m0 f0).1 (binSqIter k m0 f0).2 := by
    intro k
    induction k with
    | zero => intro m0 f0; rfl
    | succ j ih =>
      intro m0 f0
      show binSqIter (j + 1) (binSqStep m0 f0).1 (binSqStep m0 f0).2 = _
      exact ih (binSqStep m0 f0).1 (binSqStep m0 f0).2
  have hstep : ∀ k st, Inv (k + 1) st →
      ∃ st', GuardedRunsLe regions image st st' 12 14 ∧ True ∧ Inv k st' := by
    intro k st ⟨hk24, hpc_k, hm_k, hcs_k, hx5_k, hx15_k, hx16_k, hx17_k⟩
    set d := 24 - (k + 1)
    set p := binSqIter d m 0
    obtain ⟨hplo, hphi, hpfrac, _, _⟩ := binSqIter_bounds d m 0 hlo hhi
    have hpfrac24 : p.2 < 2 ^ 24 := by
      have h1 : 2 ^ d ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [p]
      omega
    obtain ⟨st', rt', hpct', hmt', hcs', hx5', hx15', hx16', hx17'⟩ :=
      log2BinSq_body_step hslice hplo hphi hpfrac24 (by omega) hpc_k hx5_k hx15_k hx16_k hx17_k
    have hd1 : 24 - k = d + 1 := by omega
    refine ⟨st', rt', trivial, by omega, hpct', hmt'.trans hm_k,
      fun r hr => (hcs' r hr).trans (hcs_k r hr), hx5', ?_, hx16', ?_⟩
    · rw [hd1, hiter_succ]; exact hx15'
    · rw [hd1, hiter_succ]; exact hx17'
  obtain ⟨s3, rloop, _, _, hpc3, hm3, hcs3, hx5_3, hx15_3, hx16_3, hx17_3⟩ :=
    GuardedRunsLe.loop_down (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      hstep 24 s2 h0
  have heq0 : s3.getReg .x5 = s3.getReg .x0 := by rw [hx5_3, getReg_x0]
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 heq0
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc4) hpc4 (by decide)
  have hx10_sh : s5.getReg .x10 = BitVec.ofNat 64 (e * 2 ^ 24) := by
    rw [hx10_5, hr4 .x16, hx16_3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (24 : BitVec 6).toNat = 24 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc6) hpc6
      ((hr6 .x1 (by decide)).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((hcs3 .x1 (by decide)).trans hra))))
      hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (((r4.thenDo r5).thenDo r6).thenDo r7))
  refine ⟨s7, hrun.mono (by omega) (by omega), hpc7,
    hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))),
    fun r hr => by
      have hne : r ≠ .x10 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr7 r).trans ((hr6 r hne).trans ((hr5 r hne).trans ((hr4 r).trans (hcs3 r hr)))),
    ?_⟩
  rw [hr7 .x10, hx10_6, hx10_sh, hr5 .x17 (by decide), hr4 .x17, hx17_3, bv64_add]

-- =====================================================================
-- Section 4: Master Relocatable `intLog2BinSq_spec` Theorem
-- =====================================================================

/-- **Master Relocatable RV64IM Theorem for `intLog2BinSqCode` (52 instructions):**
Computes `intLog2BinSqSpec (getU s ptr L)` in `x10` for any positive `L`-limb unsigned integer
(`0 < L < 2^32`) at any code base `base`, with zero memory writes, preserving `IsCalleeSaved`,
in `≤ 690 + 7 * L` cycles. -/
theorem intLog2BinSq_spec {regions : MemoryRegions} {image : Image}
    {base ptr L ret : Nat} {s : State}
    (hslice : SliceAt image base intLog2BinSqCode)
    (hbuf : BufOk regions image ptr L false) (hL : L < 2 ^ 32)
    (hpos : 0 < getU s ptr L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (640 + 7 * L) (690 + 7 * L) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (intLog2BinSqSpec (getU s ptr L)) := by
  have hsl1 : SliceAt image (base + 0) log2ScanLimbCode :=
    hslice.of_subslice_eq (off := 0) (by decide) rfl
  have hsl2 : SliceAt image (base + 8) log2FindMsbCode :=
    hslice.of_subslice_eq (off := 8) (by decide) rfl
  have hsl3 : SliceAt image (base + 15) log2NormMantCode :=
    hslice.of_subslice_eq (off := 15) (by decide) rfl
  have hsl4 : SliceAt image (base + 35) log2BinSqLoopCode :=
    hslice.of_subslice_eq (off := 35) (by decide) rfl
  -- Phase 1: scan highest nonzero limb
  obtain ⟨s1, top_i, r1, hpc1, hm1, hcs1, hx10_1, htop_lt, hx12_1, hx13_1, hwnz, hgetU⟩ :=
    log2ScanLimb_spec (base := base) hsl1 hbuf (by omega) hpos hpc hx10 hx11
  -- Phase 2: find MSB bit index b in w_hi
  obtain ⟨s2, r2, hpc2, hm2, hreg2, hx14_2⟩ :=
    log2FindMsb_spec hsl2 hwnz hpc1 hx13_1
  have hm_s2 : s2.mem = s.mem := hm2.trans hm1
  have hcs2 : ∀ r, IsCalleeSaved r → s2.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x14 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hreg2 r hne.1 hne.2.1 hne.2.2).trans (hcs1 r hr)
  have hwnz2 : rdW s2 (ptr + 8 * top_i) ≠ 0#64 := by
    have : rdW s2 (ptr + 8 * top_i) = rdW s (ptr + 8 * top_i) := by
      unfold rdW MachineState.getMem; rw [hm_s2]
    rw [this]; exact hwnz
  have hgetU2 : getU s2 ptr L = getU s2 ptr (top_i + 1) :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_s2]).trans
      (hgetU.trans (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_s2]))
  have hrw2 : rdW s2 (ptr + 8 * top_i) = rdW s (ptr + 8 * top_i) := by
    unfold rdW MachineState.getMem; rw [hm_s2]
  -- Phase 3: compute e and normalized mantissa m
  obtain ⟨s3, r3, hpc3, hm3, hcs3, hx16_3, hx15_3⟩ :=
    log2NormMant_spec hsl3 hbuf htop_lt hL hwnz2 hgetU2
      (by rw [show base + 15 = base + 8 + 7 by omega]; exact hpc2)
      ((hreg2 .x10 (by decide) (by decide) (by decide)).trans hx10_1)
      ((hreg2 .x12 (by decide) (by decide) (by decide)).trans hx12_1)
      (by rw [hrw2]; exact (hreg2 .x13 (by decide) (by decide) (by decide)).trans hx13_1)
      (by rw [hrw2]; exact hx14_2)
  have hu2_eq : getU s2 ptr L = getU s ptr L :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_s2]
  rw [hu2_eq] at hx16_3 hx15_3
  have hlog_lt : Nat.log 2 (getU s ptr L) < 2 ^ 39 := by
    have hlt := getU_lt s ptr L
    have : Nat.log 2 (getU s ptr L) < 64 * L := by
      by_contra hge
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hge)
      have h2 := Nat.pow_log_le_self 2 (by omega : getU s ptr L ≠ 0)
      omega
    omega
  obtain ⟨hmlo, hmhi⟩ := normMant63_bounds hpos
  -- Phase 4: 24-step binary squaring + pack + return
  obtain ⟨s4, r4, hpc4, hm4, hcs4, hx10_4⟩ :=
    log2BinSqLoop_spec hsl4 hlog_lt hmlo hmhi hret
      (by rw [show base + 35 = base + 15 + 20 by omega]; exact hpc3)
      ((hcs3 .x1 (by decide)).trans ((hcs2 .x1 (by decide)).trans hra))
      hx15_3 hx16_3
  have hrun := ((r1.thenDo r2).thenDo r3).thenDo r4
  exact ⟨s4, hrun.mono (by omega) (by omega), hpc4, hm4.trans (hm3.trans hm_s2),
    fun r hr => (hcs4 r hr).trans ((hcs3 r hr).trans (hcs2 r hr)), hx10_4⟩

end Compressor.Dual
