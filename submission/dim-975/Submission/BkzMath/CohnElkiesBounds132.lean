import Submission.BkzMath.CohnElkiesBounds128
import Submission.BkzMath.CohnElkiesData17

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 132` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds128` (`d = 1..128`) with verified pure-integer SOS certificates
for `d = 129..132` (`CohnElkiesData17`), providing:
1. `gammaBarCENum132`, `gammaBarRatCE132`, `lnGbCENat132`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular132` for all `1 ≤ d ≤ 132`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum132 : Nat → Nat
  | d =>
    if d ≤ 128 then gammaBarCENum128 d
    else match d with
      | 129 => 1628533 | 130 => 1640824 | 131 => 1653263 | 132 => 1665750
      | _ => 0

def gammaBarRatCE132 (d : Nat) : Rat :=
  (gammaBarCENum132 d : Rat) / 100000

def lnGbCENat132 : Nat → Nat
  | d =>
    if d ≤ 128 then lnGbCENat128 d
    else match d with
      | 129 => 46813457 | 130 => 46939614 | 131 => 47066332 | 132 => 47192584
      | _ => 0

private def gammaBarCENum132StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 132 then decide (gammaBarCENum132 s ≤ gammaBarCENum132 (s + 1)) else true

private theorem gammaBarCENum132_step_all :
    (List.range 133).all gammaBarCENum132StepCheck = true := by decide

theorem gammaBarRatCE132_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 132) :
    gammaBarRatCE132 a ≤ gammaBarRatCE132 b := by
  have hnat : ∀ k, a + k ≤ 132 → gammaBarCENum132 a ≤ gammaBarCENum132 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum132_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum132StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 132 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum132 a ≤ gammaBarCENum132 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE132
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE132_ge_one {d : Nat} (h1 : 1 ≤ d) (h132 : d ≤ 132) :
    (1 : Rat) ≤ gammaBarRatCE132 d := by
  have h1le := gammaBarRatCE132_mono le_rfl h1 h132
  have h1eq : gammaBarRatCE132 1 = 1 := by
    unfold gammaBarRatCE132 gammaBarCENum132 gammaBarCENum128 gammaBarCENum114 gammaBarCENum108
      gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE132_pos_real {d : Nat} (h1 : 1 ≤ d) (h132 : d ≤ 132) :
    (0 : ℝ) < (gammaBarRatCE132 d : ℝ) := by
  have hge := gammaBarRatCE132_ge_one h1 h132
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE132 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE132 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE132 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE132_eq (n : Nat) :
    ((expLower6NumCE132 n : Rat) / (expLower6DenCE132 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE132 expLower6DenCE132 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE132Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 132 then
    decide (gammaBarCENum132 s * expLower6DenCE132 ^ 4 ≤ 100000 * expLower6NumCE132 (lnGbCENat132 s) ^ 4)
  else true

private theorem lnGbCE132Check_all : (List.range 133).all lnGbCE132Check = true := by decide

theorem lnGbCENat132_spec {s : Nat} (hs2 : 2 ≤ s) (hs132 : s ≤ 132) :
    Real.log (gammaBarRatCE132 s : ℝ) ≤ (lnGbCENat132 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE132Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE132Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 132 := ⟨hs2, hs132⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum132 s * expLower6DenCE132 ^ 4 ≤ 100000 * expLower6NumCE132 (lnGbCENat132 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE132 s ≤ (expLowerRat 7 ((lnGbCENat132 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE132_eq, div_pow]
    unfold gammaBarRatCE132
    have hden_pos : (0 : Rat) < (expLower6DenCE132 : Rat) ^ 4 := by
      unfold expLower6DenCE132; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat132 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat132 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE132_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat132 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat132 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat132 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat132 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE132 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat132 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE132 s : ℝ) ≤ Real.exp ((lnGbCENat132 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE132_pos_real (by omega) hs132)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 132`. -/
theorem ce_upperTriangular132 {d : Nat} (h1 : 1 ≤ d) (h132 : d ≤ 132)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE132 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h128 : d ≤ 128
  · have hEq : gammaBarRatCE132 d = gammaBarRatCE128 d := by
      unfold gammaBarRatCE132 gammaBarRatCE128 gammaBarCENum132; simp [h128]
    rw [hEq]
    exact ce_upperTriangular128 h1 h128 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum132 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd129 : 129 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_129 R hupper hdiag
      · exact ce_upperTriangular_130 R hupper hdiag
      · exact ce_upperTriangular_131 R hupper hdiag
      · exact ce_upperTriangular_132 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE132 d : ℝ) = (gammaBarCENum132 d : ℝ) / 100000 := by
      unfold gammaBarRatCE132; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
