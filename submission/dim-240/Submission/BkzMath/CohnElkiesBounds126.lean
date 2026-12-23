import Submission.BkzMath.CohnElkiesBounds106
import Submission.BkzMath.CohnElkiesData13
import Submission.BkzMath.CohnElkiesData14
import Submission.BkzMath.CohnElkiesData15
import Submission.BkzMath.CohnElkiesData16

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 126` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds106` (`d = 1..106`) with 20 newly verified pure-integer SOS
certificates `d = 107..126` (`CohnElkiesData13..16`), providing:
1. `gammaBarCENum126`, `gammaBarRatCE126`, `lnGbCENat126`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular126` for all `1 ≤ d ≤ 126`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum126 : Nat → Nat
  | d =>
    if d ≤ 106 then gammaBarCENum106 d
    else match d with
      | 107 => 1365262 | 108 => 1377050 | 109 => 1388839 | 110 => 1400652 | 111 => 1412472
      | 112 => 1424281 | 113 => 1436108 | 114 => 1447959 | 115 => 1459794 | 116 => 1471658
      | 117 => 1483546 | 118 => 1495450 | 119 => 1507343 | 120 => 1519261 | 121 => 1531212
      | 122 => 1543177 | 123 => 1555170 | 124 => 1567164 | 125 => 1579188 | 126 => 1591221
      | _ => 0

def gammaBarRatCE126 (d : Nat) : Rat :=
  (gammaBarCENum126 d : Rat) / 100000

def lnGbCENat126 : Nat → Nat
  | d =>
    if d ≤ 106 then lnGbCENat106 d
    else match d with
      | 107 => 43854877 | 108 => 43999121 | 109 => 44142149 | 110 => 44284255 | 111 => 44425251
      | 112 => 44564943 | 113 => 44703692 | 114 => 44841581 | 115 => 44978162 | 116 => 45113971
      | 117 => 45248961 | 118 => 45383053 | 119 => 45515960 | 120 => 45648099 | 121 => 45779567
      | 122 => 45910165 | 123 => 46040057 | 124 => 46168961 | 125 => 46297202 | 126 => 46424565
      | _ => 0

private def gammaBarCENum126StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 126 then decide (gammaBarCENum126 s ≤ gammaBarCENum126 (s + 1)) else true

private theorem gammaBarCENum126_step_all :
    (List.range 127).all gammaBarCENum126StepCheck = true := by decide

theorem gammaBarRatCE126_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 126) :
    gammaBarRatCE126 a ≤ gammaBarRatCE126 b := by
  have hnat : ∀ k, a + k ≤ 126 → gammaBarCENum126 a ≤ gammaBarCENum126 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum126_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum126StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 126 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum126 a ≤ gammaBarCENum126 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE126
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE126_ge_one {d : Nat} (h1 : 1 ≤ d) (h126 : d ≤ 126) :
    (1 : Rat) ≤ gammaBarRatCE126 d := by
  have h1le := gammaBarRatCE126_mono le_rfl h1 h126
  have h1eq : gammaBarRatCE126 1 = 1 := by
    unfold gammaBarRatCE126 gammaBarCENum126 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE126_pos_real {d : Nat} (h1 : 1 ≤ d) (h126 : d ≤ 126) :
    (0 : ℝ) < (gammaBarRatCE126 d : ℝ) := by
  have hge := gammaBarRatCE126_ge_one h1 h126
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE126 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE126 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE126 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE126_eq (n : Nat) :
    ((expLower6NumCE126 n : Rat) / (expLower6DenCE126 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE126 expLower6DenCE126 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE126Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 126 then
    decide (gammaBarCENum126 s * expLower6DenCE126 ^ 4 ≤ 100000 * expLower6NumCE126 (lnGbCENat126 s) ^ 4)
  else true

private theorem lnGbCE126Check_all : (List.range 127).all lnGbCE126Check = true := by decide

theorem lnGbCENat126_spec {s : Nat} (hs2 : 2 ≤ s) (hs126 : s ≤ 126) :
    Real.log (gammaBarRatCE126 s : ℝ) ≤ (lnGbCENat126 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE126Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE126Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 126 := ⟨hs2, hs126⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum126 s * expLower6DenCE126 ^ 4 ≤ 100000 * expLower6NumCE126 (lnGbCENat126 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE126 s ≤ (expLowerRat 7 ((lnGbCENat126 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE126_eq, div_pow]
    unfold gammaBarRatCE126
    have hden_pos : (0 : Rat) < (expLower6DenCE126 : Rat) ^ 4 := by
      unfold expLower6DenCE126; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat126 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat126 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE126_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat126 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat126 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat126 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat126 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE126 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat126 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE126 s : ℝ) ≤ Real.exp ((lnGbCENat126 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE126_pos_real (by omega) hs126)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 126`. -/
theorem ce_upperTriangular126 {d : Nat} (h1 : 1 ≤ d) (h126 : d ≤ 126)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE126 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h106 : d ≤ 106
  · have hEq : gammaBarRatCE126 d = gammaBarRatCE106 d := by
      unfold gammaBarRatCE126 gammaBarRatCE106 gammaBarCENum126; simp [h106]
    rw [hEq]
    exact ce_upperTriangular106 h1 h106 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum126 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd107 : 107 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_107 R hupper hdiag
      · exact ce_upperTriangular_108 R hupper hdiag
      · exact ce_upperTriangular_109 R hupper hdiag
      · exact ce_upperTriangular_110 R hupper hdiag
      · exact ce_upperTriangular_111 R hupper hdiag
      · exact ce_upperTriangular_112 R hupper hdiag
      · exact ce_upperTriangular_113 R hupper hdiag
      · exact ce_upperTriangular_114 R hupper hdiag
      · exact ce_upperTriangular_115 R hupper hdiag
      · exact ce_upperTriangular_116 R hupper hdiag
      · exact ce_upperTriangular_117 R hupper hdiag
      · exact ce_upperTriangular_118 R hupper hdiag
      · exact ce_upperTriangular_119 R hupper hdiag
      · exact ce_upperTriangular_120 R hupper hdiag
      · exact ce_upperTriangular_121 R hupper hdiag
      · exact ce_upperTriangular_122 R hupper hdiag
      · exact ce_upperTriangular_123 R hupper hdiag
      · exact ce_upperTriangular_124 R hupper hdiag
      · exact ce_upperTriangular_125 R hupper hdiag
      · exact ce_upperTriangular_126 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE126 d : ℝ) = (gammaBarCENum126 d : ℝ) / 100000 := by
      unfold gammaBarRatCE126; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
