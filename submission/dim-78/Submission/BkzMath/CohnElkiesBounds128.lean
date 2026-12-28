import Submission.BkzMath.CohnElkiesBounds114
import Submission.BkzMath.CohnElkiesData15
import Submission.BkzMath.CohnElkiesData16
import Submission.BkzMath.CohnElkiesData124Tight
import Submission.BkzMath.CohnElkiesData125Tight
import Submission.BkzMath.CohnElkiesData126Tight
import Submission.BkzMath.CohnElkiesData127Tight
import Submission.BkzMath.CohnElkiesData128Tight

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 128` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds114` (`d = 1..114`) with verified pure-integer SOS certificates
for `d = 115..128` (`CohnElkiesData15`, `CohnElkiesData16`), providing:
1. `gammaBarCENum128`, `gammaBarRatCE128`, `lnGbCENat128`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular128` for all `1 ≤ d ≤ 128`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum128 : Nat → Nat
  | d =>
    if d ≤ 114 then gammaBarCENum114 d
    else match d with
      | 115 => 1460057 | 116 => 1471997 | 117 => 1483955
      | 118 => 1495927 | 119 => 1507816 | 120 => 1519814
      | 121 => 1531830 | 122 => 1543857 | 123 => 1555901
      | 124 => 1556500 | 125 => 1557500 | 126 => 1558500
      | 127 => 1559500 | 128 => 1561718
      | _ => 0

def gammaBarRatCE128 (d : Nat) : Rat :=
  (gammaBarCENum128 d : Rat) / 100000

def lnGbCENat128 : Nat → Nat
  | d =>
    if d ≤ 114 then lnGbCENat114 d
    else match d with
      | 115 => 44981184 | 116 => 45117835 | 117 => 45253586
      | 118 => 45388404 | 119 => 45521225 | 120 => 45654205
      | 121 => 45786337 | 122 => 45917557 | 123 => 46047941
      | 124 => 46054400 | 125 => 46065176 | 126 => 46075945
      | 127 => 46086707 | 128 => 46110554
      | _ => 0

private def gammaBarCENum128StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 128 then decide (gammaBarCENum128 s ≤ gammaBarCENum128 (s + 1)) else true

private theorem gammaBarCENum128_step_all :
    (List.range 129).all gammaBarCENum128StepCheck = true := by decide

theorem gammaBarRatCE128_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 128) :
    gammaBarRatCE128 a ≤ gammaBarRatCE128 b := by
  have hnat : ∀ k, a + k ≤ 128 → gammaBarCENum128 a ≤ gammaBarCENum128 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum128_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum128StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 128 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum128 a ≤ gammaBarCENum128 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE128
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE128_ge_one {d : Nat} (h1 : 1 ≤ d) (h128 : d ≤ 128) :
    (1 : Rat) ≤ gammaBarRatCE128 d := by
  have h1le := gammaBarRatCE128_mono le_rfl h1 h128
  have h1eq : gammaBarRatCE128 1 = 1 := by
    unfold gammaBarRatCE128 gammaBarCENum128 gammaBarCENum114 gammaBarCENum108
      gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE128_pos_real {d : Nat} (h1 : 1 ≤ d) (h128 : d ≤ 128) :
    (0 : ℝ) < (gammaBarRatCE128 d : ℝ) := by
  have hge := gammaBarRatCE128_ge_one h1 h128
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE128 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE128 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE128 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE128_eq (n : Nat) :
    ((expLower6NumCE128 n : Rat) / (expLower6DenCE128 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE128 expLower6DenCE128 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE128Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 128 then
    decide (gammaBarCENum128 s * expLower6DenCE128 ^ 4 ≤ 100000 * expLower6NumCE128 (lnGbCENat128 s) ^ 4)
  else true

private theorem lnGbCE128Check_all : (List.range 129).all lnGbCE128Check = true := by decide

theorem lnGbCENat128_spec {s : Nat} (hs2 : 2 ≤ s) (hs128 : s ≤ 128) :
    Real.log (gammaBarRatCE128 s : ℝ) ≤ (lnGbCENat128 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE128Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE128Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 128 := ⟨hs2, hs128⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum128 s * expLower6DenCE128 ^ 4 ≤ 100000 * expLower6NumCE128 (lnGbCENat128 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE128 s ≤ (expLowerRat 7 ((lnGbCENat128 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE128_eq, div_pow]
    unfold gammaBarRatCE128
    have hden_pos : (0 : Rat) < (expLower6DenCE128 : Rat) ^ 4 := by
      unfold expLower6DenCE128; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat128 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat128 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE128_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat128 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat128 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat128 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat128 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE128 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat128 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE128 s : ℝ) ≤ Real.exp ((lnGbCENat128 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE128_pos_real (by omega) hs128)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 128`. -/
theorem ce_upperTriangular128 {d : Nat} (h1 : 1 ≤ d) (h128 : d ≤ 128)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE128 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h114 : d ≤ 114
  · have hEq : gammaBarRatCE128 d = gammaBarRatCE114 d := by
      unfold gammaBarRatCE128 gammaBarRatCE114 gammaBarCENum128; simp [h114]
    rw [hEq]
    exact ce_upperTriangular114 h1 h114 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum128 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd115 : 115 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_115 R hupper hdiag
      · exact ce_upperTriangular_116 R hupper hdiag
      · exact ce_upperTriangular_117 R hupper hdiag
      · exact ce_upperTriangular_118 R hupper hdiag
      · exact ce_upperTriangular_119 R hupper hdiag
      · exact ce_upperTriangular_120 R hupper hdiag
      · exact ce_upperTriangular_121 R hupper hdiag
      · exact ce_upperTriangular_122 R hupper hdiag
      · exact ce_upperTriangular_123 R hupper hdiag
      · obtain ⟨v, hv, hle⟩ := ceBound_124_tight R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by unfold gammaBarCENum128; norm_num) (by positivity))⟩
      · obtain ⟨v, hv, hle⟩ := ceBound_125_tight R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by unfold gammaBarCENum128; norm_num) (by positivity))⟩
      · obtain ⟨v, hv, hle⟩ := ceBound_126_tight R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by unfold gammaBarCENum128; norm_num) (by positivity))⟩
      · obtain ⟨v, hv, hle⟩ := ceBound_127_tight R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by unfold gammaBarCENum128; norm_num) (by positivity))⟩
      · obtain ⟨v, hv, hle⟩ := ceBound_128_tight R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by unfold gammaBarCENum128; norm_num) (by positivity))⟩
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE128 d : ℝ) = (gammaBarCENum128 d : ℝ) / 100000 := by
      unfold gammaBarRatCE128; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
