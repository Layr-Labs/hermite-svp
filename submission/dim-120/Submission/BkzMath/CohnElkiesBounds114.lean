import Submission.BkzMath.CohnElkiesBounds108
import Submission.BkzMath.CohnElkiesData14

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 114` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds108` (`d = 1..108`) with verified pure-integer SOS certificates
for `d = 109..114` (`CohnElkiesData14`), providing:
1. `gammaBarCENum114`, `gammaBarRatCE114`, `lnGbCENat114`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular114` for all `1 ≤ d ≤ 114`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum114 : Nat → Nat
  | d =>
    if d ≤ 108 then gammaBarCENum108 d
    else match d with
      | 109 => 1388811 | 110 => 1400653 | 111 => 1412472
      | 112 => 1424341 | 113 => 1436228 | 114 => 1448136
      | _ => 0

def gammaBarRatCE114 (d : Nat) : Rat :=
  (gammaBarCENum114 d : Rat) / 100000

def lnGbCENat114 : Nat → Nat
  | d =>
    if d ≤ 108 then lnGbCENat108 d
    else match d with
      | 109 => 44141811 | 110 => 44284267 | 111 => 44425251
      | 112 => 44565650 | 113 => 44705094 | 114 => 44843631
      | _ => 0

private def gammaBarCENum114StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 114 then decide (gammaBarCENum114 s ≤ gammaBarCENum114 (s + 1)) else true

private theorem gammaBarCENum114_step_all :
    (List.range 115).all gammaBarCENum114StepCheck = true := by decide

theorem gammaBarRatCE114_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 114) :
    gammaBarRatCE114 a ≤ gammaBarRatCE114 b := by
  have hnat : ∀ k, a + k ≤ 114 → gammaBarCENum114 a ≤ gammaBarCENum114 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum114_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum114StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 114 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum114 a ≤ gammaBarCENum114 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE114
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE114_ge_one {d : Nat} (h1 : 1 ≤ d) (h114 : d ≤ 114) :
    (1 : Rat) ≤ gammaBarRatCE114 d := by
  have h1le := gammaBarRatCE114_mono le_rfl h1 h114
  have h1eq : gammaBarRatCE114 1 = 1 := by
    unfold gammaBarRatCE114 gammaBarCENum114 gammaBarCENum108 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE114_pos_real {d : Nat} (h1 : 1 ≤ d) (h114 : d ≤ 114) :
    (0 : ℝ) < (gammaBarRatCE114 d : ℝ) := by
  have hge := gammaBarRatCE114_ge_one h1 h114
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE114 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE114 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE114 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE114_eq (n : Nat) :
    ((expLower6NumCE114 n : Rat) / (expLower6DenCE114 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE114 expLower6DenCE114 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE114Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 114 then
    decide (gammaBarCENum114 s * expLower6DenCE114 ^ 4 ≤ 100000 * expLower6NumCE114 (lnGbCENat114 s) ^ 4)
  else true

private theorem lnGbCE114Check_all : (List.range 115).all lnGbCE114Check = true := by decide

theorem lnGbCENat114_spec {s : Nat} (hs2 : 2 ≤ s) (hs114 : s ≤ 114) :
    Real.log (gammaBarRatCE114 s : ℝ) ≤ (lnGbCENat114 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE114Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE114Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 114 := ⟨hs2, hs114⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum114 s * expLower6DenCE114 ^ 4 ≤ 100000 * expLower6NumCE114 (lnGbCENat114 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE114 s ≤ (expLowerRat 7 ((lnGbCENat114 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE114_eq, div_pow]
    unfold gammaBarRatCE114
    have hden_pos : (0 : Rat) < (expLower6DenCE114 : Rat) ^ 4 := by
      unfold expLower6DenCE114; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat114 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat114 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE114_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat114 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat114 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat114 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat114 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE114 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat114 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE114 s : ℝ) ≤ Real.exp ((lnGbCENat114 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE114_pos_real (by omega) hs114)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 114`. -/
theorem ce_upperTriangular114 {d : Nat} (h1 : 1 ≤ d) (h114 : d ≤ 114)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE114 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h108 : d ≤ 108
  · have hEq : gammaBarRatCE114 d = gammaBarRatCE108 d := by
      unfold gammaBarRatCE114 gammaBarRatCE108 gammaBarCENum114; simp [h108]
    rw [hEq]
    exact ce_upperTriangular108 h1 h108 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum114 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd109 : 109 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_109 R hupper hdiag
      · exact ce_upperTriangular_110 R hupper hdiag
      · exact ce_upperTriangular_111 R hupper hdiag
      · exact ce_upperTriangular_112 R hupper hdiag
      · exact ce_upperTriangular_113 R hupper hdiag
      · exact ce_upperTriangular_114 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE114 d : ℝ) = (gammaBarCENum114 d : ℝ) / 100000 := by
      unfold gammaBarRatCE114; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
