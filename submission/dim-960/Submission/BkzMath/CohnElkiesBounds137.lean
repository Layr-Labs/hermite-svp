import Submission.BkzMath.CohnElkiesBounds132
import Submission.BkzMath.CohnElkiesData18

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 137` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds132` (`d = 1..132`) with verified pure-integer SOS certificates
for `d = 133..137` (`CohnElkiesData18`), providing:
1. `gammaBarCENum137`, `gammaBarRatCE137`, `lnGbCENat137`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular137` for all `1 ≤ d ≤ 137`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum137 : Nat → Nat
  | d =>
    if d ≤ 132 then gammaBarCENum132 d
    else match d with
      | 133 => 1676681 | 134 => 1688842 | 135 => 1701023 | 136 => 1713207 | 137 => 1725229
      | _ => 0

def gammaBarRatCE137 (d : Nat) : Rat :=
  (gammaBarCENum137 d : Rat) / 100000

def lnGbCENat137 : Nat → Nat
  | d =>
    if d ≤ 132 then lnGbCENat132 d
    else match d with
      | 133 => 47302329 | 134 => 47423585 | 135 => 47544169 | 136 => 47663922 | 137 => 47781252
      | _ => 0

private def gammaBarCENum137StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 137 then decide (gammaBarCENum137 s ≤ gammaBarCENum137 (s + 1)) else true

private theorem gammaBarCENum137_step_all :
    (List.range 138).all gammaBarCENum137StepCheck = true := by decide

theorem gammaBarRatCE137_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 137) :
    gammaBarRatCE137 a ≤ gammaBarRatCE137 b := by
  have hnat : ∀ k, a + k ≤ 137 → gammaBarCENum137 a ≤ gammaBarCENum137 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum137_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum137StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 137 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum137 a ≤ gammaBarCENum137 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE137
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE137_ge_one {d : Nat} (h1 : 1 ≤ d) (h137 : d ≤ 137) :
    (1 : Rat) ≤ gammaBarRatCE137 d := by
  have h1le := gammaBarRatCE137_mono le_rfl h1 h137
  have h1eq : gammaBarRatCE137 1 = 1 := by
    unfold gammaBarRatCE137 gammaBarCENum137 gammaBarCENum132 gammaBarCENum128 gammaBarCENum114 gammaBarCENum108
      gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE137_pos_real {d : Nat} (h1 : 1 ≤ d) (h137 : d ≤ 137) :
    (0 : ℝ) < (gammaBarRatCE137 d : ℝ) := by
  have hge := gammaBarRatCE137_ge_one h1 h137
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE137 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE137 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE137 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE137_eq (n : Nat) :
    ((expLower6NumCE137 n : Rat) / (expLower6DenCE137 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE137 expLower6DenCE137 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE137Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 137 then
    decide (gammaBarCENum137 s * expLower6DenCE137 ^ 4 ≤ 100000 * expLower6NumCE137 (lnGbCENat137 s) ^ 4)
  else true

private theorem lnGbCE137Check_all : (List.range 138).all lnGbCE137Check = true := by decide

theorem lnGbCENat137_spec {s : Nat} (hs2 : 2 ≤ s) (hs137 : s ≤ 137) :
    Real.log (gammaBarRatCE137 s : ℝ) ≤ (lnGbCENat137 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE137Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE137Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 137 := ⟨hs2, hs137⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum137 s * expLower6DenCE137 ^ 4 ≤ 100000 * expLower6NumCE137 (lnGbCENat137 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE137 s ≤ (expLowerRat 7 ((lnGbCENat137 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE137_eq, div_pow]
    unfold gammaBarRatCE137
    have hden_pos : (0 : Rat) < (expLower6DenCE137 : Rat) ^ 4 := by
      unfold expLower6DenCE137; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat137 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat137 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE137_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat137 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat137 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat137 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat137 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE137 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat137 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE137 s : ℝ) ≤ Real.exp ((lnGbCENat137 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE137_pos_real (by omega) hs137)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 137`. -/
theorem ce_upperTriangular137 {d : Nat} (h1 : 1 ≤ d) (h137 : d ≤ 137)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE137 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h132 : d ≤ 132
  · have hEq : gammaBarRatCE137 d = gammaBarRatCE132 d := by
      unfold gammaBarRatCE137 gammaBarRatCE132 gammaBarCENum137; simp [h132]
    rw [hEq]
    exact ce_upperTriangular132 h1 h132 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum137 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd133 : 133 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_133 R hupper hdiag
      · exact ce_upperTriangular_134 R hupper hdiag
      · exact ce_upperTriangular_135 R hupper hdiag
      · exact ce_upperTriangular_136 R hupper hdiag
      · exact ce_upperTriangular_137 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE137 d : ℝ) = (gammaBarCENum137 d : ℝ) / 100000 := by
      unfold gammaBarRatCE137; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
