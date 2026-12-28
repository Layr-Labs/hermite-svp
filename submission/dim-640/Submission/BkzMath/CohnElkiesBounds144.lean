import Submission.BkzMath.CohnElkiesBounds132
import Submission.BkzMath.CohnElkiesData18
import Submission.BkzMath.CohnElkiesData19

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 144` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds132` (`d = 1..132`) with 12 verified pure-integer SOS certificates
for `d = 133..144` (`CohnElkiesData18`, `CohnElkiesData19`), providing:
1. `gammaBarCENum144`, `gammaBarRatCE144`, `lnGbCENat144`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular144` for all `1 ≤ d ≤ 144`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum144 : Nat → Nat
  | d =>
    if d ≤ 132 then gammaBarCENum132 d
    else match d with
      | 133 => 1678494 | 134 => 1691252 | 135 => 1704166 | 136 => 1716219
      | 137 => 1729371 | 138 => 1742618 | 139 => 1755952 | 140 => 1768375
      | 141 => 1781866 | 142 => 1795432 | 143 => 1809074 | 144 => 1821802
      | _ => 0

def gammaBarRatCE144 (d : Nat) : Rat :=
  (gammaBarCENum144 d : Rat) / 100000

def lnGbCENat144 : Nat → Nat
  | d =>
    if d ≤ 132 then lnGbCENat132 d
    else match d with
      | 133 => 47320462 | 134 => 47447512 | 135 => 47575143 | 136 => 47693395
      | 137 => 47821486 | 138 => 47949522 | 139 => 48077419 | 140 => 48195707
      | 141 => 48323228 | 142 => 48450487 | 143 => 48577494 | 144 => 48695130
      | _ => 0

private def gammaBarCENum144StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 144 then decide (gammaBarCENum144 s ≤ gammaBarCENum144 (s + 1)) else true

private theorem gammaBarCENum144_step_all :
    (List.range 145).all gammaBarCENum144StepCheck = true := by decide

theorem gammaBarRatCE144_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 144) :
    gammaBarRatCE144 a ≤ gammaBarRatCE144 b := by
  have hnat : ∀ k, a + k ≤ 144 → gammaBarCENum144 a ≤ gammaBarCENum144 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum144_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum144StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 144 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum144 a ≤ gammaBarCENum144 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE144
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE144_ge_one {d : Nat} (h1 : 1 ≤ d) (h144 : d ≤ 144) :
    (1 : Rat) ≤ gammaBarRatCE144 d := by
  have h1le := gammaBarRatCE144_mono le_rfl h1 h144
  have h1eq : gammaBarRatCE144 1 = 1 := by
    unfold gammaBarRatCE144 gammaBarCENum144 gammaBarCENum132 gammaBarCENum128 gammaBarCENum114
      gammaBarCENum108 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE144_pos_real {d : Nat} (h1 : 1 ≤ d) (h144 : d ≤ 144) :
    (0 : ℝ) < (gammaBarRatCE144 d : ℝ) := by
  have hge := gammaBarRatCE144_ge_one h1 h144
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE144 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE144 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE144 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE144_eq (n : Nat) :
    ((expLower6NumCE144 n : Rat) / (expLower6DenCE144 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE144 expLower6DenCE144 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE144Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 144 then
    decide (gammaBarCENum144 s * expLower6DenCE144 ^ 4 ≤ 100000 * expLower6NumCE144 (lnGbCENat144 s) ^ 4)
  else true

private theorem lnGbCE144Check_all : (List.range 145).all lnGbCE144Check = true := by decide

theorem lnGbCENat144_spec {s : Nat} (hs2 : 2 ≤ s) (hs144 : s ≤ 144) :
    Real.log (gammaBarRatCE144 s : ℝ) ≤ (lnGbCENat144 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE144Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE144Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 144 := ⟨hs2, hs144⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum144 s * expLower6DenCE144 ^ 4 ≤ 100000 * expLower6NumCE144 (lnGbCENat144 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE144 s ≤ (expLowerRat 7 ((lnGbCENat144 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE144_eq, div_pow]
    unfold gammaBarRatCE144
    have hden_pos : (0 : Rat) < (expLower6DenCE144 : Rat) ^ 4 := by
      unfold expLower6DenCE144; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat144 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat144 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE144_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat144 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat144 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat144 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat144 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE144 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat144 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE144 s : ℝ) ≤ Real.exp ((lnGbCENat144 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE144_pos_real (by omega) hs144)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 144`. -/
theorem ce_upperTriangular144 {d : Nat} (h1 : 1 ≤ d) (h144 : d ≤ 144)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE144 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h132 : d ≤ 132
  · have hEq : gammaBarRatCE144 d = gammaBarRatCE132 d := by
      unfold gammaBarRatCE144 gammaBarRatCE132 gammaBarCENum144; simp [h132]
    rw [hEq]
    exact ce_upperTriangular132 h1 h132 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum144 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd133 : 133 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_133 R hupper hdiag
      · exact ce_upperTriangular_134 R hupper hdiag
      · exact ce_upperTriangular_135 R hupper hdiag
      · exact ce_upperTriangular_136 R hupper hdiag
      · exact ce_upperTriangular_137 R hupper hdiag
      · exact ce_upperTriangular_138 R hupper hdiag
      · exact ce_upperTriangular_139 R hupper hdiag
      · exact ce_upperTriangular_140 R hupper hdiag
      · exact ce_upperTriangular_141 R hupper hdiag
      · exact ce_upperTriangular_142 R hupper hdiag
      · exact ce_upperTriangular_143 R hupper hdiag
      · exact ce_upperTriangular_144 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE144 d : ℝ) = (gammaBarCENum144 d : ℝ) / 100000 := by
      unfold gammaBarRatCE144; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
