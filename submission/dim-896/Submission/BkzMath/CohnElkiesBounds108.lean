import Submission.BkzMath.CohnElkiesBounds106
import Submission.BkzMath.CohnElkiesData13

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 108` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds106` (`d = 1..106`) with verified pure-integer SOS certificates
for `d = 107, 108` (`CohnElkiesData13`), providing:
1. `gammaBarCENum108`, `gammaBarRatCE108`, `lnGbCENat108`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular108` for all `1 ≤ d ≤ 108`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum108 : Nat → Nat
  | d =>
    if d ≤ 106 then gammaBarCENum106 d
    else match d with
      | 107 => 1375461 | 108 => 1388576
      | _ => 0

def gammaBarRatCE108 (d : Nat) : Rat :=
  (gammaBarCENum108 d : Rat) / 100000

def lnGbCENat108 : Nat → Nat
  | d =>
    if d ≤ 106 then lnGbCENat106 d
    else match d with
      | 107 => 43979750 | 108 => 44138971
      | _ => 0

private def gammaBarCENum108StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 108 then decide (gammaBarCENum108 s ≤ gammaBarCENum108 (s + 1)) else true

private theorem gammaBarCENum108_step_all :
    (List.range 109).all gammaBarCENum108StepCheck = true := by decide

theorem gammaBarRatCE108_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 108) :
    gammaBarRatCE108 a ≤ gammaBarRatCE108 b := by
  have hnat : ∀ k, a + k ≤ 108 → gammaBarCENum108 a ≤ gammaBarCENum108 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum108_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum108StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 108 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum108 a ≤ gammaBarCENum108 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE108
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE108_ge_one {d : Nat} (h1 : 1 ≤ d) (h108 : d ≤ 108) :
    (1 : Rat) ≤ gammaBarRatCE108 d := by
  have h1le := gammaBarRatCE108_mono le_rfl h1 h108
  have h1eq : gammaBarRatCE108 1 = 1 := by
    unfold gammaBarRatCE108 gammaBarCENum108 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum
    norm_num
  linarith

theorem gammaBarRatCE108_pos_real {d : Nat} (h1 : 1 ≤ d) (h108 : d ≤ 108) :
    (0 : ℝ) < (gammaBarRatCE108 d : ℝ) := by
  have hge := gammaBarRatCE108_ge_one h1 h108
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE108 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE108 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE108 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE108_eq (n : Nat) :
    ((expLower6NumCE108 n : Rat) / (expLower6DenCE108 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE108 expLower6DenCE108 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE108Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 108 then
    decide (gammaBarCENum108 s * expLower6DenCE108 ^ 4 ≤ 100000 * expLower6NumCE108 (lnGbCENat108 s) ^ 4)
  else true

private theorem lnGbCE108Check_all : (List.range 109).all lnGbCE108Check = true := by decide

theorem lnGbCENat108_spec {s : Nat} (hs2 : 2 ≤ s) (hs108 : s ≤ 108) :
    Real.log (gammaBarRatCE108 s : ℝ) ≤ (lnGbCENat108 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE108Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE108Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 108 := ⟨hs2, hs108⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum108 s * expLower6DenCE108 ^ 4 ≤ 100000 * expLower6NumCE108 (lnGbCENat108 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE108 s ≤ (expLowerRat 7 ((lnGbCENat108 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE108_eq, div_pow]
    unfold gammaBarRatCE108
    have hden_pos : (0 : Rat) < (expLower6DenCE108 : Rat) ^ 4 := by
      unfold expLower6DenCE108; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat108 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat108 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE108_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat108 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat108 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat108 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat108 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE108 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat108 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE108 s : ℝ) ≤ Real.exp ((lnGbCENat108 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE108_pos_real (by omega) hs108)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 108`. -/
theorem ce_upperTriangular108 {d : Nat} (h1 : 1 ≤ d) (h108 : d ≤ 108)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE108 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h106 : d ≤ 106
  · have hEq : gammaBarRatCE108 d = gammaBarRatCE106 d := by
      unfold gammaBarRatCE108 gammaBarRatCE106 gammaBarCENum108; simp [h106]
    rw [hEq]
    exact ce_upperTriangular106 h1 h106 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum108 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd107 : 107 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_107 R hupper hdiag
      · exact ce_upperTriangular_108 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE108 d : ℝ) = (gammaBarCENum108 d : ℝ) / 100000 := by
      unfold gammaBarRatCE108; push_cast; rfl
    rwa [hcast]

end HermiteSVP.Bkz
