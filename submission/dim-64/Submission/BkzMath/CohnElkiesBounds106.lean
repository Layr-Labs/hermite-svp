import Submission.BkzMath.CohnElkiesBounds96
import Submission.BkzMath.CohnElkiesData11
import Submission.BkzMath.CohnElkiesData12

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 106` (Pure-Integer Odd+Even SOS Certificates)

Extends `CohnElkiesBounds96` (`d = 1..96`) with 10 newly verified pure-integer SOS
certificates `d = 97..106` (`CohnElkiesData11..12`), providing:
1. `gammaBarCENum106`, `gammaBarRatCE106`, `lnGbCENat106`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular106` for all `1 ≤ d ≤ 106`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum106 : Nat → Nat
  | d =>
    if d ≤ 96 then gammaBarCENum96 d
    else match d with
      | 97 => 1249302 | 98 => 1261544 | 99 => 1274020 | 100 => 1286661
      | 101 => 1299424 | 102 => 1312282 | 103 => 1325218 | 104 => 1338219
      | 105 => 1351279 | 106 => 1364392
      | _ => 0

def gammaBarRatCE106 (d : Nat) : Rat :=
  if d ≤ 96 then gammaBarRatCE96 d else (gammaBarCENum106 d : Rat) / 100000

def lnGbCENat106 : Nat → Nat
  | d =>
    if d ≤ 96 then lnGbCENat96 d
    else match d with
      | 97 => 42365632 | 98 => 42529240 | 99 => 42694351 | 100 => 42860004
      | 101 => 43025614 | 102 => 43190819 | 103 => 43355402 | 104 => 43519201
      | 105 => 43682149 | 106 => 43844181
      | _ => 0

private def gammaBarCENum106StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 106 then decide (gammaBarCENum106 s ≤ gammaBarCENum106 (s + 1)) else true

private theorem gammaBarCENum106_step_all :
    (List.range 107).all gammaBarCENum106StepCheck = true := by decide

theorem gammaBarRatCE106_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 106) :
    gammaBarRatCE106 a ≤ gammaBarRatCE106 b := by
  have hnat : ∀ x y, 1 ≤ x → x ≤ y → y ≤ 106 → gammaBarCENum106 x ≤ gammaBarCENum106 y := by
    intro x y hx hxy hy
    have hstep : ∀ k, x + k ≤ 106 → gammaBarCENum106 x ≤ gammaBarCENum106 (x + k) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hle
        have h1 := ih (by omega)
        have hchk := List.all_eq_true.mp gammaBarCENum106_step_all (x + k) (List.mem_range.mpr (by omega))
        unfold gammaBarCENum106StepCheck at hchk
        have hcond : 1 ≤ x + k ∧ x + k < 106 := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hchk
        exact h1.trans (of_decide_eq_true hchk)
    simpa [Nat.add_sub_of_le hxy] using hstep (y - x) (by omega)
  by_cases hb96 : b ≤ 96
  · have ha96 : a ≤ 96 := by omega
    unfold gammaBarRatCE106; simp only [ha96, hb96, ↓reduceIte]
    exact gammaBarRatCE96_mono ha hab hb96
  · by_cases ha96 : a ≤ 96
    · have hle96 : gammaBarRatCE96 a ≤ gammaBarRatCE96 96 := gammaBarRatCE96_mono ha ha96 le_rfl
      have h97b : gammaBarCENum106 97 ≤ gammaBarCENum106 b := hnat 97 b (by omega) (by omega) hb
      have h97 : gammaBarCENum106 97 = 1249302 := rfl
      unfold gammaBarRatCE106; simp only [ha96, hb96, ↓reduceIte]
      have h96_97 : gammaBarRatCE96 96 ≤ (1249302 : Rat) / 100000 := by
        unfold gammaBarRatCE96 gammaBarCENum96; norm_num
      have hq : (1249302 : Rat) / 100000 ≤ (gammaBarCENum106 b : Rat) / 100000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (h97.symm.trans_le h97b)) (by norm_num)
      exact (hle96.trans h96_97).trans hq
    · unfold gammaBarRatCE106; simp only [ha96, hb96, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnat a b ha hab hb) (by norm_num)

theorem gammaBarRatCE106_ge_one {d : Nat} (h1 : 1 ≤ d) (h106 : d ≤ 106) :
    (1 : Rat) ≤ gammaBarRatCE106 d := by
  have h1le := gammaBarRatCE106_mono le_rfl h1 h106
  have h1eq : gammaBarRatCE106 1 = 1 := by
    unfold gammaBarRatCE106 gammaBarRatCE96 gammaBarRatCE64 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE106_pos_real {d : Nat} (h1 : 1 ≤ d) (h106 : d ≤ 106) :
    (0 : ℝ) < (gammaBarRatCE106 d : ℝ) := by
  have hge := gammaBarRatCE106_ge_one h1 h106
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE106 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE106 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE106 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE106_eq (n : Nat) :
    ((expLower6NumCE106 n : Rat) / (expLower6DenCE106 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE106 expLower6DenCE106 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE106Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 106 then
    decide (gammaBarCENum106 s * expLower6DenCE106 ^ 4 ≤ 100000 * expLower6NumCE106 (lnGbCENat106 s) ^ 4)
  else true

private theorem lnGbCE106Check_all : (List.range 107).all lnGbCE106Check = true := by decide

theorem lnGbCENat106_spec {s : Nat} (hs2 : 2 ≤ s) (hs106 : s ≤ 106) :
    Real.log (gammaBarRatCE106 s : ℝ) ≤ (lnGbCENat106 s : ℝ) / 16777216 := by
  by_cases hs96 : s ≤ 96
  · have hEq : gammaBarRatCE106 s = gammaBarRatCE96 s := by unfold gammaBarRatCE106; simp [hs96]
    have hLn : lnGbCENat106 s = lnGbCENat96 s := by unfold lnGbCENat106; simp [hs96]
    rw [hEq, hLn]
    exact lnGbCENat96_spec hs2 hs96
  · have hchk := List.all_eq_true.mp lnGbCE106Check_all s (List.mem_range.mpr (by omega))
    unfold lnGbCE106Check at hchk
    have hcond : 2 ≤ s ∧ s ≤ 106 := ⟨hs2, hs106⟩
    simp only [hcond, and_self, ↓reduceIte] at hchk
    have hnat : gammaBarCENum106 s * expLower6DenCE106 ^ 4 ≤ 100000 * expLower6NumCE106 (lnGbCENat106 s) ^ 4 :=
      of_decide_eq_true hchk
    have hQ : gammaBarRatCE106 s ≤ (expLowerRat 7 ((lnGbCENat106 s : Rat) / 67108864)) ^ 4 := by
      rw [← expLower6CE106_eq, div_pow]
      unfold gammaBarRatCE106; simp only [hs96, ↓reduceIte]
      have hden_pos : (0 : Rat) < (expLower6DenCE106 : Rat) ^ 4 := by
        unfold expLower6DenCE106; positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
      exact_mod_cast hnat
    have hy_nn : (0 : Rat) ≤ (lnGbCENat106 s : Rat) / 67108864 := by positivity
    have hlow := expLowerRat_le_exp hy_nn 7
    have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat106 s : Rat) / 67108864) : ℝ) := by
      rw [← expLower6CE106_eq]; positivity
    have hpow : ((expLowerRat 7 ((lnGbCENat106 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
        (Real.exp (((lnGbCENat106 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlow_nn hlow 4
    have hexp4 : (Real.exp (((lnGbCENat106 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
        Real.exp ((lnGbCENat106 s : ℝ) / 16777216) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hQR : (gammaBarRatCE106 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat106 s : Rat) / 67108864) : ℝ)) ^ 4 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_pow] using hc
    have hle : (gammaBarRatCE106 s : ℝ) ≤ Real.exp ((lnGbCENat106 s : ℝ) / 16777216) :=
      (hQR.trans hpow).trans_eq hexp4
    exact (Real.log_le_iff_le_exp (gammaBarRatCE106_pos_real (by omega) hs106)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 106`. -/
theorem ce_upperTriangular106 {d : Nat} (h1 : 1 ≤ d) (h106 : d ≤ 106)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE106 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h96 : d ≤ 96
  · have hEq : gammaBarRatCE106 d = gammaBarRatCE96 d := by
      unfold gammaBarRatCE106; simp [h96]
    rw [hEq]
    exact ce_upperTriangular96 h1 h96 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum106 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd97 : 97 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_97 R hupper hdiag
      · exact ce_upperTriangular_98 R hupper hdiag
      · exact ce_upperTriangular_99 R hupper hdiag
      · exact ce_upperTriangular_100 R hupper hdiag
      · exact ce_upperTriangular_101 R hupper hdiag
      · exact ce_upperTriangular_102 R hupper hdiag
      · exact ce_upperTriangular_103 R hupper hdiag
      · exact ce_upperTriangular_104 R hupper hdiag
      · exact ce_upperTriangular_105 R hupper hdiag
      · exact ce_upperTriangular_106 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE106 d : ℝ) = (gammaBarCENum106 d : ℝ) / 100000 := by
      unfold gammaBarRatCE106; simp [h96]
    rwa [hcast]

end HermiteSVP.Bkz
