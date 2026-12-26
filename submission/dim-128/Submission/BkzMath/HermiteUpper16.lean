import Submission.BkzMath.ExactHermite
import Submission.BkzMath.CohnElkiesData8
import Submission.BkzMath.CohnElkiesData1
import Submission.BkzMath.CohnElkiesData2
import Submission.BkzMath.CohnElkiesData3
import Submission.BkzMath.Ce19
import Submission.BkzMath.Ce20
import Submission.BkzMath.Ce23
import Submission.BkzMath.Ce24
import Submission.BkzMath.CohnElkiesData36

/-!
# Fast Modular Upper-Triangular Hermite Constant Bounds (`d = 1..36`)

Exports `hermiteNumCE16`, `hermiteBoundCE16`, `hermiteBoundCE16_pos`, and the unified
upper-triangular short-vector theorem `hermiteUpperTriangular16` for all `1 ≤ d ≤ 36`:
- `d = 1`: exact (`γ_1 = 1`),
- `d = 2..4`: `ExactHermite` (`γ_2 = 2/√3`, `γ_3 = 2^{1/3}`, `γ_4 = √2`),
- `d = 5..7, 9..15`: fast `CohnElkiesData1` SOS certificates,
- `d = 8`: `CohnElkiesData8` (`k = 25` Laguerre×Gaussian SOS certificate, `√γ_8 ≤ 1.4144`),
- `d = 16..18, 21..22, 25..27`: fast `CohnElkiesData2` SOS certificates,
- `d = 19, 20, 23, 24`: tight high-degree clean-room Cohn–Elkies SOS certificates (`Ce19`, `Ce20`, `Ce23`, `Ce24`),
- `d = 28..33, 35`: fast `CohnElkiesData3` SOS certificates,
- `d = 34, 36`: tight high-degree clean-room Cohn–Elkies SOS certificates (`CohnElkiesData36`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.Bkz.HermiteUpper16

open HermiteSVP.Bkz.ExactHermite
open HermiteSVP.Bkz.CohnElkiesData8

/-- Strict rational upper bound on `√γ_d` for `1 ≤ d ≤ 36`, stored as `num / 10000`. -/
def hermiteNumCE16 : ℕ → ℕ
  | 1 => 10000
  | 2 => 10746
  | 3 => 11225
  | 4 => 11893
  | 5 => 12619
  | 6 => 13157
  | 7 => 13665
  | 8 => 14144
  | 9 => 14610
  | 10 => 15052
  | 11 => 15475
  | 12 => 15885
  | 13 => 16282
  | 14 => 16666
  | 15 => 17040
  | 16 => 17404
  | 17 => 17758
  | 18 => 18104
  | 19 => 18429
  | 20 => 18757
  | 21 => 19087
  | 22 => 19403
  | 23 => 19701
  | 24 => 20003
  | 25 => 20318
  | 26 => 20613
  | 27 => 20903
  | 28 => 21188
  | 29 => 21454
  | 30 => 21732
  | 31 => 22002
  | 32 => 22270
  | 33 => 22535
  | 34 => 22796
  | 35 => 23057
  | 36 => 23270
  | _ => 25000

/-- Rational upper bound `√γ_d ≤ hermiteBoundCE16 d` for `1 ≤ d ≤ 36`. -/
def hermiteBoundCE16 (d : ℕ) : ℚ := (hermiteNumCE16 d : ℚ) / 10000

theorem hermiteBoundCE16_pos (d : ℕ) : (0 : ℝ) < (hermiteBoundCE16 d : ℝ) := by
  have hQ : (0 : ℚ) < hermiteBoundCE16 d := by
    unfold hermiteBoundCE16
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
    | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 =>
      norm_num [hermiteNumCE16]
    | _ + 37 => norm_num [hermiteNumCE16]
  exact_mod_cast hQ

private theorem ceBound_1 (R : Matrix (Fin 1) (Fin 1) ℝ)
    (_hupper : R.IsUpperTriangular) (_hdiag : ∀ i : Fin 1, 0 < R i i) :
    ∃ v : Fin 1 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 1, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (1 : ℝ) * (∏ i : Fin 1, R i i ^ 2) ^ ((1 : ℝ) / (1 : ℝ)) := by
  refine ⟨fun _ => 1, fun h => by have := congrFun h 0; simp at this, ?_⟩
  simp

private theorem lift_upper {d : ℕ} {γ : ℝ} (c : ℝ)
    (hce : ∀ (R : Matrix (Fin d) (Fin d) ℝ),
      R.IsUpperTriangular → (∀ i : Fin d, 0 < R i i) →
      ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          γ * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)))
    (hγc : γ ≤ c ^ 2)
    (R : Matrix (Fin d) (Fin d) ℝ) (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        c ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  obtain ⟨v, hv, hle⟩ := hce R hupper hdiag
  exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right hγc
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _))⟩

/-- Unified upper-triangular short-vector bound for every `1 ≤ d ≤ 36`. -/
theorem hermiteUpperTriangular16 {d : ℕ} (hd1 : 1 ≤ d) (hd36 : d ≤ 36)
    (R : Matrix (Fin d) (Fin d) ℝ) (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (hermiteBoundCE16 d : ℝ) ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  match d with
  | 0 => omega
  | 1 => exact lift_upper _ ceBound_1 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 2 => exact lift_upper _ exactHermite_2_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 3 => exact lift_upper _ exactHermite_3_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 4 => exact lift_upper _ exactHermite_4_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 5 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_5 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 6 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_6 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 7 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_7 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 8 => exact lift_upper _ ceBound_8 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 9 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_9 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 10 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_10 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 11 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_11 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 12 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_12 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 13 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_13 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 14 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_14 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 15 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData1.ceBound_15 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 16 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_16 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 17 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_17 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 18 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_18 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 19 => exact lift_upper _ HermiteSVP.Bkz.Ce19.ceBound_19 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 20 => exact lift_upper _ HermiteSVP.Bkz.Ce20.ceBound_20 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 21 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_21 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 22 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_22 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 23 => exact lift_upper _ HermiteSVP.Bkz.Ce23.ceBound_23 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 24 => exact lift_upper _ HermiteSVP.Bkz.Ce24.ceBound_24 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 25 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_25 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 26 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_26 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 27 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData2.ceBound_27 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 28 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_28 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 29 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_29 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 30 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_30 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 31 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_31 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 32 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_32 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 33 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_33 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 34 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData36.ceBound_34 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 35 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData3.ceBound_35 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 36 => exact lift_upper _ HermiteSVP.Bkz.CohnElkiesData36.ceBound_36 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | _ + 37 => omega

end HermiteSVP.Bkz.HermiteUpper16
