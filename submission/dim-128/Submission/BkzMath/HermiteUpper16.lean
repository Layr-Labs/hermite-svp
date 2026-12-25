import Submission.BkzMath.ExactHermite
import Submission.BkzMath.CohnElkiesData8
import Submission.BkzMath.ZubrilinaDataA
import Submission.BkzMath.ZubrilinaDataB
import Submission.BkzMath.CohnElkiesData1728

/-!
# Modular Upper-Triangular Hermite Constant Bounds (`d = 1..28`)

Exports `hermiteNumCE16`, `hermiteBoundCE16`, `hermiteBoundCE16_pos`, and the unified
upper-triangular short-vector theorem `hermiteUpperTriangular16` for all `1 ≤ d ≤ 28`:
- `d = 1`: exact (`γ_1 = 1`),
- `d = 2..4`: `ExactHermite` (`γ_2 = 2/√3`, `γ_3 = 2^{1/3}`, `γ_4 = √2`),
- `d = 5..7, 9..16`: `ZubrilinaDataA/B` (`arXiv:2610.35830` SOS certificates, `√γ_16 ≤ 1.7094`),
- `d = 8`: `CohnElkiesData8` (`k = 25` Laguerre×Gaussian SOS certificate, `√γ_8 ≤ 1.4144`),
- `d = 17..28`: `CohnElkiesData1728` (clean-room Cohn–Elkies SOS certificates).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.Bkz.HermiteUpper16

open HermiteSVP.Bkz.ExactHermite
open HermiteSVP.Bkz.CohnElkiesData8
open HermiteSVP.Bkz.ZubrilinaDataA
open HermiteSVP.Bkz.ZubrilinaDataB
open HermiteSVP.Bkz.CohnElkiesData

/-- Strict rational upper bound on `√γ_d` for `1 ≤ d ≤ 20`, stored as `num / 10000`. -/
def hermiteNumCE16 : ℕ → ℕ
  | 1 => 10000
  | 2 => 10746
  | 3 => 11225
  | 4 => 11893
  | 5 => 12551
  | 6 => 13115
  | 7 => 13651
  | 8 => 14144
  | 9 => 14542
  | 10 => 14905
  | 11 => 15267
  | 12 => 15629
  | 13 => 15994
  | 14 => 16358
  | 15 => 16725
  | 16 => 17094
  | 17 => 17758
  | 18 => 18104
  | 19 => 18435
  | 20 => 18764
  | 21 => 19087
  | 22 => 19403
  | 23 => 19714
  | 24 => 20019
  | 25 => 20318
  | 26 => 20613
  | 27 => 20903
  | 28 => 21188
  | _ => 22000

/-- Rational upper bound `√γ_d ≤ hermiteBoundCE16 d` for `1 ≤ d ≤ 28`. -/
def hermiteBoundCE16 (d : ℕ) : ℚ := (hermiteNumCE16 d : ℚ) / 10000

theorem hermiteBoundCE16_pos (d : ℕ) : (0 : ℝ) < (hermiteBoundCE16 d : ℝ) := by
  have hQ : (0 : ℚ) < hermiteBoundCE16 d := by
    unfold hermiteBoundCE16
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
    | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
      norm_num [hermiteNumCE16]
    | _ + 29 => norm_num [hermiteNumCE16]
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

/-- Unified upper-triangular short-vector bound for every `1 ≤ d ≤ 28`. -/
theorem hermiteUpperTriangular16 {d : ℕ} (hd1 : 1 ≤ d) (hd16 : d ≤ 28)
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
  | 5 => exact lift_upper _ zubBound_5 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 6 => exact lift_upper _ zubBound_6 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 7 => exact lift_upper _ zubBound_7 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 8 => exact lift_upper _ ceBound_8 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 9 => exact lift_upper _ zubBound_9 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 10 => exact lift_upper _ zubBound_10 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 11 => exact lift_upper _ zubBound_11 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 12 => exact lift_upper _ zubBound_12 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 13 => exact lift_upper _ zubBound_13 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 14 => exact lift_upper _ zubBound_14 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 15 => exact lift_upper _ zubBound_15 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 16 => exact lift_upper _ zubBound_16 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 17 => exact lift_upper _ ceBound_17 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 18 => exact lift_upper _ ceBound_18 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 19 => exact lift_upper _ ceBound_19 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 20 => exact lift_upper _ ceBound_20 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 21 => exact lift_upper _ ceBound_21 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 22 => exact lift_upper _ ceBound_22 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 23 => exact lift_upper _ ceBound_23 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 24 => exact lift_upper _ ceBound_24 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 25 => exact lift_upper _ ceBound_25 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 26 => exact lift_upper _ ceBound_26 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 27 => exact lift_upper _ ceBound_27 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | 28 => exact lift_upper _ ceBound_28 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num) R hupper hdiag
  | _ + 29 => omega

end HermiteSVP.Bkz.HermiteUpper16
