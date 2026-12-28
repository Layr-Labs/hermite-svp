import Submission.BkzMath.JointDZData54T0_0
import Submission.BkzMath.JointDZData54T0_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_54 : ∀ b, b < zubCert_54.gamNums.length → checkZubBinI zubCert_54 zubP_54 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_54_0
  | 1 => exact zubBin_ok_54_1
  | 2 => exact zubBin_ok_54_2
  | 3 => exact zubBin_ok_54_3
  | 4 => exact zubBin_ok_54_4
  | 5 => exact zubBin_ok_54_5
  | 6 => exact zubBin_ok_54_6
  | 7 => exact zubBin_ok_54_7
  | 8 => exact zubBin_ok_54_8
  | 9 => exact zubBin_ok_54_9
  | 10 => exact zubBin_ok_54_10
  | 11 => exact zubBin_ok_54_11
  | 12 => exact zubBin_ok_54_12
  | 13 => exact zubBin_ok_54_13
  | 14 => exact zubBin_ok_54_14
  | 15 => exact zubBin_ok_54_15
  | 16 => exact zubBin_ok_54_16
  | 17 => exact zubBin_ok_54_17
  | 18 => exact zubBin_ok_54_18
  | 19 => exact zubBin_ok_54_19
  | 20 => exact zubBin_ok_54_20
  | 21 => exact zubBin_ok_54_21
  | 22 => exact zubBin_ok_54_22
  | 23 => exact zubBin_ok_54_23
  | 24 => exact zubBin_ok_54_24
  | 25 => exact zubBin_ok_54_25
  | 26 => exact zubBin_ok_54_26
  | 27 => exact zubBin_ok_54_27
  | 28 => exact zubBin_ok_54_28
  | 29 => exact zubBin_ok_54_29
  | 30 => exact zubBin_ok_54_30
  | 31 => exact zubBin_ok_54_31
  | 32 => exact zubBin_ok_54_32
  | 33 => exact zubBin_ok_54_33
  | 34 => exact zubBin_ok_54_34
  | _ + 35 => simp [zubCert_54] at hb

theorem zubBound_54 (R : _root_.Matrix (Fin 54) (Fin 54) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 54 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 54, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((746289 : ℝ) / 100000) * (∏ i : Fin 54, R i i ^ 2) ^ ((1 : ℝ) / 54) :=
  checkZubCertI_sound_split zubCert_54 zubP_54 zubQ_54 746289 100000
    zubPQ_ok_54 zubPlen_ok_54 zubMeta_ok_54 zubWP_ok_54 zubWQR_ok_54 zubWQL_ok_54 zubBins_ok_54
    zubExtra_ok_54 zubCaps_ok_54 R hupper hdiag

end HermiteSVP.Bkz.JointDZData54
