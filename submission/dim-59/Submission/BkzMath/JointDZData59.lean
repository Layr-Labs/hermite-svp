import Submission.BkzMath.JointDZData59S0
import Submission.BkzMath.JointDZData59S1
import Submission.BkzMath.JointDZData59S2
import Submission.BkzMath.JointDZData59S3

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData59
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_59 : ∀ b, b < zubCert_59.gamNums.length → checkZubBinI zubCert_59 zubP_59 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_59_0
  | 1 => exact zubBin_ok_59_1
  | 2 => exact zubBin_ok_59_2
  | 3 => exact zubBin_ok_59_3
  | 4 => exact zubBin_ok_59_4
  | 5 => exact zubBin_ok_59_5
  | 6 => exact zubBin_ok_59_6
  | 7 => exact zubBin_ok_59_7
  | 8 => exact zubBin_ok_59_8
  | 9 => exact zubBin_ok_59_9
  | 10 => exact zubBin_ok_59_10
  | 11 => exact zubBin_ok_59_11
  | 12 => exact zubBin_ok_59_12
  | 13 => exact zubBin_ok_59_13
  | 14 => exact zubBin_ok_59_14
  | 15 => exact zubBin_ok_59_15
  | 16 => exact zubBin_ok_59_16
  | 17 => exact zubBin_ok_59_17
  | 18 => exact zubBin_ok_59_18
  | 19 => exact zubBin_ok_59_19
  | 20 => exact zubBin_ok_59_20
  | 21 => exact zubBin_ok_59_21
  | 22 => exact zubBin_ok_59_22
  | 23 => exact zubBin_ok_59_23
  | 24 => exact zubBin_ok_59_24
  | 25 => exact zubBin_ok_59_25
  | 26 => exact zubBin_ok_59_26
  | 27 => exact zubBin_ok_59_27
  | 28 => exact zubBin_ok_59_28
  | 29 => exact zubBin_ok_59_29
  | 30 => exact zubBin_ok_59_30
  | 31 => exact zubBin_ok_59_31
  | _ + 32 => simp [zubCert_59] at hb

theorem zubBound_59 (R : _root_.Matrix (Fin 59) (Fin 59) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 59 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 59, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((802921 : ℝ) / 100000) * (∏ i : Fin 59, R i i ^ 2) ^ ((1 : ℝ) / 59) :=
  checkZubCertI_sound_split zubCert_59 zubP_59 zubQ_59 802921 100000
    zubPQ_ok_59 zubPlen_ok_59 zubMeta_ok_59 zubWP_ok_59 zubWQR_ok_59 zubWQL_ok_59 zubBins_ok_59
    zubExtra_ok_59 zubCaps_ok_59 R hupper hdiag

end HermiteSVP.Bkz.JointDZData59
