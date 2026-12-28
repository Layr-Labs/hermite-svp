import Submission.BkzMath.JointDZData60S0
import Submission.BkzMath.JointDZData60S1
import Submission.BkzMath.JointDZData60S2
import Submission.BkzMath.JointDZData60S3

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData60
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_60 : ∀ b, b < zubCert_60.gamNums.length → checkZubBinI zubCert_60 zubP_60 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_60_0
  | 1 => exact zubBin_ok_60_1
  | 2 => exact zubBin_ok_60_2
  | 3 => exact zubBin_ok_60_3
  | 4 => exact zubBin_ok_60_4
  | 5 => exact zubBin_ok_60_5
  | 6 => exact zubBin_ok_60_6
  | 7 => exact zubBin_ok_60_7
  | 8 => exact zubBin_ok_60_8
  | 9 => exact zubBin_ok_60_9
  | 10 => exact zubBin_ok_60_10
  | 11 => exact zubBin_ok_60_11
  | 12 => exact zubBin_ok_60_12
  | 13 => exact zubBin_ok_60_13
  | 14 => exact zubBin_ok_60_14
  | 15 => exact zubBin_ok_60_15
  | 16 => exact zubBin_ok_60_16
  | 17 => exact zubBin_ok_60_17
  | 18 => exact zubBin_ok_60_18
  | 19 => exact zubBin_ok_60_19
  | 20 => exact zubBin_ok_60_20
  | 21 => exact zubBin_ok_60_21
  | 22 => exact zubBin_ok_60_22
  | 23 => exact zubBin_ok_60_23
  | 24 => exact zubBin_ok_60_24
  | 25 => exact zubBin_ok_60_25
  | 26 => exact zubBin_ok_60_26
  | 27 => exact zubBin_ok_60_27
  | 28 => exact zubBin_ok_60_28
  | 29 => exact zubBin_ok_60_29
  | 30 => exact zubBin_ok_60_30
  | 31 => exact zubBin_ok_60_31
  | _ + 32 => simp [zubCert_60] at hb

theorem zubBound_60 (R : _root_.Matrix (Fin 60) (Fin 60) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 60 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 60, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((814296 : ℝ) / 100000) * (∏ i : Fin 60, R i i ^ 2) ^ ((1 : ℝ) / 60) :=
  checkZubCertI_sound_split zubCert_60 zubP_60 zubQ_60 814296 100000
    zubPQ_ok_60 zubPlen_ok_60 zubMeta_ok_60 zubWP_ok_60 zubWQR_ok_60 zubWQL_ok_60 zubBins_ok_60
    zubExtra_ok_60 zubCaps_ok_60 R hupper hdiag

end HermiteSVP.Bkz.JointDZData60
