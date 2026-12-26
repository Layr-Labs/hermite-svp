import Submission.BkzMath.ZubrilinaData33HighBase
import Submission.BkzMath.ZubrilinaData33HighS0
import Submission.BkzMath.ZubrilinaData33HighS1
import Submission.BkzMath.ZubrilinaData33HighS2
import Submission.BkzMath.ZubrilinaData33HighS3
import Submission.BkzMath.ZubrilinaData33HighS4
import Submission.BkzMath.ZubrilinaData33HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_33 : ∀ b, b < zubCert_33.gamNums.length → checkZubBinI zubCert_33 zubP_33 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_33_0
  | 1 => exact zubBin_ok_33_1
  | 2 => exact zubBin_ok_33_2
  | 3 => exact zubBin_ok_33_3
  | 4 => exact zubBin_ok_33_4
  | 5 => exact zubBin_ok_33_5
  | 6 => exact zubBin_ok_33_6
  | 7 => exact zubBin_ok_33_7
  | 8 => exact zubBin_ok_33_8
  | 9 => exact zubBin_ok_33_9
  | 10 => exact zubBin_ok_33_10
  | 11 => exact zubBin_ok_33_11
  | 12 => exact zubBin_ok_33_12
  | 13 => exact zubBin_ok_33_13
  | 14 => exact zubBin_ok_33_14
  | 15 => exact zubBin_ok_33_15
  | 16 => exact zubBin_ok_33_16
  | 17 => exact zubBin_ok_33_17
  | 18 => exact zubBin_ok_33_18
  | 19 => exact zubBin_ok_33_19
  | 20 => exact zubBin_ok_33_20
  | 21 => exact zubBin_ok_33_21
  | 22 => exact zubBin_ok_33_22
  | 23 => exact zubBin_ok_33_23
  | 24 => exact zubBin_ok_33_24
  | 25 => exact zubBin_ok_33_25
  | 26 => exact zubBin_ok_33_26
  | 27 => exact zubBin_ok_33_27
  | 28 => exact zubBin_ok_33_28
  | 29 => exact zubBin_ok_33_29
  | _ + 30 => simp [zubCert_33] at hb

theorem zubBound_33
    (R : _root_.Matrix (Fin 33) (Fin 33) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 33, 0 < R i i) :
    ∃ v : Fin 33 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 33, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((501347 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 33, R i i ^ 2) ^ ((1 : ℝ) / (33 : ℝ)) :=
  checkZubCertI_sound_split zubCert_33 zubP_33 zubQ_33 501347 100000
    zubP_eq_33 zubQ_eq_33 zubMeta_ok_33 zubWP_ok_33 zubWQR_ok_33 zubWQL_ok_33 zubBins_ok_33
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData33High
