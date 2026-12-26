import Submission.BkzMath.ZubrilinaData38HighBase
import Submission.BkzMath.ZubrilinaData38HighS0
import Submission.BkzMath.ZubrilinaData38HighS1
import Submission.BkzMath.ZubrilinaData38HighS2
import Submission.BkzMath.ZubrilinaData38HighS3
import Submission.BkzMath.ZubrilinaData38HighS4
import Submission.BkzMath.ZubrilinaData38HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_38 : ∀ b, b < zubCert_38.gamNums.length → checkZubBinI zubCert_38 zubP_38 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_38_0
  | 1 => exact zubBin_ok_38_1
  | 2 => exact zubBin_ok_38_2
  | 3 => exact zubBin_ok_38_3
  | 4 => exact zubBin_ok_38_4
  | 5 => exact zubBin_ok_38_5
  | 6 => exact zubBin_ok_38_6
  | 7 => exact zubBin_ok_38_7
  | 8 => exact zubBin_ok_38_8
  | 9 => exact zubBin_ok_38_9
  | 10 => exact zubBin_ok_38_10
  | 11 => exact zubBin_ok_38_11
  | 12 => exact zubBin_ok_38_12
  | 13 => exact zubBin_ok_38_13
  | 14 => exact zubBin_ok_38_14
  | 15 => exact zubBin_ok_38_15
  | 16 => exact zubBin_ok_38_16
  | 17 => exact zubBin_ok_38_17
  | 18 => exact zubBin_ok_38_18
  | 19 => exact zubBin_ok_38_19
  | 20 => exact zubBin_ok_38_20
  | 21 => exact zubBin_ok_38_21
  | 22 => exact zubBin_ok_38_22
  | 23 => exact zubBin_ok_38_23
  | 24 => exact zubBin_ok_38_24
  | 25 => exact zubBin_ok_38_25
  | 26 => exact zubBin_ok_38_26
  | 27 => exact zubBin_ok_38_27
  | 28 => exact zubBin_ok_38_28
  | 29 => exact zubBin_ok_38_29
  | 30 => exact zubBin_ok_38_30
  | 31 => exact zubBin_ok_38_31
  | 32 => exact zubBin_ok_38_32
  | 33 => exact zubBin_ok_38_33
  | 34 => exact zubBin_ok_38_34
  | 35 => exact zubBin_ok_38_35
  | _ + 36 => simp [zubCert_38] at hb

theorem zubBound_38
    (R : _root_.Matrix (Fin 38) (Fin 38) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 38, 0 < R i i) :
    ∃ v : Fin 38 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 38, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((563313 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 38, R i i ^ 2) ^ ((1 : ℝ) / (38 : ℝ)) :=
  checkZubCertI_sound_split zubCert_38 zubP_38 zubQ_38 563313 100000
    zubP_eq_38 zubQ_eq_38 zubMeta_ok_38 zubWP_ok_38 zubWQR_ok_38 zubWQL_ok_38 zubBins_ok_38
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData38High
