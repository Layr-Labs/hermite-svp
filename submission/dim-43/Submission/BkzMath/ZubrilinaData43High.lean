import Submission.BkzMath.ZubrilinaData43HighBase
import Submission.BkzMath.ZubrilinaData43HighS0
import Submission.BkzMath.ZubrilinaData43HighS1
import Submission.BkzMath.ZubrilinaData43HighS2
import Submission.BkzMath.ZubrilinaData43HighS3
import Submission.BkzMath.ZubrilinaData43HighS4
import Submission.BkzMath.ZubrilinaData43HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_43 : ∀ b, b < zubCert_43.gamNums.length → checkZubBinI zubCert_43 zubP_43 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_43_0
  | 1 => exact zubBin_ok_43_1
  | 2 => exact zubBin_ok_43_2
  | 3 => exact zubBin_ok_43_3
  | 4 => exact zubBin_ok_43_4
  | 5 => exact zubBin_ok_43_5
  | 6 => exact zubBin_ok_43_6
  | 7 => exact zubBin_ok_43_7
  | 8 => exact zubBin_ok_43_8
  | 9 => exact zubBin_ok_43_9
  | 10 => exact zubBin_ok_43_10
  | 11 => exact zubBin_ok_43_11
  | 12 => exact zubBin_ok_43_12
  | 13 => exact zubBin_ok_43_13
  | 14 => exact zubBin_ok_43_14
  | 15 => exact zubBin_ok_43_15
  | 16 => exact zubBin_ok_43_16
  | 17 => exact zubBin_ok_43_17
  | 18 => exact zubBin_ok_43_18
  | 19 => exact zubBin_ok_43_19
  | 20 => exact zubBin_ok_43_20
  | 21 => exact zubBin_ok_43_21
  | 22 => exact zubBin_ok_43_22
  | 23 => exact zubBin_ok_43_23
  | 24 => exact zubBin_ok_43_24
  | 25 => exact zubBin_ok_43_25
  | 26 => exact zubBin_ok_43_26
  | 27 => exact zubBin_ok_43_27
  | 28 => exact zubBin_ok_43_28
  | 29 => exact zubBin_ok_43_29
  | _ + 30 => simp [zubCert_43] at hb

theorem zubBound_43
    (R : _root_.Matrix (Fin 43) (Fin 43) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 43, 0 < R i i) :
    ∃ v : Fin 43 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 43, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((621983 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 43, R i i ^ 2) ^ ((1 : ℝ) / (43 : ℝ)) :=
  checkZubCertI_sound_split zubCert_43 zubP_43 zubQ_43 621983 100000
    zubP_eq_43 zubQ_eq_43 zubMeta_ok_43 zubWP_ok_43 zubWQR_ok_43 zubWQL_ok_43 zubBins_ok_43
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData43High
