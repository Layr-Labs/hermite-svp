import Submission.BkzMath.ZubrilinaData55HighBase
import Submission.BkzMath.ZubrilinaData55HighS0
import Submission.BkzMath.ZubrilinaData55HighS1
import Submission.BkzMath.ZubrilinaData55HighS2
import Submission.BkzMath.ZubrilinaData55HighS3
import Submission.BkzMath.ZubrilinaData55HighS4
import Submission.BkzMath.ZubrilinaData55HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_55 : ∀ b, b < zubCert_55.gamNums.length → checkZubBinI zubCert_55 zubP_55 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_55_0
  | 1 => exact zubBin_ok_55_1
  | 2 => exact zubBin_ok_55_2
  | 3 => exact zubBin_ok_55_3
  | 4 => exact zubBin_ok_55_4
  | 5 => exact zubBin_ok_55_5
  | 6 => exact zubBin_ok_55_6
  | 7 => exact zubBin_ok_55_7
  | 8 => exact zubBin_ok_55_8
  | 9 => exact zubBin_ok_55_9
  | 10 => exact zubBin_ok_55_10
  | 11 => exact zubBin_ok_55_11
  | 12 => exact zubBin_ok_55_12
  | 13 => exact zubBin_ok_55_13
  | 14 => exact zubBin_ok_55_14
  | 15 => exact zubBin_ok_55_15
  | 16 => exact zubBin_ok_55_16
  | 17 => exact zubBin_ok_55_17
  | 18 => exact zubBin_ok_55_18
  | 19 => exact zubBin_ok_55_19
  | 20 => exact zubBin_ok_55_20
  | 21 => exact zubBin_ok_55_21
  | 22 => exact zubBin_ok_55_22
  | 23 => exact zubBin_ok_55_23
  | 24 => exact zubBin_ok_55_24
  | 25 => exact zubBin_ok_55_25
  | _ + 26 => simp [zubCert_55] at hb

theorem zubBound_55
    (R : _root_.Matrix (Fin 55) (Fin 55) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 55, 0 < R i i) :
    ∃ v : Fin 55 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 55, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((758393 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 55, R i i ^ 2) ^ ((1 : ℝ) / (55 : ℝ)) :=
  checkZubCertI_sound_split zubCert_55 zubP_55 zubQ_55 758393 100000
    zubP_eq_55 zubQ_eq_55 zubMeta_ok_55 zubWP_ok_55 zubWQR_ok_55 zubWQL_ok_55 zubBins_ok_55
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData55High
