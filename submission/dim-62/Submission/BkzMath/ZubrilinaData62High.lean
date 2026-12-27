import Submission.BkzMath.ZubrilinaData62HighBase
import Submission.BkzMath.ZubrilinaData62HighS0
import Submission.BkzMath.ZubrilinaData62HighS1
import Submission.BkzMath.ZubrilinaData62HighS2
import Submission.BkzMath.ZubrilinaData62HighS3
import Submission.BkzMath.ZubrilinaData62HighS4
import Submission.BkzMath.ZubrilinaData62HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_62 : ∀ b, b < zubCert_62.gamNums.length → checkZubBinI zubCert_62 zubP_62 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_62_0
  | 1 => exact zubBin_ok_62_1
  | 2 => exact zubBin_ok_62_2
  | 3 => exact zubBin_ok_62_3
  | 4 => exact zubBin_ok_62_4
  | 5 => exact zubBin_ok_62_5
  | 6 => exact zubBin_ok_62_6
  | 7 => exact zubBin_ok_62_7
  | 8 => exact zubBin_ok_62_8
  | 9 => exact zubBin_ok_62_9
  | 10 => exact zubBin_ok_62_10
  | 11 => exact zubBin_ok_62_11
  | 12 => exact zubBin_ok_62_12
  | 13 => exact zubBin_ok_62_13
  | 14 => exact zubBin_ok_62_14
  | 15 => exact zubBin_ok_62_15
  | 16 => exact zubBin_ok_62_16
  | 17 => exact zubBin_ok_62_17
  | 18 => exact zubBin_ok_62_18
  | 19 => exact zubBin_ok_62_19
  | 20 => exact zubBin_ok_62_20
  | 21 => exact zubBin_ok_62_21
  | 22 => exact zubBin_ok_62_22
  | 23 => exact zubBin_ok_62_23
  | 24 => exact zubBin_ok_62_24
  | 25 => exact zubBin_ok_62_25
  | _ + 26 => simp [zubCert_62] at hb

theorem zubBound_62
    (R : _root_.Matrix (Fin 62) (Fin 62) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 62, 0 < R i i) :
    ∃ v : Fin 62 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 62, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((837278 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 62, R i i ^ 2) ^ ((1 : ℝ) / (62 : ℝ)) :=
  checkZubCertI_sound_split zubCert_62 zubP_62 zubQ_62 837278 100000
    zubP_eq_62 zubQ_eq_62 zubMeta_ok_62 zubWP_ok_62 zubWQR_ok_62 zubWQL_ok_62 zubBins_ok_62
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData62High
