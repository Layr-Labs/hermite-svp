import Submission.BkzMath.ZubrilinaData59HighBase
import Submission.BkzMath.ZubrilinaData59HighS0
import Submission.BkzMath.ZubrilinaData59HighS1
import Submission.BkzMath.ZubrilinaData59HighS2
import Submission.BkzMath.ZubrilinaData59HighS3
import Submission.BkzMath.ZubrilinaData59HighS4
import Submission.BkzMath.ZubrilinaData59HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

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
  | _ + 26 => simp [zubCert_59] at hb

theorem zubBound_59
    (R : _root_.Matrix (Fin 59) (Fin 59) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 59, 0 < R i i) :
    ∃ v : Fin 59 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 59, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((803668 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 59, R i i ^ 2) ^ ((1 : ℝ) / (59 : ℝ)) :=
  checkZubCertI_sound_split zubCert_59 zubP_59 zubQ_59 803668 100000
    zubP_eq_59 zubQ_eq_59 zubMeta_ok_59 zubWP_ok_59 zubWQR_ok_59 zubWQL_ok_59 zubBins_ok_59
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData59High
