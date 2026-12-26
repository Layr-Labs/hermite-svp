import Submission.BkzMath.ZubrilinaData41HighBase
import Submission.BkzMath.ZubrilinaData41HighS0
import Submission.BkzMath.ZubrilinaData41HighS1
import Submission.BkzMath.ZubrilinaData41HighS2
import Submission.BkzMath.ZubrilinaData41HighS3
import Submission.BkzMath.ZubrilinaData41HighS4
import Submission.BkzMath.ZubrilinaData41HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_41 : ∀ b, b < zubCert_41.gamNums.length → checkZubBinI zubCert_41 zubP_41 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_41_0
  | 1 => exact zubBin_ok_41_1
  | 2 => exact zubBin_ok_41_2
  | 3 => exact zubBin_ok_41_3
  | 4 => exact zubBin_ok_41_4
  | 5 => exact zubBin_ok_41_5
  | 6 => exact zubBin_ok_41_6
  | 7 => exact zubBin_ok_41_7
  | 8 => exact zubBin_ok_41_8
  | 9 => exact zubBin_ok_41_9
  | 10 => exact zubBin_ok_41_10
  | 11 => exact zubBin_ok_41_11
  | 12 => exact zubBin_ok_41_12
  | 13 => exact zubBin_ok_41_13
  | 14 => exact zubBin_ok_41_14
  | 15 => exact zubBin_ok_41_15
  | 16 => exact zubBin_ok_41_16
  | 17 => exact zubBin_ok_41_17
  | 18 => exact zubBin_ok_41_18
  | 19 => exact zubBin_ok_41_19
  | 20 => exact zubBin_ok_41_20
  | 21 => exact zubBin_ok_41_21
  | 22 => exact zubBin_ok_41_22
  | 23 => exact zubBin_ok_41_23
  | 24 => exact zubBin_ok_41_24
  | 25 => exact zubBin_ok_41_25
  | 26 => exact zubBin_ok_41_26
  | 27 => exact zubBin_ok_41_27
  | 28 => exact zubBin_ok_41_28
  | 29 => exact zubBin_ok_41_29
  | _ + 30 => simp [zubCert_41] at hb

theorem zubBound_41
    (R : _root_.Matrix (Fin 41) (Fin 41) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 41, 0 < R i i) :
    ∃ v : Fin 41 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 41, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((599110 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 41, R i i ^ 2) ^ ((1 : ℝ) / (41 : ℝ)) :=
  checkZubCertI_sound_split zubCert_41 zubP_41 zubQ_41 599110 100000
    zubP_eq_41 zubQ_eq_41 zubMeta_ok_41 zubWP_ok_41 zubWQR_ok_41 zubWQL_ok_41 zubBins_ok_41
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData41High
