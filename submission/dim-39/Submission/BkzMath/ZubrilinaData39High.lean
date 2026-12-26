import Submission.BkzMath.ZubrilinaData39HighBase
import Submission.BkzMath.ZubrilinaData39HighS0
import Submission.BkzMath.ZubrilinaData39HighS1
import Submission.BkzMath.ZubrilinaData39HighS2
import Submission.BkzMath.ZubrilinaData39HighS3
import Submission.BkzMath.ZubrilinaData39HighS4
import Submission.BkzMath.ZubrilinaData39HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_39 : ∀ b, b < zubCert_39.gamNums.length → checkZubBinI zubCert_39 zubP_39 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_39_0
  | 1 => exact zubBin_ok_39_1
  | 2 => exact zubBin_ok_39_2
  | 3 => exact zubBin_ok_39_3
  | 4 => exact zubBin_ok_39_4
  | 5 => exact zubBin_ok_39_5
  | 6 => exact zubBin_ok_39_6
  | 7 => exact zubBin_ok_39_7
  | 8 => exact zubBin_ok_39_8
  | 9 => exact zubBin_ok_39_9
  | 10 => exact zubBin_ok_39_10
  | 11 => exact zubBin_ok_39_11
  | 12 => exact zubBin_ok_39_12
  | 13 => exact zubBin_ok_39_13
  | 14 => exact zubBin_ok_39_14
  | 15 => exact zubBin_ok_39_15
  | 16 => exact zubBin_ok_39_16
  | 17 => exact zubBin_ok_39_17
  | 18 => exact zubBin_ok_39_18
  | 19 => exact zubBin_ok_39_19
  | 20 => exact zubBin_ok_39_20
  | 21 => exact zubBin_ok_39_21
  | 22 => exact zubBin_ok_39_22
  | 23 => exact zubBin_ok_39_23
  | 24 => exact zubBin_ok_39_24
  | 25 => exact zubBin_ok_39_25
  | 26 => exact zubBin_ok_39_26
  | 27 => exact zubBin_ok_39_27
  | 28 => exact zubBin_ok_39_28
  | 29 => exact zubBin_ok_39_29
  | _ + 30 => simp [zubCert_39] at hb

theorem zubBound_39
    (R : _root_.Matrix (Fin 39) (Fin 39) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 39, 0 < R i i) :
    ∃ v : Fin 39 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 39, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((575499 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 39, R i i ^ 2) ^ ((1 : ℝ) / (39 : ℝ)) :=
  checkZubCertI_sound_split zubCert_39 zubP_39 zubQ_39 575499 100000
    zubP_eq_39 zubQ_eq_39 zubMeta_ok_39 zubWP_ok_39 zubWQR_ok_39 zubWQL_ok_39 zubBins_ok_39
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData39High
