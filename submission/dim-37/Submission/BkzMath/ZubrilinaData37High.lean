import Submission.BkzMath.ZubrilinaData37HighBase
import Submission.BkzMath.ZubrilinaData37HighS0
import Submission.BkzMath.ZubrilinaData37HighS1
import Submission.BkzMath.ZubrilinaData37HighS2
import Submission.BkzMath.ZubrilinaData37HighS3
import Submission.BkzMath.ZubrilinaData37HighS4
import Submission.BkzMath.ZubrilinaData37HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_37 : ∀ b, b < zubCert_37.gamNums.length → checkZubBinI zubCert_37 zubP_37 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_37_0
  | 1 => exact zubBin_ok_37_1
  | 2 => exact zubBin_ok_37_2
  | 3 => exact zubBin_ok_37_3
  | 4 => exact zubBin_ok_37_4
  | 5 => exact zubBin_ok_37_5
  | 6 => exact zubBin_ok_37_6
  | 7 => exact zubBin_ok_37_7
  | 8 => exact zubBin_ok_37_8
  | 9 => exact zubBin_ok_37_9
  | 10 => exact zubBin_ok_37_10
  | 11 => exact zubBin_ok_37_11
  | 12 => exact zubBin_ok_37_12
  | 13 => exact zubBin_ok_37_13
  | 14 => exact zubBin_ok_37_14
  | 15 => exact zubBin_ok_37_15
  | 16 => exact zubBin_ok_37_16
  | 17 => exact zubBin_ok_37_17
  | 18 => exact zubBin_ok_37_18
  | 19 => exact zubBin_ok_37_19
  | 20 => exact zubBin_ok_37_20
  | 21 => exact zubBin_ok_37_21
  | 22 => exact zubBin_ok_37_22
  | 23 => exact zubBin_ok_37_23
  | 24 => exact zubBin_ok_37_24
  | 25 => exact zubBin_ok_37_25
  | 26 => exact zubBin_ok_37_26
  | 27 => exact zubBin_ok_37_27
  | 28 => exact zubBin_ok_37_28
  | 29 => exact zubBin_ok_37_29
  | _ + 30 => simp [zubCert_37] at hb

theorem zubBound_37
    (R : _root_.Matrix (Fin 37) (Fin 37) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 37, 0 < R i i) :
    ∃ v : Fin 37 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 37, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((551268 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 37, R i i ^ 2) ^ ((1 : ℝ) / (37 : ℝ)) :=
  checkZubCertI_sound_split zubCert_37 zubP_37 zubQ_37 551268 100000
    zubP_eq_37 zubQ_eq_37 zubMeta_ok_37 zubWP_ok_37 zubWQR_ok_37 zubWQL_ok_37 zubBins_ok_37
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData37High
