import Submission.BkzMath.ZubrilinaData51HighBase
import Submission.BkzMath.ZubrilinaData51HighS0
import Submission.BkzMath.ZubrilinaData51HighS1
import Submission.BkzMath.ZubrilinaData51HighS2
import Submission.BkzMath.ZubrilinaData51HighS3
import Submission.BkzMath.ZubrilinaData51HighS4
import Submission.BkzMath.ZubrilinaData51HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_51 : ∀ b, b < zubCert_51.gamNums.length → checkZubBinI zubCert_51 zubP_51 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_51_0
  | 1 => exact zubBin_ok_51_1
  | 2 => exact zubBin_ok_51_2
  | 3 => exact zubBin_ok_51_3
  | 4 => exact zubBin_ok_51_4
  | 5 => exact zubBin_ok_51_5
  | 6 => exact zubBin_ok_51_6
  | 7 => exact zubBin_ok_51_7
  | 8 => exact zubBin_ok_51_8
  | 9 => exact zubBin_ok_51_9
  | 10 => exact zubBin_ok_51_10
  | 11 => exact zubBin_ok_51_11
  | 12 => exact zubBin_ok_51_12
  | 13 => exact zubBin_ok_51_13
  | 14 => exact zubBin_ok_51_14
  | 15 => exact zubBin_ok_51_15
  | 16 => exact zubBin_ok_51_16
  | 17 => exact zubBin_ok_51_17
  | 18 => exact zubBin_ok_51_18
  | 19 => exact zubBin_ok_51_19
  | 20 => exact zubBin_ok_51_20
  | 21 => exact zubBin_ok_51_21
  | 22 => exact zubBin_ok_51_22
  | 23 => exact zubBin_ok_51_23
  | 24 => exact zubBin_ok_51_24
  | 25 => exact zubBin_ok_51_25
  | 26 => exact zubBin_ok_51_26
  | 27 => exact zubBin_ok_51_27
  | 28 => exact zubBin_ok_51_28
  | 29 => exact zubBin_ok_51_29
  | _ + 30 => simp [zubCert_51] at hb

theorem zubBound_51
    (R : _root_.Matrix (Fin 51) (Fin 51) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 51, 0 < R i i) :
    ∃ v : Fin 51 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 51, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((711420 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 51, R i i ^ 2) ^ ((1 : ℝ) / (51 : ℝ)) :=
  checkZubCertI_sound_split zubCert_51 zubP_51 zubQ_51 711420 100000
    zubP_eq_51 zubQ_eq_51 zubMeta_ok_51 zubWP_ok_51 zubWQR_ok_51 zubWQL_ok_51 zubBins_ok_51
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData51High
