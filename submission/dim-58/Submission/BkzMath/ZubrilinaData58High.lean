import Submission.BkzMath.ZubrilinaData58HighBase
import Submission.BkzMath.ZubrilinaData58HighS0
import Submission.BkzMath.ZubrilinaData58HighS1
import Submission.BkzMath.ZubrilinaData58HighS2
import Submission.BkzMath.ZubrilinaData58HighS3
import Submission.BkzMath.ZubrilinaData58HighS4
import Submission.BkzMath.ZubrilinaData58HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_58 : ∀ b, b < zubCert_58.gamNums.length → checkZubBinI zubCert_58 zubP_58 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_58_0
  | 1 => exact zubBin_ok_58_1
  | 2 => exact zubBin_ok_58_2
  | 3 => exact zubBin_ok_58_3
  | 4 => exact zubBin_ok_58_4
  | 5 => exact zubBin_ok_58_5
  | 6 => exact zubBin_ok_58_6
  | 7 => exact zubBin_ok_58_7
  | 8 => exact zubBin_ok_58_8
  | 9 => exact zubBin_ok_58_9
  | 10 => exact zubBin_ok_58_10
  | 11 => exact zubBin_ok_58_11
  | 12 => exact zubBin_ok_58_12
  | 13 => exact zubBin_ok_58_13
  | 14 => exact zubBin_ok_58_14
  | 15 => exact zubBin_ok_58_15
  | 16 => exact zubBin_ok_58_16
  | 17 => exact zubBin_ok_58_17
  | 18 => exact zubBin_ok_58_18
  | 19 => exact zubBin_ok_58_19
  | 20 => exact zubBin_ok_58_20
  | 21 => exact zubBin_ok_58_21
  | 22 => exact zubBin_ok_58_22
  | 23 => exact zubBin_ok_58_23
  | 24 => exact zubBin_ok_58_24
  | 25 => exact zubBin_ok_58_25
  | 26 => exact zubBin_ok_58_26
  | 27 => exact zubBin_ok_58_27
  | 28 => exact zubBin_ok_58_28
  | 29 => exact zubBin_ok_58_29
  | 30 => exact zubBin_ok_58_30
  | 31 => exact zubBin_ok_58_31
  | 32 => exact zubBin_ok_58_32
  | 33 => exact zubBin_ok_58_33
  | 34 => exact zubBin_ok_58_34
  | 35 => exact zubBin_ok_58_35
  | _ + 36 => simp [zubCert_58] at hb

theorem zubBound_58
    (R : _root_.Matrix (Fin 58) (Fin 58) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 58, 0 < R i i) :
    ∃ v : Fin 58 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 58, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((792403 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 58, R i i ^ 2) ^ ((1 : ℝ) / (58 : ℝ)) :=
  checkZubCertI_sound_split zubCert_58 zubP_58 zubQ_58 792403 100000
    zubP_eq_58 zubQ_eq_58 zubMeta_ok_58 zubWP_ok_58 zubWQR_ok_58 zubWQL_ok_58 zubBins_ok_58
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData58High
