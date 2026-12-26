import Submission.BkzMath.ZubrilinaData49HighBase
import Submission.BkzMath.ZubrilinaData49HighS0
import Submission.BkzMath.ZubrilinaData49HighS1
import Submission.BkzMath.ZubrilinaData49HighS2
import Submission.BkzMath.ZubrilinaData49HighS3
import Submission.BkzMath.ZubrilinaData49HighS4
import Submission.BkzMath.ZubrilinaData49HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_49 : ∀ b, b < zubCert_49.gamNums.length → checkZubBinI zubCert_49 zubP_49 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_49_0
  | 1 => exact zubBin_ok_49_1
  | 2 => exact zubBin_ok_49_2
  | 3 => exact zubBin_ok_49_3
  | 4 => exact zubBin_ok_49_4
  | 5 => exact zubBin_ok_49_5
  | 6 => exact zubBin_ok_49_6
  | 7 => exact zubBin_ok_49_7
  | 8 => exact zubBin_ok_49_8
  | 9 => exact zubBin_ok_49_9
  | 10 => exact zubBin_ok_49_10
  | 11 => exact zubBin_ok_49_11
  | 12 => exact zubBin_ok_49_12
  | 13 => exact zubBin_ok_49_13
  | 14 => exact zubBin_ok_49_14
  | 15 => exact zubBin_ok_49_15
  | 16 => exact zubBin_ok_49_16
  | 17 => exact zubBin_ok_49_17
  | 18 => exact zubBin_ok_49_18
  | 19 => exact zubBin_ok_49_19
  | 20 => exact zubBin_ok_49_20
  | 21 => exact zubBin_ok_49_21
  | 22 => exact zubBin_ok_49_22
  | 23 => exact zubBin_ok_49_23
  | 24 => exact zubBin_ok_49_24
  | 25 => exact zubBin_ok_49_25
  | 26 => exact zubBin_ok_49_26
  | 27 => exact zubBin_ok_49_27
  | 28 => exact zubBin_ok_49_28
  | 29 => exact zubBin_ok_49_29
  | _ + 30 => simp [zubCert_49] at hb

theorem zubBound_49
    (R : _root_.Matrix (Fin 49) (Fin 49) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 49, 0 < R i i) :
    ∃ v : Fin 49 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 49, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((688516 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 49, R i i ^ 2) ^ ((1 : ℝ) / (49 : ℝ)) :=
  checkZubCertI_sound_split zubCert_49 zubP_49 zubQ_49 688516 100000
    zubP_eq_49 zubQ_eq_49 zubMeta_ok_49 zubWP_ok_49 zubWQR_ok_49 zubWQL_ok_49 zubBins_ok_49
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData49High
