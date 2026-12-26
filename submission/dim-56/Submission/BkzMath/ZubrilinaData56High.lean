import Submission.BkzMath.ZubrilinaData56HighBase
import Submission.BkzMath.ZubrilinaData56HighS0
import Submission.BkzMath.ZubrilinaData56HighS1
import Submission.BkzMath.ZubrilinaData56HighS2
import Submission.BkzMath.ZubrilinaData56HighS3
import Submission.BkzMath.ZubrilinaData56HighS4
import Submission.BkzMath.ZubrilinaData56HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_56 : ∀ b, b < zubCert_56.gamNums.length → checkZubBinI zubCert_56 zubP_56 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_56_0
  | 1 => exact zubBin_ok_56_1
  | 2 => exact zubBin_ok_56_2
  | 3 => exact zubBin_ok_56_3
  | 4 => exact zubBin_ok_56_4
  | 5 => exact zubBin_ok_56_5
  | 6 => exact zubBin_ok_56_6
  | 7 => exact zubBin_ok_56_7
  | 8 => exact zubBin_ok_56_8
  | 9 => exact zubBin_ok_56_9
  | 10 => exact zubBin_ok_56_10
  | 11 => exact zubBin_ok_56_11
  | 12 => exact zubBin_ok_56_12
  | 13 => exact zubBin_ok_56_13
  | 14 => exact zubBin_ok_56_14
  | 15 => exact zubBin_ok_56_15
  | 16 => exact zubBin_ok_56_16
  | 17 => exact zubBin_ok_56_17
  | 18 => exact zubBin_ok_56_18
  | 19 => exact zubBin_ok_56_19
  | 20 => exact zubBin_ok_56_20
  | 21 => exact zubBin_ok_56_21
  | 22 => exact zubBin_ok_56_22
  | 23 => exact zubBin_ok_56_23
  | 24 => exact zubBin_ok_56_24
  | 25 => exact zubBin_ok_56_25
  | 26 => exact zubBin_ok_56_26
  | 27 => exact zubBin_ok_56_27
  | 28 => exact zubBin_ok_56_28
  | 29 => exact zubBin_ok_56_29
  | 30 => exact zubBin_ok_56_30
  | 31 => exact zubBin_ok_56_31
  | 32 => exact zubBin_ok_56_32
  | 33 => exact zubBin_ok_56_33
  | 34 => exact zubBin_ok_56_34
  | 35 => exact zubBin_ok_56_35
  | _ + 36 => simp [zubCert_56] at hb

theorem zubBound_56
    (R : _root_.Matrix (Fin 56) (Fin 56) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 56, 0 < R i i) :
    ∃ v : Fin 56 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 56, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((769716 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 56, R i i ^ 2) ^ ((1 : ℝ) / (56 : ℝ)) :=
  checkZubCertI_sound_split zubCert_56 zubP_56 zubQ_56 769716 100000
    zubP_eq_56 zubQ_eq_56 zubMeta_ok_56 zubWP_ok_56 zubWQR_ok_56 zubWQL_ok_56 zubBins_ok_56
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData56High
