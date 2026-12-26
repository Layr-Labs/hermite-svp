import Submission.BkzMath.ZubrilinaData44HighBase
import Submission.BkzMath.ZubrilinaData44HighS0
import Submission.BkzMath.ZubrilinaData44HighS1
import Submission.BkzMath.ZubrilinaData44HighS2
import Submission.BkzMath.ZubrilinaData44HighS3
import Submission.BkzMath.ZubrilinaData44HighS4
import Submission.BkzMath.ZubrilinaData44HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_44 : ∀ b, b < zubCert_44.gamNums.length → checkZubBinI zubCert_44 zubP_44 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_44_0
  | 1 => exact zubBin_ok_44_1
  | 2 => exact zubBin_ok_44_2
  | 3 => exact zubBin_ok_44_3
  | 4 => exact zubBin_ok_44_4
  | 5 => exact zubBin_ok_44_5
  | 6 => exact zubBin_ok_44_6
  | 7 => exact zubBin_ok_44_7
  | 8 => exact zubBin_ok_44_8
  | 9 => exact zubBin_ok_44_9
  | 10 => exact zubBin_ok_44_10
  | 11 => exact zubBin_ok_44_11
  | 12 => exact zubBin_ok_44_12
  | 13 => exact zubBin_ok_44_13
  | 14 => exact zubBin_ok_44_14
  | 15 => exact zubBin_ok_44_15
  | 16 => exact zubBin_ok_44_16
  | 17 => exact zubBin_ok_44_17
  | 18 => exact zubBin_ok_44_18
  | 19 => exact zubBin_ok_44_19
  | 20 => exact zubBin_ok_44_20
  | 21 => exact zubBin_ok_44_21
  | 22 => exact zubBin_ok_44_22
  | 23 => exact zubBin_ok_44_23
  | 24 => exact zubBin_ok_44_24
  | 25 => exact zubBin_ok_44_25
  | 26 => exact zubBin_ok_44_26
  | 27 => exact zubBin_ok_44_27
  | 28 => exact zubBin_ok_44_28
  | 29 => exact zubBin_ok_44_29
  | 30 => exact zubBin_ok_44_30
  | 31 => exact zubBin_ok_44_31
  | 32 => exact zubBin_ok_44_32
  | 33 => exact zubBin_ok_44_33
  | 34 => exact zubBin_ok_44_34
  | 35 => exact zubBin_ok_44_35
  | _ + 36 => simp [zubCert_44] at hb

theorem zubBound_44
    (R : _root_.Matrix (Fin 44) (Fin 44) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 44, 0 < R i i) :
    ∃ v : Fin 44 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 44, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((633048 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 44, R i i ^ 2) ^ ((1 : ℝ) / (44 : ℝ)) :=
  checkZubCertI_sound_split zubCert_44 zubP_44 zubQ_44 633048 100000
    zubP_eq_44 zubQ_eq_44 zubMeta_ok_44 zubWP_ok_44 zubWQR_ok_44 zubWQL_ok_44 zubBins_ok_44
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData44High
