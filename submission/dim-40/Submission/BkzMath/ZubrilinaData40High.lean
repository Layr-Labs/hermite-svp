import Submission.BkzMath.ZubrilinaData40HighBase
import Submission.BkzMath.ZubrilinaData40HighS0
import Submission.BkzMath.ZubrilinaData40HighS1
import Submission.BkzMath.ZubrilinaData40HighS2
import Submission.BkzMath.ZubrilinaData40HighS3
import Submission.BkzMath.ZubrilinaData40HighS4
import Submission.BkzMath.ZubrilinaData40HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_40 : ∀ b, b < zubCert_40.gamNums.length → checkZubBinI zubCert_40 zubP_40 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_40_0
  | 1 => exact zubBin_ok_40_1
  | 2 => exact zubBin_ok_40_2
  | 3 => exact zubBin_ok_40_3
  | 4 => exact zubBin_ok_40_4
  | 5 => exact zubBin_ok_40_5
  | 6 => exact zubBin_ok_40_6
  | 7 => exact zubBin_ok_40_7
  | 8 => exact zubBin_ok_40_8
  | 9 => exact zubBin_ok_40_9
  | 10 => exact zubBin_ok_40_10
  | 11 => exact zubBin_ok_40_11
  | 12 => exact zubBin_ok_40_12
  | 13 => exact zubBin_ok_40_13
  | 14 => exact zubBin_ok_40_14
  | 15 => exact zubBin_ok_40_15
  | 16 => exact zubBin_ok_40_16
  | 17 => exact zubBin_ok_40_17
  | 18 => exact zubBin_ok_40_18
  | 19 => exact zubBin_ok_40_19
  | 20 => exact zubBin_ok_40_20
  | 21 => exact zubBin_ok_40_21
  | 22 => exact zubBin_ok_40_22
  | 23 => exact zubBin_ok_40_23
  | 24 => exact zubBin_ok_40_24
  | 25 => exact zubBin_ok_40_25
  | 26 => exact zubBin_ok_40_26
  | 27 => exact zubBin_ok_40_27
  | 28 => exact zubBin_ok_40_28
  | 29 => exact zubBin_ok_40_29
  | 30 => exact zubBin_ok_40_30
  | 31 => exact zubBin_ok_40_31
  | 32 => exact zubBin_ok_40_32
  | 33 => exact zubBin_ok_40_33
  | 34 => exact zubBin_ok_40_34
  | 35 => exact zubBin_ok_40_35
  | _ + 36 => simp [zubCert_40] at hb

theorem zubBound_40
    (R : _root_.Matrix (Fin 40) (Fin 40) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 40, 0 < R i i) :
    ∃ v : Fin 40 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 40, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((587403 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 40, R i i ^ 2) ^ ((1 : ℝ) / (40 : ℝ)) :=
  checkZubCertI_sound_split zubCert_40 zubP_40 zubQ_40 587403 100000
    zubP_eq_40 zubQ_eq_40 zubMeta_ok_40 zubWP_ok_40 zubWQR_ok_40 zubWQL_ok_40 zubBins_ok_40
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData40High
