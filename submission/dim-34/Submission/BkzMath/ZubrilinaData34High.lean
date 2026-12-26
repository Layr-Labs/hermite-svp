import Submission.BkzMath.ZubrilinaData34HighBase
import Submission.BkzMath.ZubrilinaData34HighS0
import Submission.BkzMath.ZubrilinaData34HighS1
import Submission.BkzMath.ZubrilinaData34HighS2
import Submission.BkzMath.ZubrilinaData34HighS3
import Submission.BkzMath.ZubrilinaData34HighS4
import Submission.BkzMath.ZubrilinaData34HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_34 : ∀ b, b < zubCert_34.gamNums.length → checkZubBinI zubCert_34 zubP_34 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_34_0
  | 1 => exact zubBin_ok_34_1
  | 2 => exact zubBin_ok_34_2
  | 3 => exact zubBin_ok_34_3
  | 4 => exact zubBin_ok_34_4
  | 5 => exact zubBin_ok_34_5
  | 6 => exact zubBin_ok_34_6
  | 7 => exact zubBin_ok_34_7
  | 8 => exact zubBin_ok_34_8
  | 9 => exact zubBin_ok_34_9
  | 10 => exact zubBin_ok_34_10
  | 11 => exact zubBin_ok_34_11
  | 12 => exact zubBin_ok_34_12
  | 13 => exact zubBin_ok_34_13
  | 14 => exact zubBin_ok_34_14
  | 15 => exact zubBin_ok_34_15
  | 16 => exact zubBin_ok_34_16
  | 17 => exact zubBin_ok_34_17
  | 18 => exact zubBin_ok_34_18
  | 19 => exact zubBin_ok_34_19
  | 20 => exact zubBin_ok_34_20
  | 21 => exact zubBin_ok_34_21
  | 22 => exact zubBin_ok_34_22
  | 23 => exact zubBin_ok_34_23
  | 24 => exact zubBin_ok_34_24
  | 25 => exact zubBin_ok_34_25
  | 26 => exact zubBin_ok_34_26
  | 27 => exact zubBin_ok_34_27
  | 28 => exact zubBin_ok_34_28
  | 29 => exact zubBin_ok_34_29
  | _ + 30 => simp [zubCert_34] at hb

theorem zubBound_34
    (R : _root_.Matrix (Fin 34) (Fin 34) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 34, 0 < R i i) :
    ∃ v : Fin 34 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 34, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((513623 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 34, R i i ^ 2) ^ ((1 : ℝ) / (34 : ℝ)) :=
  checkZubCertI_sound_split zubCert_34 zubP_34 zubQ_34 513623 100000
    zubP_eq_34 zubQ_eq_34 zubMeta_ok_34 zubWP_ok_34 zubWQR_ok_34 zubWQL_ok_34 zubBins_ok_34
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData34High
