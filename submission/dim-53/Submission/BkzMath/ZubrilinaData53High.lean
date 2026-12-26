import Submission.BkzMath.ZubrilinaData53HighBase
import Submission.BkzMath.ZubrilinaData53HighS0
import Submission.BkzMath.ZubrilinaData53HighS1
import Submission.BkzMath.ZubrilinaData53HighS2
import Submission.BkzMath.ZubrilinaData53HighS3
import Submission.BkzMath.ZubrilinaData53HighS4
import Submission.BkzMath.ZubrilinaData53HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_53 : ∀ b, b < zubCert_53.gamNums.length → checkZubBinI zubCert_53 zubP_53 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_53_0
  | 1 => exact zubBin_ok_53_1
  | 2 => exact zubBin_ok_53_2
  | 3 => exact zubBin_ok_53_3
  | 4 => exact zubBin_ok_53_4
  | 5 => exact zubBin_ok_53_5
  | 6 => exact zubBin_ok_53_6
  | 7 => exact zubBin_ok_53_7
  | 8 => exact zubBin_ok_53_8
  | 9 => exact zubBin_ok_53_9
  | 10 => exact zubBin_ok_53_10
  | 11 => exact zubBin_ok_53_11
  | 12 => exact zubBin_ok_53_12
  | 13 => exact zubBin_ok_53_13
  | 14 => exact zubBin_ok_53_14
  | 15 => exact zubBin_ok_53_15
  | 16 => exact zubBin_ok_53_16
  | 17 => exact zubBin_ok_53_17
  | 18 => exact zubBin_ok_53_18
  | 19 => exact zubBin_ok_53_19
  | 20 => exact zubBin_ok_53_20
  | 21 => exact zubBin_ok_53_21
  | 22 => exact zubBin_ok_53_22
  | 23 => exact zubBin_ok_53_23
  | 24 => exact zubBin_ok_53_24
  | 25 => exact zubBin_ok_53_25
  | _ + 26 => simp [zubCert_53] at hb

theorem zubBound_53
    (R : _root_.Matrix (Fin 53) (Fin 53) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 53, 0 < R i i) :
    ∃ v : Fin 53 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 53, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((735231 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 53, R i i ^ 2) ^ ((1 : ℝ) / (53 : ℝ)) :=
  checkZubCertI_sound_split zubCert_53 zubP_53 zubQ_53 735231 100000
    zubP_eq_53 zubQ_eq_53 zubMeta_ok_53 zubWP_ok_53 zubWQR_ok_53 zubWQL_ok_53 zubBins_ok_53
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData53High
