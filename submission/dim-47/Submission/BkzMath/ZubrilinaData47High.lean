import Submission.BkzMath.ZubrilinaData47HighBase
import Submission.BkzMath.ZubrilinaData47HighS0
import Submission.BkzMath.ZubrilinaData47HighS1
import Submission.BkzMath.ZubrilinaData47HighS2
import Submission.BkzMath.ZubrilinaData47HighS3
import Submission.BkzMath.ZubrilinaData47HighS4
import Submission.BkzMath.ZubrilinaData47HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_47 : ∀ b, b < zubCert_47.gamNums.length → checkZubBinI zubCert_47 zubP_47 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_47_0
  | 1 => exact zubBin_ok_47_1
  | 2 => exact zubBin_ok_47_2
  | 3 => exact zubBin_ok_47_3
  | 4 => exact zubBin_ok_47_4
  | 5 => exact zubBin_ok_47_5
  | 6 => exact zubBin_ok_47_6
  | 7 => exact zubBin_ok_47_7
  | 8 => exact zubBin_ok_47_8
  | 9 => exact zubBin_ok_47_9
  | 10 => exact zubBin_ok_47_10
  | 11 => exact zubBin_ok_47_11
  | 12 => exact zubBin_ok_47_12
  | 13 => exact zubBin_ok_47_13
  | 14 => exact zubBin_ok_47_14
  | 15 => exact zubBin_ok_47_15
  | 16 => exact zubBin_ok_47_16
  | 17 => exact zubBin_ok_47_17
  | 18 => exact zubBin_ok_47_18
  | 19 => exact zubBin_ok_47_19
  | 20 => exact zubBin_ok_47_20
  | 21 => exact zubBin_ok_47_21
  | 22 => exact zubBin_ok_47_22
  | 23 => exact zubBin_ok_47_23
  | 24 => exact zubBin_ok_47_24
  | 25 => exact zubBin_ok_47_25
  | 26 => exact zubBin_ok_47_26
  | 27 => exact zubBin_ok_47_27
  | 28 => exact zubBin_ok_47_28
  | 29 => exact zubBin_ok_47_29
  | _ + 30 => simp [zubCert_47] at hb

theorem zubBound_47
    (R : _root_.Matrix (Fin 47) (Fin 47) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 47, 0 < R i i) :
    ∃ v : Fin 47 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 47, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((666146 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 47, R i i ^ 2) ^ ((1 : ℝ) / (47 : ℝ)) :=
  checkZubCertI_sound_split zubCert_47 zubP_47 zubQ_47 666146 100000
    zubP_eq_47 zubQ_eq_47 zubMeta_ok_47 zubWP_ok_47 zubWQR_ok_47 zubWQL_ok_47 zubBins_ok_47
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData47High
