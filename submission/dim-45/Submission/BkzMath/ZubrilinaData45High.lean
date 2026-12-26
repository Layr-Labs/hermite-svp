import Submission.BkzMath.ZubrilinaData45HighBase
import Submission.BkzMath.ZubrilinaData45HighS0
import Submission.BkzMath.ZubrilinaData45HighS1
import Submission.BkzMath.ZubrilinaData45HighS2
import Submission.BkzMath.ZubrilinaData45HighS3
import Submission.BkzMath.ZubrilinaData45HighS4
import Submission.BkzMath.ZubrilinaData45HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_45 : ∀ b, b < zubCert_45.gamNums.length → checkZubBinI zubCert_45 zubP_45 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_45_0
  | 1 => exact zubBin_ok_45_1
  | 2 => exact zubBin_ok_45_2
  | 3 => exact zubBin_ok_45_3
  | 4 => exact zubBin_ok_45_4
  | 5 => exact zubBin_ok_45_5
  | 6 => exact zubBin_ok_45_6
  | 7 => exact zubBin_ok_45_7
  | 8 => exact zubBin_ok_45_8
  | 9 => exact zubBin_ok_45_9
  | 10 => exact zubBin_ok_45_10
  | 11 => exact zubBin_ok_45_11
  | 12 => exact zubBin_ok_45_12
  | 13 => exact zubBin_ok_45_13
  | 14 => exact zubBin_ok_45_14
  | 15 => exact zubBin_ok_45_15
  | 16 => exact zubBin_ok_45_16
  | 17 => exact zubBin_ok_45_17
  | 18 => exact zubBin_ok_45_18
  | 19 => exact zubBin_ok_45_19
  | 20 => exact zubBin_ok_45_20
  | 21 => exact zubBin_ok_45_21
  | 22 => exact zubBin_ok_45_22
  | 23 => exact zubBin_ok_45_23
  | 24 => exact zubBin_ok_45_24
  | 25 => exact zubBin_ok_45_25
  | 26 => exact zubBin_ok_45_26
  | 27 => exact zubBin_ok_45_27
  | 28 => exact zubBin_ok_45_28
  | 29 => exact zubBin_ok_45_29
  | _ + 30 => simp [zubCert_45] at hb

theorem zubBound_45
    (R : _root_.Matrix (Fin 45) (Fin 45) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 45, 0 < R i i) :
    ∃ v : Fin 45 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 45, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((644085 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 45, R i i ^ 2) ^ ((1 : ℝ) / (45 : ℝ)) :=
  checkZubCertI_sound_split zubCert_45 zubP_45 zubQ_45 644085 100000
    zubP_eq_45 zubQ_eq_45 zubMeta_ok_45 zubWP_ok_45 zubWQR_ok_45 zubWQL_ok_45 zubBins_ok_45
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData45High
