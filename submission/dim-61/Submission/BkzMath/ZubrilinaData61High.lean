import Submission.BkzMath.ZubrilinaData61HighBase
import Submission.BkzMath.ZubrilinaData61HighS0
import Submission.BkzMath.ZubrilinaData61HighS1
import Submission.BkzMath.ZubrilinaData61HighS2
import Submission.BkzMath.ZubrilinaData61HighS3
import Submission.BkzMath.ZubrilinaData61HighS4
import Submission.BkzMath.ZubrilinaData61HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_61 : ∀ b, b < zubCert_61.gamNums.length → checkZubBinI zubCert_61 zubP_61 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_61_0
  | 1 => exact zubBin_ok_61_1
  | 2 => exact zubBin_ok_61_2
  | 3 => exact zubBin_ok_61_3
  | 4 => exact zubBin_ok_61_4
  | 5 => exact zubBin_ok_61_5
  | 6 => exact zubBin_ok_61_6
  | 7 => exact zubBin_ok_61_7
  | 8 => exact zubBin_ok_61_8
  | 9 => exact zubBin_ok_61_9
  | 10 => exact zubBin_ok_61_10
  | 11 => exact zubBin_ok_61_11
  | 12 => exact zubBin_ok_61_12
  | 13 => exact zubBin_ok_61_13
  | 14 => exact zubBin_ok_61_14
  | 15 => exact zubBin_ok_61_15
  | 16 => exact zubBin_ok_61_16
  | 17 => exact zubBin_ok_61_17
  | 18 => exact zubBin_ok_61_18
  | 19 => exact zubBin_ok_61_19
  | 20 => exact zubBin_ok_61_20
  | 21 => exact zubBin_ok_61_21
  | 22 => exact zubBin_ok_61_22
  | 23 => exact zubBin_ok_61_23
  | 24 => exact zubBin_ok_61_24
  | 25 => exact zubBin_ok_61_25
  | _ + 26 => simp [zubCert_61] at hb

theorem zubBound_61
    (R : _root_.Matrix (Fin 61) (Fin 61) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 61, 0 < R i i) :
    ∃ v : Fin 61 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 61, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((826057 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 61, R i i ^ 2) ^ ((1 : ℝ) / (61 : ℝ)) :=
  checkZubCertI_sound_split zubCert_61 zubP_61 zubQ_61 826057 100000
    zubP_eq_61 zubQ_eq_61 zubMeta_ok_61 zubWP_ok_61 zubWQR_ok_61 zubWQL_ok_61 zubBins_ok_61
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData61High
