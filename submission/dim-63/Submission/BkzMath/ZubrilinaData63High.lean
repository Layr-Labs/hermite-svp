import Submission.BkzMath.ZubrilinaData63HighBase
import Submission.BkzMath.ZubrilinaData63HighS0
import Submission.BkzMath.ZubrilinaData63HighS1
import Submission.BkzMath.ZubrilinaData63HighS2
import Submission.BkzMath.ZubrilinaData63HighS3
import Submission.BkzMath.ZubrilinaData63HighS4
import Submission.BkzMath.ZubrilinaData63HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_63 : ∀ b, b < zubCert_63.gamNums.length → checkZubBinI zubCert_63 zubP_63 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_63_0
  | 1 => exact zubBin_ok_63_1
  | 2 => exact zubBin_ok_63_2
  | 3 => exact zubBin_ok_63_3
  | 4 => exact zubBin_ok_63_4
  | 5 => exact zubBin_ok_63_5
  | 6 => exact zubBin_ok_63_6
  | 7 => exact zubBin_ok_63_7
  | 8 => exact zubBin_ok_63_8
  | 9 => exact zubBin_ok_63_9
  | 10 => exact zubBin_ok_63_10
  | 11 => exact zubBin_ok_63_11
  | 12 => exact zubBin_ok_63_12
  | 13 => exact zubBin_ok_63_13
  | 14 => exact zubBin_ok_63_14
  | 15 => exact zubBin_ok_63_15
  | 16 => exact zubBin_ok_63_16
  | 17 => exact zubBin_ok_63_17
  | 18 => exact zubBin_ok_63_18
  | 19 => exact zubBin_ok_63_19
  | 20 => exact zubBin_ok_63_20
  | 21 => exact zubBin_ok_63_21
  | _ + 22 => simp [zubCert_63] at hb

theorem zubBound_63
    (R : _root_.Matrix (Fin 63) (Fin 63) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 63, 0 < R i i) :
    ∃ v : Fin 63 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 63, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((848411 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 63, R i i ^ 2) ^ ((1 : ℝ) / (63 : ℝ)) :=
  checkZubCertI_sound_split zubCert_63 zubP_63 zubQ_63 848411 100000
    zubP_eq_63 zubQ_eq_63 zubMeta_ok_63 zubWP_ok_63 zubWQR_ok_63 zubWQL_ok_63 zubBins_ok_63
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData63High
