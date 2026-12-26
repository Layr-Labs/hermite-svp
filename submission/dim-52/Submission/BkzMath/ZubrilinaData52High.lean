import Submission.BkzMath.ZubrilinaData52HighBase
import Submission.BkzMath.ZubrilinaData52HighS0
import Submission.BkzMath.ZubrilinaData52HighS1
import Submission.BkzMath.ZubrilinaData52HighS2
import Submission.BkzMath.ZubrilinaData52HighS3
import Submission.BkzMath.ZubrilinaData52HighS4
import Submission.BkzMath.ZubrilinaData52HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_52 : ∀ b, b < zubCert_52.gamNums.length → checkZubBinI zubCert_52 zubP_52 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_52_0
  | 1 => exact zubBin_ok_52_1
  | 2 => exact zubBin_ok_52_2
  | 3 => exact zubBin_ok_52_3
  | 4 => exact zubBin_ok_52_4
  | 5 => exact zubBin_ok_52_5
  | 6 => exact zubBin_ok_52_6
  | 7 => exact zubBin_ok_52_7
  | 8 => exact zubBin_ok_52_8
  | 9 => exact zubBin_ok_52_9
  | 10 => exact zubBin_ok_52_10
  | 11 => exact zubBin_ok_52_11
  | 12 => exact zubBin_ok_52_12
  | 13 => exact zubBin_ok_52_13
  | 14 => exact zubBin_ok_52_14
  | 15 => exact zubBin_ok_52_15
  | 16 => exact zubBin_ok_52_16
  | 17 => exact zubBin_ok_52_17
  | 18 => exact zubBin_ok_52_18
  | 19 => exact zubBin_ok_52_19
  | 20 => exact zubBin_ok_52_20
  | 21 => exact zubBin_ok_52_21
  | 22 => exact zubBin_ok_52_22
  | 23 => exact zubBin_ok_52_23
  | 24 => exact zubBin_ok_52_24
  | 25 => exact zubBin_ok_52_25
  | 26 => exact zubBin_ok_52_26
  | 27 => exact zubBin_ok_52_27
  | 28 => exact zubBin_ok_52_28
  | 29 => exact zubBin_ok_52_29
  | 30 => exact zubBin_ok_52_30
  | 31 => exact zubBin_ok_52_31
  | 32 => exact zubBin_ok_52_32
  | 33 => exact zubBin_ok_52_33
  | 34 => exact zubBin_ok_52_34
  | 35 => exact zubBin_ok_52_35
  | _ + 36 => simp [zubCert_52] at hb

theorem zubBound_52
    (R : _root_.Matrix (Fin 52) (Fin 52) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 52, 0 < R i i) :
    ∃ v : Fin 52 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 52, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((723128 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 52, R i i ^ 2) ^ ((1 : ℝ) / (52 : ℝ)) :=
  checkZubCertI_sound_split zubCert_52 zubP_52 zubQ_52 723128 100000
    zubP_eq_52 zubQ_eq_52 zubMeta_ok_52 zubWP_ok_52 zubWQR_ok_52 zubWQL_ok_52 zubBins_ok_52
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData52High
