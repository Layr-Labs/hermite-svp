import Submission.BkzMath.ZubrilinaData50HighBase
import Submission.BkzMath.ZubrilinaData50HighS0
import Submission.BkzMath.ZubrilinaData50HighS1
import Submission.BkzMath.ZubrilinaData50HighS2
import Submission.BkzMath.ZubrilinaData50HighS3
import Submission.BkzMath.ZubrilinaData50HighS4
import Submission.BkzMath.ZubrilinaData50HighS5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

private theorem zubBins_ok_50 : ∀ b, b < zubCert_50.gamNums.length → checkZubBinI zubCert_50 zubP_50 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_50_0
  | 1 => exact zubBin_ok_50_1
  | 2 => exact zubBin_ok_50_2
  | 3 => exact zubBin_ok_50_3
  | 4 => exact zubBin_ok_50_4
  | 5 => exact zubBin_ok_50_5
  | 6 => exact zubBin_ok_50_6
  | 7 => exact zubBin_ok_50_7
  | 8 => exact zubBin_ok_50_8
  | 9 => exact zubBin_ok_50_9
  | 10 => exact zubBin_ok_50_10
  | 11 => exact zubBin_ok_50_11
  | 12 => exact zubBin_ok_50_12
  | 13 => exact zubBin_ok_50_13
  | 14 => exact zubBin_ok_50_14
  | 15 => exact zubBin_ok_50_15
  | 16 => exact zubBin_ok_50_16
  | 17 => exact zubBin_ok_50_17
  | 18 => exact zubBin_ok_50_18
  | 19 => exact zubBin_ok_50_19
  | 20 => exact zubBin_ok_50_20
  | 21 => exact zubBin_ok_50_21
  | 22 => exact zubBin_ok_50_22
  | 23 => exact zubBin_ok_50_23
  | 24 => exact zubBin_ok_50_24
  | 25 => exact zubBin_ok_50_25
  | 26 => exact zubBin_ok_50_26
  | 27 => exact zubBin_ok_50_27
  | 28 => exact zubBin_ok_50_28
  | 29 => exact zubBin_ok_50_29
  | 30 => exact zubBin_ok_50_30
  | 31 => exact zubBin_ok_50_31
  | 32 => exact zubBin_ok_50_32
  | 33 => exact zubBin_ok_50_33
  | 34 => exact zubBin_ok_50_34
  | 35 => exact zubBin_ok_50_35
  | _ + 36 => simp [zubCert_50] at hb

theorem zubBound_50
    (R : _root_.Matrix (Fin 50) (Fin 50) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 50, 0 < R i i) :
    ∃ v : Fin 50 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 50, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((700012 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 50, R i i ^ 2) ^ ((1 : ℝ) / (50 : ℝ)) :=
  checkZubCertI_sound_split zubCert_50 zubP_50 zubQ_50 700012 100000
    zubP_eq_50 zubQ_eq_50 zubMeta_ok_50 zubWP_ok_50 zubWQR_ok_50 zubWQL_ok_50 zubBins_ok_50
    R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaData50High
