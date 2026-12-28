import Submission.BkzMath.JointDZData57T0_0
import Submission.BkzMath.JointDZData57T0_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData57
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_57 : ∀ b, b < zubCert_57.gamNums.length → checkZubBinI zubCert_57 zubP_57 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_57_0
  | 1 => exact zubBin_ok_57_1
  | 2 => exact zubBin_ok_57_2
  | 3 => exact zubBin_ok_57_3
  | 4 => exact zubBin_ok_57_4
  | 5 => exact zubBin_ok_57_5
  | 6 => exact zubBin_ok_57_6
  | 7 => exact zubBin_ok_57_7
  | 8 => exact zubBin_ok_57_8
  | 9 => exact zubBin_ok_57_9
  | 10 => exact zubBin_ok_57_10
  | 11 => exact zubBin_ok_57_11
  | 12 => exact zubBin_ok_57_12
  | 13 => exact zubBin_ok_57_13
  | 14 => exact zubBin_ok_57_14
  | 15 => exact zubBin_ok_57_15
  | 16 => exact zubBin_ok_57_16
  | 17 => exact zubBin_ok_57_17
  | 18 => exact zubBin_ok_57_18
  | 19 => exact zubBin_ok_57_19
  | 20 => exact zubBin_ok_57_20
  | 21 => exact zubBin_ok_57_21
  | _ + 22 => simp [zubCert_57] at hb

theorem zubBound_57 (R : _root_.Matrix (Fin 57) (Fin 57) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 57 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 57, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((780582 : ℝ) / 100000) * (∏ i : Fin 57, R i i ^ 2) ^ ((1 : ℝ) / 57) :=
  checkZubCertI_sound_split zubCert_57 zubP_57 zubQ_57 780582 100000
    zubPQ_ok_57 zubPlen_ok_57 zubMeta_ok_57 zubWP_ok_57 zubWQR_ok_57 zubWQL_ok_57 zubBins_ok_57
    zubExtra_ok_57 zubCaps_ok_57 R hupper hdiag

end HermiteSVP.Bkz.JointDZData57
