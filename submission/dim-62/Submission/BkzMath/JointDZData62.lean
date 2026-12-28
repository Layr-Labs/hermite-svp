import Submission.BkzMath.JointDZData62S0
import Submission.BkzMath.JointDZData62S1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_62 : ∀ b, b < zubCert_62.gamNums.length → checkZubBinI zubCert_62 zubP_62 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_62_0
  | 1 => exact zubBin_ok_62_1
  | 2 => exact zubBin_ok_62_2
  | 3 => exact zubBin_ok_62_3
  | 4 => exact zubBin_ok_62_4
  | 5 => exact zubBin_ok_62_5
  | 6 => exact zubBin_ok_62_6
  | 7 => exact zubBin_ok_62_7
  | _ + 8 => simp [zubCert_62] at hb

theorem zubBound_62 (R : _root_.Matrix (Fin 62) (Fin 62) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 62 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 62, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((837178 : ℝ) / 100000) * (∏ i : Fin 62, R i i ^ 2) ^ ((1 : ℝ) / 62) :=
  checkZubCertI_sound_split zubCert_62 zubP_62 zubQ_62 837178 100000
    zubPQ_ok_62 zubPlen_ok_62 zubMeta_ok_62 zubWP_ok_62 zubWQR_ok_62 zubWQL_ok_62 zubBins_ok_62
    zubExtra_ok_62 zubCaps_ok_62 R hupper hdiag

end HermiteSVP.Bkz.JointDZData62
