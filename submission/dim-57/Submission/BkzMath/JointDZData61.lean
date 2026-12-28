import Submission.BkzMath.JointDZData61S0
import Submission.BkzMath.JointDZData61S1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData61
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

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
  | _ + 8 => simp [zubCert_61] at hb

theorem zubBound_61 (R : _root_.Matrix (Fin 61) (Fin 61) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 61 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 61, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((826130 : ℝ) / 100000) * (∏ i : Fin 61, R i i ^ 2) ^ ((1 : ℝ) / 61) :=
  checkZubCertI_sound_split zubCert_61 zubP_61 zubQ_61 826130 100000
    zubPQ_ok_61 zubPlen_ok_61 zubMeta_ok_61 zubWP_ok_61 zubWQR_ok_61 zubWQL_ok_61 zubBins_ok_61
    zubExtra_ok_61 zubCaps_ok_61 R hupper hdiag

end HermiteSVP.Bkz.JointDZData61
