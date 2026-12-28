import Submission.BkzMath.JointDZData63S0
import Submission.BkzMath.JointDZData63S1
import Submission.BkzMath.JointDZData63S2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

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
  | _ + 12 => simp [zubCert_63] at hb

theorem zubBound_63 (R : _root_.Matrix (Fin 63) (Fin 63) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 63 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 63, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((848255 : ℝ) / 100000) * (∏ i : Fin 63, R i i ^ 2) ^ ((1 : ℝ) / 63) :=
  checkZubCertI_sound_split zubCert_63 zubP_63 zubQ_63 848255 100000
    zubPQ_ok_63 zubPlen_ok_63 zubMeta_ok_63 zubWP_ok_63 zubWQR_ok_63 zubWQL_ok_63 zubBins_ok_63
    zubExtra_ok_63 zubCaps_ok_63 R hupper hdiag

end HermiteSVP.Bkz.JointDZData63
