import Submission.BkzMath.JointDZData40Meta
import Submission.BkzMath.JointDZData40Global
import Submission.BkzMath.JointDZData40Caps
import Submission.BkzMath.JointDZData40Bins0
import Submission.BkzMath.JointDZData40Bins1
import Submission.BkzMath.JointDZData40Bins2
import Submission.BkzMath.JointDZData40Bins3
import Submission.BkzMath.JointDZData40Bins4

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData40
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem radialBins_ok : ∀ b, b < radialCert.gamNums.length → checkZubBinI radialCert radialP b = true := by
  intro b hb
  match b with
  | 0 => exact radialBin_ok_0
  | 1 => exact radialBin_ok_1
  | 2 => exact radialBin_ok_2
  | 3 => exact radialBin_ok_3
  | 4 => exact radialBin_ok_4
  | 5 => exact radialBin_ok_5
  | 6 => exact radialBin_ok_6
  | 7 => exact radialBin_ok_7
  | 8 => exact radialBin_ok_8
  | 9 => exact radialBin_ok_9
  | 10 => exact radialBin_ok_10
  | 11 => exact radialBin_ok_11
  | 12 => exact radialBin_ok_12
  | 13 => exact radialBin_ok_13
  | 14 => exact radialBin_ok_14
  | 15 => exact radialBin_ok_15
  | 16 => exact radialBin_ok_16
  | 17 => exact radialBin_ok_17
  | 18 => exact radialBin_ok_18
  | 19 => exact radialBin_ok_19
  | 20 => exact radialBin_ok_20
  | 21 => exact radialBin_ok_21
  | 22 => exact radialBin_ok_22
  | 23 => exact radialBin_ok_23
  | 24 => exact radialBin_ok_24
  | _ + 25 => simp [radialCert] at hb

theorem zubBound_40 (R : _root_.Matrix (Fin 40) (Fin 40) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 40 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 40, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((586775 : ℝ) / 100000) * (∏ i : Fin 40, R i i ^ 2) ^ ((1 : ℝ) / (40 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 586775 100000
    radialPQ_ok radialPLen_ok radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag

end HermiteSVP.Bkz.JointDZData40
