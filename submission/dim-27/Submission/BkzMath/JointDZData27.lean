import Submission.BkzMath.JointDZData27Meta
import Submission.BkzMath.JointDZData27Global
import Submission.BkzMath.JointDZData27Caps
import Submission.BkzMath.JointDZData27Bins0
import Submission.BkzMath.JointDZData27Bins1
import Submission.BkzMath.JointDZData27Bins2
import Submission.BkzMath.JointDZData27Bins3
import Submission.BkzMath.JointDZData27Bins4
import Submission.BkzMath.JointDZData27Bins5
import Submission.BkzMath.JointDZData27Bins6

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData27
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
  | 25 => exact radialBin_ok_25
  | 26 => exact radialBin_ok_26
  | 27 => exact radialBin_ok_27
  | 28 => exact radialBin_ok_28
  | 29 => exact radialBin_ok_29
  | 30 => exact radialBin_ok_30
  | 31 => exact radialBin_ok_31
  | 32 => exact radialBin_ok_32
  | 33 => exact radialBin_ok_33
  | 34 => exact radialBin_ok_34
  | _ + 35 => simp [radialCert] at hb

theorem zubBound_27 (R : _root_.Matrix (Fin 27) (Fin 27) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 27 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 27, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((4320419128 : ℝ) / 1000000000) * (∏ i : Fin 27, R i i ^ 2) ^ ((1 : ℝ) / (27 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 4320419128 1000000000
    radialPQ_ok radialPLen_ok radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag

end HermiteSVP.Bkz.JointDZData27
