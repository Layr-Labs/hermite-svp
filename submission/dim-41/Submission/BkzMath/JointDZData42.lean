import Submission.BkzMath.JointDZData42S0
import Submission.BkzMath.JointDZData42S1
import Submission.BkzMath.JointDZData42S2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData42
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_42 : ∀ b, b < zubCert_42.gamNums.length → checkZubBinI zubCert_42 zubP_42 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_42_0
  | 1 => exact zubBin_ok_42_1
  | 2 => exact zubBin_ok_42_2
  | 3 => exact zubBin_ok_42_3
  | 4 => exact zubBin_ok_42_4
  | 5 => exact zubBin_ok_42_5
  | 6 => exact zubBin_ok_42_6
  | 7 => exact zubBin_ok_42_7
  | 8 => exact zubBin_ok_42_8
  | 9 => exact zubBin_ok_42_9
  | 10 => exact zubBin_ok_42_10
  | 11 => exact zubBin_ok_42_11
  | 12 => exact zubBin_ok_42_12
  | 13 => exact zubBin_ok_42_13
  | 14 => exact zubBin_ok_42_14
  | 15 => exact zubBin_ok_42_15
  | 16 => exact zubBin_ok_42_16
  | 17 => exact zubBin_ok_42_17
  | 18 => exact zubBin_ok_42_18
  | 19 => exact zubBin_ok_42_19
  | 20 => exact zubBin_ok_42_20
  | 21 => exact zubBin_ok_42_21
  | 22 => exact zubBin_ok_42_22
  | 23 => exact zubBin_ok_42_23
  | 24 => exact zubBin_ok_42_24
  | 25 => exact zubBin_ok_42_25
  | 26 => exact zubBin_ok_42_26
  | 27 => exact zubBin_ok_42_27
  | 28 => exact zubBin_ok_42_28
  | 29 => exact zubBin_ok_42_29
  | _ + 30 => simp [zubCert_42] at hb

theorem zubBound_42 (R : _root_.Matrix (Fin 42) (Fin 42) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 42 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 42, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((610520 : ℝ) / 100000) * (∏ i : Fin 42, R i i ^ 2) ^ ((1 : ℝ) / 42) :=
  checkZubCertI_sound_split zubCert_42 zubP_42 zubQ_42 610520 100000
    zubPQ_ok_42 zubPlen_ok_42 zubMeta_ok_42 zubWP_ok_42 zubWQR_ok_42 zubWQL_ok_42 zubBins_ok_42
    zubExtra_ok_42 zubCaps_ok_42 R hupper hdiag

end HermiteSVP.Bkz.JointDZData42
