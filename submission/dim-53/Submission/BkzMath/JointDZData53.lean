import Submission.BkzMath.JointDZData53T0_0
import Submission.BkzMath.JointDZData53T0_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_53 : ∀ b, b < zubCert_53.gamNums.length → checkZubBinI zubCert_53 zubP_53 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_53_0
  | 1 => exact zubBin_ok_53_1
  | 2 => exact zubBin_ok_53_2
  | 3 => exact zubBin_ok_53_3
  | 4 => exact zubBin_ok_53_4
  | 5 => exact zubBin_ok_53_5
  | 6 => exact zubBin_ok_53_6
  | 7 => exact zubBin_ok_53_7
  | 8 => exact zubBin_ok_53_8
  | 9 => exact zubBin_ok_53_9
  | 10 => exact zubBin_ok_53_10
  | 11 => exact zubBin_ok_53_11
  | 12 => exact zubBin_ok_53_12
  | 13 => exact zubBin_ok_53_13
  | 14 => exact zubBin_ok_53_14
  | 15 => exact zubBin_ok_53_15
  | 16 => exact zubBin_ok_53_16
  | 17 => exact zubBin_ok_53_17
  | 18 => exact zubBin_ok_53_18
  | 19 => exact zubBin_ok_53_19
  | 20 => exact zubBin_ok_53_20
  | 21 => exact zubBin_ok_53_21
  | 22 => exact zubBin_ok_53_22
  | 23 => exact zubBin_ok_53_23
  | 24 => exact zubBin_ok_53_24
  | 25 => exact zubBin_ok_53_25
  | 26 => exact zubBin_ok_53_26
  | 27 => exact zubBin_ok_53_27
  | 28 => exact zubBin_ok_53_28
  | 29 => exact zubBin_ok_53_29
  | 30 => exact zubBin_ok_53_30
  | 31 => exact zubBin_ok_53_31
  | 32 => exact zubBin_ok_53_32
  | 33 => exact zubBin_ok_53_33
  | 34 => exact zubBin_ok_53_34
  | 35 => exact zubBin_ok_53_35
  | 36 => exact zubBin_ok_53_36
  | 37 => exact zubBin_ok_53_37
  | _ + 38 => simp [zubCert_53] at hb

theorem zubBound_53 (R : _root_.Matrix (Fin 53) (Fin 53) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 53 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 53, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((734495 : ℝ) / 100000) * (∏ i : Fin 53, R i i ^ 2) ^ ((1 : ℝ) / 53) :=
  checkZubCertI_sound_split zubCert_53 zubP_53 zubQ_53 734495 100000
    zubPQ_ok_53 zubPlen_ok_53 zubMeta_ok_53 zubWP_ok_53 zubWQR_ok_53 zubWQL_ok_53 zubBins_ok_53
    zubExtra_ok_53 zubCaps_ok_53 R hupper hdiag

end HermiteSVP.Bkz.JointDZData53
