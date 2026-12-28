import Submission.BkzMath.JointDZData47T0_0
import Submission.BkzMath.JointDZData47T0_1
import Submission.BkzMath.JointDZData47T0_2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_47 : ∀ b, b < zubCert_47.gamNums.length → checkZubBinI zubCert_47 zubP_47 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_47_0
  | 1 => exact zubBin_ok_47_1
  | 2 => exact zubBin_ok_47_2
  | 3 => exact zubBin_ok_47_3
  | 4 => exact zubBin_ok_47_4
  | 5 => exact zubBin_ok_47_5
  | 6 => exact zubBin_ok_47_6
  | 7 => exact zubBin_ok_47_7
  | 8 => exact zubBin_ok_47_8
  | 9 => exact zubBin_ok_47_9
  | 10 => exact zubBin_ok_47_10
  | 11 => exact zubBin_ok_47_11
  | 12 => exact zubBin_ok_47_12
  | 13 => exact zubBin_ok_47_13
  | 14 => exact zubBin_ok_47_14
  | 15 => exact zubBin_ok_47_15
  | 16 => exact zubBin_ok_47_16
  | 17 => exact zubBin_ok_47_17
  | 18 => exact zubBin_ok_47_18
  | 19 => exact zubBin_ok_47_19
  | 20 => exact zubBin_ok_47_20
  | 21 => exact zubBin_ok_47_21
  | 22 => exact zubBin_ok_47_22
  | 23 => exact zubBin_ok_47_23
  | 24 => exact zubBin_ok_47_24
  | 25 => exact zubBin_ok_47_25
  | 26 => exact zubBin_ok_47_26
  | 27 => exact zubBin_ok_47_27
  | 28 => exact zubBin_ok_47_28
  | 29 => exact zubBin_ok_47_29
  | 30 => exact zubBin_ok_47_30
  | 31 => exact zubBin_ok_47_31
  | 32 => exact zubBin_ok_47_32
  | 33 => exact zubBin_ok_47_33
  | 34 => exact zubBin_ok_47_34
  | 35 => exact zubBin_ok_47_35
  | 36 => exact zubBin_ok_47_36
  | 37 => exact zubBin_ok_47_37
  | 38 => exact zubBin_ok_47_38
  | 39 => exact zubBin_ok_47_39
  | 40 => exact zubBin_ok_47_40
  | 41 => exact zubBin_ok_47_41
  | 42 => exact zubBin_ok_47_42
  | 43 => exact zubBin_ok_47_43
  | 44 => exact zubBin_ok_47_44
  | 45 => exact zubBin_ok_47_45
  | 46 => exact zubBin_ok_47_46
  | 47 => exact zubBin_ok_47_47
  | 48 => exact zubBin_ok_47_48
  | 49 => exact zubBin_ok_47_49
  | 50 => exact zubBin_ok_47_50
  | 51 => exact zubBin_ok_47_51
  | 52 => exact zubBin_ok_47_52
  | 53 => exact zubBin_ok_47_53
  | 54 => exact zubBin_ok_47_54
  | _ + 55 => simp [zubCert_47] at hb

theorem zubBound_47 (R : _root_.Matrix (Fin 47) (Fin 47) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 47 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 47, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((665561 : ℝ) / 100000) * (∏ i : Fin 47, R i i ^ 2) ^ ((1 : ℝ) / 47) :=
  checkZubCertI_sound_split zubCert_47 zubP_47 zubQ_47 665561 100000
    zubPQ_ok_47 zubPlen_ok_47 zubMeta_ok_47 zubWP_ok_47 zubWQR_ok_47 zubWQL_ok_47 zubBins_ok_47
    zubExtra_ok_47 zubCaps_ok_47 R hupper hdiag

end HermiteSVP.Bkz.JointDZData47
