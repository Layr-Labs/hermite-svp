import Submission.BkzMath.JointDZData46T0_0
import Submission.BkzMath.JointDZData46T0_1
import Submission.BkzMath.JointDZData46T0_2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_46 : ∀ b, b < zubCert_46.gamNums.length → checkZubBinI zubCert_46 zubP_46 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_46_0
  | 1 => exact zubBin_ok_46_1
  | 2 => exact zubBin_ok_46_2
  | 3 => exact zubBin_ok_46_3
  | 4 => exact zubBin_ok_46_4
  | 5 => exact zubBin_ok_46_5
  | 6 => exact zubBin_ok_46_6
  | 7 => exact zubBin_ok_46_7
  | 8 => exact zubBin_ok_46_8
  | 9 => exact zubBin_ok_46_9
  | 10 => exact zubBin_ok_46_10
  | 11 => exact zubBin_ok_46_11
  | 12 => exact zubBin_ok_46_12
  | 13 => exact zubBin_ok_46_13
  | 14 => exact zubBin_ok_46_14
  | 15 => exact zubBin_ok_46_15
  | 16 => exact zubBin_ok_46_16
  | 17 => exact zubBin_ok_46_17
  | 18 => exact zubBin_ok_46_18
  | 19 => exact zubBin_ok_46_19
  | 20 => exact zubBin_ok_46_20
  | 21 => exact zubBin_ok_46_21
  | 22 => exact zubBin_ok_46_22
  | 23 => exact zubBin_ok_46_23
  | 24 => exact zubBin_ok_46_24
  | 25 => exact zubBin_ok_46_25
  | 26 => exact zubBin_ok_46_26
  | 27 => exact zubBin_ok_46_27
  | 28 => exact zubBin_ok_46_28
  | 29 => exact zubBin_ok_46_29
  | 30 => exact zubBin_ok_46_30
  | 31 => exact zubBin_ok_46_31
  | 32 => exact zubBin_ok_46_32
  | 33 => exact zubBin_ok_46_33
  | 34 => exact zubBin_ok_46_34
  | 35 => exact zubBin_ok_46_35
  | 36 => exact zubBin_ok_46_36
  | 37 => exact zubBin_ok_46_37
  | 38 => exact zubBin_ok_46_38
  | 39 => exact zubBin_ok_46_39
  | 40 => exact zubBin_ok_46_40
  | 41 => exact zubBin_ok_46_41
  | 42 => exact zubBin_ok_46_42
  | 43 => exact zubBin_ok_46_43
  | 44 => exact zubBin_ok_46_44
  | 45 => exact zubBin_ok_46_45
  | 46 => exact zubBin_ok_46_46
  | 47 => exact zubBin_ok_46_47
  | 48 => exact zubBin_ok_46_48
  | 49 => exact zubBin_ok_46_49
  | 50 => exact zubBin_ok_46_50
  | 51 => exact zubBin_ok_46_51
  | 52 => exact zubBin_ok_46_52
  | 53 => exact zubBin_ok_46_53
  | 54 => exact zubBin_ok_46_54
  | _ + 55 => simp [zubCert_46] at hb

theorem zubBound_46 (R : _root_.Matrix (Fin 46) (Fin 46) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 46 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 46, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((654587 : ℝ) / 100000) * (∏ i : Fin 46, R i i ^ 2) ^ ((1 : ℝ) / 46) :=
  checkZubCertI_sound_split zubCert_46 zubP_46 zubQ_46 654587 100000
    zubPQ_ok_46 zubPlen_ok_46 zubMeta_ok_46 zubWP_ok_46 zubWQR_ok_46 zubWQL_ok_46 zubBins_ok_46
    zubExtra_ok_46 zubCaps_ok_46 R hupper hdiag

end HermiteSVP.Bkz.JointDZData46
