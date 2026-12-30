import Submission.BkzMath.JointDZ64TightS0
import Submission.BkzMath.JointDZ64TightS1
import Submission.BkzMath.JointDZ64TightS2
import Submission.BkzMath.JointDZ64TightS3
import Submission.BkzMath.JointDZ64TightS4
import Submission.BkzMath.JointDZ64TightS5
import Submission.BkzMath.JointDZ64TightS6
import Submission.BkzMath.JointDZ64TightS7
import Submission.BkzMath.JointDZ64TightS8
import Submission.BkzMath.JointDZ64TightS9
import Submission.BkzMath.JointDZ64TightS10
import Submission.BkzMath.JointDZ64TightS11
import Submission.BkzMath.JointDZ64TightS12
import Submission.BkzMath.JointDZ64TightS13
import Submission.BkzMath.JointDZ64TightS14
import Submission.BkzMath.JointDZ64TightS15
import Submission.BkzMath.JointDZ64TightS16
import Submission.BkzMath.JointDZ64TightS17

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_64t : ∀ b, b < zubCert_64t.gamNums.length → checkZubBinI zubCert_64t zubP_64t b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_64t_0
  | 1 => exact zubBin_ok_64t_1
  | 2 => exact zubBin_ok_64t_2
  | 3 => exact zubBin_ok_64t_3
  | 4 => exact zubBin_ok_64t_4
  | 5 => exact zubBin_ok_64t_5
  | 6 => exact zubBin_ok_64t_6
  | 7 => exact zubBin_ok_64t_7
  | 8 => exact zubBin_ok_64t_8
  | 9 => exact zubBin_ok_64t_9
  | 10 => exact zubBin_ok_64t_10
  | 11 => exact zubBin_ok_64t_11
  | 12 => exact zubBin_ok_64t_12
  | 13 => exact zubBin_ok_64t_13
  | 14 => exact zubBin_ok_64t_14
  | 15 => exact zubBin_ok_64t_15
  | 16 => exact zubBin_ok_64t_16
  | 17 => exact zubBin_ok_64t_17
  | 18 => exact zubBin_ok_64t_18
  | 19 => exact zubBin_ok_64t_19
  | 20 => exact zubBin_ok_64t_20
  | 21 => exact zubBin_ok_64t_21
  | 22 => exact zubBin_ok_64t_22
  | 23 => exact zubBin_ok_64t_23
  | 24 => exact zubBin_ok_64t_24
  | 25 => exact zubBin_ok_64t_25
  | 26 => exact zubBin_ok_64t_26
  | 27 => exact zubBin_ok_64t_27
  | 28 => exact zubBin_ok_64t_28
  | 29 => exact zubBin_ok_64t_29
  | 30 => exact zubBin_ok_64t_30
  | 31 => exact zubBin_ok_64t_31
  | 32 => exact zubBin_ok_64t_32
  | 33 => exact zubBin_ok_64t_33
  | 34 => exact zubBin_ok_64t_34
  | 35 => exact zubBin_ok_64t_35
  | 36 => exact zubBin_ok_64t_36
  | 37 => exact zubBin_ok_64t_37
  | 38 => exact zubBin_ok_64t_38
  | 39 => exact zubBin_ok_64t_39
  | 40 => exact zubBin_ok_64t_40
  | 41 => exact zubBin_ok_64t_41
  | 42 => exact zubBin_ok_64t_42
  | 43 => exact zubBin_ok_64t_43
  | 44 => exact zubBin_ok_64t_44
  | 45 => exact zubBin_ok_64t_45
  | 46 => exact zubBin_ok_64t_46
  | 47 => exact zubBin_ok_64t_47
  | 48 => exact zubBin_ok_64t_48
  | 49 => exact zubBin_ok_64t_49
  | 50 => exact zubBin_ok_64t_50
  | 51 => exact zubBin_ok_64t_51
  | 52 => exact zubBin_ok_64t_52
  | 53 => exact zubBin_ok_64t_53
  | 54 => exact zubBin_ok_64t_54
  | 55 => exact zubBin_ok_64t_55
  | 56 => exact zubBin_ok_64t_56
  | 57 => exact zubBin_ok_64t_57
  | 58 => exact zubBin_ok_64t_58
  | 59 => exact zubBin_ok_64t_59
  | 60 => exact zubBin_ok_64t_60
  | 61 => exact zubBin_ok_64t_61
  | 62 => exact zubBin_ok_64t_62
  | 63 => exact zubBin_ok_64t_63
  | 64 => exact zubBin_ok_64t_64
  | 65 => exact zubBin_ok_64t_65
  | 66 => exact zubBin_ok_64t_66
  | 67 => exact zubBin_ok_64t_67
  | 68 => exact zubBin_ok_64t_68
  | 69 => exact zubBin_ok_64t_69
  | 70 => exact zubBin_ok_64t_70
  | 71 => exact zubBin_ok_64t_71
  | 72 => exact zubBin_ok_64t_72
  | 73 => exact zubBin_ok_64t_73
  | 74 => exact zubBin_ok_64t_74
  | 75 => exact zubBin_ok_64t_75
  | 76 => exact zubBin_ok_64t_76
  | 77 => exact zubBin_ok_64t_77
  | 78 => exact zubBin_ok_64t_78
  | 79 => exact zubBin_ok_64t_79
  | 80 => exact zubBin_ok_64t_80
  | 81 => exact zubBin_ok_64t_81
  | 82 => exact zubBin_ok_64t_82
  | 83 => exact zubBin_ok_64t_83
  | 84 => exact zubBin_ok_64t_84
  | 85 => exact zubBin_ok_64t_85
  | _ + 86 => simp [zubCert_64t] at hb

theorem zubBound_64_tight (R : _root_.Matrix (Fin 64) (Fin 64) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 64 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 64, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((8589131 : ℝ) / 1000000) * (∏ i : Fin 64, R i i ^ 2) ^ ((1 : ℝ) / 64) :=
  checkZubCertI_sound_split zubCert_64t zubP_64t zubQ_64t 8589131 1000000
    zubPQ_ok_64t zubPlen_ok_64t zubMeta_ok_64t zubWP_ok_64t zubWQR_ok_64t zubWQL_ok_64t zubBins_ok_64t
    zubExtra_ok_64t zubCaps_ok_64t R hupper hdiag

end HermiteSVP.Bkz.JointDZ64Tight
