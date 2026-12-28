import Submission.BkzMath.JointDZData64T0_0
import Submission.BkzMath.JointDZData64T0_1
import Submission.BkzMath.JointDZData64T0_2
import Submission.BkzMath.JointDZData64T0_3

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_64 : ∀ b, b < zubCert_64.gamNums.length → checkZubBinI zubCert_64 zubP_64 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_64_0
  | 1 => exact zubBin_ok_64_1
  | 2 => exact zubBin_ok_64_2
  | 3 => exact zubBin_ok_64_3
  | 4 => exact zubBin_ok_64_4
  | 5 => exact zubBin_ok_64_5
  | 6 => exact zubBin_ok_64_6
  | 7 => exact zubBin_ok_64_7
  | 8 => exact zubBin_ok_64_8
  | 9 => exact zubBin_ok_64_9
  | 10 => exact zubBin_ok_64_10
  | 11 => exact zubBin_ok_64_11
  | 12 => exact zubBin_ok_64_12
  | 13 => exact zubBin_ok_64_13
  | 14 => exact zubBin_ok_64_14
  | 15 => exact zubBin_ok_64_15
  | 16 => exact zubBin_ok_64_16
  | 17 => exact zubBin_ok_64_17
  | 18 => exact zubBin_ok_64_18
  | 19 => exact zubBin_ok_64_19
  | 20 => exact zubBin_ok_64_20
  | 21 => exact zubBin_ok_64_21
  | 22 => exact zubBin_ok_64_22
  | 23 => exact zubBin_ok_64_23
  | 24 => exact zubBin_ok_64_24
  | 25 => exact zubBin_ok_64_25
  | 26 => exact zubBin_ok_64_26
  | 27 => exact zubBin_ok_64_27
  | 28 => exact zubBin_ok_64_28
  | 29 => exact zubBin_ok_64_29
  | 30 => exact zubBin_ok_64_30
  | 31 => exact zubBin_ok_64_31
  | 32 => exact zubBin_ok_64_32
  | 33 => exact zubBin_ok_64_33
  | 34 => exact zubBin_ok_64_34
  | 35 => exact zubBin_ok_64_35
  | 36 => exact zubBin_ok_64_36
  | 37 => exact zubBin_ok_64_37
  | 38 => exact zubBin_ok_64_38
  | 39 => exact zubBin_ok_64_39
  | 40 => exact zubBin_ok_64_40
  | 41 => exact zubBin_ok_64_41
  | 42 => exact zubBin_ok_64_42
  | 43 => exact zubBin_ok_64_43
  | 44 => exact zubBin_ok_64_44
  | 45 => exact zubBin_ok_64_45
  | 46 => exact zubBin_ok_64_46
  | 47 => exact zubBin_ok_64_47
  | 48 => exact zubBin_ok_64_48
  | 49 => exact zubBin_ok_64_49
  | 50 => exact zubBin_ok_64_50
  | 51 => exact zubBin_ok_64_51
  | 52 => exact zubBin_ok_64_52
  | 53 => exact zubBin_ok_64_53
  | 54 => exact zubBin_ok_64_54
  | 55 => exact zubBin_ok_64_55
  | 56 => exact zubBin_ok_64_56
  | 57 => exact zubBin_ok_64_57
  | 58 => exact zubBin_ok_64_58
  | 59 => exact zubBin_ok_64_59
  | 60 => exact zubBin_ok_64_60
  | 61 => exact zubBin_ok_64_61
  | 62 => exact zubBin_ok_64_62
  | 63 => exact zubBin_ok_64_63
  | 64 => exact zubBin_ok_64_64
  | 65 => exact zubBin_ok_64_65
  | 66 => exact zubBin_ok_64_66
  | 67 => exact zubBin_ok_64_67
  | 68 => exact zubBin_ok_64_68
  | 69 => exact zubBin_ok_64_69
  | 70 => exact zubBin_ok_64_70
  | 71 => exact zubBin_ok_64_71
  | 72 => exact zubBin_ok_64_72
  | 73 => exact zubBin_ok_64_73
  | 74 => exact zubBin_ok_64_74
  | _ + 75 => simp [zubCert_64] at hb

theorem zubBound_64 (R : _root_.Matrix (Fin 64) (Fin 64) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 64 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 64, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((8589138 : ℝ) / 1000000) * (∏ i : Fin 64, R i i ^ 2) ^ ((1 : ℝ) / 64) :=
  checkZubCertI_sound_split zubCert_64 zubP_64 zubQ_64 8589138 1000000
    zubPQ_ok_64 zubPlen_ok_64 zubMeta_ok_64 zubWP_ok_64 zubWQR_ok_64 zubWQL_ok_64 zubBins_ok_64
    zubExtra_ok_64 zubCaps_ok_64 R hupper hdiag

end HermiteSVP.Bkz.JointDZData64
