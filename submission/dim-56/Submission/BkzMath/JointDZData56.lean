import Submission.BkzMath.JointDZData56T1_0
import Submission.BkzMath.JointDZData56T1_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_56 : ∀ b, b < zubCert_56.gamNums.length → checkZubBinI zubCert_56 zubP_56 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_56_0
  | 1 => exact zubBin_ok_56_1
  | 2 => exact zubBin_ok_56_2
  | 3 => exact zubBin_ok_56_3
  | 4 => exact zubBin_ok_56_4
  | 5 => exact zubBin_ok_56_5
  | 6 => exact zubBin_ok_56_6
  | 7 => exact zubBin_ok_56_7
  | 8 => exact zubBin_ok_56_8
  | 9 => exact zubBin_ok_56_9
  | 10 => exact zubBin_ok_56_10
  | 11 => exact zubBin_ok_56_11
  | 12 => exact zubBin_ok_56_12
  | 13 => exact zubBin_ok_56_13
  | 14 => exact zubBin_ok_56_14
  | 15 => exact zubBin_ok_56_15
  | 16 => exact zubBin_ok_56_16
  | 17 => exact zubBin_ok_56_17
  | 18 => exact zubBin_ok_56_18
  | 19 => exact zubBin_ok_56_19
  | 20 => exact zubBin_ok_56_20
  | 21 => exact zubBin_ok_56_21
  | 22 => exact zubBin_ok_56_22
  | 23 => exact zubBin_ok_56_23
  | 24 => exact zubBin_ok_56_24
  | 25 => exact zubBin_ok_56_25
  | 26 => exact zubBin_ok_56_26
  | 27 => exact zubBin_ok_56_27
  | 28 => exact zubBin_ok_56_28
  | 29 => exact zubBin_ok_56_29
  | 30 => exact zubBin_ok_56_30
  | 31 => exact zubBin_ok_56_31
  | 32 => exact zubBin_ok_56_32
  | 33 => exact zubBin_ok_56_33
  | 34 => exact zubBin_ok_56_34
  | 35 => exact zubBin_ok_56_35
  | 36 => exact zubBin_ok_56_36
  | 37 => exact zubBin_ok_56_37
  | 38 => exact zubBin_ok_56_38
  | 39 => exact zubBin_ok_56_39
  | 40 => exact zubBin_ok_56_40
  | 41 => exact zubBin_ok_56_41
  | 42 => exact zubBin_ok_56_42
  | 43 => exact zubBin_ok_56_43
  | 44 => exact zubBin_ok_56_44
  | 45 => exact zubBin_ok_56_45
  | 46 => exact zubBin_ok_56_46
  | 47 => exact zubBin_ok_56_47
  | 48 => exact zubBin_ok_56_48
  | 49 => exact zubBin_ok_56_49
  | 50 => exact zubBin_ok_56_50
  | 51 => exact zubBin_ok_56_51
  | 52 => exact zubBin_ok_56_52
  | 53 => exact zubBin_ok_56_53
  | 54 => exact zubBin_ok_56_54
  | 55 => exact zubBin_ok_56_55
  | 56 => exact zubBin_ok_56_56
  | 57 => exact zubBin_ok_56_57
  | 58 => exact zubBin_ok_56_58
  | 59 => exact zubBin_ok_56_59
  | 60 => exact zubBin_ok_56_60
  | 61 => exact zubBin_ok_56_61
  | 62 => exact zubBin_ok_56_62
  | 63 => exact zubBin_ok_56_63
  | 64 => exact zubBin_ok_56_64
  | 65 => exact zubBin_ok_56_65
  | 66 => exact zubBin_ok_56_66
  | 67 => exact zubBin_ok_56_67
  | 68 => exact zubBin_ok_56_68
  | 69 => exact zubBin_ok_56_69
  | 70 => exact zubBin_ok_56_70
  | 71 => exact zubBin_ok_56_71
  | 72 => exact zubBin_ok_56_72
  | 73 => exact zubBin_ok_56_73
  | 74 => exact zubBin_ok_56_74
  | 75 => exact zubBin_ok_56_75
  | 76 => exact zubBin_ok_56_76
  | 77 => exact zubBin_ok_56_77
  | 78 => exact zubBin_ok_56_78
  | 79 => exact zubBin_ok_56_79
  | 80 => exact zubBin_ok_56_80
  | 81 => exact zubBin_ok_56_81
  | 82 => exact zubBin_ok_56_82
  | 83 => exact zubBin_ok_56_83
  | 84 => exact zubBin_ok_56_84
  | 85 => exact zubBin_ok_56_85
  | 86 => exact zubBin_ok_56_86
  | 87 => exact zubBin_ok_56_87
  | 88 => exact zubBin_ok_56_88
  | 89 => exact zubBin_ok_56_89
  | 90 => exact zubBin_ok_56_90
  | 91 => exact zubBin_ok_56_91
  | 92 => exact zubBin_ok_56_92
  | 93 => exact zubBin_ok_56_93
  | 94 => exact zubBin_ok_56_94
  | 95 => exact zubBin_ok_56_95
  | 96 => exact zubBin_ok_56_96
  | 97 => exact zubBin_ok_56_97
  | 98 => exact zubBin_ok_56_98
  | 99 => exact zubBin_ok_56_99
  | 100 => exact zubBin_ok_56_100
  | 101 => exact zubBin_ok_56_101
  | 102 => exact zubBin_ok_56_102
  | 103 => exact zubBin_ok_56_103
  | 104 => exact zubBin_ok_56_104
  | 105 => exact zubBin_ok_56_105
  | 106 => exact zubBin_ok_56_106
  | 107 => exact zubBin_ok_56_107
  | 108 => exact zubBin_ok_56_108
  | 109 => exact zubBin_ok_56_109
  | 110 => exact zubBin_ok_56_110
  | 111 => exact zubBin_ok_56_111
  | 112 => exact zubBin_ok_56_112
  | 113 => exact zubBin_ok_56_113
  | 114 => exact zubBin_ok_56_114
  | 115 => exact zubBin_ok_56_115
  | 116 => exact zubBin_ok_56_116
  | 117 => exact zubBin_ok_56_117
  | 118 => exact zubBin_ok_56_118
  | 119 => exact zubBin_ok_56_119
  | 120 => exact zubBin_ok_56_120
  | 121 => exact zubBin_ok_56_121
  | 122 => exact zubBin_ok_56_122
  | 123 => exact zubBin_ok_56_123
  | 124 => exact zubBin_ok_56_124
  | 125 => exact zubBin_ok_56_125
  | 126 => exact zubBin_ok_56_126
  | 127 => exact zubBin_ok_56_127
  | 128 => exact zubBin_ok_56_128
  | 129 => exact zubBin_ok_56_129
  | 130 => exact zubBin_ok_56_130
  | 131 => exact zubBin_ok_56_131
  | 132 => exact zubBin_ok_56_132
  | 133 => exact zubBin_ok_56_133
  | 134 => exact zubBin_ok_56_134
  | 135 => exact zubBin_ok_56_135
  | 136 => exact zubBin_ok_56_136
  | 137 => exact zubBin_ok_56_137
  | 138 => exact zubBin_ok_56_138
  | 139 => exact zubBin_ok_56_139
  | 140 => exact zubBin_ok_56_140
  | 141 => exact zubBin_ok_56_141
  | _ + 142 => simp [zubCert_56] at hb

theorem zubBound_56 (R : _root_.Matrix (Fin 56) (Fin 56) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 56 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 56, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((769013 : ℝ) / 100000) * (∏ i : Fin 56, R i i ^ 2) ^ ((1 : ℝ) / 56) :=
  checkZubCertI_sound_split zubCert_56 zubP_56 zubQ_56 769013 100000
    zubPQ_ok_56 zubPlen_ok_56 zubMeta_ok_56 zubWP_ok_56 zubWQR_ok_56 zubWQL_ok_56 zubBins_ok_56
    zubExtra_ok_56 zubCaps_ok_56 R hupper hdiag

end HermiteSVP.Bkz.JointDZData56
