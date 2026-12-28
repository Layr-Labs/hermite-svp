import Submission.BkzMath.JointDZData50T0_0
import Submission.BkzMath.JointDZData50T0_1
import Submission.BkzMath.JointDZData50T0_2
import Submission.BkzMath.JointDZData50T0_3

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_50 : ∀ b, b < zubCert_50.gamNums.length → checkZubBinI zubCert_50 zubP_50 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_50_0
  | 1 => exact zubBin_ok_50_1
  | 2 => exact zubBin_ok_50_2
  | 3 => exact zubBin_ok_50_3
  | 4 => exact zubBin_ok_50_4
  | 5 => exact zubBin_ok_50_5
  | 6 => exact zubBin_ok_50_6
  | 7 => exact zubBin_ok_50_7
  | 8 => exact zubBin_ok_50_8
  | 9 => exact zubBin_ok_50_9
  | 10 => exact zubBin_ok_50_10
  | 11 => exact zubBin_ok_50_11
  | 12 => exact zubBin_ok_50_12
  | 13 => exact zubBin_ok_50_13
  | 14 => exact zubBin_ok_50_14
  | 15 => exact zubBin_ok_50_15
  | 16 => exact zubBin_ok_50_16
  | 17 => exact zubBin_ok_50_17
  | 18 => exact zubBin_ok_50_18
  | 19 => exact zubBin_ok_50_19
  | 20 => exact zubBin_ok_50_20
  | 21 => exact zubBin_ok_50_21
  | 22 => exact zubBin_ok_50_22
  | 23 => exact zubBin_ok_50_23
  | 24 => exact zubBin_ok_50_24
  | 25 => exact zubBin_ok_50_25
  | 26 => exact zubBin_ok_50_26
  | 27 => exact zubBin_ok_50_27
  | 28 => exact zubBin_ok_50_28
  | 29 => exact zubBin_ok_50_29
  | 30 => exact zubBin_ok_50_30
  | 31 => exact zubBin_ok_50_31
  | 32 => exact zubBin_ok_50_32
  | 33 => exact zubBin_ok_50_33
  | 34 => exact zubBin_ok_50_34
  | 35 => exact zubBin_ok_50_35
  | 36 => exact zubBin_ok_50_36
  | 37 => exact zubBin_ok_50_37
  | 38 => exact zubBin_ok_50_38
  | 39 => exact zubBin_ok_50_39
  | 40 => exact zubBin_ok_50_40
  | 41 => exact zubBin_ok_50_41
  | 42 => exact zubBin_ok_50_42
  | 43 => exact zubBin_ok_50_43
  | 44 => exact zubBin_ok_50_44
  | 45 => exact zubBin_ok_50_45
  | 46 => exact zubBin_ok_50_46
  | 47 => exact zubBin_ok_50_47
  | 48 => exact zubBin_ok_50_48
  | 49 => exact zubBin_ok_50_49
  | 50 => exact zubBin_ok_50_50
  | 51 => exact zubBin_ok_50_51
  | 52 => exact zubBin_ok_50_52
  | 53 => exact zubBin_ok_50_53
  | 54 => exact zubBin_ok_50_54
  | 55 => exact zubBin_ok_50_55
  | 56 => exact zubBin_ok_50_56
  | 57 => exact zubBin_ok_50_57
  | 58 => exact zubBin_ok_50_58
  | 59 => exact zubBin_ok_50_59
  | 60 => exact zubBin_ok_50_60
  | 61 => exact zubBin_ok_50_61
  | 62 => exact zubBin_ok_50_62
  | 63 => exact zubBin_ok_50_63
  | 64 => exact zubBin_ok_50_64
  | 65 => exact zubBin_ok_50_65
  | 66 => exact zubBin_ok_50_66
  | 67 => exact zubBin_ok_50_67
  | 68 => exact zubBin_ok_50_68
  | 69 => exact zubBin_ok_50_69
  | 70 => exact zubBin_ok_50_70
  | 71 => exact zubBin_ok_50_71
  | 72 => exact zubBin_ok_50_72
  | 73 => exact zubBin_ok_50_73
  | 74 => exact zubBin_ok_50_74
  | 75 => exact zubBin_ok_50_75
  | 76 => exact zubBin_ok_50_76
  | 77 => exact zubBin_ok_50_77
  | 78 => exact zubBin_ok_50_78
  | 79 => exact zubBin_ok_50_79
  | 80 => exact zubBin_ok_50_80
  | 81 => exact zubBin_ok_50_81
  | 82 => exact zubBin_ok_50_82
  | 83 => exact zubBin_ok_50_83
  | 84 => exact zubBin_ok_50_84
  | 85 => exact zubBin_ok_50_85
  | 86 => exact zubBin_ok_50_86
  | 87 => exact zubBin_ok_50_87
  | 88 => exact zubBin_ok_50_88
  | 89 => exact zubBin_ok_50_89
  | 90 => exact zubBin_ok_50_90
  | 91 => exact zubBin_ok_50_91
  | 92 => exact zubBin_ok_50_92
  | 93 => exact zubBin_ok_50_93
  | 94 => exact zubBin_ok_50_94
  | 95 => exact zubBin_ok_50_95
  | 96 => exact zubBin_ok_50_96
  | 97 => exact zubBin_ok_50_97
  | 98 => exact zubBin_ok_50_98
  | 99 => exact zubBin_ok_50_99
  | 100 => exact zubBin_ok_50_100
  | 101 => exact zubBin_ok_50_101
  | 102 => exact zubBin_ok_50_102
  | 103 => exact zubBin_ok_50_103
  | 104 => exact zubBin_ok_50_104
  | 105 => exact zubBin_ok_50_105
  | 106 => exact zubBin_ok_50_106
  | 107 => exact zubBin_ok_50_107
  | 108 => exact zubBin_ok_50_108
  | 109 => exact zubBin_ok_50_109
  | 110 => exact zubBin_ok_50_110
  | 111 => exact zubBin_ok_50_111
  | 112 => exact zubBin_ok_50_112
  | 113 => exact zubBin_ok_50_113
  | 114 => exact zubBin_ok_50_114
  | 115 => exact zubBin_ok_50_115
  | 116 => exact zubBin_ok_50_116
  | 117 => exact zubBin_ok_50_117
  | 118 => exact zubBin_ok_50_118
  | 119 => exact zubBin_ok_50_119
  | 120 => exact zubBin_ok_50_120
  | 121 => exact zubBin_ok_50_121
  | 122 => exact zubBin_ok_50_122
  | 123 => exact zubBin_ok_50_123
  | 124 => exact zubBin_ok_50_124
  | 125 => exact zubBin_ok_50_125
  | 126 => exact zubBin_ok_50_126
  | 127 => exact zubBin_ok_50_127
  | 128 => exact zubBin_ok_50_128
  | 129 => exact zubBin_ok_50_129
  | 130 => exact zubBin_ok_50_130
  | 131 => exact zubBin_ok_50_131
  | 132 => exact zubBin_ok_50_132
  | 133 => exact zubBin_ok_50_133
  | 134 => exact zubBin_ok_50_134
  | 135 => exact zubBin_ok_50_135
  | 136 => exact zubBin_ok_50_136
  | 137 => exact zubBin_ok_50_137
  | 138 => exact zubBin_ok_50_138
  | 139 => exact zubBin_ok_50_139
  | 140 => exact zubBin_ok_50_140
  | 141 => exact zubBin_ok_50_141
  | 142 => exact zubBin_ok_50_142
  | 143 => exact zubBin_ok_50_143
  | 144 => exact zubBin_ok_50_144
  | 145 => exact zubBin_ok_50_145
  | 146 => exact zubBin_ok_50_146
  | 147 => exact zubBin_ok_50_147
  | 148 => exact zubBin_ok_50_148
  | 149 => exact zubBin_ok_50_149
  | 150 => exact zubBin_ok_50_150
  | 151 => exact zubBin_ok_50_151
  | _ + 152 => simp [zubCert_50] at hb

theorem zubBound_50 (R : _root_.Matrix (Fin 50) (Fin 50) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 50 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 50, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((699415 : ℝ) / 100000) * (∏ i : Fin 50, R i i ^ 2) ^ ((1 : ℝ) / 50) :=
  checkZubCertI_sound_split zubCert_50 zubP_50 zubQ_50 699415 100000
    zubPQ_ok_50 zubPlen_ok_50 zubMeta_ok_50 zubWP_ok_50 zubWQR_ok_50 zubWQL_ok_50 zubBins_ok_50
    zubExtra_ok_50 zubCaps_ok_50 R hupper hdiag

end HermiteSVP.Bkz.JointDZData50
