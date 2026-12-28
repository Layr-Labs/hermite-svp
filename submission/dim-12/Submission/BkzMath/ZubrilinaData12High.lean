import Submission.BkzMath.ZubrilinaData12HighLagP
import Submission.BkzMath.ZubrilinaData12HighLagQ
import Submission.BkzMath.ZubrilinaData12HighMeta
import Submission.BkzMath.ZubrilinaData12HighTailP
import Submission.BkzMath.ZubrilinaData12HighTailQ
import Submission.BkzMath.ZubrilinaData12HighBin0
import Submission.BkzMath.ZubrilinaData12HighBin1
import Submission.BkzMath.ZubrilinaData12HighBin2
import Submission.BkzMath.ZubrilinaData12HighBin3
import Submission.BkzMath.ZubrilinaData12HighBin4
import Submission.BkzMath.ZubrilinaData12HighBin5
import Submission.BkzMath.ZubrilinaData12HighBin6
import Submission.BkzMath.ZubrilinaData12HighBin7
import Submission.BkzMath.ZubrilinaData12HighBin8
import Submission.BkzMath.ZubrilinaData12HighBin9
import Submission.BkzMath.ZubrilinaData12HighBin10
import Submission.BkzMath.ZubrilinaData12HighBin11
import Submission.BkzMath.ZubrilinaData12HighBin12
import Submission.BkzMath.ZubrilinaData12HighBin13
import Submission.BkzMath.ZubrilinaData12HighBin14
import Submission.BkzMath.ZubrilinaData12HighBin15
import Submission.BkzMath.ZubrilinaData12HighBin16
import Submission.BkzMath.ZubrilinaData12HighBin17
import Submission.BkzMath.ZubrilinaData12HighBin18
import Submission.BkzMath.ZubrilinaData12HighBin19
import Submission.BkzMath.ZubrilinaData12HighBin20
import Submission.BkzMath.ZubrilinaData12HighBin21
import Submission.BkzMath.ZubrilinaData12HighBin22
import Submission.BkzMath.ZubrilinaData12HighSignP0
import Submission.BkzMath.ZubrilinaData12HighSignP1
import Submission.BkzMath.ZubrilinaData12HighSignP2
import Submission.BkzMath.ZubrilinaData12HighSignQ0
import Submission.BkzMath.ZubrilinaData12HighSignQ1
import Submission.BkzMath.ZubrilinaData12HighSignQ2
import Submission.BkzMath.ZubrilinaData12HighSignQ3
import Submission.BkzMath.ZubrilinaData12HighSignQ4
import Submission.BkzMath.ZubrilinaData12HighSignQ5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

private theorem allBin : ∀ b, b < 180 → binOK b := by
  intro b hb
  match b with
  | 0 => exact checkBin_0
  | 1 => exact checkBin_1
  | 2 => exact checkBin_2
  | 3 => exact checkBin_3
  | 4 => exact checkBin_4
  | 5 => exact checkBin_5
  | 6 => exact checkBin_6
  | 7 => exact checkBin_7
  | 8 => exact checkBin_8
  | 9 => exact checkBin_9
  | 10 => exact checkBin_10
  | 11 => exact checkBin_11
  | 12 => exact checkBin_12
  | 13 => exact checkBin_13
  | 14 => exact checkBin_14
  | 15 => exact checkBin_15
  | 16 => exact checkBin_16
  | 17 => exact checkBin_17
  | 18 => exact checkBin_18
  | 19 => exact checkBin_19
  | 20 => exact checkBin_20
  | 21 => exact checkBin_21
  | 22 => exact checkBin_22
  | 23 => exact checkBin_23
  | 24 => exact checkBin_24
  | 25 => exact checkBin_25
  | 26 => exact checkBin_26
  | 27 => exact checkBin_27
  | 28 => exact checkBin_28
  | 29 => exact checkBin_29
  | 30 => exact checkBin_30
  | 31 => exact checkBin_31
  | 32 => exact checkBin_32
  | 33 => exact checkBin_33
  | 34 => exact checkBin_34
  | 35 => exact checkBin_35
  | 36 => exact checkBin_36
  | 37 => exact checkBin_37
  | 38 => exact checkBin_38
  | 39 => exact checkBin_39
  | 40 => exact checkBin_40
  | 41 => exact checkBin_41
  | 42 => exact checkBin_42
  | 43 => exact checkBin_43
  | 44 => exact checkBin_44
  | 45 => exact checkBin_45
  | 46 => exact checkBin_46
  | 47 => exact checkBin_47
  | 48 => exact checkBin_48
  | 49 => exact checkBin_49
  | 50 => exact checkBin_50
  | 51 => exact checkBin_51
  | 52 => exact checkBin_52
  | 53 => exact checkBin_53
  | 54 => exact checkBin_54
  | 55 => exact checkBin_55
  | 56 => exact checkBin_56
  | 57 => exact checkBin_57
  | 58 => exact checkBin_58
  | 59 => exact checkBin_59
  | 60 => exact checkBin_60
  | 61 => exact checkBin_61
  | 62 => exact checkBin_62
  | 63 => exact checkBin_63
  | 64 => exact checkBin_64
  | 65 => exact checkBin_65
  | 66 => exact checkBin_66
  | 67 => exact checkBin_67
  | 68 => exact checkBin_68
  | 69 => exact checkBin_69
  | 70 => exact checkBin_70
  | 71 => exact checkBin_71
  | 72 => exact checkBin_72
  | 73 => exact checkBin_73
  | 74 => exact checkBin_74
  | 75 => exact checkBin_75
  | 76 => exact checkBin_76
  | 77 => exact checkBin_77
  | 78 => exact checkBin_78
  | 79 => exact checkBin_79
  | 80 => exact checkBin_80
  | 81 => exact checkBin_81
  | 82 => exact checkBin_82
  | 83 => exact checkBin_83
  | 84 => exact checkBin_84
  | 85 => exact checkBin_85
  | 86 => exact checkBin_86
  | 87 => exact checkBin_87
  | 88 => exact checkBin_88
  | 89 => exact checkBin_89
  | 90 => exact checkBin_90
  | 91 => exact checkBin_91
  | 92 => exact checkBin_92
  | 93 => exact checkBin_93
  | 94 => exact checkBin_94
  | 95 => exact checkBin_95
  | 96 => exact checkBin_96
  | 97 => exact checkBin_97
  | 98 => exact checkBin_98
  | 99 => exact checkBin_99
  | 100 => exact checkBin_100
  | 101 => exact checkBin_101
  | 102 => exact checkBin_102
  | 103 => exact checkBin_103
  | 104 => exact checkBin_104
  | 105 => exact checkBin_105
  | 106 => exact checkBin_106
  | 107 => exact checkBin_107
  | 108 => exact checkBin_108
  | 109 => exact checkBin_109
  | 110 => exact checkBin_110
  | 111 => exact checkBin_111
  | 112 => exact checkBin_112
  | 113 => exact checkBin_113
  | 114 => exact checkBin_114
  | 115 => exact checkBin_115
  | 116 => exact checkBin_116
  | 117 => exact checkBin_117
  | 118 => exact checkBin_118
  | 119 => exact checkBin_119
  | 120 => exact checkBin_120
  | 121 => exact checkBin_121
  | 122 => exact checkBin_122
  | 123 => exact checkBin_123
  | 124 => exact checkBin_124
  | 125 => exact checkBin_125
  | 126 => exact checkBin_126
  | 127 => exact checkBin_127
  | 128 => exact checkBin_128
  | 129 => exact checkBin_129
  | 130 => exact checkBin_130
  | 131 => exact checkBin_131
  | 132 => exact checkBin_132
  | 133 => exact checkBin_133
  | 134 => exact checkBin_134
  | 135 => exact checkBin_135
  | 136 => exact checkBin_136
  | 137 => exact checkBin_137
  | 138 => exact checkBin_138
  | 139 => exact checkBin_139
  | 140 => exact checkBin_140
  | 141 => exact checkBin_141
  | 142 => exact checkBin_142
  | 143 => exact checkBin_143
  | 144 => exact checkBin_144
  | 145 => exact checkBin_145
  | 146 => exact checkBin_146
  | 147 => exact checkBin_147
  | 148 => exact checkBin_148
  | 149 => exact checkBin_149
  | 150 => exact checkBin_150
  | 151 => exact checkBin_151
  | 152 => exact checkBin_152
  | 153 => exact checkBin_153
  | 154 => exact checkBin_154
  | 155 => exact checkBin_155
  | 156 => exact checkBin_156
  | 157 => exact checkBin_157
  | 158 => exact checkBin_158
  | 159 => exact checkBin_159
  | 160 => exact checkBin_160
  | 161 => exact checkBin_161
  | 162 => exact checkBin_162
  | 163 => exact checkBin_163
  | 164 => exact checkBin_164
  | 165 => exact checkBin_165
  | 166 => exact checkBin_166
  | 167 => exact checkBin_167
  | 168 => exact checkBin_168
  | 169 => exact checkBin_169
  | 170 => exact checkBin_170
  | 171 => exact checkBin_171
  | 172 => exact checkBin_172
  | 173 => exact checkBin_173
  | 174 => exact checkBin_174
  | 175 => exact checkBin_175
  | 176 => exact checkBin_176
  | 177 => exact checkBin_177
  | 178 => exact checkBin_178
  | 179 => exact checkBin_179
  | _ + 180 => omega

private theorem allSignP : ∀ b, b < 18 → signOK (polyScaleI (-1) radialP) pEdges b := by
  intro b hb
  match b with
  | 0 => exact checkSignP_0
  | 1 => exact checkSignP_1
  | 2 => exact checkSignP_2
  | 3 => exact checkSignP_3
  | 4 => exact checkSignP_4
  | 5 => exact checkSignP_5
  | 6 => exact checkSignP_6
  | 7 => exact checkSignP_7
  | 8 => exact checkSignP_8
  | 9 => exact checkSignP_9
  | 10 => exact checkSignP_10
  | 11 => exact checkSignP_11
  | 12 => exact checkSignP_12
  | 13 => exact checkSignP_13
  | 14 => exact checkSignP_14
  | 15 => exact checkSignP_15
  | 16 => exact checkSignP_16
  | 17 => exact checkSignP_17
  | _ + 18 => omega

private theorem allSignQ : ∀ b, b < 41 → signOK radialQ qEdges b := by
  intro b hb
  match b with
  | 0 => exact checkSignQ_0
  | 1 => exact checkSignQ_1
  | 2 => exact checkSignQ_2
  | 3 => exact checkSignQ_3
  | 4 => exact checkSignQ_4
  | 5 => exact checkSignQ_5
  | 6 => exact checkSignQ_6
  | 7 => exact checkSignQ_7
  | 8 => exact checkSignQ_8
  | 9 => exact checkSignQ_9
  | 10 => exact checkSignQ_10
  | 11 => exact checkSignQ_11
  | 12 => exact checkSignQ_12
  | 13 => exact checkSignQ_13
  | 14 => exact checkSignQ_14
  | 15 => exact checkSignQ_15
  | 16 => exact checkSignQ_16
  | 17 => exact checkSignQ_17
  | 18 => exact checkSignQ_18
  | 19 => exact checkSignQ_19
  | 20 => exact checkSignQ_20
  | 21 => exact checkSignQ_21
  | 22 => exact checkSignQ_22
  | 23 => exact checkSignQ_23
  | 24 => exact checkSignQ_24
  | 25 => exact checkSignQ_25
  | 26 => exact checkSignQ_26
  | 27 => exact checkSignQ_27
  | 28 => exact checkSignQ_28
  | 29 => exact checkSignQ_29
  | 30 => exact checkSignQ_30
  | 31 => exact checkSignQ_31
  | 32 => exact checkSignQ_32
  | 33 => exact checkSignQ_33
  | 34 => exact checkSignQ_34
  | 35 => exact checkSignQ_35
  | 36 => exact checkSignQ_36
  | 37 => exact checkSignQ_37
  | 38 => exact checkSignQ_38
  | 39 => exact checkSignQ_39
  | 40 => exact checkSignQ_40
  | _ + 41 => omega

private theorem pSign (u : ℝ) (hu : ((radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0 : Nat) : ℝ) /
    ((radialCert.tau0Den * radialCert.eDen : Nat) : ℝ) ≤ u) : polyEvalR radialP u ≤ 0 := by
  have hv : 0 ≤ polyEvalR (polyScaleI (-1) radialP) u := by
    by_cases h : u ≤ 700
    · apply packedCover_nonneg _ pEdges signDen 18 (by decide) allSignP u
      · have heq : (pEdges.getD 0 0 : ℝ) / signDen =
            ((radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0 : Nat) : ℝ) /
            ((radialCert.tau0Den * radialCert.eDen : Nat) : ℝ) := by norm_num [pEdges, signDen, radialCert]
        rwa [heq]
      · have heq : (pEdges.getD 18 0 : ℝ) / signDen = 700 := by norm_num [pEdges, signDen]
        rwa [heq]
      · decide
    · exact shiftTail_nonneg _ 700 tailP u (by norm_num; exact le_of_lt (lt_of_not_ge h))
  rw [polyEvalR_scale] at hv
  norm_num at hv
  linarith

private theorem qSign (u : ℝ) (hu : 0 ≤ u) : 0 ≤ polyEvalR radialQ u := by
  by_cases h : u ≤ 700
  · apply packedCover_nonneg _ qEdges signDen 41 (by decide) allSignQ u
    · have heq : (qEdges.getD 0 0 : ℝ) / signDen = 0 := by norm_num [qEdges, signDen]
      rwa [heq]
    · have heq : (qEdges.getD 41 0 : ℝ) / signDen = 700 := by norm_num [qEdges, signDen]
      rwa [heq]
    · decide
  · exact shiftTail_nonneg _ 700 tailQ u (by norm_num; exact le_of_lt (lt_of_not_ge h))

theorem zubBound_12
    (R : _root_.Matrix (Fin 12) (Fin 12) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 12, 0 < R i i) :
    ∃ v : Fin 12 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 12, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((2435447691 : ℝ) / (1000000000 : ℝ)) * (∏ i : Fin 12, R i i ^ 2) ^ ((1 : ℝ) / (12 : ℝ)) :=
  checkPackedCert_sound radialCert radialP radialQ 2435447691 1000000000
    radialP_eq radialQ_eq radialMeta_ok pSign qSign (fun b hb => allBin b hb) R hupper hdiag

#print axioms zubBound_12

end HermiteSVP.Bkz.ZubrilinaData12High
