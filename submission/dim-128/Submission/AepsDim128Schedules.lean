import Submission.AepsDim128Sched0
import Submission.AepsDim128Sched1
import Submission.AepsDim128Sched2
import Submission.AepsDim128Sched3
import Submission.AepsDim128Sched4
import Submission.AepsDim128Sched5

set_option autoImplicit false

namespace HermiteSVP.AepsDim128Schedules
open HermiteSVP.MonotoneAeps HermiteSVP.Gen

def schedTree : Nat → AepsTree
  | 69 => tree69
  | 70 => tree70
  | 71 => tree71
  | 72 => tree72
  | 73 => tree73
  | 74 => tree74
  | 75 => tree75
  | 76 => tree76
  | 77 => tree77
  | 78 => tree78
  | 79 => tree79
  | 80 => tree80
  | 81 => tree81
  | 82 => tree82
  | 83 => tree83
  | 84 => tree84
  | 85 => tree85
  | 86 => tree86
  | 87 => tree87
  | 88 => tree88
  | 89 => tree89
  | 90 => tree90
  | 91 => tree91
  | 92 => tree92
  | 93 => tree93
  | 94 => tree94
  | 95 => tree95
  | 96 => tree96
  | 97 => tree97
  | 98 => tree98
  | 99 => tree99
  | 100 => tree100
  | 101 => tree101
  | 102 => tree102
  | 103 => tree103
  | 104 => tree104
  | 105 => tree105
  | 106 => tree106
  | 107 => tree107
  | 108 => tree108
  | 109 => tree109
  | 110 => tree110
  | 111 => tree111
  | 112 => tree112
  | 113 => tree113
  | 114 => tree114
  | 115 => tree115
  | 116 => tree116
  | 117 => tree117
  | 118 => tree118
  | 119 => tree119
  | 120 => tree120
  | 121 => tree121
  | 122 => tree122
  | 123 => tree123
  | 124 => tree124
  | 125 => tree125
  | 126 => tree126
  | 127 => tree127
  | 128 => tree128
  | n => .id n

def schedHdr : Nat → Nat × Nat
  | 69 => (60, 2)
  | 70 => (61, 4)
  | 71 => (62, 6)
  | 72 => (64, 7)
  | 73 => (66, 9)
  | 74 => (69, 11)
  | 75 => (72, 13)
  | 76 => (76, 15)
  | 77 => (80, 17)
  | 78 => (85, 19)
  | 79 => (90, 22)
  | 80 => (96, 24)
  | 81 => (102, 26)
  | 82 => (109, 28)
  | 83 => (116, 32)
  | 84 => (124, 36)
  | 85 => (133, 41)
  | 86 => (144, 46)
  | 87 => (156, 51)
  | 88 => (169, 58)
  | 89 => (184, 65)
  | 90 => (201, 71)
  | 91 => (219, 78)
  | 92 => (239, 86)
  | 93 => (261, 95)
  | 94 => (285, 105)
  | 95 => (312, 115)
  | 96 => (341, 126)
  | 97 => (373, 138)
  | 98 => (408, 151)
  | 99 => (446, 166)
  | 100 => (488, 183)
  | 101 => (534, 201)
  | 102 => (585, 221)
  | 103 => (641, 243)
  | 104 => (702, 264)
  | 105 => (768, 287)
  | 106 => (840, 312)
  | 107 => (918, 341)
  | 108 => (1004, 382)
  | 109 => (1100, 410)
  | 110 => (1203, 445)
  | 111 => (1315, 487)
  | 112 => (1437, 533)
  | 113 => (1571, 585)
  | 114 => (1718, 636)
  | 115 => (1877, 699)
  | 116 => (2052, 767)
  | 117 => (2244, 851)
  | 118 => (2457, 924)
  | 119 => (2688, 1025)
  | 120 => (2945, 1137)
  | 121 => (3230, 1251)
  | 122 => (3543, 1374)
  | 123 => (3887, 1516)
  | 124 => (4266, 1705)
  | 125 => (4693, 1919)
  | 126 => (5173, 2102)
  | 127 => (5699, 2384)
  | 128 => (6295, 2653)
  | _ => (0, 0)

def schedOps (k : Nat) : List SvpOp := stripLLL (compile false 0 k (schedTree k))
def schedChunks (k : Nat) : List (List SvpOp) := splitChunks4 (schedOps k)

def checkSchedK (k : Nat) : Bool :=
  let hdr := schedHdr k
  checkTreeAt k hdr.1 hdr.2 (schedTree k)

theorem checkSchedK_true {k : Nat} (hk69 : 69 ≤ k) (hk128 : k ≤ 128) : checkSchedK k = true := by
  interval_cases k
  · exact checkTree_69
  · exact checkTree_70
  · exact checkTree_71
  · exact checkTree_72
  · exact checkTree_73
  · exact checkTree_74
  · exact checkTree_75
  · exact checkTree_76
  · exact checkTree_77
  · exact checkTree_78
  · exact checkTree_79
  · exact checkTree_80
  · exact checkTree_81
  · exact checkTree_82
  · exact checkTree_83
  · exact checkTree_84
  · exact checkTree_85
  · exact checkTree_86
  · exact checkTree_87
  · exact checkTree_88
  · exact checkTree_89
  · exact checkTree_90
  · exact checkTree_91
  · exact checkTree_92
  · exact checkTree_93
  · exact checkTree_94
  · exact checkTree_95
  · exact checkTree_96
  · exact checkTree_97
  · exact checkTree_98
  · exact checkTree_99
  · exact checkTree_100
  · exact checkTree_101
  · exact checkTree_102
  · exact checkTree_103
  · exact checkTree_104
  · exact checkTree_105
  · exact checkTree_106
  · exact checkTree_107
  · exact checkTree_108
  · exact checkTree_109
  · exact checkTree_110
  · exact checkTree_111
  · exact checkTree_112
  · exact checkTree_113
  · exact checkTree_114
  · exact checkTree_115
  · exact checkTree_116
  · exact checkTree_117
  · exact checkTree_118
  · exact checkTree_119
  · exact checkTree_120
  · exact checkTree_121
  · exact checkTree_122
  · exact checkTree_123
  · exact checkTree_124
  · exact checkTree_125
  · exact checkTree_126
  · exact checkTree_127
  · exact checkTree_128

end HermiteSVP.AepsDim128Schedules
