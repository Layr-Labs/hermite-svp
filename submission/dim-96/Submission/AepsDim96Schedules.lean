import Submission.AepsDim96Sched0
import Submission.AepsDim96Sched1
import Submission.AepsDim96Sched2
import Submission.AepsDim96Sched3

set_option autoImplicit false

namespace HermiteSVP.AepsDim96Schedules
open HermiteSVP.MonotoneAeps HermiteSVP.Gen

def schedTree : Nat → AepsTree
  | 56 => tree56
  | 57 => tree57
  | 58 => tree58
  | 59 => tree59
  | 60 => tree60
  | 61 => tree61
  | 62 => tree62
  | 63 => tree63
  | 64 => tree64
  | 65 => tree65
  | 66 => tree66
  | 67 => tree67
  | 68 => tree68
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
  | n => .id n

def schedHdr : Nat → Nat × Nat
  | 56 => (41, 2)
  | 57 => (42, 4)
  | 58 => (43, 6)
  | 59 => (45, 8)
  | 60 => (47, 10)
  | 61 => (50, 12)
  | 62 => (53, 15)
  | 63 => (57, 17)
  | 64 => (62, 20)
  | 65 => (67, 23)
  | 66 => (73, 28)
  | 67 => (80, 33)
  | 68 => (89, 40)
  | 69 => (99, 47)
  | 70 => (111, 56)
  | 71 => (125, 64)
  | 72 => (141, 74)
  | 73 => (160, 85)
  | 74 => (182, 98)
  | 75 => (207, 112)
  | 76 => (235, 129)
  | 77 => (268, 147)
  | 78 => (305, 169)
  | 79 => (348, 193)
  | 80 => (397, 219)
  | 81 => (452, 249)
  | 82 => (515, 285)
  | 83 => (587, 324)
  | 84 => (668, 371)
  | 85 => (761, 423)
  | 86 => (867, 483)
  | 87 => (988, 551)
  | 88 => (1126, 631)
  | 89 => (1284, 733)
  | 90 => (1468, 841)
  | 91 => (1679, 968)
  | 92 => (1921, 1122)
  | 93 => (2202, 1311)
  | 94 => (2530, 1543)
  | 95 => (2916, 1836)
  | 96 => (3375, 2244)
  | _ => (0, 0)

def schedOps (k : Nat) : List SvpOp := stripLLL (compile false 0 k (schedTree k))
def schedChunks (k : Nat) : List (List SvpOp) := splitChunks4 (schedOps k)

def checkSchedK (k : Nat) : Bool :=
  let hdr := schedHdr k
  checkTreeAt k hdr.1 hdr.2 (schedTree k)

theorem checkSchedK_true {k : Nat} (hk56 : 56 ≤ k) (hk96 : k ≤ 96) : checkSchedK k = true := by
  interval_cases k
  · exact checkTree_56
  · exact checkTree_57
  · exact checkTree_58
  · exact checkTree_59
  · exact checkTree_60
  · exact checkTree_61
  · exact checkTree_62
  · exact checkTree_63
  · exact checkTree_64
  · exact checkTree_65
  · exact checkTree_66
  · exact checkTree_67
  · exact checkTree_68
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

end HermiteSVP.AepsDim96Schedules
