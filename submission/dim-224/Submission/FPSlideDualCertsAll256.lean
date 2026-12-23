import Submission.FPSlideDualCerts28
import Submission.FPSlideDualCerts56A
import Submission.FPSlideDualCerts56B
import Submission.FPSlideDualCerts56Cut
import Submission.FPSlideDualCerts90A
import Submission.FPSlideDualCerts90B
import Submission.FPSlideDualCerts90Cut

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll256

open HermiteSVP.Gen.FPSlideDualCut126
open HermiteSVP.Gen.FPSlideDualCerts28
open HermiteSVP.Gen.FPSlideDualCerts56A
open HermiteSVP.Gen.FPSlideDualCerts56B
open HermiteSVP.Gen.FPSlideDualCerts56Cut
open HermiteSVP.Gen.FPSlideDualCerts90A
open HermiteSVP.Gen.FPSlideDualCerts90B
open HermiteSVP.Gen.FPSlideDualCerts90Cut

def nodeCap56 : Nat := nodeCap56Cut
def nodeCap90 : Nat := nodeCap90Cut

private theorem cap56_A_eq : nodeCap56A = nodeCap56 := rfl
private theorem cap56_B_eq : nodeCap56B = nodeCap56 := rfl
private theorem cap90_A_eq : nodeCap90A = nodeCap90 := rfl
private theorem cap90_B_eq : nodeCap90B = nodeCap90 := rfl

theorem fpCertProvider28 : FPSlideDualCertProvider126 28 55 56 5052206 136500 nodeCap28 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 29 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle126_to_provider sd256_28_29 sd256_28_29_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_30 sd256_28_30_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_31 sd256_28_31_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_32 sd256_28_32_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_33 sd256_28_33_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_34 sd256_28_34_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_35 sd256_28_35_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_36 sd256_28_36_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_37 sd256_28_37_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_38 sd256_28_38_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_39 sd256_28_39_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_40 sd256_28_40_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_41 sd256_28_41_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_42 sd256_28_42_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_43 sd256_28_43_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_44 sd256_28_44_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_45 sd256_28_45_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_46 sd256_28_46_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_47 sd256_28_47_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_48 sd256_28_48_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_49 sd256_28_49_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_50 sd256_28_50_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_51 sd256_28_51_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_52 sd256_28_52_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_53 sd256_28_53_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_54 sd256_28_54_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_55 sd256_28_55_ok hpos hprof
    · exact secantBundle126_to_provider sd256_28_56 sd256_28_56_ok hpos hprof

theorem fpCertProvider56 : FPSlideDualCertProvider126 56 90 90 5052206 136500 nodeCap56 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_57 sd256_56_57_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_58 sd256_56_58_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_59 sd256_56_59_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_60 sd256_56_60_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_61 sd256_56_61_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_62 sd256_56_62_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_63 sd256_56_63_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_64 sd256_56_64_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_65 sd256_56_65_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_66 sd256_56_66_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_67 sd256_56_67_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_68 sd256_56_68_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_69 sd256_56_69_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_70 sd256_56_70_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_71 sd256_56_71_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_72 sd256_56_72_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_73 sd256_56_73_ok hpos hprof
    · rw [← cap56_A_eq]; exact secantBundle126_to_provider sd256_56_74 sd256_56_74_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_75 sd256_56_75_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_76 sd256_56_76_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_77 sd256_56_77_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_78 sd256_56_78_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_79 sd256_56_79_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_80 sd256_56_80_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_81 sd256_56_81_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_82 sd256_56_82_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_83 sd256_56_83_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_84 sd256_56_84_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_85 sd256_56_85_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_86 sd256_56_86_ok hpos hprof
    · rw [← cap56_B_eq]; exact secantBundle126_to_provider sd256_56_87 sd256_56_87_ok hpos hprof
    · exact secantBundle126_to_provider sd256_56_88 sd256_56_88_ok hpos hprof
    · exact secantBundle126_to_provider sd256_56_89 sd256_56_89_ok hpos hprof
    · exact secantBundle126_to_provider sd256_56_90 sd256_56_90_ok hpos hprof

theorem fpCertProvider90 : FPSlideDualCertProvider126 90 120 120 5052206 136500 nodeCap90 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 ∨ s = 107 ∨ s = 108 ∨ s = 109 ∨ s = 110 ∨ s = 111 ∨ s = 112 ∨ s = 113 ∨ s = 114 ∨ s = 115 ∨ s = 116 ∨ s = 117 ∨ s = 118 ∨ s = 119 ∨ s = 120 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_91 sd256_90_91_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_92 sd256_90_92_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_93 sd256_90_93_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_94 sd256_90_94_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_95 sd256_90_95_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_96 sd256_90_96_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_97 sd256_90_97_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_98 sd256_90_98_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_99 sd256_90_99_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_100 sd256_90_100_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_101 sd256_90_101_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_102 sd256_90_102_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_103 sd256_90_103_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_104 sd256_90_104_ok hpos hprof
    · rw [← cap90_A_eq]; exact secantBundle126_to_provider sd256_90_105 sd256_90_105_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_106 sd256_90_106_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_107 sd256_90_107_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_108 sd256_90_108_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_109 sd256_90_109_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_110 sd256_90_110_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_111 sd256_90_111_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_112 sd256_90_112_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_113 sd256_90_113_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_114 sd256_90_114_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_115 sd256_90_115_ok hpos hprof
    · rw [← cap90_B_eq]; exact secantBundle126_to_provider sd256_90_116 sd256_90_116_ok hpos hprof
    · exact secantBundle126_to_provider sd256_90_117 sd256_90_117_ok hpos hprof
    · exact secantBundle126_to_provider sd256_90_118 sd256_90_118_ok hpos hprof
    · exact secantBundle126_to_provider sd256_90_119 sd256_90_119_ok hpos hprof
    · exact secantBundle126_to_provider sd256_90_120 sd256_90_120_ok hpos hprof

end HermiteSVP.Gen.FPSlideDualCertsAll256
