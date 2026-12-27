import Submission.FPSlideDualCerts32
import Submission.FPSlideDualCerts64A
import Submission.FPSlideDualCerts64B
import Submission.FPSlideDualCerts64C
import Submission.FPSlideDualCerts64D
import Submission.FPSlideDualCerts64Cut

/-!
# Certified `FPSlideDualCertProvider106` Instances (`32 → 64` & `64 → 104`)

Assembles all 72 verified convex-secant `SecantBundle106` certificates for `FP-SlideDual-104`:
- `fpCertProvider32`: `32 → 64` (`pbCap = 63`, `LLL = 5052206`, `slack = 1790000`, `nodeCap32 ≤ 2^124.12`)
- `fpCertProvider64`: `64 → 104` (`pbCap = 104`, `LLL = 5052206`, `slack = 136500`, `nodeCap64 ≤ 2^212.37`)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll104

open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts32
open HermiteSVP.Gen.FPSlideDualCerts64A
open HermiteSVP.Gen.FPSlideDualCerts64B
open HermiteSVP.Gen.FPSlideDualCerts64C
open HermiteSVP.Gen.FPSlideDualCerts64D
open HermiteSVP.Gen.FPSlideDualCerts64Cut

def nodeCap64 : Nat := nodeCap64A

private theorem cap64_B_eq : nodeCap64B = nodeCap64 := rfl
private theorem cap64_C_eq : nodeCap64C = nodeCap64 := rfl
private theorem cap64_D_eq : nodeCap64D = nodeCap64 := rfl
private theorem cap64_cut_eq : nodeCap64Cut = nodeCap64 := rfl

theorem fpCertProvider32 : FPSlideDualCertProvider106 32 63 64 5052206 136500 nodeCap32 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd104_32_33 sd104_32_33_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_34 sd104_32_34_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_35 sd104_32_35_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_36 sd104_32_36_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_37 sd104_32_37_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_38 sd104_32_38_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_39 sd104_32_39_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_40 sd104_32_40_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_41 sd104_32_41_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_42 sd104_32_42_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_43 sd104_32_43_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_44 sd104_32_44_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_45 sd104_32_45_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_46 sd104_32_46_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_47 sd104_32_47_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_48 sd104_32_48_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_49 sd104_32_49_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_50 sd104_32_50_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_51 sd104_32_51_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_52 sd104_32_52_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_53 sd104_32_53_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_54 sd104_32_54_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_55 sd104_32_55_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_56 sd104_32_56_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_57 sd104_32_57_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_58 sd104_32_58_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_59 sd104_32_59_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_60 sd104_32_60_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_61 sd104_32_61_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_62 sd104_32_62_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_63 sd104_32_63_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_64 sd104_32_64_ok hpos hprof

theorem fpCertProvider64 : FPSlideDualCertProvider106 64 104 104 5052206 136500 nodeCap64 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd104_64_65 sd104_64_65_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_66 sd104_64_66_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_67 sd104_64_67_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_68 sd104_64_68_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_69 sd104_64_69_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_70 sd104_64_70_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_71 sd104_64_71_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_72 sd104_64_72_ok hpos hprof
    · exact secantBundle106_to_provider sd104_64_73 sd104_64_73_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_74 sd104_64_74_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_75 sd104_64_75_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_76 sd104_64_76_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_77 sd104_64_77_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_78 sd104_64_78_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_79 sd104_64_79_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_80 sd104_64_80_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_81 sd104_64_81_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_82 sd104_64_82_ok hpos hprof
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_83 sd104_64_83_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_84 sd104_64_84_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_85 sd104_64_85_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_86 sd104_64_86_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_87 sd104_64_87_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_88 sd104_64_88_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_89 sd104_64_89_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_90 sd104_64_90_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_91 sd104_64_91_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_92 sd104_64_92_ok hpos hprof
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_93 sd104_64_93_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_94 sd104_64_94_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_95 sd104_64_95_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_96 sd104_64_96_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_97 sd104_64_97_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_98 sd104_64_98_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_99 sd104_64_99_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_100 sd104_64_100_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_101 sd104_64_101_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_102 sd104_64_102_ok hpos hprof
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_103 sd104_64_103_ok hpos hprof
    · rw [← cap64_cut_eq]; exact secantBundle106_to_provider sd104_64_104 sd104_64_104_ok hpos hprof

end HermiteSVP.Gen.FPSlideDualCertsAll104
