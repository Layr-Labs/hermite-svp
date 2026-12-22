import Submission.FPSlideDualCerts30
import Submission.FPSlideDualCerts60
import Submission.FPSlideDualCerts60CutA
import Submission.FPSlideDualCerts60CutB
import Submission.FPSlideDualCerts60CutC

/-!
# Certified `FPSlideDualCertProvider` Instances for Level-1 (`30 → 60`) & Level-2 (`60 → 96`)

Assembles all 66 bit-for-bit verified `FastSlideDualBundle` certificates into:
- `fpCertProvider30 : FPSlideDualCertProvider 30 59 60 FPSlideDualCerts30.nodeCap30` (`≤ 3.29e39`),
- `fpCertProvider60 : FPSlideDualCertProvider 60 96 96 FPSlideDualCerts60.nodeCap60` (`≤ 2.46e63`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll

open HermiteSVP.Bkz.SlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCerts30
open HermiteSVP.Gen.FPSlideDualCerts60
open HermiteSVP.Gen.FPSlideDualCerts60CutA
open HermiteSVP.Gen.FPSlideDualCerts60CutB
open HermiteSVP.Gen.FPSlideDualCerts60CutC

private theorem cap60_cutA_eq : FPSlideDualCerts60CutA.nodeCap60Cut = nodeCap60 := rfl
private theorem cap60_cutB_eq : FPSlideDualCerts60CutB.nodeCap60Cut = nodeCap60 := rfl
private theorem cap60_cutC_eq : FPSlideDualCerts60CutC.nodeCap60Cut = nodeCap60 := rfl

/-- Level-1 (`30 → 60`, `pbCap = 59`, `s ∈ 31..60`, `nodeCap30 = 3.29e39`) certified provider. -/
theorem fpCertProvider30 : FPSlideDualCertProvider 30 59 60 nodeCap30 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases :
        s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨
        s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨
        s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fastCutBundleFP_to_provider sdTree30_31 sdTree30_31_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_32 sdTree30_32_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_33 sdTree30_33_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_34 sdTree30_34_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_35 sdTree30_35_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_36 sdTree30_36_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_37 sdTree30_37_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_38 sdTree30_38_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_39 sdTree30_39_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_40 sdTree30_40_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_41 sdTree30_41_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_42 sdTree30_42_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_43 sdTree30_43_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_44 sdTree30_44_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_45 sdTree30_45_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_46 sdTree30_46_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_47 sdTree30_47_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_48 sdTree30_48_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_49 sdTree30_49_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_50 sdTree30_50_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_51 sdTree30_51_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_52 sdTree30_52_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_53 sdTree30_53_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_54 sdTree30_54_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_55 sdTree30_55_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_56 sdTree30_56_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_57 sdTree30_57_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_58 sdTree30_58_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_59 sdTree30_59_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree30_60 sdTree30_60_ok (by decide) hpos hprof

/-- Level-2 (`60 → 96`, `pbCap = 96`, `s ∈ 61..96`, `nodeCap60 = 2.46e63`) certified provider. -/
theorem fpCertProvider60 : FPSlideDualCertProvider 60 96 96 nodeCap60 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases :
        s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨
        s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨
        s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨
        s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fastCutBundleFP_to_provider sdTree60_61 sdTree60_61_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_62 sdTree60_62_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_63 sdTree60_63_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_64 sdTree60_64_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_65 sdTree60_65_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_66 sdTree60_66_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_67 sdTree60_67_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_68 sdTree60_68_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_69 sdTree60_69_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_70 sdTree60_70_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_71 sdTree60_71_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_72 sdTree60_72_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_73 sdTree60_73_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_74 sdTree60_74_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_75 sdTree60_75_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_76 sdTree60_76_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_77 sdTree60_77_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_78 sdTree60_78_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_79 sdTree60_79_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_80 sdTree60_80_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_81 sdTree60_81_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_82 sdTree60_82_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_83 sdTree60_83_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_84 sdTree60_84_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_85 sdTree60_85_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_86 sdTree60_86_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_87 sdTree60_87_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_88 sdTree60_88_ok (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_89 (by rw [← cap60_cutA_eq]; exact sdTree60_89_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_90 (by rw [← cap60_cutA_eq]; exact sdTree60_90_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_91 (by rw [← cap60_cutA_eq]; exact sdTree60_91_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_92 (by rw [← cap60_cutA_eq]; exact sdTree60_92_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_93 (by rw [← cap60_cutA_eq]; exact sdTree60_93_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_94 (by rw [← cap60_cutA_eq]; exact sdTree60_94_ok) (by decide) hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_95 (by rw [← cap60_cutB_eq]; exact sdTree60_95_ok) sdTree60_95_c50 hpos hprof
    · exact fastCutBundleFP_to_provider sdTree60_96 (by rw [← cap60_cutC_eq]; exact sdTree60_96_ok) sdTree60_96_c50 hpos hprof

end HermiteSVP.Gen.FPSlideDualCertsAll
