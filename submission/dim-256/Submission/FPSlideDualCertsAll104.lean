import Submission.FPSlideDualCerts24
import Submission.FPSlideDualCerts32
import Submission.FPSlideDualCerts64A
import Submission.FPSlideDualCerts64B
import Submission.FPSlideDualCerts64C
import Submission.FPSlideDualCerts64D
import Submission.FPSlideDualCerts64Cut
import Submission.FPSlideDualCerts64E

/-!
# Certified `FPSlideDualCertProvider106` Instances (`32 → 64` & `64 → 106`)

Assembles all 74 verified convex-secant `SecantBundle106` certificates for `FP-SlideDual-106`:
- `fpCertProvider32`: `32 → 64` (`pbCap = 63`, `LLL = 5052206`, `slack = 136500`, `nodeCap32 ≤ 2^124.12`)
- `fpCertProvider64`: `64 → 106` (`pbCap = 106`, `LLL = 5052206`, `slack = 136500`, `nodeCap64 ≤ 2^212.37`)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCertsAll104

open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts24
open HermiteSVP.Gen.FPSlideDualCerts32
open HermiteSVP.Gen.FPSlideDualCerts64A
open HermiteSVP.Gen.FPSlideDualCerts64B
open HermiteSVP.Gen.FPSlideDualCerts64C
open HermiteSVP.Gen.FPSlideDualCerts64D
open HermiteSVP.Gen.FPSlideDualCerts64Cut
open HermiteSVP.Gen.FPSlideDualCerts64E

def nodeCap64 : Nat := nodeCap64A

private theorem cap64_B_eq : nodeCap64B = nodeCap64 := rfl
private theorem cap64_C_eq : nodeCap64C = nodeCap64 := rfl
private theorem cap64_D_eq : nodeCap64D = nodeCap64 := rfl
private theorem cap64_cut_eq : nodeCap64Cut = nodeCap64 := rfl
private theorem cap64_E_eq : nodeCap64E = nodeCap64 := rfl

private theorem shrinkPbCap {s β₁ pb1 pb2 lll slack : Nat} {d : Nat → ℝ}
    (hlo : β₁ < pb1) (hle : pb1 ≤ pb2)
    (hp : SlideDualProfile106 s β₁ pb2 lll slack d) :
    SlideDualProfile106 s β₁ pb1 lll slack d where
  hβ := hp.hβ
  hβ106 := hp.hβ106
  hpb_lo := hlo
  hpb_hi := hle.trans hp.hpb_hi
  hs_lo := hp.hs_lo
  hs_hi := hp.hs_hi
  hd0 := hp.hd0
  hlll := hp.hlll
  htrim := hp.htrim
  hp0 := hp.hp0
  hpb := fun m hm1 hm2 => hp.hpb m hm1 (hm2.trans (min_le_min_right s hle))
  hdual := hp.hdual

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

theorem fpCertProvider64 : FPSlideDualCertProvider106 64 106 106 5052206 136500 nodeCap64 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd104_64_65 sd104_64_65_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_66 sd104_64_66_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_67 sd104_64_67_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_68 sd104_64_68_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_69 sd104_64_69_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_70 sd104_64_70_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_71 sd104_64_71_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_72 sd104_64_72_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · exact secantBundle106_to_provider sd104_64_73 sd104_64_73_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_74 sd104_64_74_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_75 sd104_64_75_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_76 sd104_64_76_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_77 sd104_64_77_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_78 sd104_64_78_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_79 sd104_64_79_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_80 sd104_64_80_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_81 sd104_64_81_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_82 sd104_64_82_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_B_eq]; exact secantBundle106_to_provider sd104_64_83 sd104_64_83_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_84 sd104_64_84_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_85 sd104_64_85_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_86 sd104_64_86_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_87 sd104_64_87_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_88 sd104_64_88_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_89 sd104_64_89_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_90 sd104_64_90_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_91 sd104_64_91_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_92 sd104_64_92_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_C_eq]; exact secantBundle106_to_provider sd104_64_93 sd104_64_93_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_94 sd104_64_94_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_95 sd104_64_95_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_96 sd104_64_96_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_97 sd104_64_97_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_98 sd104_64_98_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_99 sd104_64_99_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_100 sd104_64_100_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_101 sd104_64_101_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_102 sd104_64_102_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_D_eq]; exact secantBundle106_to_provider sd104_64_103 sd104_64_103_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_cut_eq]; exact secantBundle106_to_provider sd104_64_104 sd104_64_104_ok hpos (shrinkPbCap (by decide) (by decide) hprof)
    · rw [← cap64_E_eq]; exact secantBundle106_to_provider sd106_64_105 sd106_64_105_ok hpos hprof
    · rw [← cap64_E_eq]; exact secantBundle106_to_provider sd106_64_106 sd106_64_106_ok hpos hprof


theorem fpCertProvider24 : FPSlideDualCertProvider106 24 47 48 5052206 136500 nodeCap24 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd48_24_25 sd48_24_25_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_26 sd48_24_26_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_27 sd48_24_27_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_28 sd48_24_28_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_29 sd48_24_29_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_30 sd48_24_30_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_31 sd48_24_31_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_32 sd48_24_32_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_33 sd48_24_33_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_34 sd48_24_34_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_35 sd48_24_35_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_36 sd48_24_36_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_37 sd48_24_37_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_38 sd48_24_38_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_39 sd48_24_39_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_40 sd48_24_40_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_41 sd48_24_41_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_42 sd48_24_42_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_43 sd48_24_43_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_44 sd48_24_44_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_45 sd48_24_45_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_46 sd48_24_46_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_47 sd48_24_47_ok hpos hprof
    · exact secantBundle106_to_provider sd48_24_48 sd48_24_48_ok hpos hprof

end HermiteSVP.Gen.FPSlideDualCertsAll104
