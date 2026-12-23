import Submission.W4.W4TargetsCommon
import Submission.Bkz.BkzSlideDualCerts32a
import Submission.Bkz.BkzSlideDualCerts32b
import Submission.Bkz.BkzSlideDualCerts64a
import Submission.Bkz.BkzSlideDualCerts64b

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W4.SubSolver32

open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.W3Targets
open HermiteSVP.W4.Layout HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.TargetsCommon

def nodeSD_32_64 : Nat := 938370000000000000000000000000000000000000000

theorem sdProv_32_64 : SlideDualCertProvider 32 64 nodeSD_32_64 := ⟨fun s h1 h2 => by
  unfold nodeSD_32_64
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_33, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_33_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_34, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_34_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_35, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_35_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_36, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_36_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_37, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_37_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_38, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_38_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_39, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_39_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_40, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_40_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_41, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_41_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_42, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_42_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_43, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_43_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_44, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_44_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_45, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_45_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_46, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_46_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_47, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_47_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_48, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32a.sdCert32_48_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_49, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_49_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_50, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_50_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_51, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_51_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_52, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_52_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_53, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_53_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_54, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_54_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_55, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_55_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_56, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_56_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_57, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_57_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_58, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_58_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_59, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_59_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_60, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_60_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_61, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_61_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_62, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_62_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_63, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_63_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_64, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts32b.sdCert32_64_ok, rfl, by decide⟩⟩

def nodeSD_64_86 : Nat := 323070000000000000000000000000000000000000000000000000000000

theorem sdProv_64_86 : SlideDualCertProvider 64 86 nodeSD_64_86 := ⟨fun s h1 h2 => by
  unfold nodeSD_64_86
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_65, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_65_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_66, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_66_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_67, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_67_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_68, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_68_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_69, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_69_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_70, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_70_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_71, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_71_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_72, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_72_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_73, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_73_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_74, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_74_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_75, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_75_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_76, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_76_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_77, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_77_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_78, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_78_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_79, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_79_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_80, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_80_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_81, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_81_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_82, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_82_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_83, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_83_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_84, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_84_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_85, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_85_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_86, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_86_ok, rfl, by decide⟩⟩

def mkW4SubCerts_32_86 (w4 : W4Config)
    (hb1 : w4.bkzCfg.betaLvl1 = 32) (hb2 : w4.bkzCfg.betaLvl2 = 64) (hβ : w4.bkzCfg.beta = 86)
    (ht1 : w4.bkzCfg.tours1 < w4.bkzCfg.tours) (ht : w4.bkzCfg.tours < 2 ^ 32) :
    W4SubSolverCerts w4 where
  hb1_2 := by omega
  hb1_64 := by omega
  hb1_le := by omega
  hb1_lt32 := by omega
  hb2_lt33 := by omega
  hβ2 := by omega
  hβ90 := by omega
  ht1_lt := ht1
  ht_lt := ht
  ch0 := hb1 ▸ chernoffSpec32Tight
  node1Top := nodeSD_32_64
  node1In := nodeSD_32_64
  node2 := nodeSD_64_86
  hCert1Top := fun _ => by
    have hmin : min (2 * w4.bkzCfg.betaLvl1) w4.bkzCfg.beta = 64 := by omega
    rw [hmin, hb1]; exact sdProv_32_64
  hLvl2 := fun _ => ⟨by omega, by omega, by omega, by omega,
    by rw [hb1, hb2]; exact sdProv_32_64,
    by rw [hb2, hβ]; exact sdProv_64_86⟩

def nodeSD_64_87 : Nat := 4300800000000000000000000000000000000000000000000000000000000

theorem sdProv_64_87 : SlideDualCertProvider 64 87 nodeSD_64_87 := ⟨fun s h1 h2 => by
  unfold nodeSD_64_87
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_65, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_65_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_66, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_66_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_67, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_67_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_68, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_68_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_69, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_69_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_70, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_70_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_71, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_71_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_72, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_72_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_73, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_73_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_74, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_74_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_75, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_75_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_76, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_76_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_77, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_77_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_78, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_78_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_79, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_79_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_80, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64a.sdCert64_80_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_81, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_81_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_82, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_82_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_83, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_83_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_84, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_84_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_85, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_85_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_86, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_86_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87_ok, rfl, by decide⟩⟩

def mkW4SubCerts_32_87 (w4 : W4Config)
    (hb1 : w4.bkzCfg.betaLvl1 = 32) (hb2 : w4.bkzCfg.betaLvl2 = 64) (hβ : w4.bkzCfg.beta = 87)
    (ht1 : w4.bkzCfg.tours1 < w4.bkzCfg.tours) (ht : w4.bkzCfg.tours < 2 ^ 32) :
    W4SubSolverCerts w4 where
  hb1_2 := by omega
  hb1_64 := by omega
  hb1_le := by omega
  hb1_lt32 := by omega
  hb2_lt33 := by omega
  hβ2 := by omega
  hβ90 := by omega
  ht1_lt := ht1
  ht_lt := ht
  ch0 := hb1 ▸ chernoffSpec32Tight
  node1Top := nodeSD_32_64
  node1In := nodeSD_32_64
  node2 := nodeSD_64_87
  hCert1Top := fun _ => by
    have hmin : min (2 * w4.bkzCfg.betaLvl1) w4.bkzCfg.beta = 64 := by omega
    rw [hmin, hb1]; exact sdProv_32_64
  hLvl2 := fun _ => ⟨by omega, by omega, by omega, by omega,
    by rw [hb1, hb2]; exact sdProv_32_64,
    by rw [hb2, hβ]; exact sdProv_64_87⟩

end HermiteSVP.W4.SubSolver32

#print axioms HermiteSVP.W4.SubSolver32.sdProv_32_64
#print axioms HermiteSVP.W4.SubSolver32.sdProv_64_86
#print axioms HermiteSVP.W4.SubSolver32.sdProv_64_87
