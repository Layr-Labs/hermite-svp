import Submission.Bkz.BkzW3TargetsCommon
import Submission.Bkz.BkzSlideDualCerts28a
import Submission.Bkz.BkzSlideDualCerts28b
import Submission.Bkz.BkzSlideDualCerts56a
import Submission.Bkz.BkzSlideDualCerts56b

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.W3Targets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.W3DualPrep HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W3ControlBlocks
open HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.W3MathTargets

def nodeSD_28_56 : Nat := 72603000000000000000000000000000000000

theorem sdProv_28_56 : SlideDualCertProvider 28 56 nodeSD_28_56 := ⟨fun s h1 h2 => by
  unfold nodeSD_28_56
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_29, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_29_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_30, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_30_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_31, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_31_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_32, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_32_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_33, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_33_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_34, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_34_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_35, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_35_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_36, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_36_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_37, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_37_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_38, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_38_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_39, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_39_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_40, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_40_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_41, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_41_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_42, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28a.sdCert28_42_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_43, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_43_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_44, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_44_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_45, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_45_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_46, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_46_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_47, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_47_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_48, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_48_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_49, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_49_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_50, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_50_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_51, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_51_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_52, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_52_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_53, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_53_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_54, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_54_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_55, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_55_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_56, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts28b.sdCert28_56_ok, rfl, by decide⟩⟩

def nodeSD_56_72 : Nat := 40249000000000000000000000000000000000000000000

theorem sdProv_56_72 : SlideDualCertProvider 56 72 nodeSD_56_72 := ⟨fun s h1 h2 => by
  unfold nodeSD_56_72
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72_ok, rfl, by decide⟩⟩

def nodeSD_56_80 : Nat := 12027000000000000000000000000000000000000000000000000000

theorem sdProv_56_80 : SlideDualCertProvider 56 80 nodeSD_56_80 := ⟨fun s h1 h2 => by
  unfold nodeSD_56_80
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_73, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_73_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_74, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_74_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_75, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_75_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_76, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_76_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_77, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_77_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_78, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_78_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_79, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_79_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_80, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_80_ok, rfl, by decide⟩⟩

def nodeSD_56_83 : Nat := 27680000000000000000000000000000000000000000000000000000000

theorem sdProv_56_83 : SlideDualCertProvider 56 83 nodeSD_56_83 := ⟨fun s h1 h2 => by
  unfold nodeSD_56_83
  interval_cases s
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_57_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_58_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_59_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_60_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_61_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_62_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_63_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_64_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_65_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_66_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_67_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_68_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_69_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_70_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_71_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56a.sdCert56_72_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_73, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_73_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_74, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_74_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_75, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_75_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_76, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_76_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_77, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_77_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_78, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_78_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_79, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_79_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_80, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_80_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_81, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_81_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_82, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_82_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_83, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts56b.sdCert56_83_ok, rfl, by decide⟩⟩

def cfg_w3_dim1024 : BkzConfig :=
  { maxDim := 1024, beta := 83, tours := 9156, tours1 := 7656, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim1024 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim1024 1024 10 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83

def spaceBound_w3_dim1024 : Nat := 2424674262888


theorem cert_w3_dim1024 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_w3_dim1024)
      cycleBound_w3_dim1024 spaceBound_w3_dim1024 3125131 1 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim1024 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim1024 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 1024 cfg_w3_dim1024 spaceBound_w3_dim1024 3125131 1
      (by decide) (by decide) (by unfold cfg_w3_dim1024 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim1024 cfg_w3_dim1024; decide)
      (by unfold spaceBound_w3_dim1024; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_83)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_83⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 1024) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_83_le_28 (by decide) 3125131 1 target_w3_dim1024 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim1024 1024 10 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83
      (log2_le_of_lt (by decide)))

def cfg_w3_dim896 : BkzConfig :=
  { maxDim := 896, beta := 83, tours := 8374, tours1 := 5874, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim896 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim896 896 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83

def spaceBound_w3_dim896 : Nat := 2418682800232


theorem cert_w3_dim896 :
    RiscvPrefixCertificate 896 (bkzImage cfg_w3_dim896)
      cycleBound_w3_dim896 spaceBound_w3_dim896 482778 1 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim896 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim896 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 896 cfg_w3_dim896 spaceBound_w3_dim896 482778 1
      (by decide) (by decide) (by unfold cfg_w3_dim896 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim896 cfg_w3_dim896; decide)
      (by unfold spaceBound_w3_dim896; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_83)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_83⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 896) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_83_le_28 (by decide) 482778 1 target_w3_dim896 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim896 896 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83
      (log2_le_of_lt (by decide)))

def cfg_w3_dim768 : BkzConfig :=
  { maxDim := 768, beta := 83, tours := 7334, tours1 := 4334, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim768 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim768 768 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83

def spaceBound_w3_dim768 : Nat := 2412746698856


theorem cert_w3_dim768 :
    RiscvPrefixCertificate 768 (bkzImage cfg_w3_dim768)
      cycleBound_w3_dim768 spaceBound_w3_dim768 74629 1 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim768 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim768 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 768 cfg_w3_dim768 spaceBound_w3_dim768 74629 1
      (by decide) (by decide) (by unfold cfg_w3_dim768 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim768 cfg_w3_dim768; decide)
      (by unfold spaceBound_w3_dim768; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_83)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_83⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 768) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_83_le_28 (by decide) 74629 1 target_w3_dim768 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim768 768 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83
      (log2_le_of_lt (by decide)))

def cfg_w3_dim640 : BkzConfig :=
  { maxDim := 640, beta := 83, tours := 6014, tours1 := 3014, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim640 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim640 640 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83

def spaceBound_w3_dim640 : Nat := 2406792829032


theorem cert_w3_dim640 :
    RiscvPrefixCertificate 640 (bkzImage cfg_w3_dim640)
      cycleBound_w3_dim640 spaceBound_w3_dim640 11548 1 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim640 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim640 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 640 cfg_w3_dim640 spaceBound_w3_dim640 11548 1
      (by decide) (by decide) (by unfold cfg_w3_dim640 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim640 cfg_w3_dim640; decide)
      (by unfold spaceBound_w3_dim640; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_83)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_83⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 640) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_83_le_28 (by decide) 11548 1 target_w3_dim640 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim640 640 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83
      (log2_le_of_lt (by decide)))

def cfg_w3_dim512 : BkzConfig :=
  { maxDim := 512, beta := 83, tours := 3936, tours1 := 1936, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim512 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim512 512 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83

def spaceBound_w3_dim512 : Nat := 2400882966632


theorem cert_w3_dim512 :
    RiscvPrefixCertificate 512 (bkzImage cfg_w3_dim512)
      cycleBound_w3_dim512 spaceBound_w3_dim512 1790 1 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim512 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim512 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 512 cfg_w3_dim512 spaceBound_w3_dim512 1790 1
      (by decide) (by decide) (by unfold cfg_w3_dim512 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim512 cfg_w3_dim512; decide)
      (by unfold spaceBound_w3_dim512; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_83)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_83⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 512) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_83_le_28 (by decide) 1790 1 target_w3_dim512 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim512 512 9 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_83
      (log2_le_of_lt (by decide)))

def cfg_w3_dim80 : BkzConfig :=
  { maxDim := 80, beta := 80, tours := 1, tours1 := 0, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim80 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim80 80 6 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_80

def spaceBound_w3_dim80 : Nat := 2380713678248


theorem cert_w3_dim80 :
    RiscvPrefixCertificate 80 (bkzImage cfg_w3_dim80)
      cycleBound_w3_dim80 spaceBound_w3_dim80 3267 1000 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim80 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim80 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 80 cfg_w3_dim80 spaceBound_w3_dim80 3267 1000
      (by decide) (by decide) (by unfold cfg_w3_dim80 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim80 cfg_w3_dim80; decide)
      (by unfold spaceBound_w3_dim80; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_80)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_80⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 80) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_80_le_28 (by decide) 3267 1000 target_w3_dim80 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim80 80 6 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_80
      (log2_le_of_lt (by decide)))

def cfg_w3_dim72 : BkzConfig :=
  { maxDim := 72, beta := 72, tours := 1, tours1 := 0, w3Mode := true, betaLvl1 := 28, betaLvl2 := 56 }

def cycleBound_w3_dim72 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim72 72 6 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_72

def spaceBound_w3_dim72 : Nat := 2379765675944


theorem cert_w3_dim72 :
    RiscvPrefixCertificate 72 (bkzImage cfg_w3_dim72)
      cycleBound_w3_dim72 spaceBound_w3_dim72 3118 1000 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim72 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim72 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 72 cfg_w3_dim72 spaceBound_w3_dim72 3118 1000
      (by decide) (by decide) (by unfold cfg_w3_dim72 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim72 cfg_w3_dim72; decide)
      (by unfold spaceBound_w3_dim72; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec28Tight) (node1Top := nodeSD_28_56) (node1Inner := nodeSD_28_56) (node2 := nodeSD_56_72)
    (hCert1Top := fun _ => sdProv_28_56)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_28_56, sdProv_56_72⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 72) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_72_le_28 (by decide) 3118 1000 target_w3_dim72 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim72 72 6 node0_28 nodeSD_28_56 nodeSD_28_56 nodeSD_56_72
      (log2_le_of_lt (by decide)))

#print axioms cert_w3_dim1024
#print axioms cert_w3_dim896
#print axioms cert_w3_dim768
#print axioms cert_w3_dim640
#print axioms cert_w3_dim512
#print axioms cert_w3_dim80
#print axioms cert_w3_dim72

end HermiteSVP.Bkz.W3Targets
