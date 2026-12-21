import Submission.Bkz.BkzW3Targets64
import Submission.Bkz.BkzSlideDualCerts64a
import Submission.Bkz.BkzSlideDualCerts64b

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

def nodeSD_64_88 : Nat := 58574000000000000000000000000000000000000000000000000000000000

theorem sdProv_64_88 : SlideDualCertProvider 64 88 nodeSD_64_88 := ⟨fun s h1 h2 => by
  unfold nodeSD_64_88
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
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88_ok, rfl, by decide⟩⟩

def nodeSD_64_89 : Nat := 779120000000000000000000000000000000000000000000000000000000000

theorem sdProv_64_89 : SlideDualCertProvider 64 89 nodeSD_64_89 := ⟨fun s h1 h2 => by
  unfold nodeSD_64_89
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
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_89, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_89_ok, rfl, by decide⟩⟩

def nodeSD_64_90 : Nat := 10802000000000000000000000000000000000000000000000000000000000000

theorem sdProv_64_90 : SlideDualCertProvider 64 90 nodeSD_64_90 := ⟨fun s h1 h2 => by
  unfold nodeSD_64_90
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
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_87_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_88_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_89, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_89_ok, rfl, by decide⟩
  · exact ⟨HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_90, rfl, rfl, rfl, HermiteSVP.Bkz.SlideDualCerts64b.sdCert64_90_ok, rfl, by decide⟩⟩

/-! ## Section 4: All 18 Wave-3 Prefix Certificates (`dim-64..1024`) -/

def cfg_w3_dim400 : BkzConfig :=
  { maxDim := 400, beta := 88, tours := 974, tours1 := 924, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim400 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim400 400 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88

def spaceBound_w3_dim400 : Nat := 2397989829032


theorem cert_w3_dim400 :
    RiscvPrefixCertificate 400 (bkzImage cfg_w3_dim400)
      cycleBound_w3_dim400 spaceBound_w3_dim400 28443 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim400 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim400 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 400 cfg_w3_dim400 spaceBound_w3_dim400 28443 100
      (by decide) (by decide) (by unfold cfg_w3_dim400 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim400 cfg_w3_dim400; decide)
      (by unfold spaceBound_w3_dim400; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_88)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_88⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 400) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_88_le_32 (by decide) 28443 100 target_w3_dim400 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim400 400 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88
      (log2_le_of_lt (by decide)))

def cfg_w3_dim320 : BkzConfig :=
  { maxDim := 320, beta := 88, tours := 774, tours1 := 594, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim320 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim320 320 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88

def spaceBound_w3_dim320 : Nat := 2393853237672


theorem cert_w3_dim320 :
    RiscvPrefixCertificate 320 (bkzImage cfg_w3_dim320)
      cycleBound_w3_dim320 spaceBound_w3_dim320 9299 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim320 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim320 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 320 cfg_w3_dim320 spaceBound_w3_dim320 9299 100
      (by decide) (by decide) (by unfold cfg_w3_dim320 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim320 cfg_w3_dim320; decide)
      (by unfold spaceBound_w3_dim320; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_88)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_88⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 320) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_88_le_32 (by decide) 9299 100 target_w3_dim320 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim320 320 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88
      (log2_le_of_lt (by decide)))

def cfg_w3_dim256 : BkzConfig :=
  { maxDim := 256, beta := 89, tours := 436, tours1 := 396, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim256 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim256 256 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89

def spaceBound_w3_dim256 : Nat := 2390848744680


theorem cert_w3_dim256 :
    RiscvPrefixCertificate 256 (bkzImage cfg_w3_dim256)
      cycleBound_w3_dim256 spaceBound_w3_dim256 3735 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim256 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim256 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 256 cfg_w3_dim256 spaceBound_w3_dim256 3735 100
      (by decide) (by decide) (by unfold cfg_w3_dim256 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim256 cfg_w3_dim256; decide)
      (by unfold spaceBound_w3_dim256; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_89)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_89⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 256) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_89_le_32 (by decide) 3735 100 target_w3_dim256 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim256 256 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89
      (log2_le_of_lt (by decide)))

def cfg_w3_dim224 : BkzConfig :=
  { maxDim := 224, beta := 89, tours := 383, tours1 := 308, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim224 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim224 224 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89

def spaceBound_w3_dim224 : Nat := 2389157576168


theorem cert_w3_dim224 :
    RiscvPrefixCertificate 224 (bkzImage cfg_w3_dim224)
      cycleBound_w3_dim224 spaceBound_w3_dim224 2409 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim224 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim224 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 224 cfg_w3_dim224 spaceBound_w3_dim224 2409 100
      (by decide) (by decide) (by unfold cfg_w3_dim224 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim224 cfg_w3_dim224; decide)
      (by unfold spaceBound_w3_dim224; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_89)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_89⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 224) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_89_le_32 (by decide) 2409 100 target_w3_dim224 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim224 224 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89
      (log2_le_of_lt (by decide)))

def cfg_w3_dim208 : BkzConfig :=
  { maxDim := 208, beta := 89, tours := 357, tours1 := 264, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim208 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim208 208 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89

def spaceBound_w3_dim208 : Nat := 2388312090216


theorem cert_w3_dim208 :
    RiscvPrefixCertificate 208 (bkzImage cfg_w3_dim208)
      cycleBound_w3_dim208 spaceBound_w3_dim208 1937 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim208 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim208 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 208 cfg_w3_dim208 spaceBound_w3_dim208 1937 100
      (by decide) (by decide) (by unfold cfg_w3_dim208 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim208 cfg_w3_dim208; decide)
      (by unfold spaceBound_w3_dim208; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_89)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_89⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 208) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_89_le_32 (by decide) 1937 100 target_w3_dim208 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim208 208 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89
      (log2_le_of_lt (by decide)))

def cfg_w3_dim192 : BkzConfig :=
  { maxDim := 192, beta := 89, tours := 360, tours1 := 242, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim192 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim192 192 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89

def spaceBound_w3_dim192 : Nat := 2387466669800


theorem cert_w3_dim192 :
    RiscvPrefixCertificate 192 (bkzImage cfg_w3_dim192)
      cycleBound_w3_dim192 spaceBound_w3_dim192 1558 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim192 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim192 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 192 cfg_w3_dim192 spaceBound_w3_dim192 1558 100
      (by decide) (by decide) (by unfold cfg_w3_dim192 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim192 cfg_w3_dim192; decide)
      (by unfold spaceBound_w3_dim192; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_89)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_89⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 192) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_89_le_32 (by decide) 1558 100 target_w3_dim192 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim192 192 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_89
      (log2_le_of_lt (by decide)))

def cfg_w3_dim160 : BkzConfig :=
  { maxDim := 160, beta := 90, tours := 199, tours1 := 176, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim160 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim160 160 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90

def spaceBound_w3_dim160 : Nat := 2385967508008


theorem cert_w3_dim160 :
    RiscvPrefixCertificate 160 (bkzImage cfg_w3_dim160)
      cycleBound_w3_dim160 spaceBound_w3_dim160 998 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim160 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim160 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 160 cfg_w3_dim160 spaceBound_w3_dim160 998 100
      (by decide) (by decide) (by unfold cfg_w3_dim160 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim160 cfg_w3_dim160; decide)
      (by unfold spaceBound_w3_dim160; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_90)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_90⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 160) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_90_le_32 (by decide) 998 100 target_w3_dim160 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim160 160 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90
      (log2_le_of_lt (by decide)))

def cfg_w3_dim128 : BkzConfig :=
  { maxDim := 128, beta := 90, tours := 186, tours1 := 132, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim128 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim128 128 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90

def spaceBound_w3_dim128 : Nat := 2384239760680


theorem cert_w3_dim128 :
    RiscvPrefixCertificate 128 (bkzImage cfg_w3_dim128)
      cycleBound_w3_dim128 spaceBound_w3_dim128 656 100 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim128 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim128 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 128 cfg_w3_dim128 spaceBound_w3_dim128 656 100
      (by decide) (by decide) (by unfold cfg_w3_dim128 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim128 cfg_w3_dim128; decide)
      (by unfold spaceBound_w3_dim128; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_90)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_90⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 128) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_90_le_32 (by decide) 656 100 target_w3_dim128 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim128 128 7 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90
      (log2_le_of_lt (by decide)))

def cfg_w3_dim96 : BkzConfig :=
  { maxDim := 96, beta := 90, tours := 248, tours1 := 88, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim96 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim96 96 6 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90

def spaceBound_w3_dim96 : Nat := 2382512154664


theorem cert_w3_dim96 :
    RiscvPrefixCertificate 96 (bkzImage cfg_w3_dim96)
      cycleBound_w3_dim96 spaceBound_w3_dim96 4376 1000 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim96 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim96 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 96 cfg_w3_dim96 spaceBound_w3_dim96 4376 1000
      (by decide) (by decide) (by unfold cfg_w3_dim96 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim96 cfg_w3_dim96; decide)
      (by unfold spaceBound_w3_dim96; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_90)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_90⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 96) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_90_le_32 (by decide) 4376 1000 target_w3_dim96 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim96 96 6 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_90
      (log2_le_of_lt (by decide)))

def cfg_w3_dim88 : BkzConfig :=
  { maxDim := 88, beta := 88, tours := 1, tours1 := 0, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }

def cycleBound_w3_dim88 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim88 88 6 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88

def spaceBound_w3_dim88 : Nat := 2381866713000


theorem cert_w3_dim88 :
    RiscvPrefixCertificate 88 (bkzImage cfg_w3_dim88)
      cycleBound_w3_dim88 spaceBound_w3_dim88 3400 1000 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim88 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim88 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 88 cfg_w3_dim88 spaceBound_w3_dim88 3400 1000
      (by decide) (by decide) (by unfold cfg_w3_dim88 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim88 cfg_w3_dim88; decide)
      (by unfold spaceBound_w3_dim88; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := nodeSD_32_64) (node2 := nodeSD_64_88)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun _ => ⟨by decide, by decide, by decide, by decide, sdProv_32_64, sdProv_64_88⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 88) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_88_le_32 (by decide) 3400 1000 target_w3_dim88 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim88 88 6 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_88
      (log2_le_of_lt (by decide)))

#print axioms cert_w3_dim400
#print axioms cert_w3_dim320
#print axioms cert_w3_dim256
#print axioms cert_w3_dim224
#print axioms cert_w3_dim208
#print axioms cert_w3_dim192
#print axioms cert_w3_dim160
#print axioms cert_w3_dim128
#print axioms cert_w3_dim96
#print axioms cert_w3_dim88

end HermiteSVP.Bkz.W3Targets
