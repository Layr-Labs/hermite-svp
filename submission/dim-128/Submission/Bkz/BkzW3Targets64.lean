import Submission.Bkz.BkzW3TargetsCommon
import Submission.Bkz.BkzSlideDualCerts32a
import Submission.Bkz.BkzSlideDualCerts32b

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

def cfg_w3_dim64 : BkzConfig :=
  { maxDim := 64, beta := 64, tours := 1, tours1 := 0, w3Mode := true, betaLvl1 := 32, betaLvl2 := 32 }

def cycleBound_w3_dim64 : Nat :=
  w3TotalCyclesClosed cfg_w3_dim64 64 6 node0_32 nodeSD_32_64 0 0

def spaceBound_w3_dim64 : Nat := 2379000201128


theorem cert_w3_dim64 :
    RiscvPrefixCertificate 64 (bkzImage cfg_w3_dim64)
      cycleBound_w3_dim64 spaceBound_w3_dim64 2967 1000 :=
  w3_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 1 cycleBound_w3_dim64 = true),
              Nat.le_of_ble_eq_true (rfl : Nat.ble cycleBound_w3_dim64 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW3SpaceOk 64 cfg_w3_dim64 spaceBound_w3_dim64 2967 1000
      (by decide) (by decide) (by unfold cfg_w3_dim64 BkzConfig.valid; decide) rfl
      (by decide) (by unfold spaceBound_w3_dim64 cfg_w3_dim64; decide)
      (by unfold spaceBound_w3_dim64; decide))
    (hb1_2 := by decide) (hb1_64 := by decide) (hb1_le := by decide)
    (hb1_lt32 := by decide) (hb2_lt33 := by decide)
    (hβ2 := by decide) (hβ90 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch0 := chernoffSpec32Tight) (node1Top := nodeSD_32_64) (node1Inner := 0) (node2 := 0)
    (hCert1Top := fun _ => sdProv_32_64)
    (hLvl2 := fun h => absurd h (by decide))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRelW3_hermiteShortVector_gs (n := 64) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce96_99_64_le_32 (by decide) 2967 1000 target_w3_dim64 basis hdet bOut hprog)
    (hbudget := w3TotalCyclesCap_le_closed cfg_w3_dim64 64 6 node0_32 nodeSD_32_64 0 0
      (log2_le_of_lt (by decide)))

#print axioms cert_w3_dim64

end HermiteSVP.Bkz.W3Targets
