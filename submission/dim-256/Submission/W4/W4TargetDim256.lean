import Submission.W4.W4TargetsCommon
import Submission.W4.W4SubSolver32
import Submission.W4.W4Dim256ShortCerts

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace HermiteSVP.W4.TargetDim256

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3MathTargets
open HermiteSVP.Bkz.W3Targets
open HermiteSVP.W4.Layout HermiteSVP.W4.Program HermiteSVP.W4.ExecutionSlideCall
open HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionPrep HermiteSVP.W4.BabaiMath
open HermiteSVP.W4.StrassenCertCheck HermiteSVP.W4.FastCert
open HermiteSVP.W4.RandMath HermiteSVP.W4.Coroutine HermiteSVP.W4.TargetsCommon
open HermiteSVP.W4.SubSolver32 HermiteSVP.W4.Dim256Short

def w4_dim256 : W4Config where
  bkzCfg      := { maxDim := 256, beta := 87, tours := 75, tours1 := 50, w3Mode := true, betaLvl1 := 32, betaLvl2 := 64 }
  w4MinDim    := 87
  w4SlideBeta := 87
  w4SlideB1   := 64
  w4SlideFuel := 159844
  w4Beta      := 0
  w4Tours     := 0
  mLog2       := 6
  bBits       := 6
  eBits       := 22
  tQueries    := 64
  wMuDigits   := 50
  w4WorkCap   := 96
  w4BlockRows := 1

def esc_dim256 : W4EscParams where
  mDetMin   := 257
  escA      := 75232
  escB      := 2418
  escT2Log2 := 685848
  tailFuel  := 0
  escTours1 := 50
  escTours  := 75

def cycleBound_w4_dim256 : Nat :=
  w4TotalCyclesClosed w4_dim256 esc_dim256 256 8 node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_87

def spaceBound_w4_dim256 : Nat :=
  33 * WORD_BITS + 8 * (53804 + inputBytes 256 256 + outputBytes 256 256 3760 100) +
    8 * w4TotalScratchBytes w4_dim256 + 8

private theorem muBeta_87_le_32 :
    muBeta gammaBarRatCE96_99 87 ≤ muBeta gammaBarRatCE96_99 32 := by
  have h1 := muHi_ce96_99_87
  have h2 := muLo_ce96_99_32
  have hq : ((475346 / 16777216 : Rat) : ℝ) ≤ ((872038 / 16777216 : Rat) : ℝ) := by norm_num
  exact h1.trans (hq.trans h2)

private theorem c1_esc_256 :
    (1 - 1 / (bkzNGS 255 32 : ℝ)) ^ 50 ≤ (3761 : ℝ) / (65536 : ℝ) :=
  contraction_le_of_nat (by decide) (Eq.refl true)

private theorem c2_esc_256 :
    (1 - 1 / (bkzNGS 255 87 : ℝ)) ^ 25 ≤ (395 : ℝ) / (524288 : ℝ) :=
  contraction_le_of_nat (by decide) (Eq.refl true)

private theorem c1_fuel_256 :
    (1 - 1 / (bkzNGS 256 32 : ℝ)) ^ 50 ≤ (3761 : ℝ) / (65536 : ℝ) :=
  contraction_le_of_nat (by decide) (Eq.refl true)

private theorem c2_fuel_256 :
    (1 - 1 / (bkzNGS 256 87 : ℝ)) ^ 25 ≤ (395 : ℝ) / (524288 : ℝ) :=
  contraction_le_of_nat (by decide) (Eq.refl true)

private theorem slope_256 :
    ((475346 / 16777216 : Rat) : ℝ) +
      (if (50 : Nat) = 0 then ((395 : ℝ) / (524288 : ℝ)) * (39467 / 262144)
       else ((395 : ℝ) / (524288 : ℝ)) * (((3761 : ℝ) / (65536 : ℝ)) * (39467 / 262144) +
         (((436021 / 8388608 : Rat) : ℝ) - ((475341 / 16777216 : Rat) : ℝ)))) ≤
    (475755 : ℝ) / (S_NAT : ℝ) := by
  unfold S_NAT; norm_num

private theorem slideParams_dim256 : W4SlideParams w4_dim256 esc_dim256 3760 100 where
  hβ_64        := by decide
  hβ_le_cfg    := by decide
  hβ_le_dual   := by decide
  hβ_cfg_dual  := by decide
  hβ_gt_b1     := by decide
  hβ_le_min    := by decide
  hmin_lt      := by decide
  hfuel_lt     := by decide
  hescA_lt     := by decide
  hescB_lt     := by decide
  hescT_lt     := by decide
  hescT1_le    := by decide
  hescT2_pos   := by decide
  hescTours_lt := by decide
  hmu_anti     := muBeta_87_le_32
  hgammaDen    := by decide
  hgammaNum    := by decide
  hEscFuel     := mkEscFuel (slopeHiNum := 475755) (dHiNum := 949440) (by decide) (by decide)
    betaCertCE96_99_32 betaCertCE96_99_87 muLo_ce96_99_87 (by norm_num)
    c1_fuel_256 c2_fuel_256 slope_256 (Eq.refl true)
  hEscLin      := mkEscLin (slopeHiNum := 475755) (dHiNum := 949440) (by decide) (by decide) (by decide)
    betaCertCE96_99_32 betaCertCE96_99_87 muLo_ce96_99_87 (by norm_num)
    c1_esc_256 c2_esc_256 slope_256 (Eq.refl true)
  hEscT        := mkEscT (by decide) (by decide) (Eq.refl true)

theorem cert_w4_dim256 :
    RiscvPrefixCertificate 256 (w4Image w4_dim256 esc_dim256)
      cycleBound_w4_dim256 spaceBound_w4_dim256 3760 100 :=
  w4_prefix_certificate_fast
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := ⟨Nat.le_of_ble_eq_true (Eq.refl true : Nat.ble 1 cycleBound_w4_dim256 = true),
              Nat.le_of_ble_eq_true (Eq.refl true : Nat.ble cycleBound_w4_dim256 MAX_CYCLES = true)⟩)
    (hmult := by decide)
    (hs := mkW4SpaceOk 256 w4_dim256 esc_dim256 spaceBound_w4_dim256 3760 100
      (by decide) (by decide) (by unfold w4_dim256 BkzConfig.valid; decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl (by decide) (by decide))
    (certs := mkW4SubCerts_32_87 w4_dim256 rfl rfl rfl (by decide) (by decide))
    (sp := slideParams_dim256)
    (bp := ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
            by decide, by decide⟩)
    (bw := mkW4BirthdayWitness w4_dim256
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (hwMu50 := by decide)
    (hb1_eff := rfl)
    (hQualLow := mkW4QualLow (by decide) (by decide) (by decide) (by decide)
      muBeta_87_le_32 (by decide) (by decide)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum]))
    (hm1_ok := by
      have h := exp_fp_mul_pow2_le_sq (u := 0) (m := 1) (gammaNum := 3760) (gammaDen := 100)
        (by decide) (by decide) (Eq.refl true)
      simpa using h)
    (hmLeβ_ok := fun m h2 hle _ => mkHmLeBeta 87 3760 100 (by decide) (by decide) (Eq.refl true) m h2 hle)
    (hmGtβ_ok := dim256_short_gtβ)
    (hPrefixCert := fun m h1 h2 => by
      change 257 ≤ m at h1; omega)
    (hbudget := w4TotalCyclesCap_le_closed w4_dim256 esc_dim256 256 8
      node0_32 nodeSD_32_64 nodeSD_32_64 nodeSD_64_87 (log2_le_of_lt (by decide)))

end HermiteSVP.W4.TargetDim256

#print axioms HermiteSVP.W4.TargetDim256.cert_w4_dim256
