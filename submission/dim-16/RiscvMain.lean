import Submission.Bkz.BkzCoroutineExecution
import Submission.Bkz.BkzEllipCert
import Submission.BkzMath.CohnElkies16
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Lll HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution HermiteSVP.Bkz.EllipCert
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.CohnElkies16

def cfg_dim16_b16_t1 : BkzConfig := ⟨16, 16, 1⟩
def image : Riscv.Image := bkzImage cfg_dim16_b16_t1
def n : Nat := 16
def cycleBound : Nat := 23215176371945977
def spaceBound : Nat := 5859484480
def gammaNumerator : Nat := 17393637
def gammaDenominator : Nat := 10000000

private def posStepUpper (cfg : BkzConfig) (reHi s : Nat) : Nat :=
  blk03CyclesBound cfg + blk04CyclesBound cfg +
    symCert (s - 1) * enumNodeCycles cfg + 64 + insertCyclesCap cfg + reHi + 60

private def tourPrefixUpper (cfg : BkzConfig) (reHi k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => tourPrefixUpper cfg reHi k m + posStepUpper cfg reHi (min cfg.beta (k - m))

private theorem tourPrefixCap_le_upper (cfg : BkzConfig) (reHi : Nat)
    (hre : lllReenterBudget cfg ≤ reHi) (hβ16 : cfg.beta ≤ 16) (k m : Nat) :
    tourPrefixCap cfg k m ≤ tourPrefixUpper cfg reHi k m := by
  induction m with
  | zero => exact le_rfl
  | succ m' ih =>
    simp only [tourPrefixCap, tourPrefixUpper, posStepCapAt, posStepUpper, enumCyclesBoundFor]
    have hs := symCostNodes_le_cert (min cfg.beta (k - m') - 1) (by omega)
    have hmul := Nat.mul_le_mul_right (enumNodeCycles cfg) hs
    omega

private theorem bkzTotalCyclesCap_le_of_bounds (cfg : BkzConfig) (coreHi preHi : Nat)
    (hcore : lllCoreBudget cfg ≤ coreHi)
    (hpre : tourPrefixCap cfg cfg.maxDim (cfg.maxDim - 1) ≤ preHi) :
    bkzTotalCyclesCap cfg ≤ coreHi + 36 + cfg.tours * (preHi + 20) + 300002 := by
  unfold bkzTotalCyclesCap tourCap
  have hm := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right hpre 20)
  omega

private theorem coreBudget16_le : lllCoreBudget cfg_dim16_b16_t1 ≤ 130564930944177 := by decide
private theorem reenter16_le : lllReenterBudget cfg_dim16_b16_t1 ≤ 130564926944178 := by decide
private theorem tourPrefixUpper16_le :
    tourPrefixUpper cfg_dim16_b16_t1 130564926944178
      cfg_dim16_b16_t1.maxDim (cfg_dim16_b16_t1.maxDim - 1) ≤ 23084611440701742 := by decide

private theorem cycleBound_dim16_ge : bkzTotalCyclesCap cfg_dim16_b16_t1 ≤ cycleBound :=
  (bkzTotalCyclesCap_le_of_bounds cfg_dim16_b16_t1 130564930944177 23084611440701742
    coreBudget16_le
    ((tourPrefixCap_le_upper cfg_dim16_b16_t1 130564926944178 reenter16_le (by decide)
      cfg_dim16_b16_t1.maxDim (cfg_dim16_b16_t1.maxDim - 1)).trans tourPrefixUpper16_le)).trans
    (by unfold cycleBound cfg_dim16_b16_t1; decide)

/-- Deterministic Primal BKZ-16 (`T = 1`, Cohn–Elkies 2003 degree-39 LP bound + quantized-budget
ellipsoid DP enumeration bound + semantic-width `effCap` LLL cycle accounting) prefix certificate
through dimension 16:
`W = 23,215,176,371,945,977` (`28,756x` faster than `d1aac076`, `123,344,209x` faster than `03d06f9d`/`13d82efb`),
`S = 5,859,484,480`, `γ = 17393637 / 10000000 = 1.7393637`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  bkz_prefix_certificate_gen
    (cfg := cfg_dim16_b16_t1)
    (by unfold SupportedDimension n; decide)
    (by unfold cycleBound MAX_CYCLES; decide)
    (by unfold gammaNumerator gammaDenominator; decide)
    ⟨by decide, by decide, by unfold cfg_dim16_b16_t1 BkzConfig.valid; decide, by decide,
      by unfold fixedSpaceBits spaceBound n gammaNumerator gammaDenominator cfg_dim16_b16_t1
         rw [bkzImage_byteSize]; decide,
      by unfold spaceBound; decide⟩
    (by decide) (by decide) (by decide) (by decide)
    cycleBound_dim16_ge
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce16 hkn (by decide) bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj (by decide))

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate

end HermiteSVP.RiscvChallenge
