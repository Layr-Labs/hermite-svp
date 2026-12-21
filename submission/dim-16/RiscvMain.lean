import Submission.Bkz.BkzTargets
import Submission.BkzMath.CohnElkies16
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Targets
open HermiteSVP.Bkz.CohnElkies16

def image : Riscv.Image :=
  bkzImage cfg_dim16_b16_t1
def n : Nat := 16
def cycleBound : Nat := 2863457567365459063617642
def spaceBound : Nat := 5859484480
def gammaNumerator : Nat := 174019
def gammaDenominator : Nat := 100000

/-- Deterministic Primal BKZ-16 (`T = 1`, Cohn–Elkies 2003 degree-23 LP bound)
prefix certificate through dimension 16: `γ = 174019 / 100000 = 1.74019`. -/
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
    ((bkzTotalCyclesCap_le_exact cfg_dim16_b16_t1 39528651534061
      maxEnumNodes_99_exact_bounds.2.2.2.1).trans (by unfold cycleBound; decide))
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce16 hkn (by decide) bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj (by decide))

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate

end HermiteSVP.RiscvChallenge
