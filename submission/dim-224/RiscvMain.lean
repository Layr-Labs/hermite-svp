import Challenge
import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-!
# RV64IM Verified Tight-RowNorm BKZ-28 Certificate for `dim-224`

Uses the formally proven exact Lovasz-chain post-insert row-norm theorem
`Submission.BkzMath.TightRowNorm` (`postInsertTightCheck`) to certify
`BKZ-28` (`T = 4800` tours, `gamma = 5875/10`)
within the compact `13`-limb (`< 2^144`, `~81 GiB`) RV64IM engine.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_tight_dim224_b28_t4800
def n : Nat := 224
def cycleBound : Nat := 163791652301594150841547539604346310991520428897611
def spaceBound : Nat := 81392802560
def gammaNumerator : Nat := 5875
def gammaDenominator : Nat := 10

theorem certificate :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_tight_dim224_b28_t4800

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
