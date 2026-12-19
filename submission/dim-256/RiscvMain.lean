import Challenge
import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-!
# RV64IM Verified Tight-RowNorm BKZ-12 Certificate for `dim-256`

Uses the formally proven exact Lovasz-chain post-insert row-norm theorem
`Submission.BkzMath.TightRowNorm` (`postInsertTightCheck`) to certify
`BKZ-12` (`T = 16000` tours, `gamma = 75922/1`)
within the compact `13`-limb (`< 2^144`, `~81 GiB`) RV64IM engine.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_tight_dim256_b12_t16000
def n : Nat := 256
def cycleBound : Nat := 518099508850317561087806229360011
def spaceBound : Nat := 81215478912
def gammaNumerator : Nat := 75922
def gammaDenominator : Nat := 1

theorem certificate :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_tight_dim256_b12_t16000

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
