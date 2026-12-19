import Challenge
import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-!
# RV64IM Verified Tight-RowNorm BKZ-36 Certificate for `dim-208`

Uses the formally proven exact Lovasz-chain post-insert row-norm theorem
`Submission.BkzMath.TightRowNorm` (`postInsertTightCheck`) to certify
`BKZ-36` (`T = 3300` tours, `gamma = 1717/10`)
within the compact `13`-limb (`< 2^144`, `~81 GiB`) RV64IM engine.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_tight_dim208_b36_t3300
def n : Nat := 208
def cycleBound : Nat := 891274752313684664133085640074776629740194104077587568303360263183711
def spaceBound : Nat := 81510554368
def gammaNumerator : Nat := 1717
def gammaDenominator : Nat := 10

theorem certificate :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_tight_dim208_b36_t3300

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
