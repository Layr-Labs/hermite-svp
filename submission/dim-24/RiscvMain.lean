import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim24_b8_t135
def n : Nat := 24
def cycleBound : Nat := 554393136504396678511583332
def spaceBound : Nat := 5855951424
def gammaNumerator : Nat := 702
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-8 (`T = 135`) prefix certificate through dimension 24. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim24_b8_t135

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
