import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b20_t387
def n : Nat := 64
def cycleBound : Nat := 139186764219719338077542251092616
def spaceBound : Nat := 5876234048
def gammaNumerator : Nat := 1901
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-20 (`T = 387`) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b20_t387

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
