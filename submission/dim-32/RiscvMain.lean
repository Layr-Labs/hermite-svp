import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim32_b4_t538
def n : Nat := 32
def cycleBound : Nat := 2977051874976924958025008683
def spaceBound : Nat := 5854444352
def gammaNumerator : Nat := 2113
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-4 (`T = 538`) prefix certificate through dimension 32. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim32_b4_t538

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
