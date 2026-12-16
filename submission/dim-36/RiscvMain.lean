import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim36_b4_t690
def n : Nat := 36
def cycleBound : Nat := 4310736844689010367327239807
def spaceBound : Nat := 5854523840
def gammaNumerator : Nat := 3127
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-4 (`T = 690`) prefix certificate through dimension 36. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim36_b4_t690

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
