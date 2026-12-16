import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim36_b8_t299
def n : Nat := 36
def cycleBound : Nat := 1868087110982910796603001842
def spaceBound : Nat := 5856619200
def gammaNumerator : Nat := 1359
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-8 (`T = 299`) prefix certificate through dimension 36. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim36_b8_t299

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
