import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim32_b8_t230
def n : Nat := 32
def cycleBound : Nat := 1272819528795066274508581887
def spaceBound : Nat := 5856394560
def gammaNumerator : Nat := 253
def gammaDenominator : Nat := 25

/-- Deterministic Primal BKZ-8 (`T = 230`) prefix certificate through dimension 32. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim32_b8_t230

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
