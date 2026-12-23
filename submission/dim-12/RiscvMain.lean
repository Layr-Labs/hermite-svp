import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim12_beta12_T1
def n : Nat := 12
def cycleBound : Nat := 4261051269352479046460
def spaceBound : Nat := 471800384
def gammaNumerator : Nat := 1953
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-12 (`T = 1`) prefix certificate through dimension 12. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_dim12_beta12_T1

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
