import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim12_beta6_T56
def n : Nat := 12
def cycleBound : Nat := 8698609750552894938352
def spaceBound : Nat := 470328128
def gammaNumerator : Nat := 322
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-6 (`T = 56`) prefix certificate through dimension 12. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_dim12_beta6_T56

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
