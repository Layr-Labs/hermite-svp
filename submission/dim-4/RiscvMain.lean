import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim4_beta3_T10
def n : Nat := 4
def cycleBound : Nat := 437045220518329356606
def spaceBound : Nat := 469813184
def gammaNumerator : Nat := 351
def gammaDenominator : Nat := 250

/-- Deterministic Primal BKZ-3 (`T = 10`) prefix certificate through dimension 4. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_dim4_beta3_T10

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
