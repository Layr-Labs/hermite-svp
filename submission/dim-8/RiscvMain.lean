import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim8_beta4_T32
def n : Nat := 8
def cycleBound : Nat := 3172102407037965178624
def spaceBound : Nat := 469968448
def gammaNumerator : Nat := 2019
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-4 (`T = 32`) prefix certificate through dimension 8. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_dim8_beta4_T32

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
