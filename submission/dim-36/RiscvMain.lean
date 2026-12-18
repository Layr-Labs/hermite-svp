import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim36_b20_t194
def n : Nat := 36
def cycleBound : Nat := 12636285833439405351592671182767
def spaceBound : Nat := 5867943360
def gammaNumerator : Nat := 3463
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-20 (`T = 194`, Blichfeldt 1914 bound) prefix certificate through dimension 36. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim36_b20_t194

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
