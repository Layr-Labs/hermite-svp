import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim28_b16_t164
def n : Nat := 28
def cycleBound : Nat := 796984772052862251873138101
def spaceBound : Nat := 5861785024
def gammaNumerator : Nat := 1457
def gammaDenominator : Nat := 500

/-- Deterministic Primal BKZ-16 (`T = 164`, Blichfeldt 1914 bound) prefix certificate through dimension 28. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim28_b16_t164

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
