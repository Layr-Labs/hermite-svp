import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim640_b45_t27936
def n : Nat := 640
def cycleBound : Nat :=
  101540793434063366331564056978771244774218340956718026648367247653698643022859
def spaceBound : Nat := 2383144956160
def gammaNumerator : Nat := 1083169
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-45 (`T = 27936`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 640. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim640_b45_t27936

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
