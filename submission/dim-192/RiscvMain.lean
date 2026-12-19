import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim192_b46_t2460
def n : Nat := 192
def cycleBound : Nat :=
  87561349213444936964286795055932777004515168600145328628379236125803982854415
def spaceBound : Nat := 2379032506752
def gammaNumerator : Nat := 6186
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-46 (`T = 2460`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 192. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim192_b46_t2460

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
