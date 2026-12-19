import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim160_b46_t1908
def n : Nat := 160
def cycleBound : Nat :=
  39276103557366243980362130468124715691279189040465550979493889842829175805767
def spaceBound : Nat := 2378722193280
def gammaNumerator : Nat := 3132
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-46 (`T = 1908`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 160. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim160_b46_t1908

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
