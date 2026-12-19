import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim1024_b46_t1608_194
def n : Nat := 1024
def cycleBound : Nat :=
  111949904550596949139176966763791484231255422042658817274924652335432944712309
def spaceBound : Nat := 2387347397248
def gammaNumerator : Nat := 3623132652
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-45->46 (T1=1608, T2=194) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim1024_b46_t1608_194

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
