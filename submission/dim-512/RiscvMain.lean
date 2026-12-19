import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim512_b47_t396_12
def n : Nat := 512
def cycleBound : Nat :=
  109760122621387523069074700905468661157872195621619533839021625330844262666763
def spaceBound : Nat := 2382365808640
def gammaNumerator : Nat := 55647
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-46->47 (T1=396, T2=12) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim512_b47_t396_12

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
