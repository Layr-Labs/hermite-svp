import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim256_b47_t0_108
def n : Nat := 256
def cycleBound : Nat :=
  35554788448786138296444564866295118880208685723307040111130068970388590718603
def spaceBound : Nat := 2379759715328
def gammaNumerator : Nat := 2262
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-47 (T=108) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim256_b47_t0_108

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
