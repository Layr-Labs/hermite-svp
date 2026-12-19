import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim896_b46_t1236_378
def n : Nat := 896
def cycleBound : Nat :=
  112050372615554819058091361184830114419043990736851116934373820091495467716677
def spaceBound : Nat := 2385992613248
def gammaNumerator : Nat := 219681072
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-45->46 (T1=1236, T2=378) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 896. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim896_b46_t1236_378

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
