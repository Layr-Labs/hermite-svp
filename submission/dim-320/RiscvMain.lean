import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim320_b47_t168_122
def n : Nat := 320
def cycleBound : Nat :=
  112231369371649199887235655716290761498131516549024035761133839517625488672123
def spaceBound : Nat := 2380405463296
def gammaNumerator : Nat := 873
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-46->47 (T1=168, T2=122) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 320. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim320_b47_t168_122

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
