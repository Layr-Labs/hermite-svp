import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim640_b47_t612_2
def n : Nat := 640
def cycleBound : Nat :=
  90627028349940158762043038949826663628199645748634807159008296470407905317211
def spaceBound : Nat := 2383676228096
def gammaNumerator : Nat := 897677
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-46->47 (T1=612, T2=2) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 640. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim640_b47_t612_2

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
