import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim224_b48_t84_1
def n : Nat := 224
def cycleBound : Nat :=
  107971241857218709387204635410726969395557277920281089871935807235875419396042
def spaceBound : Nat := 2379534996864
def gammaNumerator : Nat := 11433
def gammaDenominator : Nat := 100

/-- Deterministic Primal Progressive BKZ-47->48 (T1=84, T2=1) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 224. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim224_b48_t84_1

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
