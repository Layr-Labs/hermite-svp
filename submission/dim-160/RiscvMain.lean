import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim160_b48_t48_5
def n : Nat := 160
def cycleBound : Nat :=
  97730609740571283497581299139588251254471091943496949598201417958024500316718
def spaceBound : Nat := 2378862058368
def gammaNumerator : Nat := 2909
def gammaDenominator : Nat := 100

/-- Deterministic Primal Progressive BKZ-47->48 (T1=48, T2=5) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 160. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim160_b48_t48_5

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
