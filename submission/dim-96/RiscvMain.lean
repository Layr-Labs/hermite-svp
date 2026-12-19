import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim96_b48_t36_36
def n : Nat := 96
def cycleBound : Nat :=
  69794372864481160271791735165122201913227778665915395689588004181187567680155
def spaceBound : Nat := 2378192849280
def gammaNumerator : Nat := 774
def gammaDenominator : Nat := 100

/-- Deterministic Primal Progressive BKZ-47->48 (T1=36, T2=36) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 96. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim96_b48_t36_36

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
