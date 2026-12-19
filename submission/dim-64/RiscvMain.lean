import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim64_b48_t0_24
def n : Nat := 64
def cycleBound : Nat :=
  6223464772090382123887139620724451535039207606342526051037361775676857351891
def spaceBound : Nat := 2377858446464
def gammaNumerator : Nat := 409
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-48 (T=24) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim64_b48_t0_24

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
