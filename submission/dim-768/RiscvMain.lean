import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim768_b46_t912_802
def n : Nat := 768
def cycleBound : Nat :=
  112181706534386950468772055327356824181114484829423583004484084363714323253025
def spaceBound : Nat := 2384709080448
def gammaNumerator : Nat := 14048242
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-45->46 (T1=912, T2=802) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 768. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim768_b46_t912_802

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
