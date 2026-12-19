import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim400_b47_t252_42
def n : Nat := 400
def cycleBound : Nat :=
  110629442400305767241753002500503461261513714495787844741556507571379766184099
def spaceBound : Nat := 2381214148416
def gammaNumerator : Nat := 4794
def gammaDenominator : Nat := 1

/-- Deterministic Primal Progressive BKZ-46->47 (T1=252, T2=42) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 400. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim400_b47_t252_42

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
