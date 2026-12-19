import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w7_dim192_b48_t72_2
def n : Nat := 192
def cycleBound : Nat :=
  95419119574461130689922178333583974059436855168479002501357218526164576209817
def spaceBound : Nat := 2379199215744
def gammaNumerator : Nat := 5790
def gammaDenominator : Nat := 100

/-- Deterministic Primal Progressive BKZ-47->48 (T1=72, T2=2) (Gauss-Seidel O(k^2/beta^2) + Hadamard-Lovasz + Jacobi-Theta Poisson) prefix certificate through dimension 192. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w7_dim192_b48_t72_2

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
