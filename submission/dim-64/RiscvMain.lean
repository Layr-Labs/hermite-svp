import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim64_b46_t756
def n : Nat := 64
def cycleBound : Nat :=
  990093467470053629540483407108242524690028732472024037470501093683434589239
def spaceBound : Nat := 2377799113088
def gammaNumerator : Nat := 421
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-46 (`T = 756`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim64_b46_t756

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
