import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim96_b46_t1140
def n : Nat := 96
def cycleBound : Nat :=
  5055558523939004584384279973525328031867934527271806765343857513921337992295
def spaceBound : Nat := 2378106672000
def gammaNumerator : Nat := 812
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-46 (`T = 1140`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 96. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim96_b46_t1140

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
