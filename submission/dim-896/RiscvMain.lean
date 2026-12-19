import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim896_b44_t56016
def n : Nat := 896
def cycleBound : Nat :=
  1779592226496150253187314075845770922889448044885134260416213672373083829915
def spaceBound : Nat := 2385266836608
def gammaNumerator : Nat := 366216316
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-44 (`T = 56016`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 896. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim896_b44_t56016

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
