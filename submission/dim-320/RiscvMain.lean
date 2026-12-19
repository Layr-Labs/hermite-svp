import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim320_b45_t6984
def n : Nat := 320
def cycleBound : Nat :=
  3170062517961016715824643390794255373427039107354826901685299957469672682251
def spaceBound : Nat := 2380137008640
def gammaNumerator : Nat := 1043
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-45 (`T = 6984`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 320. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim320_b45_t6984

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
