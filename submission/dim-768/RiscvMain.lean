import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim768_b44_t41160
def n : Nat := 768
def cycleBound : Nat :=
  823366491976226375986921500652660520721212839257427957565821081672293766835
def spaceBound : Nat := 2384086182016
def gammaNumerator : Nat := 21863844
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-44 (`T = 41160`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 768. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim768_b44_t41160

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
