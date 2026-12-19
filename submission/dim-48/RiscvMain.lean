import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim48_b48_t1
def n : Nat := 48
def cycleBound : Nat :=
  109283444468630518360971499923239488404004367847030020053717410438057140611190
def spaceBound : Nat := 2377691294208
def gammaNumerator : Nat := 26715
def gammaDenominator : Nat := 10000

/-- Deterministic Primal SVP-48 (`T = 1`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 48. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim48_b48_t1

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
