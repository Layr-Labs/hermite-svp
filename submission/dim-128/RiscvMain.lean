import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim128_b46_t1524
def n : Nat := 128
def cycleBound : Nat :=
  16046437234426309187101096380543735847711304107092497172496715988118892562455
def spaceBound : Nat := 2378414361984
def gammaNumerator : Nat := 1590
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-46 (`T = 1524`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 128. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim128_b46_t1524

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
