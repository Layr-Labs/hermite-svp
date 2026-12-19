import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim256_b45_t4476
def n : Nat := 256
def cycleBound : Nat :=
  1039709057030939469914724780163676647437221531315229135942777305050354756235
def spaceBound : Nat := 2379543824128
def gammaNumerator : Nat := 2604
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-45 (`T = 4476`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim256_b45_t4476

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
