import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim400_b45_t10920
def n : Nat := 400
def cycleBound : Nat :=
  9684685269177811061017830806124149922416029779518179778569829637623569455275
def spaceBound : Nat := 2380879989440
def gammaNumerator : Nat := 5910
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-45 (`T = 10920`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 400. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim400_b45_t10920

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
