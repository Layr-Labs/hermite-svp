import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim512_b45_t17880
def n : Nat := 512
def cycleBound : Nat :=
  33266585564093455943999922467774337253416870452154329209737133112711518435595
def spaceBound : Nat := 2381939663616
def gammaNumerator : Nat := 67216
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-45 (`T = 17880`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim512_b45_t17880

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
