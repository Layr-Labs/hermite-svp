import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim224_b45_t3432
def n : Nat := 224
def cycleBound : Nat :=
  533877623219064020865637301924959638880909068737938239589528862558501374091
def spaceBound : Nat := 2379247625088
def gammaNumerator : Nat := 13028
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-45 (`T = 3432`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 224. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim224_b45_t3432

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
