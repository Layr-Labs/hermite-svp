import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim1024_b44_t73164
def n : Nat := 1024
def cycleBound : Nat :=
  3469919017066140189654928586219356431204442708970245923886427861378729769383
def spaceBound : Nat := 2386519093760
def gammaNumerator : Nat := 6136318761
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-44 (`T = 73164`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim1024_b44_t73164

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
