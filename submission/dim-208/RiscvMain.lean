import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w6_dim208_b45_t2952
def n : Nat := 208
def cycleBound : Nat :=
  367589804047474941192516580933265984580856475539809991676887536509916613931
def spaceBound : Nat := 2379099623872
def gammaNumerator : Nat := 9218
def gammaDenominator : Nat := 100

/-- Deterministic Primal BKZ-45 (`T = 2952`, Jacobi-Theta Poisson Summation + Blichfeldt 1914) prefix certificate through dimension 208. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w6_dim208_b45_t2952

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
