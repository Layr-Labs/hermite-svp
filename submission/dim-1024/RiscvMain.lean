import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b43_t74904
def n : Nat := 1024
def cycleBound : Nat :=
  12021935321623062392206986714229962522041581215226750303951022967211061770331
def spaceBound : Nat := 2386118434568
def gammaNumerator : Nat := 8361030641
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-43 (`T = 74904`, Blichfeldt 1914 + Chernoff–Gaussian enumeration bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b43_t74904

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
