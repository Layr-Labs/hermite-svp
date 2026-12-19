import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b32_t2660
def n : Nat := 1024
def cycleBound : Nat := 553702365048238398541557009170803544923750851135
def spaceBound : Nat := 2382304924360
def gammaNumerator : Nat := 592529221650
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-32 (`T = 2660`, Blichfeldt 1914 + Gauss–Seidel `O(k²/β²)` contraction + Poisson `θ₃` Chernoff–Gaussian + position-dependent `detLimbPos` bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b32_t2660

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
