import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b49_t7
def n : Nat := 64
def cycleBound : Nat := 112823383110299664156720239577596673860970813969201912954275958427461655483925
def spaceBound : Nat := 5906411080
def gammaNumerator : Nat := 40322
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-49 (`T = 7`, exact half-dimension Gauss–Seidel contraction `ρ = 5/21`,
Blichfeldt 1914 bound, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and per-position
weighted Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate through dim 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b49_t7

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
