import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b44_t5
def n : Nat := 64
def cycleBound : Nat := 10558426899038871328454947725570791709049674698200513823665172762
def spaceBound : Nat := 5897035400
def gammaNumerator : Nat := 42589
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-44 (`T = 5`, exact finite-tour Gauss–Seidel vector recurrence `gsIterList`
over Blichfeldt 1914 Hermite constants, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and
per-position weighted Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate
through dim 64 (`γ = 4.2589`, `W ≈ 1.056e64`, `S = 5.897 Gbits`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b44_t5

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
