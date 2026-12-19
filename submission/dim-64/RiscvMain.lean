import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b40_t6
def n : Nat := 64
def cycleBound : Nat := 8739872704383560305950437192460249048025625724474820303
def spaceBound : Nat := 5890184584
def gammaNumerator : Nat := 43809
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-40 (`T = 6`, formally verified Cohn–Elkies 2003 linear-programming
Hermite constant certificates for all `d = 2..49`, exact finite-tour Gauss–Seidel vector recurrence
`gsIterList`, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and per-position weighted
Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate through dim 64
(`γ = 4.3809`, `W ≈ 8.740e54`, `S = 5.890 Gbits`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim64_b40_t6

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
