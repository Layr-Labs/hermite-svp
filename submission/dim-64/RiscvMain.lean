import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b49_t4
def n : Nat := 64
def cycleBound : Nat := 64470504634456950946697279758626670777697607982401093193225274445857193574553
def spaceBound : Nat := 5906411080
def gammaNumerator : Nat := 38373
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-49 (`T = 4`, formally verified Cohn–Elkies 2003 linear-programming
Hermite constant certificates for all `d = 2..49`, exact finite-tour Gauss–Seidel vector recurrence
`gsIterList`, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and per-position weighted
Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate through dim 64
(`γ = 3.8373`, `W ≈ 6.447e76`, `S = 5.906 Gbits`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim64_b49_t4

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
