import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b49_t4
def n : Nat := 64
def cycleBound : Nat := 64470504634456950946697279758626670777697607982401093193225274445857193574553
def spaceBound : Nat := 5906411080
def gammaNumerator : Nat := 39551
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-49 (`T = 4`, exact finite-tour Gauss–Seidel vector recurrence `gsIterList`
over Blichfeldt 1914 Hermite constants, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and
per-position weighted Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate
through dim 64 breaking the `γ < 4.0` barrier (`γ = 3.9551`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b49_t4

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
