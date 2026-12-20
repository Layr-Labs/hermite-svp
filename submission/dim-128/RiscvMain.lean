import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b48_t22
def n : Nat := 128
def cycleBound : Nat := 47187918414675662234694198562009513203240545754396164911438781701395707862573
def spaceBound : Nat := 81305151560
def gammaNumerator : Nat := 13835
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-48 (`T = 22`, formally verified Cohn–Elkies 2003
linear-programming Hermite constant certificates for `d = 2..49`, exact finite-tour Gauss–Seidel
vector recurrence `gsIterList` with dimension monotonicity, per-index Hadamard–LLL determinant limb
bounds `≤ 413`, and per-position weighted Poisson-`θ₃` Chernoff tree bounds with `c = 20`,
`< 2^144` native entry bounds) prefix certificate through dimension 128 (`γ = 13.835`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim128_b48_t22

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
