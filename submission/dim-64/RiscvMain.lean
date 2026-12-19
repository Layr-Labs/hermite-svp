import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b48_t4
def n : Nat := 64
def cycleBound : Nat := 128711414128713230005662529888501050294689126968375028744047149536848666461
def spaceBound : Nat := 5904463752
def gammaNumerator : Nat := 40137
def gammaDenominator : Nat := 10000

/-- Deterministic Primal BKZ-48 (`T = 4`, exact finite-tour Gauss–Seidel vector recurrence `gsIterList`
over Blichfeldt 1914 Hermite constants, per-index Hadamard–LLL determinant limb bounds `≤ 141`, and
per-position weighted Poisson-`θ₃` Chernoff tree bounds, `< 2^89` entry bounds) prefix certificate
through dim 64 (`γ = 4.0137`, `W ≈ 1.287e74`, `S = 5.904 Gbits`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b48_t4

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
