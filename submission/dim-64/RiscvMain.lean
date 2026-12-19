import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b24_t29
def n : Nat := 64
def cycleBound : Nat := 179321014575207880517999059826
def spaceBound : Nat := 5885112584
def gammaNumerator : Nat := 7269
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-24 (`T = 29`, Gauss–Seidel + Blichfeldt + Poisson-`θ₃` Chernoff)
prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b24_t29

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
