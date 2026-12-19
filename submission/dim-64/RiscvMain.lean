import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b32_t30
def n : Nat := 64
def cycleBound : Nat := 455017036534295388587916482275410230588527
def spaceBound : Nat := 5907195144
def gammaNumerator : Nat := 5557
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-32 (`T = 30`, Gauss–Seidel + Blichfeldt + Poisson-`θ₃` Chernoff)
prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b32_t30

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
