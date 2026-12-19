import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b48_t14
def n : Nat := 64
def cycleBound : Nat := 114556203623500868777488434617211033868242394453585564499072257717855119869207
def spaceBound : Nat := 5978397960
def gammaNumerator : Nat := 4087
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-48 (`T = 14`, Gauss–Seidel + Blichfeldt + Poisson-`θ₃` Chernoff, `< 2^89` entry bounds)
prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b48_t14

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
