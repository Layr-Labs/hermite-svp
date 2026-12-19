import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b36_t18
def n : Nat := 64
def cycleBound : Nat := 7389725068242369567274046167241758403111496926899
def spaceBound : Nat := 5920399112
def gammaNumerator : Nat := 5037
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-36 (`T = 18`, Gauss–Seidel + Blichfeldt + Poisson-`θ₃` Chernoff)
prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim64_b36_t18

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
