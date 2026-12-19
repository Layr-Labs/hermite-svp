import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim56_b48_t14
def n : Nat := 56
def cycleBound : Nat := 76948231908449374344495174263590498407101636382677479311669838656061972694487
def spaceBound : Nat := 5964340232
def gammaNumerator : Nat := 3433
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-48 (`T = 14`, `5.98 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 56. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim56_b48_t14

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
