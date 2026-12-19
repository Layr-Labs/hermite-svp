import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim50_b48_t14
def n : Nat := 50
def cycleBound : Nat := 54722660254023117580930741390828690286425346159449277826664815329107294989579
def spaceBound : Nat := 5953954440
def gammaNumerator : Nat := 3077
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-48 (`T = 14`, `5.98 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 50. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim50_b48_t14

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
