import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim60_b48_t14
def n : Nat := 60
def cycleBound : Nat := 94508955080869036282877792624225204440902607638288523082089122180896245914975
def spaceBound : Nat := 5971368072
def gammaNumerator : Nat := 1849
def gammaDenominator : Nat := 500

/-- Deterministic Primal BKZ-48 (`T = 14`, `5.98 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 60. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim60_b48_t14

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
