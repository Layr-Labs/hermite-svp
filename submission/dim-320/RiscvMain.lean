import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim320_b36_t7000
def n : Nat := 320
def cycleBound : Nat := 2212692656512066018681962190693294117185952293155862991427
def spaceBound : Nat := 1200676866688
def gammaNumerator : Nat := 2256
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-36 (`T = 7000`, `dim-1024-99` + Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 320. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim320_b36_t7000

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
