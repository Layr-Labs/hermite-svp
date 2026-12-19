import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim192_b36_t2286
def n : Nat := 192
def cycleBound : Nat := 44987710219813990526311484423511931679127107080767445929
def spaceBound : Nat := 81483966848
def gammaNumerator : Nat := 1033
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-36 (`T = 2286`, Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 192. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim192_b36_t2286

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
