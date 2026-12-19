import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim224_b20_t5288
def n : Nat := 224
def cycleBound : Nat := 159143665435741593452728048751779
def spaceBound : Nat := 81282895104
def gammaNumerator : Nat := 1636
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-20 (`T = 5288`, Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 224. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim224_b20_t5288

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
