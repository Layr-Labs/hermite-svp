import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim384_b36_t10500
def n : Nat := 384
def cycleBound : Nat := 5736041265291331724800279803730963644836411389117552892927
def spaceBound : Nat := 1200874270848
def gammaNumerator : Nat := 10566
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-36 (`T = 10500`, `dim-1024-99` + Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 384. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim384_b36_t10500

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
