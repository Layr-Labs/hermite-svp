import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b36_t1048
def n : Nat := 128
def cycleBound : Nat := 6117189085412447943941053524878624736965382623085550595
def spaceBound : Nat := 81377561216
def gammaNumerator : Nat := 223
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-36 (`T = 1048`, Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 128. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim128_b36_t1048

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
