import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim448_b36_t15000
def n : Nat := 448
def cycleBound : Nat := 13013515208833687944461536804532469969433835948600219815427
def spaceBound : Nat := 1201085548160
def gammaNumerator : Nat := 49490
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-36 (`T = 15000`, `dim-1024-99` + Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 448. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim448_b36_t15000

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
