import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim256_b36_t4196
def n : Nat := 256
def cycleBound : Nat := 678959601809502639752403816631086334174301091147347140767
def spaceBound : Nat := 1200480535680
def gammaNumerator : Nat := 483
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-36 (`T = 4196`, `dim-1024-99` + Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim256_b36_t4196

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
