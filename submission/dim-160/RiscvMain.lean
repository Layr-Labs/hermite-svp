import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim160_b36_t1551
def n : Nat := 160
def cycleBound : Nat := 17671165355608560344052232761854809175019057153529948440
def spaceBound : Nat := 81429522944
def gammaNumerator : Nat := 479
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-36 (`T = 1551`, Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 160. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim160_b36_t1551

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
