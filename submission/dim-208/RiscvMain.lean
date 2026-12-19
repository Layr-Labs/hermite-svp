import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim208_b28_t3504
def n : Nat := 208
def cycleBound : Nat := 402140893839680665709931935589244507798299
def spaceBound : Nat := 81376249088
def gammaNumerator : Nat := 323
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-28 (`T = 3504`, Cohn–Elkies integer-SOS + `θ₃` subtree bound) prefix certificate through dimension 208. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_dim208_b28_t3504

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
