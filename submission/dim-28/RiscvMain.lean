import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim28_b8_t170
def n : Nat := 28
def cycleBound : Nat := 819452314777550101523899487
def spaceBound : Nat := 5856171968
def gammaNumerator : Nat := 1507
def gammaDenominator : Nat := 200

/-- Deterministic Primal BKZ-8 (`T = 170`) prefix certificate through dimension 28. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim28_b8_t170

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
