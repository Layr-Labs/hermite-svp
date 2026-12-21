import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim20_b12_t108
def n : Nat := 19
def cycleBound : Nat := 366442101518860065382325029
def spaceBound : Nat := 5857743296
def gammaNumerator : Nat := 3329
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-12 (`T = 108`) prefix certificate through dimension 20, restricted to cutoff 19 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim20_b12_t108.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
