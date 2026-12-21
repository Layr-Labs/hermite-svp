import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim20_b16_t108
def n : Nat := 17
def cycleBound : Nat := 368019731670200170941143197
def spaceBound : Nat := 5860249280
def gammaNumerator : Nat := 2907
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-16 (`T = 108`) prefix certificate through dimension 20, restricted to cutoff 17 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim20_b16_t108.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
