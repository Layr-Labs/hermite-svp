import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 44
def cycleBound : Nat := 215930968355517
def spaceBound : Nat := 44120224
def gammaNumerator : Nat := 65536
def gammaDenominator : Nat := 1

/-- The accepted dimension-64 certificate restricts to this lower supported track
with the identical image and budgets (README: `RiscvPrefixCertificate.of_le`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate.of_le
    (by unfold SupportedDimension; decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
