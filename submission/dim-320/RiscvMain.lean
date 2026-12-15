import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 320
def cycleBound : Nat := 126985138470697067965779971
def spaceBound : Nat := 81201973312
def gammaNumerator : Nat := 50774751242147852
def gammaDenominator : Nat := 1

/-- The accepted dimension-512 certificate restricts to this lower supported track
with the identical image and budgets (README: `RiscvPrefixCertificate.of_le`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate.of_le
    (by unfold SupportedDimension; decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
