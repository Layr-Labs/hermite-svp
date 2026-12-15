import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 1024
def cycleBound : Nat := 103509136716849086601379600387
def spaceBound : Nat := 1199986755648
def gammaNumerator : Nat := 2779634406731076061283386075274436
def gammaDenominator : Nat := 1

/-- The accepted dimension-1024 certificate restricts to this lower supported track
with the identical image and budgets (README: `RiscvPrefixCertificate.of_le`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate.of_le
    (by unfold SupportedDimension; decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
