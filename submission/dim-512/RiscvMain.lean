import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 512
def cycleBound : Nat := 126985138470697067965779971
def spaceBound : Nat := 81201973312
def gammaNumerator : Nat := 50774751242147852
def gammaDenominator : Nat := 1

/-- One fixed image solves every admitted actual dimension and precision through 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
