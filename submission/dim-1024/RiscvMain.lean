import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 1024
def cycleBound : Nat := 103509136716849086601379600387
def spaceBound : Nat := 1199986755648
def gammaNumerator : Nat := 2779634406731076061283386075274436
def gammaDenominator : Nat := 1

/-- One fixed image solves every admitted actual dimension and precision through 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
