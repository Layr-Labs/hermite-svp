import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 256
def cycleBound : Nat := 7649836378158710063668
def spaceBound : Nat := 5861536576
def gammaNumerator : Nat := 18446744073709551616
def gammaDenominator : Nat := 1

/-- One fixed image solves every admitted actual dimension and precision through 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
