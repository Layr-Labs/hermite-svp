import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 1024
def cycleBound : Nat := 4436115640419932132163345252
def spaceBound : Nat := 1199986886720
def gammaNumerator : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def gammaDenominator : Nat := 1

/-- One fixed image solves every admitted actual dimension and precision through 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
