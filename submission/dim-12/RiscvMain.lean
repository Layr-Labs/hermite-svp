import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 12
def cycleBound : Nat := 851013412958200547
def spaceBound : Nat := 44120224
def gammaNumerator : Nat := 216818302
def gammaDenominator : Nat := 94729047

/-- Exact δ = 99/100 integer LLL through dimension 12, certifying the binary64-sharp
    rational envelope `γ = 216818302/94729047 ≈ 2.2888259606369736` for `(50/37)^((12-1)/4)`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
