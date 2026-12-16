import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 20
def cycleBound : Nat := 851013412958200547
def spaceBound : Nat := 44120224
def gammaNumerator : Nat := 175870089
def gammaDenominator : Nat := 42076795

/-- Exact δ = 99/100 integer LLL through dimension 20, certifying the binary64-sharp
    rational envelope `γ = 175870089/42076795 ≈ 4.179740614749769` for `(50/37)^((20-1)/4)`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
