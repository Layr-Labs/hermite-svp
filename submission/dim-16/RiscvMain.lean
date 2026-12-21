import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 16
def cycleBound : Nat := 25274537577289
def spaceBound : Nat := 854496
def gammaNumerator : Nat := 738981
def gammaDenominator : Nat := 250000

/-- Exact δ = 99/100 integer LLL through dimension 16, certifying the binary64-sharp
    rational envelope `γ = 738981/250000 ≈ 3.093008054914829` for `(50/37)^((16-1)/4)`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
