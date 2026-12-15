import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 32
def cycleBound : Nat := 851013412958200547
def spaceBound : Nat := 44120224
def gammaNumerator : Nat := 115
def gammaDenominator : Nat := 1

/-- Prefix-restriction of the accepted cutoff-64 certificate down to dimension 32. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  RiscvPrefixCertificate.of_le HermiteSVP.Lll.CellRiscv64.certificate
    (by unfold n SupportedDimension; decide) (by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
