import Submission.CellRiscv64
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 124
def cycleBound : Nat := 328928127323818455923
def spaceBound : Nat := 469213184
def gammaNumerator : Nat := 14188
def gammaDenominator : Nat := 1

/-- Prefix-restriction of the accepted cutoff-128 certificate down to dimension 124. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  RiscvPrefixCertificate.of_le HermiteSVP.Lll.CellRiscv64.certificate
    (by unfold n SupportedDimension; decide) (by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
