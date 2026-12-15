import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 16
def cycleBound : Nat := 215930968355517
def spaceBound : Nat := 44120224
def gammaNumerator : Nat := 65536
def gammaDenominator : Nat := 1

/-- Downward restriction of the dim-64 reduction certificate to cutoff 16 via of_le. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Lll.CellRiscv64.certificate.of_le
    (show SupportedDimension n by unfold SupportedDimension n; decide)
    (show n ≤ 64 by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
