import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 255
def cycleBound : Nat := 178491029137051244062019
def spaceBound : Nat := 5861520192
def gammaNumerator : Nat := 217009061
def gammaDenominator : Nat := 1

/-- The accepted dim-256 reduction certificate restricted to cutoff 255 via the trusted
prefix-restriction lemma `RiscvPrefixCertificate.of_le`. Same image, same budgets,
same length multiplier; one supported lower cutoff. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  (HermiteSVP.Lll.CellRiscv64.certificate).of_le
    (show SupportedDimension n by unfold n SupportedDimension; decide)
    (show n ≤ 256 by unfold n; decide)

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
