import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 127
def cycleBound : Nat := 328928127323818455923
def spaceBound : Nat := 469213184
def gammaNumerator : Nat := 14188
def gammaDenominator : Nat := 1

/-- The accepted dim-128 reduction certificate restricted to cutoff 127 via the trusted
prefix-restriction lemma `RiscvPrefixCertificate.of_le`. Same image, same budgets,
same length multiplier; one supported lower cutoff. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  (HermiteSVP.Lll.CellRiscv64.certificate).of_le
    (show SupportedDimension n by unfold n SupportedDimension; decide)
    (show n ≤ 128 by unfold n; decide)

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
