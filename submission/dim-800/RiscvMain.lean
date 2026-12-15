import Submission.CellRiscv64
import PrefixCertificate
import RiscvArtifact

set_option maxRecDepth 16384

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := HermiteSVP.Lll.CellImage64.image
def n : Nat := 800
def cycleBound : Nat := 103509136716849086601379600387
def spaceBound : Nat := 1199986755648
def gammaNumerator : Nat := 2779634406731076061283386075274436
def gammaDenominator : Nat := 1

/-- The accepted dim-1024 reduction certificate restricted to cutoff 800 via the trusted
prefix-restriction lemma `RiscvPrefixCertificate.of_le`. Same image, same budgets,
same length multiplier; one supported lower cutoff. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  (HermiteSVP.Lll.CellRiscv64.certificate).of_le
    (show SupportedDimension n by unfold n SupportedDimension; decide)
    (show n ≤ 1024 by unfold n; decide)

theorem image_matches_artifact : image=RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
