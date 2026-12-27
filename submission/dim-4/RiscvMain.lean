import DeterministicCertificate
import RiscvArtifact
import Submission.Rank4Certified

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 4
def cycleBound : Nat := 912761
def spaceBound : Nat := 31328
def gammaNumerator : Nat := 2677856359996299
def gammaDenominator : Nat := 2251799813685248

set_option maxRecDepth 8192 in
private theorem exact_image : image = HermiteSVP.Rank4Research.image := by rfl

/-- The scored RV64IM executable is certified for every admissible
    precision and actual input dimension through four. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [exact_image]
  exact HermiteSVP.Rank4Research.final_certificate

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
