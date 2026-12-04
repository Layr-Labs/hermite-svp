import Challenge
import RiscvArtifact
import RiscvCandidate.MainSolves

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 100000

def image : Riscv.Image := RiscvArtifact.image

def cycleBound : Nat := 13835494 -- yukon:cycle-bound

theorem certificate : RiscvDimensionCertificate 4 image cycleBound := by
  exact RiscvCandidate.certificate.forDimension (by decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
