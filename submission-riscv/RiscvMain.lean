import Challenge
import RiscvArtifact
import RiscvCandidate.MainSolves

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 100000

def image : Riscv.Image := RiscvArtifact.image

def cycleBound : Nat := 13835494 -- yukon:cycle-bound

theorem certificate : RiscvCertificate image cycleBound := by
  exact RiscvCandidate.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
