import Challenge
import RiscvArtifact
import RiscvCandidate.MainSolves

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 100000

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 8

def cycleBound : Nat := 13835494

theorem certificate : RiscvPrefixCertificate maxDimension image cycleBound := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  exact RiscvCandidate.certificate.forDimension hn hmax

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
