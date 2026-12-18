import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled25

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 25

def cycleBound : Nat := 78

def spaceBound : Nat := 46272

def gammaNumerator : Nat := 41943034800001

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Unrolled25.image by rfl]
    exact Unrolled25.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Unrolled25.image by rfl]
    exact Unrolled25.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
