import DeterministicCertificate
import RiscvArtifact
import Submission.Cramer2D

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 19

def spaceBound : Nat := 3104

def gammaNumerator : Nat := 131071

def gammaDenominator : Nat := 256

-- One 17-instruction RV64IM image certifies dim-2 with W = 19, S = 3104, gamma = 131071/256.
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Cramer2D.image by rfl]
    exact Cramer2D.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
