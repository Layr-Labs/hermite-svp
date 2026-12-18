import DeterministicCertificate
import RiscvArtifact
import Submission.Cramer2D

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 20

def spaceBound : Nat := 3136

def gammaNumerator : Nat := 431757

def gammaDenominator : Nat := 1000

-- One 18-instruction RV64IM image certifies dim-2 with W = 20, S = 3136, gamma = 431757/1000.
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
