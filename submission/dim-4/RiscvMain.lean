import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 12

def spaceBound : Nat := 4224

def gammaNumerator : Nat := 91623434939

def gammaDenominator : Nat := 349519

/-- One 24-instruction image and one budget `(W=12, S=4224, γ=91623434939/349519)`
cover every admitted dimension and precision encoding through cutoff 4. -/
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
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) input
    rw [show image = FirstColumnCopy.image by rfl,
        show cycleBound = 12 by rfl,
        show spaceBound = 4224 by rfl,
        show gammaNumerator = sharpGammaNum by rfl,
        show gammaDenominator = sharpGammaDen by rfl]
    refine ⟨halted, ?_, cycles⟩
    rw [output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
