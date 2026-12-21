import DeterministicCertificate
import RiscvArtifact
import Submission.LoopCopy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 8

def cycleBound : Nat := 44

def spaceBound : Nat := 7072

def gammaNumerator : Nat := 76834448291

def gammaDenominator : Nat := 103627

/-- One 9-instruction zero-scratch RV64IM loop certifies every admitted dimension
and precision through cutoff 8 in at most 44 cycles and 7072 bits of space, with
the exact sharp first-column Hermite bound `76834448291 / 103627`. -/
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
    obtain ⟨halted, output, cycles⟩ :=
      LoopCopy.run (W := cycleBound) basis hk hkp hpn spaceBound (by unfold cycleBound; decide) input
    rw [show image = LoopCopy.image by rfl,
      show gammaNumerator = gammaNum by rfl, show gammaDenominator = gammaDen by rfl]
    refine ⟨halted, ?_, cycles⟩
    rw [output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
