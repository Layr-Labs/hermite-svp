import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 456

def spaceBound : Nat := 273024

def gammaNumerator : Nat := 34359738368

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding. -/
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
    have fuel : 7 * k + 8 ≤ cycleBound := by unfold cycleBound; omega
    have room : 64 ≤ spaceBound - fixedSpaceBits p k image 34359738368 1 := by
      unfold spaceBound image
      interval_cases p <;> interval_cases k <;> decide
    rw [show image = FirstColumnCopy.image by rfl]
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp hpn spaceBound room fuel input
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    show HermiteShortVector 34359738368 1 basis
      (riscvDimensionOutput p k 34359738368 1
        (Riscv.execute image cycleBound (riscvDimensionInitial p image basis spaceBound 34359738368 1)
          (some (dimensionRegions p k image spaceBound 34359738368 1))).state)
    rw [show image = FirstColumnCopy.image from rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
