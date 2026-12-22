import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option maxRecDepth 1000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := FirstColumnCopy.image

def n : Nat := 64

def cycleBound : Nat := 344

def spaceBound : Nat := 278656

def gammaNumerator : Nat := 34359738360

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
    have fuel : (if k ≤ 8 then 13 + 8 * k else
        16 + 41 * (k / 8 % 2) + 21 * (k / 4 % 2) + 11 * (k / 2 % 2) + 6 * (k % 2) + 82 * (k / 16)) ≤
        cycleBound := by
      unfold cycleBound
      interval_cases p <;> interval_cases k <;> decide
    have room : 64 ≤ spaceBound - fixedSpaceBits p k image 34359738360 1 := by
      unfold spaceBound image
      interval_cases p <;> interval_cases k <;> decide
    have img : image = FirstColumnCopy.image := rfl
    rw [img]
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp hpn spaceBound room fuel input
    refine ⟨halted, ?_, ?_⟩
    rotate_left
    · have h := cycles
      unfold gammaNumerator gammaDenominator; omega
    · show HermiteShortVector gammaNumerator gammaDenominator basis
        (riscvDimensionOutput p k gammaNumerator gammaDenominator
          (Riscv.execute FirstColumnCopy.image cycleBound
            (riscvDimensionInitial p FirstColumnCopy.image basis spaceBound gammaNumerator gammaDenominator)
            (some (dimensionRegions p k FirstColumnCopy.image spaceBound gammaNumerator gammaDenominator))).state)
      exact output ▸ firstColumn_short hk hkp (by omega) basis input

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
theorem image_matches_artifact : image = RiscvArtifact.image := by
  exact (set_option maxRecDepth 100000 in (rfl : image = FirstColumnCopy.image))

end HermiteSVP.RiscvChallenge
