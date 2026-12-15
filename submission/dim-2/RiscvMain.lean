import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 2
def cycleBound : Nat := 8
def spaceBound : Nat := 2816
def gammaNumerator : Nat := 322324057653
def gammaDenominator : Nat := 1738886

/-- Unrolled 8-instruction first-column copy on dim-2: W = 8, S = 2816,
    and binary64-optimal first-column multiplier `sqrt(2)*(2^17 - 1)`. -/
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
    rw [show image = FirstColumnCopy.image by rfl]
    have lower : 1 ≤ k := by omega
    have upper : k ≤ 2 := by omega
    interval_cases k
    · obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run_one hkp hpn basis input
      dsimp only [cycleBound, spaceBound, gammaNumerator, gammaDenominator]
      refine ⟨halted, ?_, cycles⟩
      rw [output]
      exact firstColumn_short hk hkp hpn basis input
    · have hp2 : p = 2 := by omega
      subst p
      obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run_two basis input
      dsimp only [cycleBound, spaceBound, gammaNumerator, gammaDenominator]
      refine ⟨halted, ?_, cycles⟩
      rw [output]
      exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
