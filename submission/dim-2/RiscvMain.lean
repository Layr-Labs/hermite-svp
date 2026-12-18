import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 7

def spaceBound : Nat := 2784

def gammaNumerator : Nat := 322324057653

def gammaDenominator : Nat := 1738886

/-- One straight-line copy and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    have hp' : p = 1 ∨ p = 2 := by omega
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hp' with rfl | rfl <;> rcases hk' with rfl | rfl
    · decide
    · omega
    · decide
    · decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    unfold cycleBound spaceBound gammaNumerator gammaDenominator
    rw [show image = StraightColumn.image by rfl]
    obtain ⟨halted, output, cycles⟩ := StraightColumn.run basis hk hkp (by omega) input
    simp only [StraightColumn.gammaNum, StraightColumn.gammaDen] at output cycles
    refine ⟨halted, ?_, ?_⟩
    · rw [output]
      exact firstColumn_short hk hkp (by omega) basis input
    · rw [cycles]

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
