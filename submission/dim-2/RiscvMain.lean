import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 21

def spaceBound : Nat := 3168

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
    rcases (show k = 1 ∨ k = 2 by omega) with h|h
    · subst k
      exact Fast2.runOne p hkp hpn
    · subst k
      have h : p = 2 := by omega
      subst p
      intro B input
      have width : outputLimbs 2 gammaNumerator gammaDenominator = 1 := by decide
      obtain ⟨halt, output, cost⟩ := Fast2.runTwo B input width
      unfold cycleBound spaceBound
      rw [show image = Fast2.image by rfl]
      refine ⟨halt, ?_, ?_⟩
      · rw [output]
        exact result2_short B input
      · exact cost.le.trans (by split <;> decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
