import DeterministicCertificate
import RiscvArtifact
import Submission.Complete

set_option maxRecDepth 100000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 2
def cycleBound : Nat := 1683
def spaceBound : Nat := 3968
def gammaNumerator : Nat := 537284965911771
def gammaDenominator : Nat := 500000000000000

/-- Exact Gauss reduction in dimension two, with a direct copy in dimension one. -/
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
    rw [show image = GaussMachine.image by rfl]
    have lower : 1 ≤ k := by omega
    have upper : k ≤ 2 := by omega
    interval_cases k
    · exact GaussMachine.run_one (by omega) hpn basis input
    · have precision : p = 2 := by omega
      subst p
      exact GaussMachine.run_two basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
