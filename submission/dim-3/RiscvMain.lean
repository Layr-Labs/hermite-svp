import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 3

def cycleBound : Nat := 9768668155717600

def spaceBound : Nat := 5952

def gammaNumerator : Nat := 9863382151

def gammaDenominator : Nat := 8541939510

/-- One image and one budget cover every admitted dimension and encoding.
Greedy local reduction over the `{-1,0,1}` neighbourhood returns a vector within
`9863382151/8541939510 ≥ 2/√3` of the determinant bound at every `k ≤ 3`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have himg : image = Greedy.image := by rfl
  constructor
  · unfold DimensionLayoutValid
    rw [himg]
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    exact Greedy.run p k hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
