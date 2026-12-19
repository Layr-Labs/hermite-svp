import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 7

def spaceBound : Nat := 2784

def gammaNumerator : Nat := 88369882802

def gammaDenominator : Nat := 476743

/-- One 7-instruction branchless image covers every admitted dimension and encoding
on `dim-2` with optimal `W = 7`, `S = 2784`, and `γ = 88369882802/476743`. -/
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
    obtain ⟨halted, output, cycles⟩ := FastCopy.run basis hk hkp hpn input
    unfold cycleBound spaceBound gammaNumerator gammaDenominator
    rw [show image = FastCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le⟩
    rw [output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
