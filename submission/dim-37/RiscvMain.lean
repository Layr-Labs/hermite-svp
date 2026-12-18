import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 37

def cycleBound : Nat := 188

def spaceBound : Nat := 100544

def gammaNumerator : Nat := 687194767360

def gammaDenominator : Nat := 10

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
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le⟩
    unfold cycleBound spaceBound gammaNumerator gammaDenominator
    rw [output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge

