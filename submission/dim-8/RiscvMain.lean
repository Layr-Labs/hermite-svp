import DeterministicCertificate
import RiscvArtifact
import Submission.DispatchCopy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 8

def cycleBound : Nat := 20

def spaceBound : Nat := 10016

def gammaNumerator : Nat := 76834448291

def gammaDenominator : Nat := 103627

/-- One 101-instruction dispatch-unrolled RV64IM image certifies every admitted
dimension and precision through cutoff 8 in exactly 20 cycles. -/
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
      DispatchCopy.run (W := cycleBound) basis hk hkp hpn spaceBound (by unfold cycleBound; decide) input
    rw [show image = DispatchCopy.image by rfl,
      show gammaNumerator = gammaNum by rfl, show gammaDenominator = gammaDen by rfl]
    refine ⟨halted, ?_, cycles.le⟩
    rw [output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
