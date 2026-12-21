import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 24

def spaceBound : Nat := 3744

def gammaNumerator : Nat := 183248442727

def gammaDenominator : Nat := 699044

/-- One 9-instruction RV64IM sentinel-loop image (`W = 24`, `S = 3744` bits,
`γ = 183248442727 / 699044 ≈ 262141.5000014305`) covering every admitted
dimension and precision encoding through cutoff 4. -/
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
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run (W := cycleBound) basis hk hkp (by omega)
      spaceBound (by unfold cycleBound; omega) input
    rw [show image = FirstColumnCopy.image by rfl,
        show gammaNumerator = sharpGammaNum by rfl,
        show gammaDenominator = sharpGammaDen by rfl]
    refine ⟨halted, ?_, by rw [cycles]; unfold cycleBound; omega⟩
    rw [output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
