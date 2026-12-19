import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 32

def cycleBound : Nat := 135

def spaceBound : Nat := 70400

def gammaNumerator : Nat := 94906260

def gammaDenominator : Nat := 1

/-- End-pointer 2x-unrolled RV64I image covering every admitted dimension 1..32. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have hp0 : 0 < p := by omega
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have ow : outputLimbs p gammaNumerator 1 = 1 := by interval_cases p <;> decide
    have hkk : k * k ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
    have himg : image.byteSize = 80 := by decide
    have hdata : image.data.length = 0 := by decide
    rw [show gammaDenominator = 1 by rfl]
    simp only [DimensionLayoutValid, dimensionRegions, fixedSpaceBits, riscvDimensionOutputBase,
      inputBytes, outputBytes, Riscv.dataBase, Riscv.MAX_PROGRAM_BYTES, Riscv.MEMORY_BYTES,
      DIMENSION_INPUT_BASE, WORD_BITS, spaceBound, iw, ow, himg, hdata]
    omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 135 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 94906260 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
