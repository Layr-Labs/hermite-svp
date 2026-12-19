import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 644

def spaceBound : Nat := 272960

def gammaNumerator : Nat := 34359738360

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding through 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    have hbytes : image.byteSize = 56 := by decide
    have hdb : Riscv.dataBase image = 2 ^ 64 := by decide
    have iw : inputLimbs p = 1 := by
      simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
        BASIS_ROUNDING_BITS, SIGN_BIT_COUNT, WORD_BITS, Nat.ceilDiv_eq_add_pred_div]
      omega
    have ow : outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
      simp only [outputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR,
        BASIS_ROUNDING_BITS, OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT, WORD_BITS,
        gammaNumerator, gammaDenominator, Nat.ceilDiv_eq_add_pred_div]
      have hbl : Nat.log2 ((34359738360 + 1 - 1) / 1) = 34 := by decide
      rw [hbl]
      omega
    have hk2 : k * k ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have hkow : 8 * k * outputLimbs p gammaNumerator gammaDenominator ≤ 8 * 64 * 2 := by
      have := Nat.mul_le_mul (by omega : k ≤ 64) ow
      nlinarith
    simp only [inputBytes, outputBytes, fixedSpaceBits,
      dimensionRegions, riscvDimensionOutputBase,
      Riscv.MAX_PROGRAM_BYTES, DIMENSION_INPUT_BASE, WORD_BITS,
      spaceBound, hbytes, hdb, iw]
    omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 10 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 34359738360 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
