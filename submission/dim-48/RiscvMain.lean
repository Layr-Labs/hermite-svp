import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 48
def cycleBound : Nat := 436
def spaceBound : Nat := 156192
def gammaNumerator : Nat := 99094411916294
def gammaDenominator : Nat := 53283

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 48) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := Starter.inputWidth hp
  have ow := Starter.outputWidth_cases hp
  have square : k * k ≤ 48 * 48 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 52 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 16 * k := by
    rcases ow with h1 | h2
    · simp [outputBytes, gammaNumerator, gammaDenominator, h1]; omega
    · simp [outputBytes, gammaNumerator, gammaDenominator, h2]; omega
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (52 + 8 * (1 + k * k) + outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, ib, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, ib, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 9 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 99094411916294 by rfl, show gammaDenominator = 53283 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
