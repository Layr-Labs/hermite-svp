import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 160
def cycleBound : Nat := 1124
def spaceBound : Nat := 1661408
def gammaNumerator : Nat := 1822928958972973689
def gammaDenominator : Nat := 2

private theorem layout_valid {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 160) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := Starter.inputWidth hp
  have ow : outputLimbs p gammaNumerator gammaDenominator = 2 := Starter.outputWidth (by omega) hp
  have square : k * k ≤ 160 * 160 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 44 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 16 * k := by simp [outputBytes, ow]; omega
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (44 + 8 * (1 + k * k) + 16 * k) := by
    simp only [fixedSpaceBits, size, ib, ob, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, ib, ob, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 7 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 1822928958972973689 by rfl, show gammaDenominator = 2 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
