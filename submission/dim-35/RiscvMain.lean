import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn
import PrefixCertificate

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 35
def cycleBound : Nat := 184
def spaceBound : Nat := 87712
def gammaNumerator : Nat := 201326586
def gammaDenominator : Nat := 1

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 36) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := Starter.inputWidth hp
  have ow : outputLimbs p gammaNumerator gammaDenominator = 1 := Starter.outputWidth hp
  have square : k * k ≤ 36 * 36 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 36 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 8 * k := by simp [outputBytes, ow]
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (36 + 8 * (1 + k * k) + 8 * k) := by
    simp only [fixedSpaceBits, size, ib, ob, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, ib, ob, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

private theorem certificate36 : RiscvPrefixCertificate 36 image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 5 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 201326586 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

/-- Restrict the cutoff-36 prefix certificate to cutoff 35 with the same image and budgets. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  certificate36.of_le (by unfold SupportedDimension n; decide) (by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
