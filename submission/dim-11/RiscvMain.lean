import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 11
def cycleBound : Nat := 59
def spaceBound : Nat := 10912
def gammaNumerator : Nat := 8475310609082923
def gammaDenominator : Nat := 4874053220

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ n)
    (ow : outputLimbs p gammaNumerator gammaDenominator = 1) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := Starter.inputWidth (hp.trans (by decide))
  have square : k * k ≤ n * n := Nat.mul_le_mul (hkp.trans hp) (hkp.trans hp)
  have size : image.byteSize = 36 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 8 * k := by simp [outputBytes, ow]
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (36 + 8 * (1 + k * k) + 8 * k) := by
    simp only [fixedSpaceBits, size, ib, ob, WORD_BITS]
  unfold n at hp square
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
  have precision : p ≤ 12 := hpn.trans (by decide)
  have width : outputLimbs p gammaNumerator gammaDenominator = 1 :=
    Starter.outputWidth precision (by decide)
  refine ⟨layout_valid hkp hpn width, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have fuel : 5 * k + 4 ≤ cycleBound := by unfold cycleBound; unfold n at hpn; omega
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run basis hk hkp precision spaceBound fuel input width
  rw [show image = FirstColumnCopy.image by rfl]
  refine ⟨halted, ?_, cycles.le.trans fuel⟩
  rw [output]
  exact firstColumn_short (m := 524287) hk hkp hpn basis input
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
