import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 1024
def cycleBound : Nat := 60424
def spaceBound : Nat := 336136896
def gammaNumerator : Nat := 242833611528216133864932738352939863330300854881517440156476551217363035650651062240
def gammaDenominator : Nat := 1

private theorem layout_widths {p : Nat} (hp : p ≤ 1024) :
    inputLimbs p ≤ 5 ∧
      inputLimbs p < outputLimbs p gammaNumerator gammaDenominator ∧
      outputLimbs p gammaNumerator gammaDenominator ≤ 9 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have hc : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 277 := by decide
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 277 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  rw [iw, ow]
  omega

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, _, ow⟩ := layout_widths hp
  have hk : k ≤ 1024 := by omega
  have square : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 1024 * 1024 * 5 :=
    Nat.mul_le_mul square iw
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 1024 * 9 :=
    Nat.mul_le_mul hk ow
  have ib : inputBytes p k ≤ 41943048 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 73728 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 72 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (72 + inputBytes p k +
        outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  obtain ⟨iw, order, ow⟩ := layout_widths hpn
  constructor
  · exact layout_valid hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have rowBound : FirstColumnCopy18.rowCost (inputLimbs p)
        (outputLimbs p gammaNumerator gammaDenominator) ≤ 59 := by
      unfold FirstColumnCopy18.rowCost
      omega
    have steps := Nat.mul_le_mul rowBound (show k ≤ 1024 by omega)
    have fuel : FirstColumnCopy18.rowCost (inputLimbs p)
        (outputLimbs p gammaNumerator gammaDenominator) * k + 8 ≤ cycleBound := by
      unfold cycleBound
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy18.run basis hk hkp (by omega) spaceBound gammaNumerator gammaDenominator
        order (by omega) fuel input
    rw [show image = FirstColumnCopy18.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [output, show gammaNumerator = 242833611528216133864932738352939863330300854881517440156476551217363035650651062240 by rfl, show gammaDenominator = 1 by rfl]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
