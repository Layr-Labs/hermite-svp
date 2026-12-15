import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 559
def cycleBound : Nat := 20690
def spaceBound : Nat := 60213920
def gammaNumerator : Nat := 2159659218885684462057873952587510700639584445771
def gammaDenominator : Nat := 1

private theorem layout_widths {p : Nat} (hp : p ≤ 559) :
    inputLimbs p ≤ 3 ∧
      inputLimbs p < outputLimbs p gammaNumerator gammaDenominator ∧
      outputLimbs p gammaNumerator gammaDenominator ≤ 6 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 161 + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 10 + 161 + 1) ⌈/⌉ 64 = _
    rfl
  rw [iw, ow]
  omega

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 559) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, _, ow⟩ := layout_widths hp
  have hk : k ≤ 559 := by omega
  have square : k * k ≤ 559 * 559 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 559 * 559 * 3 :=
    Nat.mul_le_mul square iw
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 559 * 6 :=
    Nat.mul_le_mul hk ow
  have ib : inputBytes p k ≤ 7499552 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 26832 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 92 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (92 + inputBytes p k +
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
    have rowBound : FirstColumnCopy.rowCost (inputLimbs p)
        (outputLimbs p gammaNumerator gammaDenominator) ≤ 37 := by
      unfold FirstColumnCopy.rowCost
      omega
    have steps := Nat.mul_le_mul rowBound (show k ≤ 559 by omega)
    have fuel : FirstColumnCopy.rowCost (inputLimbs p)
        (outputLimbs p gammaNumerator gammaDenominator) * k + 7 ≤ cycleBound := by
      unfold cycleBound
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp (by omega) spaceBound gammaNumerator gammaDenominator
        order (by omega) fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [output, show gammaNumerator = 2159659218885684462057873952587510700639584445771 by rfl, show gammaDenominator = 1 by rfl]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
