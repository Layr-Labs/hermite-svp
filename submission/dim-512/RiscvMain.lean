import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option maxRecDepth 100000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 512
def cycleBound : Nat := 5163
def spaceBound : Nat := 50509568
def gammaNumerator : Nat := 504608260972618997395690666018996343384813014
def gammaDenominator : Nat := 1

private theorem layout_widths {p : Nat} (hp : p ≤ 512) :
    inputLimbs p ≤ 3 ∧
      inputLimbs p < outputLimbs p gammaNumerator gammaDenominator ∧
      outputLimbs p gammaNumerator gammaDenominator ≤ 5 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have hc : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 149 := by decide
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 149 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  rw [iw, ow]
  omega

/-- The exact `(IL, OL)` bands of the `dim-512` layout, with the dimension bound of each band. -/
private theorem layout_band {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 512) :
    FirstColumnCopy.Band k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) := by
  have bits : riscvDimensionEntryBits p = (p + 4 - 1) / 4 + 16 := by
    change (p ⌈/⌉ 4) + 16 = _
    rw [Nat.ceilDiv_eq_add_pred_div]
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have hc : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 149 := by decide
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 149 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  unfold FirstColumnCopy.Band
  omega

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 512) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, _, ow⟩ := layout_widths hp
  have hk : k ≤ 512 := by omega
  have square : k * k ≤ 512 * 512 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 512 * 512 * 3 :=
    Nat.mul_le_mul square iw
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 512 * 5 :=
    Nat.mul_le_mul hk ow
  have ib : inputBytes p k ≤ 6291464 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 20480 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 1480 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (1480 + inputBytes p k +
        outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega


private theorem fixed_space_bound {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 512) :
    fixedSpaceBits p k image gammaNumerator gammaDenominator + 64 ≤ spaceBound := by
  obtain ⟨iw, _, ow⟩ := layout_widths hp
  have hk : k ≤ 512 := by omega
  have square : k * k ≤ 512 * 512 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 512 * 512 * 3 :=
    Nat.mul_le_mul square iw
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 512 * 5 :=
    Nat.mul_le_mul hk ow
  have ib : inputBytes p k ≤ 6291464 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 20480 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 1480 := by rfl
  simp only [fixedSpaceBits, size, WORD_BITS, spaceBound]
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
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run (W := cycleBound) basis hk hkp (by omega) spaceBound gammaNumerator
        gammaDenominator (layout_band hkp hpn) (by unfold cycleBound; omega)
        (by rw [← show image = FirstColumnCopy.image by rfl]
            exact fixed_space_bound hkp hpn) input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans (by unfold cycleBound; omega)⟩
    rw [output, show gammaNumerator = 504608260972618997395690666018996343384813014 by rfl, show gammaDenominator = 1 by rfl]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
