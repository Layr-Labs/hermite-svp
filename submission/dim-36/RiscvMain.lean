import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 36

def cycleBound : Nat := 220

def spaceBound : Nat := 87744

def gammaNumerator : Nat := 201326586

def gammaDenominator : Nat := 1

/-- One input limb and one output limb suffice at every admitted precision. -/
private theorem layout_widths {p : Nat} (hp : p ≤ 36) :
    inputLimbs p = 1 ∧ outputLimbs p gammaNumerator gammaDenominator = 1 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  constructor
  · change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = 1
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  · change (riscvDimensionEntryBits p + 10 + 28 + 1) ⌈/⌉ 64 = 1
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega

/-- The maximum allocation occurs at actual dimension 36. All unused bytes
are reserved as scratch, which remains far below the top of machine memory. -/
private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 36) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, ow⟩ := layout_widths hp
  have square : k * k ≤ 36 * 36 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 40 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 8 * k := by
    simp [outputBytes, ow]
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (40 + 8 * (1 + k * k) + 8 * k) := by
    simp only [fixedSpaceBits, size, ib, ob, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]
    decide
  · rw [fixed]
    unfold spaceBound
    omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, ib, ob, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

/-- The same deterministic image and budgets cover every admitted basis,
actual dimension, and input precision through cutoff 36. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 6 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 201326586 by rfl,
      show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
