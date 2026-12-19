import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 346

def spaceBound : Nat := 275520

def gammaNumerator : Nat := 68719476736

def gammaDenominator : Nat := 1

/-- One input limb and two output limbs suffice at every admitted precision. -/
private theorem layout_widths {p : Nat} (hp : p ≤ 64) (hp1 : 1 ≤ p) :
    inputLimbs p = 1 ∧ outputLimbs p gammaNumerator gammaDenominator = 2 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  constructor
  · change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = 1
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  · change (riscvDimensionEntryBits p + 10 + 37 + 1) ⌈/⌉ 64 = 2
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega

/-- The maximum allocation occurs at actual dimension 64. All unused bytes
are reserved as scratch, which remains far below the top of machine memory. -/
private theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, ow⟩ := layout_widths hp (by omega)
  have square : k * k ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 376 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 16 * k := by
    simp [outputBytes, ow]
    omega
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (376 + 8 * (1 + k * k) + 16 * k) := by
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
actual dimension, and input precision through cutoff 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 77 * (k / 15) + 7 * (k % 15) + 10 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 68719476736 by rfl,
      show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
