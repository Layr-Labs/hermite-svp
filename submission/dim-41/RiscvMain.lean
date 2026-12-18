import DeterministicCertificate
import RiscvArtifact
import PrefixCertificate
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 41

def cycleBound : Nat := 356

def spaceBound : Nat := 132096

def gammaNumerator : Nat := 145776023991

def gammaDenominator : Nat := 1

/-- One input limb and two output limbs suffice at every admitted precision. -/
private theorem layout_widths {p : Nat} (hp : p ≤ 44) :
    inputLimbs p = 1 ∧ outputLimbs p gammaNumerator gammaDenominator = 2 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  constructor
  · change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = 1
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  · change (riscvDimensionEntryBits p + 10 + 38 + 1) ⌈/⌉ 64 = 2
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega

/-- The maximum allocation occurs at actual dimension 44. All unused bytes
are reserved as scratch, which remains far below the top of machine memory. -/
private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 44) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, ow⟩ := layout_widths hp
  have square : k * k ≤ 44 * 44 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 48 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have ob : outputBytes p k gammaNumerator gammaDenominator = 16 * k := by
    simp [outputBytes, ow]
    omega
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (48 + 8 * (1 + k * k) + 16 * k) := by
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
actual dimension, and input precision through cutoff 44. -/
private theorem certificate44 : RiscvPrefixCertificate 44 image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 8 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 145776023991 by rfl,
      show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input


/-- Restrict the cutoff-44 prefix certificate to cutoff 41 with the same image and budgets. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  certificate44.of_le (by unfold SupportedDimension n; decide) (by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
