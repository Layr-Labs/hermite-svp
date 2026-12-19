import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 348

def spaceBound : Nat := 275936

def gammaNumerator : Nat := 34359738360

def gammaDenominator : Nat := 1

/-- One input limb suffices at every admitted precision. -/
private theorem input_width {p : Nat} (hp : p ≤ 64) (hp1 : 1 ≤ p) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- With the dimension-normalized multiplier `2^35 - 8`, the output never needs
more than two limbs; small precisions need only one. -/
private theorem output_width_le {p : Nat} (hp : p ≤ 64) (hp1 : 1 ≤ p) :
    outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
  interval_cases p <;> decide

/-- The maximum allocation occurs at actual dimension 64 with two output limbs.
All unused bytes are reserved as scratch, which remains far below machine memory. -/
private theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hp1 : 1 ≤ p := by omega
  have iw := input_width hp hp1
  have owle := output_width_le hp hp1
  have square : k * k ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have size : image.byteSize = 428 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have ib : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have oble : outputBytes p k gammaNumerator gammaDenominator ≤ 16 * k := by
    unfold outputBytes
    have := Nat.mul_le_mul_left (8 * k) owle
    omega
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]
    decide
  · unfold fixedSpaceBits WORD_BITS
    rw [size, ib]
    unfold spaceBound
    omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, dataEnd]
    have hinput : inputBytes p k ≤ 8 * (1 + 64 * 64) := by rw [ib]; omega
    have houtput : outputBytes p k gammaNumerator gammaDenominator ≤ 16 * 64 :=
      oble.trans (by omega)
    have hdiv : (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8
        ≤ spaceBound := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    unfold DIMENSION_INPUT_BASE spaceBound at *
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
    have enough : 77 * (k / 15) + 7 * (k % 15) + 12 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run basis hk hkp hpn spaceBound enough input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans enough⟩
    rw [show gammaNumerator = 34359738360 by rfl,
      show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
