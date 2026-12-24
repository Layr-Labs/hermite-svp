import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 516

def spaceBound : Nat := 272896

def gammaNumerator : Nat := 68719476736

def gammaDenominator : Nat := 1

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_two {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) :
    outputLimbs p gammaNumerator gammaDenominator = 2 := by
  interval_cases p <;> decide

/-- Every covered layout fits the one space budget and leaves its scratch below the data region. -/
private theorem layout {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw := inputLimbs_one (by omega) hp
  have ow := outputLimbs_two (by omega) hp
  have hsq := Nat.mul_le_mul (show k ≤ 64 by omega) (show k ≤ 64 by omega)
  have size : image.byteSize = 48 := by
    rw [show image = FirstColumnCopy.image by rfl]; rfl
  have base : Riscv.dataBase image = 2 ^ 64 := by
    rw [show image = FirstColumnCopy.image by rfl]; rfl
  unfold DimensionLayoutValid
  simp only [dimensionRegions, fixedSpaceBits, inputBytes, outputBytes, riscvDimensionOutputBase,
    iw, ow, size, base, WORD_BITS, DIMENSION_INPUT_BASE, spaceBound, Riscv.MAX_PROGRAM_BYTES]
  refine ⟨by omega, by omega, by omega⟩

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 8 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp hpn spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 68719476736 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
