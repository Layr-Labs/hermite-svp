import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 452

def spaceBound : Nat := 272864

def gammaNumerator : Nat := 295147905175057858561

def gammaDenominator : Nat := 4294967296

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- `295147905175057858561 ⌈/⌉ 4294967296 = 2 ^ 36`, so the output slot reserves 37 magnitude bits and every
admitted precision through 64 needs exactly two limbs. -/
private theorem outputLimbs_two {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) :
    outputLimbs p gammaNumerator gammaDenominator = 2 := by
  interval_cases p <;> decide

private theorem size : image.byteSize = 44 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

private theorem base : Riscv.dataBase image = 2 ^ 64 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

/-- Every covered layout fits the one space budget and leaves its scratch below the data region.
At `p = k = 64` the budget is exactly the fixed cost, so no scratch byte is claimed. -/
private theorem layout {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64)
    (ow : outputLimbs p gammaNumerator gammaDenominator = 2) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw := inputLimbs_one (by omega) hp
  have hsq := Nat.mul_le_mul (show k ≤ 64 by omega) (show k ≤ 64 by omega)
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
  have fuel : 7 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
  have ow := outputLimbs_two (p := p) (by omega) hpn
  refine ⟨layout hk hkp hpn ow, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run_width basis hk hkp hpn spaceBound fuel input ow
  rw [show image = FirstColumnCopy.image by rfl]
  refine ⟨halted, ?_, cycles.le.trans fuel⟩
  rw [show gammaNumerator = 295147905175057858561 by rfl, show gammaDenominator = 4294967296 by rfl, output]
  exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
