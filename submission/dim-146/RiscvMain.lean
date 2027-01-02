import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

-- The image is one thousand nine hundred and seventy-three words, so the `rfl` identification with the
-- generated artifact and the byte-size computation walk a list longer than the default limits.
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 146

def cycleBound : Nat := 727

def spaceBound : Nat := 1448224

def gammaNumerator : Nat := 7132571414584502613977

def gammaDenominator : Nat := 65536

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 146) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- At this cutoff there is no one-limb output slot at any precision: `ceil (a / b)` has 57 bits,
so `b(p) + 10 + 57 + 1 > 64` already at `p = 1`.  (At dimension 64 the corresponding constant had
35 bits and precisions `p ≤ 8` took a one-limb path; that case split is gone here.) -/
private theorem outputLimbs_two {p : Nat} (hp : 0 < p) (hp' : p ≤ 146) :
    outputLimbs p gammaNumerator gammaDenominator = 2 := by
  interval_cases p <;> decide

private theorem size : image.byteSize = 7892 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

private theorem base : Riscv.dataBase image = 2 ^ 64 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

/-- The claimed space budget is exactly the fixed cost of the tight dimension `(p, k) = (146, 146)`,
which is what makes the scratch region empty there and the `beq a6, x0` dispatch word sound. -/
private theorem tight :
    spaceBound = fixedSpaceBits 146 146 FirstColumnCopy.image 7132571414584502613977 65536 := by
  have hb : FirstColumnCopy.image.byteSize = 7892 := by rfl
  have i1 : inputLimbs 146 = 1 := by decide
  have o2 : outputLimbs 146 7132571414584502613977 65536 = 2 := by decide
  simp only [fixedSpaceBits, inputBytes, outputBytes, i1, o2, hb, WORD_BITS, spaceBound]

/-- Every covered layout fits the one space budget and leaves its scratch below the data region. -/
private theorem layout {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 146)
    (ow : outputLimbs p gammaNumerator gammaDenominator = 2) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw := inputLimbs_one (by omega) hp
  have hsq := Nat.mul_le_mul (show k ≤ 146 by omega) (show k ≤ 146 by omega)
  unfold DimensionLayoutValid
  simp only [dimensionRegions, fixedSpaceBits, inputBytes, outputBytes, riscvDimensionOutputBase,
    iw, ow, size, base, WORD_BITS, DIMENSION_INPUT_BASE, spaceBound, Riscv.MAX_PROGRAM_BYTES]
  refine ⟨by omega, by omega, by omega⟩

/-- One image and one budget cover every covered dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have iw := inputLimbs_one (by omega : 0 < p) hpn
  have ow := outputLimbs_two (by omega : 0 < p) hpn
  refine ⟨layout hk hkp hpn ow, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have hs : 172864 ≤ 8 * (k * k) + 16 * k +
      (spaceBound - fixedSpaceBits p k FirstColumnCopy.image gammaNumerator gammaDenominator) / 8 := by
    have squares : k * k ≤ 21316 :=
      Nat.mul_le_mul (show k ≤ 146 by omega) (show k ≤ 146 by omega)
    have hb : FirstColumnCopy.image.byteSize = 7892 := by rfl
    simp only [fixedSpaceBits, inputBytes, outputBytes, hb, ow, WORD_BITS, iw, spaceBound]
    omega
  have fuel : 727 ≤ cycleBound := by unfold cycleBound; omega
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run basis hk hkp hpn spaceBound tight fuel input ow hs
  rw [show image = FirstColumnCopy.image by rfl]
  refine ⟨halted, ?_, cycles.trans fuel⟩
  rw [show gammaNumerator = 7132571414584502613977 by rfl,
    show gammaDenominator = 65536 by rfl, output]
  exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
