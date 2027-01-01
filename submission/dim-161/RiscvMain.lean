import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

-- The image is two thousand six hundred and fifty-five words, so the `rfl` identification with the
-- generated artifact and the byte-size computation walk a list longer than the default limits.
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 161

def cycleBound : Nat := 961

def spaceBound : Nat := 1776992

def gammaNumerator : Nat := 1267650600228229401496703205376

def gammaDenominator : Nat := 1

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 161) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- At this cutoff the output slot is THREE limbs at every precision.  `riscvDimensionEntryBits
161 = 57`, and the eligible family `[M·1 | e₂ … e₁₆₁]` with `M = 2 ^ 57 - 1` has `det = M` and
first column of length `sqrt(161) * M`, so any provable ratio satisfies
`ceil(a/b) ≥ sqrt(161) * M ^ (160/161) > 2 ^ 60`; then `b(p) + 10 + (log2 (ceil (a/b)) + 1) + 1
> 128` and two limbs are impossible.  The submitted `2 ^ 100` is the smallest power of two that
gives the SAME three limbs at every `p ≤ 161`, which is what keeps one copy engine. -/
private theorem outputLimbs_three {p : Nat} (hp : 0 < p) (hp' : p ≤ 161) :
    outputLimbs p gammaNumerator gammaDenominator = 3 := by
  interval_cases p <;> decide

private theorem size : image.byteSize = 10620 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

private theorem base : Riscv.dataBase image = 2 ^ 64 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

/-- The claimed space budget is exactly the fixed cost of the tight dimension `(p, k) = (161, 161)`,
which is what makes the scratch region empty there and the `beq a6, x0` dispatch word sound. -/
private theorem tight :
    spaceBound
      = fixedSpaceBits 161 161 FirstColumnCopy.image 1267650600228229401496703205376 1 := by
  have hb : FirstColumnCopy.image.byteSize = 10620 := by rfl
  have i1 : inputLimbs 161 = 1 := by decide
  have o3 : outputLimbs 161 1267650600228229401496703205376 1 = 3 := by decide
  simp only [fixedSpaceBits, inputBytes, outputBytes, i1, o3, hb, WORD_BITS, spaceBound]

/-- Every covered layout fits the one space budget and leaves its scratch below the data region. -/
private theorem layout {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161)
    (ow : outputLimbs p gammaNumerator gammaDenominator = 3) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw := inputLimbs_one (by omega) hp
  have hsq := Nat.mul_le_mul (show k ≤ 161 by omega) (show k ≤ 161 by omega)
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
  have ow := outputLimbs_three (by omega : 0 < p) hpn
  refine ⟨layout hk hkp hpn ow, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have hs : 211232 ≤ 8 * (k * k) + 24 * k +
      (spaceBound - fixedSpaceBits p k FirstColumnCopy.image gammaNumerator gammaDenominator)
        / 8 := by
    have squares : k * k ≤ 25921 :=
      Nat.mul_le_mul (show k ≤ 161 by omega) (show k ≤ 161 by omega)
    have hb : FirstColumnCopy.image.byteSize = 10620 := by rfl
    simp only [fixedSpaceBits, inputBytes, outputBytes, hb, ow, WORD_BITS, iw, spaceBound]
    omega
  have fuel : 961 ≤ cycleBound := by unfold cycleBound; omega
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run basis hk hkp hpn spaceBound tight fuel input ow hs
  rw [show image = FirstColumnCopy.image by rfl]
  refine ⟨halted, ?_, cycles.trans fuel⟩
  rw [show gammaNumerator = 1267650600228229401496703205376 by rfl,
    show gammaDenominator = 1 by rfl, output]
  exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
