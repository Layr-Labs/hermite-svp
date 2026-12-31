import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

-- The image is three thousand two hundred and nineteen words, so the `rfl` identification with
-- the generated artifact and the byte-size computation walk a list longer than the default limits.
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 268

def spaceBound : Nat := 375520

def gammaNumerator : Nat := 2251799813152769

def gammaDenominator : Nat := 65536

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- Output slots are one limb through precision 8 and two limbs above it. -/
private theorem outputLimbs_cases {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) :
    (p ≤ 8 ∧ outputLimbs p gammaNumerator gammaDenominator = 1) ∨
    (8 < p ∧ outputLimbs p gammaNumerator gammaDenominator = 2) := by
  interval_cases p <;> first | (left; exact ⟨by decide, by decide⟩) | (right; exact ⟨by decide, by decide⟩)

private theorem size : image.byteSize = 12876 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

private theorem base : Riscv.dataBase image = 2 ^ 64 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

/-- The claimed space budget is exactly the fixed cost of the tight dimension `(p, k) = (64, 64)`,
which is what makes the scratch region empty there and the `beq a6, x0` dispatch word sound. -/
private theorem tight :
    spaceBound = fixedSpaceBits 64 64 FirstColumnCopy.image 2251799813152769 65536 := by
  have hb : FirstColumnCopy.image.byteSize = 12876 := by rfl
  have i1 : inputLimbs 64 = 1 := by decide
  have o2 : outputLimbs 64 2251799813152769 65536 = 2 := by decide
  simp only [fixedSpaceBits, inputBytes, outputBytes, i1, o2, hb, WORD_BITS, spaceBound]

/-- Every covered layout fits the one space budget and leaves its scratch below the data region. -/
private theorem layout {p k L : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64)
    (ow : outputLimbs p gammaNumerator gammaDenominator = L) (hL : L = 1 ∨ L = 2) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw := inputLimbs_one (by omega) hp
  have hsq := Nat.mul_le_mul (show k ≤ 64 by omega) (show k ≤ 64 by omega)
  have hkL : k * L ≤ k * 2 := Nat.mul_le_mul_left k (by omega)
  have h8 : 8 * k * L = 8 * (k * L) := by ring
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
  rcases outputLimbs_cases (p := p) (by omega) hpn with ⟨small, ow⟩ | ⟨large, ow⟩
  · have hk8 : k ≤ 8 := by omega
    have fuel : 5 * k + 9 ≤ cycleBound := by unfold cycleBound; omega
    refine ⟨layout hk hkp hpn ow (Or.inl rfl), ?_⟩
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run_one basis hk hkp hpn (by omega) spaceBound tight fuel input ow
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 2251799813152769 by rfl, show gammaDenominator = 65536 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input
  · have fuel : 268 ≤ cycleBound := by unfold cycleBound; omega
    refine ⟨layout hk hkp hpn ow (Or.inr rfl), ?_⟩
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have scratch : k < 64 → 33792 ≤ 8 * (k * k) + 16 * k +
        (spaceBound - fixedSpaceBits p k FirstColumnCopy.image gammaNumerator gammaDenominator) / 8 := by
      intro rest
      have squares : k * k ≤ 3969 :=
        Nat.mul_le_mul (show k ≤ 63 by omega) (show k ≤ 63 by omega)
      have hb : FirstColumnCopy.image.byteSize = 12876 := by rfl
      simp only [fixedSpaceBits, inputBytes, outputBytes, hb, ow, WORD_BITS, iw, spaceBound]
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run_two basis hk hkp hpn spaceBound tight fuel input ow scratch
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 2251799813152769 by rfl, show gammaDenominator = 65536 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
