import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

-- The image is three hundred and forty-six words, so the `rfl` identifications with the generated
-- artifact and the byte-size computation walk a list that is longer than the default limits.
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 321

def spaceBound : Nat := 283584

def gammaNumerator : Nat := 2251799813152769

def gammaDenominator : Nat := 65536

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- Output slots are one limb through precision 8 and two limbs above it. -/
private theorem outputLimbs_cases {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) :
    (p ≤ 8 ∧ outputLimbs p gammaNumerator gammaDenominator = 1) ∨
    (8 < p ∧ outputLimbs p gammaNumerator gammaDenominator = 2) := by
  interval_cases p <;> first | (left; exact ⟨by decide, by decide⟩) | (right; exact ⟨by decide, by decide⟩)

private theorem size : image.byteSize = 1384 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

private theorem base : Riscv.dataBase image = 2 ^ 64 := by
  rw [show image = FirstColumnCopy.image by rfl]; rfl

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
    have fuel : 5 * k + 7 ≤ cycleBound := by unfold cycleBound; omega
    refine ⟨layout hk hkp hpn ow (Or.inl rfl), ?_⟩
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have room :
        0 < (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 ∧
          (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 < 2 ^ 64 := by
      have squares : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
      have pow : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      simp only [fixedSpaceBits, inputBytes, outputBytes, size, ow, WORD_BITS, iw, spaceBound, pow]
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run_one basis hk hkp hpn spaceBound fuel input ow room
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 2251799813152769 by rfl, show gammaDenominator = 65536 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input
  · have fuel : 321 ≤ cycleBound := by unfold cycleBound; omega
    refine ⟨layout hk hkp hpn ow (Or.inr rfl), ?_⟩
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have scratch : k < 64 → 33792 ≤ 8 * (k * k) + 16 * k +
        (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 := by
      intro rest
      have squares : k * k ≤ 3969 :=
        Nat.mul_le_mul (show k ≤ 63 by omega) (show k ≤ 63 by omega)
      simp only [fixedSpaceBits, inputBytes, outputBytes, size, ow, WORD_BITS, iw, spaceBound]
      omega
    have zero : k = 64 →
        (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 = 0 := by
      intro h64
      subst h64
      simp only [fixedSpaceBits, inputBytes, outputBytes, size, ow, WORD_BITS, iw, spaceBound]
    have room : k < 64 →
        0 < (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 ∧
          (spaceBound - fixedSpaceBits p k image gammaNumerator gammaDenominator) / 8 < 2 ^ 64 := by
      intro rest
      have squares : k * k ≤ 3969 :=
        Nat.mul_le_mul (show k ≤ 63 by omega) (show k ≤ 63 by omega)
      have pow : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      simp only [fixedSpaceBits, inputBytes, outputBytes, size, ow, WORD_BITS, iw, spaceBound, pow]
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run_two basis hk hkp hpn spaceBound fuel input ow scratch zero room
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 2251799813152769 by rfl, show gammaDenominator = 65536 by rfl, output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
