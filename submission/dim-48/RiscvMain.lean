import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 48
def cycleBound : Nat := 389
def spaceBound : Nat := 156192
def gammaNumerator : Nat := 1859775386451476080509
def gammaDenominator : Nat := 1000000000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hk hkp
  constructor
  · have iw : inputLimbs p = 1 :=
      (by decide : ∀ q : Fin 49, 0 < q.val → inputLimbs q.val = 1) ⟨p, by omega⟩ hp0
    have ow : outputLimbs p gammaNumerator gammaDenominator ≤ 2 :=
      (by decide : ∀ q : Fin 49, 0 < q.val → outputLimbs q.val 1859775386451476080509 1000000000000 ≤ 2) ⟨p, by omega⟩ hp0
    have hbytes : image.byteSize = 52 := by decide
    have hdata : Riscv.dataBase image = Riscv.MEMORY_BYTES := by decide
    have hprog : image.byteSize < Riscv.MAX_PROGRAM_BYTES := by decide
    have hk_le : k ≤ 48 := by omega
    have hk2 : k * k ≤ 2304 := Nat.mul_le_mul hk_le hk_le
    have howk : 8 * k * outputLimbs p gammaNumerator gammaDenominator ≤ 768 := by
      rw [Nat.mul_assoc]
      have h1 := Nat.mul_le_mul hk_le ow
      omega
    unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
    rw [iw, hbytes, hdata]
    refine ⟨hprog, ?_, ?_⟩
    · unfold spaceBound WORD_BITS; omega
    · dsimp only; unfold spaceBound DIMENSION_INPUT_BASE WORD_BITS Riscv.MEMORY_BYTES; omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 8 * k + 5 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 1859775386451476080509 by rfl, show gammaDenominator = 1000000000000 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
