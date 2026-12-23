import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 285

def cycleBound : Nat := 2571

def spaceBound : Nat := 10454976

def gammaNumerator : Nat := 5224708300151659690693646531704663224800

def gammaDenominator : Nat := 1000000000000

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 160 := by decide
    have hmax : 160 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 2 * 285 * 285) + 24 * 285 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 285 * 285 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases hPA : p ≤ 32
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_one p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 2 :=
        FirstColumnCopy.outLimbs_two p (by omega) hPA
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · have how : outputLimbs p gammaNumerator gammaDenominator = 3 :=
        FirstColumnCopy.outLimbs_three p (by omega) (by omega)
      by_cases h188 : p ≤ 188
      · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_one p (by omega) h188
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
      · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_two p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 9 * p + 6 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 5224708300151659690693646531704663224800 by rfl, show gammaDenominator = 1000000000000 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
