import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 515

def cycleBound : Nat := 6188

def spaceBound : Nat := 51092736

def gammaNumerator : Nat := 11692013098647223345629478661730264157247460343808

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 320 := by decide
    have hmax : 320 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 3 * 515 * 515) + 40 * 515 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 515 * 515 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases hb0 : p ≤ 4
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_c0 p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 3 :=
        FirstColumnCopy.outLimbs_c0 p (by omega) (by omega)
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · by_cases hb1 : p ≤ 188
      · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_c1 p (by omega) (by omega)
        have how : outputLimbs p gammaNumerator gammaDenominator = 4 :=
          FirstColumnCopy.outLimbs_c1 p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
      · by_cases hb2 : p ≤ 260
        · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_c2 p (by omega) (by omega)
          have how : outputLimbs p gammaNumerator gammaDenominator = 4 :=
            FirstColumnCopy.outLimbs_c2 p (by omega) (by omega)
          unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
            inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
          rw [hiw, how, himg]
          dsimp only
          refine ⟨hmax, by omega, by omega⟩
        · by_cases hb3 : p ≤ 444
          · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_c3 p (by omega) (by omega)
            have how : outputLimbs p gammaNumerator gammaDenominator = 5 :=
              FirstColumnCopy.outLimbs_c3 p (by omega) (by omega)
            unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
              inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
            rw [hiw, how, himg]
            dsimp only
            refine ⟨hmax, by omega, by omega⟩
          · have hiw : inputLimbs p = 3 := FirstColumnCopy.inLimbs_c4 p (by omega) (by omega)
            have how : outputLimbs p gammaNumerator gammaDenominator = 5 :=
              FirstColumnCopy.outLimbs_c4 p (by omega) (by omega)
            unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
              inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
            rw [hiw, how, himg]
            dsimp only
            refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 12 * p + 8 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 11692013098647223345629478661730264157247460343808 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
