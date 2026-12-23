import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1016

def cycleBound : Nat := 19312

def spaceBound : Nat := 330977760

def gammaNumerator : Nat := 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 428 := by decide
    have hmax : 428 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 5 * 1016 * 1016) + 80 * 1016 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 1016 * 1016 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases hb1 : p ≤ 188
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_1 p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 6 :=
        FirstColumnCopy.outLimbs_1 p (by omega) (by omega)
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · by_cases hb2 : p ≤ 444
      · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_2 p (by omega) (by omega)
        have how : outputLimbs p gammaNumerator gammaDenominator = 7 :=
          FirstColumnCopy.outLimbs_2 p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
      · by_cases hb3 : p ≤ 700
        · have hiw : inputLimbs p = 3 := FirstColumnCopy.inLimbs_3 p (by omega) (by omega)
          have how : outputLimbs p gammaNumerator gammaDenominator = 8 :=
            FirstColumnCopy.outLimbs_3 p (by omega) (by omega)
          unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
            inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
          rw [hiw, how, himg]
          dsimp only
          refine ⟨hmax, by omega, by omega⟩
        · by_cases hb4 : p ≤ 956
          · have hiw : inputLimbs p = 4 := FirstColumnCopy.inLimbs_4 p (by omega) (by omega)
            have how : outputLimbs p gammaNumerator gammaDenominator = 9 :=
              FirstColumnCopy.outLimbs_4 p (by omega) (by omega)
            unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
              inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
            rw [hiw, how, himg]
            dsimp only
            refine ⟨hmax, by omega, by omega⟩
          · have hiw : inputLimbs p = 5 := FirstColumnCopy.inLimbs_5 p (by omega) (by omega)
            have how : outputLimbs p gammaNumerator gammaDenominator = 10 :=
              FirstColumnCopy.outLimbs_5 p (by omega) (by omega)
            unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
              inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
            rw [hiw, how, himg]
            dsimp only
            refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 19 * p + 8 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
