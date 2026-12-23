import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option maxHeartbeats 4000000
set_option maxRecDepth 400000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 18440

def spaceBound : Nat := 336141696

def gammaNumerator : Nat := 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 672 := by decide
    have hmax : 672 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 5 * 1024 * 1024) + 72 * 1024 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 1024 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases hb0 : p ≤ 188
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_c0 p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 6 :=
        FirstColumnCopy.outLimbs_c0 p (by omega) (by omega)
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · by_cases hb1 : p ≤ 256
      · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_c1 p (by omega) (by omega)
        have how : outputLimbs p gammaNumerator gammaDenominator = 6 :=
          FirstColumnCopy.outLimbs_c1 p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
      · by_cases hb2 : p ≤ 444
        · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_c2 p (by omega) (by omega)
          have how : outputLimbs p gammaNumerator gammaDenominator = 7 :=
            FirstColumnCopy.outLimbs_c2 p (by omega) (by omega)
          unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
            inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
          rw [hiw, how, himg]
          dsimp only
          refine ⟨hmax, by omega, by omega⟩
        · by_cases hb3 : p ≤ 512
          · have hiw : inputLimbs p = 3 := FirstColumnCopy.inLimbs_c3 p (by omega) (by omega)
            have how : outputLimbs p gammaNumerator gammaDenominator = 7 :=
              FirstColumnCopy.outLimbs_c3 p (by omega) (by omega)
            unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
              inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
            rw [hiw, how, himg]
            dsimp only
            refine ⟨hmax, by omega, by omega⟩
          · by_cases hb4 : p ≤ 700
            · have hiw : inputLimbs p = 3 := FirstColumnCopy.inLimbs_c4 p (by omega) (by omega)
              have how : outputLimbs p gammaNumerator gammaDenominator = 8 :=
                FirstColumnCopy.outLimbs_c4 p (by omega) (by omega)
              unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
                inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
              rw [hiw, how, himg]
              dsimp only
              refine ⟨hmax, by omega, by omega⟩
            · by_cases hb5 : p ≤ 768
              · have hiw : inputLimbs p = 4 := FirstColumnCopy.inLimbs_c5 p (by omega) (by omega)
                have how : outputLimbs p gammaNumerator gammaDenominator = 8 :=
                  FirstColumnCopy.outLimbs_c5 p (by omega) (by omega)
                unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
                  inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
                rw [hiw, how, himg]
                dsimp only
                refine ⟨hmax, by omega, by omega⟩
              · by_cases hb6 : p ≤ 956
                · have hiw : inputLimbs p = 4 := FirstColumnCopy.inLimbs_c6 p (by omega) (by omega)
                  have how : outputLimbs p gammaNumerator gammaDenominator = 9 :=
                    FirstColumnCopy.outLimbs_c6 p (by omega) (by omega)
                  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
                    inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
                  rw [hiw, how, himg]
                  dsimp only
                  refine ⟨hmax, by omega, by omega⟩
                · have hiw : inputLimbs p = 5 := FirstColumnCopy.inLimbs_c7 p (by omega) (by omega)
                  have how : outputLimbs p gammaNumerator gammaDenominator = 9 :=
                    FirstColumnCopy.outLimbs_c7 p (by omega) (by omega)
                  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
                    inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
                  rw [hiw, how, himg]
                  dsimp only
                  refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 18 * p + 8 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
