import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 415

def cycleBound : Nat := 4156

def spaceBound : Nat := 22154592

def gammaNumerator : Nat := 27078432965794558636518151621582316309

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding.  The
`(inputLimbs, outputLimbs)` table has 3 cases and is dispatched on `x13`
(input limbs) and then `x14` (output limbs); `gamma` is the minimal integer
`ceil(sqrt n * (2^120 - 1))`, so no smaller `gamma` is legal and `outputLimbs n`
is at its floor. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 172 := by decide
    have hmax : 172 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 2 * 415 * 415) + 32 * 415 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 415 * 415 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases hb0 : p ≤ 160
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_c0 p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 3 :=
        FirstColumnCopy.outLimbs_c0 p (by omega) (by omega)
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · 
      by_cases hb1 : p ≤ 188
      · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_c1 p (by omega) (by omega)
        have how : outputLimbs p gammaNumerator gammaDenominator = 4 :=
          FirstColumnCopy.outLimbs_c1 p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
      · 
        have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_c2 p (by omega) (by omega)
        have how : outputLimbs p gammaNumerator gammaDenominator = 4 :=
          FirstColumnCopy.outLimbs_c2 p (by omega) (by omega)
        unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
          inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
        rw [hiw, how, himg]
        dsimp only
        refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 10 * p + 6 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 27078432965794558636518151621582316309 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
