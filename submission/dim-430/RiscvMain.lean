import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 430

def cycleBound : Nat := 4736

def spaceBound : Nat := 23807936

def gammaNumerator : Nat := 3064991081731777716716694054300618367237478244367204352

def gammaDenominator : Nat := 1

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have himg : image.byteSize = 120 := by decide
    have hmax : 120 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 2 * 430 * 430) + 40 * 430 + spaceBound / 8
        ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 430 * 430 := Nat.mul_le_mul (by omega) (by omega)
    unfold spaceBound at hdb
    by_cases h188 : p ≤ 188
    · have hiw : inputLimbs p = 1 := FirstColumnCopy.inLimbs_one p (by omega) h188
      have how : outputLimbs p gammaNumerator gammaDenominator = 4 :=
        FirstColumnCopy.outLimbs_four p (by omega) h188
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
    · have hiw : inputLimbs p = 2 := FirstColumnCopy.inLimbs_two p (by omega) (by omega)
      have how : outputLimbs p gammaNumerator gammaDenominator = 5 :=
        FirstColumnCopy.outLimbs_five p (by omega) (by omega)
      unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
        inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
      rw [hiw, how, himg]
      dsimp only
      refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 11 * k + 6 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound
      fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans fuel⟩
    rw [show gammaNumerator = 3064991081731777716716694054300618367237478244367204352 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
