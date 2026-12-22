import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 83

def cycleBound : Nat := 585

def spaceBound : Nat := 454048

def gammaNumerator : Nat := 1252128456784539525770653

def gammaDenominator : Nat := 1000000000000

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have hiw : inputLimbs p = 1 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    have how : outputLimbs p gammaNumerator gammaDenominator = 2 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    have himg : image.byteSize = 44 := by decide
    have hmax : 44 < Riscv.MAX_PROGRAM_BYTES := by decide
    have hdb : 0x200000 + 8 * (1 + 83 * 83) + 16 * 83 + spaceBound / 8 ≤ Riscv.dataBase image := by decide
    have hkk : k * k ≤ 83 * 83 := Nat.mul_le_mul (by omega) (by omega)
    unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
      inputBytes outputBytes DIMENSION_INPUT_BASE WORD_BITS spaceBound
    rw [hiw, how, himg]
    unfold spaceBound at hdb
    dsimp only
    refine ⟨hmax, by omega, by omega⟩
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 7 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp (by omega) spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 1252128456784539525770653 by rfl, show gammaDenominator = 1000000000000 by rfl, output]
    exact firstColumn_short hk hkp (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
