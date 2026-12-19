import DeterministicCertificate
import RiscvArtifact
import Submission.Dispatch28
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 12

def cycleBound : Nat := 28

def spaceBound : Nat := 18144

def gammaNumerator : Nat := 1816184

def gammaDenominator : Nat := 1

private theorem image_code_len : image.code.length = 187 := by
  simp only [image, RiscvArtifact.image, List.length_map,
    RiscvArtifact.code_join_2_0, RiscvArtifact.code_join_1_0,
    RiscvArtifact.code_join_0_0, RiscvArtifact.code_join_0_1, RiscvArtifact.code_join_0_2,
    List.length_append]
  rfl
private theorem image_data_len : image.data.length = 0 := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, ?_, by decide, by decide, ?_⟩
  · rw [image_code_len]; decide
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · have iw : inputLimbs p = 1 := Dim12.inputLimbs_eq_one hpn
    have ow : outputLimbs p gammaNumerator gammaDenominator = 1 := Dim12.outputLimbs_eq_one hpn
    have hbyte : image.byteSize = 748 := by
      unfold Riscv.Image.byteSize
      rw [image_code_len, image_data_len]
    have hdata : Riscv.dataBase image = 2 ^ 64 := by
      unfold Riscv.dataBase Riscv.MEMORY_BYTES
      rw [image_data_len]
      decide
    have hk12 : k ≤ 12 := by omega
    have hkk : k * k ≤ 144 := Nat.mul_le_mul hk12 hk12
    unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
      inputBytes outputBytes Riscv.MAX_PROGRAM_BYTES DIMENSION_INPUT_BASE WORD_BITS
      spaceBound
    rw [iw, ow, hbyte, hdata]
    dsimp only
    omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ :=
      Dim12.run basis hk hkp hpn spaceBound (by decide : 28 ≤ cycleBound) input
    rw [show image = RiscvArtifact.image by rfl,
        show gammaNumerator = Dim12.GAMMA_NUM by rfl,
        show gammaDenominator = Dim12.GAMMA_DEN by rfl]
    refine ⟨halted, ?_, cycles⟩
    rw [output]
    exact Dim12.firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
