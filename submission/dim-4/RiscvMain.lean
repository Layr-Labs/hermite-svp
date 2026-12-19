import DeterministicCertificate
import RiscvArtifact
import Submission.Exec

set_option maxRecDepth 200000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 4
def cycleBound : Nat := 135
def spaceBound : Nat := 8544
def gammaNumerator : Nat := 11586
def gammaDenominator : Nat := 1

private theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hp1 : 1 ≤ p := by omega
  have hk4 : k ≤ 4 := by omega
  have hil : inputLimbs p = 1 := Cramer.inputLimbs_one hp1 hp
  have hol : outputLimbs p 11586 1 = 1 := Cramer.outputLimbs_one hp1 hp
  have hkk : k * k ≤ 16 := Nat.mul_le_mul hk4 hk4
  have ib : inputBytes p k ≤ 136 := by
    unfold inputBytes; rw [hil]; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 32 := by
    unfold outputBytes gammaNumerator gammaDenominator
    rw [hol]; omega
  have size : image.byteSize = 636 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (636 + inputBytes p k +
        outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Cramer.image by rfl,
        show cycleBound = 135 by rfl,
        show spaceBound = 8544 by rfl,
        show gammaNumerator = 11586 by rfl,
        show gammaDenominator = 1 by rfl]
    exact Cramer.run_all hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
