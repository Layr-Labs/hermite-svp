import DeterministicCertificate
import RiscvArtifact
import Submission.Riscv.ExactSVP

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 8

def cycleBound : Nat := 2550000000

def spaceBound : Nat := 56128

def gammaNumerator : Nat := 8839

def gammaDenominator : Nat := 6250

/-- One 768-instruction native RV64IM exact-integer `(5/6)`-LLL (with lower-triangular
Bareiss, incremental `O(k)` swap update, variable-limb `bi_udiv`, and in-place `μ̂`)
+ Cohn–Elkies sublattice-pruned flat 64-bit exact SVP image certifies every admitted
dimension and precision through cutoff 8 within `2.55 × 10^9` cycles, `56,128` bits of
total space, and Cohn–Elkies Hermite multiplier `8839 / 6250 = 1.41424`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, ?_, by decide, by decide, ?_⟩
  · change 0 < HermiteSVP.LLL.Code.image.code.length
    rw [HermiteSVP.LLL.RiscvCore.image_code_length]
    decide
  · intro p k hk hkp hpn
    unfold n at hpn
    constructor
    · unfold DimensionLayoutValid
      have hsz : image.byteSize = 3072 := HermiteSVP.LLL.RiscvCore.image_byteSize
      have hdata : Riscv.dataBase image = 2 ^ 64 := by
        simp [Riscv.dataBase, image, HermiteSVP.LLL.RiscvCore.image_data_length, Riscv.MEMORY_BYTES]
      have hhi : inputLimbs p = 1 := HermiteSVP.LLL.RiscvCore.inputLimbs_dim8 (Nat.lt_of_lt_of_le hk hkp) hpn
      have hho : outputLimbs p gammaNumerator gammaDenominator = 1 :=
        HermiteSVP.LLL.RiscvCore.outputLimbs_dim8 (Nat.lt_of_lt_of_le hk hkp) hpn
      have hk8 : k ≤ 8 := Nat.le_trans hkp hpn
      have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
      simp only [dimensionRegions, fixedSpaceBits, inputBytes, outputBytes, riscvDimensionOutputBase,
        hsz, hdata, hhi, hho, spaceBound, WORD_BITS, Riscv.MAX_PROGRAM_BYTES, DIMENSION_INPUT_BASE]
      omega
    · apply riscvDimensionSolvesWithin_of_deterministic
      intro basis input
      exact HermiteSVP.LLL.ExactSVP.exact_svp_run hk hkp hpn le_rfl basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
