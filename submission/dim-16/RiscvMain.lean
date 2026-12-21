import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := FastCopy16.image

def n : Nat := 16

def cycleBound : Nat := 56

def spaceBound : Nat := 21376

def gammaNumerator : Nat := 4194300

def gammaDenominator : Nat := 1

private theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 16) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := FastCopy16.inputLimbs_eq_one hpn
  have ow : outputLimbs p 4194300 1 = 1 := FastCopy16.outputLimbs_eq_one hpn
  have hbytes : image.byteSize = 224 := FastCopy16.image_byteSize
  have hdata : Riscv.dataBase image = 2 ^ 64 := FastCopy16.image_dataBase
  have hk16 : k ≤ 16 := by omega
  have hsq : k * k ≤ 256 := Nat.mul_le_mul hk16 hk16
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
    inputBytes outputBytes Riscv.MAX_PROGRAM_BYTES DIMENSION_INPUT_BASE WORD_BITS
    spaceBound gammaNumerator gammaDenominator
  rw [hbytes, hdata, iw, ow]
  dsimp only
  omega

/-- One fixed 56-instruction branchless 16-stage Duff's-device RV64IM image certifies W = 56 cycles,
S = 21376 bits, and γ = 4194300 / 1 across every admitted dimension and precision 1 ≤ k ≤ p ≤ 16. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image.code.length = 56 from FastCopy16.image_code_length]; decide,
    by unfold cycleBound MAX_CYCLES; decide,
    by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ := FastCopy16.run basis hk hkp hpn (le_refl 56) input
    unfold image cycleBound spaceBound gammaNumerator gammaDenominator
    refine ⟨halted, ?_, cycles⟩
    rw [output]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate

end HermiteSVP.RiscvChallenge
