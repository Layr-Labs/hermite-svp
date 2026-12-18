import DeterministicCertificate
import PrefixCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

open HermiteSVP

/-- The submitted RV64IM image. -/
def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256
def cycleBound : Nat := 2571
def spaceBound : Nat := 8440800
def gammaNumerator : Nat := 19342813113834066795298816
def gammaDenominator : Nat := 1

/-- One sign-extending first-column copy certifies Hermite-SVP for every dimension and
precision up to the cutoff 256, within `2571` cycles, `8440800` bits and `γ = 2^84`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold n SupportedDimension; decide, by decide, ⟨by decide, ?_⟩,
    ⟨by decide, by decide⟩, ?_⟩
  · show cycleBound ≤ MAX_CYCLES
    unfold cycleBound MAX_CYCLES; norm_num
  · intro p k hk hkp hpn
    unfold n at hpn
    rw [show gammaNumerator = gammaNum from rfl, show gammaDenominator = gammaDen from rfl]
    have hp1 : 1 ≤ p := le_trans hk hkp
    have hk256 : k ≤ 256 := le_trans hkp hpn
    have hIL : inputLimbs p ≤ 2 := (limbBounds hp1 hpn).2.1
    have hOL : outputLimbs p gammaNum gammaDen ≤ 3 := (limbBounds hp1 hpn).2.2.2
    have hib : k * k * inputLimbs p ≤ 256 * 256 * 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hk256 hk256) hIL
    have hob : k * outputLimbs p gammaNum gammaDen ≤ 256 * 3 := Nat.mul_le_mul hk256 hOL
    have hibBytes : inputBytes p k ≤ 1048584 := by
      unfold inputBytes; omega
    have hobBytes : outputBytes p k gammaNum gammaDen ≤ 6144 := by
      unfold outputBytes
      calc 8 * k * outputLimbs p gammaNum gammaDen
          = 8 * (k * outputLimbs p gammaNum gammaDen) := by ring
        _ ≤ 8 * (256 * 3) := by omega
        _ = 6144 := by norm_num
    have hbs : image.byteSize = 108 := by decide
    have hdb : Riscv.dataBase image = 2 ^ 64 := by decide
    constructor
    · -- layout
      refine ⟨by decide, ?_, ?_⟩
      · show fixedSpaceBits p k image gammaNum gammaDen ≤ spaceBound
        unfold fixedSpaceBits spaceBound WORD_BITS
        rw [hbs]; omega
      · show (dimensionRegions p k image spaceBound gammaNum gammaDen).scratch.1
          + (dimensionRegions p k image spaceBound gammaNum gammaDen).scratch.2
          ≤ Riscv.dataBase image
        simp only [dimensionRegions, riscvDimensionOutputBase, fixedSpaceBits,
          spaceBound, WORD_BITS, DIMENSION_INPUT_BASE]
        rw [hbs, hdb]; omega
    · -- solver
      apply riscvDimensionSolvesWithin_of_deterministic
      intro basis input
      have fuelOk : 11 + k * FirstColumnCopy.coordCost p ≤ cycleBound := by
        have hcb := FirstColumnCopy.coordCost_bound hp1 hpn
        have : k * FirstColumnCopy.coordCost p ≤ 256 * 10 := Nat.mul_le_mul hk256 hcb
        unfold cycleBound; omega
      rw [show image = FirstColumnCopy.image from rfl]
      obtain ⟨halted, output, cycles⟩ :=
        FirstColumnCopy.run basis hk hkp hpn spaceBound fuelOk input
      refine ⟨halted, ?_, cycles⟩
      rw [output]
      exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
