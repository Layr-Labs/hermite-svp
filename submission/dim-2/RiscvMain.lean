import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 7

def spaceBound : Nat := 2784

def gammaNumerator : Nat := 82970667824

def gammaDenominator : Nat := 447615

/-- One image and one budget cover every admitted dimension and encoding through cutoff 2. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himage : image = FirstColumnCopy.image := rfl
  have hceil : gammaNumerator ≤ gammaDenominator * (2 ^ 28 - 1) := by
    unfold gammaNumerator gammaDenominator; decide
  have hab : gammaDenominator ^ 2 * firstColSqBound n ≤ gammaNumerator ^ 2 := by
    have hbits : riscvDimensionEntryBits n = 17 := by
      unfold riscvDimensionEntryBits n
      have h1 : 2 ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 1 :=
        (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2 (by decide)
      have h2 : 2 ≤ BASIS_DIMENSION_DIVISOR * (2 ⌈/⌉ BASIS_DIMENSION_DIVISOR) :=
        (gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l 2
      unfold BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS at *
      omega
    unfold firstColSqBound maxEntry gammaDenominator gammaNumerator
    rw [hbits]
    unfold n
    decide
  refine ⟨by unfold SupportedDimension n; decide, by decide,
    by unfold cycleBound MAX_CYCLES; decide,
    by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  have hpN : p ≤ 2 := by simpa only [n] using hpn
  constructor
  · rw [himage]
    exact Starter.dimensionLayoutValid_oneLimb FirstColumnCopy.image
      (N := 2) (by decide) hkp hpN
      (by unfold gammaNumerator; decide) (by unfold gammaDenominator; decide) hceil
      rfl (by decide) (by unfold spaceBound; decide) (by unfold spaceBound; decide)
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 7 ≤ cycleBound := by unfold cycleBound; decide
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp hpN
      (a := gammaNumerator) (b := gammaDenominator) (S := spaceBound) (W := cycleBound)
      (by unfold gammaNumerator; decide) (by unfold gammaDenominator; decide) hceil
      (by unfold spaceBound; decide) fuel input
    rw [himage]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [output]
    exact firstColumn_short (N := n) (by unfold n; decide) hk hkp hpn
      (by unfold gammaNumerator; decide) (by unfold gammaDenominator; decide) hab basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
