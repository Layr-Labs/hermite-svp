import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option exponentiation.threshold 1024

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 82

def cycleBound : Nat := 578

def spaceBound : Nat := 443360

def gammaNumerator : Nat := 22958128811146288924819756590791

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem n_le_160 : n ≤ 160 := by decide
private theorem n_ge_13 : 13 ≤ n := by decide
private theorem hb_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 41 := by decide
private theorem mi_eq : inputLimbs n = 1 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 2 := by decide
private theorem hM_ok :
    6 ^ n ≤ (2 ^ riscvDimensionEntryBits n - 1) * 5 ^ n := by
  decide
private theorem hgamma_ok :
    gammaDenominator ^ 2 * (n * (2 ^ riscvDimensionEntryBits n - 1) ^ 2
      - 2 * (2 ^ riscvDimensionEntryBits n - 1) + 1) ≤
      gammaNumerator ^ 2 := by
  decide
private theorem space_lo :
    fixedSpaceBits n n FirstColumnCopy.image gammaNumerator gammaDenominator ≤ spaceBound := by
  change 33 * 64 + 8 * (44 + 8 * (1 + n * n * 1) + 8 * n * 2) ≤ spaceBound
  decide
private theorem space_hi : spaceBound ≤ 2 ^ 60 := by decide

private theorem inputWidth {p : Nat} (hp0 : 0 < p) (hpn : p ≤ n) : inputLimbs p = 1 := by
  have hp160 : p ≤ 160 := hpn.trans n_le_160
  have hlo : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hhi : riscvDimensionEntryBits p ≤ 56 := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold inputLimbs
  change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = 1
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem outputWidth_eq_two {p : Nat} (hp0 : 0 < p) (hpn : p ≤ n) :
    outputLimbs p gammaNumerator gammaDenominator = 2 := by
  have hp160 : p ≤ 160 := hpn.trans n_le_160
  have hlo : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hhi : riscvDimensionEntryBits p ≤ 56 := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold outputLimbs
  dsimp only
  rw [hc_eq]
  change (riscvDimensionEntryBits p + 10 + 41 + 1) ⌈/⌉ 64 = 2
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hp0 : 0 < p := by omega
  constructor
  · exact FirstColumnCopy.layoutValid (N := n) hkp hpn n_le_160 mi_eq mo_eq space_lo space_hi
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have himg : image = FirstColumnCopy.image := rfl
    rw [himg]
    have hmi : inputLimbs p = 1 := inputWidth hp0 hpn
    have hmo : outputLimbs p gammaNumerator gammaDenominator = 2 := outputWidth_eq_two hp0 hpn
    have enough : 7 * k + 4 ≤ cycleBound := by
      have hk_le : k ≤ n := hkp.trans hpn
      unfold n at hk_le
      unfold cycleBound
      omega
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run (N := n) (p := p) (k := k) basis hk hkp hpn n_le_160 hb_pos
        n_ge_13 hM_ok hmi hmo hgamma_ok enough input
    refine ⟨halted, ?_, ?_⟩
    · rw [output]
      exact RiscvChallenge.firstColumn_short hk hkp hpn hb_pos n_ge_13 hM_ok hgamma_ok basis input
    · rw [cycles]
      exact enough

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
