import Challenge
import Mathlib.Algebra.Order.Floor.Div

/-! Dimension-independent bounds for the first-column copy at cutoff 256 with γ = 2^84. -/

namespace HermiteSVP

/-- Submitted multiplier numerator `2^84`. -/
def gammaNum : Nat := 19342813113834066795298816
/-- Submitted multiplier denominator. -/
def gammaDen : Nat := 1

theorem gammaNum_eq : gammaNum = 2 ^ 84 := by decide
theorem gammaDen_pos : 0 < gammaDen := by decide
theorem gammaNum_pos : 0 < gammaNum := by decide

/-- The output-slot width uses exactly `entryBits + 96` bits. -/
theorem outputLimbs_gamma (p : Nat) :
    outputLimbs p gammaNum gammaDen = (riscvDimensionEntryBits p + 96) ⌈/⌉ 64 := by
  have hc : gammaNum ⌈/⌉ gammaDen = 2 ^ 84 := by rw [gammaDen, ceilDiv_one, gammaNum_eq]
  have hlog : (2 ^ 84 : Nat).log2 = 84 := by decide
  rw [show outputLimbs p gammaNum gammaDen =
      (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((gammaNum ⌈/⌉ gammaDen).log2 + 1)
        + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS from rfl]
  rw [hc, hlog]
  norm_num [OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT, WORD_BITS]

theorem entryBits_bounds {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) :
    17 ≤ riscvDimensionEntryBits p ∧ riscvDimensionEntryBits p ≤ 80 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inputLimbs_eq (p : Nat) : inputLimbs p = (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 := by
  unfold inputLimbs SIGN_BIT_COUNT WORD_BITS; rfl

/-- All the loop-bound facts the copy proof needs. -/
theorem limbBounds {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) :
    1 ≤ inputLimbs p ∧ inputLimbs p ≤ 2 ∧
    inputLimbs p + 1 ≤ outputLimbs p gammaNum gammaDen ∧
    outputLimbs p gammaNum gammaDen ≤ 3 := by
  obtain ⟨he1, he2⟩ := entryBits_bounds hp1 hp
  rw [inputLimbs_eq, outputLimbs_gamma, Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  omega

/-- The magnitude budget plus its sign bit fits inside the input limbs, so a
basis entry sign-extends cleanly across all its limbs. -/
theorem entrySignBound {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 256) :
    riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
  rw [inputLimbs_eq, Nat.ceilDiv_eq_add_pred_div]; omega

end HermiteSVP
