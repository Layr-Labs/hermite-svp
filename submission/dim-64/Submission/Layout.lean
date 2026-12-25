import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Through cutoff 64 every basis entry fits a single signed input limb, because
`riscvDimensionEntryBits p + 1 ≤ 33 < 64` for all `p ≤ 64`. -/
theorem inputLimbs_eq_one {p : Nat} (hp : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- With multiplier `2^36` every output coordinate occupies exactly two limbs on
every layout through cutoff 64 with `p ≥ 1`: the slot width
`entryBits p + 10 + 37 + 1` stays strictly between 64 and 128 bits. (At `p = 0`
the slot is exactly 64 bits, but precision zero never occurs: every admitted
layout has `0 < k ≤ p`.) -/
theorem outputLimbs_eq_two {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 64) :
    outputLimbs p 68719476736 1 = 2 := by
  interval_cases p <;> decide

/-- Entry magnitudes through cutoff 64 stay below `2^32`. -/
theorem entryBits_le_32 {p : Nat} (hp : p ≤ 64) : riscvDimensionEntryBits p ≤ 32 := by
  interval_cases p <;> decide

end HermiteSVP.RiscvChallenge
