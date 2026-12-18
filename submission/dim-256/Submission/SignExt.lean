import Challenge

/-! The copy loop's final limb is the top signed limb of the first-column entry.
Arithmetic-shifting it right by 63 produces the correct sign fill for every higher
output limb. -/

namespace HermiteSVP

open scoped BitVec

/-- `signedLimb` written as one arithmetic quotient (limb `0` is `x / 2^0 = x`). -/
theorem signedLimb_eq (x : Int) (m : Nat) :
    signedLimb x m = BitVec.ofInt 64 (x / 2 ^ (64 * m)) := by
  cases m with
  | zero => simp [signedLimb, Int.ediv_one]
  | succ k => rfl

/-- An integer that fits in `M` signed bits quotients to its sign constant by `2^M`. -/
theorem small_ediv {z : Int} {M : Nat} (lo : -(2 : Int) ^ M ≤ z) (hi : z < 2 ^ M) :
    z / 2 ^ M = if z < 0 then -1 else 0 := by
  have hpos : (0 : Int) < 2 ^ M := by positivity
  have hsign : z / 2 ^ M < 0 ↔ z < 0 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]; constructor <;> intro h <;> nlinarith [h]
  have hlow : (-1 : Int) ≤ z / 2 ^ M := by
    rw [Int.le_ediv_iff_mul_le hpos]; nlinarith [lo]
  have hup : z / 2 ^ M < 1 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]; nlinarith [hi]
  by_cases hz : z < 0
  · rw [if_pos hz]; have := hsign.2 hz; omega
  · rw [if_neg hz]; have : ¬ z / 2 ^ M < 0 := fun h => hz (hsign.1 h); omega

/-- The sign fill for output limbs beyond the input width matches `signedLimb`. -/
theorem signExtend_fill {IL : Nat} (hIL : 1 ≤ IL) {x : Int}
    (lo : -(2 : Int) ^ (64 * IL - 1) ≤ x) (hi : x < (2 : Int) ^ (64 * IL - 1))
    {l : Nat} (hl : IL ≤ l) :
    BitVec.sshiftRight (signedLimb x (IL - 1)) 63 = signedLimb x l := by
  have hpow : (2 : Int) ^ (64 * (IL - 1)) * 2 ^ 63 = 2 ^ (64 * IL - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpos63 : (0 : Int) < 2 ^ (64 * (IL - 1)) := by positivity
  set q := x / 2 ^ (64 * (IL - 1)) with hq
  have hqlo : -(2 : Int) ^ 63 ≤ q := by
    rw [hq, Int.le_ediv_iff_mul_le hpos63]; nlinarith [lo, hpow]
  have hqhi : q < 2 ^ 63 := by
    rw [hq, Int.ediv_lt_iff_lt_mul hpos63]; nlinarith [hi, hpow]
  -- quotient of the top limb equals q
  have htop : (signedLimb x (IL - 1)).toInt = q := by
    rw [signedLimb_eq]; exact BitVec.toInt_ofInt_eq_self (by norm_num) hqlo hqhi
  rw [BitVec.sshiftRight_eq, htop, Int.shiftRight_eq_div_pow, signedLimb_eq]
  congr 1
  -- q / 2^63 = x / 2^(64*l)
  have cast63 : ((2 ^ 63 : Nat) : Int) = (2 : Int) ^ 63 := by push_cast [Nat.cast_ofNat]
  rw [cast63]
  -- both equal the sign constant
  have hsignq : q < 0 ↔ x < 0 := by
    rw [hq, Int.ediv_lt_iff_lt_mul hpos63]; constructor <;> intro h <;> nlinarith [h]
  have e1 : q / (2 : Int) ^ 63 = if x < 0 then -1 else 0 := by
    rw [small_ediv hqlo hqhi]; by_cases hx : x < 0
    · rw [if_pos (hsignq.2 hx), if_pos hx]
    · rw [if_neg (fun h => hx (hsignq.1 h)), if_neg hx]
  have hxlo : -(2 : Int) ^ (64 * l) ≤ x := by
    have : (2 : Int) ^ (64 * IL - 1) ≤ 2 ^ (64 * l) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [lo, this]
  have hxhi : x < (2 : Int) ^ (64 * l) := by
    have : (2 : Int) ^ (64 * IL - 1) ≤ 2 ^ (64 * l) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [hi, this]
  have e2 : x / (2 : Int) ^ (64 * l) = if x < 0 then -1 else 0 := small_ediv hxlo hxhi
  rw [e1, e2]

end HermiteSVP
