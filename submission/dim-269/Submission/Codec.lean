import InputLayout

namespace HermiteSVP.Starter

/-- One extra sign word preserves the represented integer. -/
theorem decode_sign_extension (w : BitVec 64) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

private theorem signWord_cases (w : BitVec 64) :
    w.sshiftRight 63 = (-1 : BitVec 64) ∨ w.sshiftRight 63 = 0 := by
  have sign : (w.sshiftRight 63).toInt = -1 ∨ (w.sshiftRight 63).toInt = 0 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_eq_toNat_cond]
    have bound := w.isLt
    split <;> norm_num at * <;> omega
  rcases sign with neg | zero
  · left
    apply BitVec.eq_of_toInt_eq
    simpa using neg
  · right
    apply BitVec.eq_of_toInt_eq
    simpa using zero

/-- Repeating a sign word at any positive width still represents zero or minus one. -/
theorem decode_sign_words (w : BitVec 64) (extra : Nat) :
    decodeSigned (extra + 1) (fun _ => w.sshiftRight 63) = (w.sshiftRight 63).toInt := by
  rcases signWord_cases w with neg | zero
  · rw [neg]
    induction extra with
    | zero => rfl
    | succ extra ih =>
      rw [decodeSigned, ih]
      decide
  · rw [zero]
    induction extra with
    | zero => rfl
    | succ extra ih =>
      rw [decodeSigned, ih]
      norm_num

/-- Padding a nonempty little-endian signed buffer with copies of its top sign
word leaves its decoded value unchanged. No assumption on the low words is needed. -/
theorem decodeSigned_sign_padding (lower extra : Nat) (word : Nat → BitVec 64) :
    decodeSigned (lower + 1 + extra)
        (fun j => if j < lower + 1 then word j else (word lower).sshiftRight 63) =
      decodeSigned (lower + 1) word := by
  induction lower generalizing word with
  | zero =>
    cases extra with
    | zero => simp [decodeSigned]
    | succ extra =>
      rw [show 0 + 1 + (extra + 1) = extra + 2 by omega, decodeSigned]
      simp only [Nat.zero_add, Nat.zero_lt_succ, ite_true, decodeSigned]
      have tail : (fun i => if i + 1 < 1 then word (i + 1) else (word 0).sshiftRight 63) =
          (fun _ => (word 0).sshiftRight 63) := by
        funext i
        simp
      rw [tail, decode_sign_words]
      exact decode_sign_extension (word 0)
  | succ lower ih =>
    rw [show lower + 1 + 1 + extra = lower + extra + 2 by omega, decodeSigned,
      decodeSigned]
    simp only [Nat.zero_lt_succ, ite_true]
    have tail : (fun i => if i + 1 < lower + 1 + 1 then word (i + 1)
        else (word (lower + 1)).sshiftRight 63) =
        (fun j => if j < lower + 1 then (fun i => word (i + 1)) j
          else ((fun i => word (i + 1)) lower).sshiftRight 63) := by
      funext i
      simp only
      simp only [show (i + 1 < lower + 1 + 1) ↔ (i < lower + 1) by omega]
    rw [tail, show lower + extra + 1 = lower + 1 + extra by omega,
      ih (fun i => word (i + 1))]

/-- Interface using the input and output limb counts directly. -/
theorem decodeSigned_sign_extend {inputWords outputWords : Nat}
    (positive : 0 < inputWords) (room : inputWords ≤ outputWords)
    (word : Nat → BitVec 64) :
    decodeSigned outputWords
        (fun j => if j < inputWords then word j else (word (inputWords - 1)).sshiftRight 63) =
      decodeSigned inputWords word := by
  obtain ⟨lower, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_of_le room, Nat.add_sub_cancel] using
    decodeSigned_sign_padding lower (outputWords - (lower + 1)) word

end HermiteSVP.Starter
