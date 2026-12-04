import RiscvCandidate.LimbArithmetic

/-! Carry and borrow arithmetic for the concrete signed addition routines. -/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

def subLimb (left right borrow : Nat) : Nat × Nat :=
  if left < right + borrow then
    (left + limbBase - (right + borrow), 1)
  else (left - (right + borrow), 0)

theorem addLimb_correct (left right carry : Nat)
    (hl : left < limbBase) (hr : right < limbBase) (hc : carry < 2) :
    (left + right + carry) % limbBase < limbBase ∧
      (left + right + carry) / limbBase < 2 ∧
      (left + right + carry) % limbBase +
        limbBase * ((left + right + carry) / limbBase) = left + right + carry := by
  have positive : 0 < limbBase := by decide
  refine ⟨Nat.mod_lt _ positive, ?_, Nat.mod_add_div _ _⟩
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  omega

theorem subLimb_correct (left right borrow : Nat)
    (hl : left < limbBase) (hr : right < limbBase) (hc : borrow < 2) :
    (subLimb left right borrow).1 < limbBase ∧
      (subLimb left right borrow).2 < 2 ∧
      (subLimb left right borrow).1 + right + borrow =
        left + limbBase * (subLimb left right borrow).2 := by
  unfold subLimb
  split <;> dsimp <;> omega

theorem addLimb_word_exact (left right carry : BitVec 64)
    (hl : left.toNat < limbBase) (hr : right.toNat < limbBase)
    (hc : carry.toNat < 2) :
    (left + right + carry).toNat = left.toNat + right.toNat + carry.toNat := by
  have total : left.toNat + right.toNat + carry.toNat < 2 ^ 64 := by
    norm_num [limbBase] at hl hr ⊢
    omega
  have first : (left + right).toNat = left.toNat + right.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  rw [BitVec.toNat_add_of_lt (by rw [first]; omega), first]

theorem subLimb_word_exact (left right borrow : BitVec 64)
    (hl : left.toNat < limbBase) (hr : right.toNat < limbBase)
    (hc : borrow.toNat < 2) :
    (((left - (right + borrow)) <<< 32) >>> 32).toNat =
      (subLimb left.toNat right.toNat borrow.toNat).1 ∧
      (if BitVec.ult left (right + borrow) then 1 else 0 : Nat) =
        (subLimb left.toNat right.toNat borrow.toNat).2 := by
  have rhsBound : right.toNat + borrow.toNat < 2 ^ 64 := by
    norm_num [limbBase] at hr ⊢
    omega
  have rhs : (right + borrow).toNat = right.toNat + borrow.toNat :=
    BitVec.toNat_add_of_lt rhsBound
  have divides : limbBase ∣ 2 ^ 64 := by norm_num [limbBase]
  rw [lowLimb32_toNat, BitVec.toNat_sub', rhs, Nat.mod_mod_of_dvd _ divides]
  unfold subLimb
  by_cases under : left.toNat < right.toNat + borrow.toNat
  · rw [if_pos under]
    have decomposition :
        left.toNat + (2 ^ 64 - (right.toNat + borrow.toNat)) =
          (limbBase - 1) * limbBase +
            (left.toNat + limbBase - (right.toNat + borrow.toNat)) := by
      norm_num [limbBase] at hl hr ⊢
      omega
    have lowBound : left.toNat + limbBase - (right.toNat + borrow.toNat) < limbBase := by
      omega
    rw [decomposition, Nat.mul_comm (limbBase - 1) limbBase,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt lowBound]
    simp [BitVec.ult, rhs, under]
  · rw [if_neg under]
    have decomposition :
        left.toNat + (2 ^ 64 - (right.toNat + borrow.toNat)) =
          2 ^ 64 + (left.toNat - (right.toNat + borrow.toNat)) := by omega
    have lowBound : left.toNat - (right.toNat + borrow.toNat) < limbBase :=
      lt_of_le_of_lt (Nat.sub_le _ _) hl
    simp only [decomposition, Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt lowBound]
    simp [BitVec.ult, rhs, under]

def addLimbs : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, carry => ([], carry)
  | left :: rest, right, carry =>
      let total := left + right.headD 0 + carry
      let later := addLimbs rest right.tail (total / limbBase)
      (total % limbBase :: later.1, later.2)

def subLimbs : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, borrow => ([], borrow)
  | left :: rest, right, borrow =>
      let current := subLimb left (right.headD 0) borrow
      let later := subLimbs rest right.tail current.2
      (current.1 :: later.1, later.2)

theorem addLimbs_correct (left right : List Nat) (carry : Nat)
    (sameLength : left.length = right.length)
    (hl : ValidLimbs left) (hr : ValidLimbs right) (hc : carry < 2) :
    ValidLimbs (addLimbs left right carry).1 ∧
      (addLimbs left right carry).1.length = left.length ∧
      (addLimbs left right carry).2 < 2 ∧
      limbValue (addLimbs left right carry).1 +
          limbBase ^ left.length * (addLimbs left right carry).2 =
        limbValue left + limbValue right + carry := by
  induction left generalizing right carry with
  | nil =>
    have : right = [] := List.eq_nil_of_length_eq_zero sameLength.symm
    subst right
    simp [addLimbs, ValidLimbs, limbValue, hc]
  | cons a left ih =>
    cases right with
    | nil => simp at sameLength
    | cons b right =>
      have ha := hl a (by simp)
      have hb := hr b (by simp)
      have leftValid : ValidLimbs left := fun d h => hl d (by simp [h])
      have rightValid : ValidLimbs right := fun d h => hr d (by simp [h])
      obtain ⟨digit, carryBound, split⟩ := addLimb_correct a b carry ha hb hc
      obtain ⟨outValid, outLength, outCarry, value⟩ := ih right
        ((a + b + carry) / limbBase) (by simpa using sameLength)
        leftValid rightValid carryBound
      refine ⟨?_, ?_, outCarry, ?_⟩
      · intro d hd
        simp only [addLimbs, List.headD_cons, List.tail_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact digit
        · exact outValid d hd
      · simpa only [addLimbs, List.headD_cons, List.tail_cons, List.length_cons]
          using congrArg Nat.succ outLength
      · simp only [addLimbs, List.headD_cons, List.tail_cons, limbValue, List.length_cons]
        rw [pow_succ]
        nlinarith [congrArg (fun x => limbBase * x) value]

theorem subLimbs_correct (left right : List Nat) (borrow : Nat)
    (sameLength : left.length = right.length)
    (hl : ValidLimbs left) (hr : ValidLimbs right) (hc : borrow < 2) :
    ValidLimbs (subLimbs left right borrow).1 ∧
      (subLimbs left right borrow).1.length = left.length ∧
      (subLimbs left right borrow).2 < 2 ∧
      limbValue (subLimbs left right borrow).1 + limbValue right + borrow =
        limbValue left + limbBase ^ left.length * (subLimbs left right borrow).2 := by
  induction left generalizing right borrow with
  | nil =>
    have : right = [] := List.eq_nil_of_length_eq_zero sameLength.symm
    subst right
    simp [subLimbs, ValidLimbs, limbValue, hc]
  | cons a left ih =>
    cases right with
    | nil => simp at sameLength
    | cons b right =>
      have ha := hl a (by simp)
      have hb := hr b (by simp)
      have leftValid : ValidLimbs left := fun d h => hl d (by simp [h])
      have rightValid : ValidLimbs right := fun d h => hr d (by simp [h])
      obtain ⟨digit, borrowBound, split⟩ := subLimb_correct a b borrow ha hb hc
      obtain ⟨outValid, outLength, outBorrow, value⟩ := ih right
        (subLimb a b borrow).2 (by simpa using sameLength)
        leftValid rightValid borrowBound
      refine ⟨?_, ?_, outBorrow, ?_⟩
      · intro d hd
        simp only [subLimbs, List.headD_cons, List.tail_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact digit
        · exact outValid d hd
      · simpa only [subLimbs, List.headD_cons, List.tail_cons, List.length_cons]
          using congrArg Nat.succ outLength
      · simp only [subLimbs, List.headD_cons, List.tail_cons, limbValue, List.length_cons]
        rw [pow_succ]
        nlinarith [congrArg (fun x => limbBase * x) value]

theorem subLimbs_no_final_borrow (left right : List Nat) (borrow : Nat)
    (sameLength : left.length = right.length)
    (hl : ValidLimbs left) (hr : ValidLimbs right) (hc : borrow < 2)
    (ordered : limbValue right + borrow ≤ limbValue left) :
    (subLimbs left right borrow).2 = 0 ∧
      limbValue (subLimbs left right borrow).1 = limbValue left - limbValue right - borrow := by
  obtain ⟨valid, length, bounded, value⟩ :=
    subLimbs_correct left right borrow sameLength hl hr hc
  have outputBound := limbValue_lt_pow (subLimbs left right borrow).1 valid
  rw [length] at outputBound
  have zero : (subLimbs left right borrow).2 = 0 := by
    by_contra nonzero
    have one : (subLimbs left right borrow).2 = 1 := by omega
    rw [one] at value
    omega
  refine ⟨zero, ?_⟩
  rw [zero] at value
  omega

end HermiteSVP.RiscvCandidate
