import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainWorkCalls
import RiscvCandidate.ProgramSetWordStored

/-!
Branch-free decoders of short stored integers into signed 64-bit words, used by
the basis-row block (`BRow.lean`).
-/
namespace HermiteSVP.RiscvCandidate.MainExecution

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

/-! ### Branch-free decoders -/

/-- Signed value of a slot holding at most one limb. -/
def shortWord (state : State) (address : BitVec 64) : BitVec 64 :=
  ((state.getMem (address + signExtend12 16) &&& (0#64 - state.getMem (address + signExtend12 8))) ^^^
      (0#64 - state.getMem (address + signExtend12 0))) -
    (0#64 - state.getMem (address + signExtend12 0))

/-- Signed value of a slot holding at most two limbs. -/
def longWord (state : State) (address : BitVec 64) : BitVec 64 :=
  (((state.getMem (address + signExtend12 16) &&&
        (0#64 - if BitVec.ult 0#64 (state.getMem (address + signExtend12 8)) then 1#64 else 0#64)) +
      ((state.getMem (address + signExtend12 24) &&&
        ((if BitVec.ult (state.getMem (address + signExtend12 8)) (signExtend12 2) then 1#64 else 0#64) +
          signExtend12 (BitVec.ofInt 12 (-1)))) <<< (32 : BitVec 6).toNat)) ^^^
      (0#64 - state.getMem (address + signExtend12 0))) -
    (0#64 - state.getMem (address + signExtend12 0))

private theorem limbValue_last_lower (digits : List Nat) (nonempty : digits ≠ [])
    (top : digits.getLast! ≠ 0) : limbBase ^ (digits.length - 1) ≤ limbValue digits := by
  induction digits with
  | nil => exact absurd rfl nonempty
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [limbValue] at top ⊢
      omega
    | cons b tail =>
      have inner := ih (by simp) (by simpa using top)
      simp only [List.length_cons, Nat.add_sub_cancel] at inner ⊢
      rw [limbValue]
      have : limbBase ^ (tail.length + 1) = limbBase * limbBase ^ tail.length := by ring
      rw [this]
      have := Nat.mul_le_mul_left limbBase inner
      omega

theorem stores_length_le {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (count : Nat)
    (bound : (signedLimbValue negative digits).natAbs < limbBase ^ count) : digits.length ≤ count := by
  by_contra more
  have nonempty : digits ≠ [] := by
    intro h; subst h; simp at more
  have lower := limbValue_last_lower digits nonempty (stored.2.2.2.2.2.1 nonempty)
  have natAbs : (signedLimbValue negative digits).natAbs = limbValue digits := by
    unfold signedLimbValue; split <;> simp
  rw [natAbs] at bound
  have grow : limbBase ^ count ≤ limbBase ^ (digits.length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem extend_zero : signExtend12 (0 : BitVec 12) = 0#64 := by decide
private theorem extend_eight : signExtend12 (8 : BitVec 12) = 8#64 := by decide
private theorem extend_sixteen : signExtend12 (16 : BitVec 12) = 16#64 := by decide
private theorem extend_twentyfour : signExtend12 (24 : BitVec 12) = 24#64 := by decide

private theorem allOnes_neg : BitVec.allOnes 64 = -1#64 := by decide

/-- Conditional negation by the mask `0 - sign`. -/
private theorem conditional_negate (v : BitVec 64) (negative : Bool) :
    (v ^^^ (0#64 - if negative then (1 : BitVec 64) else 0)) -
        (0#64 - if negative then (1 : BitVec 64) else 0) =
      if negative then -v else v := by
  cases negative
  · simp
  · have h : (0#64 - if true = true then (1 : BitVec 64) else 0) = BitVec.allOnes 64 := by decide
    rw [h, BitVec.xor_allOnes, BitVec.neg_eq_not_add, allOnes_neg, sub_neg_eq_add]
    rfl

private theorem ofInt_signed (negative : Bool) (value : Nat) :
    BitVec.ofInt 64 (if negative then -(value : Int) else (value : Int)) =
      if negative then -BitVec.ofNat 64 value else BitVec.ofNat 64 value := by
  cases negative <;> simp [BitVec.ofInt_neg]

private theorem short_mask (length : Nat) (short : length ≤ 1) :
    (0#64 - BitVec.ofNat 64 length) = if length = 0 then 0#64 else BitVec.allOnes 64 := by
  interval_cases length <;> decide

private theorem low_mask (length : Nat) (short : length ≤ 2) :
    (0#64 - if BitVec.ult 0#64 (BitVec.ofNat 64 length) then 1#64 else 0#64) =
      if length = 0 then 0#64 else BitVec.allOnes 64 := by
  interval_cases length <;> decide

private theorem high_mask (length : Nat) (short : length ≤ 2) :
    ((if BitVec.ult (BitVec.ofNat 64 length) (signExtend12 2) then 1#64 else 0#64) +
      signExtend12 (BitVec.ofInt 12 (-1))) = if length = 2 then BitVec.allOnes 64 else 0#64 := by
  interval_cases length <;> decide

private theorem two_limbs (a b : Nat) (ha : a < limbBase) (hb : b < limbBase) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 b <<< 32) = BitVec.ofNat 64 (a + limbBase * b) := by
  have hl : limbBase = 2 ^ 32 := rfl
  rw [hl] at ha hb ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : b * 2 ^ 32 < 2 ^ 64 := by
    calc b * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = 2 ^ 64 := by norm_num
  rw [Nat.mod_eq_of_lt (show a < 2^64 by omega), Nat.mod_eq_of_lt (show b < 2^64 by omega),
    Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring

theorem shortWord_value {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (short : digits.length ≤ 1) :
    shortWord state address = BitVec.ofInt 64 (signedLimbValue negative digits) := by
  obtain ⟨sign, length0, _, valid, zeroSign, _, limbs⟩ := stored
  have length : state.getMem (address + 8#64) = BitVec.ofNat 64 digits.length := length0
  unfold shortWord signedLimbValue
  rw [extend_zero, extend_eight, extend_sixteen, BitVec.add_zero, sign, length,
    short_mask _ short, conditional_negate, ofInt_signed]
  match digits, short with
  | [], _ =>
    have : negative = false := zeroSign rfl
    subst this
    simp [limbValue]
  | [d], _ =>
    have limb := limbs ⟨0, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero] at limb
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb]
    simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte, BitVec.and_allOnes, limbValue,
      Nat.mul_zero, Nat.add_zero]

theorem longWord_value {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (short : digits.length ≤ 2) :
    longWord state address = BitVec.ofInt 64 (signedLimbValue negative digits) := by
  obtain ⟨sign, length0, _, valid, zeroSign, _, limbs⟩ := stored
  have length : state.getMem (address + 8#64) = BitVec.ofNat 64 digits.length := length0
  unfold longWord signedLimbValue
  rw [extend_zero, extend_eight, extend_sixteen, extend_twentyfour, BitVec.add_zero, sign, length,
    low_mask _ short, high_mask _ short, conditional_negate, ofInt_signed]
  match digits, short with
  | [], _ =>
    have : negative = false := zeroSign rfl
    subst this
    simp [limbValue]
  | [d], _ =>
    have limb := limbs ⟨0, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero] at limb
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb]
    simp (config := { decide := true }) only [List.length_singleton, ↓reduceIte, BitVec.and_allOnes,
      BitVec.and_zero, BitVec.zero_shiftLeft, BitVec.add_zero, limbValue, Nat.mul_zero, Nat.add_zero]
  | [d, e], _ =>
    have limb0 := limbs ⟨0, by simp⟩
    have limb1 := limbs ⟨1, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero, List.getElem_cons_succ] at limb0 limb1
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb0,
      show address + 24#64 = address + BitVec.ofNat 64 (16 + 8 * 1) by rfl, limb1]
    have shift : (32 : BitVec 6).toNat = 32 := rfl
    simp (config := { decide := true }) only [List.length_cons, List.length_nil, ↓reduceIte,
      BitVec.and_allOnes, shift, two_limbs d e (valid d (by simp)) (valid e (by simp)), limbValue,
      Nat.mul_zero, Nat.add_zero]

theorem slot_load (state : State) (rd rs : Reg) (off : BitVec 12) (index : Nat) (inside : index < 288)
    (reg : state.getReg rs = workSlot index) (offs : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    ordinaryStep state (.base (.LD rd rs off)) = some (execInstrBr state (.LD rd rs off)) := by
  change (if accessValid (state.getReg rs + signExtend12 off) 8 then some _ else none) = _
  have safe := workSlot_safe index inside
  have valid : accessValid (state.getReg rs + signExtend12 off) 8 = true := by
    rw [reg]
    rcases offs with h|h|h|h <;> subst h
    · simpa [wordAddress, signExtend12] using slotWord_access safe 0 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 1 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 2 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 3 (by decide)
  rw [valid]; rfl

end HermiteSVP.RiscvCandidate.MainExecution
