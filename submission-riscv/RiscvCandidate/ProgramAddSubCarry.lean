import RiscvCandidate.ProgramAddSubNormalize

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def extendedDigits (addition : Bool) (digits : List Nat) (carry : Nat) : List Nat :=
  if addition then if carry = 0 then digits else digits ++ [carry] else digits

theorem extendedDigits_bounds (addition : Bool) (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2) (bound : digits.length ≤ 256)
    (room : addition = true → carry ≠ 0 → digits.length < 256) :
    ValidLimbs (extendedDigits addition digits carry) ∧
      (extendedDigits addition digits carry).length ≤ 256 ∧
      (extendedDigits addition digits carry).length ≤ digits.length + 1 := by
  cases addition <;> simp only [extendedDigits, Bool.false_eq_true, if_false, if_true]
  · exact ⟨valid, bound, by omega⟩
  · split
    · exact ⟨valid, bound, by omega⟩
    · rename_i nonzero
      refine ⟨?_, ?_, by simp⟩
      · intro digit member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact valid digit member
        · exact bit.trans_le (by decide)
      · have := room rfl nonzero
        simp only [List.length_append, List.length_singleton]
        omega

theorem extendedDigits_add_value (digits : List Nat) (carry : Nat) :
    limbValue (extendedDigits true digits carry) =
      limbValue digits + limbBase ^ digits.length * carry := by
  unfold extendedDigits
  simp only [if_true]
  split <;> rename_i h
  · simp [h]
  · simp [limbValue_append, limbValue]

def OutsideSlot (address base : BitVec 64) : Prop :=
  ∀ offset < 4096, address ≠ wordAddress base offset

def prepareEnd (addition : Bool) (state : State) : State :=
  if addition then if state.getReg .x23 = 0 then noCarryEnd state else carryEnd state else state

def prepareSteps (addition : Bool) (state : State) : Nat :=
  if addition then if state.getReg .x23 = 0 then 1 else 7 else 0

theorem carryEnd_digits (state : State) (digits : List Nat) (carry : Nat)
    (length : state.getReg .x24 = BitVec.ofNat 64 digits.length)
    (carryWord : state.getReg .x23 = BitVec.ofNat 64 carry)
    (slot : SlotSafe (state.getReg .x16)) (bound : digits.length < 256)
    (stored : DigitsAt state (state.getReg .x16) digits) :
    DigitsAt (carryEnd state) (state.getReg .x16) (digits ++ [carry]) := by
  have address : state.getReg .x16 + (state.getReg .x24 <<< 3) + 16 =
      limbAddress (state.getReg .x16) digits.length := by
    rw [length, counter_shift _ (by omega)]
    unfold limbAddress
    rw [BitVec.ofNat_add]
    change _ + _ + 16#64 = _ + (16#64 + _)
    ac_rfl
  intro i
  have ibound : i.val < digits.length + 1 := by simpa using i.isLt
  have target : (carryEnd state).getMem (limbAddress (state.getReg .x16) i.val) =
      BitVec.ofNat 64 ((digits ++ [carry])[i.val]?.getD 0) := by
    rw [carryEnd_memory, address]
    by_cases old : i.val < digits.length
    · have different : limbAddress (state.getReg .x16) i.val ≠
          limbAddress (state.getReg .x16) digits.length :=
        slotLimb_distinct slot i.val digits.length (by change i.val < 256; omega)
          (by change digits.length < 256; omega) (by omega)
      rw [if_neg different]
      simpa [List.getElem?_append, old, List.getElem?_eq_getElem old] using stored ⟨i.val, old⟩
    · have last : i.val = digits.length := by omega
      simp [last, carryWord]
  simpa only [List.getElem?_eq_getElem i.isLt, Option.getD_some] using target

theorem prepare_spec (addition : Bool) (state : State) (negative : Bool)
    (digits : List Nat) (carry : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * doneIndex addition))
    (slot : SlotSafe (state.getReg .x16))
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (length : state.getReg (headerLength addition) = BitVec.ofNat 64 digits.length)
    (carryWord : state.getReg .x23 = BitVec.ofNat 64 carry)
    (bit : carry < 2) (bound : digits.length ≤ 256)
    (room : addition = true → carry ≠ 0 → digits.length < 256)
    (stored : DigitsAt state (state.getReg .x16) digits) :
    Runs Program.image state (prepareEnd addition state)
        (prepareSteps addition state) (prepareSteps addition state) ∧
      prepareSteps addition state ≤ 7 ∧
      (prepareEnd addition state).pc = BitVec.ofNat 64 (4096 + 4 * headerIndex addition) ∧
      (prepareEnd addition state).getReg .x16 = state.getReg .x16 ∧
      (prepareEnd addition state).getReg .x19 = (if negative then 1 else 0) ∧
      (prepareEnd addition state).getReg (headerLength addition) =
        BitVec.ofNat 64 (extendedDigits addition digits carry).length ∧
      DigitsAt (prepareEnd addition state) (state.getReg .x16)
        (extendedDigits addition digits carry) ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x24 →
        (prepareEnd addition state).getReg reg = state.getReg reg) ∧
      (∀ address, OutsideSlot address (state.getReg .x16) →
        (prepareEnd addition state).getMem address = state.getMem address) := by
  cases addition with
  | false =>
    exact ⟨Runs.zero _ _, by simp [prepareSteps], pc, rfl, sign, length, stored,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | true =>
    simp only [headerLength, if_true] at length ⊢
    by_cases zero : carry = 0
    · have zeroWord : state.getReg .x23 = 0 := by rw [carryWord, zero]; rfl
      simp only [prepareEnd, prepareSteps, if_true, zeroWord, extendedDigits, zero,
        ↓reduceIte]
      refine ⟨run_noCarry state pc zeroWord, by decide, noCarryEnd_pc state pc zeroWord,
        noCarryEnd_registers state .x16, (noCarryEnd_registers state .x19).trans sign,
        (noCarryEnd_registers state .x24).trans length, ?_,
        fun reg _ _ => noCarryEnd_registers state reg, fun address _ => noCarryEnd_memory state address⟩
      intro i
      rw [noCarryEnd_memory]
      exact stored i
    · have nonzeroWord : state.getReg .x23 ≠ 0 := by
        rw [carryWord]
        intro h
        have h := congrArg BitVec.toNat h
        change carry % 2^64 = 0 at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        exact zero h
      simp only [prepareEnd, prepareSteps, if_true, if_neg nonzeroWord,
        extendedDigits, if_neg zero]
      have space := room rfl zero
      refine ⟨run_carry state digits.length space pc length nonzeroWord slot,
        by decide, carryEnd_pc state digits.length space pc length nonzeroWord,
        carryEnd_registers state .x16 (by decide) (by decide),
        (carryEnd_registers state .x19 (by decide) (by decide)).trans sign, ?_,
        carryEnd_digits state digits carry length carryWord slot space stored,
        fun reg h5 h24 => carryEnd_registers state reg h5 h24, ?_⟩
      · rw [carryEnd_length, length]
        simp only [List.length_append, List.length_singleton, BitVec.ofNat_add]
        rfl
      · intro address outside
        rw [carryEnd_memory]
        apply if_neg
        rw [length, counter_shift _ (by omega)]
        have equivalent : state.getReg .x16 + BitVec.ofNat 64 (8 * digits.length) + 16 =
            wordAddress (state.getReg .x16) (16 + 8 * digits.length) := by
          unfold wordAddress
          rw [BitVec.ofNat_add]
          change _ + _ + 16#64 = _ + (16#64 + _)
          ac_rfl
        rw [equivalent]
        exact outside (16 + 8 * digits.length) (by omega)

attribute [irreducible] prepareEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
