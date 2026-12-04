import RiscvCandidate.ProgramAddSubMemory
import RiscvCandidate.ProgramAddSubValue

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-- Every written limb and the final carry/borrow agree with the natural-number
recurrence, for the actual instruction sequence and unchanged source slots. -/
theorem loopState_values (addition : Bool) (state : State) (count carry : Nat)
    (leftSign rightSign : Bool) (left right : List Nat)
    (counter : state.getReg .x22 = 0)
    (initialCarry : (state.getReg .x23).toNat = carry) (bit : carry < 2)
    (leftLength : state.getReg .x20 = BitVec.ofNat 64 left.length)
    (rightLength : state.getReg .x21 = BitVec.ofNat 64 right.length)
    (leftStored : Stores state (state.getReg .x17) leftSign left)
    (rightStored : Stores state (state.getReg .x18) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (bound : count ≤ 256)
    (subtractLength : addition = false → count ≤ left.length) :
    ((loopState addition state count).getReg .x23).toNat =
        (magnitudePrefix addition left right carry count).2 ∧
      ∀ i < count,
        ((loopState addition state count).getMem (limbAddress (state.getReg .x16) i)).toNat =
          (magnitudePrefix addition left right carry count).1[i]?.getD 0 := by
  induction count with
  | zero =>
    refine ⟨?_, by omega⟩
    simpa only [loopState_zero, magnitudePrefix_zero] using initialCarry
  | succ count ih =>
    obtain ⟨previousCarry, previousDigits⟩ := ih (by omega) (fun h => by
      have := subtractLength h
      omega)
    have inputs := loopState_inputs addition state count leftSign rightSign left right
      counter leftLength rightLength leftStored rightStored leftSafe rightSafe destSafe
      leftDisjoint rightDisjoint (by omega) (fun h => by
        have := subtractLength h
        omega)
    have prefixBounds := magnitudePrefix_bounds addition left right carry count
      leftStored.2.2.2.1 rightStored.2.2.2.1 bit
    have exactDigit := digitEnd_exact addition (loopState addition state count)
      (by rw [inputs.1]; exact valid_getD left leftStored.2.2.2.1 count)
      (by rw [inputs.2]; exact valid_getD right rightStored.2.2.2.1 count)
      (by rw [previousCarry]; exact prefixBounds.2)
    dsimp only at exactDigit
    rw [inputs.1, inputs.2, previousCarry] at exactDigit
    have address := loopState_digitAddress addition state count 0 (by omega) counter
    simp only [Nat.zero_add] at address
    refine ⟨?_, ?_⟩
    · rw [loopState_succ, magnitudePrefix_succ]
      exact exactDigit.2
    · intro i ibound
      by_cases old : i < count
      · have different : limbAddress (state.getReg .x16) i ≠
            limbAddress (state.getReg .x16) count := by
          exact slotLimb_distinct destSafe i count
            (by change i < 256; omega) (by change count < 256; omega) (by omega)
        have stored := previousDigits i old
        rw [loopState_succ, digitEnd_memory, address, if_neg different]
        simpa only [magnitudePrefix_succ, List.getElem?_append,
          magnitudePrefix_length, if_pos old] using stored
      · have last : i = count := by omega
        subst i
        rw [loopState_succ, ← address]
        simpa only [magnitudePrefix_succ, List.getElem?_append,
          magnitudePrefix_length, lt_self_iff_false, if_false, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some] using exactDigit.1

theorem loopState_stored_digits (addition : Bool) (state : State) (count carry : Nat)
    (leftSign rightSign : Bool) (left right : List Nat)
    (counter : state.getReg .x22 = 0)
    (initialCarry : (state.getReg .x23).toNat = carry) (bit : carry < 2)
    (leftLength : state.getReg .x20 = BitVec.ofNat 64 left.length)
    (rightLength : state.getReg .x21 = BitVec.ofNat 64 right.length)
    (leftStored : Stores state (state.getReg .x17) leftSign left)
    (rightStored : Stores state (state.getReg .x18) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (bound : count ≤ 256)
    (subtractLength : addition = false → count ≤ left.length) :
    ∀ i : Fin (magnitudePrefix addition left right carry count).1.length,
      (loopState addition state count).getMem (limbAddress (state.getReg .x16) i.val) =
        BitVec.ofNat 64 (magnitudePrefix addition left right carry count).1[i.val] := by
  have values := (loopState_values addition state count carry leftSign rightSign left right
    counter initialCarry bit leftLength rightLength leftStored rightStored leftSafe rightSafe
    destSafe leftDisjoint rightDisjoint bound subtractLength).2
  intro i
  apply BitVec.eq_of_toNat_eq
  have within : i.val < count := by
    simpa only [magnitudePrefix_length] using i.isLt
  rw [values i.val within, List.getElem?_eq_getElem i.isLt, Option.getD_some, word_nat]
  have small := (magnitudePrefix_bounds addition left right carry count
    leftStored.2.2.2.1 rightStored.2.2.2.1 bit).1
    (magnitudePrefix addition left right carry count).1[i.val] (List.getElem_mem i.isLt)
  norm_num [limbBase] at small ⊢
  omega

end HermiteSVP.RiscvCandidate.ProgramAddSub
