import RiscvCandidate.ProgramAddSubLoop
import RiscvCandidate.ProgramMemory

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

private theorem zero_plus (x : BitVec 64) : (0 : BitVec 64) + x = x := by
  change 0#64 + x = x
  exact BitVec.zero_add x

theorem loopState_digitAddress (addition : Bool) (state : State) (count start : Nat)
    (bound : start + count ≤ 256)
    (counter : state.getReg .x22 = BitVec.ofNat 64 start) :
    digitAddress (loopState addition state count) =
      limbAddress (state.getReg .x16) (start + count) := by
  unfold digitAddress limbAddress
  rw [loopState_preserves_register addition state count .x16 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    loopState_counter, counter, ← BitVec.ofNat_add, counter_shift _ bound,
    BitVec.ofNat_add]
  change _ + _ + 16#64 = _ + (16#64 + _)
  ac_rfl

theorem loopState_memory_frame (addition : Bool) (state : State)
    (count start : Nat) (bound : start + count ≤ 256)
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (address : BitVec 64)
    (outside : ∀ i < count, address ≠ limbAddress (state.getReg .x16) (start + i)) :
    (loopState addition state count).getMem address = state.getMem address := by
  induction count with
  | zero => rw [loopState_zero]
  | succ count ih =>
    rw [loopState_succ, digitEnd_memory,
      loopState_digitAddress addition state count start (by omega) counter,
      if_neg (outside count (by omega))]
    exact ih (by omega) (fun i hi => outside i (by omega))

theorem loopState_source_frame (addition : Bool) (state : State)
    (count start : Nat) (bound : start + count ≤ 256)
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (source : BitVec 64) (sourceSafe : SlotSafe source)
    (destSafe : SlotSafe (state.getReg .x16))
    (disjoint : SlotsDisjoint source (state.getReg .x16))
    (offset : Nat) (inside : offset < 4096) :
    (loopState addition state count).getMem (wordAddress source offset) =
      state.getMem (wordAddress source offset) := by
  apply loopState_memory_frame addition state count start bound counter
  intro i hi
  apply wordAddress_separate sourceSafe destSafe disjoint offset (16 + 8 * (start + i))
  · exact inside
  · change 16 + 8 * (start + i) < 4096
    omega

theorem loopState_input_present (addition : Bool) (state : State) (count : Nat)
    (left : Bool) (length : Nat) (bound : count ≤ 256) (lengthBound : length ≤ 256)
    (counter : state.getReg .x22 = 0)
    (sourceLength : state.getReg (loadLimit left) = BitVec.ofNat 64 length) :
    loadPresent left (loopState addition state count) = decide (count < length) := by
  unfold loadPresent
  rw [loopState_counter, counter, zero_plus,
    loopState_preserves_register addition state count (loadLimit left)
      (by cases left <;> decide) (by cases left <;> decide) (by cases left <;> decide)
      (by cases left <;> decide) (by cases left <;> decide) (by cases left <;> decide),
    sourceLength]
  simp only [BitVec.ult, word_nat count (by omega), word_nat length (by omega)]

/-- Each input limb is read from the original source, or padded with zero.
The subtraction path always reads its left limb and therefore requires its
loop counter to remain below the left length. -/
theorem loopState_inputs (addition : Bool) (state : State) (count : Nat)
    (leftSign rightSign : Bool) (left right : List Nat)
    (counter : state.getReg .x22 = 0)
    (leftLength : state.getReg .x20 = BitVec.ofNat 64 left.length)
    (rightLength : state.getReg .x21 = BitVec.ofNat 64 right.length)
    (leftStored : Stores state (state.getReg .x17) leftSign left)
    (rightStored : Stores state (state.getReg .x18) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (bound : count < 256)
    (subtractLength : addition = false → count < left.length) :
    ((inputsEnd addition (loopState addition state count)).getReg .x6).toNat =
        left[count]?.getD 0 ∧
      ((inputsEnd addition (loopState addition state count)).getReg .x7).toNat =
        right[count]?.getD 0 := by
  have read (base : Reg) (sign : Bool) (digits : List Nat)
      (stored : Stores state (state.getReg base) sign digits)
      (safe : SlotSafe (state.getReg base))
      (separate : SlotsDisjoint (state.getReg base) (state.getReg .x16))
      (h5 : base ≠ .x5) (h6 : base ≠ .x6) (h7 : base ≠ .x7)
      (h8 : base ≠ .x8) (h22 : base ≠ .x22) (h23 : base ≠ .x23)
      (within : count < digits.length) :
      ((loopState addition state count).getMem
        ((loopState addition state count).getReg base +
          ((loopState addition state count).getReg .x22 <<< 3) + 16)).toNat =
        digits[count] := by
    rw [loopState_preserves_register addition state count base h5 h6 h7 h8 h22 h23,
      loopState_counter, counter, zero_plus, counter_shift _ (by omega)]
    have address : state.getReg base + BitVec.ofNat 64 (8 * count) + 16 =
        wordAddress (state.getReg base) (16 + 8 * count) := by
      unfold wordAddress
      rw [BitVec.ofNat_add]
      change _ + _ + 16#64 = _ + (16#64 + _)
      ac_rfl
    rw [address, loopState_source_frame addition state count 0 (by omega) counter
      _ safe destSafe separate (16 + 8 * count) (by omega)]
    have cell := stored.2.2.2.2.2.2 ⟨count, within⟩
    change state.getMem (wordAddress (state.getReg base) (16 + 8 * count)) =
      BitVec.ofNat 64 digits[count] at cell
    rw [cell, word_nat]
    have small := stored.2.2.2.1 digits[count] (List.getElem_mem _)
    norm_num [limbBase] at small ⊢
    omega
  have leftPresent := loopState_input_present addition state count true left.length
    (by omega) leftStored.2.2.1 counter leftLength
  have rightPresent := loopState_input_present addition state count false right.length
    (by omega) rightStored.2.2.1 counter rightLength
  rw [inputsEnd_left, inputsEnd_right, leftPresent, rightPresent]
  constructor
  · by_cases within : count < left.length
    · have value := read .x17 leftSign left leftStored leftSafe leftDisjoint
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) within
      cases addition <;> simpa [within, List.getElem?_eq_getElem] using value
    · have add : addition = true := by cases addition <;> simp_all
      simp [add, within, List.getElem?_eq_none (by omega : left.length ≤ count)]
  · by_cases within : count < right.length
    · have value := read .x18 rightSign right rightStored rightSafe rightDisjoint
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) within
      simpa [within, List.getElem?_eq_getElem] using value
    · simp [within, List.getElem?_eq_none (by omega : right.length ≤ count)]

end HermiteSVP.RiscvCandidate.ProgramAddSub
