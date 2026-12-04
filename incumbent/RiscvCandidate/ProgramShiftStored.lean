import RiscvCandidate.ProgramShiftSpec

/-! The public unsigned shift contract, with canonical integer storage. -/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem shiftedDigits_get_low (digits : List Nat) (carry i : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2) (inside : i < digits.length) :
    (shiftedDigits digits carry)[i]'(by
      rw [shiftedDigits_length digits carry valid bit]
      omega) =
      (shiftLimbs digits carry).1[i]'(by
        rw [(shiftLimbs_correct digits carry valid bit).2.1]
        exact inside) := by
  apply List.getElem_append_left

theorem shiftedDigits_get_high (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2)
    (nonzero : (shiftLimbs digits carry).2 ≠ 0) :
    (shiftedDigits digits carry)[digits.length]'(by
      rw [shiftedDigits_length digits carry valid bit, if_neg nonzero]
      omega) = (shiftLimbs digits carry).2 := by
  simp only [shiftedDigits, if_neg nonzero]
  have length := (shiftLimbs_correct digits carry valid bit).2.1
  rw [List.getElem_append_right (by omega)]
  simp only [length, Nat.sub_self, List.getElem_cons_zero]

theorem loopEnd_carry_zero (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    (loopEnd state digits.length).getReg .x6 = 0 ↔
      (shiftLimbs digits (state.getReg .x11).toNat).2 = 0 := by
  have carry := (loopEnd_correct state false digits stored bit slot stack disjoint).2
  constructor
  · intro zero
    rw [← carry, zero]
    rfl
  · intro zero
    apply BitVec.eq_of_toNat_eq
    rw [carry, zero]
    rfl

theorem shiftEnd_headers (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (room : digits.length < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    (shiftEnd state digits.length).getMem (state.getReg .x10) = 0 ∧
      (shiftEnd state digits.length).getMem (state.getReg .x10 + 8) =
        BitVec.ofNat 64 (shiftedDigits digits (state.getReg .x11).toNat).length := by
  have outside := stack_separate state slot stack disjoint 8 (by decide)
  have oldHeaders := loopEnd_headers state false digits stored slot stack disjoint
  have headersDistinct : state.getReg .x10 ≠ state.getReg .x10 + 8 := by
    have distinct := (wordAddress_injective slot 0 8 (by decide) (by decide)).not.mpr
      (by decide : (0 : Nat) ≠ 8)
    simpa [wordAddress] using distinct
  have signNotLimb : state.getReg .x10 ≠ limbAddress (state.getReg .x10) digits.length := by
    simpa [wordAddress] using header_ne_limb _ slot 0 (Or.inl rfl) digits.length room
  have lengthNotLimb := header_ne_limb _ slot 8 (Or.inr rfl) digits.length room
  have zeroIff := loopEnd_carry_zero state digits stored bit slot stack disjoint
  constructor
  · rw [shiftEnd, returnEnd_getMem, preReturn_memory state digits.length _ outside]
    simp only [if_neg headersDistinct, if_neg signNotLimb, oldHeaders.1,
      Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  · rw [shiftEnd, returnEnd_getMem, preReturn_memory state digits.length _ outside,
      if_pos rfl, shiftedDigits_length digits _ stored.2.2.2.1 bit]
    by_cases zero : (loopEnd state digits.length).getReg .x6 = 0
    · rw [if_pos zero, if_pos (zeroIff.mp zero), Nat.add_zero, oldHeaders.2]
    · rw [if_neg zero, if_neg (fun h => zero (zeroIff.mpr h)), stored.2.1]
      change BitVec.ofNat 64 digits.length + BitVec.ofNat 64 1 =
        BitVec.ofNat 64 (digits.length + 1)
      rw [← BitVec.ofNat_add]

theorem loopEnd_digit_value (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) (i : Nat) (inside : i < digits.length) :
    ((loopEnd state digits.length).getMem (limbAddress (state.getReg .x10) i)).toNat =
      (shiftLimbs digits (state.getReg .x11).toNat).1[i]'(by
        rw [(shiftLimbs_correct digits _ stored.2.2.2.1 bit).2.1]
        exact inside) := by
  have equality := (loopEnd_correct state false digits stored bit slot stack disjoint).1
  have cell := readDigits_get (loopEnd state digits.length)
    (state.getReg .x10 + 16) digits.length i inside
  simp only [limb_offset, equality] at cell
  exact cell.symm

theorem shiftEnd_low_digit (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (room : digits.length < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) (i : Nat) (inside : i < digits.length) :
    (shiftEnd state digits.length).getMem (limbAddress (state.getReg .x10) i) =
      BitVec.ofNat 64 ((shiftedDigits digits (state.getReg .x11).toNat)[i]'(by
        rw [shiftedDigits_length digits _ stored.2.2.2.1 bit]
        omega)) := by
  have outside := stack_separate state slot stack disjoint 8 (by decide)
  have notHeader : limbAddress (state.getReg .x10) i ≠ state.getReg .x10 + 8 :=
    Ne.symm (header_ne_limb _ slot 8 (Or.inr rfl) i (by omega))
  have notAppend : limbAddress (state.getReg .x10) i ≠
      limbAddress (state.getReg .x10) digits.length :=
    slotLimb_distinct slot i digits.length (by change i < 256; omega) room (by omega)
  rw [shiftEnd, returnEnd_getMem, preReturn_memory state digits.length _ outside,
    if_neg notHeader, if_neg notAppend]
  have unchanged : (if (loopEnd state digits.length).getReg .x6 = 0 then
      (loopEnd state digits.length).getMem (limbAddress (state.getReg .x10) i)
      else (loopEnd state digits.length).getMem (limbAddress (state.getReg .x10) i)) =
      (loopEnd state digits.length).getMem (limbAddress (state.getReg .x10) i) := by simp
  rw [unchanged, shiftedDigits_get_low digits _ i stored.2.2.2.1 bit inside]
  apply BitVec.eq_of_toNat_eq
  rw [loopEnd_digit_value state digits stored bit slot stack disjoint i inside,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have valid := (shiftLimbs_correct digits _ stored.2.2.2.1 bit).1
  have bounded := valid _ (List.getElem_mem (by
    rw [(shiftLimbs_correct digits _ stored.2.2.2.1 bit).2.1]
    exact inside))
  change _ < 2 ^ 64
  change _ < 2 ^ 32 at bounded
  omega

theorem shiftEnd_high_digit (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (room : digits.length < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48)
    (nonzero : (shiftLimbs digits (state.getReg .x11).toNat).2 ≠ 0) :
    (shiftEnd state digits.length).getMem (limbAddress (state.getReg .x10) digits.length) =
      BitVec.ofNat 64 (shiftLimbs digits (state.getReg .x11).toNat).2 := by
  have outside := stack_separate state slot stack disjoint 8 (by decide)
  have notHeader : limbAddress (state.getReg .x10) digits.length ≠ state.getReg .x10 + 8 :=
    Ne.symm (header_ne_limb _ slot 8 (Or.inr rfl) digits.length room)
  have nonzeroWord : (loopEnd state digits.length).getReg .x6 ≠ 0 :=
    fun h => nonzero ((loopEnd_carry_zero state digits stored bit slot stack disjoint).mp h)
  rw [shiftEnd, returnEnd_getMem, preReturn_memory state digits.length _ outside,
    if_neg nonzeroWord, if_neg notHeader, if_pos rfl]
  apply BitVec.eq_of_toNat_eq
  rw [(loopEnd_correct state false digits stored bit slot stack disjoint).2,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have bounded := (shiftLimbs_correct digits _ stored.2.2.2.1 bit).2.2.1
  omega

theorem shiftEnd_stores (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) false digits)
    (bit : (state.getReg .x11).toNat < 2)
    (room : digits.length < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    Stores (shiftEnd state digits.length) (state.getReg .x10) false
      (shiftedDigits digits (state.getReg .x11).toNat) := by
  have valid := stored.2.2.2.1
  have length := shiftedDigits_length digits _ valid bit
  have headers := shiftEnd_headers state digits stored bit room slot stack disjoint
  refine ⟨headers.1, headers.2, ?_, shiftedDigits_valid digits _ valid bit, ?_,
    shiftedDigits_canonical digits _ valid bit stored.2.2.2.2.2.1, ?_⟩
  · change (shiftedDigits digits (state.getReg .x11).toNat).length ≤ 256
    rw [length]
    split <;> omega
  · intro _
    rfl
  · intro i
    by_cases low : i.val < digits.length
    · exact shiftEnd_low_digit state digits stored bit room slot stack disjoint i.val low
    · have nonzero : (shiftLimbs digits (state.getReg .x11).toNat).2 ≠ 0 := by
        intro zero
        have inside := i.isLt
        simp only [length, if_pos zero, Nat.add_zero] at inside
        omega
      have index : i.val = digits.length := by
        have inside := i.isLt
        simp only [length, if_neg nonzero] at inside
        omega
      have output := shiftEnd_high_digit state digits stored bit room slot stack disjoint nonzero
      simpa [index, shiftedDigits_get_high digits _ valid bit nonzero] using output

theorem run_shift_stored (state : State) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.shift_oneIndex))
    (stored : Stores state (state.getReg .x10) false digits)
    (room : digits.length < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    Runs Program.image state (shiftEnd state digits.length)
      (shiftCycles state digits.length) (shiftCycles state digits.length) :=
  run_shift state digits.length pc stored.2.1 room slot stack disjoint

theorem shiftEnd_memory_frame (state : State) (count : Nat) (address : BitVec 64)
    (header : address ≠ state.getReg .x10 + 8)
    (digits : ∀ i ≤ count, address ≠ limbAddress (state.getReg .x10) i)
    (stack : ∀ i : Fin 6,
      address ≠ frameBase state + BitVec.ofNat 64 (8 * i.val)) :
    (shiftEnd state count).getMem address = state.getMem address := by
  rw [shiftEnd, returnEnd_getMem, preReturn_memory_frame state count address header digits,
    entryEnd_memory_frame state address stack]

end HermiteSVP.RiscvCandidate.ProgramShift
