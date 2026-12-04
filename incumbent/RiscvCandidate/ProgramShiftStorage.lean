import RiscvCandidate.ProgramShiftCall

/-! The concrete shift's digit array represents twice its input plus the incoming bit. -/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem readDigits_length (state : State) (pointer : BitVec 64) (count : Nat) :
    (readDigits state pointer count).length = count := by
  induction count generalizing pointer with
  | zero => rfl
  | succ count ih => simp [readDigits, ih]

theorem readDigits_get (state : State) (pointer : BitVec 64) (count i : Nat)
    (inside : i < count) :
    (readDigits state pointer count)[i]'(by simpa [readDigits_length] using inside) =
      (state.getMem (pointer + BitVec.ofNat 64 (8 * i))).toNat := by
  induction count generalizing pointer i with
  | zero => omega
  | succ count ih =>
      cases i with
      | zero => simp [readDigits]
      | succ i =>
          simp only [readDigits, List.getElem_cons_succ]
          rw [ih (pointer + 8) i (by omega)]
          congr 2
          rw [BitVec.add_assoc]
          congr 1
          change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) = _
          rw [← BitVec.ofNat_add]
          congr 1
          omega

theorem entryEnd_slot_memory (state : State)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48)
    (offset : Nat) (inside : offset < Program.integerBytes) :
    (entryEnd state).getMem (wordAddress (state.getReg .x10) offset) =
      state.getMem (wordAddress (state.getReg .x10) offset) :=
  entryEnd_memory_frame state _ (stack_separate state slot stack disjoint offset inside)

theorem entryEnd_readDigits (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) negative digits)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    readDigits (entryEnd state) ((entryEnd state).getReg .x19) digits.length = digits := by
  have bounded : digits.length ≤ 256 := stored.2.2.1
  apply List.ext_getElem
  · exact readDigits_length _ _ _
  · intro i left right
    rw [readDigits_get _ _ _ i (by simpa [readDigits_length] using left),
      (entryEnd_registers state).2.2.2.2, limb_offset]
    have frame := entryEnd_slot_memory state slot stack disjoint (16 + 8 * i)
      (by change 16 + 8 * i < 4096; omega)
    change (entryEnd state).getMem (limbAddress (state.getReg .x10) i) =
      state.getMem (limbAddress (state.getReg .x10) i) at frame
    rw [frame, stored.2.2.2.2.2.2 ⟨i, right⟩]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have bound := stored.2.2.2.1 digits[i] (List.getElem_mem right)
    change digits[i] < 2 ^ 64
    change digits[i] < 2 ^ 32 at bound
    omega

theorem loopEnd_correct (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) negative digits)
    (bit : (state.getReg .x11).toNat < 2)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    readDigits (loopEnd state digits.length) (state.getReg .x10 + 16) digits.length =
        (shiftLimbs digits (state.getReg .x11).toNat).1 ∧
      ((loopEnd state digits.length).getReg .x6).toNat =
        (shiftLimbs digits (state.getReg .x11).toNat).2 := by
  have bounded : digits.length ≤ 256 := stored.2.2.1
  have cells (i : Nat) (inside : i < digits.length) :
      (entryEnd state).getMem ((entryEnd state).getReg .x19 + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 digits[i] := by
    rw [(entryEnd_registers state).2.2.2.2, limb_offset]
    have frame := entryEnd_slot_memory state slot stack disjoint (16 + 8 * i)
      (by change 16 + 8 * i < 4096; omega)
    change (entryEnd state).getMem (limbAddress (state.getReg .x10) i) =
      state.getMem (limbAddress (state.getReg .x10) i) at frame
    rw [frame]
    exact stored.2.2.2.2.2.2 ⟨i, inside⟩
  have correctness := iterate_correct digits.length (entryEnd state)
    (by rw [(entryEnd_registers state).2.2.1]; exact bit)
    (fun i hi => by
      rw [cells i hi]
      have bound := stored.2.2.2.1 digits[i] (List.getElem_mem hi)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        change digits[i] < 2 ^ 32 at bound
        omega)]
      exact bound)
    (fun i hi j hj different => by
      rw [(entryEnd_registers state).2.2.2.2, limb_offset, limb_offset]
      exact slotLimb_distinct slot i j (by change i < 256; omega)
        (by change j < 256; omega) different)
  rw [entryEnd_readDigits state negative digits stored slot stack disjoint,
    (entryEnd_registers state).2.2.1, (entryEnd_registers state).2.2.2.2] at correctness
  exact correctness

theorem loopEnd_carry_bound (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) negative digits)
    (bit : (state.getReg .x11).toNat < 2)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    ((loopEnd state digits.length).getReg .x6).toNat < 2 := by
  rw [(loopEnd_correct state negative digits stored bit slot stack disjoint).2]
  exact (shiftLimbs_correct digits _ stored.2.2.2.1 bit).2.2.1

theorem loopEnd_memory_frame (state : State) (count : Nat) (address : BitVec 64)
    (outside : ∀ i < count, address ≠ limbAddress (state.getReg .x10) i) :
    (loopEnd state count).getMem address = (entryEnd state).getMem address := by
  apply iterate_memory_frame
  intro i hi
  rw [(entryEnd_registers state).2.2.2.2, limb_offset]
  exact outside i hi

theorem exitEnd_getMem (state : State) (address : BitVec 64) :
    (exitEnd state).getMem address = state.getMem address := by
  change (exitEnd state).mem address = state.mem address
  rw [exitEnd_memory]

theorem returnEnd_getMem (state : State) (address : BitVec 64) :
    (returnEnd state).getMem address = state.getMem address := by
  change (returnEnd state).mem address = state.mem address
  rw [returnEnd_memory]

theorem preReturn_memory (state : State) (count : Nat) (address : BitVec 64)
    (outside : ∀ i : Fin 6, state.getReg .x10 + 8 ≠
      frameBase state + BitVec.ofNat 64 (8 * i.val)) :
    (preReturn state count).getMem address =
      if (loopEnd state count).getReg .x6 = 0 then (loopEnd state count).getMem address
      else if address = state.getReg .x10 + 8 then state.getMem (state.getReg .x10 + 8) + 1
      else if address = limbAddress (state.getReg .x10) count then
        (loopEnd state count).getReg .x6
      else (loopEnd state count).getMem address := by
  rw [preReturn, finishEnd_memory, exitEnd_registers, exitEnd_registers,
    exitEnd_registers, exitEnd_registers, loopEnd_base, loopEnd_length state count outside,
    loopEnd_pointer, exitEnd_getMem]

end HermiteSVP.RiscvCandidate.ProgramShift
