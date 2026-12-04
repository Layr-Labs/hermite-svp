import RiscvCandidate.ProgramShiftStorage

/-! Storage, return address and register preservation for `shift_one`. -/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem header_ne_limb (base : BitVec 64) (safe : SlotSafe base)
    (offset : Nat) (header : offset = 0 ∨ offset = 8)
    (index : Nat) (bounded : index < 256) :
    wordAddress base offset ≠ limbAddress base index := by
  intro equal
  have offsets := (wordAddress_injective safe offset (16 + 8 * index)
    (by rcases header with rfl | rfl <;> decide)
    (by change 16 + 8 * index ≤ 4096; omega)).mp equal
  rcases header with rfl | rfl <;> omega

theorem preReturn_memory_frame (state : State) (count : Nat) (address : BitVec 64)
    (header : address ≠ state.getReg .x10 + 8)
    (digits : ∀ i ≤ count, address ≠ limbAddress (state.getReg .x10) i) :
    (preReturn state count).getMem address = (entryEnd state).getMem address := by
  rw [preReturn, finishEnd_memory]
  simp only [exitEnd_registers, loopEnd_base, loopEnd_pointer, if_neg header,
    if_neg (digits count le_rfl), exitEnd_getMem]
  split <;> exact loopEnd_memory_frame state count address (fun i hi => digits i (by omega))

theorem preReturn_saved (state : State) (count : Nat) (room : count < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) (i : Fin 6) :
    (preReturn state count).getMem (frameBase state + BitVec.ofNat 64 (8 * i.val)) =
      state.getReg (savedRegisters[i.val]'(by simp [savedRegisters])) := by
  rw [preReturn_memory_frame state count _
    (Ne.symm (stack_separate state slot stack disjoint 8 (by decide) i))
    (fun j hj => Ne.symm (stack_separate state slot stack disjoint (16 + 8 * j)
      (by change 16 + 8 * j < 4096; omega) i))]
  exact entryEnd_saved state i

theorem shiftEnd_pc (state : State) (count : Nat) (room : count < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    (shiftEnd state count).pc = state.getReg .x1 &&& ~~~(1 : BitVec 64) := by
  rw [shiftEnd, returnEnd_pc, preReturn_stack]
  have saved := preReturn_saved state count room slot stack disjoint ⟨0, by decide⟩
  simpa [savedRegisters] using congrArg (fun value => value &&& ~~~(1 : BitVec 64)) saved

theorem shiftEnd_saved (state : State) (count : Nat) (room : count < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) (i : Fin 6) :
    (shiftEnd state count).getReg (savedRegisters[i.val]'(by simp [savedRegisters])) =
      state.getReg (savedRegisters[i.val]'(by simp [savedRegisters])) := by
  rw [shiftEnd, returnEnd_saved, preReturn_stack]
  exact preReturn_saved state count room slot stack disjoint i

theorem shiftEnd_stack (state : State) (count : Nat) :
    (shiftEnd state count).getReg .x2 = state.getReg .x2 := by
  rw [shiftEnd, returnEnd_stack, preReturn_stack]
  simp [frameBase, signExtend12, BitVec.add_assoc]

theorem shiftEnd_register_frame (state : State) (count : Nat) (reg : Reg)
    (h1 : reg ≠ .x1) (h2 : reg ≠ .x2)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11)
    (h16 : reg ≠ .x16) (h17 : reg ≠ .x17)
    (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) (h20 : reg ≠ .x20) :
    (shiftEnd state count).getReg reg = state.getReg reg := by
  rw [shiftEnd, returnEnd_register_frame _ reg h1 h2 h16 h17 h18 h19 h20,
    preReturn, finishEnd_register_frame _ reg h5 h17, exitEnd_registers,
    loopEnd_register_frame _ count reg h5 h6 h7 h10 h11 h18 h19,
    entryEnd_register_frame _ reg h2 h6 h16 h17 h18 h19]

theorem shiftEnd_registers (state : State) (count : Nat) (room : count < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) :
    (shiftEnd state count).getReg reg = state.getReg reg := by
  have saved := shiftEnd_saved state count room slot stack disjoint
  cases reg <;> try contradiction
  all_goals first
    | exact shiftEnd_stack state count
    | exact saved ⟨0, by decide⟩
    | exact saved ⟨1, by decide⟩
    | exact saved ⟨2, by decide⟩
    | exact saved ⟨3, by decide⟩
    | exact saved ⟨4, by decide⟩
    | exact saved ⟨5, by decide⟩
    | exact shiftEnd_register_frame state count _ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)

theorem loopEnd_headers (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x10) negative digits)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    (loopEnd state digits.length).getMem (state.getReg .x10) = (if negative then 1 else 0) ∧
      (loopEnd state digits.length).getMem (state.getReg .x10 + 8) =
        BitVec.ofNat 64 digits.length := by
  have bounded : digits.length ≤ 256 := stored.2.2.1
  have header (offset : Nat) (isHeader : offset = 0 ∨ offset = 8) :
      (loopEnd state digits.length).getMem (wordAddress (state.getReg .x10) offset) =
        state.getMem (wordAddress (state.getReg .x10) offset) := by
    rw [loopEnd_memory_frame state digits.length _
      (fun i hi => header_ne_limb _ slot offset isHeader i (by omega))]
    exact entryEnd_slot_memory state slot stack disjoint offset
      (by rcases isHeader with rfl | rfl <;> decide)
  constructor
  · have h := header 0 (Or.inl rfl)
    simpa [wordAddress, stored.1] using h
  · exact (header 8 (Or.inr rfl)).trans stored.2.1

end HermiteSVP.RiscvCandidate.ProgramShift
