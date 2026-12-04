import RiscvCandidate.ProgramDivLoop

/-! The division call uses its saved 144-byte frame and one nested 144-byte
arithmetic frame. Read-only operand slots may alias each other. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

inductive CallSlot | quotient | numerator | divisor | remainder | scratch | one
  deriving DecidableEq

def callAddress (state : State) : CallSlot → Word
  | .quotient => state.getReg .x10
  | .numerator => state.getReg .x11
  | .divisor => state.getReg .x12
  | .remainder => remainderAddress
  | .scratch => scratchAddress
  | .one => oneAddress

def CallSlot.written : CallSlot → Prop
  | .quotient | .remainder | .scratch => True
  | _ => False

def callFrameBase (state : State) : Word := state.getReg .x2 + signExtend12 (-288)

structure CallLayout (state : State) : Prop where
  safe : ∀ slot, SlotSafe (callAddress state slot)
  separate : ∀ first second, first.written → first ≠ second →
    SlotsDisjoint (callAddress state first) (callAddress state second)
  stackSafe : RegionSafe (callFrameBase state) 288
  stack : ∀ slot, RegionsDisjoint (callAddress state slot) 4096 (callFrameBase state) 288

abbrev OutsideCallStack (state : State) (address : Word) : Prop :=
  Outside address (callFrameBase state) 288

theorem outerFrame_address (state : State) (offset : Nat) :
    wordAddress (ProgramFrame144.frameBase state) offset =
      wordAddress (callFrameBase state) (144 + offset) := by
  simp only [wordAddress, ProgramFrame144.frameBase, callFrameBase,
    BitVec.ofNat_add, BitVec.add_assoc]
  congr 1
  rw [← BitVec.add_assoc]
  rfl

theorem CallLayout.outerSafe (state : State) (layout : CallLayout state) :
    RegionSafe (ProgramFrame144.frameBase state) 144 := by
  have frame : ProgramFrame144.frameBase state = wordAddress (callFrameBase state) 144 := by
    simpa [wordAddress] using outerFrame_address state 0
  rw [frame]
  have value := wordAddress_toNat layout.stackSafe 144 (by decide)
  constructor
  · rw [value]
    simp [Nat.add_mod, layout.stackSafe.1]
  · rw [value]
    have bounded := layout.stackSafe.2
    omega

theorem CallLayout.innerSafe (state : State) (layout : CallLayout state) :
    RegionSafe (callFrameBase state) 144 := by
  exact ⟨layout.stackSafe.1, by have := layout.stackSafe.2; omega⟩

theorem CallLayout.outerSeparate (state : State) (layout : CallLayout state) (slot : CallSlot) :
    RegionsDisjoint (callAddress state slot) 4096 (ProgramFrame144.frameBase state) 144 := by
  have frame : ProgramFrame144.frameBase state = wordAddress (callFrameBase state) 144 := by
    simpa [wordAddress] using outerFrame_address state 0
  have value := wordAddress_toNat layout.stackSafe 144 (by decide)
  rw [RegionsDisjoint, frame, value]
  rcases layout.stack slot with left | right <;> omega

theorem CallLayout.innerSeparate (state : State) (layout : CallLayout state) (slot : CallSlot) :
    RegionsDisjoint (callAddress state slot) 4096 (callFrameBase state) 144 := by
  rcases layout.stack slot with left | right
  · exact Or.inl left
  · exact Or.inr (by omega)

theorem nestedFrame_of_sp (start current : State)
    (sp : current.getReg .x2 = ProgramFrame144.frameBase start) :
    ProgramFrame144.frameBase current = callFrameBase start := by
  simp only [ProgramFrame144.frameBase, sp, callFrameBase, BitVec.add_assoc]
  rfl

theorem outsideOuterFrame (state : State) (address : Word)
    (outside : OutsideCallStack state address) : OutsideStack state address := by
  intro offset inside
  rw [outerFrame_address]
  exact outside (144 + offset) (by omega)

theorem CallLayout.savedOutsideSlot (state : State) (layout : CallLayout state)
    (slot : CallSlot) (i : Fin 17) :
    OutsideSlot (wordAddress (ProgramFrame144.frameBase state) (8 * i.val))
      (callAddress state slot) := by
  rw [outerFrame_address]
  intro offset inside
  exact wordAddress_separate layout.stackSafe (layout.safe slot) (layout.stack slot).symm
    (144 + 8 * i.val) offset (by omega) inside

theorem CallLayout.savedOutsideInner (state : State) (layout : CallLayout state) (i : Fin 17) :
    Outside (wordAddress (ProgramFrame144.frameBase state) (8 * i.val))
      (callFrameBase state) 144 := by
  rw [outerFrame_address]
  intro offset inside equal
  have offsets := (wordAddress_injective layout.stackSafe (144 + 8 * i.val) offset
    (by omega) (by omega)).mp equal
  omega

theorem CallLayout.sourceStored (start finish : State) (layout : CallLayout start)
    (slot : CallSlot) (readOnly : ¬slot.written) (negative : Bool) (digits : List Nat)
    (stored : Stores start (callAddress start slot) negative digits)
    (memory : ∀ address, OutsideSlot address (start.getReg .x10) →
      OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
      OutsideCallStack start address → finish.getMem address = start.getMem address) :
    Stores finish (callAddress start slot) negative digits := by
  have qNe : CallSlot.quotient ≠ slot := by rintro rfl; exact readOnly trivial
  have rNe : CallSlot.remainder ≠ slot := by rintro rfl; exact readOnly trivial
  have sNe : CallSlot.scratch ≠ slot := by rintro rfl; exact readOnly trivial
  apply stores_of_slot_memory start finish _ negative digits stored
  intro offset inside
  apply memory
  · exact outside_of_disjoint (layout.safe slot) (layout.safe .quotient)
      (layout.separate .quotient slot trivial qNe).symm offset inside
  · exact outside_of_disjoint (layout.safe slot) (layout.safe .remainder)
      (layout.separate .remainder slot trivial rNe).symm offset inside
  · exact outside_of_disjoint (layout.safe slot) (layout.safe .scratch)
      (layout.separate .scratch slot trivial sNe).symm offset inside
  · exact outside_of_disjoint (layout.safe slot) layout.stackSafe (layout.stack slot) offset inside

end HermiteSVP.RiscvCandidate.ProgramDiv
