import RiscvCandidate.ProgramAddSubBody
import RiscvCandidate.ProgramFrameSpec

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramAddSubFrame ProgramFrame144

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def SlotFrameDisjoint (state : State) (address : BitVec 64) : Prop :=
  RegionsDisjoint address 4096 (frameBase state) 144

def OutsideFrame (state : State) (address : BitVec 64) : Prop :=
  ∀ i < 17, address ≠ wordAddress (frameBase state) (8 * i)

theorem returnEnd_getMem (state : State) (address : BitVec 64) :
    (returnEnd state).getMem address = state.getMem address :=
  congrFun (returnEnd_memory state) address

theorem saveEnd_source_word (state : State) (source : BitVec 64)
    (sourceSafe : SlotSafe source) (frameSafe : RegionSafe (frameBase state) 144)
    (separate : SlotFrameDisjoint state source) (offset : Nat) (inside : offset < 4096) :
    (saveEnd state).getMem (wordAddress source offset) = state.getMem (wordAddress source offset) := by
  apply saveEnd_memory_frame
  intro i hi
  exact wordAddress_separate sourceSafe frameSafe separate offset (8 * i) inside (by omega)

theorem saveEnd_source_stores (state : State) (source : BitVec 64) (negative : Bool)
    (digits : List Nat) (stored : Stores state source negative digits)
    (sourceSafe : SlotSafe source) (frameSafe : RegionSafe (frameBase state) 144)
    (separate : SlotFrameDisjoint state source) :
    Stores (saveEnd state) source negative digits := by
  have memory := saveEnd_source_word state source sourceSafe frameSafe separate
  refine ⟨?_, ?_, stored.2.2.1, stored.2.2.2.1, stored.2.2.2.2.1,
    stored.2.2.2.2.2.1, ?_⟩
  · have sign := memory 0 (by decide)
    have sign' : (saveEnd state).getMem source = state.getMem source := by
      simpa [wordAddress] using sign
    exact sign'.trans stored.1
  · exact (memory 8 (by decide)).trans stored.2.1
  · intro i
    have inside : 16 + 8 * i.val < 4096 := by
      have bound : digits.length ≤ 256 := stored.2.2.1
      omega
    exact (memory (16 + 8 * i.val) inside).trans (stored.2.2.2.2.2.2 i)

def CallResult (start finish : State) (value : Int) (maximumLength : Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x10) outSign outDigits ∧
    signedLimbValue outSign outDigits = value ∧ outDigits.length ≤ maximumLength + 1) ∧
  finish.pc = start.getReg .x1 &&& ~~~(1 : BitVec 64) ∧
  finish.getReg .x2 = start.getReg .x2 ∧
  (∀ i : Fin 17, finish.getReg (savedReg i.val) = start.getReg (savedReg i.val)) ∧
  (∀ address, OutsideSlot address (start.getReg .x10) → OutsideFrame start address →
    finish.getMem address = start.getMem address)

/-- Complete the shared signed operation beginning at its real stack prologue.
The only mutable memory is the destination integer slot and this call's saved
stack words. All saved registers, the stack pointer, and return address survive. -/
theorem run_signed (state : State) (leftSign rightSign subtract : Bool) (left right : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 590))
    (flip : state.getReg .x13 = signWord subtract)
    (leftStored : Stores state (state.getReg .x11) leftSign left)
    (rightStored : Stores state (state.getReg .x12) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.length < 256) (rightBound : right.length < 256)
    (frameSafe : RegionSafe (frameBase state) 144)
    (leftFrame : SlotFrameDisjoint state (state.getReg .x11))
    (rightFrame : SlotFrameDisjoint state (state.getReg .x12))
    (destFrame : SlotFrameDisjoint state (state.getReg .x10)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 37 * max left.length right.length + 94 ∧
      CallResult state finish (signedResultValue subtract leftSign rightSign left right)
        (max left.length right.length) := by
  have registers (reg : Reg) (other : reg ≠ .x2) :
      (saveEnd state).getReg reg = state.getReg reg := saveEnd_registers state reg other
  have first : Stores (saveEnd state) ((saveEnd state).getReg .x11) leftSign left := by
    rw [registers .x11 (by decide)]
    exact saveEnd_source_stores state _ leftSign left leftStored leftSafe frameSafe leftFrame
  have second : Stores (saveEnd state) ((saveEnd state).getReg .x12) rightSign right := by
    rw [registers .x12 (by decide)]
    exact saveEnd_source_stores state _ rightSign right rightStored rightSafe frameSafe rightFrame
  obtain ⟨current, bodySteps, bodyRun, bodyBudget, result⟩ :=
    run_body (saveEnd state) leftSign rightSign subtract left right
      (by rw [saveEnd_pc, pc]; rfl) ((registers .x13 (by decide)).trans flip) first second
      (by rw [registers .x11 (by decide)]; exact leftSafe)
      (by rw [registers .x12 (by decide)]; exact rightSafe)
      (by rw [registers .x10 (by decide)]; exact destSafe)
      (by rw [registers .x11 (by decide), registers .x10 (by decide)]; exact leftDisjoint)
      (by rw [registers .x12 (by decide), registers .x10 (by decide)]; exact rightDisjoint)
      leftBound rightBound
  have intact : Intact state current := by
    refine ⟨result.2.2.1.trans (saveEnd_sp state), ?_⟩
    intro i
    rw [result.2.2.2 _ ?_, saveEnd_saved state frameSafe i]
    rw [registers .x10 (by decide)]
    intro offset inside
    exact Ne.symm (wordAddress_separate destSafe frameSafe destFrame
      offset (8 * i.val) inside (by omega))
  refine ⟨returnEnd current, 18 + bodySteps + 19,
    run_framed state current 590 688 bodySteps bodySteps (Or.inl rfl) (Or.inl rfl)
      pc result.2.1 frameSafe intact bodyRun, by omega,
    ?_, intact_return_pc state current intact, intact_return_sp state current intact,
    intact_return_saved state current intact, ?_⟩
  · obtain ⟨outSign, outDigits, stored, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value, length⟩
    simpa only [Stores, returnEnd_getMem, registers .x10 (by decide)] using stored
  · intro address outside frame
    rw [returnEnd_getMem, result.2.2.2 address ?_, saveEnd_memory_frame state address frame]
    rwa [registers .x10 (by decide)]

end HermiteSVP.RiscvCandidate.ProgramAddSub
