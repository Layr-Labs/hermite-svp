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

end HermiteSVP.RiscvCandidate.ProgramAddSub
