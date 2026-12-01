import RiscvCandidate.ProgramAddSubCall

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize ProgramAddSubFrame ProgramFrame144

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def entryIndex (subtract : Bool) : Nat := if subtract then 588 else 586
def entryInstructions (subtract : Bool) : List Instr :=
  [.ADDI .x13 .x0 (if subtract then 1 else 0), .JAL .x0 (if subtract then 4 else 12)]
def entryEnd (subtract : Bool) (state : State) : State :=
  (entryInstructions subtract).foldl execInstrBr state

theorem run_entry (subtract : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * entryIndex subtract)) :
    Runs Program.image state (entryEnd subtract state) 2 2 := by
  apply run_path (entryInstructions subtract) [entryIndex subtract, entryIndex subtract + 1] state rfl
  · intro i
    cases subtract <;> fin_cases i <;> rfl
  · intro i
    cases subtract <;> fin_cases i <;>
      simp [entryInstructions, entryIndex, execInstrBr, MachineState.setPC, pc]
  · intro i
    cases subtract <;> fin_cases i <;> decide
  · intro i
    cases subtract <;> fin_cases i <;> rfl
  · intro i
    cases subtract <;> fin_cases i <;> rfl

theorem entryEnd_registers (subtract : Bool) (state : State) (reg : Reg) (other : reg ≠ .x13) :
    (entryEnd subtract state).getReg reg = state.getReg reg := by
  simp [entryEnd, entryInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, other]

theorem entryEnd_memory (subtract : Bool) (state : State) (address : BitVec 64) :
    (entryEnd subtract state).getMem address = state.getMem address := by
  simp [entryEnd, entryInstructions, execInstrBr, MachineState.getMem,
    MachineState.setReg, MachineState.setPC]

theorem entryEnd_flip (subtract : Bool) (state : State) :
    (entryEnd subtract state).getReg .x13 = signWord subtract := by
  cases subtract <;> simp [entryEnd, entryInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, signWord, signExtend12]

theorem entryEnd_pc (subtract : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * entryIndex subtract)) :
    (entryEnd subtract state).pc = BitVec.ofNat 64 (4096 + 4 * 590) := by
  cases subtract <;> simp [entryEnd, entryInstructions, entryIndex, execInstrBr,
    MachineState.setPC, pc, signExtend21]

theorem entryEnd_frameBase (subtract : Bool) (state : State) :
    frameBase (entryEnd subtract state) = frameBase state := by
  unfold frameBase
  rw [entryEnd_registers subtract state .x2 (by decide)]

/-- The delivered ADD/SUB entry points implement exact signed integer addition
and subtraction, with all instruction and memory checks in the protected RV64
executor. The worst-case count is independent of the limb contents. -/
theorem run_callable (state : State) (leftSign rightSign subtract : Bool) (left right : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * entryIndex subtract))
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
      steps ≤ 37 * max left.length right.length + 96 ∧
      CallResult state finish (signedResultValue subtract leftSign rightSign left right)
        (max left.length right.length) := by
  have registers := entryEnd_registers subtract state
  have first : Stores (entryEnd subtract state) ((entryEnd subtract state).getReg .x11) leftSign left := by
    rw [registers .x11 (by decide)]
    exact stores_mem_eq state _ _ _ _ leftStored (entryEnd_memory subtract state)
  have second : Stores (entryEnd subtract state) ((entryEnd subtract state).getReg .x12) rightSign right := by
    rw [registers .x12 (by decide)]
    exact stores_mem_eq state _ _ _ _ rightStored (entryEnd_memory subtract state)
  obtain ⟨finish, steps, run, budget, result⟩ :=
    run_signed (entryEnd subtract state) leftSign rightSign subtract left right
      (entryEnd_pc subtract state pc) (entryEnd_flip subtract state) first second
      (by rw [registers .x11 (by decide)]; exact leftSafe)
      (by rw [registers .x12 (by decide)]; exact rightSafe)
      (by rw [registers .x10 (by decide)]; exact destSafe)
      (by rw [registers .x11 (by decide), registers .x10 (by decide)]; exact leftDisjoint)
      (by rw [registers .x12 (by decide), registers .x10 (by decide)]; exact rightDisjoint)
      leftBound rightBound
      (by rw [entryEnd_frameBase]; exact frameSafe)
      (by unfold SlotFrameDisjoint; rw [entryEnd_frameBase, registers .x11 (by decide)]; exact leftFrame)
      (by unfold SlotFrameDisjoint; rw [entryEnd_frameBase, registers .x12 (by decide)]; exact rightFrame)
      (by unfold SlotFrameDisjoint; rw [entryEnd_frameBase, registers .x10 (by decide)]; exact destFrame)
  refine ⟨finish, 2 + steps, (run_entry subtract state pc).thenDo run, by omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, stored, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value, length⟩
    rwa [registers .x10 (by decide)] at stored
  · rw [result.2.1, registers .x1 (by decide)]
  · exact result.2.2.1.trans (registers .x2 (by decide))
  · intro i
    rw [result.2.2.2.1 i, registers (savedReg i.val)]
    fin_cases i <;> decide
  · intro address outside frame
    rw [result.2.2.2.2 address ?_ ?_, entryEnd_memory]
    · rwa [registers .x10 (by decide)]
    · unfold OutsideFrame
      rw [entryEnd_frameBase]
      exact frame

attribute [irreducible] entryEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
