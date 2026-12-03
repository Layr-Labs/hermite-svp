import RiscvCandidate.ProgramAddSubCall
import RiscvCandidate.AddSubWideRun

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize ProgramAddSubFrame ProgramFrame144

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def entryIndex (subtract : Bool) : Nat := if subtract then 588 else 586
def entryInstructions (subtract : Bool) : List Instr :=
  [.ADDI .x13 .x0 (if subtract then 1 else 0), .JAL .x0 (if subtract then 4492 else 4500)]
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
    (entryEnd subtract state).pc = BitVec.ofNat 64 (4096 + 4 * 1712) := by
  cases subtract <;> simp [entryEnd, entryInstructions, entryIndex, execInstrBr,
    MachineState.setPC, pc, signExtend21]

theorem entryEnd_frameBase (subtract : Bool) (state : State) :
    frameBase (entryEnd subtract state) = frameBase state := by
  unfold frameBase
  rw [entryEnd_registers subtract state .x2 (by decide)]

/-- Worst-case cycles of one ADD/SUB call over operands of at most `m` limbs:
the two entry instructions (the jump goes straight to 1712) and the frame-free `addsub64` block. -/
def callCycles (m : Nat) : Nat := 16 * m + 46

/-- The delivered ADD/SUB entry points implement exact signed integer addition
and subtraction, with all instruction and memory checks in the protected RV64
executor. The entry sets `x13` to the subtraction flag and jumps through 590
into the `addsub64` block, which works on the operand slots directly. -/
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
      steps ≤ callCycles (max left.length right.length) ∧
      CallResult state finish (signedResultValue subtract leftSign rightSign left right)
        (max left.length right.length) := by
  have registers := entryEnd_registers subtract state
  let e := entryEnd subtract state
  have run1 := run_entry subtract state pc
  let j := e
  have pcJ : j.pc = BitVec.ofNat 64 (4096 + 4 * 1712) := entryEnd_pc subtract state pc
  have regJ : ∀ reg, reg ≠ .x13 → j.getReg reg = state.getReg reg := fun reg h => registers reg h
  have memJ : ∀ a, j.getMem a = state.getMem a := fun a => entryEnd_memory subtract state a
  obtain ⟨finish, steps, run3, bound, out⟩ :=
    AddSubWide.run_addsub64 j (state.getReg .x10) (state.getReg .x11) (state.getReg .x12) subtract
      leftSign rightSign left right destSafe leftSafe rightSafe leftDisjoint rightDisjoint
      (MulWide.stores_congr memJ _ _ _ leftStored) (MulWide.stores_congr memJ _ _ _ rightStored)
      leftBound rightBound pcJ (regJ .x10 (by decide)) (regJ .x11 (by decide)) (regJ .x12 (by decide))
      (by rw [entryEnd_flip]; rfl)
  obtain ⟨stored, opc, oregs, omem⟩ := out
  refine ⟨finish, 2 + steps, run1.thenDo run3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold callCycles; unfold AddSubWide.addsubCycles at bound; omega
  · exact stored
  · rw [opc, regJ .x1 (by decide)]; rfl
  · rw [oregs .x2 (by simp [MulWide.MulScratch]), regJ .x2 (by decide)]
  · intro i
    have h : ¬ MulWide.MulScratch (savedReg i.val) := by
      fin_cases i <;> simp [MulWide.MulScratch, savedReg, savedRegisters]
    rw [oregs _ h, regJ _ (by fin_cases i <;> decide)]
  · intro address outside _
    rw [omem address outside, memJ]

/-- The `addsub64` block entered directly at word 1712 with the subtraction flag already in `x13`. -/
theorem run_direct (state : State) (leftSign rightSign subtract : Bool) (left right : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1712))
    (flag : state.getReg .x13 = signWord subtract)
    (leftStored : Stores state (state.getReg .x11) leftSign left)
    (rightStored : Stores state (state.getReg .x12) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.length < 256) (rightBound : right.length < 256) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps + 2 ≤ callCycles (max left.length right.length) ∧
      CallResult state finish (signedResultValue subtract leftSign rightSign left right)
        (max left.length right.length) := by
  obtain ⟨finish, steps, run3, bound, out⟩ :=
    AddSubWide.run_addsub64 state (state.getReg .x10) (state.getReg .x11) (state.getReg .x12) subtract
      leftSign rightSign left right destSafe leftSafe rightSafe leftDisjoint rightDisjoint
      leftStored rightStored leftBound rightBound pc rfl rfl rfl
      (by rw [flag]; rfl)
  obtain ⟨stored, opc, oregs, omem⟩ := out
  refine ⟨finish, steps, run3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold callCycles; unfold AddSubWide.addsubCycles at bound; omega
  · exact stored
  · rw [opc]; rfl
  · rw [oregs .x2 (by simp [MulWide.MulScratch])]
  · intro i
    have h : ¬ MulWide.MulScratch (savedReg i.val) := by
      fin_cases i <;> simp [MulWide.MulScratch, savedReg, savedRegisters]
    rw [oregs _ h]
  · intro address outside _
    rw [omem address outside]

theorem callCycles_le (m : Nat) : callCycles m ≤ 37 * m + 96 := by unfold callCycles; omega

attribute [irreducible] entryEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
