import RiscvCandidate.ProgramAddSubOutput
import RiscvCandidate.ProgramNormalize
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def doneIndex (addition : Bool) : Nat := if addition then 674 else 643
def headerIndex (addition : Bool) : Nat := if addition then 681 else 643
def headerLength (addition : Bool) : Reg := if addition then .x24 else .x20

def exitEnd (addition : Bool) (state : State) : State :=
  execInstrBr state (.BGEU .x22 (digitLimit addition) (digitExitOffset addition))

theorem run_exit (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (finished : state.getReg .x22 = state.getReg (digitLimit addition)) :
    Runs Program.image state (exitEnd addition state) 1 1 := by
  apply Runs.ordinary (instruction :=
    .base (.BGEU .x22 (digitLimit addition) (digitExitOffset addition)))
  · apply fetch_fast Program.image state (digitLoopIndex addition)
    · cases addition <;> decide
    · exact pc
    · cases addition <;> rfl
  · rfl

theorem exitEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (finished : state.getReg .x22 = state.getReg (digitLimit addition)) :
    (exitEnd addition state).pc = BitVec.ofNat 64 (4096 + 4 * doneIndex addition) := by
  have same : BitVec.ult (state.getReg .x22) (state.getReg (digitLimit addition)) = false := by
    rw [finished]
    simp [BitVec.ult]
  cases addition <;> simp [exitEnd, execInstrBr, same, digitLimit, digitExitOffset,
    digitLoopIndex, doneIndex, pc, signExtend13, MachineState.setPC] at * <;> simp_all

theorem exitEnd_registers (addition : Bool) (state : State) (reg : Reg) :
    (exitEnd addition state).getReg reg = state.getReg reg := by
  exact bgeu_register state .x22 (digitLimit addition) reg (digitExitOffset addition)

theorem exitEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (exitEnd addition state).getMem address = state.getMem address := by
  exact bgeu_memory state .x22 (digitLimit addition) (digitExitOffset addition) address

def carryInstructions : List Instr :=
  [.BEQ .x23 .x0 28, .ADDI .x5 .x0 256, .BGEU .x24 .x5 (-648),
   .SLLI .x5 .x24 3, .ADD .x5 .x16 .x5, .SD .x5 .x23 16, .ADDI .x24 .x24 1]

def carryEnd (state : State) : State := carryInstructions.foldl execInstrBr state
def noCarryEnd (state : State) : State := execInstrBr state (.BEQ .x23 .x0 28)

theorem run_carry (state : State) (count : Nat) (bound : count < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 674))
    (length : state.getReg .x24 = BitVec.ofNat 64 count)
    (nonzero : state.getReg .x23 ≠ 0)
    (slot : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (carryEnd state) 7 7 := by
  have compare : BitVec.ult (state.getReg .x24) (256 : BitVec 64) = true := by
    rw [length]
    simpa [BitVec.ult, word_nat count (by omega)] using bound
  have nonzero' : state.regs .x23 ≠ 0#64 := nonzero
  have compare' : (state.regs .x24).ult 256#64 = true := compare
  have destination : accessValid
      (state.getReg .x16 + (state.getReg .x24 <<< 3) + 16) 8 = true := by
    rw [length, counter_shift count (by omega)]
    have valid := slotLimb_access slot count bound
    convert valid using 1
    unfold wordAddress
    rw [BitVec.ofNat_add]
    congr 1
    change _ + _ + 16#64 = _ + (16#64 + _)
    ac_rfl
  apply ProgramNormalize.run_path carryInstructions [674,675,676,677,678,679,680] state rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;>
      simp [carryInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, MachineState.setMem,
        nonzero', compare', signExtend12, signExtend13, pc]
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> try rfl
    have destination' : accessValid (state.regs .x16 + (state.regs .x24 <<< 3) + 16#64) 8 =
        true := destination
    simp [carryInstructions, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem,
      nonzero', compare', signExtend12, signExtend13, destination']
  · intro i
    fin_cases i <;> rfl

theorem run_noCarry (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 674))
    (zero : state.getReg .x23 = 0) :
    Runs Program.image state (noCarryEnd state) 1 1 := by
  apply Runs.ordinary (instruction := .base (.BEQ .x23 .x0 28))
  · exact fetch_fast Program.image state 674 _ (by decide) pc (by rfl)
  · rfl

theorem carryEnd_pc (state : State) (count : Nat) (bound : count < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 674))
    (length : state.getReg .x24 = BitVec.ofNat 64 count)
    (nonzero : state.getReg .x23 ≠ 0) :
    (carryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 681) := by
  have compare : BitVec.ult (state.getReg .x24) (256 : BitVec 64) = true := by
    rw [length]
    simpa [BitVec.ult, word_nat count (by omega)] using bound
  have nonzero' : state.regs .x23 ≠ 0#64 := nonzero
  have compare' : (state.regs .x24).ult 256#64 = true := compare
  simp [carryEnd, carryInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem,
    nonzero', compare', signExtend12, signExtend13, pc]

theorem noCarryEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 674))
    (zero : state.getReg .x23 = 0) :
    (noCarryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 681) := by
  have zero' : state.regs .x23 = 0#64 := zero
  simp [noCarryEnd, execInstrBr, zero', MachineState.getReg, MachineState.setPC,
    signExtend13, pc]

theorem carryEnd_length (state : State) :
    (carryEnd state).getReg .x24 = state.getReg .x24 + 1 := by
  simp [carryEnd, carryInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.setPC, signExtend12]
  split_ifs <;> simp_all

theorem carryEnd_registers (state : State) (reg : Reg) (h5 : reg ≠ .x5) (h24 : reg ≠ .x24) :
    (carryEnd state).getReg reg = state.getReg reg := by
  simp [carryEnd, carryInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.setPC, h5, h24]
  split_ifs <;> simp_all

theorem noCarryEnd_registers (state : State) (reg : Reg) :
    (noCarryEnd state).getReg reg = state.getReg reg := by
  simp [noCarryEnd, execInstrBr, MachineState.getReg, MachineState.setPC]
  split_ifs <;> rfl

theorem carryEnd_memory (state : State) (address : BitVec 64) :
    (carryEnd state).getMem address =
      if address = state.getReg .x16 + (state.getReg .x24 <<< 3) + 16
      then state.getReg .x23 else state.getMem address := by
  simp [carryEnd, carryInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.getMem,
    MachineState.setPC, signExtend12]
  split_ifs <;> simp_all

theorem noCarryEnd_memory (state : State) (address : BitVec 64) :
    (noCarryEnd state).getMem address = state.getMem address := by
  simp [noCarryEnd, execInstrBr, MachineState.getMem, MachineState.setPC]
  split_ifs <;> rfl

attribute [irreducible] exitEnd carryEnd noCarryEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
