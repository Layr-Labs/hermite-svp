import RiscvCandidate.ProgramDivCallLayout
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory

set_option maxRecDepth 20000

def exitEnd (state : State) : State := execInstrBr state (.BEQ .x20 .x0 112)

theorem run_exit (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868)) :
    Runs Program.image state (exitEnd state) 1 1 := by
  apply Runs.ordinary (instruction := .base (.BEQ .x20 .x0 112))
  · exact fetch_fast Program.image state 868 _ (by decide) pc (by rfl)
  · rfl

theorem exitEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (counter : state.getReg .x20 = 0) :
    (exitEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 896) := by
  have counter' : state.regs .x20 = 0#64 := counter
  simp [exitEnd, execInstrBr, MachineState.getReg, MachineState.setPC, counter', pc, signExtend13]

theorem exitEnd_registers (state : State) (reg : Reg) :
    (exitEnd state).getReg reg = state.getReg reg := by
  simp only [exitEnd, execInstrBr]
  split <;> rfl

theorem exitEnd_memory (state : State) (address : Word) :
    (exitEnd state).getMem address = state.getMem address := by
  simp only [exitEnd, execInstrBr]
  split <;> rfl

theorem exitEnd_stores (state : State) (base : Word) (negative : Bool)
    (digits : List Nat) (stored : Stores state base negative digits) :
    Stores (exitEnd state) base negative digits :=
  ProgramAddSubFrame.stores_mem_eq state (exitEnd state) base negative digits stored
    (exitEnd_memory state)

attribute [irreducible] exitEnd

end HermiteSVP.RiscvCandidate.ProgramDiv
