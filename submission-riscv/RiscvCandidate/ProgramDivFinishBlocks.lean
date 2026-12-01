import RiscvCandidate.ProgramDivFinishSign

namespace HermiteSVP.RiscvCandidate.ProgramDivFinish

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv ProgramDivBody
set_option maxRecDepth 4096

inductive FinishBlock | increment | copy
  deriving DecidableEq

def finishIndex : FinishBlock → Nat | .increment => 900 | .copy => 904
def finishTarget : FinishBlock → Nat | .increment => 586 | .copy => 520
def finishInstructions : FinishBlock → List Instr
  | .increment => [.LUI .x10 537, .ADDI .x11 .x16 0, .LUI .x12 538, .JAL .x1 (-1268)]
  | .copy => [.ADDI .x10 .x16 0, .LUI .x11 537, .JAL .x1 (-1544)]
def finishBlockEnd (block : FinishBlock) (state : State) : State :=
  (finishInstructions block).foldl execInstrBr state

theorem run_finishBlock (block : FinishBlock) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * finishIndex block)) :
    Runs Program.image state (finishBlockEnd block state)
      (finishInstructions block).length (finishInstructions block).length := by
  apply ProgramNormalize.run_path (finishInstructions block)
    ((List.range (finishInstructions block).length).map (fun i => finishIndex block + i)) state (by simp)
  · intro i
    cases block <;> fin_cases i <;> rfl
  · intro i
    cases block <;> fin_cases i <;>
      simp [finishInstructions, finishIndex, execInstrBr, MachineState.setPC, pc]
  · intro i
    cases block <;> fin_cases i <;> simp [finishInstructions, finishIndex]
  · intro i
    cases block <;> fin_cases i <;> rfl
  · intro i
    cases block <;> fin_cases i <;> rfl

theorem finishBlock_pc (block : FinishBlock) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * finishIndex block)) :
    (finishBlockEnd block state).pc = BitVec.ofNat 64 (4096 + 4 * finishTarget block) := by
  cases block <;> simp [finishBlockEnd, finishInstructions, finishIndex, finishTarget,
    execInstrBr, MachineState.setPC, pc, signExtend21]

theorem finishBlock_memory (block : FinishBlock) (state : State) (address : Word) :
    (finishBlockEnd block state).getMem address = state.getMem address := by
  cases block <;> rfl

theorem finishBlock_registers (block : FinishBlock) (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) (h12 : reg ≠ .x12) :
    (finishBlockEnd block state).getReg reg = state.getReg reg := by
  cases block <;> simp [finishBlockEnd, finishInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, h1, h10, h11, h12]

theorem finishBlock_preserved (block : FinishBlock) (state : State) :
    Preserved state (finishBlockEnd block state) := by
  intro reg member
  apply finishBlock_registers <;> intro equal <;> subst reg <;> simp at member

theorem increment_fields (state : State) :
    (finishBlockEnd .increment state).getReg .x10 = scratchAddress ∧
    (finishBlockEnd .increment state).getReg .x11 = state.getReg .x16 ∧
    (finishBlockEnd .increment state).getReg .x12 = oneAddress ∧
    (finishBlockEnd .increment state).getReg .x1 = state.pc + 16 := by
  simp [finishBlockEnd, finishInstructions, execInstrBr, scratchAddress, oneAddress,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12, BitVec.add_assoc]

theorem finishCopy_fields (state : State) :
    (finishBlockEnd .copy state).getReg .x10 = state.getReg .x16 ∧
    (finishBlockEnd .copy state).getReg .x11 = scratchAddress ∧
    (finishBlockEnd .copy state).getReg .x1 = state.pc + 12 := by
  simp [finishBlockEnd, finishInstructions, execInstrBr, scratchAddress,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12, BitVec.add_assoc]

attribute [irreducible] finishBlockEnd

end HermiteSVP.RiscvCandidate.ProgramDivFinish
