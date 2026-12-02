import RiscvCandidate.ProgramDivScan
import RiscvCandidate.ProgramAddSubCallable
import RiscvCandidate.ProgramCopySpec

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

inductive Block | compare | subtract | copy | one | quotient | back
  deriving DecidableEq

def blockIndex : Block → Nat
  | .compare => 879 | .subtract => 884 | .copy => 888 | .one => 891
  | .quotient => 892 | .back => 895

def blockTarget : Block → Nat
  | .compare => 566 | .subtract => 993 | .copy => 520 | .one => 892
  | .quotient => 972 | .back => 868

def blockInstructions : Block → List Instr
  | .compare => [.LUI .x11 536, .ADDI .x12 .x18 0, .JAL .x1 (-1260)]
  | .subtract => [.ADDI .x13 .x10 0, .LUI .x11 536, .ADDI .x12 .x18 0, .JAL .x1 424]
  | .copy => [.LUI .x10 536, .LUI .x11 537, .JAL .x1 (-1480)]
  | .one => [.ADDI .x21 .x0 1]
  | .quotient => [.ADDI .x10 .x16 0, .ADDI .x11 .x21 0, .JAL .x1 312]
  | .back => [.JAL .x0 (-108)]

def blockEnd (block : Block) (state : State) : State :=
  (blockInstructions block).foldl execInstrBr state

theorem run_block (block : Block) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * blockIndex block)) :
    Runs Program.image state (blockEnd block state)
      (blockInstructions block).length (blockInstructions block).length := by
  apply ProgramNormalize.run_path (blockInstructions block)
    ((List.range (blockInstructions block).length).map (fun i => blockIndex block + i)) state (by simp)
  · intro i
    cases block <;> fin_cases i <;> rfl
  · intro i
    cases block <;> fin_cases i <;>
      simp [blockInstructions, blockIndex, execInstrBr, MachineState.setPC, pc]
  · intro i
    cases block <;> fin_cases i <;> simp [blockInstructions, blockIndex]
  · intro i
    cases block <;> fin_cases i <;> rfl
  · intro i
    cases block <;> fin_cases i <;> rfl

theorem blockEnd_pc (block : Block) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * blockIndex block)) :
    (blockEnd block state).pc = BitVec.ofNat 64 (4096 + 4 * blockTarget block) := by
  cases block <;> simp [blockEnd, blockInstructions, blockIndex, blockTarget,
    execInstrBr, MachineState.setPC, pc, signExtend21]

theorem blockEnd_memory (block : Block) (state : State) (address : BitVec 64) :
    (blockEnd block state).getMem address = state.getMem address := by
  cases block <;> simp [blockEnd, blockInstructions, execInstrBr, MachineState.getMem,
    MachineState.setReg, MachineState.setPC]

theorem blockEnd_registers (block : Block) (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11)
    (h12 : reg ≠ .x12) (h13 : reg ≠ .x13) (h21 : reg ≠ .x21) :
    (blockEnd block state).getReg reg = state.getReg reg := by
  cases block <;> simp [blockEnd, blockInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, h1, h10, h11, h12, h13, h21]

theorem compare_fields (state : State) :
    (blockEnd .compare state).getReg .x11 = remainderAddress ∧
      (blockEnd .compare state).getReg .x12 = state.getReg .x18 ∧
      (blockEnd .compare state).getReg .x1 = state.pc + 12 := by
  simp [blockEnd, blockInstructions, execInstrBr, remainderAddress, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, signExtend12, BitVec.add_assoc]

theorem subtract_fields (state : State) :
    (blockEnd .subtract state).getReg .x13 = state.getReg .x10 ∧
      (blockEnd .subtract state).getReg .x11 = remainderAddress ∧
      (blockEnd .subtract state).getReg .x12 = state.getReg .x18 ∧
      (blockEnd .subtract state).getReg .x1 = state.pc + 16 := by
  simp [blockEnd, blockInstructions, execInstrBr, remainderAddress, scratchAddress,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    signExtend12, BitVec.add_assoc]

theorem copy_fields (state : State) :
    (blockEnd .copy state).getReg .x10 = remainderAddress ∧
      (blockEnd .copy state).getReg .x11 = scratchAddress ∧
      (blockEnd .copy state).getReg .x1 = state.pc + 12 := by
  simp [blockEnd, blockInstructions, execInstrBr, remainderAddress, scratchAddress,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    BitVec.add_assoc]

theorem quotient_fields (state : State) :
    (blockEnd .quotient state).getReg .x10 = state.getReg .x16 ∧
      (blockEnd .quotient state).getReg .x11 = state.getReg .x21 ∧
      (blockEnd .quotient state).getReg .x1 = state.pc + 12 := by
  simp [blockEnd, blockInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, signExtend12, BitVec.add_assoc]

theorem one_bit (state : State) :
    (blockEnd .one state).getReg .x21 = 1 := by
  simp [blockEnd, blockInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, signExtend12]

def branchInstructions : List Instr := [.ADDI .x21 .x0 0, .BLT .x10 .x0 36]
def branchEnd (state : State) : State := branchInstructions.foldl execInstrBr state

theorem run_branch (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 882)) :
    Runs Program.image state (branchEnd state) 2 2 := by
  apply ProgramNormalize.run_path branchInstructions [882,883] state rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [branchInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

theorem branchEnd_pc (state : State) (first second : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 882))
    (comparison : state.getReg .x10 = ProgramCompare.compareWord first second) :
    (branchEnd state).pc =
      BitVec.ofNat 64 (4096 + 4 * (if first < second then 892 else 884)) := by
  have word : state.regs .x10 = ProgramCompare.compareWord first second := comparison
  by_cases lt : first < second
  · simp [branchEnd, branchInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
      MachineState.setPC, word, ProgramCompare.compareWord, lt, pc, signExtend13]
  · by_cases gt : second < first <;>
      simp [branchEnd, branchInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, word, ProgramCompare.compareWord, lt, gt, pc, signExtend13]

theorem branchEnd_registers (state : State) (reg : Reg) (other : reg ≠ .x21) :
    (branchEnd state).getReg reg = state.getReg reg := by
  simp [branchEnd, branchInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, other]
  split_ifs <;> simp [other]

theorem branchEnd_bit (state : State) : (branchEnd state).getReg .x21 = 0 := by
  simp [branchEnd, branchInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, signExtend12]
  split_ifs <;> rfl

theorem branchEnd_memory (state : State) (address : BitVec 64) :
    (branchEnd state).getMem address = state.getMem address := by
  simp [branchEnd, branchInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.getMem, MachineState.setPC]
  split_ifs <;> rfl

attribute [irreducible] blockEnd branchEnd

end HermiteSVP.RiscvCandidate.ProgramDivBody
