import RiscvCandidate.ProgramShift
import RiscvCandidate.ProgramFast

/-!
Entry, exit and stack-frame proofs for the concrete `shift_one` subroutine.
-/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def frameBase (state : State) : BitVec 64 := state.getReg .x2 + signExtend12 (-48)

def entryInstructions : List Instr :=
  [.ADDI .x2 .x2 (-48), .SD .x2 .x1 0, .SD .x2 .x16 8,
   .SD .x2 .x17 16, .SD .x2 .x18 24, .SD .x2 .x19 32,
   .SD .x2 .x20 40, .ADDI .x16 .x10 0, .ADDI .x6 .x11 0,
   .LD .x17 .x16 8, .ADDI .x18 .x0 0, .ADDI .x19 .x16 16]

def entryState (state : State) (i : Nat) : State :=
  (entryInstructions.take i).foldl execInstrBr state

def entryEnd (state : State) : State := entryState state 12

theorem entry_decodes (i : Fin 12) :
    (fastCode (798 + i.val)).bind decodeInstruction =
      (entryInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

private theorem entryState_next (state : State) (i : Fin 12) :
    entryState state (i.val + 1) =
      execInstrBr (entryState state i.val)
        (entryInstructions[i.val]'(by simp [entryInstructions])) := by
  simp only [entryState,
    List.take_succ_eq_append_getElem
      (show i.val < entryInstructions.length by simp [entryInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem entryState_pc (state : State) (i : Fin 12) :
    (entryState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [entryState, entryInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem entryState_zero (state : State) : entryState state 0 = state := rfl

attribute [irreducible] entryState entryEnd

private theorem checked_store (state : State) (base value : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg base + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.SD base value offset)) =
      some (execInstrBr state (.SD base value offset)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, access, ↓reduceIte]

private theorem checked_load (state : State) (target base : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg base + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.LD target base offset)) =
      some (execInstrBr state (.LD target base offset)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, access, ↓reduceIte]

theorem run_entry (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 798))
    (stack : ∀ i : Fin 6, accessValid (frameBase state + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (header : accessValid (state.getReg .x10 + 8) 8 = true) :
    Runs Program.image state (entryEnd state) 12 12 := by
  have trace (i : Fin 12) :
      ∃ instruction, fetch Program.image (entryState state i.val) = some instruction ∧
        ordinaryStep (entryState state i.val) instruction =
          some (entryState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (entryInstructions[i.val]'(by simp [entryInstructions])), ?_, ?_, ?_⟩
    · have here : (entryState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (798 + i.val)) := by
        rw [entryState_pc state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (798 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < entryInstructions.length by simp [entryInstructions])] using entry_decodes i
    · rw [entryState_next state i]
      fin_cases i
      · rfl
      · apply checked_store (entryState state 1) .x2 .x1 0
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨0, by decide⟩
      · apply checked_store (entryState state 2) .x2 .x16 8
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using stack ⟨1, by decide⟩
      · apply checked_store (entryState state 3) .x2 .x17 16
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using stack ⟨2, by decide⟩
      · apply checked_store (entryState state 4) .x2 .x18 24
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using stack ⟨3, by decide⟩
      · apply checked_store (entryState state 5) .x2 .x19 32
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using stack ⟨4, by decide⟩
      · apply checked_store (entryState state 6) .x2 .x20 40
        simpa [entryState, entryInstructions, execInstrBr, frameBase, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using stack ⟨5, by decide⟩
      · rfl
      · rfl
      · apply checked_load (entryState state 9) .x17 .x16 8
        simpa [entryState, entryInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.setPC] using header
      · rfl
      · rfl
    · fin_cases i <;> rfl
  simpa only [entryState_zero, entryEnd] using
    Runs.trace (entryState state) 12 1 (fun i hi => trace ⟨i, hi⟩)

theorem entryEnd_pc (state : State) :
    (entryEnd state).pc = state.pc + 48 := by
  simp [entryEnd, entryState, entryInstructions, execInstrBr, MachineState.setPC]
  simp only [BitVec.add_assoc]
  rfl

theorem entryEnd_registers (state : State) :
    (entryEnd state).getReg .x2 = frameBase state ∧
      (entryEnd state).getReg .x16 = state.getReg .x10 ∧
      (entryEnd state).getReg .x6 = state.getReg .x11 ∧
      (entryEnd state).getReg .x18 = 0 ∧
      (entryEnd state).getReg .x19 = state.getReg .x10 + 16 := by
  simp [entryEnd, entryState, entryInstructions, frameBase, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, signExtend12]

theorem entryEnd_register_frame (state : State) (reg : Reg)
    (h2 : reg ≠ .x2) (h6 : reg ≠ .x6) (h16 : reg ≠ .x16)
    (h17 : reg ≠ .x17) (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) :
    (entryEnd state).getReg reg = state.getReg reg := by
  simp [entryEnd, entryState, entryInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, signExtend12, h2, h6, h16, h17, h18, h19]

def savedRegisters : List Reg := [.x1, .x16, .x17, .x18, .x19, .x20]

theorem entryEnd_memory_frame (state : State) (address : BitVec 64)
    (outside : ∀ i : Fin 6, address ≠ frameBase state + BitVec.ofNat 64 (8 * i.val)) :
    (entryEnd state).getMem address = state.getMem address := by
  have h0 := outside ⟨0, by decide⟩
  have h1 := outside ⟨1, by decide⟩
  have h2 := outside ⟨2, by decide⟩
  have h3 := outside ⟨3, by decide⟩
  have h4 := outside ⟨4, by decide⟩
  have h5 := outside ⟨5, by decide⟩
  simp [frameBase, MachineState.getReg, signExtend12] at h0 h1 h2 h3 h4 h5
  simp [entryEnd, entryState, entryInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getMem, signExtend12, h0, h1, h2, h3, h4, h5]

theorem entryEnd_memory (state : State) (address : BitVec 64) :
    (entryEnd state).getMem address =
      if address = frameBase state + 40 then state.getReg .x20
      else if address = frameBase state + 32 then state.getReg .x19
      else if address = frameBase state + 24 then state.getReg .x18
      else if address = frameBase state + 16 then state.getReg .x17
      else if address = frameBase state + 8 then state.getReg .x16
      else if address = frameBase state then state.getReg .x1
      else state.getMem address := by
  simp [entryEnd, entryState, entryInstructions, frameBase, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getMem, signExtend12]
  rfl

theorem entryEnd_saved (state : State) (i : Fin 6) :
    (entryEnd state).getMem (frameBase state + BitVec.ofNat 64 (8 * i.val)) =
      state.getReg (savedRegisters[i.val]'(by simp [savedRegisters])) := by
  rw [entryEnd_memory]
  generalize frameBase state = base
  fin_cases i <;> simp [savedRegisters]

theorem entryEnd_length (state : State)
    (outside : ∀ i : Fin 6,
      state.getReg .x10 + 8 ≠ frameBase state + BitVec.ofNat 64 (8 * i.val)) :
    (entryEnd state).getReg .x17 = state.getMem (state.getReg .x10 + 8) := by
  have mem := entryEnd_memory_frame state (state.getReg .x10 + 8) outside
  calc
    _ = (entryEnd state).getMem (state.getReg .x10 + 8) := by
      simp [entryEnd, entryState, entryInstructions, execInstrBr,
        MachineState.getReg, MachineState.setReg, MachineState.setPC,
        MachineState.setMem, MachineState.getMem, signExtend12]
    _ = _ := mem

def returnInstructions : List Instr :=
  [.LD .x1 .x2 0, .LD .x16 .x2 8, .LD .x17 .x2 16,
   .LD .x18 .x2 24, .LD .x19 .x2 32, .LD .x20 .x2 40,
   .ADDI .x2 .x2 48, .JALR .x0 .x1 0]

def returnState (state : State) (i : Nat) : State :=
  (returnInstructions.take i).foldl execInstrBr state

def returnEnd (state : State) : State := returnState state 8

theorem return_decodes (i : Fin 8) :
    (fastCode (828 + i.val)).bind decodeInstruction =
      (returnInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

private theorem returnState_next (state : State) (i : Fin 8) :
    returnState state (i.val + 1) =
      execInstrBr (returnState state i.val)
        (returnInstructions[i.val]'(by simp [returnInstructions])) := by
  simp only [returnState,
    List.take_succ_eq_append_getElem
      (show i.val < returnInstructions.length by simp [returnInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem returnState_pc (state : State) (i : Fin 8) :
    (returnState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [returnState, returnInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem returnState_zero (state : State) : returnState state 0 = state := rfl

attribute [irreducible] returnState returnEnd

theorem run_return (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 828))
    (stack : ∀ i : Fin 6,
      accessValid (state.getReg .x2 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Runs Program.image state (returnEnd state) 8 8 := by
  have trace (i : Fin 8) :
      ∃ instruction, fetch Program.image (returnState state i.val) = some instruction ∧
        ordinaryStep (returnState state i.val) instruction =
          some (returnState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (returnInstructions[i.val]'(by simp [returnInstructions])), ?_, ?_, ?_⟩
    · have here : (returnState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (828 + i.val)) := by
        rw [returnState_pc state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (828 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < returnInstructions.length by simp [returnInstructions])] using return_decodes i
    · rw [returnState_next state i]
      fin_cases i
      · apply checked_load (returnState state 0) .x1 .x2 0
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨0, by decide⟩
      · apply checked_load (returnState state 1) .x16 .x2 8
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨1, by decide⟩
      · apply checked_load (returnState state 2) .x17 .x2 16
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨2, by decide⟩
      · apply checked_load (returnState state 3) .x18 .x2 24
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨3, by decide⟩
      · apply checked_load (returnState state 4) .x19 .x2 32
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨4, by decide⟩
      · apply checked_load (returnState state 5) .x20 .x2 40
        simpa [returnState, returnInstructions, execInstrBr, signExtend12,
          MachineState.getReg, MachineState.setReg, MachineState.setPC] using stack ⟨5, by decide⟩
      · rfl
      · rfl
    · fin_cases i <;> rfl
  simpa only [returnState_zero, returnEnd] using
    Runs.trace (returnState state) 8 1 (fun i hi => trace ⟨i, hi⟩)

theorem returnEnd_memory (state : State) :
    (returnEnd state).mem = state.mem := by
  simp [returnEnd, returnState, returnInstructions, execInstrBr,
    MachineState.setPC, MachineState.setReg]

theorem returnEnd_pc (state : State) :
    (returnEnd state).pc = state.getMem (state.getReg .x2) &&& ~~~(1 : BitVec 64) := by
  simp [returnEnd, returnState, returnInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12]

theorem returnEnd_saved (state : State) (i : Fin 6) :
    (returnEnd state).getReg (savedRegisters[i.val]'(by simp [savedRegisters])) =
      state.getMem (state.getReg .x2 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;>
    simp [returnEnd, returnState, returnInstructions, savedRegisters,
      execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      MachineState.getMem, signExtend12]

theorem returnEnd_stack (state : State) :
    (returnEnd state).getReg .x2 = state.getReg .x2 + 48 := by
  simp [returnEnd, returnState, returnInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12]

theorem returnEnd_register_frame (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h2 : reg ≠ .x2) (h16 : reg ≠ .x16) (h17 : reg ≠ .x17)
    (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) (h20 : reg ≠ .x20) :
    (returnEnd state).getReg reg = state.getReg reg := by
  simp [returnEnd, returnState, returnInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12,
    h1, h2, h16, h17, h18, h19, h20]

end HermiteSVP.RiscvCandidate.ProgramShift
