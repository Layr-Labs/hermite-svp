import RiscvCandidate.ProgramMul
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 4096

def setupInstructions : List Instr :=
  [.SLLI .x5 .x21 3, .ADD .x6 .x17 .x5, .LD .x5 .x6 16,
   .ADDI .x9 .x0 0, .ADDI .x12 .x18 16, .SLLI .x14 .x21 3,
   .ADD .x14 .x14 .x16, .ADDI .x14 .x14 16, .ADDI .x15 .x20 0]

def setupState (state : State) (index : Nat) : State :=
  (setupInstructions.take index).foldl execInstrBr state

def setupEnd (state : State) : State := setupState state 9

theorem setup_decodes (i : Fin 9) :
    (fastCode (747 + i.val)).bind decodeInstruction =
      (setupInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

theorem setupState_next (state : State) (i : Fin 9) :
    setupState state (i.val + 1) =
      execInstrBr (setupState state i.val)
        (setupInstructions[i.val]'(by simp [setupInstructions])) := by
  simp only [setupState,
    List.take_succ_eq_append_getElem
      (show i.val < setupInstructions.length by simp [setupInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem setupState_pc (state : State) (i : Fin 9) :
    (setupState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> simp [setupState, setupInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem setupEnd_pc (state : State) : (setupEnd state).pc = state.pc + 36 := by
  simp [setupEnd, setupState, setupInstructions, execInstrBr, MachineState.setPC]
  simp only [BitVec.add_assoc]
  rfl

theorem shift_three (index : Nat) :
    (BitVec.ofNat 64 index) <<< 3 = BitVec.ofNat 64 (8 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul]
  congr 1
  omega

theorem add_row_offset (base : BitVec 64) (row : Nat) :
    base + BitVec.ofNat 64 (8 * row) + 16 =
      base + BitVec.ofNat 64 (16 + 8 * row) := by
  change base + BitVec.ofNat 64 (8 * row) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (8 * row) 16]

theorem setupEnd_registers (state : State) (row : Nat)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row) :
    (setupEnd state).getReg .x5 =
        state.getMem (wordAddress (state.getReg .x17) (16 + 8 * row)) ∧
      (setupEnd state).getReg .x9 = 0 ∧
      (setupEnd state).getReg .x12 = wordAddress (state.getReg .x18) 16 ∧
      (setupEnd state).getReg .x14 = wordAddress (state.getReg .x16) (16 + 8 * row) ∧
      (setupEnd state).getReg .x15 = state.getReg .x20 := by
  have counterRaw : state.regs .x21 = BitVec.ofNat 64 row := counter
  simp [setupEnd, setupState, setupInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.getMem, signExtend12, counterRaw, shift_three, wordAddress]
  constructor
  · exact congrArg state.mem (add_row_offset (state.regs .x17) row)
  · rw [BitVec.add_comm (BitVec.ofNat 64 (8 * row))]
    exact add_row_offset (state.regs .x16) row

theorem setupEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h9 : reg ≠ .x9)
    (h12 : reg ≠ .x12) (h14 : reg ≠ .x14) (h15 : reg ≠ .x15) :
    (setupEnd state).getReg reg = state.getReg reg := by
  simp [setupEnd, setupState, setupInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    h5, h6, h9, h12, h14, h15]

theorem setupEnd_memory (state : State) (address : BitVec 64) :
    (setupEnd state).getMem address = state.getMem address := rfl

theorem setupState_zero (state : State) : setupState state 0 = state := rfl

attribute [irreducible] setupState setupEnd

theorem run_setup (state : State) (row : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 747))
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (source : accessValid (wordAddress (state.getReg .x17) (16 + 8 * row)) 8 = true) :
    Runs Program.image state (setupEnd state) 9 9 := by
  have trace (i : Fin 9) :
      ∃ instruction, fetch Program.image (setupState state i.val) = some instruction ∧
        ordinaryStep (setupState state i.val) instruction =
          some (setupState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (setupInstructions[i.val]'(by simp [setupInstructions])), ?_, ?_, ?_⟩
    · have here : (setupState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (747 + i.val)) := by
        rw [setupState_pc state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (747 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < setupInstructions.length by simp [setupInstructions])] using setup_decodes i
    · rw [setupState_next state i]
      fin_cases i
      · rfl
      · rfl
      · change (if accessValid ((setupState state 2).getReg .x6 + signExtend12 16) 8
          then some _ else none) = _
        apply if_pos
        have counterRaw : state.regs .x21 = BitVec.ofNat 64 row := counter
        have address : (setupState state 2).getReg .x6 + signExtend12 16 =
            wordAddress (state.getReg .x17) (16 + 8 * row) := by
          simp [setupState, setupInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, signExtend12, counterRaw,
            shift_three, wordAddress]
          exact add_row_offset (state.regs .x17) row
        rw [address]
        exact source
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · fin_cases i <;> rfl
  simpa only [setupState_zero, setupEnd, Nat.one_mul] using
    Runs.trace (setupState state) 9 1 (fun i hi => trace ⟨i, hi⟩)

end HermiteSVP.RiscvCandidate.ProgramMul
