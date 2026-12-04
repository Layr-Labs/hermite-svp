import RiscvCandidate.ProgramMulCore
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
set_option maxRecDepth 4096

def loadInstructions : List Instr :=
  [.ADDI .x16 .x10 0, .ADDI .x17 .x11 0, .ADDI .x18 .x12 0,
    .LD .x19 .x17 8, .LD .x20 .x18 8]
def loadState (state : State) (i : Nat) : State :=
  (loadInstructions.take i).foldl execInstrBr state
def loadEnd (state : State) : State := loadState state 5

theorem load_decodes (i : Fin 5) :
    (fastCode (725 + i.val)).bind decodeInstruction =
      some (.base loadInstructions[i.val]) := by fin_cases i <;> rfl

theorem loadState_next (state : State) (i : Fin 5) :
    loadState state (i.val + 1) = execInstrBr (loadState state i.val) loadInstructions[i.val] := by
  simp only [loadState, List.take_succ_eq_append_getElem
    (show i.val < loadInstructions.length by simp [loadInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem loadState_pc (state : State) (i : Fin 5) :
    (loadState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> simp [loadState, loadInstructions, execInstrBr, MachineState.setPC,
    BitVec.add_assoc]

theorem loadEnd_pc (state : State) :
    (loadEnd state).pc = state.pc + 20 := by
  simp [loadEnd, loadState, loadInstructions, execInstrBr, MachineState.setPC, BitVec.add_assoc]

theorem loadEnd_registers (state : State) :
    (loadEnd state).getReg .x16 = state.getReg .x10 ∧
    (loadEnd state).getReg .x17 = state.getReg .x11 ∧
    (loadEnd state).getReg .x18 = state.getReg .x12 ∧
    (loadEnd state).getReg .x19 = state.getMem (state.getReg .x11 + 8) ∧
    (loadEnd state).getReg .x20 = state.getMem (state.getReg .x12 + 8) := by
  simp [loadEnd, loadState, loadInstructions, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, MachineState.getMem, signExtend12]

theorem loadEnd_memory (state : State) (address : BitVec 64) :
    (loadEnd state).getMem address = state.getMem address := rfl

theorem loadEnd_register_frame (state : State) (reg : Reg)
    (h16 : reg ≠ .x16) (h17 : reg ≠ .x17) (h18 : reg ≠ .x18)
    (h19 : reg ≠ .x19) (h20 : reg ≠ .x20) :
    (loadEnd state).getReg reg = state.getReg reg := by
  simp [loadEnd, loadState, loadInstructions, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, h16, h17, h18, h19, h20]

theorem loadState_zero (state : State) : loadState state 0 = state := rfl

attribute [irreducible] loadState loadEnd

theorem run_load (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 725))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12)) :
    Runs Program.image state (loadEnd state) 5 5 := by
  have trace (i : Fin 5) :
      ∃ instruction, fetch Program.image (loadState state i.val) = some instruction ∧
        ordinaryStep (loadState state i.val) instruction =
          some (loadState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base loadInstructions[i.val], ?_, ?_, ?_⟩
    · apply fetch_fast Program.image _ (725 + i.val) _ (by omega)
      · rw [loadState_pc, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      · exact load_decodes i
    · rw [loadState_next]
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change (if accessValid ((loadState state 3).getReg .x17 + signExtend12 8) 8
          then some _ else none) = _
        apply if_pos
        have address : (loadState state 3).getReg .x17 + signExtend12 8 =
            wordAddress (state.getReg .x11) 8 := by
          simp [loadState, loadInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, wordAddress, signExtend12]
        rw [address]
        exact slotWord_access leftSafe 1 (by decide)
      · change (if accessValid ((loadState state 4).getReg .x18 + signExtend12 8) 8
          then some _ else none) = _
        apply if_pos
        have address : (loadState state 4).getReg .x18 + signExtend12 8 =
            wordAddress (state.getReg .x12) 8 := by
          simp [loadState, loadInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, wordAddress, signExtend12]
        rw [address]
        exact slotWord_access rightSafe 1 (by decide)
    · fin_cases i <;> rfl
  simpa only [loadState_zero, loadEnd, Nat.one_mul] using
    Runs.trace (loadState state) 5 1 (fun i hi => trace ⟨i, hi⟩)

def nonzeroFirst (state : State) : State := execInstrBr state (.BEQ .x19 .x0 188)
def nonzeroEnd (state : State) : State := execInstrBr (nonzeroFirst state) (.BEQ .x20 .x0 184)

theorem nonzeroEnd_registers (state : State) (reg : Reg) :
    (nonzeroEnd state).getReg reg = state.getReg reg := by
  rw [nonzeroEnd, beq_register, nonzeroFirst, beq_register]

theorem nonzeroEnd_memory (state : State) (address : BitVec 64) :
    (nonzeroEnd state).getMem address = state.getMem address := by
  rw [nonzeroEnd, beq_memory, nonzeroFirst, beq_memory]

theorem nonzeroFirst_pc (state : State)
    (left : state.getReg .x19 ≠ 0#64) :
    (nonzeroFirst state).pc = state.pc + 4 := by
  simp [nonzeroFirst, execInstrBr, MachineState.setPC,
    show state.getReg .x0 = 0#64 from rfl, left]

theorem nonzeroEnd_pc (state : State)
    (left : state.getReg .x19 ≠ 0#64) (right : state.getReg .x20 ≠ 0#64) :
    (nonzeroEnd state).pc = state.pc + 8 := by
  have branch (s : State) (nonzero : s.getReg .x20 ≠ 0#64) :
      (execInstrBr s (.BEQ .x20 .x0 184)).pc = s.pc + 4 := by
    simp [execInstrBr, MachineState.setPC, show s.getReg .x0 = 0#64 from rfl, nonzero]
  rw [nonzeroEnd, branch _ (by rw [nonzeroFirst, beq_register]; exact right), nonzeroFirst_pc _ left]
  simp [BitVec.add_assoc]

theorem run_nonzero (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 730))
    (left : state.getReg .x19 ≠ 0#64) :
    Runs Program.image state (nonzeroEnd state) 2 2 := by
  have first : Runs Program.image state (nonzeroFirst state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 730 (.base (.BEQ .x19 .x0 188))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (nonzeroFirst state) (nonzeroEnd state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (nonzeroFirst state) 731
      (.base (.BEQ .x20 .x0 184)) (by decide)
      (by rw [nonzeroFirst_pc _ left, pc]; rfl) (by rfl)) (by rfl)
  exact first.thenDo second

end HermiteSVP.RiscvCandidate.ProgramMul
