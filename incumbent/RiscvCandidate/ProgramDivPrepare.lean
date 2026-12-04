import RiscvCandidate.ProgramDivHead
import RiscvCandidate.ProgramFast

/-! Division's argument setup and positive-denominator checks after its frame save. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def prepareInstructions : List Instr :=
  [.ADDI .x16 .x10 0, .ADDI .x17 .x11 0, .ADDI .x18 .x12 0,
   .LD .x19 .x17 0, .LD .x20 .x17 8, .SLLI .x20 .x20 5,
   .LD .x5 .x18 8, .BEQ .x5 .x0 (-1388), .LD .x5 .x18 0,
   .BNE .x5 .x0 (-1396), .ADDI .x10 .x16 0, .JAL .x1 (-1392)]

def prepareState (state : State) (count : Nat) : State :=
  (prepareInstructions.take count).foldl execInstrBr state

def prepareEnd (state : State) : State := prepareState state 12

def prepareRegister (state : State) (count : Nat) (reg : Reg) : Word :=
  match reg with
  | .x16 => if 1 ≤ count then state.getReg .x10 else state.getReg reg
  | .x17 => if 2 ≤ count then state.getReg .x11 else state.getReg reg
  | .x18 => if 3 ≤ count then state.getReg .x12 else state.getReg reg
  | .x19 => if 4 ≤ count then state.getMem (state.getReg .x11) else state.getReg reg
  | .x20 => if 6 ≤ count then state.getMem (state.getReg .x11 + 8) <<< 5
      else if 5 ≤ count then state.getMem (state.getReg .x11 + 8) else state.getReg reg
  | .x5 => if 9 ≤ count then state.getMem (state.getReg .x12)
      else if 7 ≤ count then state.getMem (state.getReg .x12 + 8) else state.getReg reg
  | _ => state.getReg reg

def prepareStepRegister (state : State) (i : Nat) (reg : Reg) : Word :=
  match i with
  | 0 => if reg = .x16 then state.getReg .x10 else state.getReg reg
  | 1 => if reg = .x17 then state.getReg .x11 else state.getReg reg
  | 2 => if reg = .x18 then state.getReg .x12 else state.getReg reg
  | 3 => if reg = .x19 then state.getMem (state.getReg .x17) else state.getReg reg
  | 4 => if reg = .x20 then state.getMem (state.getReg .x17 + 8) else state.getReg reg
  | 5 => if reg = .x20 then state.getReg .x20 <<< 5 else state.getReg reg
  | 6 => if reg = .x5 then state.getMem (state.getReg .x18 + 8) else state.getReg reg
  | 8 => if reg = .x5 then state.getMem (state.getReg .x18) else state.getReg reg
  | 10 => if reg = .x10 then state.getReg .x16 else state.getReg reg
  | 11 => if reg = .x1 then state.pc + 4 else state.getReg reg
  | _ => state.getReg reg

theorem prepare_decodes (i : Fin 12) :
    (fastCode (854 + i.val)).bind decodeInstruction =
      (prepareInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

theorem prepareState_next (state : State) (i : Fin 12) :
    prepareState state (i.val + 1) =
      execInstrBr (prepareState state i.val)
        (prepareInstructions[i.val]'(by simp [prepareInstructions])) := by
  simp only [prepareState,
    List.take_succ_eq_append_getElem
      (show i.val < prepareInstructions.length by simp [prepareInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem prepareState_zero (state : State) : prepareState state 0 = state := rfl

attribute [irreducible] prepareState prepareEnd

private theorem prepareStep_register (state : State) (i : Fin 12) (reg : Reg) :
    (execInstrBr state (prepareInstructions[i.val]'(by simp [prepareInstructions]))).getReg reg =
      prepareStepRegister state i.val reg := by
  fin_cases i <;> cases reg <;>
    simp [prepareInstructions, prepareStepRegister, execInstrBr, MachineState.getReg,
      MachineState.setReg, MachineState.setPC, signExtend12]
  all_goals first | rfl | (split_ifs <;> rfl)

theorem prepareState_register_next (state : State) (i : Fin 12) (reg : Reg) :
    (prepareState state (i.val + 1)).getReg reg =
      prepareStepRegister (prepareState state i.val) i.val reg := by
  rw [prepareState_next]
  exact prepareStep_register _ i reg

theorem prepareState_memory (state : State) (count : Nat) :
    (prepareState state count).mem = state.mem := by
  rw [prepareState]
  apply foldl_projection execInstrBr MachineState.mem
  intro instruction member current
  have member := List.mem_of_mem_take member
  simp only [prepareInstructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [execInstrBr, MachineState.setReg, MachineState.setPC]
  all_goals first | rfl | (split <;> rfl)

theorem prepareState_getMem (state : State) (count : Nat) (address : Word) :
    (prepareState state count).getMem address = state.getMem address :=
  congrFun (prepareState_memory state count) address

theorem prepareState_register (state : State) (count : Nat) (bound : count ≤ 12)
    (reg : Reg) (notReturn : reg ≠ .x1) :
    (prepareState state count).getReg reg = prepareRegister state count reg := by
  induction count generalizing reg with
  | zero => rw [prepareState_zero]; cases reg <;> rfl
  | succ count ih =>
    rw [prepareState_register_next state ⟨count, by omega⟩]
    have previous (r : Reg) (h : r ≠ .x1) := ih (by omega) r h
    have countBound : count ≤ 11 := by omega
    interval_cases count <;> cases reg <;> first
      | contradiction
      | simp [prepareStepRegister, prepareRegister, previous, prepareState_getMem]

private theorem prepare_step_pc (state : State) (i : Fin 11)
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (prepareState state (i.val + 1)).pc = (prepareState state i.val).pc + 4 := by
  have zeroReg (s : State) : s.getReg .x0 = 0#64 := rfl
  have rawPositive : state.getMem (state.getReg .x12 + 8#64) ≠ 0#64 := positive
  rw [prepareState_next state ⟨i.val, by omega⟩]
  fin_cases i
  all_goals simp only [prepareInstructions, List.getElem_cons_succ, List.getElem_cons_zero,
    execInstrBr, MachineState.setPC]
  all_goals first | rfl |
    (rw [prepareState_register state _ (by decide) .x5 (by decide)]
     simp [prepareRegister, zeroReg, rawPositive, unsigned, MachineState.setPC])

theorem prepareState_pc (state : State) (count : Nat) (bound : count ≤ 11)
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (prepareState state count).pc = state.pc + BitVec.ofNat 64 (4 * count) := by
  induction count with
  | zero => rw [prepareState_zero]; simp
  | succ count ih =>
    rw [prepare_step_pc state ⟨count, by omega⟩ positive unsigned, ih (by omega),
      BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (4 * count) + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]
    congr 1

private theorem load_step (state : State) (destination source : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg source + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.LD destination source offset)) =
      some (execInstrBr state (.LD destination source offset)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, access, ↓reduceIte]

theorem run_prepare (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (numeratorSafe : SlotSafe (state.getReg .x11))
    (denominatorSafe : SlotSafe (state.getReg .x12))
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    Runs Program.image state (prepareEnd state) 12 12 := by
  have trace (i : Fin 12) :
      ∃ instruction, fetch Program.image (prepareState state i.val) = some instruction ∧
        ordinaryStep (prepareState state i.val) instruction =
          some (prepareState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (prepareInstructions[i.val]'(by simp [prepareInstructions])), ?_, ?_, ?_⟩
    · have here : (prepareState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (854 + i.val)) := by
        rw [prepareState_pc state i.val (by omega) positive unsigned, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (854 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < prepareInstructions.length by simp [prepareInstructions])] using prepare_decodes i
    · rw [prepareState_next state i]
      fin_cases i <;> try rfl
      all_goals apply load_step
      all_goals rw [prepareState_register state _ (by decide) _ (by decide)]
      all_goals simp only [prepareRegister, ↓reduceIte, signExtend12]
      all_goals
        first
        | (have valid := slotWord_access numeratorSafe 0 (by decide); simpa [wordAddress] using valid)
        | (have valid := slotWord_access numeratorSafe 1 (by decide); simpa [wordAddress] using valid)
        | (have valid := slotWord_access denominatorSafe 0 (by decide); simpa [wordAddress] using valid)
        | (have valid := slotWord_access denominatorSafe 1 (by decide); simpa [wordAddress] using valid)
    · fin_cases i <;> rfl
  simpa only [prepareState_zero, prepareEnd] using
    Runs.trace (prepareState state) 12 1 (fun i hi => trace ⟨i, hi⟩)

theorem prepareEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (prepareEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 517) := by
  rw [prepareEnd, prepareState_next state ⟨11, by decide⟩]
  simp only [prepareInstructions, List.getElem_cons_succ, List.getElem_cons_zero,
    execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [prepareState_pc state 11 (by decide) positive unsigned, pc]
  rfl

theorem prepareEnd_return (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (prepareEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 866) := by
  rw [prepareEnd, prepareState_register_next state ⟨11, by decide⟩]
  simp only [prepareStepRegister, ↓reduceIte]
  rw [prepareState_pc state 11 (by decide) positive unsigned, pc]
  rfl

theorem prepareEnd_register (state : State) (reg : Reg) (notReturn : reg ≠ .x1) :
    (prepareEnd state).getReg reg = prepareRegister state 12 reg := by
  rw [prepareEnd]
  exact prepareState_register state 12 (by decide) reg notReturn

theorem prepareEnd_memory (state : State) (address : Word) :
    (prepareEnd state).getMem address = state.getMem address := by
  rw [prepareEnd]
  exact prepareState_getMem state 12 address

end HermiteSVP.RiscvCandidate.ProgramDiv
