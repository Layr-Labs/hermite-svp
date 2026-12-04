import RiscvCandidate.ProgramShiftFrame
import RiscvCandidate.ShiftCanonical
import RiscvCandidate.ProgramFast

/-!
The shift loop's exit test and optional final carry digit, using the actual
instructions at offsets 810 and 822–827 of the submitted program.
-/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem iterate_pc (count : Nat) (state : State)
    (remaining : (state.getReg .x18).toNat + count ≤ (state.getReg .x17).toNat) :
    (iterate count state).pc = state.pc := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
      have running : (state.getReg .x18).toNat < (state.getReg .x17).toNat := by omega
      have counter : ((digitEnd state).getReg .x18).toNat =
          (state.getReg .x18).toNat + 1 := by
        have noWrap : (state.getReg .x18).toNat + (1 : BitVec 64).toNat < 2 ^ 64 := by
          have bound := (state.getReg .x17).isLt
          change (state.getReg .x18).toNat + 1 < 2 ^ 64
          omega
        rw [(digitEnd_registers state).2.1, BitVec.toNat_add_of_lt noWrap]
        rfl
      have limit : (digitEnd state).getReg .x17 = state.getReg .x17 :=
        digitEnd_register_frame state .x17 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      rw [iterate, ih _ (by rw [counter, limit]; omega), digitEnd_pc state running]

def exitEnd (state : State) : State := execInstrBr state (.BGEU .x18 .x17 48)

theorem run_exit (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 810)) :
    Runs Program.image state (exitEnd state) 1 1 := by
  apply Runs.ordinary (instruction := .base (.BGEU .x18 .x17 48))
  · exact fetch_fast Program.image state 810 _ (by decide) pc (by rfl)
  · rfl

theorem exitEnd_pc (state : State)
    (finished : state.getReg .x18 = state.getReg .x17) :
    (exitEnd state).pc = state.pc + 48 := by
  simp [exitEnd, execInstrBr, finished, MachineState.setPC, BitVec.ult, signExtend13]

theorem exitEnd_registers (state : State) (reg : Reg) :
    (exitEnd state).getReg reg = state.getReg reg := by
  cases condition : (state.getReg .x18).ult (state.getReg .x17) <;>
    simp only [exitEnd, execInstrBr, condition, Bool.false_eq_true, ↓reduceIte,
      MachineState.setPC] <;> rfl

theorem exitEnd_memory (state : State) :
    (exitEnd state).mem = state.mem := by
  cases condition : (state.getReg .x18).ult (state.getReg .x17) <;>
    simp [exitEnd, execInstrBr, condition, MachineState.setPC]

def finishInstructions : List Instr :=
  [.BEQ .x6 .x0 24, .ADDI .x5 .x0 256, .BGEU .x17 .x5 (-1240),
   .SD .x19 .x6 0, .ADDI .x17 .x17 1, .SD .x16 .x17 8]

def finishState (state : State) (i : Nat) : State :=
  (finishInstructions.take i).foldl execInstrBr state

def finishEnd (state : State) : State :=
  if state.getReg .x6 = 0 then finishState state 1 else finishState state 6

def finishCycles (state : State) : Nat := if state.getReg .x6 = 0 then 1 else 6

theorem finish_decodes (i : Fin 6) :
    (fastCode (822 + i.val)).bind decodeInstruction =
      (finishInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

private theorem finishState_next (state : State) (i : Fin 6) :
    finishState state (i.val + 1) =
      execInstrBr (finishState state i.val)
        (finishInstructions[i.val]'(by simp [finishInstructions])) := by
  simp only [finishState,
    List.take_succ_eq_append_getElem
      (show i.val < finishInstructions.length by simp [finishInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem finishState_pc (state : State) (i : Fin 6)
    (nonzero : state.getReg .x6 ≠ 0) (room : (state.getReg .x17).toNat < 256) :
    (finishState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  have condition : (state.getReg .x17).ult (256 : BitVec 64) = true := by
    simpa [BitVec.ult] using room
  have rawNonzero : state.regs .x6 ≠ 0#64 := nonzero
  have rawCondition : (state.regs .x17).ult 256#64 = true := condition
  fin_cases i <;>
    simp [finishState, finishInstructions, execInstrBr, rawCondition, rawNonzero,
      MachineState.setPC, MachineState.getReg, MachineState.setReg, signExtend12] <;>
    try simp only [BitVec.add_assoc]
  all_goals rfl

theorem finishState_zero (state : State) : finishState state 0 = state := rfl

attribute [irreducible] finishState finishEnd

theorem run_finish (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 822))
    (room : (state.getReg .x17).toNat < 256)
    (digitAccess : accessValid (state.getReg .x19) 8 = true)
    (headerAccess : accessValid (state.getReg .x16 + 8) 8 = true) :
    Runs Program.image state (finishEnd state) (finishCycles state) (finishCycles state) := by
  by_cases zero : state.getReg .x6 = 0
  · simp only [finishEnd, finishCycles, if_pos zero]
    apply Runs.ordinary (instruction := .base (.BEQ .x6 .x0 24))
    · exact fetch_fast Program.image state 822 _ (by decide) pc (by rfl)
    · simp only [finishState, finishInstructions, List.take_succ_cons, List.take_zero,
        List.foldl_cons, List.foldl_nil, ordinaryStep, memoryArgumentsValid, memAccess, ↓reduceIte]
  · have condition : (state.getReg .x17).ult (256 : BitVec 64) = true := by
      simpa [BitVec.ult] using room
    have rawNonzero : state.regs .x6 ≠ 0#64 := zero
    have rawCondition : (state.regs .x17).ult 256#64 = true := condition
    have rawDigit : accessValid (state.regs .x19) 8 = true := digitAccess
    have rawHeader : accessValid (state.regs .x16 + 8#64) 8 = true := headerAccess
    have trace (i : Fin 6) :
        ∃ instruction, fetch Program.image (finishState state i.val) = some instruction ∧
          ordinaryStep (finishState state i.val) instruction =
            some (finishState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
      refine ⟨.base (finishInstructions[i.val]'(by simp [finishInstructions])), ?_, ?_, ?_⟩
      · have here : (finishState state i.val).pc =
            BitVec.ofNat 64 (4096 + 4 * (822 + i.val)) := by
          rw [finishState_pc state i zero room, pc, ← BitVec.ofNat_add]
          congr 1
          omega
        apply fetch_fast Program.image _ (822 + i.val) _ (by omega) here
        simpa [List.getElem?_eq_getElem
          (show i.val < finishInstructions.length by simp [finishInstructions])] using
          finish_decodes i
      · rw [finishState_next state i]
        fin_cases i <;> try rfl
        all_goals
          simp [finishState, finishInstructions, ordinaryStep, memoryArgumentsValid,
            memAccess, execInstrBr, rawNonzero, rawCondition, rawDigit, rawHeader,
            MachineState.getReg, MachineState.setReg, MachineState.setPC,
            MachineState.setMem, signExtend12]
      · fin_cases i <;> rfl
    simpa only [finishEnd, finishCycles, if_neg zero, finishState_zero] using
      Runs.trace (finishState state) 6 1 (fun i hi => trace ⟨i, hi⟩)

theorem finishEnd_pc (state : State)
    (room : (state.getReg .x17).toNat < 256) :
    (finishEnd state).pc = state.pc + 24 := by
  have condition : (state.getReg .x17).ult (256 : BitVec 64) = true := by
    simpa [BitVec.ult] using room
  have rawCondition : (state.regs .x17).ult 256#64 = true := condition
  by_cases zero : state.getReg .x6 = 0
  · have rawZero : state.regs .x6 = 0#64 := zero
    simp [finishEnd, finishState, finishInstructions, execInstrBr,
      MachineState.setPC, MachineState.getReg, signExtend13, rawZero]
  · have rawNonzero : state.regs .x6 ≠ 0#64 := zero
    simp [finishEnd, zero, finishState, finishInstructions, execInstrBr,
      MachineState.setPC, MachineState.getReg, MachineState.setReg,
      rawNonzero, rawCondition, signExtend12]
    simp only [BitVec.add_assoc]
    rfl

theorem finishEnd_memory (state : State) (address : BitVec 64) :
    (finishEnd state).getMem address =
      if state.getReg .x6 = 0 then state.getMem address
      else if address = state.getReg .x16 + 8 then state.getReg .x17 + 1
      else if address = state.getReg .x19 then state.getReg .x6
      else state.getMem address := by
  by_cases zero : state.regs .x6 = 0#64 <;>
    cases condition : (state.regs .x17).ult 256#64 <;>
    simp [finishEnd, zero, finishState, finishInstructions, execInstrBr,
      MachineState.setPC, MachineState.getReg, MachineState.setReg,
      MachineState.setMem, MachineState.getMem, condition, signExtend12]
    <;> rfl

theorem finishEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h17 : reg ≠ .x17) :
    (finishEnd state).getReg reg = state.getReg reg := by
  by_cases zero : state.regs .x6 = 0#64 <;>
    cases condition : (state.regs .x17).ult 256#64 <;>
    simp [finishEnd, zero, finishState, finishInstructions, execInstrBr,
      MachineState.setPC, MachineState.getReg, MachineState.setReg,
      MachineState.setMem, condition, signExtend12, h5, h17]

theorem finishCycles_bound (state : State) : finishCycles state ≤ 6 := by
  unfold finishCycles
  split <;> decide

end HermiteSVP.RiscvCandidate.ProgramShift
