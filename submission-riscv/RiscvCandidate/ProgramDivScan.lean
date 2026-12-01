import RiscvCandidate.ProgramShiftStored
import RiscvCandidate.ProgramFrameSpec
import RiscvCandidate.RestoringDivision
import RiscvCandidate.FoldProjection

/-!
The actual division loop reads dividend bits from most significant to least
significant. This block selects one bit and calls the proved one-bit shift.
-/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def remainderAddress : Word := 0x218000
def scratchAddress : Word := 0x219000
def oneAddress : Word := 0x21a000

def scanInstructions : List Instr :=
  [.BEQ .x20 .x0 112, .ADDI .x20 .x20 (-1), .SRLI .x5 .x20 5,
   .SLLI .x5 .x5 3, .ADD .x5 .x17 .x5, .LD .x5 .x5 16,
   .ANDI .x6 .x20 31, .SRL .x11 .x5 .x6, .ANDI .x11 .x11 1,
   .LUI .x10 536, .JAL .x1 (-320)]

def scanState (state : State) (i : Nat) : State :=
  (scanInstructions.take i).foldl execInstrBr state

def scanEnd (state : State) : State := scanState state 11

def bitIndex (state : State) : Word := state.getReg .x20 + signExtend12 (-1)

def bitAddress (state : State) : Word :=
  state.getReg .x17 + ((bitIndex state >>> 5) <<< 3) + 16

def selectedBit (state : State) : Word :=
  (state.getMem (bitAddress state) >>> (bitIndex state &&& 31).toNat) &&& 1

theorem scan_decodes (i : Fin 11) :
    (Program.image.code[868 + i.val]?).bind decodeInstruction =
      (scanInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

theorem scanState_next (state : State) (i : Fin 11) :
    scanState state (i.val + 1) =
      execInstrBr (scanState state i.val)
        (scanInstructions[i.val]'(by simp [scanInstructions])) := by
  simp only [scanState,
    List.take_succ_eq_append_getElem
      (show i.val < scanInstructions.length by simp [scanInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem scanState_zero (state : State) : scanState state 0 = state := rfl

attribute [irreducible] scanState scanEnd

private theorem indexedPC (states : Nat → State) (count : Nat)
    (step : ∀ i < count, (states (i + 1)).pc = (states i).pc + 4) :
    (states count).pc = (states 0).pc + BitVec.ofNat 64 (4 * count) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [step count (by omega), ih (fun i hi => step i (by omega)), BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 (4 * count) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1

private theorem scanState_pc (state : State) (i : Fin 11)
    (running : state.getReg .x20 ≠ 0) :
    (scanState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  have rawRunning : state.regs .x20 ≠ 0#64 := running
  have step (j : Fin 10) :
      (scanState state (j.val + 1)).pc = (scanState state j.val).pc + 4 := by
    rw [scanState_next state ⟨j.val, by omega⟩]
    fin_cases j <;>
      simp [scanInstructions, scanState_zero, execInstrBr, MachineState.setPC,
        MachineState.setReg, MachineState.getReg, rawRunning]
  have result := indexedPC (scanState state) i.val (fun j hj => step ⟨j, by omega⟩)
  simpa only [scanState_zero] using result

theorem run_scan (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (running : state.getReg .x20 ≠ 0)
    (access : accessValid (bitAddress state) 8 = true) :
    Runs Program.image state (scanEnd state) 11 11 := by
  have rawRunning : state.regs .x20 ≠ 0#64 := running
  have trace (i : Fin 11) :
      ∃ instruction, fetch Program.image (scanState state i.val) = some instruction ∧
        ordinaryStep (scanState state i.val) instruction =
          some (scanState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (scanInstructions[i.val]'(by simp [scanInstructions])), ?_, ?_, ?_⟩
    · have here : (scanState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (868 + i.val)) := by
        rw [scanState_pc state i running, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_of_code Program.image _ (868 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < scanInstructions.length by simp [scanInstructions])] using scan_decodes i
    · rw [scanState_next state i]
      fin_cases i <;> try rfl
      simp [scanState, scanInstructions, ordinaryStep, memoryArgumentsValid,
        memAccess, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, rawRunning, signExtend12, bitAddress, bitIndex] at *
      exact access
    · fin_cases i <;> rfl
  simpa only [scanState_zero, scanEnd] using
    Runs.trace (scanState state) 11 1 (fun i hi => trace ⟨i, hi⟩)

theorem scanEnd_pc (state : State) (running : state.getReg .x20 ≠ 0)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868)) :
    (scanEnd state).pc = BitVec.ofNat 64 (4096 + 4 * Program.shift_oneIndex) := by
  rw [scanEnd, scanState_next state ⟨10, by decide⟩]
  simp only [scanInstructions, List.getElem_cons_succ, List.getElem_cons_zero,
    execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [scanState_pc state ⟨10, by decide⟩ running, pc]
  rfl

theorem scanState_register_frame (state : State) (count : Nat) (reg : Reg)
    (h1 : reg ≠ .x1) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) (h20 : reg ≠ .x20) :
    (scanState state count).getReg reg = state.getReg reg := by
  rw [scanState]
  apply foldl_projection execInstrBr (fun s => s.getReg reg)
  intro instruction member current
  have member' := List.mem_of_mem_take member
  simp only [scanInstructions, List.mem_cons, List.not_mem_nil, or_false] at member'
  rcases member' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      h1, h5, h6, h10, h11, h20]
  split <;> first | rfl | (split_ifs <;> rfl)

theorem scanEnd_register_frame (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) (h20 : reg ≠ .x20) :
    (scanEnd state).getReg reg = state.getReg reg := by
  rw [scanEnd]
  exact scanState_register_frame state 11 reg h1 h5 h6 h10 h11 h20

theorem scanState_memory (state : State) (count : Nat) :
    (scanState state count).mem = state.mem := by
  rw [scanState]
  apply foldl_projection execInstrBr MachineState.mem
  intro instruction member current
  have member' := List.mem_of_mem_take member
  simp only [scanInstructions, List.mem_cons, List.not_mem_nil, or_false] at member'
  rcases member' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [execInstrBr, MachineState.setReg, MachineState.setPC]
  split <;> rfl

theorem scanEnd_memory (state : State) : (scanEnd state).mem = state.mem := by
  rw [scanEnd]
  exact scanState_memory state 11

private theorem guard_register (state : State) (reg : Reg) :
    (execInstrBr state (.BEQ .x20 .x0 112)).getReg reg = state.getReg reg := by
  simp only [execInstrBr]
  split <;> rfl

private theorem decrement_counter (state : State) :
    (execInstrBr state (.ADDI .x20 .x20 (-1))).getReg .x20 =
      state.getReg .x20 + signExtend12 (-1) := rfl

private theorem shiftCall_target (state : State) :
    (execInstrBr state (.JAL .x1 (-320))).getReg .x10 = state.getReg .x10 := rfl

private theorem set_remainder_target (state : State) :
    (execInstrBr state (.LUI .x10 536)).getReg .x10 = remainderAddress := rfl

theorem scanState_counter (state : State) (count : Nat) (afterDecrement : 2 ≤ count) :
    (scanState state count).getReg .x20 = bitIndex state := by
  have splitState : scanState state count =
      ((scanInstructions.drop 2).take (count - 2)).foldl execInstrBr (scanState state 2) := by
    have countEq : count = 2 + (count - 2) := by omega
    conv_lhs => rw [countEq]
    simp only [scanState, List.take_add, List.foldl_append]
  have preserved : (((scanInstructions.drop 2).take (count - 2)).foldl execInstrBr
      (scanState state 2)).getReg .x20 = (scanState state 2).getReg .x20 := by
    apply foldl_projection execInstrBr (fun s => s.getReg .x20)
    intro instruction member current
    have member := List.mem_of_mem_take member
    simp only [scanInstructions, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  rw [splitState, preserved, scanState_next state ⟨1, by decide⟩]
  change (execInstrBr (scanState state 1) (.ADDI .x20 .x20 (-1))).getReg .x20 = _
  rw [decrement_counter, scanState_next state ⟨0, by decide⟩, scanState_zero]
  change (execInstrBr state (.BEQ .x20 .x0 112)).getReg .x20 + signExtend12 (-1) = _
  rw [guard_register]
  rfl

theorem scanEnd_counter (state : State) :
    (scanEnd state).getReg .x20 = bitIndex state := by
  rw [scanEnd]
  exact scanState_counter state 11 (by decide)

theorem scanEnd_target (state : State) :
    (scanEnd state).getReg .x10 = remainderAddress := by
  rw [scanEnd, scanState_next state ⟨10, by decide⟩]
  change (execInstrBr (scanState state 10) (.JAL .x1 (-320))).getReg .x10 = _
  rw [shiftCall_target]
  rw [scanState_next state ⟨9, by decide⟩]
  exact set_remainder_target (scanState state 9)

theorem scanEnd_return (state : State) (running : state.getReg .x20 ≠ 0)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868)) :
    (scanEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 879) := by
  rw [scanEnd, scanState_next state ⟨10, by decide⟩]
  simp only [scanInstructions, List.getElem_cons_succ, List.getElem_cons_zero,
    execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg,
    beq_self_eq_true, ↓reduceIte]
  rw [scanState_pc state ⟨10, by decide⟩ running, pc]
  rfl

end HermiteSVP.RiscvCandidate.ProgramDiv
