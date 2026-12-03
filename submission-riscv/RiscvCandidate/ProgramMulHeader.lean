import RiscvCandidate.ProgramMulLoad
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
set_option maxRecDepth 4096

def capacityAdd (state : State) : State := execInstrBr state (.ADD .x21 .x19 .x20)
def capacityLimit (state : State) : State := execInstrBr (capacityAdd state) (.ADDI .x5 .x0 256)
def capacityEnd (state : State) : State := execInstrBr (capacityLimit state) (.BLTU .x5 .x21 (-880))

theorem capacityEnd_registers (state : State) :
    (capacityEnd state).getReg .x21 = state.getReg .x19 + state.getReg .x20 := by
  have branch (s : State) (reg : Reg) :
      (execInstrBr s (.BLTU .x5 .x21 (-880))).getReg reg = s.getReg reg := by
    change (if (s.getReg .x5).ult (s.getReg .x21) then
      s.setPC (s.pc + signExtend13 (-880)) else s.setPC (s.pc + 4)).getReg reg = _
    rw [apply_ite (fun t : State => t.getReg reg)]
    simp only [MachineState.getReg_setPC, ite_self]
  rw [capacityEnd, branch]
  simp [capacityLimit, capacityAdd, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC]

theorem capacityEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h21 : reg ≠ .x21) :
    (capacityEnd state).getReg reg = state.getReg reg := by
  have branch (s : State) :
      (execInstrBr s (.BLTU .x5 .x21 (-880))).getReg reg = s.getReg reg := by
    change (if (s.getReg .x5).ult (s.getReg .x21) then
      s.setPC (s.pc + signExtend13 (-880)) else s.setPC (s.pc + 4)).getReg reg = _
    rw [apply_ite (fun t : State => t.getReg reg)]
    simp only [MachineState.getReg_setPC, ite_self]
  rw [capacityEnd, branch]
  simp [capacityLimit, capacityAdd, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, h5, h21]

theorem capacityEnd_memory (state : State) (address : BitVec 64) :
    (capacityEnd state).getMem address = state.getMem address := by
  have branch (s : State) :
      (execInstrBr s (.BLTU .x5 .x21 (-880))).getMem address = s.getMem address := by
    change (if (s.getReg .x5).ult (s.getReg .x21) then
      s.setPC (s.pc + signExtend13 (-880)) else s.setPC (s.pc + 4)).getMem address = _
    rw [apply_ite (fun t : State => t.getMem address)]
    simp only [MachineState.getMem_setPC, ite_self]
  rw [capacityEnd, branch]
  rfl

theorem capacityEnd_pc (leftCount rightCount : Nat) (state : State)
    (fit : leftCount + rightCount ≤ 256)
    (left : state.getReg .x19 = BitVec.ofNat 64 leftCount)
    (right : state.getReg .x20 = BitVec.ofNat 64 rightCount) :
    (capacityEnd state).pc = state.pc + 12 := by
  have condition : (256#64).ult (BitVec.ofNat 64 leftCount + BitVec.ofNat 64 rightCount) = false := by
    rw [← BitVec.ofNat_add]
    change decide (256 < (leftCount + rightCount) % 2^64) = false
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have rawLeft : state.regs .x19 = BitVec.ofNat 64 leftCount := left
  have rawRight : state.regs .x20 = BitVec.ofNat 64 rightCount := right
  simp [capacityEnd, capacityLimit, capacityAdd, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, signExtend12, rawLeft, rawRight, condition,
    BitVec.add_assoc]

theorem run_capacity (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 732)) :
    Runs Program.image state (capacityEnd state) 3 3 := by
  have first : Runs Program.image state (capacityAdd state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 732 (.base (.ADD .x21 .x19 .x20))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (capacityAdd state) (capacityLimit state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (capacityAdd state) 733
      (.base (.ADDI .x5 .x0 256)) (by decide)
      (by simp [capacityAdd, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  have third : Runs Program.image (capacityLimit state) (capacityEnd state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (capacityLimit state) 734
      (.base (.BLTU .x5 .x21 (-880))) (by decide)
      (by simp [capacityLimit, capacityAdd, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  exact (first.thenDo second).thenDo third

def headerInstructions : List Instr :=
  [.SD .x16 .x21 8, .LD .x5 .x17 0, .LD .x6 .x18 0, .XOR .x5 .x5 .x6,
    .SD .x16 .x5 0, .ADDI .x5 .x16 16, .ADDI .x6 .x21 0]
def headerState (state : State) (i : Nat) : State :=
  (headerInstructions.take i).foldl execInstrBr state
def headerEnd (state : State) : State := headerState state 7

theorem header_decodes (i : Fin 7) :
    (fastCode (735 + i.val)).bind decodeInstruction =
      some (.base headerInstructions[i.val]) := by fin_cases i <;> rfl

theorem headerState_next (state : State) (i : Fin 7) :
    headerState state (i.val + 1) = execInstrBr (headerState state i.val) headerInstructions[i.val] := by
  simp only [headerState, List.take_succ_eq_append_getElem
    (show i.val < headerInstructions.length by simp [headerInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem headerState_pc (state : State) (i : Fin 7) :
    (headerState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> simp [headerState, headerInstructions, execInstrBr, MachineState.setPC,
    BitVec.add_assoc]

theorem headerEnd_pc (state : State) : (headerEnd state).pc = state.pc + 28 := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.setPC, BitVec.add_assoc]

theorem headerEnd_registers (state : State) :
    (headerEnd state).getReg .x5 = wordAddress (state.getReg .x16) 16 ∧
    (headerEnd state).getReg .x6 = state.getReg .x21 := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, MachineState.setMem, wordAddress, signExtend12]

theorem headerEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) :
    (headerEnd state).getReg reg = state.getReg reg := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, MachineState.setMem, h5, h6]

theorem headerEnd_memory (state : State) (address : BitVec 64)
    (left : state.getReg .x17 ≠ state.getReg .x16 + 8#64)
    (right : state.getReg .x18 ≠ state.getReg .x16 + 8#64) :
    (headerEnd state).getMem address =
      if address = state.getReg .x16 then
        state.getMem (state.getReg .x17) ^^^ state.getMem (state.getReg .x18)
      else if address = state.getReg .x16 + 8#64 then state.getReg .x21
      else state.getMem address := by
  have rawLeft : state.regs .x17 ≠ state.regs .x16 + 8#64 := left
  have rawRight : state.regs .x18 ≠ state.regs .x16 + 8#64 := right
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, MachineState.setMem, MachineState.getMem,
    signExtend12, rawLeft, rawRight]
  rfl

theorem headerState_zero (state : State) : headerState state 0 = state := rfl
attribute [irreducible] headerState headerEnd

theorem run_header (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 735))
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (headerEnd state) 7 7 := by
  have trace (i : Fin 7) :
      ∃ instruction, fetch Program.image (headerState state i.val) = some instruction ∧
        ordinaryStep (headerState state i.val) instruction =
          some (headerState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base headerInstructions[i.val], ?_, ?_, ?_⟩
    · apply fetch_fast Program.image _ (735 + i.val) _ (by omega)
      · rw [headerState_pc, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      · exact header_decodes i
    · rw [headerState_next]
      fin_cases i
      · rw [headerState_zero]
        change (if accessValid (state.getReg .x16 + signExtend12 8) 8 then some _ else none) = _
        apply if_pos
        exact slotWord_access destinationSafe 1 (by decide)
      · change (if accessValid ((headerState state 1).getReg .x17 + signExtend12 0) 8
          then some _ else none) = _
        apply if_pos
        have address : (headerState state 1).getReg .x17 + signExtend12 0 =
            wordAddress (state.getReg .x17) 0 := by
          simp [headerState, headerInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, MachineState.setMem, wordAddress, signExtend12]
        rw [address]
        exact slotWord_access leftSafe 0 (by decide)
      · change (if accessValid ((headerState state 2).getReg .x18 + signExtend12 0) 8
          then some _ else none) = _
        apply if_pos
        have address : (headerState state 2).getReg .x18 + signExtend12 0 =
            wordAddress (state.getReg .x18) 0 := by
          simp [headerState, headerInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, MachineState.setMem, wordAddress, signExtend12]
        rw [address]
        exact slotWord_access rightSafe 0 (by decide)
      · rfl
      · change (if accessValid ((headerState state 4).getReg .x16 + signExtend12 0) 8
          then some _ else none) = _
        apply if_pos
        have address : (headerState state 4).getReg .x16 + signExtend12 0 =
            wordAddress (state.getReg .x16) 0 := by
          simp [headerState, headerInstructions, execInstrBr, MachineState.getReg,
            MachineState.setReg, MachineState.setPC, MachineState.setMem, wordAddress, signExtend12]
        rw [address]
        exact slotWord_access destinationSafe 0 (by decide)
      · rfl
      · rfl
    · fin_cases i <;> rfl
  simpa only [headerState_zero, headerEnd, Nat.one_mul] using
    Runs.trace (headerState state) 7 1 (fun i hi => trace ⟨i, hi⟩)

end HermiteSVP.RiscvCandidate.ProgramMul
