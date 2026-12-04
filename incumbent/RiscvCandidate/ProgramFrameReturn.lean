import RiscvCandidate.ProgramFrame144
import RiscvCandidate.ProgramFast

/-! Shared restoration and return from the candidate's 144-byte frames. -/

namespace HermiteSVP.RiscvCandidate.ProgramFrame144

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def returnState (state : State) (count : Nat) : State :=
  { state with
    regs := prefixWrites savedReg
      (fun i => state.getMem (wordAddress (state.getReg .x2) (8 * i))) state.regs count
    pc := state.pc + BitVec.ofNat 64 (4 * count) }

def returnPop (state : State) : State := execInstrBr (returnState state 17) (.ADDI .x2 .x2 144)

def returnEnd (state : State) : State := execInstrBr (returnPop state) (.JALR .x0 .x1 0)

def returnInstruction (i : Nat) : Instr :=
  if i < 17 then .LD (savedReg i) .x2 (BitVec.ofNat 12 (8 * i))
  else if i = 17 then .ADDI .x2 .x2 144 else .JALR .x0 .x1 0

theorem return_decodes (index : Nat) (location : index = 688 ∨ index = 779 ∨ index = 911)
    (i : Fin 19) :
    (fastCode (index + i.val)).bind decodeInstruction =
      some (.base (returnInstruction i.val)) := by
  rcases location with rfl | rfl | rfl <;> fin_cases i <;> rfl

theorem returnState_zero (state : State) : returnState state 0 = state := by
  simp [returnState, prefixWrites_zero]

theorem returnState_pc (state : State) (count : Nat) :
    (returnState state count).pc = state.pc + BitVec.ofNat 64 (4 * count) := rfl

theorem returnState_mem (state : State) (count : Nat) :
    (returnState state count).mem = state.mem := rfl

theorem returnState_sp (state : State) (count : Nat) (bounded : count ≤ 17) :
    (returnState state count).getReg .x2 = state.getReg .x2 := by
  change prefixWrites _ _ _ count Reg.x2 = state.regs .x2
  exact prefixWrites_outside savedReg
    (fun i => state.getMem (wordAddress (state.getReg .x2) (8 * i))) state.regs count Reg.x2
    (fun i hi => Ne.symm (savedReg_ne_sp i (by omega)))

theorem returnState_raw_registers (state : State) (count : Nat) (reg : Reg)
    (outside : ∀ i < count, reg ≠ savedReg i) :
    (returnState state count).regs reg = state.regs reg :=
  prefixWrites_outside _ _ _ count reg outside

theorem returnState_registers (state : State) (count : Nat) (reg : Reg)
    (outside : ∀ i < count, reg ≠ savedReg i) :
    (returnState state count).getReg reg = state.getReg reg := by
  cases reg <;> first
    | rfl
    | exact returnState_raw_registers state count _ outside

theorem getReg_nonzero (state : State) (reg : Reg) (nonzero : reg ≠ .x0) :
    state.getReg reg = state.regs reg := by
  cases reg <;> first | contradiction | rfl

private theorem recordRegister (state : State) (oldRegs newRegs : Reg → Word)
    (oldPC newPC : Word) (reg : Reg) (value : Word) (nonzero : reg ≠ .x0)
    (registers : (fun r => if r == reg then value else oldRegs r) = newRegs)
    (pc : oldPC + 4 = newPC) :
    (({ state with regs := oldRegs, pc := oldPC }.setReg reg value).setPC (oldPC + 4)) =
      { state with regs := newRegs, pc := newPC } := by
  cases reg <;> first
    | contradiction
    | simp only [MachineState.setReg, MachineState.setPC, registers, pc]

theorem returnState_next (state : State) (i : Nat) (inside : i < 17) :
    execInstrBr (returnState state i) (.LD (savedReg i) .x2 (BitVec.ofNat 12 (8 * i))) =
      returnState state (i + 1) := by
  have pc : state.pc + BitVec.ofNat 64 (4 * i) + 4 =
      state.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]
    congr 1
  have nonzero := savedReg_ne_zero i inside
  simp only [execInstrBr, returnState_sp state i (by omega), frameOffset i inside]
  exact recordRegister state
    (prefixWrites savedReg
      (fun j => state.getMem (wordAddress (state.getReg .x2) (8 * j))) state.regs i)
    (prefixWrites savedReg
      (fun j => state.getMem (wordAddress (state.getReg .x2) (8 * j))) state.regs (i + 1))
    (state.pc + BitVec.ofNat 64 (4 * i))
    (state.pc + BitVec.ofNat 64 (4 * (i + 1)))
    (savedReg i) (state.getMem (wordAddress (state.getReg .x2) (8 * i))) nonzero
    (prefixWrites_succ_beq savedReg
      (fun j => state.getMem (wordAddress (state.getReg .x2) (8 * j))) state.regs i) pc

theorem returnState_saved (state : State) (count : Nat) (bounded : count ≤ 17)
    (i : Nat) (inside : i < count) :
    (returnState state count).getReg (savedReg i) =
      state.getMem (wordAddress (state.getReg .x2) (8 * i)) := by
  rw [getReg_nonzero _ _ (savedReg_ne_zero i (by omega))]
  apply prefixWrites_inside _ _ _ count i inside
  intro j hj k hk equal
  exact congrArg Fin.val (savedReg_injective ⟨j, by omega⟩ ⟨k, by omega⟩ equal)

attribute [irreducible] returnState returnPop returnEnd

theorem returnPop_pc (state : State) : (returnPop state).pc = state.pc + 72 := by
  simp [returnPop, execInstrBr, MachineState.setPC, MachineState.setReg, returnState_pc,
    BitVec.add_assoc]

theorem returnPop_sp (state : State) : (returnPop state).getReg .x2 = state.getReg .x2 + 144 := by
  have sp : (returnState state 17).regs .x2 = state.getReg .x2 :=
    returnState_sp state 17 (by decide)
  simp [returnPop, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg,
    signExtend12, sp]

theorem returnPop_other (state : State) (reg : Reg) (other : reg ≠ .x2) :
    (returnPop state).getReg reg = (returnState state 17).getReg reg := by
  simp [returnPop, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg, other]

theorem run_return (state : State) (index : Nat)
    (location : index = 688 ∨ index = 779 ∨ index = 911)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (safe : RegionSafe (state.getReg .x2) 144) :
    Runs Program.image state (returnEnd state) 19 19 := by
  have trace (i : Fin 17) :
      ∃ instruction, fetch Program.image (returnState state i.val) = some instruction ∧
        ordinaryStep (returnState state i.val) instruction =
          some (returnState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (.LD (savedReg i.val) .x2 (BitVec.ofNat 12 (8 * i.val))), ?_, ?_, rfl⟩
    · have here : (returnState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (index + i.val)) := by
        rw [returnState_pc, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (index + i.val) _
        (by rcases location with rfl | rfl | rfl <;> omega) here
      have code := return_decodes index location ⟨i.val, by omega⟩
      simpa only [returnInstruction, if_pos i.isLt] using code
    · have access : accessValid ((returnState state i.val).getReg .x2 +
          signExtend12 (BitVec.ofNat 12 (8 * i.val))) 8 = true := by
        rw [returnState_sp state i.val (by omega), frameOffset i.val i.isLt]
        exact wordAddress_access safe (8 * i.val) (by omega) (by omega)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, access, ↓reduceIte,
        returnState_next state i.val i.isLt]
  have loads := Runs.trace (returnState state) 17 1 (fun i hi => trace ⟨i, hi⟩)
  rw [returnState_zero] at loads
  have popRun : Runs Program.image (returnState state 17) (returnPop state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.ADDI .x2 .x2 144))
    · apply fetch_fast Program.image _ (index + 17) _
        (by rcases location with rfl | rfl | rfl <;> decide)
      · rw [returnState_pc, pc, ← BitVec.ofNat_add]
        congr 1
      · exact return_decodes index location ⟨17, by decide⟩
    · simp only [returnPop, ordinaryStep, memoryArgumentsValid, memAccess, ↓reduceIte]
  have jumpRun : Runs Program.image (returnPop state) (returnEnd state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.JALR .x0 .x1 0))
    · apply fetch_fast Program.image _ (index + 18) _
        (by rcases location with rfl | rfl | rfl <;> decide)
      · rw [returnPop_pc, pc]
        change BitVec.ofNat 64 (4096 + 4 * index) + BitVec.ofNat 64 72 = _
        rw [← BitVec.ofNat_add]
        congr 1
      · exact return_decodes index location ⟨18, by decide⟩
    · simp only [returnEnd, ordinaryStep, memoryArgumentsValid, memAccess, ↓reduceIte]
  exact (loads.thenDo popRun).thenDo jumpRun

theorem returnEnd_pc (state : State) :
    (returnEnd state).pc = state.getMem (state.getReg .x2) &&& ~~~(1 : BitVec 64) := by
  have saved := returnState_saved state 17 (by decide) 0 (by decide)
  have saved' : (returnState state 17).getReg .x1 = state.getMem (state.getReg .x2) := by
    simpa [savedReg, savedRegisters, wordAddress] using saved
  simp only [returnEnd, execInstrBr, MachineState.setReg, MachineState.setPC,
    signExtend12, BitVec.add_zero]
  rw [returnPop_other _ .x1 (by decide), saved']
  simp

theorem returnEnd_sp (state : State) :
    (returnEnd state).getReg .x2 = state.getReg .x2 + 144 := by
  rw [returnEnd]
  simpa [execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg] using
    returnPop_sp state

theorem returnEnd_memory (state : State) : (returnEnd state).mem = state.mem := by
  simp [returnEnd, returnPop, execInstrBr, MachineState.setReg, MachineState.setPC, returnState_mem]

theorem returnEnd_saved (state : State) (i : Fin 17) :
    (returnEnd state).getReg (savedReg i.val) =
      state.getMem (wordAddress (state.getReg .x2) (8 * i.val)) := by
  have pop := returnPop_other state (savedReg i.val) (savedReg_ne_sp i.val i.isLt)
  have same : (returnEnd state).getReg (savedReg i.val) =
      (returnPop state).getReg (savedReg i.val) := by
    simp [returnEnd, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]
  rw [same, pop]
  exact returnState_saved state 17 (by decide) i.val i.isLt

theorem returnEnd_registers (state : State) (reg : Reg) (notSp : reg ≠ .x2)
    (outside : ∀ i < 17, reg ≠ savedReg i) :
    (returnEnd state).getReg reg = state.getReg reg := by
  have same : (returnEnd state).getReg reg = (returnPop state).getReg reg := by
    simp [returnEnd, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]
  rw [same, returnPop_other state reg notSp]
  exact returnState_registers state 17 reg outside

end HermiteSVP.RiscvCandidate.ProgramFrame144
