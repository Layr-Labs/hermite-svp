import RiscvCandidate.ProgramLayout
import RiscvCandidate.Execution
import RiscvCandidate.PrefixWrites
import RiscvCandidate.ProgramFast

/-!
The identical 144-byte stack frame used by signed addition, multiplication and
division. The entry saves x1 and x16–x31; the exit restores them and returns.
-/

namespace HermiteSVP.RiscvCandidate.ProgramFrame144

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def savedRegisters : List Reg :=
  [.x1, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23,
   .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

def savedReg (i : Nat) : Reg := savedRegisters[i]?.getD .x0

theorem savedReg_ne_sp (i : Nat) (inside : i < 17) : savedReg i ≠ .x2 := by
  interval_cases i <;> decide

theorem savedReg_ne_zero (i : Nat) (inside : i < 17) : savedReg i ≠ .x0 := by
  interval_cases i <;> decide

theorem savedReg_injective (i j : Fin 17) : savedReg i.val = savedReg j.val → i = j := by
  revert i j
  decide

def frameBase (state : State) : BitVec 64 := state.getReg .x2 + signExtend12 (-144)

def saveStart (state : State) : State :=
  (state.setReg .x2 (frameBase state)).setPC (state.pc + 4)

def saveState (state : State) (count : Nat) : State :=
  { saveStart state with
    mem := prefixWrites (fun i => wordAddress (frameBase state) (8 * i))
      (fun i => state.getReg (savedReg i)) state.mem count
    pc := state.pc + BitVec.ofNat 64 (4 * (count + 1)) }

def saveEnd (state : State) : State := saveState state 17

def saveInstruction (i : Nat) : Instr :=
  if i = 0 then .ADDI .x2 .x2 (-144)
  else .SD .x2 (savedReg (i - 1)) (BitVec.ofNat 12 (8 * (i - 1)))

theorem save_decodes (index : Nat) (location : False ∨ False ∨ index = 836)
    (i : Fin 18) :
    (fastCode (index + i.val)).bind decodeInstruction =
      some (.base (saveInstruction i.val)) := by
  rcases location with hf | hf | rfl <;> (try exact absurd hf id) <;> fin_cases i <;> rfl

theorem saveState_zero (state : State) : saveState state 0 = saveStart state := by
  simp [saveState, prefixWrites_zero, saveStart, MachineState.setPC, MachineState.setReg]

theorem saveState_sp (state : State) (count : Nat) :
    (saveState state count).getReg .x2 = frameBase state := by
  simp [saveState, saveStart, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem saveState_registers (state : State) (count : Nat) (reg : Reg) (other : reg ≠ .x2) :
    (saveState state count).getReg reg = state.getReg reg := by
  simp [saveState, saveStart, MachineState.setPC, MachineState.setReg, MachineState.getReg, other]

theorem saveState_pc (state : State) (count : Nat) :
    (saveState state count).pc = state.pc + BitVec.ofNat 64 (4 * (count + 1)) := rfl

theorem saveState_mem (state : State) (count : Nat) :
    (saveState state count).mem =
      prefixWrites (fun i => wordAddress (frameBase state) (8 * i))
        (fun i => state.getReg (savedReg i)) state.mem count := rfl

theorem frameOffset (i : Nat) (inside : i < 17) :
    signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by
  interval_cases i <;> rfl

private theorem recordStore (state : State) (oldMem newMem : Word → Word)
    (oldPC newPC address value : Word)
    (memory : (fun a => if a == address then value else oldMem a) = newMem)
    (pc : oldPC + 4 = newPC) :
    (({ state with mem := oldMem, pc := oldPC }.setMem address value).setPC (oldPC + 4)) =
      { state with mem := newMem, pc := newPC } := by
  simp only [MachineState.setMem, MachineState.setPC, memory, pc]

theorem saveState_next (state : State) (i : Nat) (inside : i < 17) :
    execInstrBr (saveState state i) (.SD .x2 (savedReg i) (BitVec.ofNat 12 (8 * i))) =
      saveState state (i + 1) := by
  simp only [execInstrBr, saveState_sp,
    saveState_registers state i (savedReg i) (savedReg_ne_sp i inside), frameOffset i inside]
  have pc : state.pc + BitVec.ofNat 64 (4 * (i + 1)) + 4 =
      state.pc + BitVec.ofNat 64 (4 * (i + 1 + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (4 * (i + 1)) + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]
    congr 1
  exact recordStore (saveStart state)
    (prefixWrites (fun j => wordAddress (frameBase state) (8 * j))
      (fun j => state.getReg (savedReg j)) state.mem i)
    (prefixWrites (fun j => wordAddress (frameBase state) (8 * j))
      (fun j => state.getReg (savedReg j)) state.mem (i + 1))
    (state.pc + BitVec.ofNat 64 (4 * (i + 1)))
    (state.pc + BitVec.ofNat 64 (4 * (i + 1 + 1)))
    (wordAddress (frameBase state) (8 * i)) (state.getReg (savedReg i))
    (prefixWrites_succ_beq (fun j => wordAddress (frameBase state) (8 * j))
      (fun j => state.getReg (savedReg j)) state.mem i) pc

attribute [irreducible] saveState

theorem run_save (state : State) (index : Nat)
    (location : False ∨ False ∨ index = 836)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (safe : RegionSafe (frameBase state) 144) :
    Runs Program.image state (saveEnd state) 18 18 := by
  have startRun : Runs Program.image state (saveStart state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.ADDI .x2 .x2 (-144)))
    · apply fetch_fast Program.image state index _ (by rcases location with hf | hf | rfl <;> (try exact absurd hf id) <;> decide) pc
      exact save_decodes index location ⟨0, by decide⟩
    · rfl
  have trace (i : Fin 17) :
      ∃ instruction, fetch Program.image (saveState state i.val) = some instruction ∧
        ordinaryStep (saveState state i.val) instruction =
          some (saveState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (.SD .x2 (savedReg i.val) (BitVec.ofNat 12 (8 * i.val))), ?_, ?_, rfl⟩
    · have here : (saveState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (index + (i.val + 1))) := by
        rw [saveState_pc, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (index + (i.val + 1)) _
        (by rcases location with hf | hf | rfl <;> (try exact absurd hf id) <;> omega) here
      have code := save_decodes index location ⟨i.val + 1, by omega⟩
      simpa [saveInstruction] using code
    · have access : accessValid ((saveState state i.val).getReg .x2 +
          signExtend12 (BitVec.ofNat 12 (8 * i.val))) 8 = true := by
        rw [saveState_sp, frameOffset i.val i.isLt]
        exact wordAddress_access safe (8 * i.val) (by omega) (by omega)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, access, ↓reduceIte,
        saveState_next state i.val i.isLt]
  have rest := Runs.trace (saveState state) 17 1 (fun i hi => trace ⟨i, hi⟩)
  rw [saveState_zero] at rest
  exact startRun.thenDo rest

theorem saveEnd_pc (state : State) :
    (saveEnd state).pc = state.pc + 72 := saveState_pc state 17

theorem saveEnd_sp (state : State) :
    (saveEnd state).getReg .x2 = frameBase state := saveState_sp state 17

theorem saveEnd_registers (state : State) (reg : Reg) (other : reg ≠ .x2) :
    (saveEnd state).getReg reg = state.getReg reg := saveState_registers state 17 reg other

theorem saveEnd_memory_frame (state : State) (address : BitVec 64)
    (outside : ∀ i < 17, address ≠ wordAddress (frameBase state) (8 * i)) :
    (saveEnd state).getMem address = state.getMem address := by
  change (saveState state 17).mem address = state.mem address
  rw [saveState_mem]
  exact prefixWrites_outside _ _ _ 17 address outside

theorem saveEnd_saved (state : State) (safe : RegionSafe (frameBase state) 144)
    (i : Fin 17) :
    (saveEnd state).getMem (wordAddress (frameBase state) (8 * i.val)) =
      state.getReg (savedReg i.val) := by
  change (saveState state 17).mem _ = _
  rw [saveState_mem]
  apply prefixWrites_inside _ _ _ 17 i.val i.isLt
  intro j hj k hk equal
  have offsets := (wordAddress_injective safe (8 * j) (8 * k) (by omega) (by omega)).mp equal
  omega

end HermiteSVP.RiscvCandidate.ProgramFrame144
