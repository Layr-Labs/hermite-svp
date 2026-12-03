import RiscvCandidate.Program
import RiscvCandidate.LimbAddSub
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def addCoreInstructions : List Instr :=
  [.ADD .x8 .x6 .x7, .ADD .x8 .x8 .x23, .SRLI .x23 .x8 32,
   .SLLI .x8 .x8 32, .SRLI .x8 .x8 32]

def subCoreInstructions : List Instr :=
  [.ADD .x7 .x7 .x23, .SUB .x8 .x6 .x7, .SLTU .x23 .x6 .x7,
   .SLLI .x8 .x8 32, .SRLI .x8 .x8 32]

def coreInstructions (addition : Bool) : List Instr :=
  if addition then addCoreInstructions else subCoreInstructions

def coreIndex (addition : Bool) : Nat := if addition then 665 else 634

def coreState (addition : Bool) (state : State) (i : Nat) : State :=
  ((coreInstructions addition).take i).foldl execInstrBr state

def coreEnd (addition : Bool) (state : State) : State := coreState addition state 5

theorem coreState_next (addition : Bool) (state : State) (i : Fin 5) :
    coreState addition state (i.val + 1) =
      execInstrBr (coreState addition state i.val)
        ((coreInstructions addition)[i.val]'(by
          cases addition <;> simp [coreInstructions, addCoreInstructions, subCoreInstructions])) := by
  simp only [coreState,
    List.take_succ_eq_append_getElem (show i.val < (coreInstructions addition).length by
      cases addition <;> simp [coreInstructions, addCoreInstructions, subCoreInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem coreState_pc (addition : Bool) (state : State) (i : Fin 6) :
    (coreState addition state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  cases addition <;> fin_cases i <;>
    simp [coreState, coreInstructions, addCoreInstructions, subCoreInstructions,
      execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

private theorem core_code (addition : Bool) (i : Fin 5) :
    (fastCode (coreIndex addition + i.val)).bind decodeInstruction =
      some (.base ((coreInstructions addition)[i.val]'(by
        cases addition <;> simp [coreInstructions, addCoreInstructions, subCoreInstructions]))) := by
  cases addition <;> fin_cases i <;> rfl

theorem run_core (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * coreIndex addition)) :
    Runs Program.image state (coreEnd addition state) 5 5 := by
  have trace (i : Fin 5) :
      ∃ instruction, fetch Program.image (coreState addition state i.val) = some instruction ∧
        ordinaryStep (coreState addition state i.val) instruction =
          some (coreState addition state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base ((coreInstructions addition)[i.val]'(by
      cases addition <;> simp [coreInstructions, addCoreInstructions, subCoreInstructions])),
      ?_, ?_, ?_⟩
    · have here : (coreState addition state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (coreIndex addition + i.val)) := by
        have position := coreState_pc addition state ⟨i.val, by omega⟩
        change (coreState addition state i.val).pc =
          state.pc + BitVec.ofNat 64 (4 * i.val) at position
        rw [position, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      exact fetch_fast Program.image _ (coreIndex addition + i.val) _
        (by have bound : coreIndex addition ≤ 665 := by cases addition <;> decide
            omega) here (core_code addition i)
    · rw [coreState_next]
      cases addition <;> fin_cases i <;> rfl
    · cases addition <;> fin_cases i <;> rfl
  exact Runs.trace (coreState addition state) 5 1 (fun i hi => trace ⟨i, hi⟩)

theorem addCore_registers (state : State) :
    (coreEnd true state).getReg .x8 =
        (((state.getReg .x6 + state.getReg .x7 + state.getReg .x23) <<< 32) >>> 32) ∧
      (coreEnd true state).getReg .x23 =
        (state.getReg .x6 + state.getReg .x7 + state.getReg .x23) >>> 32 := by
  simp [coreEnd, coreState, coreInstructions, addCoreInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC]

theorem subCore_registers (state : State) :
    (coreEnd false state).getReg .x8 =
        (((state.getReg .x6 - (state.getReg .x7 + state.getReg .x23)) <<< 32) >>> 32) ∧
      (coreEnd false state).getReg .x23 =
        (if BitVec.ult (state.getReg .x6) (state.getReg .x7 + state.getReg .x23) then
          1 else 0) := by
  simp [coreEnd, coreState, coreInstructions, subCoreInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC]
  split_ifs <;> simp_all

theorem addCore_exact (state : State)
    (left : (state.getReg .x6).toNat < limbBase)
    (right : (state.getReg .x7).toNat < limbBase)
    (carry : (state.getReg .x23).toNat < 2) :
    let total := (state.getReg .x6).toNat + (state.getReg .x7).toNat +
      (state.getReg .x23).toNat
    ((coreEnd true state).getReg .x8).toNat = total % limbBase ∧
      ((coreEnd true state).getReg .x23).toNat = total / limbBase := by
  dsimp
  rw [(addCore_registers state).1, (addCore_registers state).2,
    lowLimb32_toNat, highLimb32_toNat, addLimb_word_exact _ _ _ left right carry]
  exact ⟨rfl, rfl⟩

theorem subCore_exact (state : State)
    (left : (state.getReg .x6).toNat < limbBase)
    (right : (state.getReg .x7).toNat < limbBase)
    (borrow : (state.getReg .x23).toNat < 2) :
    let result := subLimb (state.getReg .x6).toNat (state.getReg .x7).toNat
      (state.getReg .x23).toNat
    ((coreEnd false state).getReg .x8).toNat = result.1 ∧
      ((coreEnd false state).getReg .x23).toNat = result.2 := by
  dsimp
  obtain ⟨low, high⟩ := subLimb_word_exact _ _ _ left right borrow
  rw [(subCore_registers state).1, (subCore_registers state).2]
  refine ⟨low, ?_⟩
  have bitValue (b : Bool) :
      (if b then (1 : BitVec 64) else 0).toNat = (if b then 1 else 0 : Nat) := by
    cases b <;> rfl
  exact (bitValue _).trans high

theorem core_memory (addition : Bool) (state : State) :
    (coreEnd addition state).mem = state.mem := by
  cases addition <;> rfl

theorem coreEnd_pc (addition : Bool) (state : State) :
    (coreEnd addition state).pc = state.pc + 20 :=
  coreState_pc addition state ⟨5, by decide⟩

theorem core_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h7 : reg ≠ .x7) (h8 : reg ≠ .x8) (h23 : reg ≠ .x23) :
    (coreEnd addition state).getReg reg = state.getReg reg := by
  cases addition <;>
    simp [coreEnd, coreState, coreInstructions, addCoreInstructions, subCoreInstructions,
      execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      h7, h8, h23]

attribute [irreducible] coreState coreEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
