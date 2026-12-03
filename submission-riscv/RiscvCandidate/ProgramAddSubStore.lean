import RiscvCandidate.ProgramAddSubCore
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def digitLoopIndex (addition : Bool) : Nat := if addition then 655 else 626

def storeInstructions (addition : Bool) : List Instr :=
  [.ADD .x5 .x16 .x5, .SD .x5 .x8 16, .ADDI .x22 .x22 1,
   .JAL .x0 (if addition then -72 else -64)]

def storeState (addition : Bool) (state : State) (i : Nat) : State :=
  ((storeInstructions addition).take i).foldl execInstrBr state

def storeEnd (addition : Bool) (state : State) : State := storeState addition state 4

theorem storeState_next (addition : Bool) (state : State) (i : Fin 4) :
    storeState addition state (i.val + 1) =
      execInstrBr (storeState addition state i.val)
        ((storeInstructions addition)[i.val]'(by simp [storeInstructions])) := by
  simp only [storeState,
    List.take_succ_eq_append_getElem
      (show i.val < (storeInstructions addition).length by simp [storeInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem storeState_pc (addition : Bool) (state : State) (i : Fin 4) :
    (storeState addition state i.val).pc =
      state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [storeState, storeInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

private theorem store_code (addition : Bool) (i : Fin 4) :
    (fastCode (coreIndex addition + 5 + i.val)).bind decodeInstruction =
      some (.base ((storeInstructions addition)[i.val]'(by simp [storeInstructions]))) := by
  cases addition <;> fin_cases i <;> rfl

theorem run_store (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (coreIndex addition + 5)))
    (destination : accessValid (state.getReg .x16 + state.getReg .x5 + 16) 8 = true) :
    Runs Program.image state (storeEnd addition state) 4 4 := by
  have trace (i : Fin 4) :
      ∃ instruction, fetch Program.image (storeState addition state i.val) = some instruction ∧
        ordinaryStep (storeState addition state i.val) instruction =
          some (storeState addition state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base ((storeInstructions addition)[i.val]'(by simp [storeInstructions])),
      ?_, ?_, ?_⟩
    · have here : (storeState addition state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (coreIndex addition + 5 + i.val)) := by
        rw [storeState_pc addition state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      exact fetch_fast Program.image _ (coreIndex addition + 5 + i.val) _
        (by have bound : coreIndex addition ≤ 665 := by cases addition <;> decide
            omega) here (store_code addition i)
    · rw [storeState_next]
      fin_cases i <;> try rfl
      change (if accessValid (state.getReg .x16 + state.getReg .x5 + 16) 8
        then some _ else none) = _
      exact if_pos destination
    · fin_cases i <;> rfl
  exact Runs.trace (storeState addition state) 4 1 (fun i hi => trace ⟨i, hi⟩)

theorem storeEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (storeEnd addition state).getMem address =
      if address = state.getReg .x16 + state.getReg .x5 + 16 then state.getReg .x8
      else state.getMem address := by
  simp [storeEnd, storeState, storeInstructions, execInstrBr, signExtend12,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.getMem, MachineState.setMem]
  split_ifs <;> simp_all

theorem storeEnd_counter (addition : Bool) (state : State) :
    (storeEnd addition state).getReg .x22 = state.getReg .x22 + 1 := by
  simp [storeEnd, storeState, storeInstructions, execInstrBr, signExtend12,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]

theorem storeEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h22 : reg ≠ .x22) :
    (storeEnd addition state).getReg reg = state.getReg reg := by
  simp [storeEnd, storeState, storeInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem,
    h5, h22]

theorem storeEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (coreIndex addition + 5))) :
    (storeEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition) := by
  cases addition <;>
    simp [storeEnd, storeState, storeInstructions, execInstrBr, signExtend21,
      MachineState.setPC, pc, coreIndex, digitLoopIndex]

def coreStoredEnd (addition : Bool) (state : State) : State :=
  storeEnd addition (coreEnd addition state)

/-- The image's arithmetic core and result store take nine ordinary steps. -/
theorem run_coreStored (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * coreIndex addition))
    (destination : accessValid (state.getReg .x16 + state.getReg .x5 + 16) 8 = true) :
    Runs Program.image state (coreStoredEnd addition state) 9 9 := by
  have middlePC : (coreEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * (coreIndex addition + 5)) := by
    rw [coreEnd_pc, pc]
    cases addition <;> rfl
  have middleDestination : accessValid
      ((coreEnd addition state).getReg .x16 + (coreEnd addition state).getReg .x5 + 16) 8 =
      true := by
    rw [core_preserves_register addition state .x16 (by decide) (by decide) (by decide),
      core_preserves_register addition state .x5 (by decide) (by decide) (by decide)]
    exact destination
  exact (run_core addition state pc).thenDo
    (run_store addition (coreEnd addition state) middlePC middleDestination)

theorem coreStoredEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (coreStoredEnd addition state).getMem address =
      if address = state.getReg .x16 + state.getReg .x5 + 16 then
        (coreEnd addition state).getReg .x8
      else state.getMem address := by
  rw [coreStoredEnd, storeEnd_memory,
    core_preserves_register addition state .x16 (by decide) (by decide) (by decide),
    core_preserves_register addition state .x5 (by decide) (by decide) (by decide)]
  simp only [MachineState.getMem, core_memory]

theorem coreStoredEnd_counter (addition : Bool) (state : State) :
    (coreStoredEnd addition state).getReg .x22 = state.getReg .x22 + 1 := by
  rw [coreStoredEnd, storeEnd_counter,
    core_preserves_register addition state .x22 (by decide) (by decide) (by decide)]

theorem coreStoredEnd_carry (addition : Bool) (state : State) :
    (coreStoredEnd addition state).getReg .x23 = (coreEnd addition state).getReg .x23 := by
  exact storeEnd_preserves_register addition _ .x23 (by decide) (by decide)

theorem coreStoredEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * coreIndex addition)) :
    (coreStoredEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition) := by
  apply storeEnd_pc
  rw [coreEnd_pc, pc]
  cases addition <;> rfl

theorem coreStoredEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8)
    (h22 : reg ≠ .x22) (h23 : reg ≠ .x23) :
    (coreStoredEnd addition state).getReg reg = state.getReg reg := by
  rw [coreStoredEnd, storeEnd_preserves_register addition _ reg h5 h22,
    core_preserves_register addition state reg h7 h8 h23]

attribute [irreducible] storeState storeEnd coreStoredEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
