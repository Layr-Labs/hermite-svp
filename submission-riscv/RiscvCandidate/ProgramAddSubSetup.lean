import RiscvCandidate.ProgramAddSubLoad
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def digitLimit (addition : Bool) : Reg := if addition then .x24 else .x20
def digitExitOffset (addition : Bool) : BitVec 13 := if addition then 76 else 68
def digitActive (addition : Bool) (state : State) : Bool :=
  BitVec.ult (state.getReg .x22) (state.getReg (digitLimit addition))

def digitGuardState (addition : Bool) (state : State) : State :=
  execInstrBr state (.BGEU .x22 (digitLimit addition) (digitExitOffset addition))

def setupTailInstructions (addition : Bool) : List Instr :=
  if addition then [.SLLI .x5 .x22 3, .ADDI .x6 .x0 0, .ADDI .x7 .x0 0]
  else [.SLLI .x5 .x22 3, .ADD .x6 .x17 .x5, .LD .x6 .x6 16, .ADDI .x7 .x0 0]

def setupTailCount (addition : Bool) : Nat := if addition then 3 else 4
def setupTailState (addition : Bool) (state : State) (i : Nat) : State :=
  ((setupTailInstructions addition).take i).foldl execInstrBr state
def setupTailEnd (addition : Bool) (state : State) : State :=
  setupTailState addition state (setupTailCount addition)
def setupEnd (addition : Bool) (state : State) : State :=
  setupTailEnd addition (digitGuardState addition state)

theorem setupTailState_zero (addition : Bool) (state : State) :
    setupTailState addition state 0 = state := by simp [setupTailState]

theorem digitGuard_registers (addition : Bool) (state : State) (reg : Reg) :
    (digitGuardState addition state).getReg reg = state.getReg reg :=
  bgeu_register _ _ _ _ _

theorem digitGuard_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (digitGuardState addition state).getMem address = state.getMem address :=
  bgeu_memory _ _ _ _ _

theorem digitGuard_pc (addition : Bool) (state : State)
    (active : digitActive addition state = true) :
    (digitGuardState addition state).pc = state.pc + 4 := by
  unfold digitActive at active
  simp [digitGuardState, execInstrBr, active, MachineState.setPC]

theorem setupTailState_next (addition : Bool) (state : State)
    (i : Fin (setupTailCount addition)) :
    setupTailState addition state (i.val + 1) =
      execInstrBr (setupTailState addition state i.val)
        ((setupTailInstructions addition)[i.val]'(by
          cases addition <;> simpa [setupTailCount, setupTailInstructions] using i.isLt)) := by
  simp only [setupTailState,
    List.take_succ_eq_append_getElem (show i.val < (setupTailInstructions addition).length by
      cases addition <;> simpa [setupTailCount, setupTailInstructions] using i.isLt),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem setupTailState_pc (addition : Bool) (state : State)
    (i : Fin (setupTailCount addition + 1)) :
    (setupTailState addition state i.val).pc =
      state.pc + BitVec.ofNat 64 (4 * i.val) := by
  cases addition <;> fin_cases i <;>
    simp [setupTailState, setupTailInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

private theorem setupTail_code (addition : Bool) (i : Fin (setupTailCount addition)) :
    (fastCode (digitLoopIndex addition + 1 + i.val)).bind decodeInstruction =
      some (.base ((setupTailInstructions addition)[i.val]'(by
        cases addition <;> simpa [setupTailCount, setupTailInstructions] using i.isLt))) := by
  cases addition <;> fin_cases i <;> rfl

theorem run_setupTail (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (digitLoopIndex addition + 1)))
    (source : addition = false →
      accessValid (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) 8 = true) :
    Runs Program.image state (setupTailEnd addition state)
      (setupTailCount addition) (setupTailCount addition) := by
  have trace (i : Fin (setupTailCount addition)) :
      ∃ instruction, fetch Program.image (setupTailState addition state i.val) = some instruction ∧
        ordinaryStep (setupTailState addition state i.val) instruction =
          some (setupTailState addition state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base ((setupTailInstructions addition)[i.val]'(by
      cases addition <;> simpa [setupTailCount, setupTailInstructions] using i.isLt)),
      ?_, ?_, ?_⟩
    · have here : (setupTailState addition state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (digitLoopIndex addition + 1 + i.val)) := by
        have position := setupTailState_pc addition state ⟨i.val, by omega⟩
        change (setupTailState addition state i.val).pc =
          state.pc + BitVec.ofNat 64 (4 * i.val) at position
        rw [position, pc, ← BitVec.ofNat_add]
        congr 1 <;> omega
      exact fetch_fast Program.image _ (digitLoopIndex addition + 1 + i.val) _
        (by have countBound : setupTailCount addition ≤ 4 := by cases addition <;> decide
            have indexBound : digitLoopIndex addition ≤ 655 := by cases addition <;> decide
            have := i.isLt
            omega)
        here (setupTail_code addition i)
    · rw [setupTailState_next]
      cases addition <;> fin_cases i <;> try rfl
      change (if accessValid (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) 8
        then some _ else none) = _
      exact if_pos (source rfl)
    · cases addition <;> fin_cases i <;> rfl
  simpa only [Nat.one_mul, setupTailEnd, setupTailState_zero] using
    Runs.trace (setupTailState addition state) (setupTailCount addition) 1
    (fun i hi => trace ⟨i, hi⟩)

theorem setupTail_registers (addition : Bool) (state : State) :
    (setupTailEnd addition state).getReg .x5 = state.getReg .x22 <<< 3 ∧
      (setupTailEnd addition state).getReg .x6 =
        (if addition then 0 else
          state.getMem (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16)) ∧
      (setupTailEnd addition state).getReg .x7 = 0 := by
  cases addition <;>
    simp [setupTailEnd, setupTailState, setupTailCount, setupTailInstructions, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.getMem,
      signExtend12]

theorem setupTail_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (setupTailEnd addition state).getMem address = state.getMem address := by
  cases addition <;>
    simp [setupTailEnd, setupTailState, setupTailCount, setupTailInstructions, execInstrBr]

theorem setupTail_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) :
    (setupTailEnd addition state).getReg reg = state.getReg reg := by
  cases addition <;>
    simp [setupTailEnd, setupTailState, setupTailCount, setupTailInstructions, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, h5, h6, h7]

theorem setupEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true) :
    (setupEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * (if addition then 659 else 631)) := by
  have position := setupTailState_pc addition (digitGuardState addition state)
    ⟨setupTailCount addition, by omega⟩
  change (setupEnd addition state).pc =
    (digitGuardState addition state).pc + BitVec.ofNat 64 (4 * setupTailCount addition)
    at position
  rw [position, digitGuard_pc addition state active, pc]
  cases addition <;> rfl

theorem run_setup (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true)
    (source : addition = false →
      accessValid (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) 8 = true) :
    Runs Program.image state (setupEnd addition state)
      (1 + setupTailCount addition) (1 + setupTailCount addition) := by
  have fetched := fetch_fast Program.image state (digitLoopIndex addition)
    (.base (.BGEU .x22 (digitLimit addition) (digitExitOffset addition)))
    (by cases addition <;> decide) pc (by cases addition <;> rfl)
  have guard : Runs Program.image state (digitGuardState addition state) 1 1 :=
    Runs.ordinary fetched (by rfl)
  have tailPC : (digitGuardState addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * (digitLoopIndex addition + 1)) := by
    rw [digitGuard_pc addition state active, pc]
    cases addition <;> rfl
  have tailSource : addition = false →
      accessValid ((digitGuardState addition state).getReg .x17 +
        ((digitGuardState addition state).getReg .x22 <<< 3) + 16) 8 = true := by
    simpa only [digitGuard_registers] using source
  exact guard.thenDo (run_setupTail addition (digitGuardState addition state) tailPC tailSource)

theorem setupEnd_registers (addition : Bool) (state : State) :
    (setupEnd addition state).getReg .x5 = state.getReg .x22 <<< 3 ∧
      (setupEnd addition state).getReg .x6 =
        (if addition then 0 else
          state.getMem (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16)) ∧
      (setupEnd addition state).getReg .x7 = 0 := by
  simpa only [setupEnd, digitGuard_registers, digitGuard_memory] using
    setupTail_registers addition (digitGuardState addition state)

theorem setupEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (setupEnd addition state).getMem address = state.getMem address := by
  rw [setupEnd, setupTail_memory, digitGuard_memory]

theorem setupEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) :
    (setupEnd addition state).getReg reg = state.getReg reg := by
  rw [setupEnd, setupTail_preserves_register addition _ reg h5 h6 h7, digitGuard_registers]

attribute [irreducible] digitGuardState setupTailState setupTailEnd setupEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
