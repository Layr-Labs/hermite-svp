import RiscvCandidate.ProgramDivFinishIncrement
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramDivFinish

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv ProgramDivBody
set_option maxRecDepth 4096

def signDispatch (state : State) : State := execInstrBr state (.BEQ .x19 .x0 60)
def remainderPointer (state : State) : State := execInstrBr state (.LUI .x5 536)
def remainderLength (state : State) : State := execInstrBr (remainderPointer state) (.LD .x5 .x5 8)
def remainderTest (state : State) : State := execInstrBr (remainderLength state) (.BEQ .x5 .x0 32)

theorem signDispatch_pc (state : State) (negative : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 896))
    (sign : state.getReg .x19 = if negative then 1#64 else 0#64) :
    (signDispatch state).pc = BitVec.ofNat 64 (4096 + 4 * if negative then 897 else 911) := by
  cases negative <;> simp [signDispatch, execInstrBr, MachineState.setPC, signExtend13, pc,
    show state.getReg .x0 = 0#64 from rfl, sign]

theorem signDispatch_memory (state : State) (address : Word) :
    (signDispatch state).getMem address = state.getMem address :=
  beq_memory state .x19 .x0 60 address

theorem signDispatch_registers (state : State) (reg : Reg) :
    (signDispatch state).getReg reg = state.getReg reg :=
  beq_register state .x19 .x0 reg 60

theorem run_signDispatch (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 896)) :
    Runs Program.image state (signDispatch state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 896 (.base (.BEQ .x19 .x0 60))
    (by decide) pc (by rfl)) (by rfl)

theorem remainderTest_memory (state : State) (address : Word) :
    (remainderTest state).getMem address = state.getMem address := by
  rw [remainderTest, beq_memory]
  rfl

theorem remainderTest_registers (state : State) (reg : Reg) (h5 : reg ≠ .x5) :
    (remainderTest state).getReg reg = state.getReg reg := by
  rw [remainderTest, beq_register]
  simp [remainderLength, remainderPointer, execInstrBr, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, h5]

theorem remainderTest_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 897)) :
    (remainderTest state).pc = BitVec.ofNat 64
      (4096 + 4 * if state.getMem (remainderAddress + 8#64) = 0#64 then 907 else 900) := by
  have branch (s : State) :
      (execInstrBr s (.BEQ .x5 .x0 32)).pc =
        if s.getReg .x5 = 0#64 then s.pc + signExtend13 32 else s.pc + 4 := by
    by_cases zero : s.getReg .x5 = 0#64 <;>
      simp [execInstrBr, MachineState.setPC, show s.getReg .x0 = 0#64 from rfl, zero]
  have length : (remainderLength state).getReg .x5 = state.getMem (remainderAddress + 8#64) := rfl
  have lengthPC : (remainderLength state).pc = state.pc + 8 := by
    simp [remainderLength, remainderPointer, execInstrBr, MachineState.setPC, BitVec.add_assoc]
  rw [remainderTest, branch, length, lengthPC]
  split <;> simp_all [pc, signExtend13]

theorem run_remainderTest (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 897)) :
    Runs Program.image state (remainderTest state) 3 3 := by
  have first : Runs Program.image state (remainderPointer state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 897 (.base (.LUI .x5 536))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (remainderPointer state) (remainderLength state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.LD .x5 .x5 8))
    · exact fetch_fast Program.image (remainderPointer state) 898 _ (by decide)
        (by simp [remainderPointer, execInstrBr, MachineState.setPC, pc]) (by rfl)
    · change (if accessValid ((remainderPointer state).getReg .x5 + signExtend12 8) 8
        then some _ else none) = _
      apply if_pos
      have pointer : (remainderPointer state).getReg .x5 = remainderAddress := rfl
      rw [pointer]
      decide
  have third : Runs Program.image (remainderLength state) (remainderTest state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (remainderLength state) 899
      (.base (.BEQ .x5 .x0 32)) (by decide)
      (by simp [remainderLength, remainderPointer, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  exact (first.thenDo second).thenDo third

theorem stored_length_zero (state : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores state base negative digits) :
    state.getMem (base + 8#64) = 0#64 ↔ digits = [] := by
  have length : state.getMem (base + 8#64) = BitVec.ofNat 64 digits.length := stored.2.1
  rw [length]
  constructor
  · intro equal
    have equal := congrArg BitVec.toNat equal
    have bound : digits.length ≤ 256 := stored.2.2.1
    change digits.length % 2^64 = 0 at equal
    rw [Nat.mod_eq_of_lt (by omega)] at equal
    exact List.length_eq_zero_iff.mp equal
  · rintro rfl
    rfl

theorem run_dispatch (state : State) (negative : Bool) (remainder : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 896))
    (sign : state.getReg .x19 = if negative then 1#64 else 0#64)
    (stored : Stores state remainderAddress false remainder) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 4 ∧
      finish.pc = BitVec.ofNat 64
        (4096 + 4 * if negative then if remainder = [] then 907 else 900 else 911) ∧
      Preserved state finish ∧
      (∀ address, finish.getMem address = state.getMem address) := by
  cases negative with
  | false =>
    exact ⟨signDispatch state, 1, run_signDispatch state pc, by decide,
      signDispatch_pc state false pc sign, fun reg _ => signDispatch_registers state reg,
      signDispatch_memory state⟩
  | true =>
    have startPC : (signDispatch state).pc = BitVec.ofNat 64 (4096 + 4 * 897) :=
      signDispatch_pc state true pc sign
    refine ⟨remainderTest (signDispatch state), 4,
      (run_signDispatch state pc).thenDo (run_remainderTest _ startPC), by decide, ?_, ?_, ?_⟩
    · rw [remainderTest_pc _ startPC, signDispatch_memory]
      simp only [stored_length_zero state remainderAddress false remainder stored, Bool.true_eq, ite_true]
    · intro reg member
      rw [remainderTest_registers _ reg (by intro equal; subst reg; simp at member),
        signDispatch_registers]
    · intro address
      rw [remainderTest_memory, signDispatch_memory]

end HermiteSVP.RiscvCandidate.ProgramDivFinish
