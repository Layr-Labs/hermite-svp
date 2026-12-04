import RiscvCandidate.MainOutputDecode
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def writeEnd (state : State) : State := execInstrBr state (.SD .x21 .x6 0)

theorem writeEnd_memory (state : State) (address : Word) :
    (writeEnd state).getMem address =
      if address = state.getReg .x21 then state.getReg .x6 else state.getMem address := by
  simp [writeEnd, execInstrBr, MachineState.getMem, MachineState.setMem, MachineState.setPC,
    signExtend12]

theorem writeEnd_registers (state : State) (reg : Reg) :
    (writeEnd state).getReg reg = state.getReg reg := rfl

theorem writeEnd_pc (state : State) : (writeEnd state).pc = state.pc + 4#64 := rfl

theorem run_write (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 507))
    (access : accessValid (state.getReg .x21) 8 = true) :
    Runs Program.image state (writeEnd state) 1 1 := by
  apply Runs.ordinary
    (fetch_fast Program.image state 507 (.base (.SD .x21 .x6 0)) (by decide) pc rfl)
  change (if accessValid (state.getReg .x21 + signExtend12 0) 8 then some _ else none) = _
  rw [show signExtend12 0 = (0#64) from rfl, BitVec.add_zero, access]
  rfl

def nextInstructions : List Instr :=
  [.ADDI .x21 .x21 8, .ADDI .x19 .x19 1, .BLTU .x19 .x18 (-72)]
def nextEnd (state : State) : State := nextInstructions.foldl execInstrBr state

theorem ult_successor (value n : Nat) (hv : value < 8) (hn : n ≤ 8) :
    (BitVec.ofNat 64 value + 1#64).ult (BitVec.ofNat 64 n) = decide (value + 1 < n) := by
  change (BitVec.ofNat 64 value + BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n) = _
  rw [← BitVec.ofNat_add]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : value+1<2^64),
    Nat.mod_eq_of_lt (by omega : n<2^64)]

theorem run_next (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 508)) :
    Runs Program.image state (nextEnd state) 3 3 := by
  apply run_path nextInstructions [508,509,510] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [nextInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem nextEnd_fields (state : State) (n index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 508))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (column : state.getReg .x19 = BitVec.ofNat 64 index)
    (nle : n ≤ 8) (before : index < n) :
    (nextEnd state).pc = BitVec.ofNat 64 (4096 + 4 * if index+1<n then 492 else 511) ∧
    (nextEnd state).getReg .x19 = BitVec.ofNat 64 (index+1) ∧
    (nextEnd state).getReg .x21 = state.getReg .x21 + 8#64 ∧
    (∀ address, (nextEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x19 → reg ≠ .x21 →
      (nextEnd state).getReg reg = state.getReg reg) := by
  have test := ult_successor index n (by omega) nle
  by_cases more : index+1<n <;>
    simp [nextEnd, nextInstructions, execInstrBr, reg_pc, reg_set, pc_set, mem_pc,
      MachineState.getMem_setReg, reg_zero, pc, dimension, column, signExtend12,
      signExtend13, test, more, BitVec.ofNat_add] <;>
    intro reg h19 h21 <;> cases reg <;> simp_all [reg_zero]

def tailEnd (state : State) : State := nextEnd (writeEnd state)

theorem run_tail (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 507))
    (access : accessValid (state.getReg .x21) 8 = true) :
    Runs Program.image state (tailEnd state) 4 4 :=
  (run_write state pc access).thenDo (run_next (writeEnd state) (by rw [writeEnd_pc, pc]; rfl))

theorem tailEnd_fields (state : State) (n index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 507))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (column : state.getReg .x19 = BitVec.ofNat 64 index)
    (destination : state.getReg .x21 = outputAddress index)
    (nle : n ≤ 8) (before : index < n) :
    (tailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * if index+1<n then 492 else 511) ∧
    (tailEnd state).getReg .x19 = BitVec.ofNat 64 (index+1) ∧
    (tailEnd state).getReg .x21 = outputAddress (index+1) ∧
    (∀ address, (tailEnd state).getMem address =
      if address = outputAddress index then state.getReg .x6 else state.getMem address) ∧
    (∀ reg, reg ≠ .x19 → reg ≠ .x21 →
      (tailEnd state).getReg reg = state.getReg reg) := by
  have fields := nextEnd_fields (writeEnd state) n index
    (by rw [writeEnd_pc, pc]; rfl) dimension column nle before
  refine ⟨fields.1, fields.2.1, ?_, ?_, ?_⟩
  · rw [tailEnd, fields.2.2.1, writeEnd_registers, destination, outputAddress_next]
  · intro address
    rw [tailEnd, fields.2.2.2.1, writeEnd_memory, destination]
  · intro reg h19 h21
    rw [tailEnd, fields.2.2.2.2 reg h19 h21, writeEnd_registers]

end HermiteSVP.RiscvCandidate.MainOutput
