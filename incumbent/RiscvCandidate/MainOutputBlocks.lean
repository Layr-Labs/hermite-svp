import RiscvCandidate.MainInput
import RiscvCandidate.DimensionOne
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem reg_set (state : State) (dst reg : Reg) (word : Word) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]

theorem reg_pc (state : State) (word : Word) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl

theorem pc_set (state : State) (word : Word) : (state.setPC word).pc = word := rfl
theorem mem_pc (state : State) (word address : Word) :
    (state.setPC word).getMem address = state.getMem address := rfl
theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

def outputAddress (index : Nat) : Word := BitVec.ofNat 64 (riscvOutputBase + 8 * index)

theorem outputAddress_safe (index : Nat) (bound : index < 8) :
    accessValid (outputAddress index) 8 = true := by
  have small : riscvOutputBase + 8 * index < 2^64 := by unfold riscvOutputBase; omega
  simp only [accessValid, rangeValid, outputAddress, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · unfold riscvOutputBase MEMORY_BYTES; omega
  · simp [riscvOutputBase, Nat.add_mod]

theorem outputAddress_next (index : Nat) :
    outputAddress index + 8#64 = outputAddress (index + 1) := by
  simp only [outputAddress, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, BitVec.ofNat_add]

theorem outputAddress_distinct (first second : Nat) (hfirst : first < 8)
    (hsecond : second < 8) (different : first ≠ second) :
    outputAddress first ≠ outputAddress second := by
  intro equal
  have numbers := congrArg BitVec.toNat equal
  have small (i : Nat) (h : i < 8) : riscvOutputBase + 8 * i < 2^64 := by
    unfold riscvOutputBase; omega
  simp only [outputAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small first hfirst),
    Nat.mod_eq_of_lt (small second hsecond)] at numbers
  omega

theorem basis_output_separate (col index offset : Nat)
    (colBound : col < 8) (indexBound : index < 8) (offsetBound : offset < 4096) :
    wordAddress (basisSlot 0 col) offset ≠ outputAddress index := by
  have safe : SlotSafe (basisSlot 0 col) :=
    matrixSlot_safe _ _ _ (by decide) (by decide) (by decide) colBound
  have slotNat : (basisSlot 0 col).toNat = Program.basisBase + 4096 * col := by
    simpa [basisSlot, matrixSlot] using
      indexedSlot_toNat Program.basisBase col (by unfold Program.basisBase; omega)
  intro equal
  have values := congrArg BitVec.toNat equal
  rw [wordAddress_toNat safe offset (by change offset ≤ 4096; omega), slotNat] at values
  have small : riscvOutputBase + 8 * index < 2^64 := by unfold riscvOutputBase; omega
  simp only [outputAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at values
  unfold riscvOutputBase Program.basisBase at values
  omega

def startInstructions : List Instr :=
  [.ADDI .x19 .x0 0, .ADDI .x20 .x0 0, .LUI .x21 32]
def startEnd (state : State) : State := startInstructions.foldl execInstrBr state

theorem run_start (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 489)) :
    Runs Program.image state (startEnd state) 3 3 := by
  apply run_path startInstructions [489,490,491] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [startInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem startEnd_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 489)) :
    (startEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 492) ∧
    (startEnd state).getReg .x19 = 0#64 ∧
    (startEnd state).getReg .x20 = 0#64 ∧
    (startEnd state).getReg .x21 = outputAddress 0 ∧
    (∀ address, (startEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x19 → reg ≠ .x20 → reg ≠ .x21 →
      (startEnd state).getReg reg = state.getReg reg) := by
  simp only [startEnd, startInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, reg_pc, reg_set, pc_set, mem_pc, MachineState.getMem_setReg,
    reg_zero, signExtend12, reduceCtorEq, ↓reduceIte, pc]
  refine ⟨rfl, rfl, rfl, rfl, fun _ => by trivial, ?_⟩
  intro reg h19 h20 h21
  cases reg <;> simp_all [reg_zero]

def addressInstructions : List Instr :=
  [.SLLI .x5 .x20 3, .ADD .x5 .x5 .x19, .SLLI .x5 .x5 12,
   .LUI .x15 256, .ADD .x5 .x5 .x15]
def addressEnd (state : State) : State := addressInstructions.foldl execInstrBr state

theorem run_address (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 492)) :
    Runs Program.image state (addressEnd state) 5 5 := by
  apply run_path addressInstructions [492,493,494,495,496] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [addressInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem addressEnd_fields (state : State) (index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 492))
    (row : state.getReg .x20 = 0#64)
    (column : state.getReg .x19 = BitVec.ofNat 64 index) :
    (addressEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 497) ∧
    (addressEnd state).getReg .x5 = basisSlot 0 index ∧
    (∀ address, (addressEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x15 →
      (addressEnd state).getReg reg = state.getReg reg) := by
  simp only [addressEnd, addressInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, reg_pc, reg_set, pc_set, mem_pc, MachineState.getMem_setReg,
    reg_zero, reduceCtorEq, ↓reduceIte, pc, row, column]
  refine ⟨rfl, ?_, fun _ => by trivial, ?_⟩
  · exact inputDestination_calc 0 index
  · intro reg h5 h15
    cases reg <;> simp_all [reg_zero]

def haltInstructions : List Instr := [.ADDI .x10 .x0 0, .ADDI .x5 .x0 1]
def haltEnd (state : State) : State := haltInstructions.foldl execInstrBr state

theorem run_haltSetup (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 511)) :
    Runs Program.image state (haltEnd state) 2 2 := by
  apply run_path haltInstructions [511,512] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [haltInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem haltEnd_memory (state : State) (address : Word) :
    (haltEnd state).getMem address = state.getMem address := rfl

theorem execute_outputHalt (state : State) (extra : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 511)) :
    execute Program.image (3 + extra) state =
      { exit := .success, state := haltEnd state, cycles := 3 } := by
  have run := (run_haltSetup state pc).halt_success
    (fetch_fast Program.image (haltEnd state) 513 (.base .ECALL) (by decide)
      (by simp [haltEnd, haltInstructions, execInstrBr, MachineState.setPC, pc]) (by rfl))
    (by rfl) (by rfl) extra
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using run

theorem read_outputWord (state : State) (index : Nat) (bound : index < 8) :
    readBuffer state (riscvOutputBase + 8 * index) 8 = state.getMem (outputAddress index) := by
  interval_cases index <;> unfold readBuffer <;> exact DimensionOne.from_bytes _

end HermiteSVP.RiscvCandidate.MainOutput
