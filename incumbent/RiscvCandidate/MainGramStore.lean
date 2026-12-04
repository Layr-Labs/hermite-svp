import RiscvCandidate.MainGramLoop
import RiscvCandidate.ProgramSetWordStored

/-! Store one fully computed initial Gram entry through the actual set_word routine. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

theorem gramDestination_calc (row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) + 1572864#64 =
      gramSlot row col := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 row * BitVec.ofNat 64 8 + BitVec.ofNat 64 col) *
    BitVec.ofNat 64 4096 + BitVec.ofNat 64 1572864 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold gramSlot matrixSlot indexedSlot Program.gramBase
  congr 1
  ring

def gramStoreInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x20, .SLLI .x10 .x10 12,
   .LUI .x15 384, .ADD .x10 .x10 .x15, .ADDI .x11 .x22 0, .JAL .x1 1844]
def gramStoreSetup (state : State) : State := gramStoreInstructions.foldl execInstrBr state
def gramStoreEnd (state : State) : State := wordEnd (gramStoreSetup state)

theorem gramStoreSetup_fields (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col) :
    (gramStoreSetup state).pc = BitVec.ofNat 64 (4096 + 4 * 534) ∧
    (gramStoreSetup state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 74) ∧
    (gramStoreSetup state).getReg .x10 = gramSlot row col ∧
    (gramStoreSetup state).getReg .x11 = state.getReg .x22 ∧
    (∀ address, (gramStoreSetup state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x15 →
      (gramStoreSetup state).getReg reg = state.getReg reg) := by
  simp only [gramStoreSetup, gramStoreInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    signExtend12, signExtend21, reduceCtorEq, ↓reduceIte, pc, rowReg, colReg]
  refine ⟨by decide, by decide, ?_, ?_, (by intro address; trivial), ?_⟩
  · exact gramDestination_calc row col
  · exact BitVec.add_zero _
  · intro reg h1 h10 h11 h15
    cases reg <;> simp_all [reg_zero]

theorem run_gramStoreSetup (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67)) :
    Runs Program.image state (gramStoreSetup state) 7 7 := by
  apply run_path gramStoreInstructions [67,68,69,70,71,72,73] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [gramStoreInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_gramStore (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (rowBound : row < 8) (colBound : col < 8) :
    ∃ steps, Runs Program.image state (gramStoreEnd state) steps steps ∧ steps ≤ 25 := by
  have fields := gramStoreSetup_fields state row col pc rowReg colReg
  have slot : SlotSafe ((gramStoreSetup state).getReg .x10) := by
    rw [fields.2.2.1]
    exact matrixSlot_safe _ _ _ (by decide) (by decide) rowBound colBound
  obtain ⟨steps, wordRun, bound⟩ := run_word (gramStoreSetup state) fields.1 slot
  exact ⟨7 + steps, (run_gramStoreSetup state pc).thenDo wordRun, by omega⟩

theorem gramStoreEnd_pc (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col) :
    (gramStoreEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 74) := by
  have fields := gramStoreSetup_fields state row col pc rowReg colReg
  rw [gramStoreEnd, (wordEnd_fields _ fields.1).1, fields.2.1]
  rfl

theorem gramStoreEnd_value (state : State) (row col : Nat) (value : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (sumReg : state.getReg .x22 = BitVec.ofInt 64 value)
    (fits : value.natAbs ≤ 2^35) :
    StoresInt (gramStoreEnd state) (gramSlot row col) value := by
  have fields := gramStoreSetup_fields state row col pc rowReg colReg
  refine ⟨wordNegative ((gramStoreSetup state).getReg .x11),
    wordDigits (wordMagnitude ((gramStoreSetup state).getReg .x11)), ?_, ?_⟩
  · have stored := wordEnd_stores (gramStoreSetup state) fields.1
    rwa [fields.2.2.1] at stored
  · rw [wordEnd_value, fields.2.2.2.1, sumReg]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem gramStoreEnd_registers (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (reg : Reg) (h1 : reg ≠ .x1) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) (h15 : reg ≠ .x15) :
    (gramStoreEnd state).getReg reg = state.getReg reg := by
  have fields := gramStoreSetup_fields state row col pc rowReg colReg
  exact ((wordEnd_fields _ fields.1).2.1 reg h5 h6 h7 h11).trans
    (fields.2.2.2.2.2 reg h1 h10 h11 h15)

theorem gramStoreEnd_memory (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 67))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (address : BitVec 64)
    (h0 : address ≠ gramSlot row col) (h8 : address ≠ gramSlot row col + 8#64)
    (h16 : address ≠ gramSlot row col + 16#64) (h24 : address ≠ gramSlot row col + 24#64) :
    (gramStoreEnd state).getMem address = state.getMem address := by
  have fields := gramStoreSetup_fields state row col pc rowReg colReg
  rw [gramStoreEnd, (wordEnd_fields _ fields.1).2.2, fields.2.2.1]
  simp only [h0, h8, h16, h24, ite_false, and_false]
  exact fields.2.2.2.2.1 address

attribute [irreducible] gramStoreSetup gramStoreEnd

end HermiteSVP.RiscvCandidate.MainExecution
