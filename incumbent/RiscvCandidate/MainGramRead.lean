import RiscvCandidate.MainInput

/-! The two signed input loads in the initial Gram dot-product loop. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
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
private theorem load_step (state : State) (rd rs : Reg) (offset : BitVec 12)
    (safe : accessValid (state.getReg rs + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.LD rd rs offset)) =
      some (execInstrBr state (.LD rd rs offset)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, safe, ↓reduceIte]

def gramReadIndex (right : Bool) : Nat := if right then 54 else 45
def gramReadRow (right : Bool) : Reg := if right then .x20 else .x19
def gramReadValue (right : Bool) : Reg := if right then .x7 else .x6
def gramReadSign (right : Bool) : Reg := if right then .x8 else .x7
def gramReadInstructions (right : Bool) : List Instr :=
  [.SLLI .x5 (gramReadRow right) 3, .ADD .x5 .x5 .x21, .SLLI .x5 .x5 12,
   .LUI .x15 256, .ADD .x5 .x5 .x15, .LD (gramReadValue right) .x5 16,
   .LD (gramReadSign right) .x5 0]
def gramReadPrefix (right : Bool) (state : State) : State :=
  (gramReadInstructions right).foldl execInstrBr state

theorem gramReadPrefix_fields (right : Bool) (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * gramReadIndex right))
    (rowReg : state.getReg (gramReadRow right) = BitVec.ofNat 64 row)
    (colReg : state.getReg .x21 = BitVec.ofNat 64 col) :
    (gramReadPrefix right state).pc = BitVec.ofNat 64 (4096 + 4 * (gramReadIndex right + 7)) ∧
    (gramReadPrefix right state).getReg (gramReadValue right) =
      state.getMem (basisSlot row col + 16#64) ∧
    (gramReadPrefix right state).getReg (gramReadSign right) =
      state.getMem (basisSlot row col) ∧
    (∀ address, (gramReadPrefix right state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x15 → reg ≠ gramReadValue right → reg ≠ gramReadSign right →
      (gramReadPrefix right state).getReg reg = state.getReg reg) := by
  cases right <;>
    simp only [gramReadPrefix, gramReadInstructions, gramReadRow, gramReadValue, gramReadSign,
      Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil,
      execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_zero,
      signExtend12] <;>
    simp only [gramReadRow, Bool.false_eq_true, ↓reduceIte] at rowReg <;>
    simp only [reduceCtorEq, ↓reduceIte, rowReg, colReg, pc, gramReadIndex,
      Bool.false_eq_true, ↓reduceIte, inputDestination_calc, BitVec.add_zero]
  all_goals
    refine ⟨by decide, ?_, ?_, (by intro address; trivial), ?_⟩
    · change state.getMem ((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64 + 16#64) = _
      rw [inputDestination_calc]
    · change state.getMem (((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64) + 0#64) = _
      rw [BitVec.add_zero, inputDestination_calc]
    · intro reg h5 h15 hv hs
      cases reg <;> simp_all [reg_zero, gramReadValue, gramReadSign]

theorem run_gramReadPrefix (right : Bool) (state : State) (row col : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * gramReadIndex right))
    (rowReg : state.getReg (gramReadRow right) = BitVec.ofNat 64 row)
    (colReg : state.getReg .x21 = BitVec.ofNat 64 col)
    (rowBound : row < 8) (colBound : col < 8) :
    Runs Program.image state (gramReadPrefix right state) 7 7 := by
  have slot : SlotSafe (basisSlot row col) :=
    matrixSlot_safe _ _ _ (by decide) (by decide) rowBound colBound
  have safeLow := wordAddress_access slot 16 (by decide) (by decide)
  have safeSign := wordAddress_access slot 0 (by decide) (by decide)
  apply run_path (gramReadInstructions right)
    [gramReadIndex right, gramReadIndex right + 1, gramReadIndex right + 2, gramReadIndex right + 3,
     gramReadIndex right + 4, gramReadIndex right + 5, gramReadIndex right + 6] state rfl
  · cases right <;> intro i <;> fin_cases i <;> rfl
  · cases right <;> intro i <;> fin_cases i <;>
        simp [gramReadInstructions, gramReadIndex, gramReadRow, gramReadValue, gramReadSign,
          execInstrBr, MachineState.setPC, pc]
  · cases right <;> intro i <;> fin_cases i <;> decide
  · cases right <;> intro i <;> fin_cases i <;>
      first | apply load_step | rfl
    all_goals
        simp only [gramReadInstructions, gramReadRow, gramReadValue, gramReadSign,
          Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, List.take_zero,
          List.foldl_cons, List.foldl_nil]
        simp only [gramReadRow, Bool.false_eq_true, ↓reduceIte] at rowReg
        simp only [execInstrBr, reg_pc, reg_set, reg_zero, signExtend12,
          reduceCtorEq, ↓reduceIte, rowReg, colReg, inputDestination_calc, BitVec.add_zero]
    · change accessValid (((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64) + 16#64) 8 = true
      rw [inputDestination_calc]
      exact safeLow
    · change accessValid (((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64) + 0#64) 8 = true
      rw [BitVec.add_zero, inputDestination_calc]
      simpa [wordAddress] using safeSign
    · change accessValid (((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64) + 16#64) 8 = true
      rw [inputDestination_calc]
      exact safeLow
    · change accessValid (((((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
          1048576#64) + 0#64) 8 = true
      rw [BitVec.add_zero, inputDestination_calc]
      simpa [wordAddress] using safeSign
  · cases right <;> intro i <;> fin_cases i <;> rfl

attribute [irreducible] gramReadPrefix

end HermiteSVP.RiscvCandidate.MainExecution
