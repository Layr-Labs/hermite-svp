import RiscvCandidate.MainReduceCoordinate

/-! The real two-instruction loop tail after a size-reduction coordinate. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def reduceRowTailIndex (coefficients : Bool) : Nat := if coefficients then 265 else 238
def reduceRowLimitReg (coefficients : Bool) : Reg := if coefficients then .x20 else .x18
def reduceRowTailInstructions (coefficients : Bool) : List Instr :=
  [.ADDI .x21 .x21 1, .BLTU .x21 (reduceRowLimitReg coefficients) (-96)]
def reduceRowTail (coefficients : Bool) (state : State) : State :=
  (reduceRowTailInstructions coefficients).foldl execInstrBr state

private theorem reduceRow_ult_successor (value limit : Nat) (hv : value < 8) (hl : limit ≤ 8) :
    (BitVec.ofNat 64 value + 1#64).ult (BitVec.ofNat 64 limit) = decide (value+1 < limit) := by
  change (BitVec.ofNat 64 value + BitVec.ofNat 64 1).ult (BitVec.ofNat 64 limit) = _
  rw [← BitVec.ofNat_add]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : value+1 < 2^64),
    Nat.mod_eq_of_lt (by omega : limit < 2^64)]

theorem run_reduceRowTail (coefficients : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowTailIndex coefficients)) :
    Runs Program.image state (reduceRowTail coefficients state) 2 2 := by
  apply run_path (reduceRowTailInstructions coefficients)
    [reduceRowTailIndex coefficients, reduceRowTailIndex coefficients+1] state rfl
  · cases coefficients <;> intro i <;> fin_cases i <;> rfl
  · cases coefficients <;> intro i <;> fin_cases i <;>
      simp [reduceRowTailInstructions, reduceRowTailIndex, execInstrBr, MachineState.setPC, pc]
  · cases coefficients <;> intro i <;> fin_cases i <;> simp [reduceRowTailIndex]
  · cases coefficients <;> intro i <;> fin_cases i <;> rfl
  · cases coefficients <;> intro i <;> fin_cases i <;> rfl

theorem reduceRowTail_fields (coefficients : Bool) (state : State) (index limit : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowTailIndex coefficients))
    (counter : state.getReg .x21 = BitVec.ofNat 64 index)
    (boundReg : state.getReg (reduceRowLimitReg coefficients) = BitVec.ofNat 64 limit)
    (hi : index < 8) (hl : limit ≤ 8) :
    (reduceRowTail coefficients state).pc =
      BitVec.ofNat 64 (4096 + 4 * (if index+1 < limit then
        reduceRowIndex coefficients .multiply else reduceRowTailIndex coefficients+2)) ∧
    (reduceRowTail coefficients state).getReg .x21 = BitVec.ofNat 64 (index+1) ∧
    (∀ address, (reduceRowTail coefficients state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x21 → (reduceRowTail coefficients state).getReg reg = state.getReg reg) := by
  have test : (BitVec.ofNat 64 index + signExtend12 (1#12)).ult (BitVec.ofNat 64 limit) =
      decide (index+1 < limit) := reduceRow_ult_successor index limit hi hl
  have rawCounter : state.regs .x21 = BitVec.ofNat 64 index := counter
  cases coefficients <;>
    have rawLimit : state.regs _ = BitVec.ofNat 64 limit := boundReg
  all_goals
    simp only [reduceRowLimitReg, Bool.false_eq_true, ↓reduceIte] at rawLimit
    by_cases more : index+1 < limit <;>
      simp [reduceRowTail, reduceRowTailInstructions, reduceRowTailIndex, reduceRowLimitReg,
        reduceRowIndex, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
        MachineState.getMem, pc, rawCounter, rawLimit, test, more, BitVec.ofNat_add]
  all_goals repeat' constructor
  all_goals first | decide | (intro reg h; cases reg <;> simp_all)

attribute [irreducible] reduceRowTail
end HermiteSVP.RiscvCandidate.MainExecution
