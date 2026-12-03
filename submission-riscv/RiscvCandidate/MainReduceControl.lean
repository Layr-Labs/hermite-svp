import RiscvCandidate.MainReduceProbeBlocks
import RiscvCandidate.ProgramFast

/-! Counter resets, the empty coefficient prefix, and descending-column control. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def reductionReset (state : State) : State := execInstrBr state (.ADDI .x21 .x0 0)
theorem run_reductionReset (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*214)) :
    Runs Program.image state (reductionReset state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 214 (.base (.ADDI .x21 .x0 0))
    (by decide) pc (by rfl)) (by rfl)
theorem reductionReset_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*214)) :
    (reductionReset state).pc = BitVec.ofNat 64 (4096+4*215) ∧
    (reductionReset state).getReg .x21 = 0#64 ∧
    (∀ reg, reg ≠ .x21 → (reductionReset state).getReg reg = state.getReg reg) ∧
    (∀ address, (reductionReset state).getMem address = state.getMem address) := by
  simp only [reductionReset,execInstrBr,pc_set,reg_pc,reg_set,mem_pc,MachineState.getMem_setReg,
    reg_zero,pc,reduceCtorEq,↓reduceIte,signExtend12,BitVec.add_zero]
  refine ⟨by decide,by decide,?_,?_⟩
  · intro reg different; cases reg <;> simp_all [reg_zero]
  · intro address; trivial

def coefficientHeadInstructions : List Instr := [.ADDI .x21 .x0 0,.BEQ .x20 .x0 76]
def coefficientHead (state : State) : State := coefficientHeadInstructions.foldl execInstrBr state
theorem run_coefficientHead (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*240)) :
    Runs Program.image state (coefficientHead state) 2 2 := by
  apply run_path coefficientHeadInstructions [240,241] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [coefficientHeadInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
theorem coefficientHead_fields (state : State) (j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*240))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j) (hj : j < 8) :
    (coefficientHead state).pc = BitVec.ofNat 64 (4096+4*(if j = 0 then 260 else 242)) ∧
    (coefficientHead state).getReg .x21 = 0#64 ∧
    (∀ reg, reg ≠ .x21 → (coefficientHead state).getReg reg = state.getReg reg) ∧
    (∀ address, (coefficientHead state).getMem address = state.getMem address) := by
  have zero : (BitVec.ofNat 64 j = 0#64) ↔ j = 0 := by
    constructor
    · intro equality
      have value := congrArg BitVec.toNat equality
      change j % 2^64 = 0 at value
      rwa [Nat.mod_eq_of_lt (by omega)] at value
    · rintro rfl; rfl
  by_cases empty : j = 0 <;>
    simp only [coefficientHead,coefficientHeadInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
      pc_set,reg_pc,reg_set,reg_zero,mem_pc,MachineState.getMem_setReg,reduceCtorEq,↓reduceIte,
      rj,pc,signExtend12,signExtend13,beq_iff_eq,zero,empty,↓reduceIte,BitVec.add_zero]
  all_goals
    refine ⟨by decide,by decide,?_,?_⟩
  all_goals first | (intro reg different; cases reg <;> simp_all [reg_zero]) | (intro address; trivial)

def columnTailInstructions (zero : Bool) : List Instr :=
  [.BEQ .x20 .x0 12] ++ (if zero then [] else [.ADDI .x20 .x20 (-1),.JAL .x0 (-456)])
def columnTail (state : State) (zero : Bool) : State :=
  (columnTailInstructions zero).foldl execInstrBr state

theorem run_columnTail (state : State) (zero : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*288))
    (test : (state.getReg .x20 = 0#64) ↔ zero = true) :
    Runs Program.image state (columnTail state zero)
      (if zero then 1 else 3) (if zero then 1 else 3) := by
  have raw : (state.regs .x20 = 0#64) ↔ zero = true := test
  have count : (columnTailInstructions zero).length = if zero then 1 else 3 := by cases zero <;> rfl
  rw [←count]
  apply run_path (columnTailInstructions zero) (if zero then [288] else [288,289,290]) state
    (by cases zero <;> rfl)
  · cases zero <;> intro i <;> fin_cases i <;> rfl
  · cases zero <;> intro i <;> fin_cases i <;>
      simp [columnTailInstructions,execInstrBr,MachineState.getReg,MachineState.setPC,pc,raw]
  · cases zero <;> intro i <;> fin_cases i <;> simp
  · cases zero <;> intro i <;> fin_cases i <;> rfl
  · cases zero <;> intro i <;> fin_cases i <;> rfl

theorem columnTail_fields (state : State) (j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*288))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j) (hj : j < 8) :
    (columnTail state (decide (j=0))).pc = BitVec.ofNat 64 (4096+4*(if j=0 then 291 else 176)) ∧
    (columnTail state (decide (j=0))).getReg .x20 = BitVec.ofNat 64 (j-1) ∧
    (∀ reg, reg ≠ .x20 → (columnTail state (decide (j=0))).getReg reg = state.getReg reg) ∧
    (∀ address, (columnTail state (decide (j=0))).getMem address = state.getMem address) := by
  have zero : (BitVec.ofNat 64 j = 0#64) ↔ j = 0 := by
    constructor
    · intro equality
      have value := congrArg BitVec.toNat equality
      change j % 2^64 = 0 at value
      rwa [Nat.mod_eq_of_lt (by omega)] at value
    · rintro rfl; rfl
  by_cases empty : j = 0
  · subst j
    simp [columnTail,columnTailInstructions,execInstrBr,pc_set,reg_pc,reg_set,reg_zero,
      mem_pc,MachineState.getMem_setReg,pc,rj,signExtend13]
  · have predecessor : BitVec.ofNat 64 j + signExtend12 (-1) = BitVec.ofNat 64 (j-1) := by
      have add : j = j-1+1 := by omega
      conv_lhs => rw [add,BitVec.ofNat_add]
      change (BitVec.ofNat 64 (j-1) + 1#64) + (-1#64) = _
      simp [BitVec.add_assoc]
    simp only [columnTail,columnTailInstructions,empty,decide_false,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,execInstrBr,
      pc_set,reg_pc,reg_set,reg_zero,mem_pc,MachineState.getMem_setReg,reduceCtorEq,↓reduceIte,
      pc,rj,beq_iff_eq,zero,empty,↓reduceIte,predecessor,signExtend21]
    refine ⟨by decide,?_,?_,?_⟩
    · trivial
    · intro reg different; cases reg <;> simp_all [reg_zero]
    · intro address; trivial

attribute [irreducible] reductionReset coefficientHead columnTail
end HermiteSVP.RiscvCandidate.MainExecution
