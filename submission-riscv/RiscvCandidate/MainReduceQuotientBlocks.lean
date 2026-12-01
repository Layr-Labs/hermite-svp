import RiscvCandidate.MainWorkDivision

/-! Exact PC196–213 call setup for the nearest-integer quotient. -/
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

inductive QuotientStage | numerator | denominator | divide
  deriving DecidableEq
def quotientIndex : QuotientStage → Nat
  | .numerator => 196
  | .denominator => 202
  | .divide => 210
def quotientCount : QuotientStage → Nat
  | .numerator => 6
  | .denominator => 8
  | .divide => 4
def quotientTarget : QuotientStage → Nat
  | .numerator | .denominator => 586
  | .divide => 836
def quotientInstructions : QuotientStage → List Instr
  | .numerator =>
    [.LUI .x10 513, .LUI .x11 512, .SLLI .x12 .x24 12,
     .LUI .x15 448, .ADD .x12 .x12 .x15, .JAL .x1 1540]
  | .denominator =>
    [.LUI .x10 514, .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15,
     .SLLI .x12 .x24 12, .LUI .x15 448, .ADD .x12 .x12 .x15, .JAL .x1 1508]
  | .divide =>
    [.LUI .x10 528, .LUI .x11 513, .LUI .x12 514, .JAL .x1 2492]
def quotientSetup (stage : QuotientStage) (state : State) : State :=
  (quotientInstructions stage).foldl execInstrBr state
def quotientDest : QuotientStage → Nat
  | .numerator => 257
  | .denominator => 258
  | .divide => 272
def quotientLeft (index : Nat) : QuotientStage → Nat
  | .numerator => 256
  | .denominator => 192 + index
  | .divide => 257
def quotientRight (index : Nat) : QuotientStage → Nat
  | .numerator | .denominator => 192 + index
  | .divide => 258

theorem quotientAddress_calc (index : Nat) :
    (BitVec.ofNat 64 index <<< 12) + 1835008#64 = workSlot (192 + index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 4096 + BitVec.ofNat 64 1835008 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  omega

theorem run_quotientSetup (stage : QuotientStage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * quotientIndex stage)) :
    Runs Program.image state (quotientSetup stage state) (quotientCount stage) (quotientCount stage) := by
  have count : (quotientInstructions stage).length = quotientCount stage := by cases stage <;> rfl
  rw [← count]
  apply run_path (quotientInstructions stage)
    ((List.range (quotientCount stage)).map (quotientIndex stage + ·)) state
      (by cases stage <;> rfl)
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;>
      simp [quotientInstructions, quotientIndex, quotientCount, execInstrBr, MachineState.setPC, pc]
  · cases stage <;> intro i <;> fin_cases i <;> simp [quotientIndex, quotientCount]
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;> rfl

theorem quotientSetup_main (stage : QuotientStage) (state : State) :
    MainPreserved state (quotientSetup stage state) := by
  intro reg saved
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;> cases stage <;>
    simp only [quotientSetup, quotientInstructions, List.foldl_cons, List.foldl_nil,
      execInstrBr, reg_pc, reg_set, reduceCtorEq, ↓reduceIte]
theorem quotientSetup_memory (stage : QuotientStage) (state : State) (address : BitVec 64) :
    (quotientSetup stage state).getMem address = state.getMem address := by
  cases stage <;> simp only [quotientSetup, quotientInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, mem_pc, MachineState.getMem_setReg]
theorem quotientSetup_effect (stage : QuotientStage) (state : State) :
    WorkEffect state (quotientSetup stage state) [] :=
  WorkEffect.of_memory (quotientSetup_main stage state) (quotientSetup_memory stage state)

theorem quotientSetup_fields (stage : QuotientStage) (state : State) (index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * quotientIndex stage))
    (counter : state.getReg .x24 = BitVec.ofNat 64 index) :
    (quotientSetup stage state).pc = BitVec.ofNat 64 (4096 + 4 * quotientTarget stage) ∧
    (quotientSetup stage state).getReg .x1 =
      BitVec.ofNat 64 (4096 + 4 * (quotientIndex stage + quotientCount stage)) ∧
    (quotientSetup stage state).getReg .x10 = workSlot (quotientDest stage) ∧
    (quotientSetup stage state).getReg .x11 = workSlot (quotientLeft index stage) ∧
    (quotientSetup stage state).getReg .x12 = workSlot (quotientRight index stage) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals cases stage <;>
    simp only [quotientSetup, quotientInstructions, List.foldl_cons, List.foldl_nil,
      execInstrBr, pc_set, reg_pc, reg_set, reduceCtorEq, ↓reduceIte, counter, pc,
      quotientIndex, quotientCount, quotientTarget, quotientDest, quotientLeft, quotientRight,
      signExtend21]
  all_goals first | decide | exact quotientAddress_calc index

attribute [irreducible] quotientSetup
end HermiteSVP.RiscvCandidate.MainExecution
