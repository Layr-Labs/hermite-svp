import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.MainLovaszCompare

/-! Actual control and call setup of the size-reduction test. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def probeHeader (state : State) : State := execInstrBr state (.ADDI .x24 .x20 1)
theorem run_probeHeader (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*176)) :
    Runs Program.image state (probeHeader state) 1 1 :=
  Runs.ordinary (fetch_of_code Program.image state 176 (.base (.ADDI .x24 .x20 1))
    (by decide) pc (by rfl)) (by rfl)
theorem probeHeader_fields (state : State) (j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*176))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j) :
    (probeHeader state).pc = BitVec.ofNat 64 (4096+4*177) ∧
    (probeHeader state).getReg .x24 = BitVec.ofNat 64 (j+1) ∧
    (∀ reg, reg ≠ .x24 → (probeHeader state).getReg reg = state.getReg reg) ∧
    (∀ address, (probeHeader state).getMem address = state.getMem address) := by
  simp only [probeHeader, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, rj, signExtend12]
  refine ⟨by decide, ?_, ?_, by intro address; trivial⟩
  · change BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j+1)
    rw [BitVec.ofNat_add]
  · intro reg different
    cases reg <;> simp_all [reg_zero]

inductive ProbeStage | double | compare
  deriving DecidableEq
def probeIndex : ProbeStage → Nat | .double => 177 | .compare => 189
def probeCount : ProbeStage → Nat | .double => 12 | .compare => 5
def probeTarget : ProbeStage → Nat | .double => 586 | .compare => 566
def probeInstructions : ProbeStage → List Instr
  | .double =>
    [.LUI .x10 512, .SLLI .x11 .x19 3, .ADD .x11 .x11 .x20, .SLLI .x11 .x11 12,
     .LUI .x15 320, .ADD .x11 .x11 .x15,
     .SLLI .x12 .x19 3, .ADD .x12 .x12 .x20, .SLLI .x12 .x12 12,
     .LUI .x15 320, .ADD .x12 .x12 .x15, .JAL .x1 1592]
  | .compare =>
    [.LUI .x11 512, .SLLI .x12 .x24 12, .LUI .x15 448, .ADD .x12 .x12 .x15, .JAL .x1 1492]
def probeSetup (stage : ProbeStage) (state : State) : State :=
  (probeInstructions stage).foldl execInstrBr state

theorem run_probeSetup (stage : ProbeStage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*probeIndex stage)) :
    Runs Program.image state (probeSetup stage state) (probeCount stage) (probeCount stage) := by
  have count : (probeInstructions stage).length = probeCount stage := by cases stage <;> rfl
  rw [← count]
  apply run_path (probeInstructions stage)
    ((List.range (probeCount stage)).map (probeIndex stage + ·)) state (by cases stage <;> rfl)
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;>
      simp [probeInstructions,probeIndex,probeCount,execInstrBr,MachineState.setPC,pc]
  · cases stage <;> intro i <;> fin_cases i <;> simp [probeIndex,probeCount]
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;> rfl

theorem probeSetup_main (stage : ProbeStage) (state : State) : MainPreserved state (probeSetup stage state) := by
  intro reg saved
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;> cases stage <;>
    simp only [probeSetup,probeInstructions,List.foldl_cons,List.foldl_nil,
      execInstrBr,reg_pc,reg_set,reduceCtorEq,↓reduceIte]
theorem probeSetup_memory (stage : ProbeStage) (state : State) (address : Word) :
    (probeSetup stage state).getMem address = state.getMem address := by
  cases stage <;> simp only [probeSetup,probeInstructions,List.foldl_cons,List.foldl_nil,
    execInstrBr,mem_pc,MachineState.getMem_setReg]
theorem probeSetup_effect (stage : ProbeStage) (state : State) : WorkEffect state (probeSetup stage state) [] :=
  WorkEffect.of_memory (probeSetup_main stage state) (probeSetup_memory stage state)

theorem probeSetup_pc (stage : ProbeStage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*probeIndex stage)) :
    (probeSetup stage state).pc = BitVec.ofNat 64 (4096+4*probeTarget stage) ∧
    (probeSetup stage state).getReg .x1 = BitVec.ofNat 64 (4096+4*(probeIndex stage+probeCount stage)) := by
  cases stage <;>
    simp only [probeSetup,probeInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
      pc_set,reg_pc,reg_set,reduceCtorEq,↓reduceIte,pc,probeIndex,probeCount,probeTarget,signExtend21] <;>
    constructor <;> decide

theorem probeDouble_arguments (state : State) (k j : Nat)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j) :
    (probeSetup .double state).getReg .x10 = workSlot 256 ∧
    (probeSetup .double state).getReg .x11 = workSlot (reduceRowWork true k j) ∧
    (probeSetup .double state).getReg .x12 = workSlot (reduceRowWork true k j) := by
  simp only [probeSetup,probeInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
    reg_pc,reg_set,reduceCtorEq,↓reduceIte,rk,rj]
  refine ⟨by decide, ?_, ?_⟩
  all_goals
    change (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 j) <<< 12) + 1310720#64 = _
    exact (reduceCoefficientAddress_calc k j).trans (reduceRowSlot_work true k j)

theorem probeCompare_arguments (state : State) (index : Nat)
    (counter : state.getReg .x24 = BitVec.ofNat 64 index) :
    (probeSetup .compare state).getReg .x11 = workSlot 256 ∧
    (probeSetup .compare state).getReg .x12 = workSlot (192+index) := by
  simp only [probeSetup,probeInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
    reg_pc,reg_set,reduceCtorEq,↓reduceIte,counter]
  refine ⟨by decide, ?_⟩
  change (BitVec.ofNat 64 index <<< 12) + 1835008#64 = _
  exact quotientAddress_calc index

def probeBranchInstructions : List Instr := [.ADDI .x5 .x0 1,.BNE .x10 .x5 372]
def probeBranch (state : State) : State := probeBranchInstructions.foldl execInstrBr state
theorem run_probeBranch (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*194)) :
    Runs Program.image state (probeBranch state) 2 2 := by
  apply run_path probeBranchInstructions [194,195] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [probeBranchInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem probeBranch_fields (state : State) (left right : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*194))
    (word : state.getReg .x10 = ProgramCompare.compareWord left right) :
    (probeBranch state).pc = BitVec.ofNat 64 (4096+4*(if right < left then 196 else 288)) ∧
    WorkEffect state (probeBranch state) [] := by
  have register (reg : Reg) (different : reg ≠ .x5) :
      (probeBranch state).getReg reg = state.getReg reg := by
    simp only [probeBranch,probeBranchInstructions,List.foldl_cons,List.foldl_nil,execInstrBr]
    split <;> simp only [reg_pc,reg_set,different,↓reduceIte] <;>
      cases reg <;> simp_all [reg_zero]
  have memory (address : Word) : (probeBranch state).getMem address = state.getMem address := by
    simp only [probeBranch,probeBranchInstructions,List.foldl_cons,List.foldl_nil,execInstrBr]
    split <;> rfl
  refine ⟨?_,WorkEffect.of_memory (fun reg main => register reg (by
    intro equal; subst reg; simp [MainRegister] at main)) memory⟩
  by_cases less : left < right <;> by_cases greater : right < left <;>
    simp [probeBranch,probeBranchInstructions,execInstrBr,pc_set,reg_pc,reg_set,reg_zero,
      word,ProgramCompare.compareWord,less,greater,pc,signExtend12,signExtend13]
  all_goals omega

attribute [irreducible] probeHeader probeSetup probeBranch
end HermiteSVP.RiscvCandidate.MainExecution
