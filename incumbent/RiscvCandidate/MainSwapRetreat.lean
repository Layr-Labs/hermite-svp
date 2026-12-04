import RiscvCandidate.MainSwapLaterLoop
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def retreatStart (state : State) : State := execInstrBr state (.ADDI .x5 .x0 1)
def retreatBranch (state : State) : State := execInstrBr state (.BEQ .x19 .x5 (-1256))
def retreatBack (state : State) : State :=
  execInstrBr (execInstrBr state (.ADDI .x19 .x19 (-1))) (.JAL .x0 (-1236))
def retreatEnd (state : State) (one : Bool) : State :=
  if one then retreatBranch (retreatStart state) else retreatBack (retreatBranch (retreatStart state))


theorem retreatStart_fields (state : State) :
    (retreatStart state).pc=state.pc+4#64 ∧ (retreatStart state).getReg .x5=1#64 ∧
    (∀ reg,reg≠.x5 → (retreatStart state).getReg reg=state.getReg reg) ∧
    (∀ address,(retreatStart state).getMem address=state.getMem address) := by
  simp [retreatStart,execInstrBr,reg_pc,reg_set,pc_set,reg_zero,mem_pc,MachineState.getMem_setReg,signExtend12]
  intro reg different; cases reg <;> simp_all [reg_zero]


theorem retreatBranch_fields (state : State) (one : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*486))
    (reg5 : state.getReg .x5=1#64)
    (test : (state.getReg .x19=1#64) ↔ one=true) :
    (retreatBranch state).pc=BitVec.ofNat 64 (4096+4*(if one then 172 else 487)) ∧
    (∀ reg,(retreatBranch state).getReg reg=state.getReg reg) ∧
    (∀ address,(retreatBranch state).getMem address=state.getMem address) := by
  cases one <;> simp [retreatBranch,execInstrBr,pc_set,reg5,test,pc,signExtend13,reg_pc,mem_pc]


theorem retreatBack_fields (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*487)) :
    (retreatBack state).pc=BitVec.ofNat 64 (4096+4*179) ∧
    (retreatBack state).getReg .x19=state.getReg .x19+(-1#64) ∧
    (∀ reg,reg≠.x19 → (retreatBack state).getReg reg=state.getReg reg) ∧
    (∀ address,(retreatBack state).getMem address=state.getMem address) := by
  simp [retreatBack,execInstrBr,reg_pc,reg_set,pc_set,reg_zero,mem_pc,
    MachineState.getMem_setReg,signExtend12,signExtend21,pc]
  intro reg different; cases reg <;> simp_all [reg_zero]


theorem run_retreatBack (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*487)) :
    Runs Program.image state (retreatBack state) 2 2 := by
  have first : Runs Program.image state (execInstrBr state (.ADDI .x19 .x19 (-1))) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 487 (.base (.ADDI .x19 .x19 (-1)))
      (by decide) pc rfl) rfl
  have second : Runs Program.image (execInstrBr state (.ADDI .x19 .x19 (-1))) (retreatBack state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image _ 488 (.base (.JAL .x0 (-1236)))
      (by decide) (by simp [execInstrBr,pc_set,pc]) rfl) rfl
  exact first.thenDo second

theorem run_retreatStart (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*485)) :
    Runs Program.image state (retreatStart state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 485 (.base (.ADDI .x5 .x0 1))
    (by decide) pc rfl) rfl

theorem run_retreatBranch (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*486)) :
    Runs Program.image state (retreatBranch state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 486 (.base (.BEQ .x19 .x5 (-1256)))
    (by decide) pc rfl) rfl

attribute [irreducible] retreatStart retreatBranch retreatBack



theorem run_retreatPrefix (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*485)) :
    Runs Program.image state (retreatBranch (retreatStart state)) 2 2 := by
  have first := run_retreatStart state pc
  have startPc : (retreatStart state).pc=BitVec.ofNat 64 (4096+4*486) := by
    rw [(retreatStart_fields state).1,pc]
    rfl
  exact first.thenDo (run_retreatBranch (retreatStart state) startPc)


theorem run_retreatFour (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*485))
    (test : state.getReg .x19≠1#64) :
    Runs Program.image state (retreatBack (retreatBranch (retreatStart state))) 4 4 := by
  have start := retreatStart_fields state
  have startPc : (retreatStart state).pc=BitVec.ofNat 64 (4096+4*486) := by
    rw [start.1,pc]
    rfl
  have branch := retreatBranch_fields (retreatStart state) false startPc start.2.1
    (by rw [start.2.2.1 .x19 (by decide)]; simp only [test,Bool.false_eq_true])
  exact (run_retreatPrefix state pc).thenDo (run_retreatBack _ branch.1)


private theorem runs_select (image : Image) (start yes no : State) (one : Bool)
    (yesRun : one=true → Runs image start yes 2 2)
    (noRun : one=false → Runs image start no 4 4) :
    Runs image start (if one then yes else no) (if one then 2 else 4) (if one then 2 else 4) := by
  cases one with
  | false => exact noRun rfl
  | true => exact yesRun rfl

theorem run_retreat (state : State) (one : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*485))
    (test : (state.getReg .x19=1#64) ↔ one=true) :
    Runs Program.image state (retreatEnd state one) (if one then 2 else 4) (if one then 2 else 4) := by
  change Runs Program.image state
    (if one then retreatBranch (retreatStart state) else retreatBack (retreatBranch (retreatStart state)))
    (if one then 2 else 4) (if one then 2 else 4)
  apply runs_select
  · intro equal
    exact run_retreatPrefix state pc
  · intro equal
    exact run_retreatFour state pc (by rw [equal] at test; simpa only [Bool.false_eq_true,iff_false] using test)


theorem one_word (k : Nat) (hk : k<8) : (BitVec.ofNat 64 k=1#64) ↔ k=1 := by
  constructor
  · intro equal
    have value:=congrArg BitVec.toNat equal
    change k%2^64=1 at value
    rwa [Nat.mod_eq_of_lt (by omega)] at value
  · rintro rfl; rfl



theorem retreatEnd_fields (state : State) (k : Nat) (positive : 0<k) (hk : k<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*485))
    (index : state.getReg .x19=BitVec.ofNat 64 k) :
    (retreatEnd state (decide (k=1))).pc=BitVec.ofNat 64 (4096+4*(if k=1 then 172 else 179)) ∧
    (retreatEnd state (decide (k=1))).getReg .x19=BitVec.ofNat 64 (max 1 (k-1)) ∧
    (∀ address,(retreatEnd state (decide (k=1))).getMem address=state.getMem address) ∧
    (∀ reg,MainRegister reg → reg≠.x19 →
      (retreatEnd state (decide (k=1))).getReg reg=state.getReg reg) := by
  have start:=retreatStart_fields state
  have branch:=retreatBranch_fields (retreatStart state) (decide (k=1))
    (by rw [start.1,pc]; rfl) start.2.1
    (by rw [start.2.2.1 .x19 (by decide),index,one_word k hk]; simp)
  have main : ∀ reg,MainRegister reg → reg≠.x5 := by
    intro reg saved
    rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  by_cases one : k=1
  · simp only [retreatEnd,one,decide_true,↓reduceIte] at branch ⊢
    refine ⟨branch.1,?_,?_,?_⟩
    · rw [branch.2.1,start.2.2.1 .x19 (by decide),index,one]; rfl
    · intro address; rw [branch.2.2,start.2.2.2]
    · intro reg saved different; rw [branch.2.1,start.2.2.1 reg (main reg saved)]
  · simp only [retreatEnd,one,decide_false,Bool.false_eq_true,↓reduceIte] at branch ⊢
    have back:=retreatBack_fields (retreatBranch (retreatStart state)) branch.1
    refine ⟨back.1,?_,?_,?_⟩
    · rw [back.2.1,branch.2.1,start.2.2.1 .x19 (by decide),index,
        show max 1 (k-1)=k-1 by omega]
      exact decrement_word k positive
    · intro address; rw [back.2.2.2,branch.2.2,start.2.2.2]
    · intro reg saved different
      rw [back.2.2.1 reg different,branch.2.1,start.2.2.1 reg (main reg saved)]



end HermiteSVP.RiscvCandidate.MainLovasz
