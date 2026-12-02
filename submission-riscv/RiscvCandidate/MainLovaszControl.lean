import RiscvCandidate.MainLovaszArithmetic

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def initialInstructions : List Instr := [.ADDI .x20 .x19 (-1),.ADDI .x24 .x19 1]
def initialEnd (state : State) : State := initialInstructions.foldl execInstrBr state

theorem run_initial (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 291)) :
    Runs Program.image state (initialEnd state) 2 2 := by
  apply run_path initialInstructions [291,292] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [initialInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem decrement_word (k : Nat) (positive : 0 < k) :
    BitVec.ofNat 64 k + signExtend12 (-1) = BitVec.ofNat 64 (k-1) := by
  have successor : BitVec.ofNat 64 (k-1)+1#64 = BitVec.ofNat 64 k := by
    change BitVec.ofNat 64 (k-1)+BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  rw [← successor]
  change (BitVec.ofNat 64 (k-1)+1#64)+(-1#64) = _
  simp [BitVec.add_assoc]

theorem initialEnd_fields (state : State) (k : Nat) (positive : 0 < k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 291))
    (index : state.getReg .x19 = BitVec.ofNat 64 k)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    (initialEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 293) ∧
      Control (initialEnd state) k ∧
      (∀ address,(initialEnd state).getMem address = state.getMem address) ∧
      (∀ reg,reg ≠ .x20 → reg ≠ .x24 →
        (initialEnd state).getReg reg = state.getReg reg) := by
  have control : Control (initialEnd state) k := by
    constructor <;>
      simp [initialEnd,initialInstructions,execInstrBr,reg_pc,reg_set,
        index,stack,decrement_word k positive,BitVec.ofNat_add]
    · exact decrement_word k positive
    · rfl
  refine ⟨?_,control,?_,?_⟩
  · simp [initialEnd,initialInstructions,execInstrBr,pc_set,pc]
  · intro address; rfl
  · intro reg h20 h24
    simp only [initialEnd,initialInstructions,List.foldl_cons,List.foldl_nil,
      execInstrBr,reg_pc,reg_set]
    cases reg <;> simp_all [reg_zero]

theorem nonnegative_natAbs_lt (left right : Int) (hl : 0 ≤ left) (hr : 0 ≤ right) :
    left.natAbs < right.natAbs ↔ left < right := by
  have leq := Int.natAbs_of_nonneg hl
  have req := Int.natAbs_of_nonneg hr
  omega

/-- Comparison follows the actual absolute-value routine, justified here by
nonnegativity of the two Lovász expressions. -/
theorem run_test (state : State) (k : Nat) (left right : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 333))
    (control : Control state k)
    (lhs : StoresInt state (workSlot 258) left)
    (rhs : StoresInt state (workSlot 259) right)
    (leftBound : left.natAbs ≤ 2 ^ lovaszCompareBits k)
    (rightBound : right.natAbs ≤ 2 ^ lovaszCompareBits k)
    (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ lovaszCompareBudget k ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * if left < right then 339 else 337) ∧
      Control finish k ∧ WorkEffect state finish [] := by
  have fields := callEnd_control .compare state pc
  have args := callEnd_arguments .compare state k control.index control.previous control.next
  have prepare := callEnd_effect .compare state
  obtain ⟨compared,steps,run,budget,comparison,comparedPC,comparedEffect⟩ :=
    run_workCompareBounded (callEnd .compare state) 258 259 left right (lovaszCompareBits k) fields.1 args.2.1
      (args.2.2 (by decide) (by decide) (by decide))
      (prepare.frame _ (by decide) (by simp) lhs)
      (prepare.frame _ (by decide) (by simp) rhs) leftBound rightBound (by decide) (by decide)
  have comparedPC' : compared.pc = BitVec.ofNat 64 (4096 + 4 * 336) := by
    rw [comparedPC,fields.2,return_aligned]
    rfl
  have effect := (prepare.trans comparedEffect).trans (branchEnd_effect compared)
  refine ⟨branchEnd compared,3+steps+1,
    ((run_callSetup .compare state pc).thenDo run).thenDo (run_branch compared comparedPC'),
    by unfold lovaszCompareBudget; omega,?_,control.after effect.main,?_⟩
  · rw [branchEnd_pc compared left.natAbs right.natAbs comparedPC' comparison]
    simp only [nonnegative_natAbs_lt left right leftNonnegative rightNonnegative]
  · simpa using effect

def advanceInstructions : List Instr := [.ADDI .x19 .x19 1,.JAL .x0 (-664)]
def advanceEnd (state : State) : State := advanceInstructions.foldl execInstrBr state

theorem run_advance (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 337)) :
    Runs Program.image state (advanceEnd state) 2 2 := by
  apply run_path advanceInstructions [337,338] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [advanceInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem advanceEnd_fields (state : State) (k : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 337))
    (index : state.getReg .x19 = BitVec.ofNat 64 k) :
    (advanceEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 172) ∧
      (advanceEnd state).getReg .x19 = BitVec.ofNat 64 (k+1) ∧
      (∀ address,(advanceEnd state).getMem address = state.getMem address) ∧
      (∀ reg,reg ≠ .x19 → (advanceEnd state).getReg reg = state.getReg reg) := by
  simp [advanceEnd,advanceInstructions,execInstrBr,reg_pc,reg_set,pc_set,mem_pc,
    MachineState.getMem_setReg,reg_zero,index,pc,BitVec.ofNat_add,signExtend12,signExtend21]
  intro reg h19
  cases reg <;> simp_all [reg_zero]

end HermiteSVP.RiscvCandidate.MainLovasz
