import RiscvCandidate.MainSwapLaterRow

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
open MainSwapRows (MainExceptColumn)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def tailInstructions : List Instr := [.ADDI .x21 .x21 1,.BLTU .x21 .x18 (-260)]
def tailEnd (state : State) : State := tailInstructions.foldl execInstrBr state

theorem run_tail (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*483)) :
    Runs Program.image state (tailEnd state) 2 2 := by
  apply run_path tailInstructions [483,484] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [tailInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem tailEnd_fields (state : State) (n i : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*483))
    (column : state.getReg .x21=BitVec.ofNat 64 i)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n) (hi : i<8) (hn : n≤8) :
    (tailEnd state).pc=BitVec.ofNat 64 (4096+4*(if i+1<n then 419 else 485)) ∧
    (tailEnd state).getReg .x21=BitVec.ofNat 64 (i+1) ∧
    (∀ address,(tailEnd state).getMem address=state.getMem address) ∧
    (∀ reg,reg≠.x21 → (tailEnd state).getReg reg=state.getReg reg) := by
  have test:=MainOutput.ult_successor i n hi hn
  by_cases more : i+1<n <;>
    simp [tailEnd,tailInstructions,execInstrBr,reg_pc,reg_set,pc_set,mem_pc,
      MachineState.getMem_setReg,reg_zero,pc,dimension,column,signExtend12,signExtend13,
      test,more,BitVec.ofNat_add] <;> intro reg h21 <;> cases reg <;> simp_all [reg_zero]

def entryInstructions : List Instr := [.ADDI .x21 .x19 1,.BGEU .x21 .x18 268]
def entryEnd (state : State) : State := entryInstructions.foldl execInstrBr state
theorem run_entry (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*417)) :
    Runs Program.image state (entryEnd state) 2 2 := by
  apply run_path entryInstructions [417,418] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [entryInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem entryEnd_fields (state : State) (n k j : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*417))
    (control : MainSwapRows.Control state n k j) (hk : k<8) (hn : n≤8) :
    (entryEnd state).pc=BitVec.ofNat 64 (4096+4*(if k+1<n then 419 else 485)) ∧
    MainSwapRows.Control (entryEnd state) n k (k+1) ∧
    MainExceptColumn state (entryEnd state) ∧
    (∀ address,(entryEnd state).getMem address=state.getMem address) := by
  have test:=MainOutput.ult_successor k n hk hn
  have index:=control.index
  have dimension:=control.dimension
  have fields :
      (entryEnd state).pc=BitVec.ofNat 64 (4096+4*(if k+1<n then 419 else 485)) ∧
      (entryEnd state).getReg .x21=BitVec.ofNat 64 (k+1) ∧
      (∀ reg,reg≠.x21 → (entryEnd state).getReg reg=state.getReg reg) ∧
      (∀ address,(entryEnd state).getMem address=state.getMem address) := by
    by_cases more : k+1<n <;>
      simp [entryEnd,entryInstructions,execInstrBr,reg_pc,reg_set,pc_set,mem_pc,
        MachineState.getMem_setReg,reg_zero,pc,index,dimension,signExtend12,signExtend13,
        test,more,BitVec.ofNat_add] <;> intro reg h21 <;> cases reg <;> simp_all [reg_zero]
  have main : MainExceptColumn state (entryEnd state) :=
    fun reg _ h21 => fields.2.2.1 reg h21
  exact ⟨fields.1,control.after_column main fields.2.1,main,fields.2.2.2⟩

end HermiteSVP.RiscvCandidate.MainSwapLater
