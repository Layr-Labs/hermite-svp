import RiscvCandidate.MainSwapLaterRow

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
open MainSwapRows (MainExceptColumn)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Main registers that survive the later-row loop, which keeps its slot pointers in
`x25`..`x29` and its row counter in `x21`. -/
def LaterKept (reg : Reg) : Prop :=
  MainRegister reg ∧ reg ≠ .x21 ∧ reg ≠ .x25 ∧ reg ≠ .x26 ∧ reg ≠ .x27 ∧ reg ≠ .x28 ∧ reg ≠ .x29

def LaterExcept (start finish : State) : Prop :=
  ∀ reg, LaterKept reg → finish.getReg reg = start.getReg reg

theorem LaterExcept.refl (state : State) : LaterExcept state state := fun _ _ => rfl
theorem LaterExcept.trans {a b c : State} (ab : LaterExcept a b) (bc : LaterExcept b c) :
    LaterExcept a c := fun reg kept => (bc reg kept).trans (ab reg kept)
theorem LaterExcept.of_main {a b : State} (main : MainPreserved a b) : LaterExcept a b :=
  fun reg kept => main reg kept.1
theorem LaterExcept.of_column {a b : State} (main : MainExceptColumn a b) : LaterExcept a b :=
  fun reg kept => main reg kept.1 kept.2.1

theorem Control.after_later {start finish : State} {n k j next : Nat}
    (control : MainSwapRows.Control start n k j) (main : LaterExcept start finish)
    (column : finish.getReg .x21 = BitVec.ofNat 64 next) : MainSwapRows.Control finish n k next := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,column⟩
  all_goals rw [main _ (by simp [LaterKept,MainRegister])]
  · exact control.index
  · exact control.previous
  · exact control.next
  · exact control.stack
  · exact control.dimension

theorem workSlot_add (m d : Nat) : workSlot m + BitVec.ofNat 64 (4096*d) = workSlot (m+d) := by
  unfold workSlot indexedSlot
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  ring

def tailInstructions : List Instr :=
  [.ADDI .x21 .x21 1,.ADD .x27 .x27 .x29,.ADD .x28 .x28 .x29,.BLTU .x21 .x18 (-148)]
def tailEnd (state : State) : State := tailInstructions.foldl execInstrBr state

theorem run_tail (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*481)) :
    Runs Program.image state (tailEnd state) 4 4 := by
  apply run_path tailInstructions [481,482,483,484] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [tailInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem tailEnd_fields (state : State) (n i : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*481))
    (column : state.getReg .x21=BitVec.ofNat 64 i)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n) (hi : i<8) (hn : n≤8) :
    (tailEnd state).pc=BitVec.ofNat 64 (4096+4*(if i+1<n then 447 else 485)) ∧
    (tailEnd state).getReg .x21=BitVec.ofNat 64 (i+1) ∧
    (∀ address,(tailEnd state).getMem address=state.getMem address) ∧
    (∀ reg,reg≠.x21 → reg≠.x27 → reg≠.x28 → (tailEnd state).getReg reg=state.getReg reg) ∧
    (tailEnd state).getReg .x27=state.getReg .x27+state.getReg .x29 ∧
    (tailEnd state).getReg .x28=state.getReg .x28+state.getReg .x29 := by
  have test:=MainOutput.ult_successor i n hi hn
  by_cases more : i+1<n <;>
    simp [tailEnd,tailInstructions,execInstrBr,reg_pc,reg_set,pc_set,mem_pc,
      MachineState.getMem_setReg,reg_zero,pc,dimension,column,signExtend12,signExtend13,
      test,more,BitVec.ofNat_add] <;> intro reg h21 h27 h28 <;> cases reg <;> simp_all [reg_zero]

theorem tail_pointers (state : State) (n k i : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*481))
    (column : state.getReg .x21=BitVec.ofNat 64 i)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n) (hi : i<8) (hn : n≤8)
    (ptr : Pointers state k i) : Pointers (tailEnd state) k (i+1) := by
  have f:=tailEnd_fields state n i pc column dimension hi hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [f.2.2.2.1 .x25 (by decide) (by decide) (by decide)]; exact ptr.previous
  · rw [f.2.2.2.1 .x26 (by decide) (by decide) (by decide)]; exact ptr.next
  · rw [f.2.2.2.2.1,ptr.current,ptr.stride,show (32768:Nat) = 4096*8 by rfl,workSlot_add]
    congr 1; ring
  · rw [f.2.2.2.2.2,ptr.low,ptr.stride,show (32768:Nat) = 4096*8 by rfl,workSlot_add]
    congr 1; ring
  · rw [f.2.2.2.1 .x29 (by decide) (by decide) (by decide)]; exact ptr.stride

/-- Pointer setup at 434..446 for the first later row. -/
def setupInstructions : List Instr :=
  [.LUI .x15 448,.SLLI .x25 .x20 12,.ADD .x25 .x25 .x15,.SLLI .x26 .x24 12,.ADD .x26 .x26 .x15,
   .LUI .x15 320,.SLLI .x28 .x21 3,.ADD .x28 .x28 .x20,.SLLI .x28 .x28 12,.ADD .x28 .x28 .x15,
   .LUI .x29 1,.ADD .x27 .x28 .x29,.LUI .x29 8]
def setupEnd (state : State) : State := setupInstructions.foldl execInstrBr state

theorem run_setupBlock (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*434)) :
    Runs Program.image state (setupEnd state) 13 13 := by
  apply run_path setupInstructions [434,435,436,437,438,439,440,441,442,443,444,445,446] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [setupInstructions,execInstrBr,pc_set,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem setupEnd_fields (state : State) (n k i : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*434))
    (control : MainSwapRows.Control state n k i) (positive : 0<k) :
    (setupEnd state).pc=BitVec.ofNat 64 (4096+4*447) ∧
    Pointers (setupEnd state) k i ∧
    (∀ address,(setupEnd state).getMem address=state.getMem address) ∧
    (∀ reg,reg≠.x15 → reg≠.x25 → reg≠.x26 → reg≠.x27 → reg≠.x28 → reg≠.x29 →
      (setupEnd state).getReg reg=state.getReg reg) := by
  have previous:=control.previous
  have next:=control.next
  have column:=control.column
  have low : (setupEnd state).getReg .x28 = workSlot (64+8*i+(k-1)) := by
    rw [← MainLovasz.coefficient_calc]
    simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set,previous,column]
  refine ⟨?_,⟨?_,?_,?_,low,?_⟩,?_,?_⟩
  · simp [setupEnd,setupInstructions,execInstrBr,pc_set,pc]
  · rw [← MainLovasz.determinant_calc]
    simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set,previous]
  · rw [← MainLovasz.determinant_calc]
    simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set,next]
  · have h : (setupEnd state).getReg .x27 = (setupEnd state).getReg .x28 + BitVec.ofNat 64 (4096*1) := by
      simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set]
    rw [h,low,workSlot_add]
    congr 1; omega
  · simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set]
  · intro address
    simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set,mem_pc,MachineState.getMem_setReg]
  · intro reg h15 h25 h26 h27 h28 h29
    simp [setupEnd,setupInstructions,execInstrBr,reg_pc,reg_set,h15,h25,h26,h27,h28,h29]
    by_cases h0 : reg = .x0
    · subst h0; simp [reg_zero]
    · simp [h0]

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

/-- The loop entry at word 419 jumps over dead words to the pointer setup at 434. -/
def jumpEnd (state : State) : State := execInstrBr state (.JAL .x0 60)

theorem run_jump (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*419)) :
    Runs Program.image state (jumpEnd state) 1 1 := by
  apply run_path [.JAL .x0 60] [419] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem jumpEnd_fields (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*419)) :
    (jumpEnd state).pc=BitVec.ofNat 64 (4096+4*434) ∧
    (∀ reg,(jumpEnd state).getReg reg=state.getReg reg) ∧
    (∀ address,(jumpEnd state).getMem address=state.getMem address) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · simp [jumpEnd,execInstrBr,pc_set,pc,signExtend21]
  · intro reg; simp only [jumpEnd,execInstrBr,reg_pc,reg_set]
    by_cases h : reg = .x0
    · subst h; simp [reg_zero]
    · simp [h]

end HermiteSVP.RiscvCandidate.MainSwapLater
