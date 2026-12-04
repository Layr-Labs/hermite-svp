import RiscvCandidate.MainSwapRowsCell
import RiscvCandidate.MainOutputTail

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Cycle allowance of one exchanged coordinate pair, including the loop tail. -/
def iterationBudget (region : Section) : Nat := 27 + 3 * copyCallBudget (cellBits region)

def limitReg : Section → Reg | .basis => .x18 | .coefficients => .x20
def limit (region : Section) (n k : Nat) : Nat :=
  match region with | .basis => n | .coefficients => k-1
def tailIndex (region : Section) : Nat := startIndex region+25
def endIndex (region : Section) : Nat := startIndex region+27
def tailInstructions (region : Section) : List Instr :=
  [.ADDI .x21 .x21 1, .BLTU .x21 (limitReg region) (-104)]
def tailEnd (region : Section) (state : State) : State :=
  (tailInstructions region).foldl execInstrBr state

theorem run_tail (region : Section) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*tailIndex region)) :
    Runs Program.image state (tailEnd region state) 2 2 := by
  apply run_path (tailInstructions region) [tailIndex region,tailIndex region+1] state rfl
  · cases region <;> intro i <;> fin_cases i <;> rfl
  · cases region <;> intro i <;> fin_cases i <;>
      simp [tailInstructions,tailIndex,startIndex,execInstrBr,pc_set,pc]
  · cases region <;> intro i <;> fin_cases i <;> simp [tailIndex,startIndex]
  · cases region <;> intro i <;> fin_cases i <;> rfl
  · cases region <;> intro i <;> fin_cases i <;> rfl

theorem tailEnd_fields (region : Section) (state : State) (j total : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*tailIndex region))
    (column : state.getReg .x21 = BitVec.ofNat 64 j)
    (boundary : state.getReg (limitReg region) = BitVec.ofNat 64 total)
    (hj : j<8) (ht : total≤8) :
    (tailEnd region state).pc =
      BitVec.ofNat 64 (4096+4*(if j+1<total then startIndex region else endIndex region)) ∧
    (tailEnd region state).getReg .x21 = BitVec.ofNat 64 (j+1) ∧
    (∀ address, (tailEnd region state).getMem address = state.getMem address) ∧
    (∀ reg, reg≠.x21 → (tailEnd region state).getReg reg = state.getReg reg) := by
  have test : (BitVec.ofNat 64 j + signExtend12 (1#12)).ult (BitVec.ofNat 64 total) =
      decide (j+1<total) := MainOutput.ult_successor j total hj ht
  have rawCounter : state.regs .x21 = BitVec.ofNat 64 j := column
  cases region <;> have rawLimit : state.regs _ = BitVec.ofNat 64 total := boundary
  all_goals
    simp only [limitReg] at rawLimit
    by_cases more : j+1<total <;>
      simp [tailEnd,tailInstructions,tailIndex,startIndex,endIndex,limitReg,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.getMem,
        pc,rawCounter,rawLimit,test,more,BitVec.ofNat_add]
  all_goals repeat' constructor
  all_goals first | decide | (intro reg h; cases reg <;> simp_all)

def MainExceptColumn (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → reg≠.x21 → finish.getReg reg = start.getReg reg

theorem MainExceptColumn.refl (state : State) : MainExceptColumn state state :=
  fun _ _ _ => rfl
theorem MainExceptColumn.trans {a b c : State}
    (ab : MainExceptColumn a b) (bc : MainExceptColumn b c) : MainExceptColumn a c :=
  fun reg main h21 => (bc reg main h21).trans (ab reg main h21)
theorem MainPreserved.exceptColumn {a b : State} (main : MainPreserved a b) :
    MainExceptColumn a b := fun reg saved _ => main reg saved

theorem Control.after_column {start finish : State} {n k j next : Nat}
    (control : Control start n k j) (main : MainExceptColumn start finish)
    (column : finish.getReg .x21 = BitVec.ofNat 64 next) : Control finish n k next := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,column⟩
  all_goals rw [main _ (by simp [MainRegister]) (by decide)]
  · exact control.index
  · exact control.previous
  · exact control.next
  · exact control.stack
  · exact control.dimension

theorem run_iteration (region : Section) (state : State) (n k j : Nat) (top bottom : Int)
    (positive : 0<k) (bound : k<8) (columnBound : j<8) (limitBound : limit region n k≤8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*startIndex region))
    (control : Control state n k j)
    (topStored : StoresInt state (workSlot (rowSlot region k j)) top)
    (bottomStored : StoresInt state (workSlot (rowSlot region (k-1) j)) bottom)
    (topSmall : top.natAbs ≤ 2^cellBits region) (bottomSmall : bottom.natAbs ≤ 2^cellBits region) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ iterationBudget region ∧
      finish.pc = BitVec.ofNat 64 (4096+4*
        (if j+1<limit region n k then startIndex region else endIndex region)) ∧
      Control finish n k (j+1) ∧ MainExceptColumn state finish ∧
      StoresInt finish (workSlot (rowSlot region k j)) bottom ∧
      StoresInt finish (workSlot (rowSlot region (k-1) j)) top ∧
      (∀ slot, slot<288 → slot∉[265,rowSlot region k j,rowSlot region (k-1) j] →
        SlotMemoryEq state finish (workSlot slot)) := by
  obtain ⟨middle,steps,run,budget,middlePc,middleControl,topResult,bottomResult,effect⟩ :=
    run_swapCell region state n k j top bottom positive bound columnBound pc control topStored bottomStored topSmall bottomSmall
  have boundary : middle.getReg (limitReg region) = BitVec.ofNat 64 (limit region n k) := by
    cases region
    · exact middleControl.dimension
    · exact middleControl.previous
  have fields := tailEnd_fields region middle j (limit region n k)
    middlePc middleControl.column boundary columnBound limitBound
  have lastMain : MainExceptColumn middle (tailEnd region middle) :=
    fun reg _ h21 => fields.2.2.2 reg h21
  refine ⟨tailEnd region middle,steps+2,run.thenDo (run_tail region middle middlePc),
    by unfold iterationBudget; omega,fields.1,middleControl.after_column lastMain fields.2.1,
    (MainPreserved.exceptColumn effect.main).trans lastMain,?_,?_,?_⟩
  · exact topResult.frame (fun _ _ => fields.2.2.1 _)
  · exact bottomResult.frame (fun _ _ => fields.2.2.1 _)
  · intro slot inside outside
    exact (effect.memory slot inside outside).trans (fun _ _ => fields.2.2.1 _)

end HermiteSVP.RiscvCandidate.MainSwapRows
