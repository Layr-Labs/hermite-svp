import RiscvCandidate.MainSwapRowsLoop

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def entryIndex : Section → Nat | .basis => 360 | .coefficients => 388
def entryInstructions : Section → List Instr
  | .basis => [.ADDI .x21 .x0 0]
  | .coefficients => [.ADDI .x21 .x0 0,.BEQ .x20 .x0 112]
def entryEnd (region : Section) (state : State) : State :=
  (entryInstructions region).foldl execInstrBr state

theorem run_entry (region : Section) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*entryIndex region)) :
    Runs Program.image state (entryEnd region state)
      (entryInstructions region).length (entryInstructions region).length := by
  apply run_path (entryInstructions region)
    ((List.range (entryInstructions region).length).map (entryIndex region+·)) state (by simp)
  · cases region <;> intro i <;> fin_cases i <;> rfl
  · cases region <;> intro i <;> fin_cases i <;>
      simp [entryInstructions,entryIndex,execInstrBr,pc_set,pc]
  · cases region <;> intro i <;> fin_cases i <;> simp [entryIndex,entryInstructions]
  · cases region <;> intro i <;> fin_cases i <;> rfl
  · cases region <;> intro i <;> fin_cases i <;> rfl

theorem entryEnd_fields (region : Section) (state : State) (n k j : Nat)
    (positive : 0<n) (bound : k<8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*entryIndex region))
    (control : Control state n k j) :
    (entryEnd region state).pc = BitVec.ofNat 64 (4096+4*
      (if limit region n k=0 then endIndex region else startIndex region)) ∧
    Control (entryEnd region state) n k 0 ∧ MainExceptColumn state (entryEnd region state) ∧
    (∀ address, (entryEnd region state).getMem address = state.getMem address) := by
  have zero : (BitVec.ofNat 64 (k-1) = 0#64) ↔ k-1=0 := by
    constructor
    · intro equality
      have value := congrArg BitVec.toNat equality
      change (k-1)%2^64=0 at value
      rwa [Nat.mod_eq_of_lt (by omega)] at value
    · intro equality; rw [equality]
  have fields :
      (entryEnd region state).pc = BitVec.ofNat 64 (4096+4*
        (if limit region n k=0 then endIndex region else startIndex region)) ∧
      (entryEnd region state).getReg .x21 = 0#64 ∧
      (∀ reg,reg≠.x21 → (entryEnd region state).getReg reg=state.getReg reg) ∧
      (∀ address,(entryEnd region state).getMem address=state.getMem address) := by
    have previous := control.previous
    cases region <;> by_cases empty : k-1=0 <;>
      simp only [entryEnd,entryInstructions,entryIndex,startIndex,endIndex,limit,
        List.foldl_cons,List.foldl_nil,execInstrBr,pc_set,reg_pc,reg_set,reg_zero,
        mem_pc,MachineState.getMem_setReg,reduceCtorEq,↓reduceIte,previous,pc,
        signExtend12,signExtend13,beq_iff_eq,zero,empty,↓reduceIte,BitVec.add_zero,
        Nat.ne_zero_of_lt positive]
    all_goals refine ⟨by decide,by decide,?_,?_⟩
    all_goals first | (intro reg different; cases reg <;> simp_all [reg_zero]) |
      (intro address; trivial)
  have main : MainExceptColumn state (entryEnd region state) :=
    fun reg _ h21 => fields.2.2.1 reg h21
  exact ⟨fields.1,control.after_column main fields.2.1,main,fields.2.2.2⟩

/-- Includes the loop-counter initialization and the zero-length coefficient
prefix branch, so this theorem covers the entire real entry-to-exit path. -/
theorem run_rows (region : Section) (state : State) (n k j : Nat) (top bottom : Nat → Int)
    (dimensionPositive : 0<n) (positive : 0<k) (bound : k<8) (limitBound : limit region n k≤8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*entryIndex region))
    (control : Control state n k j)
    (stored : ∀ c,c<limit region n k →
      StoresInt state (workSlot (rowSlot region k c)) (top c) ∧
      StoresInt state (workSlot (rowSlot region (k-1) c)) (bottom c))
    (small : ∀ c, c<limit region n k →
      (top c).natAbs ≤ 2^cellBits region ∧ (bottom c).natAbs ≤ 2^cellBits region) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧
      steps ≤ 2+iterationBudget region*limit region n k ∧ finish.pc=BitVec.ofNat 64 (4096+4*endIndex region) ∧
      Control finish n k (limit region n k) ∧ MainExceptColumn state finish ∧
      (∀ c,c<limit region n k →
        StoresInt finish (workSlot (rowSlot region k c)) (bottom c) ∧
        StoresInt finish (workSlot (rowSlot region (k-1) c)) (top c)) ∧
      (∀ slot,slot<288 → Untouched region k (limit region n k) slot →
        SlotMemoryEq state finish (workSlot slot)) := by
  have run := run_entry region state pc
  have fields := entryEnd_fields region state n k j dimensionPositive bound pc control
  have count : (entryInstructions region).length≤2 := by cases region <;> decide
  by_cases empty : limit region n k=0
  · refine ⟨entryEnd region state,(entryInstructions region).length,run,by omega,
      by simpa only [if_pos empty] using fields.1,?_,fields.2.2.1,?_,?_⟩
    · simpa only [empty] using fields.2.1
    · intro c hc; omega
    · intro slot _ _ offset _; exact fields.2.2.2 _
  · have startPc := fields.1
    simp only [if_neg empty] at startPc
    have startStored : ∀ c,c<limit region n k →
        StoresInt (entryEnd region state) (workSlot (rowSlot region k c)) (top c) ∧
        StoresInt (entryEnd region state) (workSlot (rowSlot region (k-1) c)) (bottom c) := by
      intro c hc
      exact ⟨(stored c hc).1.frame (fun _ _ => fields.2.2.2 _),
        (stored c hc).2.frame (fun _ _ => fields.2.2.2 _)⟩
    obtain ⟨finish,steps,nextRun,budget,finishPc,finishControl,main,finishStored,memory⟩ :=
      run_loop region (entryEnd region state) n k top bottom positive bound (by omega)
        limitBound startPc fields.2.1 startStored small
    refine ⟨finish,(entryInstructions region).length+steps,run.thenDo nextRun,by omega,
      finishPc,finishControl,fields.2.2.1.trans main,finishStored,?_⟩
    intro slot inside untouched
    exact (show SlotMemoryEq state (entryEnd region state) (workSlot slot) from
      fun _ _ => fields.2.2.2 _).trans (memory slot inside untouched)

end HermiteSVP.RiscvCandidate.MainSwapRows
