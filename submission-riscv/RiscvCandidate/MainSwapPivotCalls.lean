import RiscvCandidate.MainLovasz
import RiscvCandidate.SwapCycles

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def IsPivotCopy (block : CallBlock) : Prop :=
  block = .savePivot ∨ block = .saveCoefficient ∨ block = .pivotCopy

theorem run_pivotCopyCall (block : CallBlock) (state : State) (k : Nat) (value : Int) (valueBits : Nat)
    (copy : IsPivotCopy block) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * callIndex block))
    (control : Control state k)
    (stored : StoresInt state (workSlot (leftIndex block k)) value)
    (valueBound : value.natAbs ≤ 2^valueBits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget valueBits + 12 ∧
      CallResult state finish block k value := by
  have properties : callTarget block = 520 ∧ block ≠ .compare ∧
      leftIndex block k ≠ destination block k ∧ (callInstructions block).length ≤ 12 := by
    rcases copy with rfl|rfl|rfl <;>
      simp [callTarget,leftIndex,destination,callInstructions] <;> omega
  have indices := call_indices block k bound
  have args := callEnd_arguments block state k control.index control.previous control.next
  have fields := callEnd_control block state pc
  have prepare := callEnd_effect block state
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workCopyBounded (callEnd block state) (destination block k) (leftIndex block k) value valueBits
      (by simpa only [properties.1] using fields.1) (args.1 properties.2.1) args.2.1
      (prepare.frame _ indices.2.1 (by simp) stored)
      indices.1 indices.2.1 properties.2.2.1 valueBound (control.after prepare.main).stack
  refine ⟨finish,(callInstructions block).length+steps,(run_callSetup block state pc).thenDo run,
    by have h:=properties.2.2.2; omega,⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2,return_aligned]
  · simpa using prepare.trans result.effect

theorem run_pivotDivideCall (state : State) (k : Nat) (num den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 351))
    (control : Control state k)
    (numeratorStored : StoresInt state (workSlot 278) num)
    (denominatorStored : StoresInt state (workSlot 273) den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (numBound : num.natAbs ≤ 2 ^ swapPivotNumeratorBits k) (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0 < den)
    (quotientBound : (num/den).natAbs ≤ 2 ^ gramDetBits k) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ swapPivotDivisionBudget k denBits + 4 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 355) ∧
      StoresInt finish (workSlot 256) (num/den) ∧
      WorkEffect state finish [256,280,281] := by
  have args := callEnd_arguments .pivotDivide state k control.index control.previous control.next
  have fields := callEnd_control .pivotDivide state pc
  have prepare := callEnd_effect .pivotDivide state
  have absBound : num.natAbs / den.natAbs ≤ 2 ^ gramDetBits k := by
    rw [Int.natAbs_ediv] at quotientBound
    exact (Nat.le_add_right _ _).trans quotientBound
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workDivWithQuotient (callEnd .pivotDivide state) 256 278 273 num den (swapPivotNumeratorBits k) denBits (gramDetBits k) fields.1
      (args.1 (by decide)) args.2.1 (args.2.2 (by decide) (by decide) (by decide))
      (prepare.frame _ (by decide) (by simp) numeratorStored)
      (prepare.frame _ (by decide) (by simp) denominatorStored)
      (prepare.frame _ (by decide) (by simp) oneStored)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      numBound denBound absBound (by unfold swapPivotNumeratorBits; omega) (by unfold gramDetBits at denBitsCap; omega) positive (control.after prepare.main).stack
  change steps ≤ swapPivotDivisionBudget k denBits at budget
  refine ⟨finish,4+steps,(run_callSetup .pivotDivide state pc).thenDo run,by omega,
    ?_,result.stored,?_⟩
  · rw [result.pc,fields.2,return_aligned]
    rfl
  · simpa using prepare.trans result.effect

end HermiteSVP.RiscvCandidate.MainLovasz
