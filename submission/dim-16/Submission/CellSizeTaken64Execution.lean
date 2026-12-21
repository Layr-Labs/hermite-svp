import Submission.CellCoordinate64Execution
import Submission.CellBody64Adapters
import Submission.CellSafeSequence64
import Submission.CellImage64Assignments
import Submission.CellReductionSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSizeTaken64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution

theorem chain_persistent {whole : Image} {regions : Option MemoryRegions} {exit heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (result : CellCallChain64.Result whole regions exit heap s t values steps cycles) : Persistent s t heap [7] :=
  ⟨result.registers,ControlsExcept.of_all result.controls [7]⟩

def budget (price : List CellMachineCall64.Call → Nat) (n j : Nat) : Nat :=
  price CellController64Calls.quotient+2+n*(price CellController64Calls.basisStep+7)+4+
  2+j*(price CellController64Calls.nuStep+7)+4+price CellController64Calls.pivot

theorem run_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1224) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 16) (index : j < 16)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedNext : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafeEff (CellReduction64.takenPlan n j) values) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 1684 heap s t
      (CellPlan64.executeCalls (CellReduction64.takenPlan n j) values) steps cycles ∧
      Persistent s t heap [7] ∧ steps ≤ budget effStepLimit n j ∧ cycles ≤ budget effCycleLimit n j := by
  let prepared := CellPlan64.executeCalls (CellReduction64.quotientPlan j) values
  let basisChanged := CellPlan64.executeCalls (CellReduction64.basisPlan n j) prepared
  let prefixChanged := CellPlan64.executeCalls (CellReduction64.nuPlan j) basisChanged
  have parts : AllSafeEff (CellReduction64.quotientPlan j) values ∧
      AllSafeEff (CellReduction64.basisPlan n j) prepared ∧
      AllSafeEff (CellReduction64.nuPlan j) basisChanged ∧ AllSafeEff (CellReduction64.pivotStep j) prefixChanged := by
    simpa only [CellReduction64.takenPlan,CellReduction64.updatePlan,allSafeEff_append,CellPlan64.executeCalls_append,and_assoc,
      prepared,basisChanged,prefixChanged] using safe
  have concreteQuotient := CellController64Calls.quotient_concrete s heap j base index storedNext
  have safeQuotient : AllSafeEff (physicalCalls CellController64Calls.quotient s) values := by
    rw [concreteQuotient]
    exact parts.1
  obtain ⟨a,sa,ca,first,saBound,caBound⟩ := chain_at_eff CellController64Calls.quotient CellImage64.image regions
    1224 heap CellController64Calls.quotient_sites s pc base values realizes space access safeQuotient
  rw [concreteQuotient] at first
  have accA : CellBody64.Result CellImage64.image regions 1361 heap s a prepared sa ca := CellBody64.Result.of_chain first
  have frameA := chain_persistent first
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have assignA := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1361 heap (by decide) CellImage64.assign_size_basis_coordinates a accA.pc baseA prepared accA.realizes space access
  let b := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) a
  have accB := accA.trans (CellBody64.Result.of_assign assignA (by decide))
  have frameB := frameA.trans assignA.persistent
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  have inputB : Input b heap 7 2 0 n :=
    ⟨baseB,assignA.assigned,(frameB.controls 2 (by decide) (by simp)).trans storedN⟩
  obtain ⟨c,sc,cc,runC,pcC,inputC,realizesC,persistentC,scBound,ccBound⟩ := CellCoordinate64Execution.basisStep_at
    regions heap n j prepared b accB.pc small index
    ((frameB.controls 5 (by decide) (by simp)).trans storedJ) inputB accB.realizes space access
    (fun l hl => CellSafeSequence64.range_step_eff (CellReduction64.basisStep j) prepared n l parts.2.1 hl)
  have accC := accB.trans (CellBody64.Result.of_persistent runC pcC realizesC persistentC (by decide))
  have frameC := frameB.trans persistentC
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base
  have assignC := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1473 heap (by decide) CellImage64.assign_size_nu_prefix c accC.pc baseC basisChanged accC.realizes space access
  let d := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) c
  have accD := accC.trans (CellBody64.Result.of_assign assignC (by decide))
  have frameD := frameC.trans assignC.persistent
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base
  have inputD : Input d heap 7 5 0 j :=
    ⟨baseD,assignC.assigned,(frameD.controls 5 (by decide) (by simp)).trans storedJ⟩
  obtain ⟨e,se,ce,runE,pcE,inputE,realizesE,persistentE,seBound,ceBound⟩ := CellCoordinate64Execution.nuStep_at
    regions heap j basisChanged d accD.pc index ((frameD.controls 5 (by decide) (by simp)).trans storedJ)
    inputD accD.realizes space access
    (fun l hl => CellSafeSequence64.range_step_eff (CellReduction64.nuStep j) basisChanged j l parts.2.2.1 hl)
  have accE := accD.trans (CellBody64.Result.of_persistent runE pcE realizesE persistentE (by decide))
  have frameE := frameD.trans persistentE
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base
  have concretePivot := CellController64Calls.pivot_concrete e heap j baseE index
    ((frameE.controls 5 (by decide) (by simp)).trans storedJ) ((frameE.controls 12 (by decide) (by simp)).trans storedNext)
  have safePivot : AllSafeEff (physicalCalls CellController64Calls.pivot e) prefixChanged := by
    rw [concretePivot]
    exact parts.2.2.2
  obtain ⟨f,sf,cf,last,sfBound,cfBound⟩ := chain_at_eff CellController64Calls.pivot CellImage64.image regions
    1585 heap CellController64Calls.pivot_sites e accE.pc baseE prefixChanged accE.realizes space access safePivot
  rw [concretePivot] at last
  have accF := accE.trans (CellBody64.Result.of_chain last)
  have frameF := frameE.trans (chain_persistent last)
  have finalHeap : CellPlan64.executeCalls (CellController64Calls.pivotPlan j) prefixChanged=
      CellPlan64.executeCalls (CellReduction64.takenPlan n j) values := by
    simp only [CellReduction64.takenPlan,CellReduction64.updatePlan,CellPlan64.executeCalls_append]
    rfl
  rw [finalHeap] at accF
  refine ⟨f,_,_,accF,frameF,?_,?_⟩
  · unfold budget
    change sa+2+sc+2+se+sf ≤ _
    omega
  · unfold budget
    change ca+2+cc+2+ce+cf ≤ _
    omega

end HermiteSVP.Lll.CellSizeTaken64Execution
