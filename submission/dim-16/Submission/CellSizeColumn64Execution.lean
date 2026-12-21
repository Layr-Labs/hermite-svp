import Submission.CellSizeTaken64Execution
import Submission.CellImage64Gates

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSizeColumn64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution

abbrev negative (values : Heap) : Prop := values (CellReduction64.wide 2)<0
def decisionState (s : State) : State := ControlGate64.state .different .x2 .x0 (BitVec.ofNat 21 1844) (CellTest64.state CellImage64.sizeTest s)
def decisionSteps (values : Heap) : Nat := if negative values then 20 else 21
def decisionCycles (values : Heap) : Nat := if negative values then 21 else 22

theorem decision_test (s : State) (heap : Nat) (values : Heap) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) :
    ControlGate64.Condition.test .different .x2 .x0 (CellTest64.state CellImage64.sizeTest s)=decide (negative values) := by
  have flag := CellTest64.state_value CellImage64.sizeTest s heap values base (by change 2<4;decide) realizes
  change (CellTest64.state CellImage64.sizeTest s).getReg .x2=if negative values then 1 else 0 at flag
  unfold ControlGate64.Condition.test
  rw [flag]
  change (!((if negative values then (1:Word) else 0)==(0:Word)))=decide (negative values)
  by_cases take : negative values <;> simp [take]

theorem decision_at (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (pc : s.pc=pcAt 1203) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellBody64.Result CellImage64.image regions (if negative values then 1224 else 1684) heap s (decisionState s) values
      (decisionSteps values) (decisionCycles values) ∧ Persistent s (decisionState s) heap [7] := by
  have front := CellTest64.run_at CellImage64.size_test_code ports s pc base (by change 2<4;decide)
  have readyPC : (CellTest64.state CellImage64.sizeTest s).pc=pcAt 1222 := CellTest64.state_pc CellImage64.sizeTest s 1203 pc
  have gate := ControlGate64.run_at (regions:=regions) CellImage64.gate_1222 _ readyPC
  have afterPC := ControlGate64.state_pc CellImage64.gate_1222 _ readyPC
  have test := decision_test s heap values base realizes
  have execution := front.trans gate
  unfold ControlGate64.cost at execution
  rw [test] at execution afterPC
  have memory : (decisionState s).mem=s.mem :=
    (ControlGate64.state_memory .different .x2 .x0 (BitVec.ofNat 21 1844) _).trans (CellTest64.state_memory CellImage64.sizeTest s)
  have registers : ∀r,r=.x29 ∨ r=.x30 → (decisionState s).getReg r=s.getReg r := by
    intro r kept
    exact (ControlGate64.state_register .different .x2 .x0 (BitVec.ofNat 21 1844) _ r).trans
      (CellTest64.state_register CellImage64.sizeTest s r (by rcases kept with rfl|rfl <;> decide))
  refine ⟨?_,Persistent.of_memory memory registers heap [7]⟩
  apply CellBody64.of_memory (realizes:=realizes) (memory:=memory) (registers:=registers)
  · by_cases take : negative values <;>
      simpa only [decisionState,decisionSteps,decisionCycles,CellImage64.sizeTest,CellIndex64.Index.block,
        CellIndex64.Scalar.block,List.length_singleton,take,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,Nat.reduceAdd] using execution
  · by_cases take : negative values <;>
      simpa only [decisionState,take,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,Nat.reduceAdd] using afterPC

def budget (price : List CellMachineCall64.Call → Nat) (n j : Nat) : Nat :=
  price CellController64Calls.guard+22+CellSizeTaken64Execution.budget price n j

theorem run_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1091) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 256) (index : j<256)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedNext : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafeEff (CellReductionSafety64.selectedCalls values n j) values) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 1684 heap s t
      (CellReduction64.reducedColumn values n j) steps cycles ∧
      Persistent s t heap [7] ∧ steps ≤ budget effStepLimit n j ∧ cycles ≤ budget effCycleLimit n j := by
  let checked := CellPlan64.executeCalls (CellReduction64.guardPlan j) values
  have parts : AllSafeEff (CellReduction64.guardPlan j) values ∧
      AllSafeEff (if negative checked then CellReduction64.takenPlan n j else []) checked := by
    simpa only [CellReductionSafety64.selectedCalls,allSafeEff_append,checked] using safe
  have concreteGuard := CellController64Calls.guard_concrete s heap j base index storedJ storedNext
  have safeGuard : AllSafeEff (physicalCalls CellController64Calls.guard s) values := by
    rw [concreteGuard]
    exact parts.1
  obtain ⟨a,sa,ca,first,saBound,caBound⟩ := chain_at_eff CellController64Calls.guard CellImage64.image regions
    1091 heap CellController64Calls.guard_sites s pc base values realizes space access safeGuard
  rw [concreteGuard] at first
  have accA : CellBody64.Result CellImage64.image regions 1203 heap s a checked sa ca := CellBody64.Result.of_chain first
  have frameA := CellSizeTaken64Execution.chain_persistent first
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have checkedTest := decision_at regions a heap checked accA.pc baseA accA.realizes access
  have accB := accA.trans checkedTest.1
  have frameB := frameA.trans checkedTest.2
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  by_cases take : negative checked
  · have nextPC : (decisionState a).pc=pcAt 1224 := by simpa only [if_pos take] using accB.pc
    have takenSafe : AllSafeEff (CellReduction64.takenPlan n j) checked := by simpa only [if_pos take] using parts.2
    obtain ⟨b,sb,cb,last,frameLast,sbBound,cbBound⟩ := CellSizeTaken64Execution.run_at regions heap n j checked
      (decisionState a) nextPC baseB small index
      ((frameB.controls 5 (by decide) (by simp)).trans storedJ) ((frameB.controls 12 (by decide) (by simp)).trans storedNext)
      ((frameB.controls 2 (by decide) (by simp)).trans storedN) accB.realizes space access takenSafe
    have final := accB.trans last
    have resultHeap : CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked=CellReduction64.reducedColumn values n j := by
      change _=(if negative checked then CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked else checked)
      rw [if_pos take]
    rw [resultHeap] at final
    refine ⟨b,_,_,final,frameB.trans frameLast,?_,?_⟩
    · unfold budget
      simp only [decisionSteps,if_pos take]
      omega
    · unfold budget
      simp only [decisionCycles,if_pos take]
      omega
  · have resultHeap : checked=CellReduction64.reducedColumn values n j := by
      change _=(if negative checked then CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked else checked)
      rw [if_neg take]
    have finish : CellBody64.Result CellImage64.image regions 1684 heap s (decisionState a)
        (CellReduction64.reducedColumn values n j) (sa+decisionSteps checked) (ca+decisionCycles checked) := by
      have stopped := accB
      rw [if_neg take] at stopped
      refine ⟨stopped.execution,stopped.pc,?_,stopped.controls,stopped.registers⟩
      rw [← resultHeap]
      exact stopped.realizes
    refine ⟨decisionState a,_,_,finish,frameB,?_,?_⟩
    · unfold budget
      simp only [decisionSteps,if_neg take]
      omega
    · unfold budget
      simp only [decisionCycles,if_neg take]
      omega

end HermiteSVP.Lll.CellSizeColumn64Execution
