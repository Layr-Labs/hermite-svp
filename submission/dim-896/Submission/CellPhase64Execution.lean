import Submission.CellSizeColumns64
import Submission.CellStaging64Execution
import Submission.CellBody64Adapters
import Submission.CellSafeSequence64
import Submission.CellImage64Assignments
import Submission.CellLovasz64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
namespace HermiteSVP.Lll.CellPhase64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64

def budget (price : List CellMachineCall64.Call → Nat) (columnCap : Nat → Nat) (n k : Nat) : Nat :=
  2+n*(price CellController64Calls.stage+7)+4+2+
    weightedCost (fun u => 7+columnCap (k-u-1)) 0 k+
    2+n*(price CellController64Calls.commit+7)+4+price CellController64Calls.lovasz

theorem run_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1012) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 1024) (inside : k < n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (storedNext : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1))
    (storedPrevious : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (CellPhaseSafety64.phaseCalls values n k) values)
    (lovaszSafe : AllSafe (CellLovasz64.plan k) (CellReductionRow64.phase values n k))
    (Side : Heap → Nat → Prop) (stepCap cycleCap : Nat → Nat)
    (certified : ∀u,u<k → Side (CellDescending64.firstColumns (CellStaging64.stage values k n) n k u) (k-u-1))
    (column : CellSizeColumns64.Contract regions heap n Side stepCap cycleCap) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 2056 heap s t
        (CellLovasz64.state (CellReductionRow64.phase values n k) k) steps cycles ∧
      steps ≤ budget stepLimit stepCap n k ∧ cycles ≤ budget cycleLimit cycleCap n k := by
  let staged := CellStaging64.stage values k n
  let reduced := CellReductionRow64.columns staged n k
  let committed := CellStaging64.commit reduced k n
  have parts : AllSafe (CellStaging64.stageCalls k n) values ∧
      AllSafe (CellPhaseSafety64.columnsCalls staged n k) staged ∧
      AllSafe (CellStaging64.commitCalls k n) reduced := by
    simpa only [CellPhaseSafety64.phaseCalls,allSafe_append,and_assoc,CellPlan64.executeCalls_append,
      CellPhaseSafety64.columnsCalls_state,CellStaging64.stage,staged,reduced] using safe
  have assignA := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1012 heap (by decide) CellImage64.assign_stage_active_row s pc base values realizes space access
  let a := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) s
  have accA := CellBody64.Result.of_assign assignA (by decide)
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have inputA : Input a heap 7 2 0 n :=
    ⟨baseA,assignA.assigned,(accA.controls 2 (by decide)).trans storedN⟩
  obtain ⟨b,sb,cb,runB,pcB,inputB,realizesB,persistentB,sbBound,cbBound⟩ := CellStaging64Execution.stage_at
    regions heap n k values a accA.pc baseA small inside ((accA.controls 3 (by decide)).trans storedK)
    inputA accA.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellStaging64.stageStep k) values n l parts.1 hl)
  have accB := accA.trans (CellBody64.Result.of_persistent runB pcB realizesB persistentB (by decide))
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  have assignB := CellControlAssign64.complete_at ⟨4,by decide⟩ (.literal 0) CellImage64.image regions
    1078 heap (by decide) CellImage64.assign_size_columns b accB.pc baseB staged accB.realizes space access
  let c := CellControlAssign64.state ⟨4,by decide⟩ (.literal 0) b
  have accC := accB.trans (CellBody64.Result.of_assign assignB (by decide))
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base
  have inputC : Input c heap 4 3 0 k :=
    ⟨baseC,assignB.assigned,(accC.controls 3 (by decide)).trans storedK⟩
  obtain ⟨d,sd,cd,resultD,persistentD,inputD,sdBound,cdBound⟩ := CellSizeColumns64.run_at regions heap n k staged c
    small inside inputC ((accC.controls 2 (by decide)).trans storedN) accC.realizes space access accC.pc
    parts.2.1 Side stepCap cycleCap certified column
  have accD := accC.trans resultD
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base
  have assignD := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1688 heap (by decide) CellImage64.assign_commit_active_row d accD.pc baseD reduced accD.realizes space access
  let e := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) d
  have accE := accD.trans (CellBody64.Result.of_assign assignD (by decide))
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base
  have inputE : Input e heap 7 2 0 n :=
    ⟨baseE,assignD.assigned,(accE.controls 2 (by decide)).trans storedN⟩
  obtain ⟨f,sf,cf,runF,pcF,inputF,realizesF,persistentF,sfBound,cfBound⟩ := CellStaging64Execution.commit_at
    regions heap n k reduced e accE.pc baseE small inside ((accE.controls 3 (by decide)).trans storedK)
    inputE accE.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellStaging64.commitStep k) reduced n l parts.2.2 hl)
  have accF := accE.trans (CellBody64.Result.of_persistent runF pcF realizesF persistentF (by decide))
  have baseF := (accF.registers .x29 (Or.inl rfl)).trans base
  have concreteLovasz := CellController64Calls.lovasz_concrete f heap k baseF (by omega)
    ((accF.controls 3 (by decide)).trans storedK) ((accF.controls 10 (by decide)).trans storedNext)
    ((accF.controls 11 (by decide)).trans storedPrevious)
  have safeLovasz : AllSafe (physicalCalls CellController64Calls.lovasz f) committed := by
    rw [concreteLovasz]
    exact lovaszSafe
  obtain ⟨g,sg,cg,last,sgBound,cgBound⟩ := chain_at CellController64Calls.lovasz CellImage64.image regions
    1754 heap CellController64Calls.lovasz_sites f accF.pc baseF committed accF.realizes space access safeLovasz
  rw [concreteLovasz] at last
  have accG := accF.trans (CellBody64.Result.of_chain last)
  refine ⟨g,_,_,accG,?_,?_⟩
  · unfold budget
    change 2+sb+2+sd+2+sf+sg ≤ _
    omega
  · unfold budget
    change 2+cb+2+cd+2+cf+cg ≤ _
    omega

end HermiteSVP.Lll.CellPhase64Execution
