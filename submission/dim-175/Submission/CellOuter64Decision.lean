import Submission.CellOuter64Assign
import Submission.CellBody64

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

def measured (values : Heap) (n k : Nat) : Heap := CellLovasz64.state (CellReductionRow64.phase values n k) k
abbrev negative (values : Heap) : Prop := values (CellReduction64.wide 3)<0
def decisionState (s : State) : State :=
  ControlGate64.state .equal .x2 .x0 (BitVec.ofNat 21 20) (CellTest64.state CellImage64.lovaszTest s)
def decisionSteps (values : Heap) : Nat := if negative values then 21 else 20
def decisionCycles (values : Heap) : Nat := if negative values then 22 else 21

theorem decision_test (s : State) (heap : Nat) (values : Heap) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) :
    ControlGate64.Condition.test .equal .x2 .x0 (CellTest64.state CellImage64.lovaszTest s)=decide (¬negative values) := by
  have flag := CellTest64.state_value CellImage64.lovaszTest s heap values base (by change 3<4;decide) realizes
  change (CellTest64.state CellImage64.lovaszTest s).getReg .x2=if negative values then 1 else 0 at flag
  unfold ControlGate64.Condition.test
  rw [flag]
  change ((if negative values then (1:Word) else 0)==(0:Word))=decide (¬negative values)
  by_cases take : negative values <;> simp [take]

theorem decision_at (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (pc : s.pc=pcAt 2056) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellBody64.Result CellImage64.image regions (if negative values then 2081 else 2077) heap s (decisionState s) values
      (decisionSteps values) (decisionCycles values) := by
  have front := CellTest64.run_at CellImage64.lovasz_test_code ports s pc base (by change 3<4;decide)
  have readyPC : (CellTest64.state CellImage64.lovaszTest s).pc=pcAt 2075 :=
    CellTest64.state_pc CellImage64.lovaszTest s 2056 pc
  have gate := ControlGate64.run_at (regions:=regions) CellImage64.gate_2075 _ readyPC
  have afterPC := ControlGate64.state_pc CellImage64.gate_2075 _ readyPC
  have test := decision_test s heap values base realizes
  have execution := front.trans gate
  unfold ControlGate64.cost at execution
  rw [test] at execution afterPC
  have memory : (decisionState s).mem=s.mem :=
    (ControlGate64.state_memory .equal .x2 .x0 (BitVec.ofNat 21 20) _).trans (CellTest64.state_memory CellImage64.lovaszTest s)
  apply CellBody64.of_memory (realizes:=realizes) (memory:=memory)
  · by_cases take : negative values <;>
      simpa only [decisionState,decisionSteps,decisionCycles,CellImage64.lovaszTest,CellIndex64.Index.block,
        CellIndex64.Scalar.block,List.length_singleton,take,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,Nat.reduceAdd] using execution
  · by_cases take : negative values <;>
      simpa only [decisionState,take,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,Nat.reduceAdd] using afterPC
  · intro r kept
    exact (ControlGate64.state_register .equal .x2 .x0 (BitVec.ofNat 21 20) _ r).trans
      (CellTest64.state_register CellImage64.lovaszTest s r (by rcases kept with rfl|rfl <;> decide))

end HermiteSVP.Lll.CellOuter64
