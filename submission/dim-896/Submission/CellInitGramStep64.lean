import Submission.CellCallChain64
import Submission.CellImage64Calls
import Submission.CellOperand64Values

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values

def gramStepCalls : List CellMachineCall64.Call :=
  [CellImage64.call_411,CellImage64.call_448,CellImage64.call_473]

theorem gramStep_sites : Sites CellImage64.image 369 gramStepCalls :=
  ⟨CellImage64.call_411_site,CellImage64.call_448_site,CellImage64.call_473_site,True.intro⟩
theorem gramStep_span : span gramStepCalls=105 := rfl
theorem gramStep_steps : stepLimit gramStepCalls=576722672 := rfl
theorem gramStep_cycles : cycleLimit gramStepCalls=576722680 := rfl

theorem gramStep_physical (s : State) (heap i j l : Nat) (row : i<1024) (col : j<1024) (index : l<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedL : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l) :
    physicalCalls gramStepCalls s=(Initializer64.gramStep i j l).map CellPlan64.liftCall := by
  have iv := control_zero ⟨6,by decide⟩ s heap i base storedI
  have jv := control_zero ⟨5,by decide⟩ s heap j base storedJ
  have lv := control_zero ⟨7,by decide⟩ s heap l base storedL
  have left := matrix_cell .basis _ _ s i l row index iv lv
  have right := matrix_cell .basis _ _ s j l col index jv lv
  have left' : (Operand.mk .basis (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨7,by decide⟩ (0 : BitVec 12)))).cell s=⟨.basis,1024*i+l⟩ := left
  have right' : (Operand.mk .basis (.matrix (.control ⟨5,by decide⟩ (0 : BitVec 12))
      (.control ⟨7,by decide⟩ (0 : BitVec 12)))).cell s=⟨.basis,1024*j+l⟩ := right
  simp only [physicalCalls,gramStepCalls,List.map_cons,List.map_nil,
    CellImage64.call_411,CellImage64.call_448,CellImage64.call_473,Call.concrete,
    Initializer64.gramStep,
    CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [left',right']
  rfl

theorem gramStep_at (regions : Option MemoryRegions) (s : State) (heap i j l : Nat)
    (row : i<1024) (col : j<1024) (index : l<1024) (pc : s.pc=ControlLoop64.pcAt 369)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedL : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.gramStep i j l).map CellPlan64.liftCall) values) :
    ∃t steps cycles,CellCallChain64.Result CellImage64.image regions 474 heap s t
      (CellPlan64.executeCalls ((Initializer64.gramStep i j l).map CellPlan64.liftCall) values) steps cycles ∧
      steps≤576722672 ∧ cycles≤576722680 := by
  have physical := gramStep_physical s heap i j l row col index base storedI storedJ storedL
  have safe' : AllSafe (physicalCalls gramStepCalls s) values := by rw [physical];exact safe
  simpa only [gramStep_span,gramStep_steps,gramStep_cycles,physical] using
    chain_at gramStepCalls CellImage64.image regions 369 heap gramStep_sites s pc base values realizes space ports safe'

end HermiteSVP.Lll.CellInitExecution64
