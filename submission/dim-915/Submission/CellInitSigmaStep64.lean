import Submission.CellInitGramStep64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values

def sigmaStepCalls : List CellMachineCall64.Call :=
  [CellImage64.call_689,CellImage64.call_732,CellImage64.call_769,CellImage64.call_812]

theorem sigmaStep_sites : Sites CellImage64.image 650 sigmaStepCalls :=
  ⟨CellImage64.call_689_site,CellImage64.call_732_site,CellImage64.call_769_site,CellImage64.call_812_site,True.intro⟩
theorem sigmaStep_span : span sigmaStepCalls=163 := rfl

theorem sigmaStep_physical (s : State) (heap i j p : Nat) (row : i<1024) (col : j<1024)
    (index : p<1024) (positive : 0<p)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedP : s.getMem (slotAddress heap 8)=BitVec.ofNat 64 p) :
    physicalCalls sigmaStepCalls s=(Initializer64.sigmaStep i j p).map CellPlan64.liftCall := by
  have iv := control_zero ⟨6,by decide⟩ s heap i base storedI
  have jv := control_zero ⟨5,by decide⟩ s heap j base storedJ
  have pv := control_zero ⟨8,by decide⟩ s heap p base storedP
  have pm := control_minus_one ⟨8,by decide⟩ s heap p positive base storedP
  have diagonal : (Operand.mk .nu (.matrix (.control ⟨8,by decide⟩ (0 : BitVec 12))
      (.control ⟨8,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*p+p⟩ :=
    matrix_cell .nu _ _ s p p index index pv pv
  have left : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨8,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*i+p⟩ :=
    matrix_cell .nu _ _ s i p row index iv pv
  have right : (Operand.mk .nu (.matrix (.control ⟨5,by decide⟩ (0 : BitVec 12))
      (.control ⟨8,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*j+p⟩ :=
    matrix_cell .nu _ _ s j p col index jv pv
  have previous : (Operand.mk .nu (.matrix (.control ⟨8,by decide⟩ (-1 : BitVec 12))
      (.control ⟨8,by decide⟩ (-1 : BitVec 12)))).cell s=⟨.nu,1024*(p-1)+(p-1)⟩ :=
    matrix_cell .nu _ _ s (p-1) (p-1) (by omega) (by omega) pm pm
  simp only [physicalCalls,sigmaStepCalls,List.map_cons,List.map_nil,
    CellImage64.call_689,CellImage64.call_732,CellImage64.call_769,CellImage64.call_812,
    Call.concrete,Initializer64.sigmaStep,CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [diagonal,left,right,previous]
  rfl

theorem sigmaStep_at (regions : Option MemoryRegions) (s : State) (heap i j p : Nat)
    (row : i<1024) (col : j<1024) (index : p<1024) (positive : 0<p)
    (pc : s.pc=ControlLoop64.pcAt 650) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedP : s.getMem (slotAddress heap 8)=BitVec.ofNat 64 p)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.sigmaStep i j p).map CellPlan64.liftCall) values) :
    ∃t steps cycles,CellCallChain64.Result CellImage64.image regions 813 heap s t
      (CellPlan64.executeCalls ((Initializer64.sigmaStep i j p).map CellPlan64.liftCall) values) steps cycles ∧
      steps ≤ stepLimit sigmaStepCalls ∧ cycles ≤ cycleLimit sigmaStepCalls := by
  have physical := sigmaStep_physical s heap i j p row col index positive base storedI storedJ storedP
  have safe' : AllSafe (physicalCalls sigmaStepCalls s) values := by rw [physical];exact safe
  simpa only [sigmaStep_span,physical] using
    chain_at sigmaStepCalls CellImage64.image regions 650 heap sigmaStep_sites s pc base values realizes space ports safe'

end HermiteSVP.Lll.CellInitExecution64
