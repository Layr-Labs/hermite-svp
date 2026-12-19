import Submission.CellInitSigma64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values

def schurFirstCalls : List CellMachineCall64.Call := [CellImage64.call_643]
def schurPostCalls : List CellMachineCall64.Call := [CellImage64.call_861,CellImage64.call_898,CellImage64.call_926]
def schurFirstPlan (i j : Nat) : List CellPlan64.Call :=
  [CellPlan64.liftCall (.mul (.wide 0) (.nu i 0) (.nu j 0))]
def schurPostPlan (i j : Nat) : List CellPlan64.Call :=
  [CellPlan64.liftCall (.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j)),
   CellPlan64.liftCall (.sub (.wide 2) (.wide 1) (.wide 0)),
   CellPlan64.liftCall (.copy (.nu i j) (.wide 2))]

theorem schurFirst_sites : Sites CellImage64.image 601 schurFirstCalls :=
  ⟨CellImage64.call_643_site,True.intro⟩
theorem schurPost_sites : Sites CellImage64.image 817 schurPostCalls :=
  ⟨CellImage64.call_861_site,CellImage64.call_898_site,CellImage64.call_926_site,True.intro⟩
theorem schurFirst_span : span schurFirstCalls=43 := rfl
theorem schurPost_span : span schurPostCalls=110 := rfl

theorem schurFirst_physical (s : State) (heap i j : Nat) (row : i<1024) (col : j<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j) :
    physicalCalls schurFirstCalls s=schurFirstPlan i j := by
  have left : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.literal (0 : BitVec 12)))).cell s=⟨.nu,1024*i+0⟩ :=
    matrix_cell .nu _ _ s i 0 row (by decide) (control_zero ⟨6,by decide⟩ s heap i base storedI) (literal 0 (by decide) s)
  have right : (Operand.mk .nu (.matrix (.control ⟨5,by decide⟩ (0 : BitVec 12))
      (.literal (0 : BitVec 12)))).cell s=⟨.nu,1024*j+0⟩ :=
    matrix_cell .nu _ _ s j 0 col (by decide) (control_zero ⟨5,by decide⟩ s heap j base storedJ) (literal 0 (by decide) s)
  simp only [physicalCalls,schurFirstCalls,List.map_cons,List.map_nil,CellImage64.call_643,Call.concrete,
    schurFirstPlan,CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [left,right]
  rfl

theorem schurPost_physical (s : State) (heap i j : Nat) (row : i<1024) (col : j<1024) (positive : 0<j)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j) :
    physicalCalls schurPostCalls s=schurPostPlan i j := by
  have iv := control_zero ⟨6,by decide⟩ s heap i base storedI
  have jv := control_zero ⟨5,by decide⟩ s heap j base storedJ
  have jm := control_minus_one ⟨5,by decide⟩ s heap j positive base storedJ
  have diagonal : (Operand.mk .nu (.matrix (.control ⟨5,by decide⟩ (-1 : BitVec 12))
      (.control ⟨5,by decide⟩ (-1 : BitVec 12)))).cell s=⟨.nu,1024*(j-1)+(j-1)⟩ :=
    matrix_cell .nu _ _ s (j-1) (j-1) (by omega) (by omega) jm jm
  have gram : (Operand.mk .gram (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨5,by decide⟩ (0 : BitVec 12)))).cell s=⟨.gram,1024*i+j⟩ :=
    matrix_cell .gram _ _ s i j row col iv jv
  have target : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨5,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*i+j⟩ :=
    matrix_cell .nu _ _ s i j row col iv jv
  simp only [physicalCalls,schurPostCalls,List.map_cons,List.map_nil,
    CellImage64.call_861,CellImage64.call_898,CellImage64.call_926,Call.concrete,
    schurPostPlan,CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [diagonal,gram,target]
  rfl

theorem schurCell_positive_plan (i j : Nat) (positive : 0<j) :
    (Initializer64.schurCell i j).map CellPlan64.liftCall=
      schurFirstPlan i j++sigmaPrefix i j (j-1)++schurPostPlan i j := by
  rw [sigmaPrefix_plan]
  simp [Initializer64.schurCell,show j≠0 by omega,schurFirstPlan,schurPostPlan,List.map_append]

theorem schurFirst_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<1024) (col : j<1024) (pc : s.pc=ControlLoop64.pcAt 601)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (schurFirstPlan i j) values) :
    ∃t steps cycles,CellCallChain64.Result CellImage64.image regions 644 heap s t
      (CellPlan64.executeCalls (schurFirstPlan i j) values) steps cycles ∧
      steps ≤ stepLimit schurFirstCalls ∧ cycles ≤ cycleLimit schurFirstCalls := by
  have physical := schurFirst_physical s heap i j row col base storedI storedJ
  have safe' : AllSafe (physicalCalls schurFirstCalls s) values := by rw [physical];exact safe
  simpa only [schurFirst_span,physical] using
    chain_at schurFirstCalls CellImage64.image regions 601 heap schurFirst_sites s pc base values realizes space ports safe'

theorem schurPost_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<1024) (col : j<1024) (positive : 0<j) (pc : s.pc=ControlLoop64.pcAt 817)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (schurPostPlan i j) values) :
    ∃t steps cycles,CellCallChain64.Result CellImage64.image regions 927 heap s t
      (CellPlan64.executeCalls (schurPostPlan i j) values) steps cycles ∧
      steps ≤ stepLimit schurPostCalls ∧ cycles ≤ cycleLimit schurPostCalls := by
  have physical := schurPost_physical s heap i j row col positive base storedI storedJ
  have safe' : AllSafe (physicalCalls schurPostCalls s) values := by rw [physical];exact safe
  simpa only [schurPost_span,physical] using
    chain_at schurPostCalls CellImage64.image regions 817 heap schurPost_sites s pc base values realizes space ports safe'

end HermiteSVP.Lll.CellInitExecution64
