import Submission.CellInitZeroRow64

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops

def determinantPrefix (count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun i => [CellPlan64.liftCall (.copy (.determinant (i+1)) (.nu i i))])
def determinantStepLimit (n : Nat) := stepLimit [CellImage64.call_948]+2+n*(stepLimit [CellImage64.call_983]+7)+4
def determinantCycleLimit (n : Nat) := cycleLimit [CellImage64.call_948]+2+n*(cycleLimit [CellImage64.call_983]+7)+4

theorem determinantPrefix_succ (count : Nat) :
    determinantPrefix (count+1)=determinantPrefix count++[CellPlan64.liftCall (.copy (.determinant (count+1)) (.nu count count))] := by
  simp only [determinantPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem determinantPrefix_plan (n : Nat) : (Initializer64.determinantPlan n).map CellPlan64.liftCall=
    [CellPlan64.liftCall (.one (.determinant 0))]++determinantPrefix n := by
  simp [Initializer64.determinantPlan,determinantPrefix,List.map_map,flatMap_singletons,Function.comp_def]

theorem determinantCopy_physical (s : State) (heap i : Nat) (row : i<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i) :
    physicalCalls [CellImage64.call_983] s=[CellPlan64.liftCall (.copy (.determinant (i+1)) (.nu i i))] := by
  have iv := control_zero ⟨6,by decide⟩ s heap i base storedI
  have diagonal : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨6,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*i+i⟩ :=
    matrix_cell .nu _ _ s i i row row iv iv
  have target : (Operand.mk .determinant (.scalar (.control ⟨6,by decide⟩ (1 : BitVec 12)))).cell s=⟨.determinant,i+1⟩ :=
    scalar_cell .determinant _ s (i+1) (by omega) (control_one ⟨6,by decide⟩ s heap i base storedI)
  simp only [physicalCalls,List.map_cons,List.map_nil,CellImage64.call_983,Call.concrete,
    CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [target,diagonal]

theorem determinantCopies_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 951)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (counter : s.getMem (slotAddress heap 6)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (determinantPrefix n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 988 ∧ Realizes t heap (CellPlan64.executeCalls (determinantPrefix n) values) ∧
      Persistent s t heap [6] ∧
      steps≤n*(stepLimit [CellImage64.call_983]+7)+4 ∧ cycles≤n*(cycleLimit [CellImage64.call_983]+7)+4 := by
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 6 2 access space (by decide) (by decide) (by decide)
  have body : ∀current t,current<n →
      CellPlanLoop64.Invariant s t heap 6 (fun k => CellPlan64.executeCalls (determinantPrefix k) values) current →
      ControlLoop64.Input t heap 6 2 current n → t.pc=ControlLoop64.pcAt 955 →
      ∃u steps cycles,CellCallChain64.Result CellImage64.image regions 984 heap t u
        (CellPlan64.executeCalls (determinantPrefix (current+1)) values) steps cycles ∧
        steps ≤ stepLimit [CellImage64.call_983] ∧ cycles ≤ cycleLimit [CellImage64.call_983] := by
    intro current t inside invariant input entryPC
    have physical := determinantCopy_physical t heap current (by omega) input.base input.indexValue
    have currentSafe : AllSafe (physicalCalls [CellImage64.call_983] t)
        (CellPlan64.executeCalls (determinantPrefix current) values) := by
      rw [physical]
      exact allSafe_range_step _ n values safe current inside
    obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ :=
      chain_at [CellImage64.call_983] CellImage64.image regions 955 heap
        ⟨CellImage64.call_983_site,True.intro⟩ t entryPC input.base _ invariant.realizes space access currentSafe
    rw [physical] at result
    refine ⟨u,steps,cycles,?_,stepBound,cycleBound⟩
    rw [determinantPrefix_succ,CellPlan64.executeCalls_append]
    exact result
  obtain ⟨t,steps,cycles,execution,finalPC,_,finalValues,frame,stepBound,cycleBound⟩ :=
    CellPlanLoop64.run_at CellImage64.loop_copy_determinants loopPorts space
      (fun k => CellPlan64.executeCalls (determinantPrefix k) values) s 0 n (by omega)
      ⟨base,counter,storedN⟩ realizes (by omega) pc body
  exact ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩

theorem determinantPlan_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 935)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.determinantPlan n).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 988 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.determinantPlan n).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [6] ∧ steps ≤ determinantStepLimit n ∧ cycles ≤ determinantCycleLimit n := by
  rw [determinantPrefix_plan,allSafe_append] at safe
  have initialSafe : AllSafe (physicalCalls [CellImage64.call_948] s) values := safe.1
  obtain ⟨a,firstSteps,firstCycles,firstResult,firstStepBound,firstCycleBound⟩ :=
    chain_at [CellImage64.call_948] CellImage64.image regions 935 heap
      ⟨CellImage64.call_948_site,True.intro⟩ s pc base values realizes space access initialSafe
  have aBase := (firstResult.registers .x29 (Or.inl rfl)).trans base
  have initialized := CellControlAssign64.complete_at ⟨6,by decide⟩ (.literal 0#12) CellImage64.image regions
    949 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) a firstResult.pc aBase _ firstResult.realizes space access
  have before : Persistent s _ heap [6] := (firstResult.persistent [6]).trans initialized.persistent
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    determinantCopies_at regions _ heap n small initialized.pc
      ((before.registers .x29 (Or.inl rfl)).trans base)
      ((before.controls 2 (by decide) (by decide)).trans storedN) initialized.assigned
      _ initialized.realizes space access safe.2
  refine ⟨t,(firstSteps+2)+steps,(firstCycles+2)+cycles,
    (firstResult.execution.trans initialized.execution).trans execution,finalPC,?_,before.trans frame,?_,?_⟩
  · rw [determinantPrefix_plan,CellPlan64.executeCalls_append]
    exact finalValues
  · unfold determinantStepLimit
    omega
  · unfold determinantCycleLimit
    omega

end HermiteSVP.Lll.CellInitExecution64
