import Submission.CellInitGram64
import Submission.CellPlanLoop64

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops

theorem flatMap_singletons {α β : Type} (items : List α) (f : α → β) :
    items.flatMap (fun item => [f item])=items.map f := by
  induction items with
  | nil => rfl
  | cons item items ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

def zeroRowPrefix (i count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun j => [CellPlan64.liftCall (.zero (.nu i j))])

theorem zeroRowPrefix_succ (i count : Nat) :
    zeroRowPrefix i (count+1)=zeroRowPrefix i count++[CellPlan64.liftCall (.zero (.nu i count))] := by
  simp only [zeroRowPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem zeroNuCell_physical (s : State) (heap i j : Nat) (row : i<1024) (col : j<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j) :
    physicalCalls [CellImage64.call_542] s=[CellPlan64.liftCall (.zero (.nu i j))] := by
  have matrix : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨5,by decide⟩ (0 : BitVec 12)))).cell s=⟨.nu,1024*i+j⟩ :=
    matrix_cell .nu _ _ s i j row col (control_zero ⟨6,by decide⟩ s heap i base storedI)
      (control_zero ⟨5,by decide⟩ s heap j base storedJ)
  simp only [physicalCalls,List.map_cons,List.map_nil,CellImage64.call_542,Call.concrete,
    CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [matrix]

theorem zeroColumns_at (regions : Option MemoryRegions) (s : State) (heap n i : Nat)
    (small : n≤1024) (row : i<n) (pc : s.pc=ControlLoop64.pcAt 522)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (counter : s.getMem (slotAddress heap 5)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (zeroRowPrefix i n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 547 ∧ Realizes t heap (CellPlan64.executeCalls (zeroRowPrefix i n) values) ∧
      Persistent s t heap [5] ∧ steps≤n*29+4 ∧ cycles≤n*30+4 := by
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 5 2 access space (by decide) (by decide) (by decide)
  have body : ∀current t,current<n →
      CellPlanLoop64.Invariant s t heap 5 (fun k => CellPlan64.executeCalls (zeroRowPrefix i k) values) current →
      ControlLoop64.Input t heap 5 2 current n → t.pc=ControlLoop64.pcAt 526 →
      ∃u steps cycles,CellCallChain64.Result CellImage64.image regions 543 heap t u
        (CellPlan64.executeCalls (zeroRowPrefix i (current+1)) values) steps cycles ∧ steps≤22 ∧ cycles≤23 := by
    intro current t inside invariant input entryPC
    have currentI : t.getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
      (invariant.persistent.controls 6 (by decide) (by decide)).trans storedI
    have physical := zeroNuCell_physical t heap i current (by omega) (by omega) input.base currentI input.indexValue
    have currentSafe : AllSafe (physicalCalls [CellImage64.call_542] t)
        (CellPlan64.executeCalls (zeroRowPrefix i current) values) := by
      rw [physical]
      exact allSafe_range_step _ n values safe current inside
    obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ :=
      chain_at [CellImage64.call_542] CellImage64.image regions 526 heap
        ⟨CellImage64.call_542_site,True.intro⟩ t entryPC input.base _ invariant.realizes space access currentSafe
    rw [physical] at result
    refine ⟨u,steps,cycles,?_,stepBound,cycleBound⟩
    rw [zeroRowPrefix_succ,CellPlan64.executeCalls_append]
    exact result
  obtain ⟨t,steps,cycles,execution,finalPC,_,finalValues,frame,stepBound,cycleBound⟩ :=
    CellPlanLoop64.run_at CellImage64.loop_zero_nu_columns loopPorts space
      (fun k => CellPlan64.executeCalls (zeroRowPrefix i k) values) s 0 n (by omega)
      ⟨base,counter,storedN⟩ realizes (by omega) pc body
  exact ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩

theorem zeroRow_at (regions : Option MemoryRegions) (s : State) (heap n i : Nat)
    (small : n≤1024) (row : i<n) (pc : s.pc=ControlLoop64.pcAt 520)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (zeroRowPrefix i n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 547 ∧ Realizes t heap (CellPlan64.executeCalls (zeroRowPrefix i n) values) ∧
      Persistent s t heap [5] ∧ steps≤n*29+6 ∧ cycles≤n*30+6 := by
  have cleared := CellControlAssign64.complete_at ⟨5,by decide⟩ (.literal 0#12) CellImage64.image regions
    520 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base values realizes space access
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    zeroColumns_at regions _ heap n i small row cleared.pc
      ((cleared.persistent.registers .x29 (Or.inl rfl)).trans base)
      ((cleared.persistent.controls 2 (by decide) (by decide)).trans storedN)
      ((cleared.persistent.controls 6 (by decide) (by decide)).trans storedI) cleared.assigned
      values cleared.realizes space access safe
  refine ⟨t,2+steps,2+cycles,cleared.execution.trans execution,finalPC,finalValues,cleared.persistent.trans frame,?_,?_⟩ <;> omega

end HermiteSVP.Lll.CellInitExecution64
