import Submission.CellInitGramColumns64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def gramRowsPrefix (n count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun i => gramRowPrefix n i n)
def gramStepLimit (n : Nat) : Nat := 2+(n*(2+gramColumnStepLimit n+7)+4)
def gramCycleLimit (n : Nat) : Nat := 2+(n*(2+gramColumnCycleLimit n+7)+4)

theorem gramRowsPrefix_succ (n count : Nat) :
    gramRowsPrefix n (count+1)=gramRowsPrefix n count++gramRowPrefix n count n := by
  simp only [gramRowsPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem gramRowsPrefix_plan (n : Nat) : gramRowsPrefix n n=(Initializer64.gramPlan n).map CellPlan64.liftCall := by
  simp [gramRowsPrefix,gramRowPrefix,Initializer64.gramPlan,List.map_flatMap]

theorem gramRow_at (regions : Option MemoryRegions) (s : State) (heap n i : Nat)
    (small : n≤1024) (row : i<n) (pc : s.pc=ControlLoop64.pcAt 343)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (gramRowPrefix n i n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 510 ∧ Realizes t heap (CellPlan64.executeCalls (gramRowPrefix n i n) values) ∧
      Persistent s t heap [5,7] ∧ steps≤2+gramColumnStepLimit n ∧ cycles≤2+gramColumnCycleLimit n := by
  have cleared := CellControlAssign64.complete_at ⟨5,by decide⟩ (.literal 0#12) CellImage64.image regions
    343 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base values realizes space access
  have before : Persistent s _ heap [5,7] := cleared.persistent.weaken (by intro slot member;simp_all)
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    gramColumns_at regions _ heap n i small row cleared.pc
      ((before.registers .x29 (Or.inl rfl)).trans base)
      ((before.controls 2 (by decide) (by decide)).trans storedN)
      ((before.controls 6 (by decide) (by decide)).trans storedI) cleared.assigned
      values cleared.realizes space access safe
  exact ⟨t,2+steps,2+cycles,cleared.execution.trans execution,finalPC,finalValues,before.trans frame,
    Nat.add_le_add_left stepBound 2,Nat.add_le_add_left cycleBound 2⟩

theorem gramRows_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 339)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (counter : s.getMem (slotAddress heap 6)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (gramRowsPrefix n n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 514 ∧ Realizes t heap (CellPlan64.executeCalls (gramRowsPrefix n n) values) ∧
      Persistent s t heap [6,5,7] ∧
      steps≤n*(2+gramColumnStepLimit n+7)+4 ∧ cycles≤n*(2+gramColumnCycleLimit n+7)+4 := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (gramRowsPrefix n current) values) ∧ Persistent s t heap [6,5,7]
  have contract : ControlLoop64.ExistsBody CellImage64.image regions heap 339 510 6 2 n
      (2+gramColumnStepLimit n) (2+gramColumnCycleLimit n) (BitVec.ofNat 21 688) (BitVec.ofNat 21 2096456) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 6 2 invariant.1,invariant.2.trans (header_persistent 6 2 t heap [6,5,7])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 6 2 _ invariant.1,invariant.2.trans (terminal_persistent 6 2 _ t heap [6,5,7])⟩
    · intro current t inside invariant input entryPC
      have currentSafe := allSafe_range_step (fun i => gramRowPrefix n i n) n values safe current inside
      obtain ⟨u,steps,cycles,execution,bodyPC,bodyValues,bodyFrame,stepBound,cycleBound⟩ :=
        gramRow_at regions t heap n current small inside entryPC input.base input.boundValue input.indexValue
          _ invariant.1 space access currentSafe
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (bodyFrame.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,execution,bodyPC,
        ⟨nextBase,(bodyFrame.controls 6 (by decide) (by decide)).trans input.indexValue,
          (bodyFrame.controls 2 (by decide) (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · rw [gramRowsPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 6 _ nextBase space (by decide) bodyValues
      · exact (invariant.2.trans (bodyFrame.weaken (by intro slot member;simp_all))).trans
          (tail_persistent 6 _ u heap nextBase space (by decide) [6,5,7] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [6,5,7]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 6 2 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.exists_at CellImage64.loop_gram_rows loopPorts contract (by omega) n 0 (by omega)
      s ⟨base,counter,storedN⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,stepBound,cycleBound⟩

theorem gramPlan_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 337)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.gramPlan n).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 514 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.gramPlan n).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [6,5,7] ∧ steps≤gramStepLimit n ∧ cycles≤gramCycleLimit n := by
  have cleared := CellControlAssign64.complete_at ⟨6,by decide⟩ (.literal 0#12) CellImage64.image regions
    337 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base values realizes space access
  have before : Persistent s _ heap [6,5,7] := cleared.persistent.weaken (by intro slot member;simp_all)
  have rowsSafe : AllSafe (gramRowsPrefix n n) values := by rw [gramRowsPrefix_plan];exact safe
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    gramRows_at regions _ heap n small cleared.pc ((before.registers .x29 (Or.inl rfl)).trans base)
      ((before.controls 2 (by decide) (by decide)).trans storedN) cleared.assigned values cleared.realizes space access rowsSafe
  rw [gramRowsPrefix_plan] at finalValues
  exact ⟨t,2+steps,2+cycles,cleared.execution.trans execution,finalPC,finalValues,before.trans frame,
    Nat.add_le_add_left stepBound 2,Nat.add_le_add_left cycleBound 2⟩

end HermiteSVP.Lll.CellInitExecution64
