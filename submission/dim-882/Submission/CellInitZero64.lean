import Submission.CellInitZeroRow64

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def zeroRowsPrefix (n count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun i => zeroRowPrefix i n)

theorem zeroRowsPrefix_succ (n count : Nat) :
    zeroRowsPrefix n (count+1)=zeroRowsPrefix n count++zeroRowPrefix count n := by
  simp only [zeroRowsPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem zeroRowsPrefix_plan (n : Nat) : zeroRowsPrefix n n=(Initializer64.zeroNu n).map CellPlan64.liftCall := by
  simp [zeroRowsPrefix,zeroRowPrefix,Initializer64.zeroNu,List.map_flatMap,List.map_map,flatMap_singletons,Function.comp_def]

theorem zeroRows_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 516)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (counter : s.getMem (slotAddress heap 6)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (zeroRowsPrefix n n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 551 ∧ Realizes t heap (CellPlan64.executeCalls (zeroRowsPrefix n n) values) ∧
      Persistent s t heap [6,5] ∧ steps≤n*(n*29+13)+4 ∧ cycles≤n*(n*30+13)+4 := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (zeroRowsPrefix n current) values) ∧ Persistent s t heap [6,5]
  have contract : ControlLoop64.ExistsBody CellImage64.image regions heap 516 547 6 2 n
      (n*29+6) (n*30+6) (BitVec.ofNat 21 128) (BitVec.ofNat 21 2097016) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 6 2 invariant.1,invariant.2.trans (header_persistent 6 2 t heap [6,5])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 6 2 _ invariant.1,invariant.2.trans (terminal_persistent 6 2 _ t heap [6,5])⟩
    · intro current t inside invariant input entryPC
      have currentSafe := allSafe_range_step (fun i => zeroRowPrefix i n) n values safe current inside
      obtain ⟨u,steps,cycles,execution,bodyPC,bodyValues,bodyFrame,stepBound,cycleBound⟩ :=
        zeroRow_at regions t heap n current small inside entryPC input.base input.boundValue input.indexValue
          _ invariant.1 space access currentSafe
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (bodyFrame.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,execution,bodyPC,
        ⟨nextBase,(bodyFrame.controls 6 (by decide) (by decide)).trans input.indexValue,
          (bodyFrame.controls 2 (by decide) (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · rw [zeroRowsPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 6 _ nextBase space (by decide) bodyValues
      · exact (invariant.2.trans (bodyFrame.weaken (by intro slot member;simp_all))).trans
          (tail_persistent 6 _ u heap nextBase space (by decide) [6,5] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [6,5]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 6 2 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.exists_at CellImage64.loop_zero_nu_rows loopPorts contract (by omega) n 0 (by omega)
      s ⟨base,counter,storedN⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,by omega,by omega⟩

theorem zeroNu_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤1024) (pc : s.pc=ControlLoop64.pcAt 514)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.zeroNu n).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 551 ∧ Realizes t heap (CellPlan64.executeCalls ((Initializer64.zeroNu n).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [6,5] ∧ steps≤n*(n*29+13)+6 ∧ cycles≤n*(n*30+13)+6 := by
  have cleared := CellControlAssign64.complete_at ⟨6,by decide⟩ (.literal 0#12) CellImage64.image regions
    514 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base values realizes space access
  have before : Persistent s _ heap [6,5] := cleared.persistent.weaken (by intro slot member;simp_all)
  have rowsSafe : AllSafe (zeroRowsPrefix n n) values := by rw [zeroRowsPrefix_plan];exact safe
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    zeroRows_at regions _ heap n small cleared.pc ((before.registers .x29 (Or.inl rfl)).trans base)
      ((before.controls 2 (by decide) (by decide)).trans storedN) cleared.assigned values cleared.realizes space access rowsSafe
  rw [zeroRowsPrefix_plan] at finalValues
  refine ⟨t,2+steps,2+cycles,cleared.execution.trans execution,finalPC,finalValues,before.trans frame,?_,?_⟩ <;> omega

end HermiteSVP.Lll.CellInitExecution64
