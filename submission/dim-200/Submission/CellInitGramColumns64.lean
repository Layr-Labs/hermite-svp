import Submission.CellInitGramCell64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def gramRowPrefix (n i count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun j => (Initializer64.gramCell n i j).map CellPlan64.liftCall)
def gramColumnStepLimit (n : Nat) : Nat := n*(n*576722679+108134460+7)+4
def gramColumnCycleLimit (n : Nat) : Nat := n*(n*576722687+108134463+7)+4

theorem gramRowPrefix_succ (n i count : Nat) :
    gramRowPrefix n i (count+1)=gramRowPrefix n i count++(Initializer64.gramCell n i count).map CellPlan64.liftCall := by
  simp only [gramRowPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem gramColumns_at (regions : Option MemoryRegions) (s : State) (heap n i : Nat)
    (small : n≤1024) (row : i<n) (pc : s.pc=ControlLoop64.pcAt 345)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (counter : s.getMem (slotAddress heap 5)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (gramRowPrefix n i n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 510 ∧ Realizes t heap (CellPlan64.executeCalls (gramRowPrefix n i n) values) ∧
      Persistent s t heap [5,7] ∧ steps≤gramColumnStepLimit n ∧ cycles≤gramColumnCycleLimit n := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (gramRowPrefix n i current) values) ∧ Persistent s t heap [5,7]
  have contract : ControlLoop64.ExistsBody CellImage64.image regions heap 345 506 5 2 n
      (n*576722679+108134460) (n*576722687+108134463) (BitVec.ofNat 21 648) (BitVec.ofNat 21 2096496) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 5 2 invariant.1,invariant.2.trans (header_persistent 5 2 t heap [5,7])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 5 2 _ invariant.1,invariant.2.trans (terminal_persistent 5 2 _ t heap [5,7])⟩
    · intro current t inside invariant input entryPC
      have currentI : t.getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
        (invariant.2.controls 6 (by decide) (by decide)).trans storedI
      have currentSafe := allSafe_range_step (fun j => (Initializer64.gramCell n i j).map CellPlan64.liftCall)
        n values safe current inside
      obtain ⟨u,steps,cycles,execution,bodyPC,bodyValues,bodyFrame,stepBound,cycleBound⟩ :=
        gramCell_at regions t heap n i current small row inside entryPC input.base input.boundValue
          currentI input.indexValue _ invariant.1 space access currentSafe
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (bodyFrame.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,execution,bodyPC,
        ⟨nextBase,(bodyFrame.controls 5 (by decide) (by decide)).trans input.indexValue,
          (bodyFrame.controls 2 (by decide) (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · rw [gramRowPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 5 _ nextBase space (by decide) bodyValues
      · exact (invariant.2.trans (bodyFrame.weaken (by intro slot member;simp_all))).trans
          (tail_persistent 5 _ u heap nextBase space (by decide) [5,7] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [5,7]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 5 2 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.exists_at CellImage64.loop_gram_columns loopPorts contract (by omega) n 0 (by omega)
      s ⟨base,counter,storedN⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellInitExecution64
