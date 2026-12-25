import Submission.CellInitGramStep64
import Submission.CellInitLoopTools64
import Submission.CellImage64Loops

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def gramPrefix (i j count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun l => (Initializer64.gramStep i j l).map CellPlan64.liftCall)

theorem gramPrefix_succ (i j count : Nat) :
    gramPrefix i j (count+1)=gramPrefix i j count++(Initializer64.gramStep i j count).map CellPlan64.liftCall := by
  simp only [gramPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem gramProducts_at (regions : Option MemoryRegions) (s : State) (heap n i j : Nat)
    (small : n≤1024) (row : i<n) (col : j<n) (pc : s.pc=ControlLoop64.pcAt 365)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (counter : s.getMem (slotAddress heap 7)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (gramPrefix i j n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 478 ∧ Realizes t heap (CellPlan64.executeCalls (gramPrefix i j n) values) ∧
      Persistent s t heap [7] ∧ steps≤n*576722679+4 ∧ cycles≤n*576722687+4 := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (gramPrefix i j current) values) ∧ Persistent s t heap [7]
  have contract : ControlLoop64.ExistsBody CellImage64.image regions heap 365 474 7 2 n 576722672 576722680
      (BitVec.ofNat 21 440) (BitVec.ofNat 21 2096704) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 7 2 invariant.1,invariant.2.trans (header_persistent 7 2 t heap [7])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 7 2 _ invariant.1,invariant.2.trans (terminal_persistent 7 2 _ t heap [7])⟩
    · intro current t inside invariant input entryPC
      have currentI : t.getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
        (invariant.2.controls 6 (by decide) (by decide)).trans storedI
      have currentJ : t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j :=
        (invariant.2.controls 5 (by decide) (by decide)).trans storedJ
      have currentSafe := allSafe_range_step (fun l => (Initializer64.gramStep i j l).map CellPlan64.liftCall)
        n values safe current inside
      obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ :=
        gramStep_at regions t heap i j current (by omega) (by omega) (by omega) entryPC input.base
          currentI currentJ input.indexValue _ invariant.1 space access currentSafe
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (result.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,result.execution,result.pc,
        ⟨nextBase,(result.controls 7 (by decide)).trans input.indexValue,(result.controls 2 (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · change Realizes _ heap (CellPlan64.executeCalls (gramPrefix i j (current+1)) values)
        rw [gramPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 7 _ nextBase space (by decide) result.realizes
      · exact (invariant.2.trans (result.persistent [7])).trans
          (tail_persistent 7 _ u heap nextBase space (by decide) [7] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [7]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 7 2 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.exists_at CellImage64.loop_gram_products loopPorts contract (by omega) n 0 (by omega)
      s ⟨base,counter,storedN⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellInitExecution64
