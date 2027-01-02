import Submission.CellInitSchurCell64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def schurRowPrefix (i count : Nat) : List CellPlan64.Call :=
  (List.range count).flatMap (fun j => (Initializer64.schurCell i j).map CellPlan64.liftCall)
def schurColumnStepLimit (i : Nat) : Nat := (i+1)*(schurCellStepLimit+7)+4
def schurColumnCycleLimit (i : Nat) : Nat := (i+1)*(schurCellCycleLimit+7)+4

theorem schurRowPrefix_succ (i count : Nat) :
    schurRowPrefix i (count+1)=schurRowPrefix i count++(Initializer64.schurCell i count).map CellPlan64.liftCall := by
  simp only [schurRowPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem schurColumns_at (regions : Option MemoryRegions) (s : State) (heap i : Nat)
    (row : i<1024) (pc : s.pc=ControlLoop64.pcAt 562)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedBound : s.getMem (slotAddress heap 9)=BitVec.ofNat 64 (i+1))
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (counter : s.getMem (slotAddress heap 5)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (schurRowPrefix i (i+1)) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 931 ∧ Realizes t heap (CellPlan64.executeCalls (schurRowPrefix i (i+1)) values) ∧
      Persistent s t heap [5,8] ∧ steps≤ schurColumnStepLimit i ∧ cycles≤ schurColumnCycleLimit i := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (schurRowPrefix i current) values) ∧ Persistent s t heap [5,8]
  have contract : ControlLoop64.ExistsBody CellImage64.image regions heap 562 927 5 9 (i+1)
      schurCellStepLimit schurCellCycleLimit (BitVec.ofNat 21 1464) (BitVec.ofNat 21 2095680) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 5 9 invariant.1,invariant.2.trans (header_persistent 5 9 t heap [5,8])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 5 9 _ invariant.1,invariant.2.trans (terminal_persistent 5 9 _ t heap [5,8])⟩
    · intro current t inside invariant input entryPC
      have currentI : t.getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
        (invariant.2.controls 6 (by decide) (by decide)).trans storedI
      have currentSafe := allSafe_range_step (fun j => (Initializer64.schurCell i j).map CellPlan64.liftCall)
        (i+1) values safe current inside
      obtain ⟨u,steps,cycles,execution,bodyPC,bodyValues,bodyFrame,stepBound,cycleBound⟩ :=
        schurCell_at regions t heap i current row (by omega) entryPC input.base
          currentI input.indexValue _ invariant.1 space access currentSafe
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (bodyFrame.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,execution,bodyPC,
        ⟨nextBase,(bodyFrame.controls 5 (by decide) (by decide)).trans input.indexValue,
          (bodyFrame.controls 9 (by decide) (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · rw [schurRowPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 5 _ nextBase space (by decide) bodyValues
      · exact (invariant.2.trans (bodyFrame.weaken (by intro slot member;simp_all))).trans
          (tail_persistent 5 _ u heap nextBase space (by decide) [5,8] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [5,8]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 5 9 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.exists_at CellImage64.loop_schur_columns loopPorts contract (by omega) (i+1) 0 (by omega)
      s ⟨base,counter,storedBound⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellInitExecution64
