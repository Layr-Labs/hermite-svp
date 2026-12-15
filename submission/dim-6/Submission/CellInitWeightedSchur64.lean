import Submission.CellInitWeightedRow64

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops CellInitExecution64

def schurPrice (n : Nat) := 2+ControlLoop64.weightedCost rowPrice 0 n

theorem schurRows_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤64) (pc : s.pc=ControlLoop64.pcAt 553)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (counter : s.getMem (slotAddress heap 6)=0#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (schurRowsPrefix n) values)
    (profile : CellProfileCost64.Profiles (rowsAnnotations n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 935 ∧ Realizes t heap (CellPlan64.executeCalls (schurRowsPrefix n) values) ∧
      Persistent s t heap [6,9,5,8] ∧
      steps ≤ ControlLoop64.weightedCost rowPrice 0 n ∧ cycles ≤ ControlLoop64.weightedCost rowPrice 0 n := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (schurRowsPrefix current) values) ∧ Persistent s t heap [6,9,5,8]
  have contract : ControlLoop64.WeightedBody CellImage64.image regions heap 553 931 6 2 n
      rowPrice rowPrice (BitVec.ofNat 21 1516) (BitVec.ofNat 21 2095628) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 6 2 invariant.1,invariant.2.trans (header_persistent 6 2 t heap [6,9,5,8])⟩
    · intro current t invariant
      exact ⟨terminal_realizes 6 2 _ invariant.1,invariant.2.trans (terminal_persistent 6 2 _ t heap [6,9,5,8])⟩
    · intro current t inside invariant input entryPC
      have currentProfile := CellProfileCost64.initializer_profiles_range_step (fun i => rowAnnotations i (i+1)) n values profile current inside
      change CellProfileCost64.Profiles (rowAnnotations current (current+1))
        (CellPlan64.executeCalls (CellProfileCost64.calls (rowsAnnotations current)) values) at currentProfile
      rw [rowsAnnotations_calls] at currentProfile
      have currentSafe := allSafe_range_step (fun i => schurRowPrefix i (i+1)) n values safe current inside
      obtain ⟨u,steps,cycles,execution,bodyPC,bodyValues,bodyFrame,stepBound,cycleBound⟩ :=
        schurRow_at regions t heap current (by omega) entryPC input.base input.indexValue
          _ invariant.1 space access currentSafe currentProfile
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (bodyFrame.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,execution,bodyPC,
        ⟨nextBase,(bodyFrame.controls 6 (by decide) (by decide)).trans input.indexValue,
          (bodyFrame.controls 2 (by decide) (by decide)).trans input.boundValue⟩,
        ⟨?_,?_⟩,stepBound,cycleBound⟩
      · rw [schurRowsPrefix_succ,CellPlan64.executeCalls_append]
        exact tail_realizes 6 _ nextBase space (by decide) bodyValues
      · exact (invariant.2.trans (bodyFrame.weaken (by intro slot member;simp_all))).trans
          (tail_persistent 6 _ u heap nextBase space (by decide) [6,9,5,8] (by simp))
  have initial : Invariant 0 s := ⟨realizes,Persistent.refl s heap [6,9,5,8]⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 6 2 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.weighted_at CellImage64.loop_schur_rows loopPorts contract (by omega) n 0 (by omega)
      s ⟨base,counter,storedN⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2,stepBound,cycleBound⟩

theorem schurBody_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤64) (pc : s.pc=ControlLoop64.pcAt 551)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (schurRowsPrefix n) values)
    (profile : CellProfileCost64.Profiles (rowsAnnotations n) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 935 ∧
      Realizes t heap (CellPlan64.executeCalls (schurRowsPrefix n) values) ∧
      Persistent s t heap [6,9,5,8] ∧ steps ≤ schurPrice n ∧ cycles ≤ schurPrice n := by
  have cleared := CellControlAssign64.complete_at ⟨6,by decide⟩ (.literal 0#12) CellImage64.image regions
    551 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base values realizes space access
  have before : Persistent s _ heap [6,9,5,8] := cleared.persistent.weaken (by intro slot member;simp_all)
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    schurRows_at regions _ heap n small cleared.pc ((before.registers .x29 (Or.inl rfl)).trans base)
      ((before.controls 2 (by decide) (by decide)).trans storedN) cleared.assigned values cleared.realizes space access safe profile
  exact ⟨t,2+steps,2+cycles,cleared.execution.trans execution,finalPC,finalValues,before.trans frame,
    Nat.add_le_add_left stepBound 2,Nat.add_le_add_left cycleBound 2⟩

end HermiteSVP.Lll.CellInitWeighted64
