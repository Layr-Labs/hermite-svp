import Submission.CellInitWeightedTools64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops CellInitExecution64

theorem sigma_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<64) (col : j<64) (positive : 0<j) (pc : s.pc=ControlLoop64.pcAt 646)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (counter : s.getMem (slotAddress heap 8)=1#64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (sigmaPrefix i j (j-1)) values)
    (profile : CellProfileCost64.Profiles (sigmaAnnotations i j (j-1)) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 817 ∧ Realizes t heap (CellPlan64.executeCalls (sigmaPrefix i j (j-1)) values) ∧
      Persistent s t heap [8] ∧
      steps ≤ ControlLoop64.weightedCost sigmaPrice 1 (j-1) ∧ cycles ≤ ControlLoop64.weightedCost sigmaPrice 1 (j-1) := by
  let Invariant : Nat → State → Prop := fun current t =>
    Realizes t heap (CellPlan64.executeCalls (sigmaPrefix i j (current-1)) values) ∧
    Persistent s t heap [8] ∧ 0<current
  have contract : ControlLoop64.WeightedBody CellImage64.image regions heap 646 813 8 5 j
      sigmaPrice sigmaPrice
      (BitVec.ofNat 21 672) (BitVec.ofNat 21 2096472) Invariant := by
    constructor
    · intro current t invariant
      exact ⟨header_realizes 8 5 invariant.1,invariant.2.1.trans (header_persistent 8 5 t heap [8]),invariant.2.2⟩
    · intro current t invariant
      exact ⟨terminal_realizes 8 5 _ invariant.1,invariant.2.1.trans (terminal_persistent 8 5 _ t heap [8]),invariant.2.2⟩
    · intro current t inside invariant input entryPC
      have currentI : t.getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
        (invariant.2.1.controls 6 (by decide) (by decide)).trans storedI
      have indexPositive : 0<current := invariant.2.2
      have currentProfile := CellProfileCost64.initializer_profiles_range_step (fun p => sigmaAnnotation i j (p+1))
        (j-1) values profile (current-1) (by omega)
      rw [show current-1+1=current by omega] at currentProfile
      change CellProfileCost64.Profiles (sigmaAnnotation i j current)
        (CellPlan64.executeCalls (CellProfileCost64.calls (sigmaAnnotations i j (current-1))) values) at currentProfile
      rw [sigmaAnnotations_calls] at currentProfile
      have currentSafe := allSafe_range_step (fun p => (Initializer64.sigmaStep i j (p+1)).map CellPlan64.liftCall)
        (j-1) values safe (current-1) (by omega)
      rw [show current-1+1=current by omega] at currentSafe
      obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ :=
        sigmaStep_at regions t heap i j current row col (by omega) indexPositive entryPC input.base
          currentI input.boundValue input.indexValue _ invariant.1 space access currentSafe currentProfile
      have nextBase : u.getReg .x29=BitVec.ofNat 64 heap := (result.registers .x29 (Or.inl rfl)).trans input.base
      refine ⟨u,steps,cycles,result.execution,result.pc,
        ⟨nextBase,(result.controls 8 (by decide)).trans input.indexValue,(result.controls 5 (by decide)).trans input.boundValue⟩,
        ⟨?_,?_,by omega⟩,stepBound,cycleBound⟩
      · have advance := sigmaPrefix_succ i j (current-1)
        rw [show current-1+1=current by omega] at advance
        change Realizes _ heap (CellPlan64.executeCalls (sigmaPrefix i j (current+1-1)) values)
        rw [show current+1-1=current by omega,advance,CellPlan64.executeCalls_append]
        exact tail_realizes 8 _ nextBase space (by decide) result.realizes
      · exact (invariant.2.1.trans (result.persistent [8])).trans
          (tail_persistent 8 _ u heap nextBase space (by decide) [8] (by simp))
  have initial : Invariant 1 s := ⟨realizes,Persistent.refl s heap [8],by decide⟩
  have loopPorts := CellIo64.Loops.ports CellImage64.image regions heap 8 5 access space (by decide) (by decide) (by decide)
  obtain ⟨t,steps,cycles,execution,finalPC,_,invariant,stepBound,cycleBound⟩ :=
    ControlLoop64.weighted_at CellImage64.loop_schur_sigma loopPorts contract (by omega) (j-1) 1 (by omega)
      s ⟨base,counter,storedJ⟩ initial pc
  exact ⟨t,steps,cycles,execution,finalPC,invariant.1,invariant.2.1,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellInitWeighted64
