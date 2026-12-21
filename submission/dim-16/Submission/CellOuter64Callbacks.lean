import Submission.CellOuter64Quality
import Submission.CapacityBudget

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellPlan64 CellStaging64 LLLBounds

theorem native_callbacks {n : Nat} (basis : Hex.Matrix Int n n)
    (regions : Option MemoryRegions) (heap : Nat) (small16 : n ≤ 16)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (space : heap+scratchBytes ≤ 2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Callbacks regions heap n CapacityBudget.phaseCap CapacityBudget.swapCap (NativeInvariant basis) := by
  have small : n ≤ 16 := by omega
  have small256 : n ≤ 256 := by omega
  constructor
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small256 small256 bounded independent counted.reachable
    have reduced := TargetBounds.reachable_reduced small256 small256 bounded independent counted.reachable
    have phaseSafe := CellPhaseSafety64.phase_safe_realized values nativeState kFin small16 view boundary reduced s heap realizes
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small256 kFin
    have phaseThree : CellLovasz64.Constants (CellReductionRow64.phase values n k) :=
      CellPersistent64.phase_constants values n k three
    have constant : CellSafety64.Digits (CellReductionRow64.phase values n k CellLovasz64.constantThree) 1 := by
      rw [phaseThree.1]
      norm_num [CellSafety64.Digits,TargetOperandBounds.Fits]
    have fifty : CellSafety64.Digits (CellReductionRow64.phase values n k CellLovasz64.constantFifty) 1 := by
      rw [phaseThree.2]
      norm_num [CellSafety64.Digits,TargetOperandBounds.Fits]
    have lovaszSafe := CellLovaszSafety64.native_safe (CellReductionRow64.phase values n k)
      (nativeState.sizeReduce k) kFin positive small16 phaseView phaseBoundary constant fifty
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellPhase64Executable.run_at regions heap n k values s pc live.base
      small inside live.index neighbors.next neighbors.previous live.size realizes space ports phaseSafe lovaszSafe
    have caps := CapacityBudget.phase_bounds n k small256 (by unfold CapacityBudget.cutoff;omega)
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc negative
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small256 small256 bounded independent counted.reachable
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small256 kFin
    have phaseThree : CellLovasz64.Constants (CellReductionRow64.phase values n k) :=
      CellPersistent64.phase_constants values n k three
    have measuredView := CellLovasz64.native_view (CellReductionRow64.phase values n k) k (nativeState.sizeReduce k) phaseView
    have guard := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase values n k) k phaseThree).mp negative
    rw [phaseView.lovasz_classical _ _ kFin positive] at guard
    have failed := decide_eq_false_iff_not.mp guard
    have strict : 100*(D (nativeState.sizeReduce k) kFin.succ * D (nativeState.sizeReduce k) (Hex.GramSchmidt.prevRow kFin positive).castSucc+
        Nu (nativeState.sizeReduce k) kFin (Hex.GramSchmidt.prevRow kFin positive)^2)<99*(D (nativeState.sizeReduce k) kFin.castSucc)^2 :=
      lt_of_not_ge failed
    have safe := CellSwapSafety64.swap_safe (measured values n k) (nativeState.sizeReduce k) kFin positive small16 measuredView phaseBoundary strict
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellSwap64Execution.run_at regions heap n k (measured values n k)
      s pc live.base small positive inside live.index neighbors.next neighbors.previous live.size realizes space ports safe
    have caps := CapacityBudget.swap_bounds n k small256 positive inside
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps invariant positive inside available
    exact native_progress basis values k pass swaps invariant positive inside small

theorem native_callbacks_16 {n : Nat} (basis : Hex.Matrix Int n n)
    (regions : Option MemoryRegions) (heap : Nat) (small16 : n ≤ 16)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (space : heap+scratchBytes ≤ 2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Callbacks regions heap n CapacityBudget.phaseCap16 CapacityBudget.swapCap16 (NativeInvariant basis) := by
  have small : n ≤ 16 := by omega
  have small256 : n ≤ 256 := by omega
  constructor
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small256 small256 bounded independent counted.reachable
    have reduced := TargetBounds.reachable_reduced small256 small256 bounded independent counted.reachable
    have phaseSafe := CellPhaseSafety64.phase_safe_realized values nativeState kFin small16 view boundary reduced s heap realizes
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small256 kFin
    have phaseThree : CellLovasz64.Constants (CellReductionRow64.phase values n k) :=
      CellPersistent64.phase_constants values n k three
    have constant : CellSafety64.Digits (CellReductionRow64.phase values n k CellLovasz64.constantThree) 1 := by
      rw [phaseThree.1]
      norm_num [CellSafety64.Digits,TargetOperandBounds.Fits]
    have fifty : CellSafety64.Digits (CellReductionRow64.phase values n k CellLovasz64.constantFifty) 1 := by
      rw [phaseThree.2]
      norm_num [CellSafety64.Digits,TargetOperandBounds.Fits]
    have lovaszSafe := CellLovaszSafety64.native_safe (CellReductionRow64.phase values n k)
      (nativeState.sizeReduce k) kFin positive small16 phaseView phaseBoundary constant fifty
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellPhase64Executable.run_at regions heap n k values s pc live.base
      small inside live.index neighbors.next neighbors.previous live.size realizes space ports phaseSafe lovaszSafe
    have caps := CapacityBudget.phase_bounds_16 n k small16 inside
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc negative
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small256 small256 bounded independent counted.reachable
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small256 kFin
    have phaseThree : CellLovasz64.Constants (CellReductionRow64.phase values n k) :=
      CellPersistent64.phase_constants values n k three
    have measuredView := CellLovasz64.native_view (CellReductionRow64.phase values n k) k (nativeState.sizeReduce k) phaseView
    have guard := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase values n k) k phaseThree).mp negative
    rw [phaseView.lovasz_classical _ _ kFin positive] at guard
    have failed := decide_eq_false_iff_not.mp guard
    have strict : 100*(D (nativeState.sizeReduce k) kFin.succ * D (nativeState.sizeReduce k) (Hex.GramSchmidt.prevRow kFin positive).castSucc+
        Nu (nativeState.sizeReduce k) kFin (Hex.GramSchmidt.prevRow kFin positive)^2)<99*(D (nativeState.sizeReduce k) kFin.castSucc)^2 :=
      lt_of_not_ge failed
    have safe := CellSwapSafety64.swap_safe (measured values n k) (nativeState.sizeReduce k) kFin positive small16 measuredView phaseBoundary strict
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellSwap64Execution.run_at regions heap n k (measured values n k)
      s pc live.base small positive inside live.index neighbors.next neighbors.previous live.size realizes space ports safe
    have caps := CapacityBudget.swap_bounds_16 n k small16 positive inside
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps invariant positive inside available
    exact native_progress basis values k pass swaps invariant positive inside small

end HermiteSVP.Lll.CellOuter64
