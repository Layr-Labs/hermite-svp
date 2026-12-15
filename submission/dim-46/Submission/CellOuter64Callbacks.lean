import Submission.CellOuter64Quality
import Submission.CellPhase64ProfiledExecutable
import Submission.CellPhase64ProfiledBudget
import Submission.CellSwap64ProfiledBudget

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellPlan64 CellStaging64 LLLBounds

theorem native_callbacks {n : Nat} (basis : Hex.Matrix Int n n)
    (regions : Option MemoryRegions) (heap : Nat) (small : n ≤ 64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (space : heap+scratchBytes ≤ 2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Callbacks regions heap n CellPhase64ProfiledBudget.cap CellSwap64ProfiledExecution.cap (NativeInvariant basis) := by
  constructor
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small small bounded independent counted.reachable
    have reduced := TargetBounds.reachable_reduced small small bounded independent counted.reachable
    have phaseSafe := CellPhaseSafety64.phase_safe_realized values nativeState kFin small view boundary reduced s heap realizes
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small kFin
    have phaseThree : CellReductionRow64.phase values n k CellLovasz64.constantThree=3 :=
      (CellPersistent64.phase_constant values n k).trans three
    have constant : CellSafety64.Digits (CellReductionRow64.phase values n k CellLovasz64.constantThree) 1 := by
      rw [phaseThree]
      norm_num [CellSafety64.Digits,TargetOperandBounds.Fits]
    have lovaszSafe := CellLovaszSafety64.native_safe (CellReductionRow64.phase values n k)
      (nativeState.sizeReduce k) kFin positive small phaseView phaseBoundary constant
    have profiles := CellProfileCost64.native_staged_columns_profiles values nativeState kFin small view boundary reduced
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellPhase64ProfiledExecutable.run_at regions heap n k values s pc live.base
      small inside live.index neighbors.next neighbors.previous live.size realizes space ports phaseSafe lovaszSafe profiles
    have caps := CellPhase64ProfiledBudget.budget_bounds n k small (by omega)
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps s invariant positive inside available live neighbors realizes pc negative
    obtain ⟨nativeState,counted,view,three⟩ := invariant
    let kFin : Fin n := ⟨k,inside⟩
    have boundary := TargetBounds.reachable_boundary small small bounded independent counted.reachable
    have phaseView := CellReductionRow64.phase_native values nativeState kFin small view
    have phaseBoundary := boundary.phase small kFin
    have phaseThree : CellReductionRow64.phase values n k CellLovasz64.constantThree=3 :=
      (CellPersistent64.phase_constant values n k).trans three
    have measuredView := CellLovasz64.native_view (CellReductionRow64.phase values n k) k (nativeState.sizeReduce k) phaseView
    have guard := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase values n k) k phaseThree).mp negative
    rw [phaseView.lovasz_classical _ _ kFin positive] at guard
    have failed := decide_eq_false_iff_not.mp guard
    have strict : 4*(D (nativeState.sizeReduce k) kFin.succ * D (nativeState.sizeReduce k) (Hex.GramSchmidt.prevRow kFin positive).castSucc+
        Nu (nativeState.sizeReduce k) kFin (Hex.GramSchmidt.prevRow kFin positive)^2)<3*(D (nativeState.sizeReduce k) kFin.castSucc)^2 :=
      lt_of_not_ge failed
    have safe := CellSwapSafety64.swap_safe (measured values n k) (nativeState.sizeReduce k) kFin positive small measuredView phaseBoundary strict
    have profiles := CellProfileCost64.native_swap_profiles (measured values n k) (nativeState.sizeReduce k) kFin positive small measuredView phaseBoundary strict
    obtain ⟨t,steps,cycles,result,stepsBound,cyclesBound⟩ := CellSwap64ProfiledExecution.run_at regions heap n k (measured values n k)
      s pc live.base small positive inside live.index neighbors.next neighbors.previous live.size realizes space ports safe profiles
    have caps := CellSwap64ProfiledExecution.budget_bounds n k small positive inside
    exact ⟨t,steps,cycles,result,stepsBound.trans caps.1,cyclesBound.trans caps.2⟩
  · intro values k pass swaps invariant positive inside available
    exact native_progress basis values k pass swaps invariant positive inside small

end HermiteSVP.Lll.CellOuter64
