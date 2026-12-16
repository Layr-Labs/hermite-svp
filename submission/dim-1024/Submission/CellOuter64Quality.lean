import Submission.CellOuter64Native

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellHeap64 CellPlan64 CellStaging64 LLLBounds

theorem native_row_bound {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat)
    (small : n ≤ 1024) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (invariant : NativeInvariant basis values k passes swaps) (i j : Fin n) :
    |values (CellStaging64.basis i.val j.val)|<(2:Int)^283 := by
  obtain ⟨nativeState,counted,view,three⟩ := invariant
  have boundary := TargetBounds.reachable_boundary small small bounded independent counted.reachable
  have equal := view.basis i j
  change values (CellStaging64.basis i.val j.val)=B nativeState i j at equal
  rw [equal]
  exact boundary.coordinate i j

theorem native_quality {p n : Nat} (basis : Basis n) (values : Heap) (passes swaps : Nat)
    (positive : 0 < n) (dimension : n ≤ p) (precision : p ≤ 1024) (input : RiscvDimensionInput p basis)
    (invariant : NativeInvariant (LLLInputBasis.fromBasis basis) values n passes swaps) :
    HermiteShortVector 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 basis (fun i => values (CellStaging64.basis 0 i.val)) := by
  obtain ⟨nativeState,counted,view,three⟩ := invariant
  have small : n ≤ 1024 := by omega
  have bounded := TargetBounds.fromBasis_entries precision basis input
  have independent := LLLInputBasis.fromBasis_independent basis input.1
  have boundary := TargetBounds.reachable_boundary small small bounded independent counted.reachable
  have quality := TargetHermite.first_short 256 (by omega) basis nativeState.b positive boundary.independent
    (native_reduced _ _ passes swaps small bounded independent counted)
    (native_fullDet small bounded independent counted) (native_lattice counted)
  have row : (fun i : Fin n => values (CellStaging64.basis 0 i.val))=
      (fun i => (nativeState.b.row ⟨0,positive⟩)[i]) := by
    funext i
    exact view.basis ⟨0,positive⟩ i
  rw [row]
  exact quality

theorem LoopResult.native_finished {regions : Option MemoryRegions}
    {heap n k pass swaps fuel phaseCap swapCap : Nat} {basis : Hex.Matrix Int n n}
    {values : Heap} {s t : State} {steps cycles used switched : Nat}
    (result : LoopResult regions heap n k pass swaps fuel phaseCap swapCap (NativeInvariant basis)
      values s t steps cycles used switched)
    (positive : 1 ≤ n) (small : n ≤ 1024) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (remaining : pass+fuel=1741032446) :
    (CellController64.run values n k fuel).2=n ∧ t.pc=pcAt 2989 ∧
      pass+used ≤ 1741032445 ∧ swaps+switched ≤ 870515711 := by
  have counts := native_counts basis _ _ _ _ positive small bounded independent result.invariant
  have finished := result.finished remaining (by omega)
  have inside := native_index basis _ _ _ _ positive result.invariant
  exact ⟨by omega,result.output_pc remaining (by omega),counts.2,counts.1⟩

theorem LoopResult.native_quality {p n : Nat} (basis : Basis n)
    {regions : Option MemoryRegions} {heap k pass swaps fuel phaseCap swapCap : Nat}
    {values : Heap} {s t : State} {steps cycles used switched : Nat}
    (result : LoopResult regions heap n k pass swaps fuel phaseCap swapCap
      (NativeInvariant (LLLInputBasis.fromBasis basis)) values s t steps cycles used switched)
    (positive : 0 < n) (dimension : n ≤ p) (precision : p ≤ 1024) (input : RiscvDimensionInput p basis)
    (remaining : pass+fuel=1741032446) :
    HermiteShortVector 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 basis
      (fun i => (CellController64.run values n k fuel).1 (CellStaging64.basis 0 i.val)) := by
  have complete := result.native_finished positive (by omega) (TargetBounds.fromBasis_entries precision basis input)
    (LLLInputBasis.fromBasis_independent basis input.1) remaining
  have invariant := result.invariant
  rw [complete.1] at invariant
  exact CellOuter64.native_quality basis _ _ _ positive dimension precision input invariant

theorem LoopResult.native_budget {regions : Option MemoryRegions}
    {heap n k pass swaps fuel phaseCap swapCap : Nat} {basis : Hex.Matrix Int n n}
    {values : Heap} {s t : State} {steps cycles used switched : Nat}
    (result : LoopResult regions heap n k pass swaps fuel phaseCap swapCap (NativeInvariant basis)
      values s t steps cycles used switched)
    (positive : 1 ≤ n) (small : n ≤ 1024) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent) :
    steps ≤ 1741032445*(phaseCap+44)+870515711*swapCap+7 ∧
      cycles ≤ 1741032445*(phaseCap+44)+870515711*swapCap+7 := by
  have counts := native_counts basis _ _ _ _ positive small bounded independent result.invariant
  have phase := Nat.mul_le_mul_right (phaseCap+44) (show used ≤ 1741032445 by omega)
  have swap := Nat.mul_le_mul_right swapCap (show switched ≤ 870515711 by omega)
  have steps := result.step_bound
  have cycles := result.cycle_bound
  omega

end HermiteSVP.Lll.CellOuter64
