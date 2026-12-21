import Submission.CellOuter64Loop
import Submission.CellLovaszSafety64
import Submission.CellSwapSafetyNative64
import Submission.TargetIterationBounds
import Submission.TargetHermite

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellOuter64
open CellHeap64 CellPlan64 CellStaging64 LLLBounds Hex.Internal

/-- The concrete loop's counters are the actual native LLL transition counts. -/
def NativeInvariant {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat) : Prop :=
  ∃nativeState : Core.State n n,CountedReachable basis passes swaps k nativeState ∧
    Controller64.NativeView (project values) nativeState ∧ CellLovasz64.Constants (values)

theorem native_initial {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap)
    (view : Controller64.NativeView (project values) (Core.initial basis))
    (three : CellLovasz64.Constants (values)) : NativeInvariant basis values 1 0 0 :=
  ⟨Core.initial basis,CountedReachable.initial,view,three⟩

theorem native_progress {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat)
    (invariant : NativeInvariant basis values k passes swaps) (positive : 1 ≤ k) (inside : k < n) (small : n ≤ 16) :
    NativeInvariant basis (nextHeap values n k) (nextIndex values n k) (passes+1) (swaps+swapBit values n k) := by
  obtain ⟨nativeState,counted,view,three⟩ := invariant
  let kFin : Fin n := ⟨k,inside⟩
  have kPositive : 0 < kFin.val := positive
  let reduced := CellReductionRow64.phase values n k
  have reducedView : Controller64.NativeView (project reduced) (nativeState.sizeReduce k) :=
    CellReductionRow64.phase_native values nativeState kFin small view
  have measuredView : Controller64.NativeView (project (measured values n k)) (nativeState.sizeReduce k) :=
    CellLovasz64.native_view reduced k _ reducedView
  have reducedThree : CellLovasz64.Constants (reduced) := CellPersistent64.phase_constants values n k three
  have measuredThree : CellLovasz64.Constants (measured values n k) := CellPersistent64.lovasz_constants reduced k reducedThree
  have classical := reducedView.lovasz_classical _ _ kFin kPositive
  have gate : negative (measured values n k) ↔ ¬LLLBounds.Lovasz (nativeState.sizeReduce k) kFin kPositive := by
    have iff := CellLovasz64.negative_iff_swap reduced k reducedThree
    rw [classical] at iff
    constructor
    · intro take;exact decide_eq_false_iff_not.mp (iff.mp take)
    · intro fails;exact iff.mpr (decide_eq_false_iff_not.mpr fails)
  by_cases take : negative (measured values n k)
  · simp only [nextHeap,nextIndex,swapBit,if_pos take]
    exact ⟨(nativeState.sizeReduce k).swapStep k,CountedReachable.swap kFin kPositive counted (gate.mp take),
      CellSwap64.native (measured values n k) (nativeState.sizeReduce k) kFin kPositive small measuredView,
      CellPersistent64.swap_constants (measured values n k) n k measuredThree⟩
  · simp only [nextHeap,nextIndex,swapBit,if_neg take,Nat.add_zero]
    have check : LLLBounds.Lovasz (nativeState.sizeReduce k) kFin kPositive := by
      by_contra fails;exact take (gate.mpr fails)
    exact ⟨nativeState.sizeReduce k,CountedReachable.advance kFin kPositive counted check,measuredView,measuredThree⟩

theorem native_counts {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat)
    (positive : 1 ≤ n) (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (invariant : NativeInvariant basis values k passes swaps) : swaps≤383846399 ∧ passes≤767693053 := by
  obtain ⟨nativeState,counted,_⟩ := invariant
  exact TargetIterationBounds.counts positive (by omega) (by omega) bounded independent counted

theorem native_counts_16 {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat)
    (positive : 1 ≤ n) (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (invariant : NativeInvariant basis values k passes swaps) : swaps≤1391039 ∧ passes≤2782093 := by
  obtain ⟨nativeState,counted,_⟩ := invariant
  exact TargetIterationBounds.counts_16 positive small (by omega) bounded independent counted

theorem native_index {n : Nat} (basis : Hex.Matrix Int n n) (values : Heap) (k passes swaps : Nat)
    (positive : 1 ≤ n) (invariant : NativeInvariant basis values k passes swaps) : k≤n := by
  obtain ⟨nativeState,counted,_⟩ := invariant
  exact counted.inside positive

theorem native_fullDet {n : Nat} {basis : Hex.Matrix Int n n} {nativeState : Core.State n n} {k passes swaps : Nat}
    (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k nativeState) :
    Hex.GramSchmidt.Int.gramDet nativeState.b n le_rfl=Hex.GramSchmidt.Int.gramDet basis n le_rfl := by
  induction counted with
  | initial => rfl
  | advance k positive before passes ih =>
    have boundary := TargetBounds.reachable_boundary (by omega) (by omega) bounded independent before.reachable
    exact (TargetHermite.phase_fullDet _ k.val boundary.valid).trans ih
  | swap k positive before fails ih =>
    have boundary := TargetBounds.reachable_boundary (by omega) (by omega) bounded independent before.reachable
    exact (TargetHermite.swap_fullDet _ k.val).trans ((TargetHermite.phase_fullDet _ k.val boundary.valid).trans ih)

theorem native_lattice {n : Nat} {basis : Hex.Matrix Int n n} {nativeState : Core.State n n} {k passes swaps : Nat}
    (counted : CountedReachable basis passes swaps k nativeState) (vector : _root_.Vector Int n) :
    Hex.Matrix.memLattice nativeState.b vector ↔ Hex.Matrix.memLattice basis vector := by
  induction counted with
  | initial => rfl
  | advance k positive before passes ih => exact (LLLState.sizeReduce_memLattice_iff _ k.val vector).trans ih
  | swap k positive before fails ih =>
    exact (LLLState.swapStep_memLattice_iff _ k.val vector).trans ((LLLState.sizeReduce_memLattice_iff _ k.val vector).trans ih)

theorem native_reduced {n : Nat} (basis : Hex.Matrix Int n n) (nativeState : Core.State n n) (passes swaps : Nat)
    (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps n nativeState) : Hex.isLLLReduced nativeState.b (99/100) (1/2) := by
  have reduced := TargetBounds.reachable_reduced (by omega) (by omega) bounded independent counted.reachable
  exact Hex.prefixLLLReduced_to_isLLLReduced nativeState.b (99/100) reduced

end HermiteSVP.Lll.CellOuter64
