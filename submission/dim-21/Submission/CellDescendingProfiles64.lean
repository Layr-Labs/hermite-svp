import Submission.CellDescending64
import Submission.CellPhaseProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellStaging64 CellReduction64 CellDescending64 LLLBounds

theorem remaining_profiles (values : Heap) (n k u : Nat) (inside : u ≤ k)
    (profile : Profiles (columnsAnnotations values n k) values) :
    Profiles (columnsAnnotations (firstColumns values n k u) n (k-u))
      (firstColumns values n k u) := by
  induction u with
  | zero => simpa only [firstColumns,Nat.sub_zero] using profile
  | succ u ih =>
    have before := ih (by omega)
    have count : k-u=(k-u-1)+1 := by omega
    rw [count,columnsAnnotations,profiles_append,columnAnnotations_state] at before
    have next : k-(u+1)=k-u-1 := by omega
    simpa only [firstColumns,next] using before.2

theorem current_profiles (values : Heap) (n k u : Nat) (inside : u < k)
    (profile : Profiles (columnsAnnotations values n k) values) :
    Profiles (columnAnnotations (firstColumns values n k u) n (k-u-1))
      (firstColumns values n k u) := by
  have before := remaining_profiles values n k u (by omega) profile
  have count : k-u=(k-u-1)+1 := by omega
  rw [count,columnsAnnotations,profiles_append] at before
  exact before.1

theorem native_staged_columns_profiles {n : Nat} (values : Heap) (nativeState : Core.State n n)
    (k : Fin n) (small : n ≤ 64)
    (view : Controller64.NativeView (project values) nativeState)
    (boundary : TargetBounds.Boundary nativeState)
    (reduced : Hex.prefixLLLReduced nativeState.b k.val (3/4)) :
    Profiles (columnsAnnotations (stage values k.val n) n k.val) (stage values k.val n) := by
  have phaseStart : TargetBounds.SizeBounds k (TargetBounds.stageLimit 0) nativeState := by
    simpa only [TargetBounds.stageLimit,pow_zero,one_mul] using boundary.phase_start small k (3/4) reduced
  exact native_columns_profiles (stage values k.val n) nativeState k k.val 0 small (Nat.le_refl _)
    (by have := k.isLt;omega) (stage_native values k.val nativeState view) phaseStart boundary.gram

theorem native_certified_side {n : Nat} (values : Heap) (nativeState : Core.State n n)
    (k : Fin n) (small : n ≤ 64)
    (view : Controller64.NativeView (project values) nativeState)
    (boundary : TargetBounds.Boundary nativeState)
    (reduced : Hex.prefixLLLReduced nativeState.b k.val (3/4)) :
    ∀u,u < k.val →
      Profiles (columnAnnotations (firstColumns (stage values k.val n) n k.val u) n (k.val-u-1))
        (firstColumns (stage values k.val n) n k.val u) := by
  intro u inside
  exact current_profiles _ n k.val u inside (native_staged_columns_profiles values nativeState k small view boundary reduced)

end HermiteSVP.Lll.CellProfileCost64
