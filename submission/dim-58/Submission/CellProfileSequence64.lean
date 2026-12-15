import Submission.CellProfileChain64
import Submission.ControlLoop64Weighted

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 ControlLoop64

theorem calls_flatMap (items : List Nat) (annotations : Nat → Annotated) :
    calls (items.flatMap annotations)=items.flatMap (fun i => calls (annotations i)) := by
  simp only [calls,List.map_flatMap]

theorem profiles_range_step (annotations : Nat → Annotated) (values : Heap) (limit current : Nat)
    (profiled : Profiles ((List.range limit).flatMap annotations) values) (inside : current<limit) :
    Profiles (annotations current) (executeCalls ((List.range current).flatMap (fun i => calls (annotations i))) values) := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append,calls_flatMap] at profiled
    by_cases same : current=limit
    · subst current;exact profiled.2
    · exact ih profiled.1 (by omega)

theorem profiles_rangeFrom_step (annotations : Nat → Annotated) (values : Heap) (start count current : Nat)
    (profiled : Profiles ((List.range' start count).flatMap annotations) values)
    (lower : start≤current) (inside : current<start+count) :
    Profiles (annotations current) (executeCalls ((List.range' start (current-start)).flatMap (fun i => calls (annotations i))) values) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,profiles_append,calls_flatMap] at profiled
    by_cases same : current=start+count
    · have length : current-start=count := by omega
      rw [length,same]
      exact profiled.2
    · exact ih profiled.1 (by omega)

theorem weighted_profiles (annotations : Nat → Annotated) (setup start count : Nat) :
    weightedCost (fun i => setup+cost (annotations i)) start count=
      count*(setup+7)+cost ((List.range' start count).flatMap annotations)+4 := by
  induction count generalizing start with
  | zero => simp [weightedCost,cost]
  | succ count ih =>
    rw [weightedCost,List.range'_succ,List.flatMap_cons,cost_append,ih]
    ring

end HermiteSVP.Lll.CellProfileCost64
