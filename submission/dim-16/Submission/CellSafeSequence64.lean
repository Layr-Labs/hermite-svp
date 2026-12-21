import Submission.CellInitializerSafety64

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellSafeSequence64
open CellHeap64 CellPlan64 CellInitializerSafety64

theorem range_step (plan : Nat → List Call) (values : Heap) (limit current : Nat)
    (safe : AllSafe ((List.range limit).flatMap plan) values) (inside : current < limit) :
    AllSafe (plan current) (executeCalls ((List.range current).flatMap plan) values) := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafe_append] at safe
    by_cases same : current=limit
    · subst current
      exact safe.2
    · exact ih safe.1 (by omega)

theorem rangeFrom_step (plan : Nat → List Call) (values : Heap) (start count current : Nat)
    (safe : AllSafe ((List.range' start count).flatMap plan) values)
    (lower : start ≤ current) (inside : current < start+count) :
    AllSafe (plan current) (executeCalls ((List.range' start (current-start)).flatMap plan) values) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,allSafe_append] at safe
    by_cases same : current=start+count
    · have length : current-start=count := by omega
      rw [length,same]
      exact safe.2
    · exact ih safe.1 (by omega)

theorem range_step_eff (plan : Nat → List Call) (values : Heap) (limit current : Nat)
    (safe : AllSafeEff ((List.range limit).flatMap plan) values) (inside : current < limit) :
    AllSafeEff (plan current) (executeCalls ((List.range current).flatMap plan) values) := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafeEff_append] at safe
    by_cases same : current=limit
    · subst current
      exact safe.2
    · exact ih safe.1 (by omega)

theorem rangeFrom_step_eff (plan : Nat → List Call) (values : Heap) (start count current : Nat)
    (safe : AllSafeEff ((List.range' start count).flatMap plan) values)
    (lower : start ≤ current) (inside : current < start+count) :
    AllSafeEff (plan current) (executeCalls ((List.range' start (current-start)).flatMap plan) values) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,allSafeEff_append] at safe
    by_cases same : current=start+count
    · have length : current-start=count := by omega
      rw [length,same]
      exact safe.2
    · exact ih safe.1 (by omega)

end HermiteSVP.Lll.CellSafeSequence64
