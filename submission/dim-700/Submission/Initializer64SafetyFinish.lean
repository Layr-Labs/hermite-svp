import Submission.Initializer64SafetyBase

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 500000
namespace HermiteSVP.Lll.Initializer64Safety
open Initializer64
open CellSafety64 (Digits)

theorem zeroList_safe (cells : List Cell) (heap : Heap) : SafeCalls (cells.map Call.zero) heap := by
  induction cells generalizing heap with
  | nil => trivial
  | cons cell cells ih => exact ⟨True.intro,ih _⟩

theorem zeroNu_safe (n : Nat) (heap : Heap) : SafeCalls (zeroNu n) heap := by
  unfold zeroNu
  apply (safe_flatMap (List.range n) _ (fun _ => True) ?_ heap True.intro).1
  intro i _ current _
  refine ⟨?_,True.intro⟩
  simpa only [List.map_map,Function.comp_def] using
    zeroList_safe ((List.range n).map (fun j => Cell.nu i j)) current

theorem determinantCopies_safe (indices : List Nat) (heap : Heap)
    (diagonal : ∀i∈indices,Digits (heap (.nu i i)) 35137) :
    SafeCalls (indices.map (fun i => Call.copy (.determinant (i+1)) (.nu i i))) heap := by
  induction indices generalizing heap with
  | nil => trivial
  | cons i indices ih =>
    refine ⟨diagonal i (by simp),ih _ ?_⟩
    intro j member
    simpa [executeCall,Call.target] using diagonal j (by simp [member])

theorem determinantPlan_safe (n : Nat) (heap : Heap)
    (diagonal : ∀i<n,Digits (heap (.nu i i)) 35137) : SafeCalls (determinantPlan n) heap := by
  rw [determinantPlan,safe_append]
  refine ⟨⟨True.intro,True.intro⟩,?_⟩
  apply determinantCopies_safe
  intro i member
  simpa [executeCalls,executeCall,Call.target] using diagonal i (List.mem_range.mp member)

end HermiteSVP.Lll.Initializer64Safety
