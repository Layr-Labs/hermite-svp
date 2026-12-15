import Submission.Initializer64ProfilesPlan

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64 (Cell Heap Call executeCall executeCalls)
open CellSafety64 (Digits)

theorem zeroList_profile (cells : List Cell) (heap : Heap) : Profiles (cells.map (fun cell => (Call.zero cell,⟨0,0,0⟩))) heap := by
  induction cells generalizing heap with
  | nil => trivial
  | cons cell cells ih => exact ⟨True.intro,ih _⟩

theorem zeroNu_profile (n : Nat) (heap : Heap) : Profiles (zeroNu n) heap := by
  unfold zeroNu
  apply (profiles_flatMap (List.range n) _ (fun _ => True) ?_ heap True.intro).1
  intro i _ current _
  refine ⟨?_,True.intro⟩
  simpa only [List.map_map,Function.comp_def] using
    zeroList_profile ((List.range n).map (fun j => Cell.nu i j)) current

theorem determinantCopies_profile (indices : List Nat) (heap : Heap)
    (diagonal : ∀i∈indices,Digits (heap (.nu i i)) (TargetBudget.determinantDigits (i+1))) :
    Profiles (indices.map (fun i => (Call.copy (.determinant (i+1)) (.nu i i),⟨TargetBudget.determinantDigits (i+1),0,0⟩))) heap := by
  induction indices generalizing heap with
  | nil => trivial
  | cons i indices ih =>
    refine ⟨diagonal i (by simp),ih _ ?_⟩
    intro j member
    simpa [executeCall,Call.target] using diagonal j (by simp [member])

theorem determinantPlan_profile (n : Nat) (heap : Heap)
    (diagonal : ∀i<n,Digits (heap (.nu i i)) (TargetBudget.determinantDigits (i+1))) : Profiles (determinantPlan n) heap := by
  rw [determinantPlan,profiles_append]
  refine ⟨⟨True.intro,True.intro⟩,?_⟩
  apply determinantCopies_profile
  intro i member
  simpa [calls,executeCalls,executeCall,Call.target] using diagonal i (List.mem_range.mp member)

end HermiteSVP.Lll.Initializer64Profiles
