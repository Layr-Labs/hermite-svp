import Submission.InitializerPlan

namespace HermiteSVP.Lll.InitializerPlan

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gramSum (n i j : Nat) (heap : Heap) : Int :=
  (List.range n).foldl (fun sum k => sum+heap (.basis i k)*heap (.basis j k)) 0

theorem gramPlan_preserves_basis (n i j : Nat) (heap : Heap) :
    executeCalls (gramPlan n) heap (.basis i j)=heap (.basis i j) := by
  apply executeCalls_frame
  intro call member
  simp only [gramPlan,gramCell,List.mem_flatMap,List.mem_append,List.mem_cons,List.mem_singleton] at member
  aesop (add simp [Call.target])

/-- The active finite schedule computes precisely the source's integer dot-product fold. -/
theorem gramPlan_value (n i j : Nat) (small : n≤4) (hi : i<n) (hj : j<n) (heap : Heap) :
    executeCalls (gramPlan n) heap (.gram i j)=gramSum n i j heap := by
  interval_cases n <;> interval_cases i <;> interval_cases j <;>
    simp [List.range_succ,gramPlan,gramCell,gramSum,executeCalls,executeCall,Call.target,Call.result]

theorem gramPlan_frame (n : Nat) (heap : Heap) (cell : Cell)
    (kind : (∀ i j, cell≠.gram i j) ∧ cell≠.wide 0 ∧ cell≠.wide 1 ∧ cell≠.wide 2) :
    executeCalls (gramPlan n) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [gramPlan,gramCell,List.mem_flatMap,List.mem_append,List.mem_cons,List.mem_singleton] at member
  aesop (add simp [Call.target])

end HermiteSVP.Lll.InitializerPlan
