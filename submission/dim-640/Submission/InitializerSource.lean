import Submission.GramPlan
import Submission.SchurGrid

namespace HermiteSVP.Lll.InitializerPlan
open Hex.GramSchmidt.Int

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def StoresBasis {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) : Prop :=
  ∀ i j : Fin n, heap (.basis i.val j.val)=(basis.row i)[j]

theorem gramSum_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (stored : StoresBasis heap basis) (i j : Fin n) :
    gramSum n i.val j.val heap=(basis.row i).dotProduct (basis.row j) := by
  have range : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem <;> simp
  unfold gramSum Vector.dotProduct
  rw [← range,List.foldl_map]
  apply List.foldl_congr
  intro total k hk
  rw [stored i k,stored j k]

theorem gramPlan_source {n : Nat} (small : n ≤ 4) (heap : Heap)
    (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.gram n (executeCalls (gramPlan n) heap)=gramRows basis := by
  apply congrArg Array.ofFn
  funext i
  apply congrArg Array.ofFn
  funext j
  rw [gramPlan_value n i.val j.val small i.isLt j.isLt]
  exact gramSum_source heap basis stored i j

theorem schurPlan_source {n : Nat} (small : n ≤ 4) (heap : Heap)
    (basis : Hex.Matrix Int n n) (gram : grid Cell.gram n heap=gramRows basis) :
    grid Cell.nu n (executeCalls (schurPlan n) heap)=scaledCoeffRowsSchur basis := by
  rw [schurPlan_grid n small,gram]
  simp [scaledCoeffRowsSchur,List.range_eq_range']

/-- Both numerical stages use exactly the pinned native input and update order. -/
theorem gramSchur_source {n : Nat} (small : n ≤ 4) (heap : Heap)
    (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.nu n (executeCalls (gramPlan n++schurPlan n) heap)=
      scaledCoeffRowsSchur basis := by
  rw [executeCalls_append]
  exact schurPlan_source small _ basis (gramPlan_source small heap basis stored)

theorem determinantPlan_value (n j : Nat) (small : n ≤ 4) (index : j ≤ n) (heap : Heap) :
    executeCalls (determinantPlan n) heap (.determinant j)=
      if j=0 then 1 else heap (.nu (j-1) (j-1)) := by
  interval_cases n <;> interval_cases j <;>
    simp [determinantPlan,List.range_succ,executeCalls,executeCall,Call.target,Call.result]

theorem determinantPlan_nu (n : Nat) (heap : Heap) :
    grid Cell.nu n (executeCalls (determinantPlan n) heap)=grid Cell.nu n heap := by
  apply grid_congr
  intro i j hi hj
  apply executeCalls_frame
  intro call member
  simp only [determinantPlan,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at member
  aesop (add simp [Call.target])

theorem plan_source {n : Nat} (small : n ≤ 4) (heap : Heap)
    (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.nu n (executeCalls (plan n) heap)=scaledCoeffRowsSchur basis := by
  unfold plan
  rw [executeCalls_append,determinantPlan_nu]
  exact gramSchur_source small heap basis stored

end HermiteSVP.Lll.InitializerPlan
