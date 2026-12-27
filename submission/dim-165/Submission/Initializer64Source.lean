import Submission.Initializer64Grid

namespace HermiteSVP.Lll.Initializer64
open Hex.GramSchmidt.Int
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

def StoresBasis {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) : Prop :=
  ∀i j : Fin n,heap (.basis i.val j.val)=(basis.row i)[j]

theorem gramSum_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) (i j : Fin n) :
    gramSum n i.val j.val heap=(basis.row i).dotProduct (basis.row j) := by
  have range : (List.finRange n).map Fin.val=List.range n := by apply List.ext_getElem <;> simp
  unfold gramSum Vector.dotProduct
  rw [← range,List.foldl_map]
  apply List.foldl_congr
  intro total k hk
  rw [stored i k,stored j k]

theorem gramPlan_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.gram n (executeCalls (gramPlan n) heap)=gramRows basis := by
  apply congrArg Array.ofFn
  funext i
  apply congrArg Array.ofFn
  funext j
  rw [gramPlan_value n i.val j.val i.isLt j.isLt]
  exact gramSum_source heap basis stored i j

theorem schurPlan_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (gram : grid Cell.gram n heap=gramRows basis) :
    grid Cell.nu n (executeCalls (schurPlan n) heap)=scaledCoeffRowsSchur basis := by
  rw [schurPlan_grid n,gram]
  simp [scaledCoeffRowsSchur,List.range_eq_range']

theorem gramSchur_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.nu n (executeCalls (gramPlan n++schurPlan n) heap)=scaledCoeffRowsSchur basis := by
  rw [executeCalls_append]
  exact schurPlan_source _ basis (gramPlan_source heap basis stored)

theorem determinantPlan_nu_entry (n i j : Nat) (heap : Heap) : executeCalls (determinantPlan n) heap (.nu i j)=heap (.nu i j) := by
  apply executeCalls_frame
  intro call member
  simp only [determinantPlan,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at member
  aesop (add simp [Call.target])

theorem determinantPlan_nu (n : Nat) (heap : Heap) : grid Cell.nu n (executeCalls (determinantPlan n) heap)=grid Cell.nu n heap :=
  grid_congr _ n _ _ (by intro i j _ _;exact determinantPlan_nu_entry n i j heap)

theorem determinantPlan_succ (n : Nat) : determinantPlan (n+1)=determinantPlan n++[.copy (.determinant (n+1)) (.nu n n)] := by
  simp [determinantPlan,List.range_succ,List.map_append,List.append_assoc]

theorem determinantPlan_value (n j : Nat) (index : j ≤ n) (heap : Heap) :
    executeCalls (determinantPlan n) heap (.determinant j)=if j=0 then 1 else heap (.nu (j-1) (j-1)) := by
  induction n generalizing j with
  | zero =>
    have zero : j=0 := by omega
    subst j;simp [determinantPlan,executeCalls,executeCall,Call.target,Call.result]
  | succ n ih =>
    rw [determinantPlan_succ,executeCalls_append]
    change executeCall (executeCalls (determinantPlan n) heap) (.copy (.determinant (n+1)) (.nu n n)) (.determinant j)=_
    by_cases last : j=n+1
    · subst j
      simp only [executeCall,Call.target,Call.result,Function.update_self,determinantPlan_nu_entry]
      simp
    · rw [executeCall_frame _ _ _ (by simpa [Call.target] using last)]
      exact ih j (by omega)

theorem plan_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    grid Cell.nu n (executeCalls (plan n) heap)=scaledCoeffRowsSchur basis := by
  unfold plan
  rw [executeCalls_append,determinantPlan_nu]
  exact gramSchur_source heap basis stored

theorem plan_determinant_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (stored : StoresBasis heap basis) (j : Nat) (index : j ≤ n) :
    executeCalls (plan n) heap (.determinant j)=if j=0 then 1 else getArrayEntry (scaledCoeffRowsSchur basis) (j-1) (j-1) := by
  unfold plan
  rw [executeCalls_append,determinantPlan_value n j index]
  by_cases zero : j=0
  · simp [zero]
  · simp only [zero,ite_false]
    rw [← gramSchur_source heap basis stored,grid_entry _ n (j-1) (j-1) _ (by omega) (by omega)]
end HermiteSVP.Lll.Initializer64
