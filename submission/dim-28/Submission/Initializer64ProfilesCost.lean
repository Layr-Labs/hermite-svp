import Submission.Initializer64ProfilesPlan
import Submission.Initializer64Budget

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace HermiteSVP.Lll.Initializer64Profiles
open TargetBudget (determinantDigits sigmaDigits divisionCore)

def coreCost (items : Annotated) : Nat := CellProfileCost64.coreCost (lift items)
theorem coreCost_append (left right : Annotated) : coreCost (left++right)=coreCost left+coreCost right := by
  simp only [coreCost,lift,List.map_append,CellProfileCost64.coreCost_append]
theorem coreCost_flatMap {α : Type} (items : List α) (body : α → Annotated) :
    coreCost (items.flatMap body)=(items.map (fun item => coreCost (body item))).sum := by
  induction items with
  | nil => rfl
  | cons item items ih => simp only [List.flatMap_cons,coreCost_append,ih,List.map_cons,List.sum_cons]
theorem coreCost_range (body : Nat → Annotated) (count : Nat) :
    coreCost ((List.range count).flatMap body)=∑i∈Finset.range count,coreCost (body i) := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.range_succ,List.flatMap_append,coreCost_append,Finset.sum_range_succ,ih]
theorem coreCost_range' (body : Nat → Annotated) (start count : Nat) :
    coreCost ((List.range' start count).flatMap body)=∑i∈Finset.range count,coreCost (body (start+i)) := by
  rw [List.range'_eq_map_range,List.flatMap_map,coreCost_range]

theorem gramStep_core (i j k : Nat) : coreCost (gramStep i j k)=14 := rfl
theorem gramCell_core (n i j : Nat) : coreCost (gramCell n i j)=14*n := by
  simp only [gramCell,coreCost_append,coreCost_range,gramStep_core]
  change 0+(∑x∈Finset.range n,14)+0=14*n
  simp [Nat.mul_comm]
theorem gramPlan_core (n : Nat) : coreCost (gramPlan n)=14*n^3 := by
  simp only [gramPlan,coreCost_range,gramCell_core]
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  ring

def sigmaCore (p : Nat) : Nat :=
  14*(determinantDigits (p+1)*sigmaDigits (p-1)+determinantDigits (p+1)^2)+
    divisionCore (sigmaDigits p+1) (determinantDigits p)
def cellCore (j : Nat) : Nat := if j=0 then 0 else
  14*determinantDigits 1^2+(∑p∈Finset.range (j-1),sigmaCore (p+1))+14*determinantDigits j*3
def totalCore (n : Nat) := 14*n^3+∑i∈Finset.range n,∑j∈Finset.range (i+1),cellCore j

theorem sigmaStep_core (i j p : Nat) : coreCost (sigmaStep i j p)=sigmaCore p := by
  simp [coreCost,lift,sigmaStep,CellProfileCost64.coreCost,CellProfileCost64.core,CellPlan64.liftCall,sigmaCore]
  ring
theorem schurCell_core (i j : Nat) : coreCost (schurCell i j)=cellCore j := by
  by_cases zero : j=0
  · simp [schurCell,cellCore,zero,coreCost,lift,CellProfileCost64.coreCost,CellProfileCost64.core,CellPlan64.liftCall]
  · rw [schurCell,if_neg zero,coreCost_append,coreCost_append,coreCost_range']
    simp only [sigmaStep_core]
    change 14*(determinantDigits 1*determinantDigits 1)+
      (∑p∈Finset.range (j-1),sigmaCore (1+p))+14*(determinantDigits j*3)=cellCore j
    simp only [cellCore,if_neg zero,Nat.add_comm 1]
    ring
theorem zeroNu_core (n : Nat) : coreCost (zeroNu n)=0 := by
  simp only [zeroNu,coreCost_range]
  simp [coreCost,lift,CellProfileCost64.coreCost,CellProfileCost64.core,CellPlan64.liftCall,List.map_map,Function.comp_def]
theorem determinantPlan_core (n : Nat) : coreCost (determinantPlan n)=0 := by
  simp [determinantPlan,coreCost,lift,CellProfileCost64.coreCost,CellProfileCost64.core,CellPlan64.liftCall,List.map_map,Function.comp_def]
theorem plan_core (n : Nat) : coreCost (plan n)=totalCore n := by
  simp only [plan,coreCost_append,gramPlan_core,schurPlan,zeroNu_core,coreCost_range,schurCell_core,determinantPlan_core]
  simp only [totalCore,Nat.zero_add,Nat.add_zero]

theorem totalCore_mono (n N : Nat) (small : n≤N) : totalCore n≤totalCore N := by
  have power := Nat.pow_le_pow_left small 3
  have sum : (∑i∈Finset.range n,∑j∈Finset.range (i+1),cellCore j)≤
      ∑i∈Finset.range N,∑j∈Finset.range (i+1),cellCore j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (by intros;omega)
  unfold totalCore
  omega

end HermiteSVP.Lll.Initializer64Profiles
