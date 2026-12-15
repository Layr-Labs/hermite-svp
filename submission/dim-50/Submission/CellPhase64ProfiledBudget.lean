import Submission.CellPhase64Execution
import Submission.CellSizeColumn64Execution
import Submission.CellSwap64ProfiledBudget

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellPhase64ProfiledBudget
open CellLayout64 CellProfileCost64 TargetFullBudget ControlLoop64
open CellSwap64ProfiledExecution (extra_append)

def fullAnnotations (n j : Nat) : Annotated := guardAnnotations j++
  (quotientAnnotations j (TargetBudget.determinantDigits (j+1)) (doubleDigits j)++updateAllAnnotations n j)

def columnBudget (price : List CellMachineCall64.Call → Nat) (n j : Nat) : Nat :=
  CellSizeColumn64Execution.budget price n j+cost (fullAnnotations n j)

theorem full_widths (n j : Nat) (small : j < 64) : WidthBound (fullAnnotations n j) 300 :=
  widthBound_append _ _ _ (guard_widths j) (widthBound_append _ _ _
    (quotient_widths j _ _ (by unfold TargetBudget.determinantDigits TargetBudget.digits;omega)
      (by unfold doubleDigits TargetBudget.digits;omega)) (updateAll_widths n j small))

theorem full_core (n j : Nat) : coreCost (fullAnnotations n j)=
    14*(73*(2*n+(∑l∈Finset.range j,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (j+1)))+
      TargetBudget.divisionCore 74 (doubleDigits j) := by
  rw [fullAnnotations,coreCost_append,coreCost_append,guard_core,quotient_core,updateAll_core]
  ring

theorem core_sum_bound (n k : Nat) (small : n ≤ 64) :
    (∑j∈Finset.range k,coreCost (fullAnnotations n j)) ≤
      14*TargetBudget.phasePairs k+TargetBudget.phaseDivision k := by
  induction k with
  | zero => simp [TargetBudget.phasePairs,TargetBudget.phaseDivision]
  | succ k ih =>
    rw [Finset.sum_range_succ,full_core]
    have next : 14*TargetBudget.phasePairs (k+1)+TargetBudget.phaseDivision (k+1)=
        14*TargetBudget.phasePairs k+TargetBudget.phaseDivision k+
          (14*(73*(128+(∑l∈Finset.range k,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (k+1)))+
            TargetBudget.divisionCore 74 (doubleDigits k)) := by
      simp only [TargetBudget.phasePairs,TargetBudget.phaseDivision,Finset.sum_range_succ,doubleDigits,show TargetBudget.quotientDigits=73 from rfl,Nat.reduceAdd]
      ring
    rw [next]
    apply Nat.add_le_add ih
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    omega

theorem extra_update (target source : Cell) (sourceWidth currentWidth : Nat) :
    extraCost (updateAnnotations target source sourceWidth currentWidth) 300=19308 := by
  norm_num [updateAnnotations,extraCost,extra,mulExtra,addExtra,copyExtra]

theorem extra_basis (n j : Nat) : extraCost (basisAnnotations n j) 300=n*19308 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [basisAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,extra_append,extra_update]
    change extraCost (basisAnnotations n j) 300+19308=_
    rw [ih];ring

theorem extra_nu (count j : Nat) : extraCost (nuAnnotations count j) 300=count*19308 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [nuAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,extra_append,extra_update]
    change extraCost (nuAnnotations count j) 300+19308=_
    rw [ih];ring

theorem extra_full (n j : Nat) : extraCost (fullAnnotations n j) 300=(n+j+1)*19308+45872 := by
  rw [fullAnnotations,extra_append,extra_append,updateAllAnnotations,extra_append,extra_append,extra_basis,extra_nu]
  change _+(_+(n*19308+j*19308+19308))=_
  simp only [guardAnnotations,quotientAnnotations,extraCost,extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    mulExtra,addExtra,copyExtra,floorExtra]
  ring


theorem extra_sum_limit : (∑j∈Finset.range 63,((65+j)*19308+45872))=119664720 := by decide

theorem extra_sum_bound (n k : Nat) (small : n ≤ 64) (inside : k ≤ 63) :
    (∑j∈Finset.range k,extraCost (fullAnnotations n j) 300) ≤ 119664720 := by
  calc
    _ ≤ ∑j∈Finset.range k,((65+j)*19308+45872) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [extra_full]
      omega
    _ ≤ ∑j∈Finset.range 63,((65+j)*19308+45872) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono inside) (by intros;omega)
    _ = _ := extra_sum_limit

theorem cost_sum_bound (n k : Nat) (small : n ≤ 64) (inside : k ≤ 63) :
    (∑j∈Finset.range k,cost (fullAnnotations n j)) ≤ 237919036 := by
  have envelope : (∑j∈Finset.range k,cost (fullAnnotations n j)) ≤
      (∑j∈Finset.range k,coreCost (fullAnnotations n j))+
      (∑j∈Finset.range k,extraCost (fullAnnotations n j) 300) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    exact cost_envelope _ 300 (full_widths n j (by have := Finset.mem_range.mp hj;omega))
  have core := core_sum_bound n k small
  have pairs := Nat.mul_le_mul_left 14 ((Nat.le_add_right (TargetBudget.phasePairs k) (TargetBudget.lovaszPairs k)).trans (TargetBudget.phase_pairs_bound k inside))
  have division := TargetBudget.phase_division_bound k inside
  have coreBound := core.trans (Nat.add_le_add pairs division)
  exact (envelope.trans (Nat.add_le_add coreBound (extra_sum_bound n k small inside))).trans (by decide)

theorem setup_steps (n j : Nat) : CellSizeColumn64Execution.budget setupSteps n j=
    108+22+(133+2+n*(99+7)+4+2+j*(99+7)+4+96) := rfl

theorem setup_cycles (n j : Nat) : CellSizeColumn64Execution.budget setupCycles n j=
    117+22+(144+2+n*(107+7)+4+2+j*(107+7)+4+104) := rfl

theorem setup_bounds (n j : Nat) (small : n ≤ 64) (inside : j < 64) :
    CellSizeColumn64Execution.budget setupSteps n j ≤ 15000 ∧
      CellSizeColumn64Execution.budget setupCycles n j ≤ 15000 := by
  rw [setup_steps,setup_cycles]
  omega

theorem column_sum_bound (price : List CellMachineCall64.Call → Nat) (n k : Nat)
    (small : n ≤ 64) (inside : k ≤ 63)
    (setups : ∀j,j < k → CellSizeColumn64Execution.budget price n j ≤ 15000) :
    (∑j∈Finset.range k,columnBudget price n j) ≤ 238864036 := by
  have sums : (∑j∈Finset.range k,CellSizeColumn64Execution.budget price n j) ≤ k*15000 := by
    calc
      _ ≤ ∑j∈Finset.range k,(15000:Nat) := Finset.sum_le_sum (by intro j hj;exact setups j (Finset.mem_range.mp hj))
      _ = _ := by simp
  have setupBound := sums.trans (Nat.mul_le_mul_right 15000 inside)
  simp only [columnBudget,Finset.sum_add_distrib]
  exact (Nat.add_le_add setupBound (cost_sum_bound n k small inside)).trans (by decide)

theorem weighted_desc (price : Nat → Nat) (k current remaining : Nat) (complete : current+remaining=k) :
    weightedCost (fun u => 7+price (k-u-1)) current remaining=
      14*remaining+(∑j∈Finset.range remaining,price j)+4 := by
  induction remaining generalizing current with
  | zero => simp [weightedCost]
  | succ remaining ih =>
    rw [weightedCost,ih (current+1) (by omega)]
    rw [show k-current-1=remaining from by omega,Finset.sum_range_succ]
    ring

/-- Includes the actual coarse staging, commit, and Lovász call budgets. -/
def cap : Nat := 241000000

theorem budget_bounds (n k : Nat) (small : n ≤ 64) (inside : k ≤ 63) :
    CellPhase64Execution.budget CellCallChain64.stepLimit (columnBudget setupSteps n) n k ≤ cap ∧
      CellPhase64Execution.budget CellCallChain64.cycleLimit (columnBudget setupCycles n) n k ≤ cap := by
  have steps := column_sum_bound setupSteps n k small inside
    (by intro j hj;exact (setup_bounds n j small (by omega)).1)
  have cycles := column_sum_bound setupCycles n k small inside
    (by intro j hj;exact (setup_bounds n j small (by omega)).2)
  unfold CellPhase64Execution.budget
  rw [weighted_desc _ k 0 k (by omega),weighted_desc _ k 0 k (by omega)]
  change 2+n*(928+7)+4+2+(14*k+(∑j∈Finset.range k,columnBudget setupSteps n j)+4)+
      2+n*(1792+7)+4+1482527 ≤ 241000000 ∧
    2+n*(932+7)+4+2+(14*k+(∑j∈Finset.range k,columnBudget setupCycles n j)+4)+
      2+n*(1796+7)+4+1482551 ≤ 241000000
  omega

end HermiteSVP.Lll.CellPhase64ProfiledBudget
