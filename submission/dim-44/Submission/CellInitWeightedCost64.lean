import Submission.CellInitWeightedSchur64
import Submission.Initializer64ProfilesCostEval

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellInitWeighted64
open CellInitExecution64

theorem sum_map_range (price : Nat → Nat) (count : Nat) :
    ((List.range count).map price).sum=∑i∈Finset.range count,price i := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem weightedCost_finset (price : Nat → Nat) (start count : Nat) :
    ControlLoop64.weightedCost price start count=(∑ i ∈ Finset.range count, (7+price (start+i)))+4 := by
  rw [ControlLoop64.weightedCost_sum,List.range'_eq_map_range,List.map_map,sum_map_range]
  rfl

theorem cellPrice_eq (j : Nat) : cellPrice j=
    1000007+(∑p∈Finset.range (j-1),Initializer64Profiles.sigmaCore (p+1))+639011*(j-1) := by
  rw [cellPrice,positivePrice,weightedCost_finset]
  simp only [sigmaPrice,Nat.add_comm 1]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  omega

theorem sigmaSum_le_cellCore (j : Nat) :
    (∑p∈Finset.range (j-1),Initializer64Profiles.sigmaCore (p+1))≤Initializer64Profiles.cellCore j := by
  by_cases zero : j=0
  · subst j
    simp [Initializer64Profiles.cellCore]
  · rw [Initializer64Profiles.cellCore,if_neg zero]
    omega

def triangleMass (n : Nat) := ∑i∈Finset.range n,(i+1)

theorem schurPrice_bound (n : Nat) (small : n≤64) : schurPrice n≤100000000000 := by
  have core : (∑i∈Finset.range n,∑j∈Finset.range (i+1),
      ∑p∈Finset.range (j-1),Initializer64Profiles.sigmaCore (p+1))≤66609255852 := by
    have compare : (∑i∈Finset.range n,∑j∈Finset.range (i+1),
        ∑p∈Finset.range (j-1),Initializer64Profiles.sigmaCore (p+1))≤Initializer64Profiles.totalCore n := by
      have h := Finset.sum_le_sum (s:=Finset.range n) (fun i hi =>
        Finset.sum_le_sum (s:=Finset.range (i+1)) (fun j hj => sigmaSum_le_cellCore j))
      unfold Initializer64Profiles.totalCore
      omega
    have top := Initializer64Profiles.totalCore_mono n 64 small
    rw [Initializer64Profiles.totalCore_64] at top
    omega
  have floors : Initializer64Budget.floorMass n≤41664 := by
    rw [← Initializer64Budget.plan_floors]
    exact Initializer64Budget.initializer_floors n small
  have triangle : triangleMass n≤4096 := by
    have terms : triangleMass n≤n*64 := by
      calc
        _ ≤ ∑i∈Finset.range n,64 := by
          apply Finset.sum_le_sum
          intro i inside
          have := Finset.mem_range.mp inside
          omega
        _ = _ := by simp
    have product := Nat.mul_le_mul_right 64 small
    omega
  have total : schurPrice n=
      (∑i∈Finset.range n,∑j∈Finset.range (i+1),
        ∑p∈Finset.range (j-1),Initializer64Profiles.sigmaCore (p+1))+
      1000014*triangleMass n+639011*Initializer64Budget.floorMass n+16*n+6 := by
    simp only [schurPrice,rowPrice,columnPrice,weightedCost_finset,cellPrice_eq,Nat.zero_add]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
    simp only [← Finset.mul_sum,← Finset.sum_mul,triangleMass,Initializer64Budget.floorMass]
    ring
  rw [total]
  omega

theorem fixed_stage_bounds (n : Nat) (small : n≤64) :
    gramStepLimit n+(n*(n*29+13)+6)+determinantStepLimit n≤50000000000 ∧
    gramCycleLimit n+(n*(n*30+13)+6)+determinantCycleLimit n≤50000000000 := by
  have gramSteps : gramStepLimit n≤gramStepLimit 64 := by
    unfold gramStepLimit gramColumnStepLimit
    gcongr
  have gramCycles : gramCycleLimit n≤gramCycleLimit 64 := by
    unfold gramCycleLimit gramColumnCycleLimit
    gcongr
  have zeroSteps : n*(n*29+13)+6≤64*(64*29+13)+6 := by gcongr
  have zeroCycles : n*(n*30+13)+6≤64*(64*30+13)+6 := by gcongr
  have detSteps : determinantStepLimit n≤determinantStepLimit 64 := by
    unfold determinantStepLimit
    gcongr
  have detCycles : determinantCycleLimit n≤determinantCycleLimit 64 := by
    unfold determinantCycleLimit
    gcongr
  have gramStep64 : gramStepLimit 64≤40000000000 := by decide
  have gramCycle64 : gramCycleLimit 64≤40000000000 := by decide
  have detStep64 : determinantStepLimit 64≤1000000 := by decide
  have detCycle64 : determinantCycleLimit 64≤1000000 := by decide
  omega

theorem target_allowance : 150000000000≤
    14*TargetBudget.initializerPairs+TargetBudget.initializerDivision+TargetFullBudget.initializerOverhead := by
  rw [TargetBudget.initializer_counts.1,TargetBudget.initializer_counts.2]
  decide

end HermiteSVP.Lll.CellInitWeighted64
