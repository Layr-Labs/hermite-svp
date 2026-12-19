import Submission.Initializer64SafetyBase

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.Initializer64Safety
open Initializer64
open CellSafety64 (Digits)

def BasisBound (n : Nat) (heap : Heap) : Prop :=
  ∀i j,i < n → j < n → |heap (.basis i j)| < 2^544

theorem gram_acc_digits (count : Nat) (value : Int) (small : count ≤ 1025)
    (bound : |value| ≤ (count:Int)*2^1088) : Digits value 35 := by
  have countBound : (count:Int) ≤ 1025 := by exact_mod_cast small
  apply digits_of_bits value 1120 35 (by decide) (by decide)
  norm_num at bound ⊢
  nlinarith

theorem gramStep_safe (n i j k : Nat) (heap : Heap) (small : n ≤ 1024)
    (row : i < n) (col : j < n) (index : k < n) (basis : BasisBound n heap)
    (accumulator : |heap (.wide 0)| ≤ (k:Int)*2^1088) :
    SafeCalls (gramStep i j k) heap ∧
      |executeCalls (gramStep i j k) heap (.wide 0)| ≤ ((k+1:Nat):Int)*2^1088 ∧
      BasisBound n (executeCalls (gramStep i j k) heap) := by
  have a : Digits (heap (.basis i k)) 17 := digits_of_bits _ 544 17 (by decide) (by decide) (basis i k row index)
  have b : Digits (heap (.basis j k)) 17 := digits_of_bits _ 544 17 (by decide) (by decide) (basis j k col index)
  have productBits : TargetOperandBounds.Fits (heap (.basis i k)*heap (.basis j k)) 1088 := by
    have x : TargetOperandBounds.Fits (heap (.basis i k)) 544 := by
      unfold TargetOperandBounds.Fits
      exact basis i k row index
    have y : TargetOperandBounds.Fits (heap (.basis j k)) 544 := by
      unfold TargetOperandBounds.Fits
      exact basis j k col index
    exact x.mul y
  have product : |heap (.basis i k)*heap (.basis j k)| ≤ 2^1088 := by
    exact (show |heap (.basis i k)*heap (.basis j k)| < 2^1088 by simpa only [TargetOperandBounds.Fits] using productBits).le
  have productDigits : Digits (heap (.basis i k)*heap (.basis j k)) 34 := ⟨by decide,productBits.mono (by decide)⟩
  have before := gram_acc_digits k (heap (.wide 0)) (by omega) accumulator
  have sumBound : |heap (.wide 0)+heap (.basis i k)*heap (.basis j k)| ≤ ((k+1:Nat):Int)*2^1088 := by
    have triangle := abs_add_le (heap (.wide 0)) (heap (.basis i k)*heap (.basis j k))
    push_cast
    nlinarith
  have after := gram_acc_digits (k+1) (heap (.wide 0)+heap (.basis i k)*heap (.basis j k)) (by omega) sumBound
  have afterWide := digits_mono after (show 35 ≤ 18022400 by decide)
  refine ⟨?_,?_,?_⟩
  · simp only [gramStep,SafeCalls]
    refine ⟨?_,?_,?_,True.intro⟩
    · exact ⟨17,17,a,b,by decide⟩
    · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity]
        using (show ∃m n,Digits (heap (.wide 0)) m ∧ Digits (heap (.basis i k)*heap (.basis j k)) n ∧ max m n+1 ≤ 18022400
          from ⟨35,34,before,productDigits,by decide⟩)
    · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity] using afterWide
  · rw [gramStep_accumulator]
    exact sumBound
  · intro r c hr hc
    rw [gramStep_basis]
    exact basis r c hr hc

theorem gramSteps_safe (n i j count : Nat) (heap : Heap) (small : n ≤ 1024)
    (row : i < n) (col : j < n) (countBound : count ≤ n) (basis : BasisBound n heap)
    (zero : heap (.wide 0)=0) :
    SafeCalls ((List.range count).flatMap (gramStep i j)) heap ∧
      |executeCalls ((List.range count).flatMap (gramStep i j)) heap (.wide 0)| ≤ (count:Int)*2^1088 ∧
      BasisBound n (executeCalls ((List.range count).flatMap (gramStep i j)) heap) := by
  induction count with
  | zero => simpa [SafeCalls,executeCalls,zero] using basis
  | succ count ih =>
    have prior := ih (by omega)
    have step := gramStep_safe n i j count _ small row col (by omega) prior.2.2 prior.2.1
    have split : (List.range (count+1)).flatMap (gramStep i j)=
        (List.range count).flatMap (gramStep i j)++gramStep i j count := by simp [List.range_succ,List.flatMap_append]
    rw [split,executeCalls_append]
    exact ⟨(safe_append _ _ _).mpr ⟨prior.1,step.1⟩,step.2⟩

theorem gramCell_safe (n i j : Nat) (heap : Heap) (small : n ≤ 1024)
    (row : i < n) (col : j < n) (basis : BasisBound n heap) :
    SafeCalls (gramCell n i j) heap ∧ BasisBound n (executeCalls (gramCell n i j) heap) := by
  let cleared := executeCall heap (.zero (.wide 0))
  have clearedBasis : BasisBound n cleared := by
    intro r c hr hc
    simpa [cleared,executeCall,Call.target,Call.result] using basis r c hr hc
  have clearedZero : cleared (.wide 0)=0 := by simp [cleared,executeCall,Call.target,Call.result]
  have steps := gramSteps_safe n i j n cleared small row col (Nat.le_refl _) clearedBasis clearedZero
  have digits := gram_acc_digits n _ (by omega) steps.2.1
  refine ⟨?_,?_⟩
  · unfold gramCell
    rw [safe_append,safe_append]
    refine ⟨⟨?_,steps.1⟩,?_⟩
    · exact ⟨True.intro,True.intro⟩
    · change Digits _ 35 ∧ True
      exact ⟨digits,True.intro⟩
  · intro r c hr hc
    rw [gramCell_basis]
    exact basis r c hr hc

theorem gramPlan_safe (n : Nat) (heap : Heap) (small : n ≤ 1024) (basis : BasisBound n heap) :
    SafeCalls (gramPlan n) heap := by
  unfold gramPlan
  apply (safe_flatMap (List.range n) _ (BasisBound n) ?_ heap basis).1
  intro i hi heap bounded
  apply safe_flatMap (List.range n) _ (BasisBound n) ?_ heap bounded
  intro j hj heap bounded
  exact gramCell_safe n i j heap small (List.mem_range.mp hi) (List.mem_range.mp hj) bounded

end HermiteSVP.Lll.Initializer64Safety
