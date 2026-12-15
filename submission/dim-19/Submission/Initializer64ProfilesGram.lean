import Submission.Initializer64ProfilesPlan

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64 (Heap Cell executeCall executeCalls)
open Initializer64Safety (BasisBound gram_acc_digits digits_of_bits)
open CellSafety64 (Digits)

theorem gramStep_profile (n i j k : Nat) (heap : Heap) (small : n ≤ 64)
    (row : i < n) (col : j < n) (index : k < n) (basis : BasisBound n heap)
    (accumulator : |heap (.wide 0)| ≤ (k:Int)*2^64) :
    Profiles (gramStep i j k) heap ∧
      |executeCalls (Initializer64.gramStep i j k) heap (.wide 0)| ≤ ((k+1:Nat):Int)*2^64 ∧
      BasisBound n (executeCalls (Initializer64.gramStep i j k) heap) := by
  have a : Digits (heap (.basis i k)) 1 := digits_of_bits _ 32 1 (by decide) (by decide) (basis i k row index)
  have b : Digits (heap (.basis j k)) 1 := digits_of_bits _ 32 1 (by decide) (by decide) (basis j k col index)
  have product : Digits (heap (.basis i k)*heap (.basis j k)) 2 := ⟨by decide,a.2.mul b.2⟩
  have before := gram_acc_digits k (heap (.wide 0)) (by omega) accumulator
  have safe := Initializer64Safety.gramStep_safe n i j k heap small row col index basis accumulator
  have sumBound := safe.2.1
  rw [Initializer64.gramStep_accumulator] at sumBound
  have after := gram_acc_digits (k+1) _ (by omega) sumBound
  refine ⟨?_,safe.2⟩
  simp only [gramStep,Profiles,Profile]
  refine ⟨⟨a,b⟩,?_,?_,True.intro⟩
  · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result] using And.intro before product
  · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result] using after

theorem gramSteps_profile (n i j count : Nat) (heap : Heap) (small : n ≤ 64)
    (row : i < n) (col : j < n) (countBound : count ≤ n) (basis : BasisBound n heap) (zero : heap (.wide 0)=0) :
    Profiles ((List.range count).flatMap (gramStep i j)) heap ∧
      |executeCalls ((List.range count).flatMap (Initializer64.gramStep i j)) heap (.wide 0)| ≤ (count:Int)*2^64 ∧
      BasisBound n (executeCalls ((List.range count).flatMap (Initializer64.gramStep i j)) heap) := by
  induction count with
  | zero => simpa [Profiles,executeCalls,zero] using basis
  | succ count ih =>
    have prior := ih (by omega)
    have step := gramStep_profile n i j count _ small row col (by omega) prior.2.2 prior.2.1
    have split : (List.range (count+1)).flatMap (gramStep i j)=
        (List.range count).flatMap (gramStep i j)++gramStep i j count := by simp [List.range_succ,List.flatMap_append]
    have semanticSplit : (List.range (count+1)).flatMap (Initializer64.gramStep i j)=
        (List.range count).flatMap (Initializer64.gramStep i j)++Initializer64.gramStep i j count := by
      simp [List.range_succ,List.flatMap_append]
    rw [split,profiles_append,semanticSplit,Initializer64.executeCalls_append]
    simp only [calls_flatMap,gramStep_calls]
    exact ⟨⟨prior.1,step.1⟩,step.2⟩

theorem gramCell_profile (n i j : Nat) (heap : Heap) (small : n ≤ 64)
    (row : i < n) (col : j < n) (basis : BasisBound n heap) :
    Profiles (gramCell n i j) heap ∧ BasisBound n (executeCalls (Initializer64.gramCell n i j) heap) := by
  let cleared := executeCall heap (.zero (.wide 0))
  have clearedBasis : BasisBound n cleared := by
    intro r c hr hc
    simpa [cleared,executeCall,Initializer64.Call.target,Initializer64.Call.result] using basis r c hr hc
  have clearedZero : cleared (.wide 0)=0 := by simp [cleared,executeCall,Initializer64.Call.target,Initializer64.Call.result]
  have steps := gramSteps_profile n i j n cleared small row col (Nat.le_refl _) clearedBasis clearedZero
  have digits := gram_acc_digits n _ (by omega) steps.2.1
  refine ⟨?_,?_⟩
  · unfold gramCell
    rw [profiles_append,profiles_append]
    simp only [calls_append,calls_flatMap,gramStep_calls,Initializer64.executeCalls_append]
    exact ⟨⟨⟨True.intro,True.intro⟩,steps.1⟩,⟨digits,True.intro⟩⟩
  · intro r c hr hc
    rw [Initializer64.gramCell_basis]
    exact basis r c hr hc

theorem gramPlan_profile (n : Nat) (heap : Heap) (small : n ≤ 64) (basis : BasisBound n heap) :
    Profiles (gramPlan n) heap := by
  unfold gramPlan
  apply (profiles_flatMap (List.range n) _ (BasisBound n) ?_ heap basis).1
  intro i hi heap bounded
  apply profiles_flatMap (List.range n) _ (BasisBound n) ?_ heap bounded
  intro j hj heap bounded
  simpa only [gramCell_calls] using gramCell_profile n i j heap small (List.mem_range.mp hi) (List.mem_range.mp hj) bounded

end HermiteSVP.Lll.Initializer64Profiles
