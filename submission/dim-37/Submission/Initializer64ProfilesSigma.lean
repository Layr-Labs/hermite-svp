import Submission.Initializer64ProfilesPlan

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64 (Heap Cell executeCall executeCalls sigmaStart sigmaRun)
open Initializer64Safety (Coefficients Pivots)
open TargetSchurBounds (sigmaCap)
open TargetBudget (determinantDigits sigmaDigits)
open CellSafety64 (Digits)

theorem coefficient_digits (i j r c : Nat) (heap : Heap)
    (bounded : Coefficients i j heap) (row : r ≤ i) (col : c < j) :
    Digits (heap (.nu r c)) (determinantDigits (c+1)) := power_digits _ _ (bounded r c row col)

theorem sigmaStep_profile (i j p : Nat) (heap : Heap) (small : i ≤ 63) (lower : j ≤ i)
    (positive : 1 ≤ p) (index : p < j) (bounded : Coefficients i j heap) (pivots : Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCap (p-1)) :
    Profiles (sigmaStep i j p) heap ∧
      |executeCalls (Initializer64.sigmaStep i j p) heap (.wide 0)| ≤ sigmaCap p := by
  have sumBudget := TargetSchurBounds.sigma_product_budget (p-1)
    (heap (.nu p p)) (heap (.wide 0)) (heap (.nu i p)) (heap (.nu j p))
    (by simpa only [show p-1+2=p+1 by omega] using bounded p p (by omega) index) accumulator
    (by simpa only [show p-1+2=p+1 by omega] using bounded i p (by omega) index)
    (by simpa only [show p-1+2=p+1 by omega] using bounded j p lower index)
  rw [show p-1+1=p by omega] at sumBudget
  have firstBound : |heap (.nu p p)*heap (.wide 0)| ≤ sigmaCap p := by
    nlinarith [abs_nonneg (heap (.nu i p)*heap (.nu j p))]
  have secondBound : |heap (.nu i p)*heap (.nu j p)| ≤ sigmaCap p := by
    nlinarith [abs_nonneg (heap (.nu p p)*heap (.wide 0))]
  have numeratorBound : |heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p)| ≤ sigmaCap p :=
    (abs_add_le _ _).trans sumBudget
  have diagonal := coefficient_digits i j p p heap bounded (by omega) index
  have left := coefficient_digits i j i p heap bounded (by omega) index
  have right := coefficient_digits i j j p heap bounded lower index
  have before := sigma_digits (p-1) _ accumulator
  have first := sigma_digits p _ firstBound
  have second := sigma_digits p _ secondBound
  have numerator := sigma_digits p _ numeratorBound
  have denominator := coefficient_digits i j (p-1) (p-1) heap bounded (by omega) (by omega)
  rw [show p-1+1=p by omega] at denominator
  have safe := Initializer64Safety.sigmaStep_safe i j p heap small lower positive index bounded pivots accumulator
  have quotientBound := safe.2
  rw [Initializer64.sigmaStep_accumulator] at quotientBound
  have quotient := sigma_digits p _ quotientBound
  have denominatorPositive := pivots (p-1) (by omega)
  have floorDigits : Digits
      ((heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p)).fdiv (heap (.nu (p-1) (p-1)))) (sigmaDigits p) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ denominatorPositive.le]
    exact quotient
  refine ⟨?_,safe.2⟩
  simp only [sigmaStep,Profiles,Profile]
  refine ⟨⟨diagonal,before⟩,?_,?_,?_,True.intro⟩
  · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result] using And.intro left right
  · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result] using And.intro first second
  · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result] using ⟨numerator,denominator,floorDigits⟩

theorem sigmaRange_profile (i j count p : Nat) (heap : Heap) (small : i ≤ 63) (lower : j ≤ i)
    (positive : 1 ≤ p) (inside : p+count ≤ j) (bounded : Coefficients i j heap) (pivots : Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCap (p-1)) :
    Profiles ((List.range' p count).flatMap (sigmaStep i j)) heap ∧
      |executeCalls ((List.range' p count).flatMap (Initializer64.sigmaStep i j)) heap (.wide 0)| ≤ sigmaCap (p+count-1) := by
  induction count generalizing p heap with
  | zero => simpa [Profiles,executeCalls] using accumulator
  | succ count ih =>
    have first := sigmaStep_profile i j p heap small lower positive (by omega) bounded pivots accumulator
    have afterBound : Coefficients i j (executeCalls (Initializer64.sigmaStep i j p) heap) := by
      intro r c hr hc
      rw [Initializer64.sigmaStep_nu]
      exact bounded r c hr hc
    have afterPivots : Pivots j (executeCalls (Initializer64.sigmaStep i j p) heap) := by
      intro r hr
      rw [Initializer64.sigmaStep_nu]
      exact pivots r hr
    have next := ih (p+1) _ (by omega) (by omega) afterBound afterPivots (by simpa using first.2)
    have split : (List.range' p (count+1)).flatMap (sigmaStep i j)=
        sigmaStep i j p++(List.range' (p+1) count).flatMap (sigmaStep i j) := by simp [List.range'_succ]
    have semanticSplit : (List.range' p (count+1)).flatMap (Initializer64.sigmaStep i j)=
        Initializer64.sigmaStep i j p++(List.range' (p+1) count).flatMap (Initializer64.sigmaStep i j) := by
      simp [List.range'_succ]
    rw [split,profiles_append,sigmaStep_calls,semanticSplit,Initializer64.executeCalls_append]
    refine ⟨⟨first.1,next.1⟩,?_⟩
    convert next.2 using 1  <;> congr 1  <;> omega

theorem sigmaRun_profile (i j : Nat) (heap : Heap) (small : i ≤ 63) (lower : j ≤ i) (positive : 0 < j)
    (bounded : Coefficients i j heap) (pivots : Pivots j heap) :
    Profile (.mul (.wide 0) (.nu i 0) (.nu j 0)) heap ⟨determinantDigits 1,determinantDigits 1,0⟩ ∧
      Profiles ((List.range' 1 (j-1)).flatMap (sigmaStep i j)) (sigmaStart i j heap) ∧
      Digits (sigmaRun i j heap (.wide 0)) (sigmaDigits (j-1)) := by
  have left := coefficient_digits i j i 0 heap bounded (by omega) positive
  have right := coefficient_digits i j j 0 heap bounded lower positive
  have initial : |heap (.nu i 0)*heap (.nu j 0)| ≤ sigmaCap 0 := by
    have a := bounded i 0 (by omega) positive
    have b := bounded j 0 lower positive
    have product := mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
    simpa [abs_mul,TargetSchurBounds.sigmaCap,TargetSchurBounds.sigmaExponent,pow_two] using product
  have coefficients : Coefficients i j (sigmaStart i j heap) := by
    intro r c hr hc
    simpa [sigmaStart,executeCall,Initializer64.Call.target,Initializer64.Call.result] using bounded r c hr hc
  have diagonal : Pivots j (sigmaStart i j heap) := by
    intro p hp
    simpa [sigmaStart,executeCall,Initializer64.Call.target,Initializer64.Call.result] using pivots p hp
  have accumulator : |sigmaStart i j heap (.wide 0)| ≤ sigmaCap (1-1) := by
    simpa [sigmaStart,executeCall,Initializer64.Call.target,Initializer64.Call.result] using initial
  have run := sigmaRange_profile i j (j-1) 1 (sigmaStart i j heap) small lower (by decide) (by omega)
    coefficients diagonal accumulator
  refine ⟨⟨left,right⟩,run.1,?_⟩
  apply sigma_digits (j-1) _
  simpa only [show 1+(j-1)-1=j-1 by omega,sigmaRun] using run.2

end HermiteSVP.Lll.Initializer64Profiles
