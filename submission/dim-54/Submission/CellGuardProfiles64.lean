import Submission.CellProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellOperationSafety64
open CellSafety64 (Digits)

def guardAnnotations (j : Nat) : Annotated :=
  [(.add (wide 0) (activeNu j) (activeNu j),⟨213,213,0⟩),
   (.copy (wide 1) (wide 0),⟨214,0,0⟩),(.abs (wide 1),⟨0,0,0⟩),
   (.sub (wide 2) (determinant (j+1)) (wide 1),⟨141,214,0⟩)]

theorem guardAnnotations_calls (j : Nat) : calls (guardAnnotations j)=guardPlan j := rfl

theorem guard_profiles (values : Heap) (j : Nat)
    (entry : Digits (values (activeNu j)) 213) (den : Digits (values (determinant (j+1))) 141) :
    Profiles (guardAnnotations j) values := by
  have doubled := digits_add entry entry
  have absolute := digits_abs doubled
  simp only [guardAnnotations,Profiles,Profile]
  refine ⟨⟨entry,entry⟩,?_,True.intro,⟨?_,?_⟩,True.intro⟩
  all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,wide,activeNu,determinant] using (by assumption : Digits _ _)

def quotientAnnotations (j denominatorWidth doubleWidth : Nat) : Annotated :=
  [(.add (wide 1) (wide 0) (determinant (j+1)),⟨214,denominatorWidth,0⟩),
   (.add (wide 2) (determinant (j+1)) (determinant (j+1)),⟨denominatorWidth,denominatorWidth,0⟩),
   (.floor (wide 3) (wide 1) (wide 2),⟨max 214 denominatorWidth+1,doubleWidth,73⟩),
   (.copy quotient (wide 3),⟨73,0,0⟩)]

theorem quotientAnnotations_calls (j denominatorWidth doubleWidth : Nat) : calls (quotientAnnotations j denominatorWidth doubleWidth)=quotientPlan j := rfl

theorem quotient_profiles (values : Heap) (j denominatorWidth doubleWidth : Nat)
    (twice : Digits (values (wide 0)) 214)
    (den : Digits (values (determinant (j+1))) denominatorWidth) (positive : 0 < values (determinant (j+1)))
    (doubled : Digits (values (determinant (j+1))+values (determinant (j+1))) doubleWidth)
    (quotientBits : Digits ((values (wide 0)+values (determinant (j+1)))/
      (values (determinant (j+1))+values (determinant (j+1)))) 73) :
    Profiles (quotientAnnotations j denominatorWidth doubleWidth) values := by
  have numerator := digits_add twice den
  have fdiv : Digits ((values (wide 0)+values (determinant (j+1))).fdiv
      (values (determinant (j+1))+values (determinant (j+1)))) 73 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact quotientBits
  simp only [quotientAnnotations,Profiles,Profile]
  refine ⟨⟨twice,den⟩,⟨?_,?_⟩,⟨?_,?_,?_⟩,?_,True.intro⟩
  all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,wide,determinant]
    using (by assumption : Digits _ _)

theorem guard_core (j : Nat) : coreCost (guardAnnotations j)=0 := rfl

theorem quotient_core (j denominatorWidth doubleWidth : Nat) :
    coreCost (quotientAnnotations j denominatorWidth doubleWidth)=TargetBudget.divisionCore 74 doubleWidth := by
  simp [coreCost,quotientAnnotations,core]

end HermiteSVP.Lll.CellProfileCost64
