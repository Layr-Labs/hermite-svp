import Submission.CellSwapBlockProfiles64
import Submission.CellSwapArithmeticSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellSwap64 CellSwapSafety64 CellSwapOperationSafety64
open CellSafety64 (Digits)

def savedAnnotations (k : Nat) : Annotated :=
  [(.copy (saved 0) (determinant (k-1)),⟨TargetBudget.determinantDigits (k-1),0,0⟩),
   (.copy (saved 1) (determinant k),⟨TargetBudget.determinantDigits k,0,0⟩),
   (.copy (saved 2) (determinant (k+1)),⟨TargetBudget.determinantDigits (k+1),0,0⟩),
   (.copy (saved 3) (nu k (k-1)),⟨TargetBudget.coefficientDigits (k-1),0,0⟩)]
def prepareAnnotations (k : Nat) : Annotated := savedAnnotations k++
  quotientBlockAnnotations false (saved 4) (saved 2) (saved 0) (saved 3) (saved 3) (saved 1)
    (TargetBudget.determinantDigits (k+1)) (TargetBudget.determinantDigits (k-1))
    (TargetBudget.coefficientDigits (k-1)) (TargetBudget.coefficientDigits (k-1))
    (TargetBudget.determinantDigits k) (TargetBudget.determinantDigits k)

theorem savedAnnotations_calls (k : Nat) : calls (savedAnnotations k)=savedCopies k := rfl

theorem prepareAnnotations_calls (k : Nat) : calls (prepareAnnotations k)=prepareCalls k := by
  rw [prepareAnnotations,calls_append,savedAnnotations_calls,quotientBlockAnnotations_calls];rfl

theorem prepare_profiles (values : Heap) (k : Nat)
    (dprev : Digits (values (determinant (k-1))) (TargetBudget.determinantDigits (k-1)))
    (dcur : Digits (values (determinant k)) (TargetBudget.determinantDigits k))
    (dnext : Digits (values (determinant (k+1))) (TargetBudget.determinantDigits (k+1)))
    (pivot : Digits (values (nu k (k-1))) (TargetBudget.coefficientDigits (k-1)))
    (denPositive : 0 < values (determinant k))
    (result : Digits (newDeterminant values k) (TargetBudget.determinantDigits k)) :
    Profiles (prepareAnnotations k) values := by
  have headProfiles : Profiles (savedAnnotations k) values := by
    simp only [savedAnnotations,Profiles,Profile]
    refine ⟨dprev,?_,?_,?_,True.intro⟩
    all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
      using (by assumption : Digits _ _)
  let ready := executeCalls (savedCopies k) values
  have s0 : ready (saved 0)=values (determinant (k-1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s1 : ready (saved 1)=values (determinant k) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s2 : ready (saved 2)=values (determinant (k+1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s3 : ready (saved 3)=values (nu k (k-1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  rw [prepareAnnotations,profiles_append,savedAnnotations_calls]
  refine ⟨headProfiles,?_⟩
  exact quotientBlock_profiles ready false (saved 4) (saved 2) (saved 0) (saved 3) (saved 3) (saved 1) _ _ _ _ _ _
    (by simp [saved]) (by simp [saved]) (by simp [saved])
    (by rw [s2];exact dnext) (by rw [s0];exact dprev) (by rw [s3];exact pivot) (by rw [s3];exact pivot)
    (by rw [s1];exact dcur) (by rw [s1];exact denPositive)
    (by simpa only [numerator,ite_false,Bool.false_eq_true,s0,s1,s2,s3,newDeterminant,pow_two] using result)

theorem prepare_core (k : Nat) : coreCost (prepareAnnotations k)=
    14*(TargetBudget.determinantDigits (k-1)*TargetBudget.determinantDigits (k+1)+TargetBudget.coefficientDigits (k-1)^2)+
      TargetBudget.divisionCore (TargetBudget.determinantDigits k+1) (TargetBudget.determinantDigits k) := by
  rw [prepareAnnotations,coreCost_append,quotientBlock_core]
  simp only [coreCost,savedAnnotations,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

end HermiteSVP.Lll.CellProfileCost64
