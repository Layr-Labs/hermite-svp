import Submission.Initializer64ProfilesSigma

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64 (Heap Cell executeCall executeCalls sigmaRun)
open Initializer64Safety (Coefficients Pivots)
open TargetBudget (determinantDigits sigmaDigits)
open CellSafety64 (Digits)

theorem schurCell_profile (i j : Nat) (heap : Heap) (small : i ≤ 63) (lower : j ≤ i)
    (bounded : Coefficients i j heap) (pivots : Pivots j heap) (gram : |heap (.gram i j)| ≤ TargetBounds.A)
    (result : |executeCalls (Initializer64.schurCell i j) heap (.nu i j)| ≤ TargetBounds.A^(j+1)) :
    Profiles (schurCell i j) heap := by
  have gramDigits : Digits (heap (.gram i j)) 3 := by
    exact power_digits _ 1 (by simpa using gram)
  by_cases zero : j=0
  · subst j
    exact ⟨gramDigits,True.intro⟩
  · have positive : 0 < j := by omega
    have run := sigmaRun_profile i j heap small lower positive bounded pivots
    have prior := coefficient_digits i j (j-1) (j-1) heap bounded (by omega) (by omega)
    rw [show j-1+1=j by omega] at prior
    have productBound : |heap (.nu (j-1) (j-1))*heap (.gram i j)| ≤ TargetBounds.A^(j+1) := by
      have pivot := bounded (j-1) (j-1) (by omega) (by omega)
      rw [show j-1+1=j by omega] at pivot
      have h := mul_le_mul pivot gram (abs_nonneg _) ((abs_nonneg _).trans pivot)
      simpa only [abs_mul,pow_succ] using h
    have product := power_digits _ (j+1) productBound
    have finalValue : Digits (heap (.nu (j-1) (j-1))*heap (.gram i j)-Initializer64.sigma i j heap)
        (determinantDigits (j+1)) := by
      have h := power_digits _ (j+1) result
      simpa only [Initializer64.schurCell_value_int,if_neg zero] using h
    have nuFrame := Initializer64.sigmaRun_frame i j heap (.nu (j-1) (j-1)) (by intro k;simp)
    have gramFrame := Initializer64.sigmaRun_frame i j heap (.gram i j) (by intro k;simp)
    have finish : Profiles
        [(.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j),⟨determinantDigits j,3,0⟩),
         (.sub (.wide 2) (.wide 1) (.wide 0),⟨determinantDigits (j+1),sigmaDigits (j-1),0⟩),
         (.copy (.nu i j) (.wide 2),⟨determinantDigits (j+1),0,0⟩)] (sigmaRun i j heap) := by
      simp only [Profiles,Profile]
      refine ⟨⟨?_,?_⟩,?_,?_,True.intro⟩
      · simpa only [nuFrame] using prior
      · simpa only [gramFrame] using gramDigits
      · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result,nuFrame,gramFrame]
          using And.intro product run.2.2
      · simpa [executeCall,Initializer64.Call.target,Initializer64.Call.result,nuFrame,gramFrame,
          Initializer64.sigmaRun_accumulator] using finalValue
    rw [schurCell,if_neg zero,profiles_append,profiles_append]
    simp only [calls_append,calls_flatMap,sigmaStep_calls,Initializer64.executeCalls_append]
    exact ⟨⟨⟨run.1,True.intro⟩,run.2.1⟩,finish⟩

end HermiteSVP.Lll.Initializer64Profiles
