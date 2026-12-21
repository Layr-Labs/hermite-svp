import Submission.CellReductionSafety64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellStageSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReductionSafety64 CellStaging64
open CellSafety64 (Digits)

theorem stage_safe (values : Heap) (k count : Nat) (row : k < 1024) (small : count ≤ 1024)
    (basisDigits : ∀l,l < count → Digits (values (basis k l)) 19)
    (nuDigits : ∀l,l < count → Digits (values (nu k l)) 35137) : AllSafe (stageCalls k count) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have first := ih (by omega) (by intro l hl;exact basisDigits l (by omega)) (by intro l hl;exact nuDigits l (by omega))
    have bframe := stage_frame values k count (basis k count) (by simp [basis]) (by simp [basis])
    have nframe := stage_frame values k count (nu k count) (by simp [nu]) (by simp [nu])
    have b : Digits (stage values k count (basis k count)) 17618 := by
      rw [bframe];exact Initializer64Safety.digits_mono (basisDigits count (by omega)) (by decide)
    have nu' : Digits (stage values k count (nu k count)) 52737 := by
      rw [nframe];exact Initializer64Safety.digits_mono (nuDigits count (by omega)) (by decide)
    have second : AllSafe (stageStep k count) (stage values k count) := by
      simp only [stageStep,AllSafe]
      refine ⟨⟨activeBasis_placed count (by omega),basis_placed k count row (by omega),b⟩,⟨activeNu_placed count (by omega),nu_placed k count row (by omega),?_⟩,True.intro⟩
      simpa [executeCall,Call.target,Call.result,CellHeap64.assign,nu,activeBasis,activeNu,Kind.capacity] using nu'
    rw [stageCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafe_append]
    exact ⟨first,second⟩

theorem commit_safe (values : Heap) (k count : Nat) (row : k < 1024) (small : count ≤ 1024)
    (basisDigits : ∀l,l < count → Digits (values (activeBasis l)) 19)
    (nuDigits : ∀l,l < count → Digits (values (activeNu l)) 35137) : AllSafe (commitCalls k count) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have first := ih (by omega) (by intro l hl;exact basisDigits l (by omega)) (by intro l hl;exact nuDigits l (by omega))
    have b : Digits (commit values k count (activeBasis count)) 19 := by
      rw [commit_active_basis];exact basisDigits count (by omega)
    have nu' : Digits (commit values k count (activeNu count)) 35137 := by
      rw [commit_active_nu];exact nuDigits count (by omega)
    have second : AllSafe (commitStep k count) (commit values k count) := by
      simp only [commitStep,AllSafe]
      refine ⟨⟨basis_placed k count row (by omega),activeBasis_placed count (by omega),b⟩,⟨nu_placed k count row (by omega),activeNu_placed count (by omega),?_⟩,True.intro⟩
      simpa [executeCall,Call.target,Call.result,CellHeap64.assign,basis,activeNu,nu,Kind.capacity] using nu'
    rw [commitCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafe_append]
    exact ⟨first,second⟩

end HermiteSVP.Lll.CellStageSafety64
