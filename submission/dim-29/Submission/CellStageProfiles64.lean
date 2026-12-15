import Submission.CellProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64
open CellSafety64 (Digits)

def stageAnnotations (k count : Nat) : Annotated := (List.range count).flatMap
  (fun l => [(.copy (activeBasis l) (basis k l),⟨2,0,0⟩),(.copy (activeNu l) (nu k l),⟨141,0,0⟩)])
def commitAnnotations (k count : Nat) : Annotated := (List.range count).flatMap
  (fun l => [(.copy (basis k l) (activeBasis l),⟨2,0,0⟩),(.copy (nu k l) (activeNu l),⟨141,0,0⟩)])

theorem stageAnnotations_calls (k count : Nat) : calls (stageAnnotations k count)=stageCalls k count := by
  simp only [stageAnnotations,calls,List.map_flatMap];rfl

theorem commitAnnotations_calls (k count : Nat) : calls (commitAnnotations k count)=commitCalls k count := by
  simp only [commitAnnotations,calls,List.map_flatMap];rfl

theorem stage_profiles (values : Heap) (k count : Nat)
    (basisDigits : ∀l,l < count → Digits (values (basis k l)) 2)
    (nuDigits : ∀l,l < count → Digits (values (nu k l)) 141) : Profiles (stageAnnotations k count) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by intro l hl;exact basisDigits l (by omega)) (by intro l hl;exact nuDigits l (by omega))
    rw [stageAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (stageAnnotations k count) values ∧ Profiles _ (executeCalls (calls (stageAnnotations k count)) values)
    rw [stageAnnotations_calls]
    refine ⟨initial,?_,?_,True.intro⟩
    · change Digits (stage values k count (basis k count)) 2
      rw [stage_frame values k count (basis k count) (by simp [basis]) (by simp [basis])]
      exact basisDigits count (by omega)
    · change Digits (executeCall (stage values k count) (.copy (activeBasis count) (basis k count)) (nu k count)) 141
      rw [executeCall_frame _ (.copy (activeBasis count) (basis k count)) (nu k count) (by simp [Call.target,nu,activeBasis])]
      rw [stage_frame values k count (nu k count) (by simp [nu]) (by simp [nu])]
      exact nuDigits count (by omega)

theorem commit_profiles (values : Heap) (k count : Nat)
    (basisDigits : ∀l,l < count → Digits (values (activeBasis l)) 2)
    (nuDigits : ∀l,l < count → Digits (values (activeNu l)) 141) : Profiles (commitAnnotations k count) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by intro l hl;exact basisDigits l (by omega)) (by intro l hl;exact nuDigits l (by omega))
    rw [commitAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (commitAnnotations k count) values ∧ Profiles _ (executeCalls (calls (commitAnnotations k count)) values)
    rw [commitAnnotations_calls]
    refine ⟨initial,?_,?_,True.intro⟩
    · change Digits (commit values k count (activeBasis count)) 2
      rw [commit_active_basis];exact basisDigits count (by omega)
    · change Digits (executeCall (commit values k count) (.copy (basis k count) (activeBasis count)) (activeNu count)) 141
      rw [executeCall_frame _ (.copy (basis k count) (activeBasis count)) (activeNu count) (by simp [Call.target,basis,activeNu])]
      rw [commit_active_nu];exact nuDigits count (by omega)

theorem stage_core (k count : Nat) : coreCost (stageAnnotations k count)=0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [stageAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,coreCost_append]
    change coreCost (stageAnnotations k count)+0=0
    omega

theorem commit_core (k count : Nat) : coreCost (commitAnnotations k count)=0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [commitAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,coreCost_append]
    change coreCost (commitAnnotations k count)+0=0
    omega

end HermiteSVP.Lll.CellProfileCost64
