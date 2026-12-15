import Submission.CellUpdateProfiles64
import Submission.CellGuardProfiles64
import Submission.CellProfileNativeBounds64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellOperationSafety64
open CellSafety64 (Digits)

def basisAnnotations (n j : Nat) : Annotated :=
  (List.range n).flatMap (fun l => updateAnnotations (activeBasis l) (basis j l) 2 74)
def nuAnnotations (count j : Nat) : Annotated :=
  (List.range count).flatMap (fun l => updateAnnotations (activeNu l) (nu j l) (TargetBudget.coefficientDigits l) 213)
def pivotAnnotations (j : Nat) : Annotated :=
  updateAnnotations (activeNu j) (determinant (j+1)) (TargetBudget.determinantDigits (j+1)) 213

theorem basisAnnotations_calls (n j : Nat) : calls (basisAnnotations n j)=basisPlan n j := by
  simp only [basisAnnotations,calls,List.map_flatMap,updateAnnotations]
  rfl

theorem nuAnnotations_calls (count j : Nat) : calls (nuAnnotations count j)=(List.range count).flatMap (nuStep j) := by
  simp only [nuAnnotations,calls,List.map_flatMap,updateAnnotations]
  rfl

theorem pivotAnnotations_calls (j : Nat) : calls (pivotAnnotations j)=pivotStep j := rfl

theorem basis_profiles (values : Heap) (n j count : Nat) (countBound : count ≤ n)
    (q : Digits (values quotient) 73)
    (source : ∀l,l < n → Digits (values (basis j l)) 2)
    (current : ∀l,l < n → Digits (values (activeBasis l)) 74) : Profiles (basisAnnotations count j) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega)
    let ready := executeCalls (basisPlan count j) values
    have qeq : ready quotient=values quotient := basisPlan_frame values count j quotient (by simp [quotient]) (by intros;simp [quotient,activeBasis])
    have seq : ready (basis j count)=values (basis j count) := basisPlan_frame values count j _ (by simp [basis]) (by intros;simp [basis,activeBasis])
    have teq : ready (activeBasis count)=values (activeBasis count) :=
      basisPlan_frame values count j _ (by simp [activeBasis]) (by intro l hl;simp [activeBasis];omega)
    have one := update_profiles ready (activeBasis count) (basis j count) 2 74
      (by simp [activeBasis]) (by simp [basis])
      (by rw [qeq];exact q) (by rw [seq];exact source count (by omega)) (by rw [teq];exact current count (by omega))
    rw [basisAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (basisAnnotations count j) values ∧ Profiles _ (executeCalls (calls (basisAnnotations count j)) values)
    rw [basisAnnotations_calls];exact ⟨initial,one⟩

theorem nu_profiles (values : Heap) (j count : Nat) (countBound : count ≤ j)
    (q : Digits (values quotient) 73)
    (source : ∀l,l < j → Digits (values (nu j l)) (TargetBudget.coefficientDigits l))
    (current : ∀l,l < j → Digits (values (activeNu l)) 213) : Profiles (nuAnnotations count j) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega)
    let ready := executeCalls ((List.range count).flatMap (nuStep j)) values
    have qeq : ready quotient=values quotient := nuPrefix_frame values count j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu])
    have seq : ready (nu j count)=values (nu j count) := nuPrefix_frame values count j _ (by simp [nu]) (by intros;simp [nu,activeNu])
    have teq : ready (activeNu count)=values (activeNu count) :=
      nuPrefix_frame values count j _ (by simp [activeNu]) (by intro l hl;simp [activeNu];omega)
    have one := update_profiles ready (activeNu count) (nu j count) (TargetBudget.coefficientDigits count) 213
      (by simp [activeNu]) (by simp [nu])
      (by rw [qeq];exact q) (by rw [seq];exact source count (by omega)) (by rw [teq];exact current count (by omega))
    rw [nuAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (nuAnnotations count j) values ∧ Profiles _ (executeCalls (calls (nuAnnotations count j)) values)
    rw [nuAnnotations_calls];exact ⟨initial,one⟩

def updateAllAnnotations (n j : Nat) : Annotated := basisAnnotations n j++nuAnnotations j j++pivotAnnotations j

theorem updateAllAnnotations_calls (n j : Nat) : calls (updateAllAnnotations n j)=updatePlan n j := by
  simp only [updateAllAnnotations,calls_append,basisAnnotations_calls,nuAnnotations_calls,pivotAnnotations_calls,updatePlan,nuPlan]

theorem updateAll_profiles (values : Heap) (n j : Nat)
    (q : Digits (values quotient) 73)
    (basisSource : ∀l,l < n → Digits (values (basis j l)) 2)
    (basisCurrent : ∀l,l < n → Digits (values (activeBasis l)) 74)
    (nuSource : ∀l,l < j → Digits (values (nu j l)) (TargetBudget.coefficientDigits l))
    (nuCurrent : ∀l,l ≤ j → Digits (values (activeNu l)) 213)
    (den : Digits (values (determinant (j+1))) (TargetBudget.determinantDigits (j+1))) :
    Profiles (updateAllAnnotations n j) values := by
  let afterBasis := executeCalls (basisPlan n j) values
  let afterNu := executeCalls (nuPlan j) afterBasis
  have fb (cell : Cell) (notWide : cell.kind≠.wide) (notActive : cell.kind≠.activeBasis) :
      afterBasis cell=values cell := basisPlan_frame values n j cell notWide
        (by intro l hl equal;exact notActive (congrArg Cell.kind equal))
  have qeq : afterBasis quotient=values quotient := fb _ (by simp [quotient]) (by simp [quotient])
  have aeq (l : Nat) : afterBasis (activeNu l)=values (activeNu l) := fb _ (by simp [activeNu]) (by simp [activeNu])
  have seq (l : Nat) : afterBasis (nu j l)=values (nu j l) := fb _ (by simp [nu]) (by simp [nu])
  have deq : afterBasis (determinant (j+1))=values (determinant (j+1)) := fb _ (by simp [determinant]) (by simp [determinant])
  have bProfile := basis_profiles values n j n (Nat.le_refl _) q basisSource basisCurrent
  have nProfile := nu_profiles afterBasis j j (Nat.le_refl _)
    (by rw [qeq];exact q) (by intro l hl;rw [seq];exact nuSource l hl)
    (by intro l hl;rw [aeq];exact nuCurrent l (by omega))
  have fq : afterNu quotient=values quotient := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu]),qeq]
  have fd : afterNu (determinant (j+1))=values (determinant (j+1)) := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j (determinant (j+1)) (by simp [determinant]) (by intros;simp [determinant,activeNu]),deq]
  have fa : afterNu (activeNu j)=values (activeNu j) := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j (activeNu j) (by simp [activeNu]) (by intro l hl;simp [activeNu];omega),aeq]
  have pivotProfile : Profiles (pivotAnnotations j) afterNu := update_profiles afterNu (activeNu j) (determinant (j+1))
    (TargetBudget.determinantDigits (j+1)) 213 (by simp [activeNu]) (by simp [determinant])
    (by rw [fq];exact q) (by rw [fd];exact den) (by rw [fa];exact nuCurrent j (Nat.le_refl _))
  rw [updateAllAnnotations,profiles_append,profiles_append,calls_append,executeCalls_append,basisAnnotations_calls,nuAnnotations_calls]
  exact ⟨⟨bProfile,nProfile⟩,pivotProfile⟩

end HermiteSVP.Lll.CellProfileCost64
