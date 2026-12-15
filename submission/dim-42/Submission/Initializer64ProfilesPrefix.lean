import Submission.Initializer64ProfilesSchur
import Submission.Initializer64ProfilesGram
import Submission.Initializer64ProfilesFinish

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64 Hex.GramSchmidt.Int
open Initializer64Safety (canonical_bound_all schurPrefix_gram schurPrefix_step current_absent_after)
open CellSafety64 (Digits)

def schurSteps (entries : List (Nat×Nat)) : Annotated := entries.flatMap (fun entry => schurCell entry.1 entry.2)
theorem schurSteps_calls (entries : List (Nat×Nat)) : calls (schurSteps entries)=Initializer64.schurSteps entries := by
  simp only [schurSteps,calls_flatMap,schurCell_calls]
  rfl
theorem schurPlan_entries (n : Nat) : schurPlan n=zeroNu n++schurSteps (schurEntries n) := by
  simp [schurPlan,schurSteps,schurEntries,List.flatMap_assoc,List.flatMap_map,Function.comp_def]

theorem schurPrefix_cell_profile {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 64) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) (before after : List (Nat×Nat)) (i j : Nat)
    (split : before++(i,j)::after=schurEntries n) :
    Profiles (schurCell i j) (schurPrefixHeap before n heap) := by
  have active := schurEntries_bounds n i j (by rw [← split];simp)
  apply schurCell_profile i j _ (by omega) active.2
  · intro r c hr hc
    rw [schurPrefix_coefficient_source heap basis gram before after i j r c split hr hc]
    exact canonical_bound_all basis small bounded independent r c (by omega) (by omega)
  · intro p hp
    rw [schurPrefix_diagonal_source heap basis gram before after i j p split hp,
      TargetSchurBounds.canonical_diagonal basis p (by omega)]
    exact ((TargetBounds.Boundary.initial basis small bounded independent).determinant ⟨p+1,by omega⟩).1
  · rw [← grid_entry Cell.gram n i j (schurPrefixHeap before n heap) active.1 (by omega),schurPrefix_gram,gram]
    exact TargetBounds.initial_gram_entry basis small bounded i j
  · have stepSplit : (before++[(i,j)])++after=schurEntries n := by simpa only [List.append_assoc,List.singleton_append] using split
    have source := schurPrefix_canonical n (before++[(i,j)]) after stepSplit heap _
      (schurPlan_source heap basis gram) i j active.1 (by omega) (current_absent_after n before after i j split)
    rw [schurPrefix_step] at source
    rw [source]
    exact canonical_bound_all basis small bounded independent i j active.1 (by omega)

theorem schurSuffix_profile {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 64) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) (after before : List (Nat×Nat))
    (split : before++after=schurEntries n) :
    Profiles (schurSteps after) (schurPrefixHeap before n heap) := by
  induction after generalizing before with
  | nil => trivial
  | cons entry after ih =>
    rcases entry with ⟨i,j⟩
    have first := schurPrefix_cell_profile heap basis small bounded independent gram before after i j split
    have nextSplit : (before++[(i,j)])++after=schurEntries n := by simpa only [List.append_assoc,List.singleton_append] using split
    have rest := ih (before++[(i,j)]) nextSplit
    rw [schurPrefix_step] at rest
    change Profiles (schurCell i j++schurSteps after) _
    rw [profiles_append,schurCell_calls]
    exact ⟨first,rest⟩

theorem schurPlan_profile {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 64) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) : Profiles (schurPlan n) heap := by
  rw [schurPlan_entries,profiles_append,zeroNu_calls]
  refine ⟨zeroNu_profile n heap,?_⟩
  simpa [schurPrefixHeap,Initializer64.schurSteps,executeCalls] using
    schurSuffix_profile heap basis small bounded independent gram (schurEntries n) [] (by simp)

theorem plan_profile {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 64) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : StoresBasis heap basis) : Profiles (plan n) heap := by
  have entries : Initializer64Safety.BasisBound n heap := by
    intro i j hi hj
    rw [stored ⟨i,hi⟩ ⟨j,hj⟩]
    rw [← Int.natCast_natAbs]
    exact_mod_cast bounded ⟨i,hi⟩ ⟨j,hj⟩
  have grams := gramPlan_source heap basis stored
  have schur := schurPlan_source _ basis grams
  rw [plan,profiles_append,profiles_append]
  simp only [calls_append,gramPlan_calls,schurPlan_calls,executeCalls_append]
  refine ⟨⟨gramPlan_profile n heap small entries,schurPlan_profile _ basis small bounded independent grams⟩,?_⟩
  apply determinantPlan_profile
  intro i hi
  rw [← grid_entry Cell.nu n i i (executeCalls (Initializer64.schurPlan n) (executeCalls (Initializer64.gramPlan n) heap)) hi hi,schur]
  exact power_digits _ _ (canonical_bound_all basis small bounded independent i i hi hi)

theorem physical_profile {n : Nat} (values : CellHeap64.Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 64) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : StoresBasis (CellPlan64.project values) basis) :
    CellProfileCost64.Profiles (lift (plan n)) values :=
  profiles_lift (plan n) (CellPlan64.project values) values (CellPlan64.project_refl values)
    (plan_profile _ basis small bounded independent stored)
    (by rw [plan_calls];exact Initializer64.plan_allocated n small)

end HermiteSVP.Lll.Initializer64Profiles
