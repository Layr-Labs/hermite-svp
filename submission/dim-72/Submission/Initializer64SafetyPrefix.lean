import Submission.Initializer64SafetySchur
import Submission.Initializer64SafetyFinish
import Submission.Initializer64SafetyGram

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.Initializer64Safety
open Initializer64 Hex.GramSchmidt.Int
open CellSafety64 (Digits)

theorem canonical_bound_all {n : Nat} (basis : Hex.Matrix Int n n) (small : n ≤ 256)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Nat) (row : i < n) (col : j < n) :
    |getArrayEntry (scaledCoeffRowsSchur basis) i j| ≤ TargetBounds.A^(j+1) := by
  by_cases below : j ≤ i
  · exact TargetSchurBounds.canonical_bound basis small bounded independent i j row below
  · have zero : getArrayEntry (scaledCoeffRowsSchur basis) i j=0 := by
      rw [← scaledCoeffs_entry_eq_getArrayEntry basis ⟨i,row⟩ ⟨j,col⟩]
      exact scaledCoeffs_upper basis i j row col (by omega)
    rw [zero,abs_zero]
    exact pow_nonneg (by norm_num [TargetBounds.A]) _

theorem canonical_digits {n : Nat} (basis : Hex.Matrix Int n n) (small : n ≤ 256)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Nat) (row : i < n) (col : j < n) :
    Digits (getArrayEntry (scaledCoeffRowsSchur basis) i j) 1345 := by
  have hdim := bounded.1
  have bound := canonical_bound_all basis small bounded independent i j row col
  have power : TargetBounds.A^(j+1) < (2:Int)^(32*1345) := by
    rw [TargetBounds.A,← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  exact digits_of_bits _ (32*1345) 1345 (by decide) (Nat.le_refl _) (bound.trans_lt power)

theorem schurSteps_gram (entries : List (Nat×Nat)) (n : Nat) (heap : Heap) :
    grid Cell.gram n (executeCalls (schurSteps entries) heap)=grid Cell.gram n heap := by
  induction entries generalizing heap with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨i,j⟩
    change grid Cell.gram n (executeCalls (schurCell i j++schurSteps entries) heap)=_
    rw [executeCalls_append,ih,schurCell_gram]

theorem schurPrefix_gram (entries : List (Nat×Nat)) (n : Nat) (heap : Heap) :
    grid Cell.gram n (schurPrefixHeap entries n heap)=grid Cell.gram n heap := by
  rw [schurPrefixHeap,schurSteps_gram,zeroNu_gram]

theorem schurPrefix_step (before : List (Nat×Nat)) (n i j : Nat) (heap : Heap) :
    schurPrefixHeap (before++[(i,j)]) n heap=executeCalls (schurCell i j) (schurPrefixHeap before n heap) := by
  simp [schurPrefixHeap,schurSteps,List.flatMap_append,executeCalls_append]

theorem current_absent_after (n : Nat) (before after : List (Nat×Nat)) (i j : Nat)
    (split : before++(i,j)::after=schurEntries n) : (i,j)∉after := by
  have sorted : ((i,j)::after).Pairwise EntryBefore := by
    apply List.Pairwise.sublist (l₂:=schurEntries n) ?_ (schurEntries_sorted n)
    rw [← split]
    exact List.sublist_append_right _ _
  intro member
  have impossible := (List.pairwise_cons.mp sorted).1 (i,j) member
  simp only [EntryBefore] at impossible
  omega

theorem schurPrefix_cell_safe {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 256) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) (before after : List (Nat×Nat)) (i j : Nat)
    (split : before++(i,j)::after=schurEntries n) :
    SafeCalls (schurCell i j) (schurPrefixHeap before n heap) := by
  have active := schurEntries_bounds n i j (by rw [← split];simp)
  have hdim := bounded.1
  apply schurCell_safe i j _ (by omega) active.2
  · intro r c hr hc
    rw [schurPrefix_coefficient_source heap basis gram before after i j r c split hr hc]
    exact canonical_bound_all basis small bounded independent r c (by omega) (by omega)
  · intro p hp
    rw [schurPrefix_diagonal_source heap basis gram before after i j p split hp,
      TargetSchurBounds.canonical_diagonal basis p (by omega)]
    exact ((TargetBounds.Boundary.initial basis small bounded independent).determinant ⟨p+1,by omega⟩).1
  · have bound : |schurPrefixHeap before n heap (.gram i j)| ≤ TargetBounds.A := by
      rw [← grid_entry Cell.gram n i j (schurPrefixHeap before n heap) active.1 (by omega),schurPrefix_gram,gram]
      exact TargetBounds.initial_gram_entry basis small bounded i j
    apply digits_of_bits _ 185 6 (by decide) (by decide)
    exact bound.trans_lt (by norm_num [TargetBounds.A])
  · have stepSplit : (before++[(i,j)])++after=schurEntries n := by simpa only [List.append_assoc,List.singleton_append] using split
    have source := schurPrefix_canonical n (before++[(i,j)]) after stepSplit heap _
      (schurPlan_source heap basis gram) i j active.1 (by omega) (current_absent_after n before after i j split)
    rw [schurPrefix_step] at source
    rw [source]
    exact canonical_digits basis small bounded independent i j active.1 (by omega)

theorem schurSuffix_safe {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 256) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) (after before : List (Nat×Nat))
    (split : before++after=schurEntries n) :
    SafeCalls (schurSteps after) (schurPrefixHeap before n heap) := by
  induction after generalizing before with
  | nil => trivial
  | cons entry after ih =>
    rcases entry with ⟨i,j⟩
    have first := schurPrefix_cell_safe heap basis small bounded independent gram before after i j split
    have nextSplit : (before++[(i,j)])++after=schurEntries n := by simpa only [List.append_assoc,List.singleton_append] using split
    have rest := ih (before++[(i,j)]) nextSplit
    rw [schurPrefix_step] at rest
    change SafeCalls (schurCell i j++schurSteps after) _
    exact (safe_append _ _ _).mpr ⟨first,rest⟩

theorem schurPlan_safe {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 256) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (gram : grid Cell.gram n heap=gramRows basis) : SafeCalls (schurPlan n) heap := by
  rw [schurPlan_entries,safe_append]
  refine ⟨zeroNu_safe n heap,?_⟩
  simpa [schurPrefixHeap,schurSteps,executeCalls] using
    schurSuffix_safe heap basis small bounded independent gram (schurEntries n) [] (by simp)

theorem plan_safe {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 256) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : StoresBasis heap basis) : SafeCalls (plan n) heap := by
  have entries : BasisBound n heap := by
    intro i j hi hj
    rw [stored ⟨i,hi⟩ ⟨j,hj⟩]
    rw [← Int.natCast_natAbs]
    exact_mod_cast (bounded.2.2 ⟨i,hi⟩ ⟨j,hj⟩).trans (by decide)
  have grams := gramPlan_source heap basis stored
  have schur := schurPlan_source _ basis grams
  rw [plan,safe_append,safe_append]
  refine ⟨⟨gramPlan_safe n heap bounded.1 entries,schurPlan_safe _ basis small bounded independent grams⟩,?_⟩
  rw [executeCalls_append]
  apply determinantPlan_safe
  intro i hi
  rw [← grid_entry Cell.nu n i i (executeCalls (schurPlan n) (executeCalls (gramPlan n) heap)) hi hi,schur]
  exact canonical_digits basis small bounded independent i i hi hi

end HermiteSVP.Lll.Initializer64Safety
