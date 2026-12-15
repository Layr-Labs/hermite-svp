import Submission.Initializer64Source

namespace HermiteSVP.Lll.Initializer64
open Hex.GramSchmidt.Int

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def schurEntries (n : Nat) : List (Nat×Nat) :=
  (List.range n).flatMap (fun row => (List.range (row+1)).map (fun col => (row,col)))
def schurSteps (entries : List (Nat×Nat)) : List Call :=
  entries.flatMap (fun entry => schurCell entry.1 entry.2)

theorem schurPlan_entries (n : Nat) :
    schurPlan n=zeroNu n++schurSteps (schurEntries n) := by
  simp [schurPlan,schurSteps,schurEntries,List.flatMap_assoc,List.flatMap_map,Function.comp_def]

theorem schurSteps_append (a b : List (Nat×Nat)) :
    schurSteps (a++b)=schurSteps a++schurSteps b := by simp [schurSteps]

theorem schurSteps_frame (entries : List (Nat×Nat)) (heap : Heap) (i j : Nat)
    (absent : (i,j)∉entries) :
    executeCalls (schurSteps entries) heap (.nu i j)=heap (.nu i j) := by
  induction entries generalizing heap with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨row,col⟩
    have different : (i,j)≠(row,col) := by simp only [List.mem_cons,not_or] at absent; exact absent.1
    have tail : (i,j)∉entries := by simp only [List.mem_cons,not_or] at absent; exact absent.2
    change executeCalls (schurCell row col++schurSteps entries) heap (.nu i j)=_
    rw [executeCalls_append,ih _ tail]
    apply schurCell_frame
    simpa [Cell.nu.injEq] using different

def schurPrefixHeap (entries : List (Nat×Nat)) (n : Nat) (heap : Heap) : Heap :=
  executeCalls (schurSteps entries) (executeCalls (zeroNu n) heap)

/-- A completed cell already has its final exact value whenever no later step overwrites it. -/
theorem schurPrefix_value (n : Nat) (before after : List (Nat×Nat))
    (split : before++after=schurEntries n) (heap : Heap) (i j : Nat)
    (complete : (i,j)∉after) :
    schurPrefixHeap before n heap (.nu i j)=executeCalls (schurPlan n) heap (.nu i j) := by
  rw [schurPlan_entries,executeCalls_append,← split,schurSteps_append,executeCalls_append]
  exact (schurSteps_frame after (schurPrefixHeap before n heap) i j complete).symm

/-- Transfer the canonical full-array correspondence to every completed partial cell. -/
theorem schurPrefix_canonical (n : Nat) (before after : List (Nat×Nat))
    (split : before++after=schurEntries n) (heap : Heap) (rows : Array (Array Int))
    (canonical : grid Cell.nu n (executeCalls (schurPlan n) heap)=rows)
    (i j : Nat) (hi : i < n) (hj : j < n) (complete : (i,j)∉after) :
    schurPrefixHeap before n heap (.nu i j)=getArrayEntry rows i j := by
  rw [schurPrefix_value n before after split heap i j complete,← canonical,
    grid_entry Cell.nu n i j _ hi hj]

def EntryBefore (a b : Nat×Nat) : Prop := a.1 < b.1 ∨ a.1=b.1 ∧ a.2 < b.2
instance (a b : Nat×Nat) : Decidable (EntryBefore a b) := by unfold EntryBefore;infer_instance

theorem schurEntries_bounds (n i j : Nat) (member : (i,j)∈schurEntries n) : i < n ∧ j ≤ i := by
  simpa [schurEntries,List.mem_flatMap] using member

theorem schurEntries_sorted (n : Nat) : (schurEntries n).Pairwise EntryBefore := by
  induction n with
  | zero => simp [schurEntries]
  | succ n ih =>
    have schedule : schurEntries (n+1)=schurEntries n++(List.range (n+1)).map (fun col => (n,col)) := by
      simp [schurEntries,List.range_succ,List.flatMap_append]
    rw [schedule,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · simpa [List.pairwise_map,EntryBefore] using (List.pairwise_lt_range (n:=n+1))
    · intro before beforeMem after afterMem
      rcases before with ⟨i,j⟩
      obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp afterMem
      exact Or.inl (schurEntries_bounds n i j beforeMem).1

theorem schurPrefix_before_absent (n : Nat) (before after : List (Nat×Nat)) (i j r c : Nat)
    (split : before++((i,j)::after)=schurEntries n) (earlier : EntryBefore (r,c) (i,j)) : (r,c)∉(i,j)::after := by
  have sorted : ((i,j)::after).Pairwise EntryBefore := by
    apply List.Pairwise.sublist (l₂:=schurEntries n) ?_ (schurEntries_sorted n)
    rw [← split];exact List.sublist_append_right _ _
  intro member
  rcases List.mem_cons.mp member with equal|tail
  · have eqs := Prod.mk.inj equal
    simp only [EntryBefore] at earlier
    omega
  · have order := (List.pairwise_cons.mp sorted).1 (r,c) tail
    simp only [EntryBefore] at order earlier
    omega

theorem schurPrefix_coefficient_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (gram : grid Cell.gram n heap=gramRows basis) (before after : List (Nat×Nat)) (i j r c : Nat)
    (split : before++((i,j)::after)=schurEntries n) (row : r ≤ i) (col : c < j) :
    schurPrefixHeap before n heap (.nu r c)=getArrayEntry (scaledCoeffRowsSchur basis) r c := by
  have active := schurEntries_bounds n i j (by rw [← split];simp)
  have earlier : EntryBefore (r,c) (i,j) := by unfold EntryBefore;omega
  exact schurPrefix_canonical n before ((i,j)::after) split heap _ (schurPlan_source heap basis gram)
    r c (by omega) (by omega) (schurPrefix_before_absent n before after i j r c split earlier)

theorem schurPrefix_earlier (n : Nat) (before after : List (Nat×Nat)) (i j p : Nat)
    (split : before++((i,j)::after)=schurEntries n) (hp : p < j) : (p,p)∉(i,j)::after := by
  have active := schurEntries_bounds n i j (by rw [← split];simp)
  have sorted : ((i,j)::after).Pairwise EntryBefore := by
    apply List.Pairwise.sublist (l₂:=schurEntries n) ?_ (schurEntries_sorted n)
    rw [← split];exact List.sublist_append_right _ _
  intro member
  rcases List.mem_cons.mp member with equal|tail
  · have eqs := Prod.mk.inj equal;omega
  · have order := (List.pairwise_cons.mp sorted).1 (p,p) tail
    simp only [EntryBefore] at order
    omega

theorem schurPrefix_diagonal_source {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (gram : grid Cell.gram n heap=gramRows basis) (before after : List (Nat×Nat)) (i j p : Nat)
    (split : before++((i,j)::after)=schurEntries n) (hp : p < j) :
    schurPrefixHeap before n heap (.nu p p)=getArrayEntry (scaledCoeffRowsSchur basis) p p := by
  have active := schurEntries_bounds n i j (by rw [← split];simp)
  exact schurPrefix_canonical n before ((i,j)::after) split heap _ (schurPlan_source heap basis gram)
    p p (by omega) (by omega) (schurPrefix_earlier n before after i j p split hp)
end HermiteSVP.Lll.Initializer64
