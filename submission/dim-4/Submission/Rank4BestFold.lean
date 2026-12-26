import Submission.Rank4CvpGram
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def threeRecords (p : LeafContext) (j : Word) : List BestRecord :=
  [paramCandidate p j,paramCandidate p (j+1#64),paramCandidate p (j+2#64)]

def nineRecords (p : ThirdContext) (i q0 q1 q2 : Word) : List BestRecord :=
  threeRecords (p.leaf i) (q0-1#64)++threeRecords (p.leaf (i+1#64)) (q1-1#64)++threeRecords (p.leaf (i+2#64)) (q2-1#64)

theorem nineBest_fold (old : BestRecord) (p : ThirdContext) (i q0 q1 q2 : Word) :
    nineBest old p i q0 q1 q2 = (nineRecords p i q0 q1 q2).foldl bestChoose old := by
  simp only [nineBest,nineRecords,threeBest,threeRecords,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]

theorem bestChoose_mem (a b : BestRecord) : bestChoose a b = a ∨ bestChoose a b = b := by
  unfold bestChoose
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem bestFold_mem (xs : List BestRecord) (old : BestRecord) : xs.foldl bestChoose old ∈ old::xs := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    have h := ih (bestChoose old x)
    simp only [List.foldl_cons,List.mem_cons] at h ⊢
    rcases h with h|h
    · rcases bestChoose_mem old x with h'|h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr h)

theorem bestFold_le (xs : List BestRecord) (old : BestRecord) :
    (xs.foldl bestChoose old).cost.toInt ≤ old.cost.toInt ∧
      ∀ x ∈ xs, (xs.foldl bestChoose old).cost.toInt ≤ x.cost.toInt := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := ih (bestChoose old x)
    rw [bestChoose_cost] at ha
    simp only [List.foldl_cons]
    refine ⟨ha.trans (min_le_left _ _),?_⟩
    intro b hb'
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl|hb'
    · exact ha.trans (min_le_right _ _)
    · exact hb b hb'

/-- The actual nine-leaf fold returns a genuine candidate (or the initial
    zero combination), with cost no larger than every enumerated leaf. -/
theorem nineBest_minimal (old : BestRecord) (p : ThirdContext) (i q0 q1 q2 : Word) :
    let xs := nineRecords p i q0 q1 q2
    let v := nineBest old p i q0 q1 q2
    v ∈ old::xs ∧ v.cost.toInt ≤ old.cost.toInt ∧ ∀ x ∈ xs, v.cost.toInt ≤ x.cost.toInt := by
  dsimp only
  rw [nineBest_fold]
  exact ⟨bestFold_mem _ _,bestFold_le _ _⟩


end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.nineBest_minimal
