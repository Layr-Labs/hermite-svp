import Submission.Rank4ReductionAbstract
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem SortedColumns.trans_le {k i j : Nat} {v : Columns4} (h : SortedColumns k v)
    (hij : i≤j) (hjk : j<k) : norm4 (v i)≤norm4 (v j) := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h' : i=j+1
    · subst i; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h j hjk)

theorem normalInsertion_sorted {k r : Nat} (hk4 : k≤4) (hr : 0<r) (hrk : r<k)
    {v : Columns4} {x : Vec4} (h : SortedColumns k v) (hx : norm4 x≤norm4 (v r)) :
    SortedColumns k (normalInsertion (setColumn v r x) r).2 := by
  intro j hj
  have hr3 : r≤3 := by omega
  have hj2 : j≤2 := by omega
  have h01 : 1<k → norm4 (v 0)≤norm4 (v 1) := h 0
  have h12 : 2<k → norm4 (v 1)≤norm4 (v 2) := h 1
  have h23 : 3<k → norm4 (v 2)≤norm4 (v 3) := h 2
  interval_cases r <;> interval_cases j
  all_goals
    simp only [normalInsertion,setColumn,swapColumns,Nat.reduceAdd,Nat.reduceEqDiff,ite_true,ite_false] at *
    split_ifs <;> simp only [Prod.snd,setColumn,swapColumns,Nat.reduceAdd,Nat.reduceEqDiff,ite_true,ite_false] at * <;> omega

theorem rankResidual_reduced {v : Columns4} {r : Nat} {i j l : Int} (hr : 0<r) (hr3 : r≤3)
    (h : ∀ a b c : Int, norm4 (rankResidual v r i j l)≤norm4 (rankResidual v r a b c)) :
    (∀ a, norm4 (rankResidual v r i j l)≤norm4 (residual1 (rankResidual v r i j l) (v 0) a)) ∧
    (2≤r → ∀ a b, norm4 (rankResidual v r i j l)≤norm4 (residual2 (rankResidual v r i j l) (v 0) (v 1) a b)) := by
  interval_cases r
  · have h' : ∀ a : Int, norm4 (residual1 (v 1) (v 0) i) ≤ norm4 (residual1 (v 1) (v 0) a) := by
      intro a
      simpa only [rankResidual,ite_true] using h a 0 0
    exact ⟨by simpa only [rankResidual,ite_true] using residual1_reduced h',by omega⟩
  · have h' : ∀ a b : Int, norm4 (residual2 (v 2) (v 0) (v 1) i j) ≤ norm4 (residual2 (v 2) (v 0) (v 1) a b) := by
      intro a b
      simpa only [rankResidual,Nat.reduceEqDiff,ite_false,ite_true] using h a b 0
    have hh := residual2_reduced h'
    simp only [rankResidual,Nat.reduceEqDiff,ite_false,ite_true]
    refine ⟨?_,fun _ => hh⟩
    intro a
    simpa [residual2,residual1,vadd,vsmul] using hh a 0
  · have h' : ∀ a b c : Int, norm4 (residual4 (v 3) (v 0) (v 1) (v 2) i j l) ≤ norm4 (residual4 (v 3) (v 0) (v 1) (v 2) a b c) := by
      intro a b c
      simpa only [rankResidual,Nat.reduceEqDiff,ite_false] using h a b c
    have hh := residual3_reduced h'
    simp only [rankResidual,Nat.reduceEqDiff,ite_false]
    refine ⟨?_,?_⟩
    · intro a
      simpa [residual4,residual1,vadd,vsmul] using hh a 0 0
    · intro _ a b
      simpa [residual4,residual2,vadd,vsmul] using hh a b 0

/-- After insertion, every column in the next active prefix is greedily
    reduced. The shifted former prefix columns need not satisfy this until
    they are visited again. -/
theorem normalInsertion_reduced {k r : Nat} (hk4 : k≤4) (hr : 0<r) (hrk : r<k)
    {v : Columns4} {x : Vec4} (red : prefixReduced v r) (pos : 0<norm4 x)
    (g : 2*|dot4 (v 0) x|≤norm4 (v 0))
    (hcvp : 2≤r → ∀ a b : Int, norm4 x≤norm4 (residual2 x (v 0) (v 1) a b))
    (order : SortedColumns k (normalInsertion (setColumn v r x) r).2) :
    prefixReduced (normalInsertion (setColumn v r x) r).2 ((normalInsertion (setColumn v r x) r).1+1) := by
  have hr3 : r≤3 := by omega
  have h01 := order 0 (by omega : 1<k)
  have h0 := red.1
  have h12 : 2≤r → 2*|dot4 (v 0) (v 1)|≤norm4 (v 0) := fun h => (red.2.1 h).2
  have h23 : 2<k → norm4 ((normalInsertion (setColumn v r x) r).2 1)≤norm4 ((normalInsertion (setColumn v r x) r).2 2) := order 1
  have h3 := red.2.2
  interval_cases r
  all_goals
    unfold prefixReduced
    simp only [normalInsertion,setColumn,swapColumns,Nat.reduceAdd,Nat.reduceEqDiff,ite_true,ite_false] at *
    split_ifs at * <;> simp only [Prod.fst,Prod.snd,setColumn,swapColumns,Nat.reduceEqDiff,ite_true,ite_false,Nat.reduceAdd,Nat.reduceLeDiff,true_implies,false_implies,and_true,true_and] at *
  all_goals
    try have h23' := h23 (by omega)
    repeat' constructor
    all_goals first | assumption | omega | tauto

theorem ReductionStep.sorted_next {k r q : Nat} {v v' w : Columns4}
    (h : ReductionStep k v v' w r q) : SortedColumns k w := by
  obtain ⟨i,j,l,eq,opt,cap⟩ := h.cvp
  have hh := normalInsertion_sorted h.kmax h.rank_pos h.rank_lt h.sorted cap
  rw [← eq,h.insertion] at hh
  exact hh

theorem ReductionStep.reduced_next {k r q : Nat} {v v' w : Columns4}
    (h : ReductionStep k v v' w r q) : prefixReduced w q := by
  obtain ⟨i,j,l,eq,opt,cap⟩ := h.cvp
  have ⟨min1,min2⟩ := rankResidual_reduced h.rank_pos (by have := h.kmax; have := h.rank_lt; omega) opt
  have pos := h.postpositive r h.rank_lt
  rw [eq,setColumn_same] at pos
  have hh := normalInsertion_reduced h.kmax h.rank_pos h.rank_lt h.reduced pos (min1_gauss min1) min2
  have order := h.sorted_next
  rw [← eq,h.insertion] at hh
  have hq : q-1+1=q := by have := h.next_pos; omega
  exact hq ▸ hh order

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionStep.sorted_next
#print axioms HermiteSVP.Rank4Research.ReductionStep.reduced_next
