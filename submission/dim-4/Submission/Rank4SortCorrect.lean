import Submission.Rank4SortLoop
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem norm_compare_at (v : Columns4) (j i : Nat) :
    norm4 (compareColumns v j i)=
      if i=j then min (norm4 (v j)) (norm4 (v (j+1))) else
      if i=j+1 then max (norm4 (v j)) (norm4 (v (j+1))) else norm4 (v i) := by
  by_cases h : i=j
  · subst i; rw [compare_left,if_pos rfl]
  · by_cases h' : i=j+1
    · subst i; rw [compare_right,if_neg (by omega),if_pos rfl]
    · rw [compare_other v h h',if_neg h,if_neg h']

def SortedColumns (k : Nat) (v : Columns4) : Prop :=
  ∀ i, i+1<k → norm4 (v i)≤norm4 (v (i+1))

/-- The finite bubble schedule is proved sorted, including ties,
    without assuming distinct input norms. -/
theorem bubble_sorted {k : Nat} (hk : 0<k) (hk4 : k≤4) (v : Columns4) :
    SortedColumns k (bubblePasses v k (k-1)) := by
  intro i hi
  have hi3 : i<3 := by omega
  interval_cases k <;> interval_cases i
  all_goals try omega
  all_goals simp only [bubblePasses,bubbleFrom,Nat.reduceSub,Nat.reduceAdd,norm_compare_at,
      Nat.reduceEqDiff,ite_true,ite_false] <;> omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.bubble_sorted
