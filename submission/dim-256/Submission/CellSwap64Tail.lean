import Submission.CellSwap64Plan

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 16384
set_option Elab.async false
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

private theorem executeCall_apply (heap : Heap) (call : Call) (cell : Cell) :
    executeCall heap call cell=if cell=call.target then call.result heap else heap cell := rfl

def previousResult (heap : Heap) (k i : Nat) : Int :=
  (heap (saved 0)*heap (nu i k)+heap (saved 3)*heap (nu i (k-1)))/heap (saved 1)
def currentResult (heap : Heap) (k i : Nat) : Int :=
  (heap (saved 2)*heap (nu i (k-1))-heap (saved 3)*heap (nu i k))/heap (saved 1)

theorem tailStep_previous (heap : Heap) (k i : Nat) (positive : 0<k) :
    executeCalls (tailStep k i) heap (nu i (k-1))=previousResult heap k i := by
  have different : 1024*i+(k-1)≠1024*i+k := by omega
  simp only [tailStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall_apply,Call.target,Call.result,
    saved,wide,nu,previousResult,Cell.mk.injEq,reduceCtorEq,true_and,false_and,and_false,
    Nat.reduceEqDiff,ite_true,ite_false,different,Ne.symm different]

theorem tailStep_current (heap : Heap) (k i : Nat) (positive : 0<k) :
    executeCalls (tailStep k i) heap (nu i k)=currentResult heap k i := by
  have different : 1024*i+(k-1)≠1024*i+k := by omega
  simp only [tailStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall_apply,Call.target,Call.result,
    saved,wide,nu,currentResult,Cell.mk.injEq,reduceCtorEq,true_and,false_and,and_false,
    Nat.reduceEqDiff,ite_true,ite_false,different,Ne.symm different]

theorem tailStep_frame (heap : Heap) (k i : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notSave : cell≠saved 5)
    (notPrevious : cell≠nu i (k-1)) (notCurrent : cell≠nu i k) :
    executeCalls (tailStep k i) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [tailStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
  | exact notSave
  | exact notPrevious
  | exact notCurrent
  | intro equal;exact notWide (congrArg Cell.kind equal)

theorem tailStep_nu (heap : Heap) (k row i j : Nat) (positive : 0<k) (small : k<1024) (column : j<1024) :
    executeCalls (tailStep k row) heap (nu i j)=
      if i=row ∧ j=k-1 then previousResult heap k i
      else if i=row ∧ j=k then currentResult heap k i else heap (nu i j) := by
  by_cases previous : i=row ∧ j=k-1
  · rcases previous with ⟨previousRow,previousColumn⟩
    subst i
    subst j
    rw [if_pos ⟨rfl,rfl⟩]
    exact tailStep_previous heap k row positive
  · by_cases current : i=row ∧ j=k
    · rcases current with ⟨currentRow,currentColumn⟩
      subst i
      subst j
      rw [if_neg previous,if_pos ⟨rfl,rfl⟩]
      exact tailStep_current heap k row positive
    · rw [if_neg previous,if_neg current]
      apply tailStep_frame
      · simp [nu]
      · simp [nu,saved]
      · intro equal
        have indices := congrArg Cell.index equal
        exact previous (matrix_index_injective i j row (k-1) column (by omega) indices)
      · intro equal
        have indices := congrArg Cell.index equal
        exact current (matrix_index_injective i j row k column small indices)

def tailPrefix (heap : Heap) (k count : Nat) : Heap :=
  executeCalls ((List.range' (k+1) count).flatMap (tailStep k)) heap

theorem tailPrefix_succ (heap : Heap) (k count : Nat) :
    tailPrefix heap k (count+1)=executeCalls (tailStep k (k+1+count)) (tailPrefix heap k count) := by
  simp only [tailPrefix,List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,executeCalls_append]

theorem tailPrefix_frame (heap : Heap) (k count : Nat) (cell : Cell)
    (notNu : cell.kind≠.nu) (notWide : cell.kind≠.wide) (notSave : cell≠saved 5) :
    tailPrefix heap k count cell=heap cell := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [tailPrefix_succ,tailStep_frame,ih]
    · exact notWide
    · exact notSave
    · intro equal;exact notNu (congrArg Cell.kind equal)
    · intro equal;exact notNu (congrArg Cell.kind equal)

theorem tailPrefix_saved (heap : Heap) (k count slot : Nat) (apart : slot≠5) :
    tailPrefix heap k count (saved slot)=heap (saved slot) :=
  tailPrefix_frame heap k count (saved slot) (by simp [saved]) (by simp [saved]) (by simpa [saved])

theorem tailPrefix_nu (heap : Heap) (k count i j : Nat) (positive : 0<k) (small : k<1024) (column : j<1024) :
    tailPrefix heap k count (nu i j)=
      if k < i ∧ i < k+1+count ∧ j=k-1 then previousResult heap k i
      else if k < i ∧ i < k+1+count ∧ j=k then currentResult heap k i else heap (nu i j) := by
  induction count generalizing i j with
  | zero =>
    change heap (nu i j)=_
    rw [if_neg (by omega),if_neg (by omega)]
  | succ count ih =>
    rw [tailPrefix_succ,tailStep_nu _ _ _ _ _ positive small column]
    by_cases same : i=k+1+count
    · subst i
      have untouched (col : Nat) (bound : col<1024) :
          tailPrefix heap k count (nu (k+1+count) col)=heap (nu (k+1+count) col) := by
        rw [ih _ col bound,if_neg (by omega),if_neg (by omega)]
      have oldPrevious : previousResult (tailPrefix heap k count) k (k+1+count)=previousResult heap k (k+1+count) := by
        simp only [previousResult,tailPrefix_saved _ _ _ 0 (by decide),tailPrefix_saved _ _ _ 3 (by decide),
          tailPrefix_saved _ _ _ 1 (by decide),untouched k small,untouched (k-1) (by omega)]
      have oldCurrent : currentResult (tailPrefix heap k count) k (k+1+count)=currentResult heap k (k+1+count) := by
        simp only [currentResult,tailPrefix_saved _ _ _ 2 (by decide),tailPrefix_saved _ _ _ 3 (by decide),
          tailPrefix_saved _ _ _ 1 (by decide),untouched k small,untouched (k-1) (by omega)]
      rw [oldPrevious,oldCurrent,untouched j column]
      have lower : k<k+1+count := by omega
      have upper : k+1+count<k+1+(count+1) := by omega
      simp only [lower,upper,true_and]
    · rw [if_neg (by tauto),if_neg (by tauto),ih i j column]
      split_ifs <;> first | rfl | omega

theorem tails_nu (heap : Heap) (n k i j : Nat) (positive : 0<k) (inside : k<n) (small : n≤1024) (column : j<1024) :
    tails heap n k (nu i j)=
      if k < i ∧ i < n ∧ j=k-1 then previousResult heap k i
      else if k < i ∧ i < n ∧ j=k then currentResult heap k i else heap (nu i j) := by
  have endpoint : k+1+(n-(k+1))=n := by omega
  simpa only [endpoint,tailPrefix,tails,tailCalls] using tailPrefix_nu heap k (n-(k+1)) i j positive (by omega) column

theorem tails_frame (heap : Heap) (n k : Nat) (cell : Cell)
    (notNu : cell.kind≠.nu) (notWide : cell.kind≠.wide) (notSave : cell≠saved 5) :
    tails heap n k cell=heap cell :=
  tailPrefix_frame heap k (n-(k+1)) cell notNu notWide notSave

end HermiteSVP.Lll.CellSwap64
