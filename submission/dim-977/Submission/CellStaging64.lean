import Submission.CellPlan64

/-! The active LLL row uses larger cells during descending size reduction.
Staging and committing preserve exactly the native fields used by the reducer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellStaging64
open CellLayout64 CellHeap64 CellPlan64

def basis (i j : Nat) : Cell := ⟨.basis,1024*i+j⟩
def nu (i j : Nat) : Cell := ⟨.nu,1024*i+j⟩
def activeBasis (j : Nat) : Cell := ⟨.activeBasis,j⟩
def activeNu (j : Nat) : Cell := ⟨.activeNu,j⟩
def activeCell (k : Nat) : Initializer64.Cell → Cell
  | .basis i j => if i=k then activeBasis j else basis i j
  | .nu i j => if i=k then activeNu j else nu i j
  | cell => cell.toLayout
def activeProject (heap : Heap) (k : Nat) : Initializer64.Heap := fun cell => heap (activeCell k cell)

def stageStep (k j : Nat) : List Call := [.copy (activeBasis j) (basis k j),.copy (activeNu j) (nu k j)]
def stageCalls (k count : Nat) : List Call := (List.range count).flatMap (stageStep k)
def stage (heap : Heap) (k count : Nat) : Heap := executeCalls (stageCalls k count) heap
def commitStep (k j : Nat) : List Call := [.copy (basis k j) (activeBasis j),.copy (nu k j) (activeNu j)]
def commitCalls (k count : Nat) : List Call := (List.range count).flatMap (commitStep k)
def commit (heap : Heap) (k count : Nat) : Heap := executeCalls (commitCalls k count) heap

theorem stage_succ (heap : Heap) (k count : Nat) :
    stage heap k (count+1)=executeCalls (stageStep k count) (stage heap k count) := by
  simp only [stage,stageCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,executeCalls_append]

theorem stage_frame (heap : Heap) (k count : Nat) (cell : Cell)
    (notBasis : cell.kind≠.activeBasis) (notNu : cell.kind≠.activeNu) : stage heap k count cell=heap cell := by
  apply executeCalls_frame
  intro call member
  obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp member
  simp only [stageStep,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> intro equal
  · exact notBasis (congrArg Cell.kind equal)
  · exact notNu (congrArg Cell.kind equal)

theorem stage_basis (heap : Heap) (k count j : Nat) (inside : j<count) :
    stage heap k count (activeBasis j)=heap (basis k j) := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [stage_succ]
    by_cases same : j=count
    · subst j
      simp only [stageStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall,Call.target,Call.result,
        CellHeap64.assign,activeBasis,activeNu,Cell.mk.injEq,reduceCtorEq,and_true,ite_false,ite_true]
      exact stage_frame heap k count (basis k count) (by simp [basis,nu]) (by simp [basis,nu])
    · have before := ih j (by omega)
      simpa [stageStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,activeBasis,activeNu,same] using before

theorem stage_nu (heap : Heap) (k count j : Nat) (inside : j<count) :
    stage heap k count (activeNu j)=heap (nu k j) := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [stage_succ]
    by_cases same : j=count
    · subst j
      simp only [stageStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall,Call.target,Call.result,
        CellHeap64.assign,activeBasis,activeNu,nu,Cell.mk.injEq,reduceCtorEq,and_false,false_and,and_true,ite_false,ite_true]
      exact stage_frame heap k count (nu k count) (by simp [basis,nu]) (by simp [basis,nu])
    · have before := ih j (by omega)
      simpa [stageStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,activeBasis,activeNu,nu,same] using before

theorem stage_projection (heap : Heap) (n k : Nat) (cell : Initializer64.Cell)
    (relevant : Controller64.Relevant n cell) :
    activeProject (stage heap k n) k cell=project heap cell := by
  cases cell with
  | basis i j =>
    by_cases same : i=k
    · subst i
      simpa [activeProject,activeCell,project,Initializer64.Cell.toLayout,basis] using stage_basis heap k n j relevant.2
    · simp only [activeProject,activeCell,same,ite_false,project,Initializer64.Cell.toLayout]
      exact stage_frame heap k n (basis i j) (by simp [basis,nu]) (by simp [basis,nu])
  | nu i j =>
    by_cases same : i=k
    · subst i
      simpa [activeProject,activeCell,project,Initializer64.Cell.toLayout,nu] using stage_nu heap k n j (by change k < n ∧ j < k at relevant;omega)
    · simp only [activeProject,activeCell,same,ite_false,project,Initializer64.Cell.toLayout]
      exact stage_frame heap k n (nu i j) (by simp [basis,nu]) (by simp [basis,nu])
  | determinant i => exact stage_frame heap k n ⟨.determinant,i⟩ (by simp [basis,nu]) (by simp [basis,nu])
  | gram i j | wide i => contradiction

theorem stage_native {n : Nat} (heap : Heap) (k : Nat) (state : Core.State n n)
    (view : Controller64.NativeView (project heap) state) :
    Controller64.NativeView (activeProject (stage heap k n) k) state :=
  view.transfer _ _ _ (stage_projection heap n k)

theorem matrix_index_injective (i j k l : Nat) (jBound : j<1024) (lBound : l<1024)
    (same : 1024*i+j=1024*k+l) : i=k ∧ j=l := by omega

theorem commit_succ (heap : Heap) (k count : Nat) :
    commit heap k (count+1)=executeCalls (commitStep k count) (commit heap k count) := by
  simp only [commit,commitCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,executeCalls_append]

theorem commit_frame (heap : Heap) (k count : Nat) (cell : Cell)
    (notBasis : ∀j<count,cell≠basis k j) (notNu : ∀j<count,cell≠nu k j) : commit heap k count cell=heap cell := by
  apply executeCalls_frame
  intro call member
  obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp member
  have inside := List.mem_range.mp hj
  simp only [commitStep,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact notBasis j inside
  · exact notNu j inside

theorem commit_active_basis (heap : Heap) (k count j : Nat) : commit heap k count (activeBasis j)=heap (activeBasis j) :=
  commit_frame heap k count (activeBasis j) (by intros; simp [activeBasis,basis]) (by intros; simp [activeBasis,nu])
theorem commit_active_nu (heap : Heap) (k count j : Nat) : commit heap k count (activeNu j)=heap (activeNu j) :=
  commit_frame heap k count (activeNu j) (by intros; simp [activeNu,basis]) (by intros; simp [activeNu,nu])

theorem commit_basis (heap : Heap) (k count j : Nat) (inside : j<count) :
    commit heap k count (basis k j)=heap (activeBasis j) := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [commit_succ]
    by_cases same : j=count
    · subst j
      simp only [commitStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall,Call.target,Call.result,
        CellHeap64.assign,basis,nu,Cell.mk.injEq,reduceCtorEq,and_false,false_and,and_true,ite_false,ite_true]
      exact commit_active_basis heap k count count
    · have before := ih j (by omega)
      simpa [commitStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,basis,nu,same] using before

theorem commit_nu (heap : Heap) (k count j : Nat) (inside : j<count) :
    commit heap k count (nu k j)=heap (activeNu j) := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [commit_succ]
    by_cases same : j=count
    · subst j
      simp only [commitStep,executeCalls,List.foldl_cons,List.foldl_nil,executeCall,Call.target,Call.result,
        CellHeap64.assign,basis,nu,activeNu,Cell.mk.injEq,reduceCtorEq,and_false,false_and,and_true,ite_false,ite_true]
      exact commit_active_nu heap k count count
    · have before := ih j (by omega)
      simpa [commitStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,basis,nu,activeNu,same] using before

theorem commit_projection (heap : Heap) (n k : Nat) (small : n≤1024) (cell : Initializer64.Cell)
    (relevant : Controller64.Relevant n cell) :
    project (commit heap k n) cell=activeProject heap k cell := by
  cases cell with
  | basis i j =>
    by_cases same : i=k
    · subst i
      simpa [activeProject,activeCell,project,Initializer64.Cell.toLayout,basis] using commit_basis heap k n j relevant.2
    · simp only [activeProject,activeCell,same,ite_false,project,Initializer64.Cell.toLayout]
      apply commit_frame
      · intro l hl equal
        have indices : 1024*i+j=1024*k+l := congrArg Cell.index equal
        exact same (matrix_index_injective i j k l (by change i < n ∧ j < n at relevant;omega) (by omega) indices).1
      · intros; simp [basis,nu]
  | nu i j =>
    by_cases same : i=k
    · subst i
      simpa [activeProject,activeCell,project,Initializer64.Cell.toLayout,nu] using commit_nu heap k n j (by change k < n ∧ j < k at relevant;omega)
    · simp only [activeProject,activeCell,same,ite_false,project,Initializer64.Cell.toLayout]
      apply commit_frame
      · intros; simp [basis,nu]
      · intro l hl equal
        have indices : 1024*i+j=1024*k+l := congrArg Cell.index equal
        exact same (matrix_index_injective i j k l (by change i < n ∧ j < i at relevant;omega) (by omega) indices).1
  | determinant i =>
    apply commit_frame
    · intros; simp [basis,Initializer64.Cell.toLayout]
    · intros; simp [nu,Initializer64.Cell.toLayout]
  | gram i j | wide i => contradiction

theorem commit_native {n : Nat} (heap : Heap) (k : Nat) (small : n≤1024) (state : Core.State n n)
    (view : Controller64.NativeView (activeProject heap k) state) :
    Controller64.NativeView (project (commit heap k n)) state :=
  view.transfer _ _ _ (commit_projection heap n k small)

end HermiteSVP.Lll.CellStaging64
