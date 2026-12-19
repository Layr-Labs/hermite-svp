import Submission.CellStaging64

/-! The literal controller's arithmetic schedule for one descending LLL column.
Only the staged row changes; earlier rows and determinants remain fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellReduction64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

def wide (i : Nat) : Cell := ⟨.wide,i⟩
def determinant (i : Nat) : Cell := ⟨.determinant,i⟩
def quotient : Cell := ⟨.quotient,0⟩

def guardPlan (j : Nat) : List Call :=
  [.add (wide 0) (activeNu j) (activeNu j),.copy (wide 1) (wide 0),
   .abs (wide 1),.sub (wide 2) (determinant (j+1)) (wide 1)]
def quotientPlan (j : Nat) : List Call :=
  [.add (wide 1) (wide 0) (determinant (j+1)),.add (wide 2) (determinant (j+1)) (determinant (j+1)),
   .floor (wide 3) (wide 1) (wide 2),.copy quotient (wide 3)]
def basisStep (j l : Nat) : List Call :=
  [.mul (wide 0) quotient (basis j l),.sub (wide 1) (activeBasis l) (wide 0),.copy (activeBasis l) (wide 1)]
def nuStep (j l : Nat) : List Call :=
  [.mul (wide 0) quotient (nu j l),.sub (wide 1) (activeNu l) (wide 0),.copy (activeNu l) (wide 1)]
def pivotStep (j : Nat) : List Call :=
  [.mul (wide 0) quotient (determinant (j+1)),.sub (wide 1) (activeNu j) (wide 0),.copy (activeNu j) (wide 1)]
def basisPlan (n j : Nat) : List Call := (List.range n).flatMap (basisStep j)
def nuPlan (j : Nat) : List Call := (List.range j).flatMap (nuStep j)
def updatePlan (n j : Nat) : List Call := basisPlan n j++nuPlan j++pivotStep j
def takenPlan (n j : Nat) : List Call := quotientPlan j++updatePlan n j
def reducedColumn (heap : Heap) (n j : Nat) : Heap :=
  let checked := executeCalls (guardPlan j) heap
  if checked (wide 2)<0 then executeCalls (takenPlan n j) checked else checked

theorem guard_frame (heap : Heap) (j : Nat) (cell : Cell) (persistent : cell.kind≠.wide) :
    executeCalls (guardPlan j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [guardPlan,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> intro same <;> exact persistent (congrArg Cell.kind same)

theorem guard_sum (heap : Heap) (j : Nat) :
    executeCalls (guardPlan j) heap (wide 0)=heap (activeNu j)+heap (activeNu j) := by
  simp [guardPlan,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,activeNu,determinant]

theorem guard_difference (heap : Heap) (j : Nat) :
    executeCalls (guardPlan j) heap (wide 2)=heap (determinant (j+1))-|heap (activeNu j)+heap (activeNu j)| := by
  simp [guardPlan,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,activeNu,determinant]

theorem quotient_frame (heap : Heap) (j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notQuotient : cell≠quotient) :
    executeCalls (quotientPlan j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [quotientPlan,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notQuotient

theorem quotient_value (heap : Heap) (j : Nat) :
    executeCalls (quotientPlan j) heap quotient=
      (heap (wide 0)+heap (determinant (j+1)))/(heap (determinant (j+1))+heap (determinant (j+1))) := by
  simp [quotientPlan,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,quotient,determinant]

theorem basisStep_frame (heap : Heap) (j l : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : cell≠activeBasis l) :
    executeCalls (basisStep j l) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [basisStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notTarget

theorem basisStep_value (heap : Heap) (j l : Nat) :
    executeCalls (basisStep j l) heap (activeBasis l)=heap (activeBasis l)-heap quotient*heap (basis j l) := by
  simp [basisStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,quotient,activeBasis,basis]

theorem basisPlan_frame (heap : Heap) (count j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : ∀l<count,cell≠activeBasis l) :
    executeCalls (basisPlan count j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
  simp only [basisStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notTarget l (List.mem_range.mp hl)

theorem basisPlan_value (heap : Heap) (count j l : Nat) (inside : l<count) :
    executeCalls (basisPlan count j) heap (activeBasis l)=heap (activeBasis l)-heap quotient*heap (basis j l) := by
  induction count with
  | zero => omega
  | succ count ih =>
    have split : basisPlan (count+1) j=basisPlan count j++basisStep j count := by
      simp [basisPlan,List.range_succ,List.flatMap_append]
    rw [split,executeCalls_append]
    by_cases same : l=count
    · subst l
      rw [basisStep_value]
      rw [basisPlan_frame heap count j (activeBasis count) (by simp [activeBasis])
        (by intro l hl same;have equal:=congrArg Cell.index same;change count=l at equal;omega)]
      rw [basisPlan_frame heap count j quotient (by simp [quotient]) (by intros;simp [quotient,activeBasis])]
      rw [basisPlan_frame heap count j (basis j count) (by simp [basis]) (by intros;simp [basis,activeBasis])]
    · rw [basisStep_frame _ j count (activeBasis l) (by simp [activeBasis]) (by simpa [activeBasis] using same)]
      exact ih (by omega)

theorem nuStep_frame (heap : Heap) (j l : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : cell≠activeNu l) :
    executeCalls (nuStep j l) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [nuStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notTarget

theorem nuStep_value (heap : Heap) (j l : Nat) :
    executeCalls (nuStep j l) heap (activeNu l)=heap (activeNu l)-heap quotient*heap (nu j l) := by
  simp [nuStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,quotient,activeNu,nu]

theorem nuPrefix_frame (heap : Heap) (count j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : ∀l<count,cell≠activeNu l) :
    executeCalls ((List.range count).flatMap (nuStep j)) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
  simp only [nuStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notTarget l (List.mem_range.mp hl)

theorem nuPrefix_value (heap : Heap) (count j l : Nat) (inside : l<count) :
    executeCalls ((List.range count).flatMap (nuStep j)) heap (activeNu l)=
      heap (activeNu l)-heap quotient*heap (nu j l) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,executeCalls_append]
    by_cases same : l=count
    · subst l
      rw [nuStep_value]
      rw [nuPrefix_frame heap count j (activeNu count) (by simp [activeNu])
        (by intro l hl same;have equal:=congrArg Cell.index same;change count=l at equal;omega)]
      rw [nuPrefix_frame heap count j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu])]
      rw [nuPrefix_frame heap count j (nu j count) (by simp [nu]) (by intros;simp [nu,activeNu])]
    · rw [nuStep_frame _ j count (activeNu l) (by simp [activeNu]) (by simpa [activeNu] using same)]
      exact ih (by omega)

theorem pivot_frame (heap : Heap) (j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : cell≠activeNu j) :
    executeCalls (pivotStep j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [pivotStep,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · intro same;exact notWide (congrArg Cell.kind same)
  · intro same;exact notWide (congrArg Cell.kind same)
  · exact notTarget

theorem pivot_value (heap : Heap) (j : Nat) :
    executeCalls (pivotStep j) heap (activeNu j)=heap (activeNu j)-heap quotient*heap (determinant (j+1)) := by
  simp [pivotStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,quotient,activeNu,determinant]

theorem update_frame (heap : Heap) (n j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notBasis : cell.kind≠.activeBasis) (notNu : cell.kind≠.activeNu) :
    executeCalls (updatePlan n j) heap cell=heap cell := by
  rw [updatePlan,executeCalls_append,executeCalls_append]
  unfold nuPlan
  rw [pivot_frame _ j cell notWide (by intro same;exact notNu (congrArg Cell.kind same))]
  rw [nuPrefix_frame _ j j cell notWide (by intro l hl same;exact notNu (congrArg Cell.kind same))]
  exact basisPlan_frame heap n j cell notWide (by intro l hl same;exact notBasis (congrArg Cell.kind same))

theorem update_basis (heap : Heap) (n j l : Nat) (inside : l<n) :
    executeCalls (updatePlan n j) heap (activeBasis l)=heap (activeBasis l)-heap quotient*heap (basis j l) := by
  rw [updatePlan,executeCalls_append,executeCalls_append]
  unfold nuPlan
  rw [pivot_frame _ j (activeBasis l) (by simp [activeBasis]) (by simp [activeBasis,activeNu])]
  rw [nuPrefix_frame _ j j (activeBasis l) (by simp [activeBasis]) (by intros;simp [activeBasis,activeNu])]
  exact basisPlan_value heap n j l inside

theorem update_nu (heap : Heap) (n j l : Nat) :
    executeCalls (updatePlan n j) heap (activeNu l)=
      if l<j then heap (activeNu l)-heap quotient*heap (nu j l)
      else if l=j then heap (activeNu l)-heap quotient*heap (determinant (j+1)) else heap (activeNu l) := by
  rw [updatePlan,executeCalls_append,executeCalls_append]
  unfold nuPlan
  by_cases lower : l<j
  · rw [ite_eq_left lower]
    rw [pivot_frame _ j (activeNu l) (by simp [activeNu]) (by simp [activeNu];omega)]
    rw [nuPrefix_value _ j j l lower]
    rw [basisPlan_frame heap n j (activeNu l) (by simp [activeNu]) (by intros;simp [activeNu,activeBasis])]
    rw [basisPlan_frame heap n j quotient (by simp [quotient]) (by intros;simp [quotient,activeBasis])]
    rw [basisPlan_frame heap n j (nu j l) (by simp [nu]) (by intros;simp [nu,activeBasis])]
  · rw [ite_eq_right lower]
    by_cases same : l=j
    · subst l
      rw [ite_eq_left rfl,pivot_value]
      rw [nuPrefix_frame _ j j (activeNu j) (by simp [activeNu]) (by intro l hl;simp [activeNu];omega)]
      rw [nuPrefix_frame _ j j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu])]
      rw [nuPrefix_frame _ j j (determinant (j+1)) (by simp [determinant]) (by intros;simp [determinant,activeNu])]
      rw [basisPlan_frame heap n j (activeNu j) (by simp [activeNu]) (by intros;simp [activeNu,activeBasis])]
      rw [basisPlan_frame heap n j quotient (by simp [quotient]) (by intros;simp [quotient,activeBasis])]
      rw [basisPlan_frame heap n j (determinant (j+1)) (by simp [determinant]) (by intros;simp [determinant,activeBasis])]
    · rw [ite_eq_right same]
      rw [pivot_frame _ j (activeNu l) (by simp [activeNu]) (by simpa [activeNu] using same)]
      rw [nuPrefix_frame _ j j (activeNu l) (by simp [activeNu]) (by intro i hi;simp [activeNu];omega)]
      exact basisPlan_frame heap n j (activeNu l) (by simp [activeNu]) (by intros;simp [activeNu,activeBasis])

theorem active_persistent (n k : Nat) (cell : Initializer64.Cell) (relevant : Controller64.Relevant n cell) :
    (activeCell k cell).kind≠.wide ∧ activeCell k cell≠quotient := by
  cases cell <;> simp_all [Controller64.Relevant,activeCell,basis,nu,activeBasis,activeNu,Initializer64.Cell.toLayout,quotient]
  all_goals split <;> simp_all

theorem guard_projection (heap : Heap) (n k j : Nat) (cell : Initializer64.Cell)
    (relevant : Controller64.Relevant n cell) :
    activeProject (executeCalls (guardPlan j) heap) k cell=activeProject heap k cell :=
  guard_frame heap j (activeCell k cell) (active_persistent n k cell relevant).1

theorem quotient_projection (heap : Heap) (n k j : Nat) (cell : Initializer64.Cell)
    (relevant : Controller64.Relevant n cell) :
    activeProject (executeCalls (quotientPlan j) heap) k cell=activeProject heap k cell :=
  quotient_frame heap j (activeCell k cell) (active_persistent n k cell relevant).1 (active_persistent n k cell relevant).2

theorem guard_taken (heap : Heap) (k j : Nat) (nonnegative : 0≤heap (determinant (j+1))) :
    executeCalls (guardPlan j) heap (wide 2)<0 ↔ Controller64.reduceGuard (activeProject heap k) k j=true := by
  rw [guard_difference]
  have nonnegative' : 0≤heap ⟨.determinant,j+1⟩ := nonnegative
  simp [Controller64.reduceGuard,activeProject,activeCell,Initializer64.Cell.toLayout,
    determinant,abs_of_nonneg nonnegative',sub_lt_zero]

def prepared (heap : Heap) (j : Nat) : Heap := executeCalls (quotientPlan j) (executeCalls (guardPlan j) heap)
theorem prepared_frame (heap : Heap) (j : Nat) (cell : Cell)
    (notWide : cell.kind≠.wide) (notQuotient : cell≠quotient) : prepared heap j cell=heap cell := by
  rw [prepared,quotient_frame _ j cell notWide notQuotient,guard_frame heap j cell notWide]

theorem prepared_quotient (heap : Heap) (k j : Nat) (nonnegative : 0≤heap (determinant (j+1))) :
    prepared heap j quotient=Controller64.quotient (activeProject (prepared heap j) k) k j := by
  rw [prepared,quotient_value,guard_sum]
  rw [guard_frame heap j (determinant (j+1)) (by simp [determinant])]
  change _=Controller64.quotient (activeProject (prepared heap j) k) k j
  simp only [Controller64.quotient,activeProject,activeCell,ite_eq_left rfl,Initializer64.Cell.toLayout]
  change _=(prepared heap j (activeNu j)+prepared heap j (activeNu j)+prepared heap j (determinant (j+1))).fdiv
    (prepared heap j (determinant (j+1))+prepared heap j (determinant (j+1)))
  rw [prepared_frame heap j (activeNu j) (by simp [activeNu]) (by simp [activeNu,quotient]),
    prepared_frame heap j (determinant (j+1)) (by simp [determinant]) (by simp [determinant,quotient])]
  exact (Int.fdiv_eq_ediv_of_nonneg _ (by omega)).symm

theorem update_projection (heap : Heap) (n k j : Nat) (before : j<k)
    (qeq : heap quotient=Controller64.quotient (activeProject heap k) k j)
    (cell : Initializer64.Cell) (relevant : Controller64.Relevant n cell) :
    activeProject (executeCalls (updatePlan n j) heap) k cell=
      Controller64.reducedHeap (activeProject heap k) n k j cell := by
  have apart : j≠k := by omega
  cases cell with
  | basis i l =>
    by_cases same : i=k
    · subst i
      have result := update_basis heap n j l relevant.2
      simpa [activeProject,activeCell,Controller64.reducedHeap,apart,relevant.2,qeq] using result
    · simp only [activeProject,activeCell,same,ite_false,Controller64.reducedHeap,false_and]
      exact update_frame heap n j (basis i l) (by simp [basis]) (by simp [basis]) (by simp [basis])
  | nu i l =>
    by_cases same : i=k
    · subst i
      have result := update_nu heap n j l
      simpa [activeProject,activeCell,Controller64.reducedHeap,apart,qeq,Initializer64.Cell.toLayout,determinant] using result
    · simp only [activeProject,activeCell,same,ite_false,Controller64.reducedHeap]
      exact update_frame heap n j (nu i l) (by simp [nu]) (by simp [nu]) (by simp [nu])
  | determinant i => exact update_frame heap n j ⟨.determinant,i⟩ (by simp) (by simp) (by simp)
  | gram i l | wide i => contradiction

theorem reducedColumn_native {n : Nat} (heap : Heap) (state : Core.State n n) (j k : Fin n)
    (view : Controller64.NativeView (activeProject heap k.val) state) (before : j.val<k.val) :
    Controller64.NativeView (activeProject (reducedColumn heap n j.val) k.val)
      (state.sizeReduceColumn j k before) := by
  have nonnegative : 0≤heap (determinant (j.val+1)) := by
    have value := view.determinant ⟨j.val+1,by omega⟩
    change heap (determinant (j.val+1))=_ at value
    rw [value];exact Int.natCast_nonneg _
  have checkedView : Controller64.NativeView (activeProject (executeCalls (guardPlan j.val) heap) k.val) state :=
    view.transfer _ _ _ (guard_projection heap n k.val j.val)
  have checkedGuard := (checkedView.guard _ _ j k before).trans (view.guard _ _ j k before).symm
  by_cases take : executeCalls (guardPlan j.val) heap (wide 2)<0
  · have originalGuard := (guard_taken heap k.val j.val nonnegative).mp take
    have readyView : Controller64.NativeView (activeProject (prepared heap j.val) k.val) state :=
      checkedView.transfer _ _ _ (quotient_projection _ n k.val j.val)
    have readyGuard := (readyView.guard _ _ j k before).trans (view.guard _ _ j k before).symm
    have semantic := readyView.reducedColumn_view _ _ j k before
    simp only [Controller64.reducedColumn,readyGuard,originalGuard,ite_true] at semantic
    have transferred := semantic.transfer _ _ _
      (update_projection (prepared heap j.val) n k.val j.val before (prepared_quotient heap k.val j.val nonnegative))
    simpa only [reducedColumn,take,ite_true,takenPlan,executeCalls_append,prepared] using transferred
  · have originalGuard : Controller64.reduceGuard (activeProject heap k.val) k.val j.val=false := by
      apply Bool.eq_false_iff.mpr
      intro equal
      exact take ((guard_taken heap k.val j.val nonnegative).mpr equal)
    have semantic := checkedView.reducedColumn_view _ _ j k before
    simp only [Controller64.reducedColumn,checkedGuard,originalGuard,Bool.false_eq_true,ite_false] at semantic
    simpa only [reducedColumn,take,ite_false] using semantic

end HermiteSVP.Lll.CellReduction64
