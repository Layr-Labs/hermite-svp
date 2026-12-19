import Submission.CellSwap64Plan

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

theorem coordinate_eq_iff (kind : Kind) (i j k l : Nat) (jBound : j<1024) (lBound : l<1024) :
    coordinate kind i j=coordinate kind k l ↔ i=k ∧ j=l := by
  constructor
  · intro equal
    exact matrix_index_injective i j k l jBound lBound (congrArg Cell.index equal)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem coordinate_rows_apart (kind : Kind) (k j : Nat) (positive : 0<k) :
    coordinate kind (k-1) j≠coordinate kind k j := by
  intro equal
  have indices : 1024*(k-1)+j=1024*k+j := congrArg Cell.index equal
  omega

theorem coordinate_wide_apart (kind : Kind) (i j : Nat) (notWide : kind≠.wide) :
    coordinate kind i j≠wide 0 := by
  intro equal
  exact notWide (congrArg Cell.kind equal)

theorem coordinateStep_value (heap : Heap) (kind : Kind) (k j : Nat)
    (positive : 0<k) (notWide : kind≠.wide) (cell : Cell) (apart : cell≠wide 0) :
    executeCalls (coordinateStep kind k j) heap cell=
      if cell=coordinate kind (k-1) j then heap (coordinate kind k j)
      else if cell=coordinate kind k j then heap (coordinate kind (k-1) j) else heap cell := by
  have leftWide := coordinate_wide_apart kind (k-1) j notWide
  have rightWide := coordinate_wide_apart kind k j notWide
  have different := coordinate_rows_apart kind k j positive
  by_cases first : cell=coordinate kind (k-1) j
  · subst cell
    simp [coordinateStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
      leftWide,rightWide,different,Ne.symm different,Ne.symm leftWide,Ne.symm rightWide]
  · by_cases second : cell=coordinate kind k j
    · subst cell
      simp [coordinateStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
        leftWide,rightWide,different,Ne.symm different,Ne.symm leftWide,Ne.symm rightWide]
    · simp [coordinateStep,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
        apart,first,second,leftWide,rightWide,different,Ne.symm different,Ne.symm leftWide,Ne.symm rightWide]

theorem coordinates_frame (heap : Heap) (kind : Kind) (k count : Nat) (cell : Cell)
    (notKind : cell.kind≠kind) (notWide : cell.kind≠.wide) : coordinates heap kind k count cell=heap cell := by
  apply executeCalls_frame
  intro call member
  obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp member
  simp only [coordinateStep,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl <;> intro equal
  · exact notWide (congrArg Cell.kind equal)
  · exact notKind (congrArg Cell.kind equal)
  · exact notKind (congrArg Cell.kind equal)

/-- Swapping any prefix of columns changes only the two selected rows. -/
theorem coordinates_value (heap : Heap) (kind : Kind) (k count i j : Nat)
    (positive : 0<k) (notWide : kind≠.wide) (small : count≤1024) (column : j<1024) :
    coordinates heap kind k count (coordinate kind i j)=
      if j<count ∧ i=k-1 then heap (coordinate kind k j)
      else if j<count ∧ i=k then heap (coordinate kind (k-1) j) else heap (coordinate kind i j) := by
  induction count generalizing i j with
  | zero => simp [coordinates,coordinateCalls,executeCalls]
  | succ count ih =>
    rw [coordinates_succ,coordinateStep_value _ kind k count positive notWide _ (coordinate_wide_apart kind i j notWide)]
    simp only [coordinate_eq_iff kind i j (k-1) count column (by omega),coordinate_eq_iff kind i j k count column (by omega)]
    have before : count≤1024 := by omega
    by_cases same : j=count
    · subst j
      by_cases first : i=k-1
      · rw [ite_eq_left ⟨first,rfl⟩,ih k count before (by omega)]
        simp only [Nat.lt_irrefl,false_and,ite_false,show count<count+1 by omega,true_and,first,ite_true]
      · rw [ite_eq_right (by simp [first])]
        by_cases second : i=k
        · rw [ite_eq_left ⟨second,rfl⟩,ih (k-1) count before (by omega)]
          simp only [Nat.lt_irrefl,false_and,ite_false,show count<count+1 by omega,true_and,first,second,ite_true,show k≠k-1 by omega]
        · rw [ite_eq_right (by simp [second]),ih i count before (by omega)]
          simp only [Nat.lt_irrefl,false_and,ite_false,show count<count+1 by omega,true_and,first,second]
    · rw [ite_eq_right (by simp [same]),ite_eq_right (by simp [same]),ih i j before column]
      have membership : (j<count+1) ↔ j<count := by omega
      simp only [membership]

end HermiteSVP.Lll.CellSwap64
