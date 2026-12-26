import Submission.Initializer64Schur

namespace HermiteSVP.Lll.Initializer64
open Hex.GramSchmidt.Int

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem grid_nu_update (n i j : Nat) (hi : i < n) (hj : j < n) (heap : Heap) (value : Int) :
    grid Cell.nu n (Function.update heap (.nu i j) value)=
      setArrayEntry (grid Cell.nu n heap) i j value := by
  apply Array.ext (by simp [grid,setArrayEntry])
  intro r hr hr'
  have rBound : r < n := by simpa [grid] using hr
  apply Array.ext
  · simp [grid,setArrayEntry,Array.getElem_setIfInBounds,hi,rBound]
    split <;> simp
  · intro c hc hc'
    have cBound : c < n := by simpa [grid] using hc
    simp only [grid,Array.getElem_ofFn,Function.update_apply,Cell.nu.injEq]
    simp [setArrayEntry,grid,Array.getElem_setIfInBounds,hi,hj,rBound,cBound]
    by_cases row : r=i <;> by_cases col : c=j <;>
      simp_all [Array.getElem_setIfInBounds,eq_comm]

theorem schurCell_grid (n i j : Nat) (hi : i < n) (hj : j ≤ i) (heap : Heap) :
    grid Cell.nu n (executeCalls (schurCell i j) heap)=
      setArrayEntry (grid Cell.nu n heap) i j
        (schurScaledCoeffEntry (grid Cell.nu n heap) (grid Cell.gram n heap) i j) := by
  rw [← grid_nu_update n i j hi (by omega)]
  apply grid_congr
  intro r c hr hc
  by_cases row : r=i
  · subst r
    by_cases col : c=j
    · subst c
      simp only [Function.update_self]
      exact schurCell_value n i j hi hj heap
    · rw [Function.update_of_ne (by simp [col])]
      exact schurCell_frame i j heap (.nu i c) (by simp [col])
  · rw [Function.update_of_ne (by simp [row])]
    exact schurCell_frame i j heap (.nu r c) (by simp [row])

theorem schurCell_gram (n i j : Nat) (heap : Heap) :
    grid Cell.gram n (executeCalls (schurCell i j) heap)=grid Cell.gram n heap := by
  apply grid_congr
  intro r c hr hc
  exact schurCell_frame i j heap (.gram r c) (by simp)

def schurColumns (columns : List Nat) (row : Nat) : List Call :=
  columns.flatMap (schurCell row)

def schurRows (rows : List Nat) : List Call :=
  rows.flatMap (fun row => schurColumns (List.range (row+1)) row)

theorem schurColumns_grid (columns : List Nat) (n row : Nat)
    (rowBound : row < n) (columnBound : ∀ c ∈ columns, c ≤ row) (heap : Heap) :
    grid Cell.nu n (executeCalls (schurColumns columns row) heap)=
      columns.foldl (fun rows col => setArrayEntry rows row col
        (schurScaledCoeffEntry rows (grid Cell.gram n heap) row col)) (grid Cell.nu n heap) := by
  induction columns generalizing heap with
  | nil => rfl
  | cons col cols ih =>
    change grid Cell.nu n (executeCalls (schurCell row col++schurColumns cols row) heap)=_
    rw [executeCalls_append,List.foldl_cons]
    rw [ih (by intro c hc; exact columnBound c (by simp [hc]))]
    rw [schurCell_grid n row col rowBound (columnBound col (by simp))]
    rw [schurCell_gram]

theorem schurColumns_gram (columns : List Nat) (n row : Nat) (heap : Heap) :
    grid Cell.gram n (executeCalls (schurColumns columns row) heap)=grid Cell.gram n heap := by
  induction columns generalizing heap with
  | nil => rfl
  | cons col cols ih =>
    change grid Cell.gram n (executeCalls (schurCell row col++schurColumns cols row) heap)=_
    rw [executeCalls_append]
    rw [ih,schurCell_gram]

theorem schurRows_grid (rows : List Nat) (n : Nat)
    (rowBound : ∀ r∈rows, r < n) (heap : Heap) :
    grid Cell.nu n (executeCalls (schurRows rows) heap)=
      rows.foldl (fun next row => (List.range (row+1)).foldl (fun afterColumn col =>
        setArrayEntry afterColumn row col
          (schurScaledCoeffEntry afterColumn (grid Cell.gram n heap) row col)) next)
        (grid Cell.nu n heap) := by
  induction rows generalizing heap with
  | nil => rfl
  | cons row rows ih =>
    change grid Cell.nu n
      (executeCalls (schurColumns (List.range (row+1)) row++schurRows rows) heap)=_
    rw [executeCalls_append,List.foldl_cons]
    rw [ih (by intro r hr; exact rowBound r (by simp [hr]))]
    rw [schurColumns_grid _ n row (rowBound row (by simp)) (by simp)]
    rw [schurColumns_gram]

theorem zeroList_value (cells : List Cell) (heap : Heap) (cell : Cell) :
    executeCalls (cells.map Call.zero) heap cell=if cell∈cells then 0 else heap cell := by
  induction cells generalizing heap with
  | nil => rfl
  | cons head cells ih =>
    change executeCalls (cells.map Call.zero) (executeCall heap (.zero head)) cell=_
    rw [ih]
    by_cases tail : cell∈cells
    · simp [tail]
    · by_cases same : cell=head
      · subst head;simp [tail,executeCall,Call.target,Call.result]
      · simp [tail,same,executeCall,Call.target,Call.result]

theorem zeroNu_value (n i j : Nat) (hi : i < n) (hj : j < n) (heap : Heap) :
    executeCalls (zeroNu n) heap (.nu i j)=0 := by
  have schedule : zeroNu n=((gramEntries n).map (fun e => Cell.nu e.1 e.2)).map Call.zero := by
    simp [zeroNu,gramEntries,List.map_flatMap,List.map_map,Function.comp_def]
  rw [schedule,zeroList_value]
  have member : Cell.nu i j∈(gramEntries n).map (fun e => Cell.nu e.1 e.2) := by simp [gramEntries,hi,hj]
  rw [if_pos member]

theorem zeroNu_grid (n : Nat) (heap : Heap) :
    grid Cell.nu n (executeCalls (zeroNu n) heap)=zeroRows n := by
  have zero : grid Cell.nu n (executeCalls (zeroNu n) heap)=grid Cell.nu n (fun _ => 0) :=
    grid_congr _ n _ _ (by intro i j hi hj;exact zeroNu_value n i j hi hj heap)
  rw [zero]
  apply Array.ext (by simp [grid,zeroRows])
  intro r hr hr'
  simp only [grid,zeroRows,Array.getElem_ofFn,Array.getElem_replicate]
  apply Array.ext (by simp)
  intro c hc hc'
  simp

theorem zeroNu_gram (n : Nat) (heap : Heap) :
    grid Cell.gram n (executeCalls (zeroNu n) heap)=grid Cell.gram n heap := by
  apply grid_congr
  intro i j hi hj
  apply executeCalls_frame
  intro call member
  simp only [zeroNu,List.mem_flatMap,List.mem_map] at member
  aesop (add simp [Call.target])

/-- Complete Schur schedule, with the same lower-triangular row/column order as the native core. -/
theorem schurPlan_grid (n : Nat) (heap : Heap) :
    grid Cell.nu n (executeCalls (schurPlan n) heap)=
      (List.range n).foldl (fun next row => (List.range (row+1)).foldl
        (fun afterColumn col => setArrayEntry afterColumn row col
          (schurScaledCoeffEntry afterColumn (grid Cell.gram n heap) row col)) next)
        (zeroRows n) := by
  change grid Cell.nu n (executeCalls (zeroNu n++schurRows (List.range n)) heap)=_
  rw [executeCalls_append,schurRows_grid _ n (by simp),zeroNu_grid n,zeroNu_gram]

end HermiteSVP.Lll.Initializer64
