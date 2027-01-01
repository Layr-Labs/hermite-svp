/-
The generic fold helpers below adapt the Apache-2.0 proof in
HexLLLTheory/ReductionInvariant.lean (Lean FRO, LLC; Kim Morrison).
-/
import Submission.Controller64Native

set_option autoImplicit true
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.NativeSwapEntries
open Hex Hex.Internal Hex.Internal.LLLState

private theorem vector_get_eq_getElem {α : Type*} {n : Nat} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.1] := rfl

private theorem vector_modify_get_self {α : Type*} {n : Nat}
    (v : Vector α n) (i : Fin n) (f : α → α) :
    (v.modify i.val f).get i = f (v.get i) := by
  unfold Vector.modify
  simp [Vector.get, Array.getElem_modify]

private theorem vector_modify_get_ne {α : Type*} {n : Nat}
    (v : Vector α n) (i : Nat) (f : α → α) (j : Fin n) (h : i ≠ j.val) :
    (v.modify i f).get j = v.get j := by
  unfold Vector.modify
  simp [Vector.get, Array.getElem_modify, h]

/-- Inner foldl in `swapStep`'s `setPrefixFrom`: setting positions `0..km1-1` of a
row to `source[·]`. -/
private def setPrefix (source row : Vector Int n) (km1 : Fin n) : Vector Int n :=
  Fin.foldl km1.val
    (fun row j =>
      let jFin : Fin n := ⟨j.val, Nat.lt_trans j.isLt km1.isLt⟩
      row.set jFin (source.get jFin))
    row

private theorem foldl_set_source_get_eq
    (xs : List (Fin n)) (base source : Vector Int n) (l : Fin n) :
    (xs.foldl (fun row i => row.set i (source.get i)) base).get l =
      if (∃ i ∈ xs, i.val = l.val) then source.get l else base.get l := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases h_xs : ∃ i ∈ xs, i.val = l.val
    · simp [h_xs]
    · by_cases h_xl : x.val = l.val
      · have h_cons : ∃ i ∈ x :: xs, i.val = l.val :=
          ⟨x, List.mem_cons.mpr (Or.inl rfl), h_xl⟩
        have h_xeq : x = l := Fin.eq_of_val_eq h_xl
        subst h_xeq
        simp only [h_xs, ↓reduceIte, h_cons]
        change (base.set x.val (source.get x) x.isLt)[x.val] = _
        exact Vector.getElem_set_self x.isLt
      · have h_cons : ¬ ∃ i ∈ x :: xs, i.val = l.val := by
          rintro ⟨i, hi, hi_l⟩
          rcases List.mem_cons.mp hi with rfl | hxs
          · exact h_xl hi_l
          · exact h_xs ⟨i, hxs, hi_l⟩
        simp only [h_xs, ↓reduceIte, h_cons]
        change (base.set x.val (source.get x) x.isLt)[l.val] = base[l.val]
        exact Vector.getElem_set_ne x.isLt l.isLt h_xl

private theorem foldl_setSource_get_eq
    {kmVal : Nat} (hkm : kmVal ≤ n)
    (source base : Vector Int n) (l : Fin n) :
    ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          let jFin : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
          row.set jFin (source.get jFin))
        base).get l =
      if l.val < kmVal then source.get l else base.get l := by
  let cast : Fin kmVal → Fin n :=
    fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
  show ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          row.set (cast j) (source.get (cast j)))
        base).get l = _
  rw [show ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          row.set (cast j) (source.get (cast j)))
        base) =
      ((List.finRange kmVal).map cast).foldl
        (fun (row : Vector Int n) (i : Fin n) =>
          row.set i (source.get i))
        base from
      (@List.foldl_map (Fin kmVal) (Fin n) (Vector Int n) cast
        (fun row i => row.set i (source.get i))
        (List.finRange kmVal) base).symm]
  rw [foldl_set_source_get_eq]
  by_cases hlj : l.val < kmVal
  · have hex : ∃ i ∈ (List.finRange kmVal).map cast, i.val = l.val := by
      refine ⟨⟨l.val, Nat.lt_of_lt_of_le hlj hkm⟩, ?_, rfl⟩
      rw [List.mem_map]
      exact ⟨⟨l.val, hlj⟩, List.mem_finRange _, rfl⟩
    rw [ite_eq_left hex, ite_eq_left hlj]
  · have hno : ¬ ∃ i ∈ (List.finRange kmVal).map cast, i.val = l.val := by
      rintro ⟨i, hi_mem, hi_eq⟩
      rw [List.mem_map] at hi_mem
      obtain ⟨l', _, hl'⟩ := hi_mem
      have hcast : (cast l').val = l'.val := rfl
      have : l.val < kmVal := by
        rw [← hi_eq, ← hl', hcast]
        exact l'.isLt
      exact hlj this
    rw [ite_eq_right hno, ite_eq_right hlj]

private theorem setPrefix_get_lt {source row : Vector Int n} {km1 : Fin n}
    (l : Fin n) (hl : l.val < km1.val) :
    (setPrefix source row km1).get l = source.get l := by
  unfold setPrefix
  rw [Fin.foldl_eq_finRange_foldl,
    foldl_setSource_get_eq (Nat.le_of_lt km1.isLt) source row l]
  simp [hl]

/-- Outer foldl in `swapStep` over rows above `k`. The update applied to row `i`
depends only on the original `source` (`s.ν`), not on the accumulator. -/
private theorem foldl_modify_rows_get
    {α : Type*} (k : Nat) (xs : List (Fin n)) (hnd : xs.Nodup)
    (base : Vector α n) (upd : Fin n → α → α) (l : Fin n) :
    (xs.foldl
        (fun (acc : Vector α n) (i : Fin n) =>
          if k < i.val then acc.modify i.val (upd i) else acc) base).get l =
      if (l ∈ xs ∧ k < l.val) then upd l (base.get l) else base.get l := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hxnd : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hkx : k < x.val
    · rw [ite_eq_left hkx]
      rw [ih hxs_nd (base.modify x.val (upd x))]
      by_cases hlx : x.val = l.val
      · have hxeq : x = l := Fin.eq_of_val_eq hlx
        subst hxeq
        have h1 : (x ∈ x :: xs) := List.mem_cons_self
        have h2 : ¬(x ∈ xs) := hxnd
        simp [h1, h2, hkx, vector_modify_get_self]
      · have hl_ne : l ≠ x := fun h => hlx (h ▸ rfl)
        have hxv_ne : x.val ≠ l.val := hlx
        rw [vector_modify_get_ne base x.val (upd x) l hxv_ne]
        have hl_cons_iff : (l ∈ x :: xs) ↔ (l ∈ xs) := by
          constructor
          · intro h
            rcases List.mem_cons.mp h with rfl | h'
            · exact (hl_ne rfl).elim
            · exact h'
          · exact fun h => List.mem_cons.mpr (Or.inr h)
        simp only [hl_cons_iff]
    · rw [ite_eq_right hkx]
      rw [ih hxs_nd base]
      by_cases hxl : x = l
      · subst hxl
        simp [hkx]
      · have hl_cons_iff : (l ∈ x :: xs) ↔ (l ∈ xs) := by
          constructor
          · intro h
            rcases List.mem_cons.mp h with rfl | h'
            · exact (hxl rfl).elim
            · exact h'
          · exact fun h => List.mem_cons.mpr (Or.inr h)
        simp only [hl_cons_iff]

/-- Hex.Matrix-row version of `foldl_modify_rows_get`: folding row-`modify`s over a
matrix and reading row `l` is the same as the single conditional update. -/
private theorem foldl_modify_matrix_getRow
    (k : Nat) (xs : List (Fin n)) (hnd : xs.Nodup)
    (base : Hex.Matrix Int n n) (upd : Fin n → Vector Int n → Vector Int n) (l : Fin n) :
    (xs.foldl
        (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
          if k < i.val then ν.modifyRow i.val (upd i) else ν) base).getRow l =
      if (l ∈ xs ∧ k < l.val) then upd l (base.getRow l) else base.getRow l := by
  have key : ∀ (acc : Hex.Matrix Int n n),
      (xs.foldl
          (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
            if k < i.val then ν.modifyRow i.val (upd i) else ν) acc).rows =
        xs.foldl
          (fun (a : Vector (Vector Int n) n) (i : Fin n) =>
            if k < i.val then a.modify i.val (upd i) else a) acc.rows := by
    intro acc
    clear hnd
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hkx : k < x.val
      · rw [ite_eq_left hkx, ite_eq_left hkx,
          ih (acc.modifyRow x.val (upd x)), Hex.Matrix.rows_modifyRow]
      · rw [ite_eq_right hkx, ite_eq_right hkx, ih acc]
  have h := foldl_modify_rows_get k xs hnd base.rows upd l
  rw [← key base] at h
  simpa [vector_get_eq_getElem, Hex.Matrix.getElem_rows] using h


private theorem matrix_modify_get (mat : Hex.Matrix Int n n) (i : Nat)
    (f : Vector Int n → Vector Int n) (j : Fin n) :
    (mat.modifyRow i f).getRow j=if i=j.val then f (mat.getRow j) else mat.getRow j := by
  by_cases same : i=j.val
  · subst i
    rw [ite_eq_left rfl]
    exact Hex.Matrix.getRow_modifyRow_self mat j f
  · rw [ite_eq_right same]
    exact Hex.Matrix.getRow_modifyRow_ne mat i f j same

private theorem vector_set_get (v : Vector Int n) (i j : Fin n) (x : Int) :
    (v.set i x).get j=if i.val=j.val then x else v.get j := by
  by_cases same : i.val=j.val
  · have eq : i=j := Fin.ext same
    subst i
    rw [ite_eq_left rfl]
    exact Vector.getElem_set_self j.isLt
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne i.isLt j.isLt same

def previous (k : Fin n) (positive : 0< k.val) : Fin n := GramSchmidt.prevRow k positive
def pivot (s : LLLState n m) (k : Fin n) (positive : 0< k.val) : Int :=
  (s.ν.getRow k).get (previous k positive)
def detPrev (s : LLLState n m) (k : Fin n) (positive : 0< k.val) : Nat :=
  s.d.get ⟨k.val-1,by omega⟩
def detAt (s : LLLState n m) (k : Fin n) : Nat := s.d.get ⟨k.val,by omega⟩
def detNext (s : LLLState n m) (k : Fin n) : Nat := s.d.get ⟨k.val+1,by omega⟩
private def rows (s : LLLState n m) (k : Fin n) (positive : 0< k.val) : Hex.Matrix Int n n :=
  (s.ν.modifyRow (previous k positive).val (setPrefix (s.ν.getRow k) · (previous k positive))).modifyRow k.val
    (setPrefix (s.ν.getRow (previous k positive)) · (previous k positive))
private def pivotRows (s : LLLState n m) (k : Fin n) (positive : 0< k.val) : Hex.Matrix Int n n :=
  (rows s k positive).modifyRow k.val (·.set (previous k positive) (pivot s k positive))
private def update (s : LLLState n m) (k : Fin n) (positive : 0< k.val) (i : Fin n)
    (row : Vector Int n) : Vector Int n :=
  let a := (s.ν.getRow i).get k
  let b := (s.ν.getRow i).get (previous k positive)
  (row.set (previous k positive) (((detPrev s k positive : Int)*a+pivot s k positive*b)/(detAt s k : Int))).set k
    (((detNext s k : Int)*b-pivot s k positive*a)/(detAt s k : Int))

private theorem swapped_row (s : LLLState n m) (k : Fin n) (positive : 0< k.val) (i : Fin n) :
    (s.swapStep k.val).ν.getRow i =
      if k.val< i.val then update s k positive i ((pivotRows s k positive).getRow i)
      else (pivotRows s k positive).getRow i := by
  unfold swapStep
  rw [dite_eq_left k.isLt,dite_eq_left positive]
  let pairs : Vector (Int × Int) n := Vector.ofFn fun i =>
    if k.val< i.val then ((s.ν.getRow i).get k,(s.ν.getRow i).get (previous k positive)) else (0,0)
  let upd : Fin n → Vector Int n → Vector Int n := fun i row =>
    (row.set (previous k positive)
      (((detPrev s k positive : Int)*(pairs.get i).1+pivot s k positive*(pairs.get i).2)/(detAt s k : Int))).set k
      (((detNext s k : Int)*(pairs.get i).2-pivot s k positive*(pairs.get i).1)/(detAt s k : Int))
  change (Fin.foldl n (fun mat i => if k.val< i.val then mat.modifyRow i.val (upd i) else mat)
    (pivotRows s k positive)).getRow i = _
  rw [Fin.foldl_eq_finRange_foldl,foldl_modify_matrix_getRow k.val (List.finRange n)
    (List.nodup_finRange n) (pivotRows s k positive) upd i]
  simp only [List.mem_finRange,true_and]
  by_cases above : k.val< i.val
  · rw [ite_eq_left above,ite_eq_left above]
    have pair : pairs.get i=((s.ν.getRow i).get k,(s.ν.getRow i).get (previous k positive)) := by
      change (Vector.ofFn _)[i.val]=_
      rw [Vector.getElem_ofFn,ite_eq_left above]
    simp only [upd,pair,update]
  · rw [ite_eq_right above,ite_eq_right above]

/-- Exact lower coefficient updated by the executable adjacent swap. -/
def coefficient (s : LLLState n m) (k : Fin n) (positive : 0< k.val) (i j : Fin n) : Int :=
  if i.val=k.val-1 ∧ j.val< k.val-1 then (s.ν.getRow k).get j
  else if i.val=k.val ∧ j.val< k.val-1 then (s.ν.getRow (previous k positive)).get j
  else if k.val< i.val ∧ j.val=k.val-1 then
    ((detPrev s k positive : Int)*(s.ν.getRow i).get k+pivot s k positive*(s.ν.getRow i).get (previous k positive))/(detAt s k : Int)
  else if k.val< i.val ∧ j.val=k.val then
    ((detNext s k : Int)*(s.ν.getRow i).get (previous k positive)-pivot s k positive*(s.ν.getRow i).get k)/(detAt s k : Int)
  else (s.ν.getRow i).get j

theorem coefficient_eq (s : LLLState n m) (k : Fin n) (positive : 0< k.val) (i j : Fin n)
    (lower : j.val< i.val) : ((s.swapStep k.val).ν.getRow i).get j=coefficient s k positive i j := by
  rw [swapped_row s k positive i]
  have prevVal : (previous k positive).val=k.val-1 := rfl
  have prevBefore : (previous k positive).val< k.val := by omega
  by_cases first : i.val=k.val-1
  · have index : i=previous k positive := Fin.ext (first.trans prevVal.symm)
    subst i
    have before : j.val<(previous k positive).val := lower
    have notAbove : ¬k.val<(previous k positive).val := by omega
    rw [ite_eq_right notAbove]
    unfold pivotRows rows
    rw [matrix_modify_get,matrix_modify_get,matrix_modify_get]
    simp only [show k.val≠(previous k positive).val by omega,ite_false,ite_true]
    rw [setPrefix_get_lt j before]
    simp only [coefficient,prevVal,show j.val< k.val-1 by omega,ite_true,and_self]
  · by_cases second : i.val=k.val
    · have index : i=k := Fin.ext second
      subst i
      rw [ite_eq_right (Nat.lt_irrefl _)]
      unfold pivotRows rows
      rw [matrix_modify_get,ite_eq_left rfl,vector_set_get,matrix_modify_get,ite_eq_left rfl,
        matrix_modify_get,ite_eq_right (by omega : (previous k positive).val≠k.val)]
      by_cases below : j.val< k.val-1
      · rw [ite_eq_right (by omega : (previous k positive).val≠j.val),setPrefix_get_lt j (by omega)]
        simp only [coefficient,show k.val≠k.val-1 by omega,false_and,ite_false,below,ite_true,and_self]
      · have same : j=previous k positive := Fin.ext (by omega)
        subst j
        rw [ite_eq_left rfl]
        simp only [coefficient,pivot,show k.val≠k.val-1 by omega,false_and,ite_false,
          prevVal,lt_self_iff_false,and_false]
    · have original : (pivotRows s k positive).getRow i=s.ν.getRow i := by
        unfold pivotRows rows
        rw [matrix_modify_get,ite_eq_right (Ne.symm second),matrix_modify_get,ite_eq_right (Ne.symm second),
          matrix_modify_get,ite_eq_right (by omega : (previous k positive).val≠i.val)]
      rw [original]
      by_cases above : k.val< i.val
      · rw [ite_eq_left above]
        unfold update
        rw [vector_set_get,vector_set_get]
        by_cases prev : j.val=k.val-1
        · rw [ite_eq_right (by omega : k.val≠j.val),ite_eq_left (by omega : (previous k positive).val=j.val)]
          simp only [coefficient,first,second,false_and,ite_false,above,prev,true_and,ite_true]
        · by_cases current : j.val=k.val
          · rw [ite_eq_left current.symm]
            simp only [coefficient,first,second,false_and,ite_false,above,prev,current,true_and,ite_true,
              show k.val≠k.val-1 by omega]
          · simp only [coefficient,first,second,false_and,ite_false,above,prev,current,true_and,
              prevVal,Ne.symm prev,Ne.symm current]
      · rw [ite_eq_right above]
        simp only [coefficient,first,second,above,false_and,ite_false]

end HermiteSVP.Lll.NativeSwapEntries
