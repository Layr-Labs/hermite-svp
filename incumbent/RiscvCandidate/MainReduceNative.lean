import RiscvCandidate.MainExecution

/-! Entrywise native-state specification used by the concrete reduction loops. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def columnQuotient {n m : Nat} (s : LLLState n m) (j k : Fin n) : Int :=
  LLLState.nearestQuotient ((s.ν.getRow k).get j)
    (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
def columnReduces {n m : Nat} (s : LLLState n m) (j k : Fin n) : Prop :=
  LLLState.nearestQuotient ((s.ν.getRow k).get j)
    (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) ≠ 0

def RowNoops {n m : Nat} (s : LLLState n m) (row : Fin n) : Prop :=
  ∀ col : Fin n, col.val < row.val → ¬columnReduces s col row

theorem column_noop {n m : Nat} (s : LLLState n m) (j k : Fin n) (hjk : j.val < k.val)
    (skip : ¬columnReduces s j k) : s.sizeReduceColumn j k hjk = s := by
  unfold LLLState.sizeReduceColumn
  exact dif_neg skip

theorem column_basis {n m : Nat} (s : LLLState n m) (j k : Fin n) (hjk : j.val < k.val)
    (reduce : columnReduces s j k) (i : Fin n) (col : Fin m) :
    ((s.sizeReduceColumn j k hjk).b.getRow i).get col =
      if i = k then (s.b.getRow k).get col - columnQuotient s j k * (s.b.getRow j).get col
      else (s.b.getRow i).get col := by
  unfold columnReduces at reduce
  unfold LLLState.sizeReduceColumn
  rw [dif_pos reduce]
  change ((GramSchmidt.Int.sizeReduce s.b j k (columnQuotient s j k)).getRow i).get col = _
  unfold GramSchmidt.Int.sizeReduce
  change (Hex.Matrix.rowAdd s.b j k (-columnQuotient s j k))[i][col] = _
  rw [Hex.Matrix.getElem_rowAdd]
  by_cases same : i = k
  · subst i
    simp [sub_eq_add_neg, _root_.Vector.get]
  · simp only [same,ite_false]
    rfl

theorem column_coefficients {n m : Nat} (s : LLLState n m) (j k : Fin n) (hjk : j.val < k.val)
    (reduce : columnReduces s j k) (i col : Fin n) :
    ((s.sizeReduceColumn j k hjk).ν.getRow i).get col =
      if i ≠ k then (s.ν.getRow i).get col else
      if col = j then (s.ν.getRow k).get j -
        columnQuotient s j k * (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ : Int)
      else if col.val < j.val then
        (s.ν.getRow k).get col - columnQuotient s j k * (s.ν.getRow j).get col
      else (s.ν.getRow k).get col := by
  unfold columnReduces at reduce
  by_cases other : i ≠ k
  · have rowEq : (s.sizeReduceColumn j k hjk).ν.getRow i = s.ν.getRow i := by
      unfold LLLState.sizeReduceColumn
      rw [dif_pos reduce]
      exact Hex.Matrix.setRow_row_ne _ _ _ _ other
    rw [rowEq,if_pos other]
  · have same : i = k := not_ne_iff.mp other
    subst i
    rw [if_neg (by simp)]
    have rowEq : (s.sizeReduceColumn j k hjk).ν.getRow k =
        (Fin.foldl j.val
          (fun (row : _root_.Vector Int n) (l : Fin j.val) =>
            let lFin : Fin n := ⟨l.val,Nat.lt_trans l.isLt j.isLt⟩
            row.set lFin ((s.ν.getRow k).get lFin -
              columnQuotient s j k * (s.ν.getRow j).get lFin))
          (s.ν.getRow k)).set j ((s.ν.getRow k).get j -
            columnQuotient s j k * (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ : Int)) := by
      unfold LLLState.sizeReduceColumn
      rw [dif_pos reduce]
      exact Hex.Matrix.setRow_get_self s.ν k _
    rw [rowEq]
    by_cases pivot : col = j
    · subst col
      rw [if_pos rfl]
      exact Vector.getElem_set_self j.isLt
    · have apart : j.val ≠ col.val := by intro equality; exact pivot (Fin.ext equality.symm)
      rw [show ∀ (row : _root_.Vector Int n) (value : Int),
        (row.set j.val value j.isLt).get col = row.get col from
          fun row value => Vector.getElem_set_ne j.isLt col.isLt apart]
      rw [LLLState.foldl_finRange_set_outerSubMul_get_eq j.val (Nat.le_of_lt j.isLt)]
      simp only [pivot,ite_false]

theorem column_determinants {n m : Nat} (s : LLLState n m) (j k : Fin n) (hjk : j.val < k.val) :
    (s.sizeReduceColumn j k hjk).d = s.d := sizeReduceColumn_d_eq s j k hjk

end HermiteSVP.RiscvCandidate.MainExecution
