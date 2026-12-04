import RiscvCandidate.MainLovasz

/-! Pure entrywise equations for the native adjacent-swap operation. -/
namespace HermiteSVP.RiscvCandidate.NativeSwap
open Hex Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {n : Nat}

def copyPrefix (source row : _root_.Vector Int n) (p : Fin n) : _root_.Vector Int n :=
  Fin.foldl p.val (fun row col =>
    row.set col.val (source.get ⟨col.val,Nat.lt_trans col.isLt p.isLt⟩)
      (Nat.lt_trans col.isLt p.isLt)) row

theorem prefix_get (source row : _root_.Vector Int n) (p col : Fin n) :
    (copyPrefix source row p).get col = if col.val < p.val then source.get col else row.get col := by
  unfold copyPrefix
  rw [Fin.foldl_eq_finRange_foldl]
  exact LLLState.foldl_setSource_get_eq (Nat.le_of_lt p.isLt) source row col

def pivotRows (s : LLLState n n) (k : Fin n) : Hex.Matrix Int n n :=
  let p := previousRow k
  let rows := (s.ν.modifyRow p.val (fun row => copyPrefix (s.ν.getRow k) row p)).modifyRow k.val
    (fun row => copyPrefix (s.ν.getRow p) row p)
  rows.modifyRow k.val (fun row => row.set p.val (pivotCoefficient s k) p.isLt)

def laterPrevious (s : LLLState n n) (k i : Fin n) : Int :=
  ((previousDeterminant s k : Int) * (s.ν.getRow i).get k +
    pivotCoefficient s k * (s.ν.getRow i).get (previousRow k)) / (pivotDeterminant s k : Int)
def laterCurrent (s : LLLState n n) (k i : Fin n) : Int :=
  ((nextDeterminant s k : Int) * (s.ν.getRow i).get (previousRow k) -
    pivotCoefficient s k * (s.ν.getRow i).get k) / (pivotDeterminant s k : Int)
def laterRow (s : LLLState n n) (k i : Fin n) (row : _root_.Vector Int n) :
    _root_.Vector Int n :=
  (row.set (previousRow k).val (laterPrevious s k i) (previousRow k).isLt).set k.val
    (laterCurrent s k i) k.isLt

theorem basis_get (s : LLLState n n) (k : Fin n) (positive : 0 < k.val) (row col : Fin n) :
    ((s.swapStep k.val).b.getRow row).get col =
      if row = k then (s.b.getRow (previousRow k)).get col
      else if row = previousRow k then (s.b.getRow k).get col
      else (s.b.getRow row).get col := by
  rw [LLLState.swapStep_b_eq s k.val k.isLt positive]
  change (s.b.rowSwap (previousRow k) k)[row][col] = _
  rw [Hex.Matrix.getElem_rowSwap]
  rfl

theorem determinant_get (s : LLLState n n) (k : Fin n) (positive : 0 < k.val)
    (index : Fin (n+1)) :
    (s.swapStep k.val).d.get index =
      if index.val = k.val then (numerator s k / (pivotDeterminant s k : Int)).toNat
      else s.d.get index := by
  unfold LLLState.swapStep
  rw [dif_pos k.isLt,dif_pos positive]
  change (s.d.set k.val _ (Nat.lt_succ_of_lt k.isLt))[index.val] = _
  rw [Vector.getElem_set]
  by_cases same : index.val = k.val
  · simp only [same,ite_true]
    congr 1
    change (_ * _ + _ ^ 2) / _ = (_ * _ + _ * _) / _
    rw [pow_two]
    rfl
  · simp only [same,Ne.symm same,ite_false]
    rfl

theorem determinant_get_int (s : LLLState n n) (k : Fin n) (positive : 0 < k.val) :
    ((s.swapStep k.val).d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ : Int) =
      numerator s k / (pivotDeterminant s k : Int) := by
  rw [determinant_get s k positive]
  simp only [ite_true]
  apply Int.toNat_of_nonneg
  apply Int.ediv_nonneg
  · unfold numerator
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (mul_self_nonneg _)
  · exact Int.natCast_nonneg _

theorem coefficients_row (s : LLLState n n) (k : Fin n) (positive : 0 < k.val) (row : Fin n) :
    (s.swapStep k.val).ν.getRow row =
      if k.val < row.val then laterRow s k row ((pivotRows s k).getRow row)
      else (pivotRows s k).getRow row := by
  let pairs : _root_.Vector (Int × Int) n := Vector.ofFn fun i =>
    if _ : k.val < i.val then ((s.ν.getRow i).get k,(s.ν.getRow i).get (previousRow k)) else (0,0)
  have pair_at (i : Fin n) (hi : k.val < i.val) :
      pairs.get i = ((s.ν.getRow i).get k,(s.ν.getRow i).get (previousRow k)) := by
    change (Vector.ofFn _)[i.val] = _
    rw [Vector.getElem_ofFn]
    exact dif_pos hi
  let update (i : Fin n) (row : _root_.Vector Int n) :=
    (row.set (previousRow k).val
      (((previousDeterminant s k : Int) * (pairs.get i).1 +
        pivotCoefficient s k * (pairs.get i).2) / (pivotDeterminant s k : Int))
      (previousRow k).isLt).set k.val
      (((nextDeterminant s k : Int) * (pairs.get i).2 -
        pivotCoefficient s k * (pairs.get i).1) / (pivotDeterminant s k : Int)) k.isLt
  unfold LLLState.swapStep
  rw [dif_pos k.isLt,dif_pos positive]
  change ((Fin.foldl n (fun (acc : Hex.Matrix Int n n) i =>
    if _ : k.val < i.val then acc.modifyRow i.val (update i) else acc) (pivotRows s k)).getRow row) = _
  have body :
      (fun (acc : Hex.Matrix Int n n) (i : Fin n) =>
        if _ : k.val < i.val then acc.modifyRow i.val (update i) else acc) =
      (fun (acc : Hex.Matrix Int n n) (i : Fin n) =>
        if k.val < i.val then acc.modifyRow i.val (laterRow s k i) else acc) := by
    funext acc i
    by_cases hi : k.val < i.val
    · simp only [hi,dite_true,ite_true]
      congr 1
      funext row
      simp only [update,pair_at i hi,laterRow,laterPrevious,laterCurrent]
    · simp only [hi,dite_false,ite_false]
  rw [body,Fin.foldl_eq_finRange_foldl,LLLState.foldl_modify_matrix_getRow
    k.val (List.finRange n) (List.nodup_finRange n)]
  simp only [List.mem_finRange,true_and]

theorem pivotRows_other (s : LLLState n n) (k row : Fin n)
    (nk : row.val ≠ k.val) (np : row.val ≠ (previousRow k).val) :
    (pivotRows s k).getRow row = s.ν.getRow row := by
  unfold pivotRows
  rw [Hex.Matrix.getRow_modifyRow_ne _ k.val _ row (Ne.symm nk),
    Hex.Matrix.getRow_modifyRow_ne _ k.val _ row (Ne.symm nk),
    Hex.Matrix.getRow_modifyRow_ne _ (previousRow k).val _ row (Ne.symm np)]

theorem pivotRows_previous (s : LLLState n n) (k : Fin n) (positive : 0 < k.val) :
    (pivotRows s k).getRow (previousRow k) =
      copyPrefix (s.ν.getRow k) (s.ν.getRow (previousRow k)) (previousRow k) := by
  have different : k.val ≠ (previousRow k).val := by simp only [previousRow]; omega
  unfold pivotRows
  rw [Hex.Matrix.getRow_modifyRow_ne _ k.val _ _ different,
    Hex.Matrix.getRow_modifyRow_ne _ k.val _ _ different,
    Hex.Matrix.getRow_modifyRow_self]

theorem pivotRows_current (s : LLLState n n) (k : Fin n) (positive : 0 < k.val) :
    (pivotRows s k).getRow k =
      (copyPrefix (s.ν.getRow (previousRow k)) (s.ν.getRow k) (previousRow k)).set
        (previousRow k).val (pivotCoefficient s k) (previousRow k).isLt := by
  have different : (previousRow k).val ≠ k.val := by simp only [previousRow]; omega
  unfold pivotRows
  rw [Hex.Matrix.getRow_modifyRow_self,Hex.Matrix.getRow_modifyRow_self,
    Hex.Matrix.getRow_modifyRow_ne _ (previousRow k).val _ _ different]

theorem coefficients_later (s : LLLState n n) (k : Fin n) (positive : 0 < k.val)
    (row col : Fin n) (later : k.val < row.val) :
    ((s.swapStep k.val).ν.getRow row).get col =
      if col.val = k.val then laterCurrent s k row
      else if col.val = (previousRow k).val then laterPrevious s k row
      else (s.ν.getRow row).get col := by
  rw [coefficients_row s k positive,if_pos later,pivotRows_other s k row
    (by omega) (by simp only [previousRow]; omega)]
  unfold laterRow
  change ((s.ν.getRow row).set _ _ _ |>.set _ _ _)[col.val] = _
  rw [Vector.getElem_set,Vector.getElem_set]
  by_cases curr : col.val = k.val <;> by_cases prev : col.val = (previousRow k).val <;>
    simp_all only [eq_comm,↓reduceIte,_root_.Vector.get]
  rfl

theorem coefficients_previous (s : LLLState n n) (k : Fin n) (positive : 0 < k.val)
    (col : Fin n) :
    ((s.swapStep k.val).ν.getRow (previousRow k)).get col =
      if col.val < (previousRow k).val then (s.ν.getRow k).get col
      else (s.ν.getRow (previousRow k)).get col := by
  rw [coefficients_row s k positive,if_neg (by simp only [previousRow]; omega),
    pivotRows_previous s k positive,prefix_get]

theorem coefficients_current (s : LLLState n n) (k : Fin n) (positive : 0 < k.val)
    (col : Fin n) :
    ((s.swapStep k.val).ν.getRow k).get col =
      if col.val = (previousRow k).val then pivotCoefficient s k
      else if col.val < (previousRow k).val then (s.ν.getRow (previousRow k)).get col
      else (s.ν.getRow k).get col := by
  rw [coefficients_row s k positive,if_neg (Nat.lt_irrefl _),pivotRows_current s k positive]
  change (copyPrefix _ _ _ |>.set _ _ _)[col.val] = _
  rw [Vector.getElem_set]
  by_cases same : col.val = (previousRow k).val
  · simp only [same,ite_true]
  · simp only [same,Ne.symm same,ite_false]
    exact prefix_get _ _ _ _

theorem coefficients_earlier (s : LLLState n n) (k : Fin n) (positive : 0 < k.val)
    (row col : Fin n) (earlier : row.val < (previousRow k).val) :
    ((s.swapStep k.val).ν.getRow row).get col = (s.ν.getRow row).get col := by
  rw [coefficients_row s k positive,if_neg (by simp only [previousRow] at earlier; omega),
    pivotRows_other s k row (by simp only [previousRow] at earlier; omega) (by omega)]

end HermiteSVP.RiscvCandidate.NativeSwap
