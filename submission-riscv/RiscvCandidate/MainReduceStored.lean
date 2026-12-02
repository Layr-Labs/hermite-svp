import RiscvCandidate.MainReduceRows

/-! Reconstruction of the exact native LLL state from the concrete row writes. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rowValue {n : Nat} (matrix : Hex.Matrix Int n n) (row : Fin n) (col : Nat) : Int :=
  if inside : col < n then (matrix.getRow row).get ⟨col,inside⟩ else 0

theorem rowValue_fin {n : Nat} (matrix : Hex.Matrix Int n n) (row col : Fin n) :
    rowValue matrix row col.val = (matrix.getRow row).get col := by
  simp only [rowValue,col.isLt,dif_pos]

theorem columnOutside_coefficient (k j row col : Nat)
    (hk : k < 8) (hj : j < 8) (hr : row < 8) (hc : col < 8)
    (different : row ≠ k ∨ j < col) : ColumnOutside k j (64+8*row+col) := by
  refine ⟨Or.inl (by omega),?_,?_⟩
  · intro c h; simp only [reduceRowWork,Bool.false_eq_true,ite_false,Nat.zero_add]; omega
  · intro c h
    simpa only [reduceRowWork,ite_true] using
      reduceRowWork_ne true row col k c hc (by omega)
        (by rcases different with ne | gt; exact Or.inl ne; exact Or.inr (by omega))

theorem columnOutside_determinant (k j index : Nat)
    (hk : k < 8) (hj : j < 8) (hi : index ≤ 8) : ColumnOutside k j (192+index) := by
  refine ⟨Or.inl (by omega),?_,?_⟩
  · intro c hc; simp only [reduceRowWork,Bool.false_eq_true,ite_false,Nat.zero_add]; omega
  · intro c hc; simp only [reduceRowWork,ite_true]; omega

theorem nativeStored_of_rows {n : Nat} (start finish : State) (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8)
    (reduce : columnReduces s j k) (before : NativeStored start s)
    (result : ReduceRowsResult start finish n k.val j.val
      (columnQuotient s j k) (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
      ((s.ν.getRow k).get j)
      (rowValue s.b j) (rowValue s.b k) (rowValue s.ν j) (rowValue s.ν k)) :
    NativeStored finish (s.sizeReduceColumn j k hjk) := by
  constructor
  · intro row col
    rw [column_basis s j k hjk reduce]
    by_cases same : row = k
    · subst row
      simpa only [ite_true,rowValue_fin] using result.basis col.val col.isLt
    · rw [if_neg same]
      have stored := before.basis row col
      rw [basisSlot_work] at stored ⊢
      refine (shadow_of_frame (result.memory _ (by have := row.isLt; have := col.isLt; omega) ?_)).trans stored
      exact columnOutside_basis k.val j.val row.val col.val
        (by have := row.isLt; omega) (by have := col.isLt; omega)
        (by intro equality; exact same (Fin.ext equality))
  · intro row col hcol
    rw [column_coefficients s j k hjk reduce]
    by_cases same : row = k
    · subst row
      rw [if_neg (by simp)]
      by_cases pivot : col = j
      · subst col
        rw [if_pos rfl]
        exact result.pivot
      · rw [if_neg pivot]
        by_cases lower : col.val < j.val
        · rw [if_pos lower]
          simpa only [rowValue_fin] using result.coefficients col.val lower
        · rw [if_neg lower]
          have stored := before.coefficients k col hcol
          rw [coefficientSlot_work] at stored ⊢
          apply result.memory.frame (by have := k.isLt; have := col.isLt; omega) _ stored
          apply columnOutside_coefficient k.val j.val k.val col.val
            (by have := k.isLt; omega) (by have := j.isLt; omega)
            (by have := k.isLt; omega) (by have := col.isLt; omega)
          exact Or.inr (by
            have ne : col.val ≠ j.val := by intro eq; exact pivot (Fin.ext eq)
            omega)
    · rw [if_pos same]
      have stored := before.coefficients row col hcol
      rw [coefficientSlot_work] at stored ⊢
      apply result.memory.frame (by have := row.isLt; have := col.isLt; omega) _ stored
      apply columnOutside_coefficient k.val j.val row.val col.val
        (by have := k.isLt; omega) (by have := j.isLt; omega)
        (by have := row.isLt; omega) (by have := col.isLt; omega)
      exact Or.inl (by intro eq; exact same (Fin.ext eq))
  · intro index
    rw [column_determinants]
    have stored := before.determinants index
    rw [determinantSlot_work] at stored ⊢
    apply result.memory.frame (by have := index.isLt; omega) _ stored
    exact columnOutside_determinant k.val j.val index.val
      (by have := k.isLt; omega) (by have := j.isLt; omega) (by have := index.isLt; omega)

theorem NativeStored.workFrame {n : Nat} {start finish : State} {s : LLLState n n}
    (before : NativeStored start s) (nle : n ≤ 8)
    (frame : ∀ index, index < 256 → SlotMemoryEq start finish (workSlot index)) :
    NativeStored finish s := by
  constructor
  · intro i j
    have stored := before.basis i j
    rw [basisSlot_work] at stored ⊢
    exact (shadow_of_frame (frame _ (by have := i.isLt; have := j.isLt; omega))).trans stored
  · intro i j h
    have stored := before.coefficients i j h
    rw [coefficientSlot_work] at stored ⊢
    exact stored.frame (frame _ (by have := i.isLt; have := j.isLt; omega))
  · intro i
    have stored := before.determinants i
    rw [determinantSlot_work] at stored ⊢
    exact stored.frame (frame _ (by have := i.isLt; omega))

end HermiteSVP.RiscvCandidate.MainExecution
