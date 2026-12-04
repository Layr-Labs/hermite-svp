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

theorem columnOutside_square (k j index : Nat)
    (hk : k < 8) (hj : j < 8) (hi : index < 8) : ColumnOutside k j (210+index) := by
  refine ⟨Or.inl (by omega),?_,?_⟩
  · intro c hc; simp only [reduceRowWork,Bool.false_eq_true,ite_false,Nat.zero_add]; omega
  · intro c hc; simp only [reduceRowWork,ite_true]; omega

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
  · intro i
    exact (before.squares i).frame (frame _ (by have := i.isLt; omega))

end HermiteSVP.RiscvCandidate.MainExecution
