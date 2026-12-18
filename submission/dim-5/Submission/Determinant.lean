import Submission.Wide

namespace HermiteSVP.Cramer

def pair5 (B : Basis 5) (a b : Fin 5) : ℤ :=
  B 3 a * B 4 b - B 3 b * B 4 a

def triple (B : Basis 5) (a b c : Fin 5) : ℤ :=
  B 2 a * pair5 B b c - B 2 b * pair5 B a c + B 2 c * pair5 B a b

theorem decodeTriple {B : Basis 5} (h : EntriesFit 18 B) (a b c : Fin 5) :
    (low (triple B a b c)).toInt = triple B a b c := by
  let C : Basis 3 := B.submatrix ![2, 3, 4] ![a, b, c]
  have bd := bound3 (B := C) (fun i j => h _ _)
  rw [expansion, abs_le] at bd
  change -108086391056891904 ≤ triple B a b c ∧ triple B a b c ≤ 108086391056891904 at bd
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

def signed4 (B : Basis 5) (j : Fin 5) : ℤ :=
  (-1) ^ j.val * (B.submatrix Fin.succ j.succAbove).det

private theorem sum5 (f : Fin 5 → ℤ) :
    ∑ i, f i = f 0 + (f 1 + f 2 + f 3 + f 4) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  rfl

theorem expansion5 (B : Basis 5) :
    B.det = B 0 0 * signed4 B 0 + B 0 1 * signed4 B 1 + B 0 2 * signed4 B 2 +
      B 0 3 * signed4 B 3 + B 0 4 * signed4 B 4 := by
  rw [Matrix.det_succ_row_zero, sum5]
  unfold signed4
  ring

theorem bound5 {B : Basis 5} (h : EntriesFit 18 B) :
    |B.det| ≤ 148552804714245632987894906880 := by
  have term (j : Fin 5) : |B 0 j * signed4 B j| ≤ 29710560942849126597578981376 := by
    rw [abs_mul, signed4, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (entry h 0 j) (bound4 (fun i k => h i.succ (j.succAbove k))) (abs_nonneg _) (by decide)
  rw [expansion5]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (term 0) (term 1))) (term 2))) (term 3))) (term 4))

-- Odd cofactors swap the order within each pair of products. This lets
-- every accumulator use the same subtraction, addition, subtraction sequence.
theorem signed4_0 (B : Basis 5) :
    signed4 B 0 = B 1 1 * triple B 2 3 4 - B 1 2 * triple B 1 3 4 + B 1 3 * triple B 1 2 4 - B 1 4 * triple B 1 2 3 := by
  rw [signed4, expansion4]
  unfold cofactor
  simp only [expansion]
  change 1 * (B 1 1 * (1 * triple B 2 3 4) + B 1 2 * ((-1) * triple B 1 3 4) + B 1 3 * (1 * triple B 1 2 4) + B 1 4 * ((-1) * triple B 1 2 3)) = _
  ring

theorem signed4_1 (B : Basis 5) :
    signed4 B 1 = B 1 2 * triple B 0 3 4 - B 1 0 * triple B 2 3 4 + B 1 4 * triple B 0 2 3 - B 1 3 * triple B 0 2 4 := by
  rw [signed4, expansion4]
  unfold cofactor
  simp only [expansion]
  change (-1) * (B 1 0 * (1 * triple B 2 3 4) + B 1 2 * ((-1) * triple B 0 3 4) + B 1 3 * (1 * triple B 0 2 4) + B 1 4 * ((-1) * triple B 0 2 3)) = _
  ring

theorem signed4_2 (B : Basis 5) :
    signed4 B 2 = B 1 0 * triple B 1 3 4 - B 1 1 * triple B 0 3 4 + B 1 3 * triple B 0 1 4 - B 1 4 * triple B 0 1 3 := by
  rw [signed4, expansion4]
  unfold cofactor
  simp only [expansion]
  change 1 * (B 1 0 * (1 * triple B 1 3 4) + B 1 1 * ((-1) * triple B 0 3 4) + B 1 3 * (1 * triple B 0 1 4) + B 1 4 * ((-1) * triple B 0 1 3)) = _
  ring

theorem signed4_3 (B : Basis 5) :
    signed4 B 3 = B 1 1 * triple B 0 2 4 - B 1 0 * triple B 1 2 4 + B 1 4 * triple B 0 1 2 - B 1 2 * triple B 0 1 4 := by
  rw [signed4, expansion4]
  unfold cofactor
  simp only [expansion]
  change (-1) * (B 1 0 * (1 * triple B 1 2 4) + B 1 1 * ((-1) * triple B 0 2 4) + B 1 2 * (1 * triple B 0 1 4) + B 1 4 * ((-1) * triple B 0 1 2)) = _
  ring

theorem signed4_4 (B : Basis 5) :
    signed4 B 4 = B 1 0 * triple B 1 2 3 - B 1 1 * triple B 0 2 3 + B 1 2 * triple B 0 1 3 - B 1 3 * triple B 0 1 2 := by
  rw [signed4, expansion4]
  unfold cofactor
  simp only [expansion]
  change 1 * (B 1 0 * (1 * triple B 1 2 3) + B 1 1 * ((-1) * triple B 0 2 3) + B 1 2 * (1 * triple B 0 1 3) + B 1 3 * ((-1) * triple B 0 1 2)) = _
  ring

end HermiteSVP.Cramer
