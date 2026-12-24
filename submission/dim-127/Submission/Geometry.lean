import Mathlib
import Submission.LLLCore

namespace HermiteSVP.LLLGeometry

open scoped BigOperators

private theorem fin_entry {R : Type*} {n : Nat} (v : Vector R n) (i : Fin n) :
    v[i] = v[i.val] := rfl

/-- The squared Euclidean norm of one original integer row. -/
def rowNorm {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) : Int :=
  ∑ j : Fin m, (b.row i)[j] ^ 2

private theorem fold_sum {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem vector_norm_sum {R : Type*} [CommRing R] {n : Nat} (v : Vector R n) :
    v.normSq = ∑ i : Fin n, v[i] ^ 2 := by
  simpa only [Vector.normSq, Vector.dotProduct, Fin.foldl_eq_finRange_foldl, pow_two]
    using fold_sum (fun i : Fin n => v[i] * v[i])

theorem rowNorm_eq {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    rowNorm b i = (b.row i).normSq := (vector_norm_sum _).symm

theorem rowNorm_nonnegative {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    0 ≤ rowNorm b i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem norm_cast {m : Nat} (v : Vector Int m) :
    (Vector.map (fun x : Int => (x : Rat)) v).normSq = (v.normSq : Rat) := by
  rw [vector_norm_sum, vector_norm_sum]
  simp

private theorem sum_prefix {n : Nat} (f : Fin n → Rat) (i : Fin n)
    (above : ∀ j, i.val < j.val → f j = 0) :
    (∑ j, f j) = f i + ∑ j : Fin i.val, f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases last : i.val = n
    · have eqLast : i = Fin.last n := Fin.ext last
      subst i
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
    · have hi : i.val < n := by omega
      let previous : Fin n := ⟨i.val, hi⟩
      have tailZero : f (Fin.last n) = 0 := above _ hi
      rw [Fin.sum_univ_castSucc, tailZero, add_zero]
      have h := ih (fun j => f j.castSucc) previous (by
        intro j hj
        exact above j.castSucc hj)
      exact h

private theorem fold_vector_entry {α : Type*} {m : Nat} (xs : List α)
    (vectors : α → Vector Rat m) (weights : α → Rat) (start : Vector Rat m) (l : Fin m) :
    (xs.foldl (fun acc j => acc + weights j • vectors j) start)[l] =
      xs.foldl (fun acc j => acc + weights j * (vectors j)[l]) start[l] := by
  induction xs generalizing start with
  | nil => rfl
  | cons j js ih =>
    simpa only [List.foldl_cons, fin_entry, Vector.getElem_add, Vector.getElem_smul, smul_eq_mul]
      using ih (start + weights j • vectors j)

private theorem prefix_entry {n m : Nat} (coefficients : Hex.Matrix Rat n n)
    (rows : Hex.Matrix Rat n m) (i : Fin n) (l : Fin m) :
    (Hex.GramSchmidt.prefixCombination coefficients rows i.val i.isLt)[l] =
      ∑ j : Fin i.val, Hex.GramSchmidt.entry coefficients i ⟨j.val, by omega⟩ *
        (rows.row ⟨j.val, by omega⟩)[l] := by
  unfold Hex.GramSchmidt.prefixCombination
  rw [Fin.foldl_eq_finRange_foldl, fold_vector_entry]
  simpa only [Fin.foldl_eq_finRange_foldl, fin_entry, Vector.getElem_zero] using
    fold_sum (fun j : Fin i.val =>
      Hex.GramSchmidt.entry coefficients i ⟨j.val, by omega⟩ *
        (rows.row ⟨j.val, by omega⟩)[l])

private theorem vecMul_entry {n m : Nat} (coefficients : Vector Rat n)
    (rows : Hex.Matrix Rat n m) (l : Fin m) :
    (Hex.Matrix.vecMul coefficients rows)[l] =
      ∑ j : Fin n, coefficients[j] * (rows.row j)[l] := by
  change (rows.transpose * coefficients)[l] = _
  rw [Hex.Matrix.getElem_mulVec]
  unfold Vector.dotProduct
  have sum := fold_sum (fun j : Fin n => (rows.transpose.row l)[j] * coefficients[j])
  simpa only [Fin.foldl_eq_finRange_foldl, Hex.Matrix.getElem_row,
    Hex.Matrix.getElem_transpose, mul_comm] using sum

private theorem vector_add_entry {m : Nat} (u v : Vector Rat m) (l : Fin m) :
    (u + v)[l] = u[l] + v[l] := by
  simpa only [fin_entry] using Vector.getElem_add u v l.val l.isLt

private theorem coefficient_row {n : Nat} (coefficients : Hex.Matrix Rat n n) (i j : Fin n) :
    (coefficients.row i)[j] = Hex.GramSchmidt.entry coefficients i j := by
  rw [Hex.Matrix.getElem_row]
  rfl

/-- The original rational row is the full coefficient-weighted orthogonal row combination. -/
theorem row_representation {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    Vector.map (fun x : Int => (x : Rat)) (b.row i) =
      Hex.Matrix.vecMul ((Hex.GramSchmidt.Int.coeffs b).row i) (Hex.GramSchmidt.Int.basis b) := by
  apply Vector.ext
  intro l hl
  let position : Fin m := ⟨l, hl⟩
  change (Vector.map (fun x : Int => (x : Rat)) (b.row i))[position] =
    (Hex.Matrix.vecMul ((Hex.GramSchmidt.Int.coeffs b).row i) (Hex.GramSchmidt.Int.basis b))[position]
  rw [vecMul_entry]
  simp only [coefficient_row]
  rw [sum_prefix (fun j => Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
    ((Hex.GramSchmidt.Int.basis b).row j)[position]) i (by
      intro j above
      rw [Hex.GramSchmidt.Int.coeffs_upper b i.val j.val i.isLt j.isLt above]
      simp)]
  rw [Hex.GramSchmidt.Int.coeffs_diag, one_mul]
  have decomposition := congrArg (fun v : Vector Rat m => v[position])
    (Hex.GramSchmidt.Int.basis_decomposition b i.val i.isLt)
  simpa only [vector_add_entry, prefix_entry] using decomposition

/-- Squared norm as a sum of the squared Gram-Schmidt coefficients times orthogonal norms. -/
theorem rowNorm_decomposition {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    (rowNorm b i : Rat) = ∑ j : Fin n,
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j)^2 *
        ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  rw [rowNorm_eq, ← norm_cast, row_representation]
  rw [Hex.GramSchmidt.normSq_vecMul_of_orthogonal _ _ (by
    intro j k different
    exact Hex.GramSchmidt.Int.basis_orthogonal b j.val k.val j.isLt k.isLt
      (fun same => different (Fin.ext same)))]
  simpa only [coefficient_row, pow_two] using fold_sum (fun j : Fin n =>
    ((Hex.GramSchmidt.Int.coeffs b).row i)[j] *
      ((Hex.GramSchmidt.Int.coeffs b).row i)[j] *
        ((Hex.GramSchmidt.Int.basis b).row j).normSq)

/-- Every orthogonal squared norm is nonnegative, including singular inputs. -/
theorem orthogonal_norm_nonnegative {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  rw [vector_norm_sum]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A single nonnegative summand of the Gram-Schmidt norm decomposition. -/
theorem coefficient_term_le {n m : Nat} (b : Hex.Matrix Int n m) (i j : Fin n) :
    (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j)^2 *
      ((Hex.GramSchmidt.Int.basis b).row j).normSq ≤ (rowNorm b i : Rat) := by
  rw [rowNorm_decomposition]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (sq_nonneg _)
    (orthogonal_norm_nonnegative b k)) (Finset.mem_univ j)

/-- Orthogonalization cannot increase the squared norm of the row being processed. -/
theorem orthogonal_norm_le_row {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    ((Hex.GramSchmidt.Int.basis b).row i).normSq ≤ (rowNorm b i : Rat) := by
  have bound := coefficient_term_le b i i
  have diagonal : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i i = 1 :=
    Hex.GramSchmidt.Int.coeffs_diag b i.val i.isLt
  simpa only [diagonal, one_pow, one_mul] using bound

/-- Every stored Gram determinant of a valid independent state is positive. -/
theorem state_gram_positive {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (j : Fin (n+1)) :
    0 < (s.d.get j : Int) := by
  rcases j with ⟨j, hj⟩
  rw [valid.d_eq j hj]
  by_cases zero : j = 0
  · subst j
    simp only [Hex.GramSchmidt.Int.gramDet_zero]
    norm_num
  · exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos s.b independent j (by omega) (by omega)

/-- The stored determinants encode the exact rational orthogonal squared norm. -/
theorem state_norm_ratio {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (j : Fin n) :
    ((Hex.GramSchmidt.Int.basis s.b).row j).normSq =
      (s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩ : Rat) /
        (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Rat) := by
  rw [valid.d_eq, valid.d_eq]
  exact Hex.GramSchmidt.Int.basis_normSq s.b independent j.val j.isLt

/-- Cauchy-Schwarz in the scaled integer representation, without a rational denominator. -/
theorem scaled_coefficient_square {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (i j : Fin n) (below : j.val < i.val) :
    ((s.ν.getRow i).get j)^2 ≤ rowNorm s.b i *
      (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) *
      (s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩ : Int) := by
  let before : Int := s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let after : Int := s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩
  have beforePositive : 0 < before := state_gram_positive s valid independent _
  have afterPositive : 0 < after := state_gram_positive s valid independent _
  have beforeRat : (before : Rat) ≠ 0 := by exact_mod_cast (ne_of_gt beforePositive)
  have nonnegative : 0 ≤ (before : Rat) * (after : Rat) := by
    exact_mod_cast (mul_pos beforePositive afterPositive).le
  have bridge := HexLLLTheory.lllState_ν_eq_coeffs s valid i.val j.val i.isLt j.isLt below
  have representation : (((s.ν.getRow i).get j : Int) : Rat) =
      (after : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j := by
    exact bridge
  have ratio : ((Hex.GramSchmidt.Int.basis s.b).row j).normSq =
      (after : Rat) / (before : Rat) := state_norm_ratio s valid independent j
  have bound := coefficient_term_le s.b i j
  have result : ((((s.ν.getRow i).get j : Int) : Rat))^2 ≤
      (rowNorm s.b i : Rat) * (before : Rat) * (after : Rat) := by
    calc
      _ = ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j)^2 *
          ((Hex.GramSchmidt.Int.basis s.b).row j).normSq) *
          ((before : Rat) * (after : Rat)) := by
            rw [representation, ratio]
            field_simp
      _ ≤ (rowNorm s.b i : Rat) * ((before : Rat) * (after : Rat)) :=
        mul_le_mul_of_nonneg_right bound nonnegative
      _ = _ := by ring
  exact_mod_cast result

/-- Initial row bounds imply the consecutive Gram-determinant growth invariant. -/
theorem state_growth_of_rows {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (limit : Int)
    (rows : ∀ i : Fin n, rowNorm s.b i ≤ limit) (j : Fin n) :
    (s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩ : Int) ≤
      limit * (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) := by
  have rowBound : (rowNorm s.b j : Rat) ≤ (limit : Rat) := by exact_mod_cast rows j
  have normBound := (orthogonal_norm_le_row s.b j).trans rowBound
  rw [state_norm_ratio s valid independent j] at normBound
  have positive : (0 : Rat) < (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Rat) := by
    exact_mod_cast state_gram_positive s valid independent ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  have result := (div_le_iff₀ positive).mp normBound
  exact_mod_cast result

/-- A fully size-reduced row in at most four dimensions has norm at most twice
any common upper bound on the orthogonal squared norms. -/
theorem reduced_row_norm {n m : Nat} (b : Hex.Matrix Int n m) (small : n ≤ 4)
    (limit : Int) (nonnegative : 0 ≤ limit) (i : Fin n)
    (norms : ∀ j : Fin n, ((Hex.GramSchmidt.Int.basis b).row j).normSq ≤ (limit : Rat))
    (size : ∀ j : Fin n, j.val < i.val →
      4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j ≤ 1) :
    rowNorm b i ≤ 2 * limit := by
  have limitNonnegative : (0 : Rat) ≤ (limit : Rat) := by exact_mod_cast nonnegative
  have diagonal : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i i = 1 :=
    Hex.GramSchmidt.Int.coeffs_diag b i.val i.isLt
  have decomposition : (rowNorm b i : Rat) =
      ((Hex.GramSchmidt.Int.basis b).row i).normSq +
        ∑ j : Fin i.val,
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨j.val, by omega⟩)^2 *
            ((Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩).normSq := by
    rw [rowNorm_decomposition]
    rw [sum_prefix (fun j =>
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j)^2 *
        ((Hex.GramSchmidt.Int.basis b).row j).normSq) i (by
          intro j above
          have zero := Hex.GramSchmidt.Int.coeffs_upper b i.val j.val i.isLt j.isLt above
          rw [zero]
          simp)]
    simp only [diagonal, one_pow, one_mul]
  have termBound (j : Fin i.val) :
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨j.val, by omega⟩)^2 *
        ((Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩).normSq ≤ (limit : Rat) / 4 := by
    let index : Fin n := ⟨j.val, by omega⟩
    have centered := size index j.isLt
    have coefficientBound : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i index)^2 ≤ (1 : Rat)/4 := by
      nlinarith
    calc
      _ ≤ ((1 : Rat)/4) * ((Hex.GramSchmidt.Int.basis b).row index).normSq :=
        mul_le_mul_of_nonneg_right coefficientBound (orthogonal_norm_nonnegative b index)
      _ ≤ ((1 : Rat)/4) * (limit : Rat) :=
        mul_le_mul_of_nonneg_left (norms index) (by norm_num)
      _ = _ := by ring
  have prefixBound :
      (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨j.val, by omega⟩)^2 *
          ((Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩).normSq) ≤
        (i.val : Rat) * (limit : Rat) / 4 := by
    calc
      _ ≤ ∑ _j : Fin i.val, (limit : Rat)/4 := Finset.sum_le_sum (fun j _ => termBound j)
      _ = _ := by simp; ring
  have count : (i.val : Rat) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  have countBound := mul_le_mul_of_nonneg_right count limitNonnegative
  have result : (rowNorm b i : Rat) ≤ 2 * (limit : Rat) := by
    rw [decomposition]
    have rowBound := norms i
    linarith
  exact_mod_cast result

/-- State form of the size-reduced row bound, using only the stored determinant growth. -/
theorem state_reduced_row_norm {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (small : n ≤ 4)
    (limit : Int) (nonnegative : 0 ≤ limit) (i : Fin n)
    (growth : ∀ j : Fin n, (s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩ : Int) ≤
      limit * (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int))
    (size : ∀ j : Fin n, j.val < i.val →
      4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j ≤ 1) :
    rowNorm s.b i ≤ 2 * limit := by
  apply reduced_row_norm s.b small limit nonnegative i ?_ size
  intro j
  rw [state_norm_ratio s valid independent j]
  have positive : (0 : Rat) < (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Rat) := by
    exact_mod_cast state_gram_positive s valid independent ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  apply (div_le_iff₀ positive).mpr
  exact_mod_cast growth j

end HermiteSVP.LLLGeometry
