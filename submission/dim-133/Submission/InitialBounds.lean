import Submission.Bound
import Submission.Geometry

namespace HermiteSVP.LLLInitialBounds

open LLLBounds LLLGeometry

/-- The complete input precision used for every cutoff through dimension four. -/
def EntryBound {n m : Nat} (b : Hex.Matrix Int n m) : Prop :=
  ∀ (i : Fin n) (j : Fin m), ((b.row i)[j]).natAbs < 131072

theorem entry_square {n m : Nat} (b : Hex.Matrix Int n m) (bounded : EntryBound b)
    (i : Fin n) (j : Fin m) : (b.row i)[j] ^ 2 ≤ (131072 : Int)^2 := by
  have entry := bounded i j
  have absolute : |(b.row i)[j]| < (131072 : Int) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast entry
  nlinarith [sq_abs ((b.row i)[j]), abs_nonneg ((b.row i)[j])]

/-- At most four 17-bit entries give initial squared row norm at most `A=2^36`. -/
theorem initial_rows {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 4)
    (bounded : EntryBound b) (i : Fin n) : rowNorm b i ≤ A := by
  have rowBound : rowNorm b i ≤ (m : Int) * (131072 : Int)^2 := by
    unfold rowNorm
    calc
      _ ≤ ∑ _j : Fin m, (131072 : Int)^2 :=
        Finset.sum_le_sum (fun j _ => entry_square b bounded i j)
      _ = _ := by simp
  have count : (m : Int) ≤ 4 := by exact_mod_cast width
  norm_num [A] at *
  omega

/-- Every entry of the initial Gram matrix has the same bound as the input row norms. -/
theorem initial_gram_entry_fin {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 4)
    (bounded : EntryBound b) (i j : Fin n) :
    |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.gramRows b) i.val j.val| ≤ A := by
  have each (k : Fin m) : |(b.row i)[k] * (b.row j)[k]| ≤ (131072 : Int)^2 := by
    have hi := bounded i k
    have hj := bounded j k
    have ai : |(b.row i)[k]| < (131072 : Int) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi
    have aj : |(b.row j)[k]| < (131072 : Int) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj
    rw [abs_mul]
    nlinarith [abs_nonneg ((b.row i)[k]), abs_nonneg ((b.row j)[k])]
  have dot : (b.row i).dotProduct (b.row j) =
      ∑ k : Fin m, (b.row i)[k] * (b.row j)[k] := by
    rw [HexMatrixTheory.dotProduct_eq]
    rfl
  have castWidth : (m : Int) ≤ 4 := by exact_mod_cast width
  calc
    _ = |(b.row i).dotProduct (b.row j)| := by
      simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows]
    _ = |∑ k : Fin m, (b.row i)[k] * (b.row j)[k]| := by rw [dot]
    _ ≤ ∑ k : Fin m, |(b.row i)[k] * (b.row j)[k]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, (131072 : Int)^2 := Finset.sum_le_sum (fun k _ => each k)
    _ ≤ A := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [A] at *; omega

/-- Out-of-range reads are zero, so the Gram-entry bound holds for all machine indices. -/
theorem initial_gram_entry {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 4)
    (bounded : EntryBound b) (i j : Nat) :
    |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.gramRows b) i j| ≤ A := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · exact initial_gram_entry_fin b width bounded ⟨i, hi⟩ ⟨j, hj⟩
    · simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows, hi, hj, A]
  · simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows, hi]
    change |((#[] : Array Int)[j]!)| ≤ A
    simp [A]

/-- Total-function view of the initial determinant vector, matching the native state adapter. -/
def initialDAt {n m : Nat} (b : Hex.Matrix Int n m) (i : Nat) : Int :=
  if h : i < n+1 then ((Lll.Core.initial b).d.get ⟨i, h⟩ : Int) else 0

/-- The initial state satisfies the positive Gram-growth invariant. -/
theorem initial_growth {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 4)
    (bounded : EntryBound b) (independent : b.independent) :
    GramGrowth n (initialDAt b) := by
  have valid := Lll.Core.initial_valid b
  have stateIndependent : (Lll.Core.initial b).b.independent := independent
  have rows : ∀ i : Fin n, rowNorm (Lll.Core.initial b).b i ≤ A :=
    initial_rows b width bounded
  constructor
  · simp only [initialDAt, show 0 < n+1 by omega, ↓reduceDIte]
    rw [valid.d_eq, Hex.GramSchmidt.Int.gramDet_zero]
    rfl
  · intro i hi
    simp only [initialDAt, show i < n+1 by omega, ↓reduceDIte]
    exact state_gram_positive (Lll.Core.initial b) valid stateIndependent ⟨i, by omega⟩
  · intro i hi
    simp only [initialDAt, show i+1 < n+1 by omega, show i < n+1 by omega, ↓reduceDIte]
    exact state_growth_of_rows (Lll.Core.initial b) valid stateIndependent A rows ⟨i, hi⟩

end HermiteSVP.LLLInitialBounds
