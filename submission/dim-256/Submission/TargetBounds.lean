import Submission.StateBounds
import Submission.InputBasis

/-! Mixed-width bounds for the actual exact LLL core through cutoff1024.
These native-state bounds do not themselves assert execution of a machine image. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

namespace HermiteSVP.Lll.TargetBounds
open LLLBounds LLLGeometry

def A : Int := 2^1098
def rowLimit : Int := 2^1109
def coordinateLimit : Int := 2^555
def coefficientLimit : Int := 2^562182
def stageLimit (steps : Nat) : Int := 2^steps*coefficientLimit
def boundaryNuLimit (j : Nat) : Int := 2^(1098*(j+1)+6)

private theorem A_pos : 0<A := by norm_num [A]
private theorem A_one : 1≤A := by norm_num [A]
private theorem coefficientLimit_pos : 0<coefficientLimit := by unfold coefficientLimit; positivity

theorem stageLimit_positive (steps : Nat) : 0<stageLimit steps := by
  unfold stageLimit coefficientLimit
  positivity

/-- Bounds on the positive leading Gram determinants, stated without division. -/
structure GramGrowth (n : Nat) (d : Nat → Int) : Prop where
  first : d 0 = 1
  positive : ∀ i ≤ n, 0 < d i
  growth : ∀ i < n, d (i+1) ≤ A * d i

theorem GramGrowth.power {n : Nat} {d : Nat → Int} (h : GramGrowth n d)
    (j : Nat) (hj : j ≤ n) : d j ≤ A ^ j := by
  induction j with
  | zero => simpa [h.first]
  | succ j ih =>
    have lower : j ≤ n := by omega
    calc
      d (j+1) ≤ A * d j := h.growth j (by omega)
      _ ≤ A * A^j := mul_le_mul_of_nonneg_left (ih lower) A_pos.le
      _ = A^(j+1) := by ring

/-- The only changed Gram determinant after a Lovász swap remains compatible
with all neighboring norm-ratio bounds. Exact numerator division is explicit. -/
theorem GramGrowth.swap {n k : Nat} {d : Nat → Int} (h : GramGrowth n d)
    (hk : 0 < k) (hkn : k < n) (next pivot : Int)
    (positive : 0 < next) (decreases : next ≤ d k)
    (exactDivision : next * d k = d (k+1) * d (k-1) + pivot^2) :
    GramGrowth n (fun i => if i = k then next else d i) := by
  constructor
  · simpa [show 0 ≠ k by omega] using h.first
  · intro i hi
    split
    · exact positive
    · exact h.positive i hi
  · intro i hi
    by_cases current : i = k
    · subst i
      simp only [ite_true, show k+1 ≠ k by omega, ite_false]
      have previous := h.growth (k-1) (by omega)
      rw [show k-1+1 = k by omega] at previous
      have prevPositive := h.positive (k-1) (by omega)
      have productBound := mul_le_mul_of_nonneg_left previous positive.le
      have product : d (k+1) * d (k-1) ≤ (A * next) * d (k-1) := by
        nlinarith [sq_nonneg pivot]
      exact (mul_le_mul_iff_left₀ prevPositive).mp product
    · by_cases upper : i+1 = k
      · simp only [upper, ite_true, current, ite_false]
        exact decreases.trans (by simpa only [upper] using h.growth i hi)
      · simpa only [current, upper, ite_false] using h.growth i hi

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

/-- A fully size-reduced row in at most1024 dimensions has norm at most 2048 times
any common upper bound on the orthogonal squared norms. -/
theorem reduced_row_norm {n m : Nat} (b : Hex.Matrix Int n m) (small : n ≤ 1024)
    (limit : Int) (nonnegative : 0 ≤ limit) (i : Fin n)
    (norms : ∀ j : Fin n, ((Hex.GramSchmidt.Int.basis b).row j).normSq ≤ (limit : Rat))
    (size : ∀ j : Fin n, j.val < i.val →
      4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j ≤ 1) :
    rowNorm b i ≤ 2048 * limit := by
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
  have count : (i.val : Rat) ≤ 1024 := by exact_mod_cast (show i.val ≤ 1024 by omega)
  have countBound := mul_le_mul_of_nonneg_right count limitNonnegative
  have result : (rowNorm b i : Rat) ≤ 2048 * (limit : Rat) := by
    rw [decomposition]
    have rowBound := norms i
    linarith
  exact_mod_cast result

/-- State form of the size-reduced row bound, using only the stored determinant growth. -/
theorem state_reduced_row_norm {n m : Nat} (s : Hex.Internal.LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (small : n ≤ 1024)
    (limit : Int) (nonnegative : 0 ≤ limit) (i : Fin n)
    (growth : ∀ j : Fin n, (s.d.get ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩ : Int) ≤
      limit * (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int))
    (size : ∀ j : Fin n, j.val < i.val →
      4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j ≤ 1) :
    rowNorm s.b i ≤ 2048 * limit := by
  apply reduced_row_norm s.b small limit nonnegative i ?_ size
  intro j
  rw [state_norm_ratio s valid independent j]
  have positive : (0 : Rat) < (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Rat) := by
    exact_mod_cast state_gram_positive s valid independent ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  apply (div_le_iff₀ positive).mpr
  exact_mod_cast growth j


/-- Full272-bit challenge precision, even when the actual dimension is smaller. -/
def EntryBound {n m : Nat} (basis : Hex.Matrix Int n m) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, ((basis.row i)[j]).natAbs < 2^544

theorem entry_square {n m : Nat} (b : Hex.Matrix Int n m) (bounded : EntryBound b)
    (i : Fin n) (j : Fin m) : (b.row i)[j] ^ 2 ≤ (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int)^2 := by
  have entry := bounded i j
  have absolute : |(b.row i)[j]| < (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) := by
    rw [← Int.natCast_natAbs, show (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) = ((2 ^ 544 : Nat) : Int) by norm_num]
    exact_mod_cast entry
  nlinarith [sq_abs ((b.row i)[j]), abs_nonneg ((b.row i)[j])]

/-- The row count and magnitude limit imply the squared norm bound `A`. -/
theorem initial_rows {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : EntryBound b) (i : Fin n) : rowNorm b i ≤ A := by
  have rowBound : rowNorm b i ≤ (m : Int) * (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int)^2 := by
    unfold rowNorm
    calc
      _ ≤ ∑ _j : Fin m, (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int)^2 :=
        Finset.sum_le_sum (fun j _ => entry_square b bounded i j)
      _ = _ := by simp
  have count : (m : Int) ≤ 1024 := by exact_mod_cast width
  norm_num [A] at *
  omega

/-- Every entry of the initial Gram matrix has the same bound as the input row norms. -/
theorem initial_gram_entry_fin {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : EntryBound b) (i j : Fin n) :
    |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.gramRows b) i.val j.val| ≤ A := by
  have each (k : Fin m) : |(b.row i)[k] * (b.row j)[k]| ≤ (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int)^2 := by
    have hi := bounded i k
    have hj := bounded j k
    have ai : |(b.row i)[k]| < (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) := by
      rw [← Int.natCast_natAbs, show (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) = ((2 ^ 544 : Nat) : Int) by norm_num]
      exact_mod_cast hi
    have aj : |(b.row j)[k]| < (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) := by
      rw [← Int.natCast_natAbs, show (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int) = ((2 ^ 544 : Nat) : Int) by norm_num]
      exact_mod_cast hj
    rw [abs_mul]
    nlinarith [abs_nonneg ((b.row i)[k]), abs_nonneg ((b.row j)[k])]
  have dot : (b.row i).dotProduct (b.row j) =
      ∑ k : Fin m, (b.row i)[k] * (b.row j)[k] := by
    rw [HexMatrixTheory.dotProduct_eq]
    rfl
  have castWidth : (m : Int) ≤ 1024 := by exact_mod_cast width
  calc
    _ = |(b.row i).dotProduct (b.row j)| := by
      simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows]
    _ = |∑ k : Fin m, (b.row i)[k] * (b.row j)[k]| := by rw [dot]
    _ ≤ ∑ k : Fin m, |(b.row i)[k] * (b.row j)[k]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416 : Int)^2 := Finset.sum_le_sum (fun k _ => each k)
    _ ≤ A := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [A] at *; omega

/-- Out-of-range reads are zero, so the Gram-entry bound holds for all machine indices. -/
theorem initial_gram_entry {n m : Nat} (b : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : EntryBound b) (i j : Nat) :
    |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.gramRows b) i j| ≤ A := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · exact initial_gram_entry_fin b width bounded ⟨i, hi⟩ ⟨j, hj⟩
    · simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows, hi, hj, A]
  · simp [Hex.GramSchmidt.Int.getArrayEntry, Hex.GramSchmidt.Int.gramRows, hi]
    change |((#[] : Array Int)[j]!)| ≤ A
    simp [A]


theorem initial_growth {n m : Nat} (basis : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : EntryBound basis) (independent : basis.independent) :
    GramGrowth n (dAt (Core.initial basis)) := by
  have valid := Core.initial_valid basis
  have stateIndependent : (Core.initial basis).b.independent := independent
  have rows : ∀ i : Fin n, rowNorm (Core.initial basis).b i ≤ A :=
    initial_rows basis width bounded
  constructor
  · simp only [dAt, show 0 < n+1 by omega, ↓reduceDIte]
    simp only [D]
    rw [valid.d_eq, Hex.GramSchmidt.Int.gramDet_zero]
    rfl
  · intro i hi
    simp only [dAt, show i < n+1 by omega, ↓reduceDIte]
    exact state_gram_positive (Core.initial basis) valid stateIndependent ⟨i, by omega⟩
  · intro i hi
    simp only [dAt, show i+1 < n+1 by omega, show i < n+1 by omega, ↓reduceDIte]
    exact state_growth_of_rows (Core.initial basis) valid stateIndependent A rows ⟨i, hi⟩

structure Boundary {n m : Nat} (state : NativeState n m) : Prop where
  valid : state.Valid
  independent : state.b.independent
  gram : GramGrowth n (dAt state)
  rows : ∀ i : Fin n, rowNorm state.b i ≤ rowLimit

theorem Boundary.initial {n m : Nat} (basis : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : EntryBound basis) (independent : basis.independent) : Boundary (Core.initial basis) := by
  refine ⟨Core.initial_valid basis,independent,initial_growth basis width bounded independent,?_⟩
  intro i
  have bound := initial_rows basis width bounded i
  change rowNorm basis i ≤ rowLimit
  norm_num [A,rowLimit] at bound ⊢
  omega

theorem Boundary.coordinate {n m : Nat} {state : NativeState n m} (boundary : Boundary state)
    (i : Fin n) (c : Fin m) : |B state i c| < coordinateLimit := by
  have square := row_coordinate_square state.b i c
  have bound := boundary.rows i
  change (B state i c)^2 ≤ rowNorm state.b i at square
  norm_num [rowLimit,coordinateLimit] at bound ⊢
  nlinarith [sq_abs (B state i c),abs_nonneg (B state i c)]

theorem Boundary.determinant {n m : Nat} {state : NativeState n m} (boundary : Boundary state)
    (j : Fin (n+1)) : 0 < D state j ∧ D state j ≤ 2^(1098*j.val) := by
  have positive := boundary.gram.positive j.val (by omega)
  have power := boundary.gram.power j.val (by omega)
  simpa only [dAt_fin,A,← pow_mul] using And.intro positive power

/-- Permanent fraction-free coefficients use their own column precision. -/
theorem Boundary.coefficient {n m : Nat} {state : NativeState n m} (boundary : Boundary state)
    (i j : Fin n) (below : j.val < i.val) : |Nu state i j| < boundaryNuLimit j.val := by
  have projection := scaled_coefficient_square state boundary.valid boundary.independent i j below
  change (Nu state i j)^2 ≤ rowNorm state.b i*D state j.castSucc*D state j.succ at projection
  have row := boundary.rows i
  have dj := boundary.determinant j.castSucc
  have dj1 := boundary.determinant j.succ
  have first := mul_le_mul row dj.2 dj.1.le (by norm_num [rowLimit] : (0:Int) ≤ rowLimit)
  have second := mul_le_mul first dj1.2 dj1.1.le (by unfold rowLimit; positivity : (0:Int) ≤ rowLimit*2^(1098*j.val))
  have square : (Nu state i j)^2 ≤ 2^(2196*j.val+2207) := by
    have exponent : rowLimit*2^(1098*j.val)*2^(1098*(j.val+1))=2^(2196*j.val+2207) := by
      unfold rowLimit
      simp only [← pow_add]
      congr 1
      omega
    exact projection.trans (by simpa only [Fin.val_castSucc,Fin.val_succ,exponent] using second)
  have power : (boundaryNuLimit j.val)^2=2*2^(2196*j.val+2207) := by
    unfold boundaryNuLimit
    rw [← pow_mul,← pow_succ']
    congr 1
    omega
  have positive : 0<(2:Int)^(2196*j.val+2207) := by positivity
  have limitPositive : 0<boundaryNuLimit j.val := by unfold boundaryNuLimit; positivity
  nlinarith [sq_abs (Nu state i j),abs_nonneg (Nu state i j)]

/-- A common ratio bound controls the temporary row during descending reduction. -/
theorem Boundary.coefficient_ratio {n m : Nat} {state : NativeState n m} (boundary : Boundary state)
    (small : n ≤ 1024) (i j : Fin n) (below : j.val < i.val) :
    |Nu state i j| ≤ coefficientLimit*D state j.succ := by
  have projection := scaled_coefficient_square state boundary.valid boundary.independent i j below
  change (Nu state i j)^2 ≤ rowNorm state.b i*D state j.castSucc*D state j.succ at projection
  have row := boundary.rows i
  have dj := boundary.gram.power j.val (by omega)
  have djPositive := (boundary.determinant j.castSucc).1
  have dj1Positive := (boundary.determinant j.succ).1
  have djBound : D state j.castSucc ≤ A^1023 := by
    have power : A^j.val ≤ A^1023 := pow_le_pow_right₀ A_one (by omega)
    exact (by simpa [dAt,D,Fin.castSucc,Fin.castAdd,Fin.castLE,Nat.lt_succ_of_lt j.isLt] using dj : D state j.castSucc ≤ A^j.val).trans power
  have first := mul_le_mul row djBound djPositive.le (by norm_num [rowLimit] : (0:Int) ≤ rowLimit)
  have second := mul_le_mul_of_nonneg_right first dj1Positive.le
  have square : (Nu state i j)^2 ≤ coefficientLimit^2*D state j.succ := by
    have sizes : rowLimit*A^1023 ≤ coefficientLimit^2 := by
      unfold rowLimit A coefficientLimit
      rw [← pow_mul,← pow_add,← pow_mul]
      exact pow_le_pow_right₀ (by decide) (by decide)
    exact projection.trans (second.trans (mul_le_mul_of_nonneg_right sizes dj1Positive.le))
  have bigger : D state j.succ ≤ (D state j.succ)^2 := by nlinarith
  have product := mul_le_mul_of_nonneg_left bigger (sq_nonneg coefficientLimit)
  have final : (Nu state i j)^2 ≤ (coefficientLimit*D state j.succ)^2 := by nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg coefficientLimit_pos.le dj1Positive.le)).mp
    (by simpa only [sq_abs] using final)

/-- A descending size-reduction phase. Earlier rows stay centered, every other
row retains its boundary bounds, and only the target row's bound grows. -/
structure SizeBounds {n m : Nat} (k : Fin n) (M : Int) (s : NativeState n m) : Prop where
  positive : ∀ j : Fin (n+1), 0 < D s j
  earlierCoefficients : ∀ (i : Fin n), i.val < k.val → ∀ (j : Fin n), j.val < i.val →
    2*|Nu s i j| ≤ D s j.succ
  otherCoefficients : ∀ (i : Fin n), i ≠ k → ∀ (j : Fin n), j.val < i.val →
    |Nu s i j| < boundaryNuLimit j.val
  otherCoordinates : ∀ (i : Fin n), i ≠ k → ∀ c : Fin m, |B s i c| < coordinateLimit
  coefficients : ∀ j : Fin n, j.val < k.val → |Nu s k j| ≤ M * D s j.succ
  coordinates : ∀ c : Fin m, |B s k c| ≤ M * coordinateLimit

theorem SizeBounds.mono {n m : Nat} {k : Fin n} {M N : Int} {s : NativeState n m}
    (h : SizeBounds k M s) (bigger : M ≤ N) : SizeBounds k N s := by
  refine ⟨h.positive, h.earlierCoefficients, h.otherCoefficients, h.otherCoordinates, ?_, ?_⟩
  · intro j hj
    exact (h.coefficients j hj).trans (mul_le_mul_of_nonneg_right bigger (h.positive _).le)
  · intro c
    exact (h.coordinates c).trans (mul_le_mul_of_nonneg_right bigger (by norm_num [coordinateLimit]))

/-- The actual pinned Hex single-column update preserves the phase invariant,
with at most a factor of two increase in the target row's bound. -/
theorem SizeBounds.column {n m : Nat} {k : Fin n} {M : Int} {s : NativeState n m}
    (h : SizeBounds k M s) (Mpositive : 0 < M) (j : Fin n) (hjk : j.val < k.val) :
    SizeBounds k (2*M) (s.sizeReduceColumn j k hjk) := by
  have wider := h.mono (by omega : M ≤ 2*M)
  by_cases reduce : WantsReduce s j k
  · have quotientEq : Q s j k = nearest (Nu s k j) (D s j.succ) := nearest_matches _ _
    have quotientBound : |Q s j k| ≤ M := by
      rw [quotientEq]
      exact nearest_abs_le (h.positive j.succ) (h.coefficients j hjk)
    constructor
    · intro l
      rw [column_D]
      exact h.positive l
    · intro i hik l hli
      have other : i ≠ k := by intro eq; subst i; omega
      rw [column_Nu_other s j k hjk reduce i l other, column_D]
      exact h.earlierCoefficients i hik l hli
    · intro i other l hli
      rw [column_Nu_other s j k hjk reduce i l other]
      exact h.otherCoefficients i other l hli
    · intro i other c
      rw [column_B s j k hjk reduce i c, ite_eq_right other]
      exact h.otherCoordinates i other c
    · intro l hlk
      rw [column_Nu_target s j k hjk reduce l, column_D]
      by_cases pivot : j.val = l.val
      · rw [ite_eq_left pivot]
        have same : l = j := Fin.ext pivot.symm
        subst l
        have centered := nearest_centered (z := Nu s k j) (h.positive j.succ)
        rw [← quotientEq] at centered
        have positive := h.positive j.succ
        have factor := mul_nonneg (by omega : 0 ≤ 2*M-1) positive.le
        nlinarith
      · rw [ite_eq_right pivot]
        by_cases earlier : l.val < j.val
        · rw [ite_eq_left earlier]
          exact coefficient_update Mpositive.le (h.coefficients l hlk)
            (h.earlierCoefficients j hjk l earlier) quotientBound
        · rw [ite_eq_right earlier]
          exact wider.coefficients l hlk
    · intro c
      rw [column_B s j k hjk reduce k c, ite_eq_left rfl]
      have other : j ≠ k := by intro eq; subst j; omega
      exact coordinate_update Mpositive.le (h.coordinates c) (h.otherCoordinates j other c).le quotientBound
  · have unchanged : s.sizeReduceColumn j k hjk = s := by
      unfold Hex.Internal.LLLState.sizeReduceColumn
      dsimp only
      dsimp only [WantsReduce, Nu] at reduce
      split
      · rename_i actual
        exact False.elim (reduce actual)
      · rfl
    rw [unchanged]
    exact wider

/-- Every actual column call in a phase is bounded, for any visitation list. -/
theorem SizeBounds.fold {n m : Nat} {k : Fin n} (xs : List (Fin k.val))
    (s : NativeState n m) (M : Int) (positive : 0 < M) (h : SizeBounds k M s) :
    SizeBounds k (2^xs.length*M)
      (xs.foldl (fun state j => state.sizeReduceColumn
        ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) s) := by
  induction xs generalizing s M with
  | nil => simpa using h
  | cons j js ih =>
    have next := h.column positive ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt
    have result := ih _ (2*M) (by omega) next
    simpa only [List.foldl_cons, List.length_cons, pow_succ, mul_assoc] using result

/-- The complete pinned descending size-reduction phase has at most `k` doublings. -/
theorem SizeBounds.phase {n m : Nat} {k : Fin n} {s : NativeState n m}
    (h : SizeBounds k coefficientLimit s) :
    SizeBounds k (stageLimit k.val) (s.sizeReduce k.val) := by
  unfold Hex.Internal.LLLState.sizeReduce
  rw [dite_eq_left k.isLt]
  have result := SizeBounds.fold (List.finRange k.val).reverse s coefficientLimit
    coefficientLimit_pos h
  simpa [Fin.foldr_eq_finRange_foldr, stageLimit] using result

/-- Initialize the phase bound from the actual valid LLL prefix. -/
theorem Boundary.phase_start {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n ≤ 1024) (k : Fin n) (δ : Rat) (reduced : Hex.prefixLLLReduced s.b k.val δ) :
    SizeBounds k coefficientLimit s := by
  have positive (j : Fin (n+1)) : 0 < D s j := by
    simpa using h.gram.positive j.val (by omega)
  have coordinate (i : Fin n) (c : Fin m) : |B s i c| ≤ coordinateLimit :=
    (h.coordinate i c).le
  have coefficient (i j : Fin n) (below : j.val < i.val) :
      |Nu s i j| ≤ coefficientLimit*D s j.succ := h.coefficient_ratio small i j below
  constructor
  · exact positive
  · intro i before j below
    apply centered_integer s h.valid positive i j below
    exact reduced.1 i.val j.val before i.isLt below
  · intro i _ j below; exact h.coefficient i j below
  · intro i _ c; exact h.coordinate i c
  · intro j below; exact coefficient k j below
  · intro c
    exact (coordinate k c).trans (by
      have one : 1 ≤ coefficientLimit := coefficientLimit_pos
      simpa using mul_le_mul_of_nonneg_right one (by norm_num [coordinateLimit]))

/-- Completing an actual descending phase resets the growing row to its boundary norm. -/
theorem Boundary.phase {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n ≤ 1024) (k : Fin n) : Boundary (s.sizeReduce k.val) := by
  have valid := Hex.Internal.LLLState.sizeReduce_valid s k.val h.valid
  have independent := Hex.Internal.LLLState.sizeReduce_independent s k.val
    h.independent h.valid valid
  refine ⟨valid,independent,?_,?_⟩
  · rw [phase_dAt]
    exact h.gram
  · intro i
    by_cases same : i = k
    · subst i
      change rowNorm (s.sizeReduce k.val).b k ≤ 2048*A
      apply state_reduced_row_norm _ valid independent small A
        (by norm_num [A]) k
      · intro j
        have growth := h.gram.growth j.val j.isLt
        change D (s.sizeReduce k.val) j.succ ≤ A*D (s.sizeReduce k.val) j.castSucc
        simp only [D,Hex.Internal.LLLState.sizeReduce_d]
        simpa [dAt, D, Fin.castSucc,Fin.castAdd,Fin.castLE, Fin.succ, Nat.lt_succ_of_lt j.isLt, Nat.succ_lt_succ j.isLt] using growth
      · intro j below
        exact Hex.Internal.LLLState.sizeReduce_size_reduced s k.val k.isLt h.valid h.independent j.val below
    · have row := phase_row_other s k i same
      have norm : LLLGeometry.rowNorm (s.sizeReduce k.val).b i = LLLGeometry.rowNorm s.b i := by
        rw [LLLGeometry.rowNorm_eq,LLLGeometry.rowNorm_eq]
        exact congrArg Vector.normSq row
      rw [norm]
      exact h.rows i

/-- Lovász failure preserves the global norm and determinant boundary invariant. -/
theorem Boundary.swap {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (k : Fin n) (positive : 0 < k.val)
    (failed : 100*(D s k.succ * D s (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu s k (Hex.GramSchmidt.prevRow k positive)^2) < 99*(D s k.castSucc)^2) :
    Boundary (s.swapStep k.val) := by
  have valid := Hex.Internal.LLLState.swapStep_valid s k.val h.independent h.valid
  have independent := Hex.Internal.LLLState.swapStep_independent s k.val
    h.independent h.valid positive k.isLt
  refine ⟨valid,independent,?_,?_⟩
  · rw [swap_dAt s k positive]
    have oldPositive := LLLGeometry.state_gram_positive s h.valid h.independent k.castSucc
    have nextPositive := LLLGeometry.state_gram_positive _ valid independent k.castSucc
    have product := swap_pivot_product s h.valid h.independent k positive
    have decreases : D (s.swapStep k.val) k.castSucc ≤ D s k.castSucc := by
      have nextProduct : D (s.swapStep k.val) k.castSucc * D s k.castSucc <
          D s k.castSucc * D s k.castSucc := by nlinarith [sq_nonneg (D s k.castSucc)]
      exact (lt_of_mul_lt_mul_right nextProduct oldPositive.le).le
    apply h.gram.swap positive k.isLt (D (s.swapStep k.val) k.castSucc)
      (Nu s k (Hex.GramSchmidt.prevRow k positive)) nextPositive
    · simpa [dAt,D,Fin.castSucc,Fin.castAdd,Fin.castLE,Nat.lt_succ_of_lt k.isLt] using decreases
    · simpa [dAt,D,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,Hex.GramSchmidt.prevRow,
        Nat.lt_succ_of_lt k.isLt,Nat.succ_lt_succ k.isLt,
        show k.val-1<n+1 by omega] using product
  · intro i
    rw [LLLGeometry.rowNorm_eq,swap_basis s k positive]
    by_cases atK : i=k
    · subst i
      rw [Hex.Matrix.row_rowSwap_right,← LLLGeometry.rowNorm_eq]
      exact h.rows _
    · by_cases atPrevious : i=Hex.GramSchmidt.prevRow k positive
      · subst i
        rw [Hex.Matrix.row_rowSwap_left,← LLLGeometry.rowNorm_eq]
        exact h.rows _
      · rw [Hex.Matrix.row_rowSwap_of_ne s.b atPrevious atK,← LLLGeometry.rowNorm_eq]
        exact h.rows i


private theorem power_step (exponent : Nat) : (2:Int)^exponent < 2^(exponent+1) := by
  rw [pow_succ]
  have positive : (0:Int)<2^exponent := by positivity
  omega

/-- A phase quotient has at most283655+steps strict magnitude bits. -/
theorem SizeBounds.quotient_bits {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : SizeBounds k (stageLimit steps) state) (j : Fin n) (below : j.val < k.val) :
    |Q state j k| < 2^(steps+562183) := by
  have bound : |Q state j k| ≤ stageLimit steps := by
    have quotientEq : Q state j k=nearest (Nu state k j) (D state j.succ) := nearest_matches _ _
    rw [quotientEq]
    exact nearest_abs_le (phase.positive j.succ) (phase.coefficients j below)
  calc
    _ ≤ stageLimit steps := bound
    _ = 2^(steps+562182) := by simp [stageLimit,coefficientLimit,pow_add]
    _ < 2^(steps+562183) := by simpa [Nat.add_assoc] using power_step (steps+562182)

private theorem stageLimit_eq (steps : Nat) : stageLimit steps = (2 : Int) ^ (steps + 562182) := by
  rw [stageLimit, coefficientLimit, pow_add]

private theorem stage_coord_lt {steps a b c d : Nat} {x : Int}
    (hx : x ≤ (2 : Int) ^ (steps + a) * (2 : Int) ^ b) (hc : steps + a + b = c) (hd : c + 1 = d) :
    x < (2 : Int) ^ d := by
  rw [← pow_add, hc] at hx
  rw [← hd]
  exact hx.trans_lt (power_step c)

/-- Current-row basis coordinates are wide only during the phase. -/
theorem SizeBounds.coordinate_bits {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : SizeBounds k (stageLimit steps) state) (c : Fin m) :
    |B state k c| < 2^(steps+562738) := by
  have h := phase.coordinates c
  rw [stageLimit_eq, coordinateLimit] at h
  exact stage_coord_lt (c := steps + 562737) h (by omega) (by omega)

/-- Temporary coefficients retain a bound indexed by their determinant column. -/
theorem SizeBounds.coefficient_bits {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : SizeBounds k (stageLimit steps) state) (gram : GramGrowth n (dAt state))
    (j : Fin n) (below : j.val < k.val) :
    |Nu state k j| < 2^(steps+562183+1098*(j.val+1)) := by
  have determinant : D state j.succ ≤ 2^(1098*(j.val+1)) := by
    calc
      D state j.succ = dAt state j.succ.val := (dAt_fin state j.succ).symm
      _ ≤ A^j.succ.val := gram.power j.succ.val (by omega)
      _ = 2^(1098*(j.val+1)) := by rw [A,← pow_mul]; rfl
  calc
    _ ≤ stageLimit steps*D state j.succ := phase.coefficients j below
    _ ≤ stageLimit steps*2^(1098*(j.val+1)) :=
      mul_le_mul_of_nonneg_left determinant (stageLimit_positive steps).le
    _ = 2^(steps+562182+1098*(j.val+1)) := by
      simp only [stageLimit,coefficientLimit,← pow_add]
    _ < 2^(steps+562183+1098*(j.val+1)) := by
      have h := power_step (steps+562182+1098*(j.val+1))
      convert h using 1 <;> congr 1 <;> omega

/-- Uniform strict quotient bound for the full descending reduction. -/
theorem SizeBounds.quotient_bound {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 1023) (phase : SizeBounds k (stageLimit steps) state)
    (j : Fin n) (below : j.val < k.val) : |Q state j k| < 2^563206 :=
  (phase.quotient_bits j below).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem SizeBounds.coordinate_bound {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 1023) (phase : SizeBounds k (stageLimit steps) state)
    (c : Fin m) : |B state k c| < 2^563761 :=
  (phase.coordinate_bits c).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem SizeBounds.coefficient_bound {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 1023) (phase : SizeBounds k (stageLimit steps) state)
    (gram : GramGrowth n (dAt state)) (j : Fin n) (below : j.val < k.val) :
    |Nu state k j| < 2^(563206+1098*(j.val+1)) :=
  (phase.coefficient_bits gram j below).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Every reachable outer-loop state satisfies the universal arithmetic boundary invariant. -/
theorem reachable_boundary {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m} {k : Nat}
    (small : n ≤ 1024) (width : m ≤ 1024) (bounded : EntryBound basis)
    (independent : basis.independent) (reachable : Reachable basis k s) : Boundary s := by
  induction reachable with
  | initial => exact Boundary.initial basis width bounded independent
  | advance k positive before passes ih => exact ih.phase small k
  | swap k positive before fails ih =>
    apply (ih.phase small k).swap k positive
    exact lt_of_not_ge fails

/-- The reduced-prefix invariant holds on the same native control-flow transitions. -/
theorem reachable_reduced {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m} {k : Nat}
    (small : n ≤ 1024) (width : m ≤ 1024) (bounded : EntryBound basis)
    (independent : basis.independent) (reachable : Reachable basis k s) :
    Hex.prefixLLLReduced s.b k (99/100) := by
  induction reachable with
  | initial =>
    constructor
    · intro i j before inside below
      omega
    · intro i before inside
      omega
  | @advance s k positive before passes ih =>
    have boundary := reachable_boundary small width bounded independent before
    have after := boundary.phase small k
    apply Hex.prefixLLLReduced.advance k.isLt
      (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced s k.val (99/100) ih)
    · intro j below
      exact Hex.Internal.LLLState.sizeReduce_size_reduced s k.val k.isLt boundary.valid
        boundary.independent j below
    · intro _
      have iff := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair (s.sizeReduce k.val)
        k.val k.isLt positive after.valid after.independent
        (by norm_num : (1:Rat)/4 < 99/100) (by norm_num : (99:Rat)/100 ≤ 1)
      apply iff.mp
      norm_num
      change Lovasz (s.sizeReduce k.val) k positive at passes
      simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
        Hex.GramSchmidt.prevRow] using passes
  | swap k positive before fails ih =>
    exact Hex.Internal.LLLState.swapStep_prefixLLLReduced _ k.val (99/100)
      (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced _ k.val (99/100) ih)


/-- Every bounded list of real native column updates obeys the mixed-width phase invariant. -/
theorem reachable_phase {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    (small : n ≤ 1024) (width : m ≤ 1024) (bounded : EntryBound basis)
    (independent : basis.independent) (k : Fin n) (reachable : Reachable basis k.val state)
    (indices : List (Fin k.val)) :
    SizeBounds k (stageLimit indices.length)
      (indices.foldl (fun state j => state.sizeReduceColumn
        ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) state) ∧
    GramGrowth n (dAt (indices.foldl (fun state j => state.sizeReduceColumn
        ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) state)) := by
  have boundary := reachable_boundary small width bounded independent reachable
  have initial := boundary.phase_start small k (99/100)
    (reachable_reduced small width bounded independent reachable)
  constructor
  · exact SizeBounds.fold indices state coefficientLimit coefficientLimit_pos initial
  · rw [fold_dAt]
    exact boundary.gram

/-- Every accepted precision through1024 gives the full272-bit native entry bound. -/
theorem fromBasis_entries {p n : Nat} (precision : p ≤ 1024) (basis : Basis n)
    (input : RiscvDimensionInput p basis) : EntryBound (LLLInputBasis.fromBasis basis) := by
  have ceiling : p ⌈/⌉ 4 ≤ 256 := (ceilDiv_le_iff_le_mul (by decide)).mpr (by omega)
  have bits : riscvDimensionEntryBits p ≤ 544 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    omega
  intro i j
  rw [LLLInputBasis.entry_fromBasis]
  exact (input.2 j i).trans_le (Nat.pow_le_pow_right (by decide) bits)

theorem eligible_initial {p n : Nat} (dimension : n ≤ p) (precision : p ≤ 1024)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    Boundary (Core.initial (LLLInputBasis.fromBasis basis)) :=
  Boundary.initial (LLLInputBasis.fromBasis basis) (by omega) (fromBasis_entries precision basis input)
    (LLLInputBasis.fromBasis_independent basis input.1)

end HermiteSVP.Lll.TargetBounds
