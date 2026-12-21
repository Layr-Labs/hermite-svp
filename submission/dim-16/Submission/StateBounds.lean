import Submission.Bound
import Submission.Geometry
import Submission.InitialBounds
import Submission.Vendor.HexLLLTheory.ReductionInvariant

set_option autoImplicit false
set_option maxRecDepth 10000

namespace HermiteSVP.LLLBounds

abbrev NativeState (n m : Nat) := Hex.Internal.LLLState n m

abbrev D {n m : Nat} (s : NativeState n m) (j : Fin (n+1)) : Int := s.d.get j
abbrev Nu {n m : Nat} (s : NativeState n m) (i j : Fin n) : Int := (s.ν.getRow i).get j
abbrev B {n m : Nat} (s : NativeState n m) (i : Fin n) (j : Fin m) : Int := (s.b.getRow i).get j

def dAt {n m : Nat} (s : NativeState n m) (i : Nat) : Int :=
  if h : i < n+1 then D s ⟨i,h⟩ else 0

abbrev Q {n m : Nat} (s : NativeState n m) (j k : Fin n) : Int :=
  Hex.Internal.LLLState.nearestQuotient (Nu s k j) (s.d.get j.succ)

abbrev WantsReduce {n m : Nat} (s : NativeState n m) (j k : Fin n) : Prop :=
  2 * (Nu s k j).natAbs > s.d.get j.succ

theorem nearest_matches (z : Int) (d : Nat) :
    Hex.Internal.LLLState.nearestQuotient z d = nearest z d := by
  unfold Hex.Internal.LLLState.nearestQuotient nearest
  exact Int.fdiv_eq_ediv_of_nonneg _ (by change 0 ≤ 2*(d : Int); omega)

theorem column_D {n m : Nat} (s : NativeState n m) (j k : Fin n) (hjk : j.val < k.val)
    (i : Fin (n+1)) : D (s.sizeReduceColumn j k hjk) i = D s i := by
  unfold D
  rw [Hex.Internal.LLLState.sizeReduceColumn_d_eq]

theorem column_B {n m : Nat} (s : NativeState n m) (j k : Fin n) (hjk : j.val < k.val)
    (reduce : WantsReduce s j k) (i : Fin n) (c : Fin m) :
    B (s.sizeReduceColumn j k hjk) i c =
      if i = k then B s k c - Q s j k * B s j c else B s i c := by
  unfold B
  rw [Hex.Internal.LLLState.sizeReduceColumn_b_reduce s j k hjk reduce]
  change (Hex.Matrix.rowAdd s.b j k (-(Q s j k)))[i][c] = _
  rw [Hex.Matrix.getElem_rowAdd]
  simp only [sub_eq_add_neg, neg_mul]
  rfl

theorem column_Nu_other {n m : Nat} (s : NativeState n m) (j k : Fin n)
    (hjk : j.val < k.val) (reduce : WantsReduce s j k) (i l : Fin n) (other : i ≠ k) :
    Nu (s.sizeReduceColumn j k hjk) i l = Nu s i l := by
  unfold Nu
  rw [Hex.Internal.LLLState.sizeReduceColumn_ν_get_ne s j k hjk reduce i other]

theorem column_Nu_target {n m : Nat} (s : NativeState n m) (j k : Fin n)
    (hjk : j.val < k.val) (reduce : WantsReduce s j k) (l : Fin n) :
    Nu (s.sizeReduceColumn j k hjk) k l =
      if j.val = l.val then Nu s k j - Q s j k * D s j.succ
      else if l.val < j.val then Nu s k l - Q s j k * Nu s j l else Nu s k l := by
  let swept : Vector Int n := Fin.foldl j.val
    (fun (row : Vector Int n) (i : Fin j.val) =>
      row.set i.val (Nu s k ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ -
        Q s j k * Nu s j ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)
        (Nat.lt_trans i.isLt j.isLt)) (s.ν.getRow k)
  have row := Hex.Internal.LLLState.sizeReduceColumn_ν_get_k s j k hjk reduce (Q s j k) rfl
  have sweptValue : swept.get l =
      if l.val < j.val then Nu s k l - Q s j k * Nu s j l else Nu s k l := by
    exact Hex.Internal.LLLState.foldl_finRange_set_outerSubMul_get_eq j.val
      (Nat.le_of_lt j.isLt) (s.ν.getRow k) (s.ν.getRow k) (s.ν.getRow j) (Q s j k) l
  calc
    Nu (s.sizeReduceColumn j k hjk) k l =
        (swept.set j.val (Nu s k j - Q s j k * D s j.succ) j.isLt).get l :=
      congrArg (fun row : Vector Int n => row.get l) row
    _ = if j.val = l.val then Nu s k j - Q s j k * D s j.succ else swept.get l :=
      Vector.getElem_set j.isLt l.isLt
    _ = _ := by rw [sweptValue]

/-- A descending size-reduction phase. Earlier rows stay centered, every other
row retains its boundary bounds, and only the target row's bound grows. -/
structure SizeBounds {n m : Nat} (k : Fin n) (M : Int) (s : NativeState n m) : Prop where
  positive : ∀ j : Fin (n+1), 0 < D s j
  earlierCoefficients : ∀ (i : Fin n), i.val < k.val → ∀ (j : Fin n), j.val < i.val →
    2*|Nu s i j| ≤ D s j.succ
  otherCoefficients : ∀ (i : Fin n), i ≠ k → ∀ (j : Fin n), j.val < i.val →
    |Nu s i j| ≤ coefficientLimit * D s j.succ
  otherCoordinates : ∀ (i : Fin n), i ≠ k → ∀ c : Fin m, |B s i c| ≤ coordinateLimit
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
      rw [column_Nu_other s j k hjk reduce i l other, column_D]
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
      exact coordinate_update Mpositive.le (h.coordinates c) (h.otherCoordinates j other c) quotientBound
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
    (by norm_num [coefficientLimit,A]) h
  simpa [Fin.foldr_eq_finRange_foldr, stageLimit] using result

/-- Semantic invariant at each outer-loop boundary. -/
structure Boundary {n m : Nat} (s : NativeState n m) : Prop where
  valid : s.Valid
  independent : s.b.independent
  gram : GramGrowth n (dAt s)
  rows : ∀ i : Fin n, LLLGeometry.rowNorm s.b i ≤ 2*A

@[simp] theorem dAt_fin {n m : Nat} (s : NativeState n m) (j : Fin (n+1)) :
    dAt s j.val = D s j := by simp [dAt,j.isLt]

/-- The rational size condition implies the exact centered integer coefficient bound. -/
theorem centered_integer {n m : Nat} (s : NativeState n m) (valid : s.Valid)
    (positive : ∀ j : Fin (n+1), 0 < D s j) (i j : Fin n) (below : j.val < i.val)
    (centered : 4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j ≤ 1) :
    2*|Nu s i j| ≤ D s j.succ := by
  let μ := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j
  have bridge : ((Nu s i j : Int) : Rat) = (D s j.succ : Rat)*μ :=
    HexLLLTheory.lllState_ν_eq_coeffs s valid i.val j.val i.isLt j.isLt below
  have centeredAbs : 2*|μ| ≤ 1 := by
    have square := sq_abs μ
    change 4*μ*μ ≤ 1 at centered
    nlinarith [abs_nonneg μ]
  have nonnegative : (0 : Rat) ≤ (D s j.succ : Rat) := by exact_mod_cast (positive _).le
  have result : (2 : Rat)*|((Nu s i j : Int) : Rat)| ≤ (D s j.succ : Rat) := by
    rw [bridge, abs_mul, abs_of_nonneg nonnegative]
    nlinarith [mul_le_mul_of_nonneg_left centeredAbs nonnegative]
  exact_mod_cast result

theorem row_coordinate_square {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) (c : Fin m) :
    (b.getRow i).get c ^ 2 ≤ LLLGeometry.rowNorm b i := by
  unfold LLLGeometry.rowNorm
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ c)

/-- Initialize the phase bound from the actual valid LLL prefix. -/
theorem Boundary.phase_start {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n ≤ 4) (k : Fin n) (δ : Rat) (reduced : Hex.prefixLLLReduced s.b k.val δ) :
    SizeBounds k coefficientLimit s := by
  have positive (j : Fin (n+1)) : 0 < D s j := by
    simpa using h.gram.positive j.val (by omega)
  have coordinate (i : Fin n) (c : Fin m) : |B s i c| ≤ coordinateLimit := by
    exact (coordinate_from_norm (row_coordinate_square s.b i c) (h.rows i)).le
  have coefficient (i j : Fin n) (below : j.val < i.val) :
      |Nu s i j| ≤ coefficientLimit*D s j.succ := by
    have power : D s j.castSucc ≤ A^3 := by
      have bound := h.gram.power j.val (by omega)
      have exponent : A^j.val ≤ A^3 := pow_le_pow_right₀ (by norm_num [A]) (by omega)
      have boundInt : D s j.castSucc ≤ A^j.val := by simpa [dAt, D, Fin.castSucc,Fin.castAdd,Fin.castLE, Nat.lt_succ_of_lt j.isLt] using bound
      exact boundInt.trans exponent
    exact coefficient_at_boundary (LLLGeometry.rowNorm_nonnegative s.b i) (h.rows i)
      (positive _) power (positive _)
      (LLLGeometry.scaled_coefficient_square s h.valid h.independent i j below)
  constructor
  · exact positive
  · intro i before j below
    apply centered_integer s h.valid positive i j below
    exact reduced.1 i.val j.val before i.isLt below
  · intro i _ j below; exact coefficient i j below
  · intro i _ c; exact coordinate i c
  · intro j below; exact coefficient k j below
  · intro c
    exact (coordinate k c).trans (by
      have one : 1 ≤ coefficientLimit := by norm_num [coefficientLimit,A]
      simpa using mul_le_mul_of_nonneg_right one (by norm_num [coordinateLimit]))

/-- The current row is the only basis row changed during one native column update. -/
theorem column_row_other {n m : Nat} (s : NativeState n m) (j k i : Fin n)
    (below : j.val < k.val) (other : i ≠ k) :
    (s.sizeReduceColumn j k below).b.getRow i = s.b.getRow i := by
  by_cases reduce : WantsReduce s j k
  · apply Vector.ext
    intro c hc
    have value := column_B s j k below reduce i ⟨c,hc⟩
    change B (s.sizeReduceColumn j k below) i ⟨c,hc⟩ = B s i ⟨c,hc⟩
    simpa only [ite_eq_right other] using value
  · unfold Hex.Internal.LLLState.sizeReduceColumn
    dsimp only
    split
    · rename_i actual
      exact False.elim (reduce actual)
    · rfl

theorem phase_row_other {n m : Nat} (s : NativeState n m) (k i : Fin n) (other : i ≠ k) :
    (s.sizeReduce k.val).b.getRow i = s.b.getRow i := by
  unfold Hex.Internal.LLLState.sizeReduce
  rw [dite_eq_left k.isLt]
  have fold : ∀ (xs : List (Fin k.val)) (state : NativeState n m),
      (xs.foldl (fun state j => state.sizeReduceColumn
        ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) state).b.getRow i = state.b.getRow i := by
    intro xs
    induction xs with
    | nil => intro state; rfl
    | cons j js ih =>
      intro state
      rw [List.foldl_cons,ih,column_row_other state _ k i j.isLt other]
  simpa [Fin.foldr_eq_finRange_foldr] using fold (List.finRange k.val).reverse s

/-- The integer Gram-growth function is unchanged by the native phase. -/
theorem phase_dAt {n m : Nat} (s : NativeState n m) (k : Nat) :
    dAt (s.sizeReduce k) = dAt s := by
  funext j
  unfold dAt D
  rw [Hex.Internal.LLLState.sizeReduce_d]

/-- Completing an actual descending phase resets the growing row to its boundary norm. -/
theorem Boundary.phase {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n ≤ 4) (k : Fin n) : Boundary (s.sizeReduce k.val) := by
  have valid := Hex.Internal.LLLState.sizeReduce_valid s k.val h.valid
  have independent := Hex.Internal.LLLState.sizeReduce_independent s k.val
    h.independent h.valid valid
  refine ⟨valid,independent,?_,?_⟩
  · rw [phase_dAt]
    exact h.gram
  · intro i
    by_cases same : i = k
    · subst i
      apply LLLGeometry.state_reduced_row_norm _ valid independent small A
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

theorem swap_basis {n m : Nat} (s : NativeState n m) (k : Fin n) (positive : 0 < k.val) :
    (s.swapStep k.val).b = Hex.Matrix.rowSwap s.b (Hex.GramSchmidt.prevRow k positive) k := by
  unfold Hex.Internal.LLLState.swapStep
  rw [dite_eq_left k.isLt,dite_eq_left positive]
  rfl

/-- The native adjacent-swap division is exact, by the canonical Gram determinant identity. -/
theorem swap_pivot_product {n m : Nat} (s : NativeState n m) (valid : s.Valid)
    (independent : s.b.independent) (k : Fin n) (positive : 0 < k.val) :
    D (s.swapStep k.val) k.castSucc * D s k.castSucc =
      D s k.succ * D s (Hex.GramSchmidt.prevRow k positive).castSucc +
        Nu s k (Hex.GramSchmidt.prevRow k positive)^2 := by
  let previous := Hex.GramSchmidt.prevRow k positive
  have valid' := Hex.Internal.LLLState.swapStep_valid s k.val independent valid
  have pivot : Nu s k previous =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) k previous := by
    exact valid.ν_eq k.val previous.val k.isLt previous.isLt (by
      dsimp [previous,Hex.GramSchmidt.prevRow]; omega)
  have product := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product s.b previous k
    (by dsimp [previous,Hex.GramSchmidt.prevRow]; omega)
  change ((s.swapStep k.val).d.get k.castSucc : Int)*(s.d.get k.castSucc : Int) =
    (s.d.get k.succ : Int)*(s.d.get previous.castSucc : Int)+Nu s k previous^2
  rw [valid'.d_eq,valid.d_eq,valid.d_eq,valid.d_eq,pivot,swap_basis s k positive]
  exact product

/-- Only the pivot Gram determinant changes during a native swap. -/
theorem swap_dAt {n m : Nat} (s : NativeState n m) (k : Fin n) (positive : 0 < k.val) :
    dAt (s.swapStep k.val) = fun j =>
      if j=k.val then D (s.swapStep k.val) k.castSucc else dAt s j := by
  funext j
  by_cases pivot : j=k.val
  · subst j
    simp only [ite_true]
    exact dAt_fin _ k.castSucc
  · simp only [ite_eq_right pivot]
    unfold dAt D
    split
    · rename_i within
      unfold Hex.Internal.LLLState.swapStep
      rw [dite_eq_left k.isLt,dite_eq_left positive]
      dsimp only
      congr 1
      exact Vector.getElem_set_ne (xs := s.d) (by omega) within (Ne.symm pivot)
    · rfl

/-- Lovász failure preserves the global norm and determinant boundary invariant. -/
theorem Boundary.swap {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (k : Fin n) (positive : 0 < k.val)
    (failed : 1000*(D s k.succ * D s (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu s k (Hex.GramSchmidt.prevRow k positive)^2) < 999*(D s k.castSucc)^2) :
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

/-- All integer operands read by reduction and swap fit in four magnitude limbs. -/
structure StoredBounds {n m : Nat} (s : NativeState n m) : Prop where
  determinants : ∀ j : Fin (n+1), |D s j| < 2^221
  coefficients : ∀ i j : Fin n, j.val < i.val → |Nu s i j| < 2^221
  coordinates : ∀ (i : Fin n) (c : Fin m), |B s i c| < 2^221

theorem determinant_bound {n m : Nat} {s : NativeState n m}
    (small : n ≤ 4) (gram : GramGrowth n (dAt s)) (j : Fin (n+1)) : D s j ≤ A^4 := by
  have bound := gram.power j.val (by omega)
  have exponent : A^j.val ≤ A^4 := pow_le_pow_right₀ (by norm_num [A]) (by omega)
  exact (by simpa using bound : D s j ≤ A^j.val).trans exponent

theorem SizeBounds.storage {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 4) (gram : GramGrowth n (dAt s)) (count : steps ≤ 3)
    (h : SizeBounds k (stageLimit steps) s) : StoredBounds s := by
  have determinant (j : Fin (n+1)) := determinant_bound small gram j
  have basePositive : 0 < coefficientLimit := by norm_num [coefficientLimit,A]
  constructor
  · intro j
    rw [abs_of_pos (h.positive j)]
    have upper := determinant j
    norm_num [A] at upper ⊢
    omega
  · intro i j below
    by_cases target : i=k
    · subst i
      exact coefficient_storage count (h.positive _) (determinant _) (h.coefficients j below)
    · exact coefficient_storage (j:=0) (by omega) (h.positive _) (determinant _)
        (by simpa [stageLimit] using h.otherCoefficients i target j below)
  · intro i c
    have narrow : |B s i c| < 2^96 := by
      by_cases target : i=k
      · subst i
        exact coordinate_storage count (h.coordinates c)
      · apply coordinate_storage (j:=0) (by omega)
        simp only [stageLimit,pow_zero,one_mul]
        exact (h.otherCoordinates i target c).trans (by
          have nonnegative : 0 ≤ coordinateLimit := by norm_num [coordinateLimit]
          nlinarith)
    exact narrow.trans (by norm_num)

theorem Boundary.initial {n m : Nat} (basis : Hex.Matrix Int n m) (width : m ≤ 4)
    (bounded : LLLInitialBounds.EntryBound basis) (independent : basis.independent) :
    Boundary (Lll.Core.initial basis) := by
  refine ⟨Lll.Core.initial_valid basis,independent,?_,?_⟩
  · exact LLLInitialBounds.initial_growth basis width bounded independent
  · intro i
    have bound := LLLInitialBounds.initial_rows basis width bounded i
    change LLLGeometry.rowNorm basis i ≤ 2*A
    have positive : 0 < A := by norm_num [A]
    omega

/-- The exact classical integer Lovász test, on the actual stored operands. -/
def Lovasz {n m : Nat} (s : NativeState n m) (k : Fin n) (positive : 0 < k.val) : Prop :=
  1000*(D s k.succ * D s (Hex.GramSchmidt.prevRow k positive).castSucc +
    Nu s k (Hex.GramSchmidt.prevRow k positive)^2) ≥ 999*(D s k.castSucc)^2

/-- The native control-flow transitions, beginning with the exact initializer. -/
inductive Reachable {n m : Nat} (basis : Hex.Matrix Int n m) : Nat → NativeState n m → Prop
  | initial : Reachable basis 1 (Lll.Core.initial basis)
  | advance {s : NativeState n m} (k : Fin n) (positive : 0 < k.val)
      (before : Reachable basis k.val s) (passes : Lovasz (s.sizeReduce k.val) k positive) :
      Reachable basis (k.val+1) (s.sizeReduce k.val)
  | swap {s : NativeState n m} (k : Fin n) (positive : 0 < k.val)
      (before : Reachable basis k.val s) (fails : ¬ Lovasz (s.sizeReduce k.val) k positive) :
      Reachable basis (max (k.val-1) 1) ((s.sizeReduce k.val).swapStep k.val)

/-- Every reachable outer-loop state satisfies the universal arithmetic boundary invariant. -/
theorem Reachable.boundary {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m} {k : Nat}
    (small : n ≤ 4) (width : m ≤ 4) (bounded : LLLInitialBounds.EntryBound basis)
    (independent : basis.independent) (reachable : Reachable basis k s) : Boundary s := by
  induction reachable with
  | initial => exact Boundary.initial basis width bounded independent
  | advance k positive before passes ih => exact ih.phase small k
  | swap k positive before fails ih =>
    apply (ih.phase small k).swap k positive
    exact lt_of_not_ge fails

/-- The reduced-prefix invariant holds on the same native control-flow transitions. -/
theorem Reachable.reduced {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m} {k : Nat}
    (small : n ≤ 4) (width : m ≤ 4) (bounded : LLLInitialBounds.EntryBound basis)
    (independent : basis.independent) (reachable : Reachable basis k s) :
    Hex.prefixLLLReduced s.b k (999/1000) := by
  induction reachable with
  | initial =>
    constructor
    · intro i j before inside below
      omega
    · intro i before inside
      omega
  | @advance s k positive before passes ih =>
    have boundary := before.boundary small width bounded independent
    have after := boundary.phase small k
    apply Hex.prefixLLLReduced.advance k.isLt
      (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced s k.val (999/1000) ih)
    · intro j below
      exact Hex.Internal.LLLState.sizeReduce_size_reduced s k.val k.isLt boundary.valid
        boundary.independent j below
    · intro _
      have iff := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair (s.sizeReduce k.val)
        k.val k.isLt positive after.valid after.independent
        (by norm_num : (1:Rat)/4 < 999/1000) (by norm_num : (999:Rat)/1000 ≤ 1)
      apply iff.mp
      norm_num
      change Lovasz (s.sizeReduce k.val) k positive at passes
      simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
        Hex.GramSchmidt.prevRow] using passes
  | swap k positive before fails ih =>
    exact Hex.Internal.LLLState.swapStep_prefixLLLReduced _ k.val (999/1000)
      (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced _ k.val (999/1000) ih)

/-- Every partial column visitation leaves the determinant vector exactly unchanged. -/
theorem fold_dAt {n m : Nat} (s : NativeState n m) (k : Fin n) (xs : List (Fin k.val)) :
    dAt (xs.foldl (fun state j => state.sizeReduceColumn
      ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) s) = dAt s := by
  induction xs generalizing s with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,ih]
    funext l
    unfold dAt D
    rw [Hex.Internal.LLLState.sizeReduceColumn_d_eq]

/-- Universal storage bound for every partial native size-reduction phase reached
from a full-precision eligible input. The visitation list may be any prefix of
its actual descending list (indeed, any list of at most three earlier indices). -/
theorem Reachable.phase_storage {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    (small : n ≤ 4) (width : m ≤ 4) (bounded : LLLInitialBounds.EntryBound basis)
    (independent : basis.independent) (k : Fin n) (reachable : Reachable basis k.val s)
    (xs : List (Fin k.val)) (count : xs.length ≤ 3) :
    StoredBounds (xs.foldl (fun state j => state.sizeReduceColumn
      ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k j.isLt) s) := by
  have boundary := reachable.boundary small width bounded independent
  have initial := boundary.phase_start small k (999/1000) (reachable.reduced small width bounded independent)
  have phase := SizeBounds.fold xs s coefficientLimit (by norm_num [coefficientLimit,A]) initial
  refine SizeBounds.storage (k:=k) small ?_ count phase
  rw [fold_dAt]
  exact boundary.gram

/-- A quotient used at any bounded native column call is below 77 magnitude bits. -/
theorem SizeBounds.quotient {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 3) (h : SizeBounds k (stageLimit steps) s) (j : Fin n) (below : j.val<k.val) :
    |Q s j k| < 2^77 := by
  apply quotient_storage count
  rw [show Q s j k=nearest (Nu s k j) (D s j.succ) from nearest_matches _ _]
  exact nearest_abs_le (h.positive _) (h.coefficients j below)

/-- The full Gram determinant is unchanged by every native LLL transition. -/
theorem Reachable.fullDet {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m} {k : Nat}
    (reachable : Reachable basis k s) : dAt s n = LLLInitialBounds.initialDAt basis n := by
  induction reachable with
  | initial => rfl
  | advance k positive before passes ih =>
    rw [phase_dAt]
    exact ih
  | swap k positive before fails ih =>
    rw [swap_dAt _ k positive]
    dsimp only
    rw [ite_eq_right (by omega),phase_dAt]
    exact ih

/-- At a boundary, all arithmetic-visible operands fit even without a prefix hypothesis. -/
theorem Boundary.storage {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n≤4) : StoredBounds s := by
  have positive (j : Fin (n+1)) : 0 < D s j := by
    simpa using h.gram.positive j.val (by omega)
  have determinant (j : Fin (n+1)) := determinant_bound small h.gram j
  constructor
  · intro j
    rw [abs_of_pos (positive j)]
    have upper := determinant j
    norm_num [A] at upper ⊢
    omega
  · intro i j below
    have power : D s j.castSucc ≤ A^3 := by
      have bound := h.gram.power j.val (by omega)
      have exponent : A^j.val ≤ A^3 := pow_le_pow_right₀ (by norm_num [A]) (by omega)
      have boundInt : D s j.castSucc ≤ A^j.val := by
        simpa [dAt,D,Fin.castSucc,Fin.castAdd,Fin.castLE,Nat.lt_succ_of_lt j.isLt] using bound
      exact boundInt.trans exponent
    have coefficient := coefficient_at_boundary (LLLGeometry.rowNorm_nonnegative s.b i) (h.rows i)
      (positive _) power (positive _)
      (LLLGeometry.scaled_coefficient_square s h.valid h.independent i j below)
    exact coefficient_storage (j:=0) (by omega) (positive _) (determinant _)
      (by simpa [stageLimit] using coefficient)
  · intro i c
    have coordinate := coordinate_from_norm (row_coordinate_square s.b i c) (h.rows i)
    exact coordinate.trans (by norm_num [coordinateLimit])

/-- Connect the transition relation directly to the pinned executable recursive
loop, for every fuel value, including the total fallback. -/
theorem Reachable.run {n m : Nat} {basis : Hex.Matrix Int n m} (fuel : Nat)
    (s : NativeState n m) (k : Nat) (positive : 1≤k) (inside : k≤n)
    (reachable : Reachable basis k s) :
    ∃ (last : Nat) (state : NativeState n m), Reachable basis last state ∧
      Hex.Internal.lllLoop s k (999/1000) (by norm_num) (by norm_num) positive inside fuel = state.b := by
  induction fuel generalizing s k with
  | zero => exact ⟨k,s,reachable,rfl⟩
  | succ fuel ih =>
    rw [Hex.Internal.lllLoop]
    by_cases done : k=n
    · rw [dite_eq_left done]
      exact ⟨k,s,reachable,rfl⟩
    · rw [dite_eq_right done]
      dsimp only
      split_ifs with passes
      · have check : Lovasz (s.sizeReduce k) (⟨k,by omega⟩ : Fin n) (show 0<k from positive) := by
          norm_num at passes
          simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
            Hex.GramSchmidt.prevRow] using passes
        exact ih (s.sizeReduce k) (k+1) (by omega) (by omega)
          (Reachable.advance (⟨k,by omega⟩ : Fin n) (show 0<k from positive) reachable check)
      · have check : ¬ Lovasz (s.sizeReduce k) (⟨k,by omega⟩ : Fin n) (show 0<k from positive) := by
          norm_num at passes
          simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
            Hex.GramSchmidt.prevRow] using passes
        exact ih ((s.sizeReduce k).swapStep k) (max (k-1) 1) (by omega) (by omega)
          (Reachable.swap (⟨k,by omega⟩ : Fin n) (show 0<k from positive) reachable check)

/-- The actual public exact LLL reducer preserves the full Gram determinant. -/
theorem reduce_fullDet {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1≤n)
    (small : n≤4) (width : m≤4) (bounded : LLLInitialBounds.EntryBound basis)
    (independent : basis.independent) :
    Hex.GramSchmidt.Int.gramDet (Lll.Core.reduce basis positive) n (Nat.le_refl n) =
      Hex.GramSchmidt.Int.gramDet basis n (Nat.le_refl n) := by
  obtain ⟨last,state,reachable,run⟩ := Reachable.run
    (Hex.Internal.lllFuel (Lll.Core.initial basis)) (Lll.Core.initial basis) 1
    (by omega) positive (Reachable.initial (basis:=basis))
  have result : Lll.Core.reduce basis positive = state.b := by
    simpa [Lll.Core.reduce,Lll.Core.delta,Hex.lllNative,Hex.Internal.lllAux,Lll.Core.initial] using run
  have stateValid := (reachable.boundary small width bounded independent).valid
  have initialValid := Lll.Core.initial_valid basis
  have full := reachable.fullDet
  have stored : state.d.get ⟨n,by omega⟩ = (Lll.Core.initial basis).d.get ⟨n,by omega⟩ := by
    have cast : (state.d.get ⟨n,by omega⟩ : Int) =
        ((Lll.Core.initial basis).d.get ⟨n,by omega⟩ : Int) := by
      simpa [dAt,LLLInitialBounds.initialDAt] using full
    exact_mod_cast cast
  rw [stateValid.d_eq,initialValid.d_eq] at stored
  rw [result]
  exact stored

/-- The sufficient sum-of-magnitudes condition used by the signed word backend
holds for each two-product temporary before addition or subtraction. -/
theorem product_magnitude_sum {a b c d : Int}
    (ha : |a|<2^221) (hb : |b|<2^221) (hc : |c|<2^221) (hd : |d|<2^221) :
    |a*b|+|c*d| < 2^443 := by
  have bound := (product_sum_storage (a:=|a|) (b:=|b|) (c:=|c|) (d:=|d|)
    (by simpa using ha) (by simpa using hb) (by simpa using hc) (by simpa using hd)).1
  simpa only [abs_mul,abs_of_nonneg (add_nonneg
    (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (mul_nonneg (abs_nonneg c) (abs_nonneg d)))] using bound

end HermiteSVP.LLLBounds
