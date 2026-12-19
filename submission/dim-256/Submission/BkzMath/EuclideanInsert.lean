import Submission.BkzMath.MinkowskiBall
import Submission.Vendor.HexLLLTheory.Reduction
import Submission.Vendor.HexBareissTheory

/-!
# Bottom-up pairwise Euclidean insertion for primal BKZ

Implements and verifies `euclideanInsert`, the exact unimodular integer-matrix
insertion of a nonzero block linear combination `∑ u, z u • b[start + u]` into
row `start` of a `k × k` integer basis `b`, touching only rows in `[start, stop)`.

## Main definitions
* `euclideanPairStep` / `euclideanPairLoop`: fuel-bounded Euclidean elimination of
  a nonnegative coefficient pair `(z_{j-1}, z_j)` via adjacent `rowSwap` and
  `rowAdd` (`b_{start+j-1} += q * b_{start+j}`).
* `euclideanInsert`: sign-normalization pass (negating rows where `z u < 0`)
  followed by a bottom-up sweep `j = s - 1` down to `1`.
* `projectedNormSq`: rational squared norm of the projection of
  `∑ u, z u • b[start + u]` orthogonal to `span(b_0, ..., b_{start - 1})`.

## Main theorems
* `euclideanInsert_memLattice_iff`: preserves `Hex.Matrix.memLattice b v`.
* `euclideanInsert_independent`: preserves `b.independent`.
* `euclideanInsert_gramDet_eq_outside`: preserves `gramDet b r` for all `r ≤ start`
  and `stop ≤ r` (including full `gramDet b k`).
* `euclideanInsert_first_row_divides`: if `z ≠ 0`, upon termination there exists
  `g ≥ 1` with `g • b'[start] = ∑ u, z u • b[start + u]`.
* `euclideanInsert_gramDet_le_projected` & `euclideanInsert_gramDet_pow_le`:
  `(gramDet b' (start + 1) : Rat) ≤ gramDet b start * projectedNormSq b start stop z`
  and the powered Minkowski/block-SVP bound
  `(gramDet b' (start + 1) : ℝ) ^ s ≤ (gammaBarRat s : ℝ) ^ s * (gramDet b start : ℝ) ^ (s - 1) * (gramDet b stop : ℝ)`.
* `euclideanPairLoop_terminates` & `euclideanInsert_rowNorm_bound`:
  Zero-Cascade bound showing every intermediate and final row has squared norm
  `≤ (s * Z)^2 * max_m rowNorm b m`, and each inner Euclidean loop terminates in
  `≤ 2 * ⌈log₂(Z + 2)⌉` steps.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace HermiteSVP.Bkz

open scoped BigOperators

/-! ## Elementary Hex matrix helpers -/

/-- Squared Euclidean norm of row `i`, definitionally equal to `HermiteSVP.LLLGeometry.rowNorm`. -/
abbrev bkzRowNorm {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) : Int :=
  ∑ j : Fin m, (b.row i)[j] ^ 2

private theorem fold_sum {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem dotProduct_eq_sum {R : Type*} [CommSemiring R] {m : Nat} (u v : Vector R m) :
    u.dotProduct v = ∑ i : Fin m, u[i] * v[i] := by
  simpa only [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
    fold_sum (fun i : Fin m => u[i] * v[i])

theorem bkzRowNorm_eq {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    bkzRowNorm b i = (b.row i).normSq := by
  unfold bkzRowNorm
  simp only [Vector.normSq, dotProduct_eq_sum, pow_two]

theorem bkzRowNorm_nonneg {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    0 ≤ bkzRowNorm b i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem orthogonal_normSq_nonneg {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  have h : ((Hex.GramSchmidt.Int.basis b).row j).normSq =
      ∑ c : Fin m, ((Hex.GramSchmidt.Int.basis b).row j)[c] ^ 2 := by
    simp only [Vector.normSq, dotProduct_eq_sum, pow_two]
  rw [h]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem vecMul_eq_sum {R : Type*} [CommSemiring R] {n m : Nat}
    (w : Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec, dotProduct_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

private theorem vecMul_eq_sum_nat {R : Type*} [CommSemiring R] {n m : Nat}
    (w : Vector R n) (M : Hex.Matrix R n m) (col : Nat) (hcol : col < m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] :=
  vecMul_eq_sum w M ⟨col, hcol⟩

private theorem vec_get_add {m : Nat} (u v : Vector Rat m) (i : Fin m) :
    (u + v)[i] = u[i] + v[i] := by
  change (u + v)[i.val] = u[i.val] + v[i.val]
  exact Vector.getElem_add u v i.val i.isLt

private theorem vec_get_sub {m : Nat} (u v : Vector Rat m) (i : Fin m) :
    (u - v)[i] = u[i] - v[i] := by
  change (u - v)[i.val] = u[i.val] - v[i.val]
  exact Vector.getElem_sub u v i.val i.isLt

private theorem vec_get_smul {m : Nat} (a : Rat) (v : Vector Rat m) (i : Fin m) :
    (a • v)[i] = a * v[i] := by
  change (a • v)[i.val] = a * v[i.val]
  rw [Vector.getElem_smul]
  rfl

private theorem vec_get_zero {m : Nat} (i : Fin m) :
    (0 : Vector Rat m)[i] = 0 := by
  change (0 : Vector Rat m)[i.val] = 0
  exact Vector.getElem_zero i.val i.isLt

private theorem vec_get_ofFn {α : Type*} {m : Nat} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f)[i] = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private theorem vec_get_map {α β : Type*} {m : Nat} (g : α → β) (v : Vector α m) (i : Fin m) :
    (Vector.map g v)[i] = g v[i] := by
  change (Vector.map g v)[i.val] = g v[i.val]
  exact Vector.getElem_map g i.isLt

private theorem mat_rows_get {R : Type*} {n m : Nat} (M : Hex.Matrix R n m) (i : Fin n) :
    M.rows[i] = M.row i := by
  change M.rows[i.val] = M.getRow i
  exact Hex.Matrix.getElem_rows M i.val i.isLt

/-- Scaling a row by `-1` twice restores the matrix. -/
private theorem rowScale_neg_one_involutive {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    Hex.Matrix.rowScale (Hex.Matrix.rowScale b i (-1)) i (-1) = b := by
  apply Hex.Matrix.ext_getElem
  intro r c
  change ((Hex.Matrix.rowScale (Hex.Matrix.rowScale b i (-1)) i (-1)).row r)[c] = (b.row r)[c]
  by_cases hri : r = i
  · subst hri
    rw [Hex.Matrix.row_rowScale_self, vec_get_ofFn, ← Hex.Matrix.getElem_row,
      Hex.Matrix.row_rowScale_self, vec_get_ofFn, ← Hex.Matrix.getElem_row]
    ring
  · rw [Hex.Matrix.row_rowScale_of_ne _ (-1) hri, Hex.Matrix.row_rowScale_of_ne _ (-1) hri]

/-- Scaling a row by `-1` preserves integer lattice membership. -/
theorem rowScale_neg_one_memLattice_iff {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n)
    (v : Vector Int m) :
    Hex.Matrix.memLattice (Hex.Matrix.rowScale b i (-1)) v ↔ Hex.Matrix.memLattice b v := by
  let S : Hex.Matrix Int n n := Hex.Matrix.rowScale (Hex.Matrix.identity (R := Int) n) i (-1)
  have hS : S * b = Hex.Matrix.rowScale b i (-1) := by
    simp [S, Hex.Matrix.rowScale_mul, Hex.Matrix.identity_mul]
  have hS' : S * Hex.Matrix.rowScale b i (-1) = b := by
    simp [S, Hex.Matrix.rowScale_mul, Hex.Matrix.identity_mul, rowScale_neg_one_involutive]
  exact (Hex.Matrix.memLattice_iff_of_mul_eq hS hS' v).symm

/-- Scaling row `i` by `-1` conjugates the `t`-leading Gram matrix by row/col `-1`-scaling
when `i < t`, leaving it untouched otherwise. -/
private theorem leadingGramMatrixInt_rowScale_neg_one {n m : Nat} (b : Hex.Matrix Int n m)
    (i : Fin n) (t : Nat) (ht : t ≤ n) :
    if hi : i.val < t then
      Hex.GramSchmidt.leadingGramMatrixInt (Hex.Matrix.rowScale b i (-1)) t ht =
        Hex.Matrix.colScale
          (Hex.Matrix.rowScale (Hex.GramSchmidt.leadingGramMatrixInt b t ht) ⟨i.val, hi⟩ (-1))
          ⟨i.val, hi⟩ (-1)
    else
      Hex.GramSchmidt.leadingGramMatrixInt (Hex.Matrix.rowScale b i (-1)) t ht =
        Hex.GramSchmidt.leadingGramMatrixInt b t ht := by
  split_ifs with hi
  · let it : Fin t := ⟨i.val, hi⟩
    apply Hex.Matrix.ext_getElem
    intro p q
    have hL :
        (Hex.GramSchmidt.leadingGramMatrixInt (Hex.Matrix.rowScale b i (-1)) t ht)[p][q] =
          ((Hex.Matrix.rowScale b i (-1)).row (Hex.GramSchmidt.liftFinLE p ht)).dotProduct
            ((Hex.Matrix.rowScale b i (-1)).row (Hex.GramSchmidt.liftFinLE q ht)) := by
      simp only [Hex.GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_ofFn]
    have hR :
        (Hex.GramSchmidt.leadingGramMatrixInt b t ht)[p][q] =
          (b.row (Hex.GramSchmidt.liftFinLE p ht)).dotProduct
            (b.row (Hex.GramSchmidt.liftFinLE q ht)) := by
      simp only [Hex.GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_ofFn]
    rw [hL, Hex.Matrix.getElem_colScale]
    have hLift (x : Fin t) : Hex.GramSchmidt.liftFinLE x ht = i ↔ x = it := by
      simp [Fin.ext_iff, it, Hex.GramSchmidt.liftFinLE]
    by_cases hq : q = it <;> by_cases hp : p = it
    · subst hp; subst hq
      rw [ite_eq_left rfl, Hex.Matrix.getElem_rowScale, ite_eq_left rfl,
        hR, dotProduct_eq_sum, dotProduct_eq_sum]
      have hLiftI : Hex.GramSchmidt.liftFinLE it ht = i := (hLift it).mpr rfl
      rw [hLiftI]
      simp only [Hex.Matrix.row_rowScale_self, vec_get_ofFn, Hex.Matrix.getElem_row]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      ring
    · subst hq
      rw [ite_eq_left rfl, Hex.Matrix.getElem_rowScale, ite_eq_right hp,
        hR, dotProduct_eq_sum, dotProduct_eq_sum]
      have hLiftQ : Hex.GramSchmidt.liftFinLE it ht = i := (hLift it).mpr rfl
      have hLiftP : Hex.GramSchmidt.liftFinLE p ht ≠ i := mt (hLift p).mp hp
      rw [hLiftQ, Hex.Matrix.row_rowScale_self, Hex.Matrix.row_rowScale_of_ne b (-1) hLiftP]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp only [vec_get_ofFn, Hex.Matrix.getElem_row]
      ring
    · subst hp
      rw [ite_eq_right hq, Hex.Matrix.getElem_rowScale, ite_eq_left rfl,
        hR, dotProduct_eq_sum, dotProduct_eq_sum]
      have hLiftP : Hex.GramSchmidt.liftFinLE it ht = i := (hLift it).mpr rfl
      have hLiftQ : Hex.GramSchmidt.liftFinLE q ht ≠ i := mt (hLift q).mp hq
      rw [hLiftP, Hex.Matrix.row_rowScale_self, Hex.Matrix.row_rowScale_of_ne b (-1) hLiftQ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp only [vec_get_ofFn, Hex.Matrix.getElem_row]
      ring
    · rw [ite_eq_right hq, Hex.Matrix.getElem_rowScale, ite_eq_right hp, hR]
      have hLiftP : Hex.GramSchmidt.liftFinLE p ht ≠ i := mt (hLift p).mp hp
      have hLiftQ : Hex.GramSchmidt.liftFinLE q ht ≠ i := mt (hLift q).mp hq
      rw [Hex.Matrix.row_rowScale_of_ne b (-1) hLiftP,
          Hex.Matrix.row_rowScale_of_ne b (-1) hLiftQ]
  · apply Hex.Matrix.ext_getElem
    intro p q
    have hp : Hex.GramSchmidt.liftFinLE p ht ≠ i := by
      intro h; have hv := congrArg Fin.val h; exact hi (hv ▸ p.isLt)
    have hq : Hex.GramSchmidt.liftFinLE q ht ≠ i := by
      intro h; have hv := congrArg Fin.val h; exact hi (hv ▸ q.isLt)
    simp only [Hex.GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_ofFn]
    rw [Hex.Matrix.row_rowScale_of_ne b (-1) hp, Hex.Matrix.row_rowScale_of_ne b (-1) hq]

/-- Scaling any row by `-1` preserves every leading Gram determinant. -/
theorem gramDet_rowScale_neg_one {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n)
    (t : Nat) (ht : t ≤ n) :
    Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowScale b i (-1)) t ht =
      Hex.GramSchmidt.Int.gramDet b t ht := by
  unfold Hex.GramSchmidt.Int.gramDet
  congr 1
  have h := leadingGramMatrixInt_rowScale_neg_one b i t ht
  by_cases hi : i.val < t
  · simp only [hi, ↓reduceDIte] at h
    rw [h, HexMatrixTheory.bareiss_eq_det, HexMatrixTheory.bareiss_eq_det,
        Hex.Matrix.det_colScale, Hex.Matrix.det_rowScale]
    ring
  · simp only [hi, ↓reduceDIte] at h
    rw [h]

/-- Scaling any row by `-1` preserves linear independence. -/
theorem independent_rowScale_neg_one {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n)
    (hind : b.independent) : (Hex.Matrix.rowScale b i (-1)).independent := by
  intro r
  rw [gramDet_rowScale_neg_one]
  exact hind r

/-- Adjacent row swap preserves linear independence (reusing Hex's `swapStep_independent`). -/
theorem independent_adjacentSwap {n m : Nat} (b : Hex.Matrix Int n m)
    (j : Fin n) (hj : 0 < j.val) (hind : b.independent) :
    (Hex.GramSchmidt.Int.adjacentSwap b j hj).independent := by
  have hstep := Hex.Internal.LLLState.swapStep_independent
    (Hex.Internal.LLLState.ofBasis b) j.val hind (HexLLLTheory.LLLState.ofBasis_valid b) hj j.isLt
  have hb : ((Hex.Internal.LLLState.ofBasis b).swapStep j.val).b =
      Hex.GramSchmidt.Int.adjacentSwap b j hj := by
    unfold Hex.Internal.LLLState.swapStep
    rw [dite_eq_left j.isLt, dite_eq_left hj]
    rfl
  rwa [hb] at hstep

/-- Conjugation identity: adding a later row `j` to an earlier row `i` is equivalent to
swapping `(i, j)`, performing an earlier-row addition, and swapping `(i, j)` back. -/
theorem rowAdd_eq_rowSwap_rowAdd_rowSwap {n m : Nat} (b : Hex.Matrix Int n m)
    {i j : Fin n} (hij : i ≠ j) (c : Int) :
    Hex.Matrix.rowAdd b j i c =
      Hex.Matrix.rowSwap (Hex.Matrix.rowAdd (Hex.Matrix.rowSwap b i j) i j c) i j := by
  apply Hex.Matrix.ext_getElem
  intro r col
  change ((Hex.Matrix.rowAdd b j i c).row r)[col] =
    ((Hex.Matrix.rowSwap (Hex.Matrix.rowAdd (Hex.Matrix.rowSwap b i j) i j c) i j).row r)[col]
  by_cases hri : r = i
  · rw [hri, Hex.Matrix.row_rowAdd_dst, Hex.Matrix.row_rowSwap_left, Hex.Matrix.row_rowAdd_dst,
      vec_get_ofFn, vec_get_ofFn, ← Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_row,
      ← Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_row,
      Hex.Matrix.row_rowSwap_left, Hex.Matrix.row_rowSwap_right]
  · by_cases hrj : r = j
    · rw [hrj, Hex.Matrix.row_rowAdd_of_ne _ j _ hij.symm, Hex.Matrix.row_rowSwap_right,
        Hex.Matrix.row_rowAdd_of_ne _ i _ hij, Hex.Matrix.row_rowSwap_left]
    · rw [Hex.Matrix.row_rowAdd_of_ne _ j _ hri, Hex.Matrix.row_rowSwap_of_ne _ hri hrj,
        Hex.Matrix.row_rowAdd_of_ne _ i _ hrj, Hex.Matrix.row_rowSwap_of_ne _ hri hrj]

/-- Adding a multiple of row `j` to its immediately preceding row `i` (`i + 1 = j`)
preserves every leading Gram determinant `gramDet _ t` with `t ≠ j`. -/
theorem gramDet_rowAdd_adjacent_rev {n m : Nat} (b : Hex.Matrix Int n m)
    (i j : Fin n) (hij : i.val + 1 = j.val) (c : Int)
    (t : Nat) (ht : t ≤ n) (htj : t ≠ j.val) :
    Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowAdd b j i c) t ht =
      Hex.GramSchmidt.Int.gramDet b t ht := by
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hj0 : 0 < j.val := by omega
  have hprev : Hex.GramSchmidt.prevRow j hj0 = i := by
    apply Fin.ext; dsimp [Hex.GramSchmidt.prevRow]; omega
  have hswap (M : Hex.Matrix Int n m) :
      Hex.Matrix.rowSwap M i j = Hex.GramSchmidt.Int.adjacentSwap M j hj0 := by
    unfold Hex.GramSchmidt.Int.adjacentSwap; rw [hprev]
  rw [rowAdd_eq_rowSwap_rowAdd_rowSwap b hne c, hswap, hswap]
  rw [Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ j hj0 t ht htj]
  rw [Hex.GramSchmidt.Int.gramDet_rowAdd_earlier _ i j c t ht (by omega)]
  exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne b j hj0 t ht htj

/-- Adding a multiple of row `j` to its immediately preceding row `i` (`i + 1 = j`)
preserves linear independence. -/
theorem independent_rowAdd_adjacent_rev {n m : Nat} (b : Hex.Matrix Int n m)
    (i j : Fin n) (hij : i.val + 1 = j.val) (c : Int) (hind : b.independent) :
    (Hex.Matrix.rowAdd b j i c).independent := by
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hj0 : 0 < j.val := by omega
  have hprev : Hex.GramSchmidt.prevRow j hj0 = i := by
    apply Fin.ext; dsimp [Hex.GramSchmidt.prevRow]; omega
  have hswap (M : Hex.Matrix Int n m) :
      Hex.Matrix.rowSwap M i j = Hex.GramSchmidt.Int.adjacentSwap M j hj0 := by
    unfold Hex.GramSchmidt.Int.adjacentSwap; rw [hprev]
  rw [rowAdd_eq_rowSwap_rowAdd_rowSwap b hne c, hswap, hswap]
  have h1 : (Hex.GramSchmidt.Int.adjacentSwap b j hj0).independent :=
    independent_adjacentSwap b j hj0 hind
  have h2 : (Hex.Matrix.rowAdd (Hex.GramSchmidt.Int.adjacentSwap b j hj0) i j c).independent := by
    intro r
    rw [Hex.GramSchmidt.Int.gramDet_rowAdd_earlier _ i j c (r.val + 1)
          (Nat.succ_le_of_lt r.isLt) (by omega)]
    exact h1 r
  exact independent_adjacentSwap _ j hj0 h2

/-! ## Euclidean insertion definition -/

/-- Sufficient Euclidean step fuel for reducing a nonnegative pair `(a, c)`:
`2 * ⌈log₂(c + 2)⌉`. -/
def pairFuel (c : Nat) : Nat :=
  2 * Nat.clog 2 (c + 2)

/-- One pairwise Euclidean reduction step on `(a, c)` and rows `(i, j)`.
When `c > 0`, swaps `(a, c)` and rows `(i, j)`, and if the new `c > 0`, replaces
`(a, c)` by `(a, c % a)` and applies `rowAdd` (`b_i += (c / a) * b_j`). -/
def euclideanPairStep {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    Hex.Matrix Int k k × Nat × Nat :=
  if c = 0 then
    (b, a, 0)
  else
    let b1 := Hex.Matrix.rowSwap b i j
    let a1 := c
    let c1 := a
    if c1 = 0 then
      (b1, a1, 0)
    else
      let q := c1 / a1
      let r := c1 % a1
      (Hex.Matrix.rowAdd b1 j i (q : Int), a1, r)

/-- Fuel-bounded pairwise Euclidean loop on rows `(i, j)` and nonnegative scalars `(a, c)`. -/
def euclideanPairLoop {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    Nat → Hex.Matrix Int k k × Nat × Nat
  | 0 => (b, a, c)
  | fuel + 1 =>
    if c = 0 then
      (b, a, 0)
    else
      let res := euclideanPairStep b i j a c
      euclideanPairLoop res.1 i j res.2.1 res.2.2 fuel

/-- Step 1: negate row `start + u` for every `0 ≤ u < m` where `z u < 0`. -/
def negateNegRowsAux {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) : (m : Nat) → m ≤ s → Hex.Matrix Int k k → Hex.Matrix Int k k
  | 0, _, b => b
  | m + 1, hm, b =>
    let b' := negateNegRowsAux start hstop z m (by omega) b
    if z ⟨m, hm⟩ < 0 then
      Hex.Matrix.rowScale b' ⟨start + m, by omega⟩ (-1)
    else
      b'

/-- Absolute-value coefficient vector after Step 1. -/
def zAbs {s : Nat} (z : Fin s → Int) : Fin s → Nat :=
  fun u => (z u).natAbs

/-- Step 2: bottom-up pairwise Euclidean sweep from index `j` down to `1`,
eliminating `z_j, z_{j-1}, ..., z_1` into `z_0`. -/
def euclideanSweep {k s : Nat} (start : Nat) (hstop : start + s ≤ k) :
    (j : Nat) → j < s → Hex.Matrix Int k k → (Fin s → Nat) →
    Hex.Matrix Int k k × (Fin s → Nat)
  | 0, _, b, z => (b, z)
  | j + 1, hj, b, z =>
    let iFin : Fin k := ⟨start + j, by omega⟩
    let jFin : Fin k := ⟨start + (j + 1), by omega⟩
    let a := z ⟨j, by omega⟩
    let c := z ⟨j + 1, hj⟩
    let res := euclideanPairLoop b iFin jFin a c (pairFuel c)
    let z' : Fin s → Nat := fun u =>
      if u.val = j then res.2.1
      else if u.val = j + 1 then res.2.2
      else z u
    euclideanSweep start hstop j (by omega) res.1 z'

/-- Exact bottom-up pairwise Euclidean insertion of the block combination
`∑ u : Fin (stop - start), z u • b[start + u]` into row `start` of `b`,
modifying only rows in `[start, stop)`. -/
def euclideanInsert {k : Nat} (b : Hex.Matrix Int k k) (start stop : Nat)
    (z : Fin (stop - start) → Int) : Hex.Matrix Int k k :=
  if h : start < stop ∧ stop ≤ k then
    let s := stop - start
    have hstop : start + s ≤ k := by omega
    let b1 := negateNegRowsAux start hstop z s (le_refl s) b
    (euclideanSweep start hstop (s - 1) (by omega) b1 (zAbs z)).1
  else
    b

/-! ## Euclidean loop termination in `≤ 2 * ⌈log₂(Z + 2)⌉` steps -/

private theorem two_mul_mod_lt {c1 c0 : Nat} (hc1 : 0 < c1) (hlt : c1 < c0) :
    2 * (c0 % c1) < c0 := by
  by_cases hhalf : 2 * c1 ≤ c0
  · have hrem : c0 % c1 < c1 := Nat.mod_lt c0 hc1
    omega
  · have hsub : c0 - c1 < c1 := by omega
    have hmod : c0 % c1 = c0 - c1 := by
      rw [Nat.mod_eq_sub_mod (by omega : c1 ≤ c0), Nat.mod_eq_of_lt hsub]
    omega

/-- Two consecutive iterations of `euclideanPairStep` halve the trailing scalar `c`. -/
private theorem euclideanPairLoop_two_step_halve {k : Nat} (b : Hex.Matrix Int k k)
    (i j : Fin k) (a c : Nat) :
    2 * (euclideanPairLoop b i j a c 2).2.2 ≤ c := by
  by_cases hc : c = 0
  · simp [euclideanPairLoop, hc]
  · simp only [euclideanPairLoop, hc, ↓reduceIte, euclideanPairStep]
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      by_cases hr : a % c = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte, hc]
        have hlt : a % c < c := Nat.mod_lt a (Nat.pos_of_ne_zero hc)
        exact Nat.le_of_lt (two_mul_mod_lt (Nat.pos_of_ne_zero hr) hlt)

private theorem euclideanPairLoop_add {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c f1 f2 : Nat) :
    euclideanPairLoop b i j a c (f1 + f2) =
      let res := euclideanPairLoop b i j a c f1
      euclideanPairLoop res.1 i j res.2.1 res.2.2 f2 := by
  induction f1 generalizing b a c with
  | zero => simp [euclideanPairLoop]
  | succ f1 ih =>
    rw [Nat.succ_add]
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte]
      induction f2 with
      | zero => rfl
      | succ f2 ih2 => simp [euclideanPairLoop]
    · simp only [hc, ↓reduceIte]
      exact ih _ _ _

private theorem euclideanPairLoop_two_mul_bound {k : Nat} (b : Hex.Matrix Int k k)
    (i j : Fin k) (a c m : Nat) :
    2 ^ m * (euclideanPairLoop b i j a c (2 * m)).2.2 ≤ c := by
  induction m generalizing b a c with
  | zero => simp [euclideanPairLoop]
  | succ m ih =>
    have hsplit : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hsplit, euclideanPairLoop_add]
    set res := euclideanPairLoop b i j a c 2
    have h1 : 2 * res.2.2 ≤ c := euclideanPairLoop_two_step_halve b i j a c
    have h2 : 2 ^ m * (euclideanPairLoop res.1 i j res.2.1 res.2.2 (2 * m)).2.2 ≤ res.2.2 :=
      ih res.1 res.2.1 res.2.2
    calc
      2 ^ (m + 1) * (euclideanPairLoop res.1 i j res.2.1 res.2.2 (2 * m)).2.2
          = 2 * (2 ^ m * (euclideanPairLoop res.1 i j res.2.1 res.2.2 (2 * m)).2.2) := by
            rw [pow_succ]; ring
      _ ≤ 2 * res.2.2 := Nat.mul_le_mul_left 2 h2
      _ ≤ c := h1

/-- If `c = 0`, any additional fuel leaves `euclideanPairLoop` unchanged. -/
private theorem euclideanPairLoop_zero_c {k : Nat} (b : Hex.Matrix Int k k)
    (i j : Fin k) (a fuel : Nat) :
    euclideanPairLoop b i j a 0 fuel = (b, a, 0) := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [euclideanPairLoop]

/-- Every inner Euclidean loop terminates with `c = 0` within `2 * ⌈log₂(Z + 2)⌉` steps
whenever `c ≤ Z`. -/
theorem euclideanPairLoop_terminates {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c Z : Nat) (hcZ : c ≤ Z) :
    (euclideanPairLoop b i j a c (2 * Nat.clog 2 (Z + 2))).2.2 = 0 := by
  set m := Nat.clog 2 (Z + 2)
  have hpow : Z + 2 ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) (Z + 2)
  have hbound := euclideanPairLoop_two_mul_bound b i j a c m
  set cFin := (euclideanPairLoop b i j a c (2 * m)).2.2
  by_contra hne
  have hpos : 1 ≤ cFin := Nat.pos_of_ne_zero hne
  have hmul : 2 ^ m ≤ 2 ^ m * cFin := Nat.le_mul_of_pos_right (2 ^ m) hpos
  omega

/-- The internal `pairFuel c = 2 * ⌈log₂(c + 2)⌉` always terminates with `c = 0`
and is bounded by `2 * ⌈log₂(Z + 2)⌉` whenever `c ≤ Z`. -/
theorem euclideanPairLoop_pairFuel_terminates {k : Nat} (b : Hex.Matrix Int k k)
    (i j : Fin k) (a c : Nat) :
    (euclideanPairLoop b i j a c (pairFuel c)).2.2 = 0 :=
  euclideanPairLoop_terminates b i j a c c (le_refl c)

theorem pairFuel_le {c Z : Nat} (hcZ : c ≤ Z) :
    pairFuel c ≤ 2 * Nat.clog 2 (Z + 2) :=
  Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (by omega))

/-- Every pairwise Euclidean step never increases `max a c`. -/
private theorem euclideanPairStep_max_le {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c : Nat) :
    max (euclideanPairStep b i j a c).2.1 (euclideanPairStep b i j a c).2.2 ≤ max a c := by
  unfold euclideanPairStep
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      have hrem : a % c ≤ c := Nat.le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hc))
      exact Nat.max_le.mpr ⟨le_max_right a c, hrem.trans (le_max_right a c)⟩

/-- Every inner Euclidean loop preserves an upper bound `Z` on the scalar pair `(a, c)`. -/
private theorem euclideanPairLoop_max_le {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c fuel : Nat) :
    max (euclideanPairLoop b i j a c fuel).2.1 (euclideanPairLoop b i j a c fuel).2.2 ≤ max a c := by
  induction fuel generalizing b a c with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      exact (ih _ _ _).trans (euclideanPairStep_max_le b i j a c)

/-- Every stage `j` of `euclideanSweep` preserves the coordinate upper bound `Z` on all scalars,
so EVERY inner Euclidean loop terminates in `pairFuel c ≤ 2 * ⌈log₂(Z + 2)⌉` steps. -/
theorem euclideanSweep_scalar_le_and_fuel_bound {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k)
    (zCur : Fin s → Nat) (Z : Nat) (hZ : ∀ u : Fin s, zCur u ≤ Z) :
    pairFuel (zCur ⟨j, hj⟩) ≤ 2 * Nat.clog 2 (Z + 2) ∧
    ∀ u : Fin s, (euclideanSweep start hstop j hj b zCur).2 u ≤ Z := by
  induction j generalizing b zCur with
  | zero =>
    exact ⟨pairFuel_le (hZ ⟨0, hj⟩), hZ⟩
  | succ j ih =>
    simp only [euclideanSweep]
    have hfuel : pairFuel (zCur ⟨j + 1, hj⟩) ≤ 2 * Nat.clog 2 (Z + 2) :=
      pairFuel_le (hZ ⟨j + 1, hj⟩)
    let iFin : Fin k := ⟨start + j, by omega⟩
    let jFin : Fin k := ⟨start + (j + 1), by omega⟩
    let res := euclideanPairLoop b iFin jFin (zCur ⟨j, by omega⟩) (zCur ⟨j + 1, hj⟩)
      (pairFuel (zCur ⟨j + 1, hj⟩))
    have hmax : max res.2.1 res.2.2 ≤ Z :=
      (euclideanPairLoop_max_le b iFin jFin _ _ _).trans
        (Nat.max_le.mpr ⟨hZ ⟨j, by omega⟩, hZ ⟨j + 1, hj⟩⟩)
    have hZ' : ∀ u : Fin s,
        (if u.val = j then res.2.1 else if u.val = j + 1 then res.2.2 else zCur u) ≤ Z := by
      intro u
      split_ifs
      · exact (le_max_left _ _).trans hmax
      · exact (le_max_right _ _).trans hmax
      · exact hZ u
    exact ⟨hfuel, (ih (by omega) res.1 _ hZ').2⟩

/-! ## Lattice, independence, and outside-block Gram determinant preservation -/

private theorem euclideanPairStep_memLattice_iff {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i ≠ j) (a c : Nat) (v : Vector Int k) :
    Hex.Matrix.memLattice (euclideanPairStep b i j a c).1 v ↔ Hex.Matrix.memLattice b v := by
  unfold euclideanPairStep
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      exact Hex.Internal.rowSwap_memLattice_iff b i j v
    · simp only [ha, ↓reduceIte]
      rw [Hex.Internal.rowAdd_memLattice_iff _ hij.symm _ v]
      exact Hex.Internal.rowSwap_memLattice_iff b i j v

private theorem euclideanPairLoop_memLattice_iff {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i ≠ j) (a c fuel : Nat) (v : Vector Int k) :
    Hex.Matrix.memLattice (euclideanPairLoop b i j a c fuel).1 v ↔ Hex.Matrix.memLattice b v := by
  induction fuel generalizing b a c with
  | zero => rfl
  | succ fuel ih =>
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      exact (ih _ _ _).trans (euclideanPairStep_memLattice_iff b hij a c v)

private theorem negateNegRowsAux_memLattice_iff {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (m : Nat) (hm : m ≤ s)
    (b : Hex.Matrix Int k k) (v : Vector Int k) :
    Hex.Matrix.memLattice (negateNegRowsAux start hstop z m hm b) v ↔
      Hex.Matrix.memLattice b v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [negateNegRowsAux]
    split_ifs
    · exact (rowScale_neg_one_memLattice_iff _ _ v).trans (ih (by omega))
    · exact ih (by omega)

private theorem euclideanSweep_memLattice_iff {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k)
    (z : Fin s → Nat) (v : Vector Int k) :
    Hex.Matrix.memLattice (euclideanSweep start hstop j hj b z).1 v ↔
      Hex.Matrix.memLattice b v := by
  induction j generalizing b z with
  | zero => rfl
  | succ j ih =>
    simp only [euclideanSweep]
    have hne : (⟨start + j, by omega⟩ : Fin k) ≠ ⟨start + (j + 1), by omega⟩ := by
      intro h; have hv : start + j = start + (j + 1) := congrArg Fin.val h; omega
    exact (ih (by omega) _ _).trans (euclideanPairLoop_memLattice_iff b hne _ _ _ v)

/-- `euclideanInsert` is unimodular: it preserves integer row-lattice membership. -/
theorem euclideanInsert_memLattice_iff {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (z : Fin (stop - start) → Int) (v : Vector Int k) :
    Hex.Matrix.memLattice (euclideanInsert b start stop z) v ↔ Hex.Matrix.memLattice b v := by
  unfold euclideanInsert
  split_ifs with h
  · exact (euclideanSweep_memLattice_iff start (by omega) _ _ _ _ v).trans
      (negateNegRowsAux_memLattice_iff start (by omega) z _ _ b v)
  · rfl

private theorem euclideanPairStep_independent {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i.val + 1 = j.val) (a c : Nat) (hind : b.independent) :
    (euclideanPairStep b i j a c).1.independent := by
  have hj0 : 0 < j.val := by omega
  have hprev : Hex.GramSchmidt.prevRow j hj0 = i := by
    apply Fin.ext; dsimp [Hex.GramSchmidt.prevRow]; omega
  have hswap (M : Hex.Matrix Int k k) :
      Hex.Matrix.rowSwap M i j = Hex.GramSchmidt.Int.adjacentSwap M j hj0 := by
    unfold Hex.GramSchmidt.Int.adjacentSwap; rw [hprev]
  unfold euclideanPairStep
  by_cases hc : c = 0
  · simpa [hc] using hind
  · simp only [hc, ↓reduceIte]
    have h1 : (Hex.Matrix.rowSwap b i j).independent := by
      rw [hswap]; exact independent_adjacentSwap b j hj0 hind
    by_cases ha : a = 0
    · simpa [ha] using h1
    · simp only [ha, ↓reduceIte]
      exact independent_rowAdd_adjacent_rev _ i j hij _ h1

private theorem euclideanPairLoop_independent {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i.val + 1 = j.val) (a c fuel : Nat) (hind : b.independent) :
    (euclideanPairLoop b i j a c fuel).1.independent := by
  induction fuel generalizing b a c with
  | zero => exact hind
  | succ fuel ih =>
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · simpa [hc] using hind
    · simp only [hc, ↓reduceIte]
      exact ih _ _ _ (euclideanPairStep_independent b hij a c hind)

private theorem negateNegRowsAux_independent {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (m : Nat) (hm : m ≤ s)
    (b : Hex.Matrix Int k k) (hind : b.independent) :
    (negateNegRowsAux start hstop z m hm b).independent := by
  induction m with
  | zero => exact hind
  | succ m ih =>
    simp only [negateNegRowsAux]
    split_ifs
    · exact independent_rowScale_neg_one _ _ (ih (by omega))
    · exact ih (by omega)

private theorem euclideanSweep_independent {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k)
    (z : Fin s → Nat) (hind : b.independent) :
    (euclideanSweep start hstop j hj b z).1.independent := by
  induction j generalizing b z with
  | zero => exact hind
  | succ j ih =>
    simp only [euclideanSweep]
    exact ih (by omega) _ _ (euclideanPairLoop_independent b (by dsimp; omega) _ _ _ hind)

/-- `euclideanInsert` preserves linear independence (`b.independent`). -/
theorem euclideanInsert_independent {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (z : Fin (stop - start) → Int) (hind : b.independent) :
    (euclideanInsert b start stop z).independent := by
  unfold euclideanInsert
  split_ifs with h
  · exact euclideanSweep_independent start (by omega) _ _ _ _
      (negateNegRowsAux_independent start (by omega) z _ _ b hind)
  · exact hind

private theorem euclideanPairStep_gramDet_of_ne {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i.val + 1 = j.val) (a c : Nat)
    (r : Nat) (hr : r ≤ k) (hrj : r ≠ j.val) :
    Hex.GramSchmidt.Int.gramDet (euclideanPairStep b i j a c).1 r hr =
      Hex.GramSchmidt.Int.gramDet b r hr := by
  have hj0 : 0 < j.val := by omega
  have hprev : Hex.GramSchmidt.prevRow j hj0 = i := by
    apply Fin.ext; dsimp [Hex.GramSchmidt.prevRow]; omega
  have hswap (M : Hex.Matrix Int k k) :
      Hex.Matrix.rowSwap M i j = Hex.GramSchmidt.Int.adjacentSwap M j hj0 := by
    unfold Hex.GramSchmidt.Int.adjacentSwap; rw [hprev]
  unfold euclideanPairStep
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have h1 : Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap b i j) r hr =
        Hex.GramSchmidt.Int.gramDet b r hr := by
      rw [hswap]; exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne b j hj0 r hr hrj
    by_cases ha : a = 0
    · simpa [ha] using h1
    · simp only [ha, ↓reduceIte]
      rw [gramDet_rowAdd_adjacent_rev _ i j hij _ r hr hrj, h1]

private theorem euclideanPairLoop_gramDet_of_ne {k : Nat} (b : Hex.Matrix Int k k)
    {i j : Fin k} (hij : i.val + 1 = j.val) (a c fuel : Nat)
    (r : Nat) (hr : r ≤ k) (hrj : r ≠ j.val) :
    Hex.GramSchmidt.Int.gramDet (euclideanPairLoop b i j a c fuel).1 r hr =
      Hex.GramSchmidt.Int.gramDet b r hr := by
  induction fuel generalizing b a c with
  | zero => rfl
  | succ fuel ih =>
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      exact (ih _ _ _).trans (euclideanPairStep_gramDet_of_ne b hij a c r hr hrj)

private theorem negateNegRowsAux_gramDet {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (m : Nat) (hm : m ≤ s)
    (b : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k) :
    Hex.GramSchmidt.Int.gramDet (negateNegRowsAux start hstop z m hm b) r hr =
      Hex.GramSchmidt.Int.gramDet b r hr := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [negateNegRowsAux]
    split_ifs
    · exact (gramDet_rowScale_neg_one _ _ r hr).trans (ih (by omega))
    · exact ih (by omega)

private theorem euclideanSweep_gramDet_outside {k s : Nat} (start : Nat)
    (hstop : start + s ≤ k) (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k)
    (z : Fin s → Nat) (r : Nat) (hr : r ≤ k)
    (hout : r ≤ start ∨ start + s ≤ r) :
    Hex.GramSchmidt.Int.gramDet (euclideanSweep start hstop j hj b z).1 r hr =
      Hex.GramSchmidt.Int.gramDet b r hr := by
  induction j generalizing b z with
  | zero => rfl
  | succ j ih =>
    simp only [euclideanSweep]
    have hrj : r ≠ start + (j + 1) := by omega
    exact (ih (by omega) _ _).trans
      (euclideanPairLoop_gramDet_of_ne b (by dsimp; omega) _ _ _ r hr hrj)

/-- `euclideanInsert` preserves every leading Gram determinant `gramDet b r`
for `r ≤ start` and `stop ≤ r` (in particular, full `gramDet b k`). -/
theorem euclideanInsert_gramDet_eq_outside {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (z : Fin (stop - start) → Int)
    (r : Nat) (hr : r ≤ k) (hout : r ≤ start ∨ stop ≤ r) :
    Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) r hr =
      Hex.GramSchmidt.Int.gramDet b r hr := by
  unfold euclideanInsert
  split_ifs with h
  · have hout' : r ≤ start ∨ start + (stop - start) ≤ r := by omega
    exact (euclideanSweep_gramDet_outside start (by omega) _ _ _ _ r hr hout').trans
      (negateNegRowsAux_gramDet start (by omega) z _ _ b r hr)
  · rfl

theorem euclideanInsert_fullDet {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstop : stop ≤ k) (z : Fin (stop - start) → Int) :
    Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) k le_rfl =
      Hex.GramSchmidt.Int.gramDet b k le_rfl :=
  euclideanInsert_gramDet_eq_outside b start stop z k le_rfl (Or.inr hstop)

/-! ## Nonnegative representation invariant & Zero-Cascade row-norm bound -/

/-- Signed initial block rows after Step 1: `e u = ± b[start + u]` with
`((z u).natAbs : Int) * e u = z u * b[start + u]`. -/
private def signedBlockRow {k s : Nat} (b : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (u : Fin s) : Vector Int k :=
  if z u < 0 then
    Vector.ofFn fun col => (-1 : Int) * (b.row ⟨start + u.val, by omega⟩)[col]
  else
    b.row ⟨start + u.val, by omega⟩

private theorem signedBlockRow_mul_abs {k s : Nat} (b : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (u : Fin s) (col : Fin k) :
    (((z u).natAbs : Nat) : Int) * (signedBlockRow b start hstop z u)[col] =
      z u * (b.row ⟨start + u.val, by omega⟩)[col] := by
  unfold signedBlockRow
  by_cases hneg : z u < 0
  · simp only [hneg, ↓reduceIte, vec_get_ofFn]
    have habs : (((z u).natAbs : Nat) : Int) = -z u := by omega
    rw [habs]; ring
  · simp only [hneg, ↓reduceIte]
    have habs : (((z u).natAbs : Nat) : Int) = z u := by omega
    rw [habs]

private theorem signedBlockRow_normSq {k s : Nat} (b : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (u : Fin s) :
    (signedBlockRow b start hstop z u).normSq = bkzRowNorm b ⟨start + u.val, by omega⟩ := by
  rw [bkzRowNorm_eq]
  unfold signedBlockRow
  by_cases hneg : z u < 0
  · simp only [hneg, ↓reduceIte, Vector.normSq, dotProduct_eq_sum]
    refine Finset.sum_congr rfl (fun col _ => ?_)
    simp only [vec_get_ofFn]
    ring
  · simp [hneg]

/-- Rows outside `[start, stop)` are untouched by `negateNegRowsAux`, and rows inside
match `signedBlockRow`. -/
private theorem negateNegRowsAux_row {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) (m : Nat) (hm : m ≤ s) (b : Hex.Matrix Int k k) (r : Fin k) :
    (negateNegRowsAux start hstop z m hm b).row r =
      if h : start ≤ r.val ∧ r.val < start + m then
        signedBlockRow b start hstop z ⟨r.val - start, by omega⟩
      else
        b.row r := by
  induction m with
  | zero =>
    simp [negateNegRowsAux]
  | succ m ih =>
    simp only [negateNegRowsAux]
    by_cases hlast : r.val = start + m
    · have hrFin : r = ⟨start + m, by omega⟩ := Fin.ext hlast
      have hsub : r.val - start = m := by omega
      have hin : start ≤ r.val ∧ r.val < start + (m + 1) := by omega
      have hout : ¬ (start ≤ r.val ∧ r.val < start + m) := by omega
      rw [dite_eq_left hin]
      have hprev := ih (by omega)
      rw [dite_eq_right hout] at hprev
      have hIdx : (⟨r.val - start, by omega⟩ : Fin s) = ⟨m, hm⟩ := Fin.ext hsub
      rw [hIdx]
      unfold signedBlockRow
      by_cases hneg : z ⟨m, hm⟩ < 0
      · simp only [hneg, ↓reduceIte]
        rw [hrFin, Hex.Matrix.row_rowScale_self]
        apply Vector.ext
        intro c hc
        have hc' : c < k := hc
        let cf : Fin k := ⟨c, hc'⟩
        show (Vector.ofFn fun col => (-1 : Int) * _)[cf] = (Vector.ofFn fun col => (-1 : Int) * _)[cf]
        simp only [vec_get_ofFn, ← Hex.Matrix.getElem_row]
        rw [← hrFin]
        have hrow := congrArg (fun v : Vector Int k => v[cf]) hprev
        rw [hrow]
      · simp only [hneg, ↓reduceIte]
        rw [hprev, hrFin]
    · have hne : r ≠ ⟨start + m, by omega⟩ := fun h => hlast (congrArg Fin.val h)
      have hiff : (start ≤ r.val ∧ r.val < start + (m + 1)) ↔
          (start ≤ r.val ∧ r.val < start + m) := by omega
      by_cases hneg : z ⟨m, hm⟩ < 0
      · simp only [hneg, ↓reduceIte]
        rw [Hex.Matrix.row_rowScale_of_ne _ (-1) hne, ih (by omega)]
        by_cases h1 : start ≤ r.val ∧ r.val < start + m
        · rw [dite_eq_left h1, dite_eq_left (hiff.mpr h1)]
        · rw [dite_eq_right h1, dite_eq_right (mt hiff.mp h1)]
      · simp only [hneg, ↓reduceIte]
        rw [ih (by omega)]
        by_cases h1 : start ≤ r.val ∧ r.val < start + m
        · rw [dite_eq_left h1, dite_eq_left (hiff.mpr h1)]
        · rw [dite_eq_right h1, dite_eq_right (mt hiff.mp h1)]

/-- Nonnegative integer combination of vectors has squared norm at most `(∑ C_u)^2 * M`
whenever every basis vector has squared norm at most `M`. (Proof uses `2 * ⟨u, v⟩ ≤ ‖u‖² + ‖v‖²`.) -/
theorem nonneg_comb_normSq_le {k s : Nat} (e : Fin s → Vector Int k)
    (C : Fin s → Nat) (M : Int) (hM : ∀ u : Fin s, (e u).normSq ≤ M) :
    (∑ col : Fin k, (∑ u : Fin s, (C u : Int) * (e u)[col]) ^ 2) ≤
      ((∑ u : Fin s, C u : Nat) : Int) ^ 2 * M := by
  have hdot (u v : Fin s) : (e u).dotProduct (e v) ≤ M := by
    have h2 : 2 * (e u).dotProduct (e v) ≤ (e u).normSq + (e v).normSq := by
      rw [Vector.normSq, Vector.normSq, dotProduct_eq_sum, dotProduct_eq_sum, dotProduct_eq_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun col _ => ?_)
      nlinarith [sq_nonneg ((e u)[col] - (e v)[col])]
    linarith [hM u, hM v]
  have hexpand :
      (∑ col : Fin k, (∑ u : Fin s, (C u : Int) * (e u)[col]) ^ 2) =
        ∑ u : Fin s, ∑ v : Fin s, (C u : Int) * (C v : Int) * (e u).dotProduct (e v) := by
    calc
      (∑ col : Fin k, (∑ u : Fin s, (C u : Int) * (e u)[col]) ^ 2)
          = ∑ col : Fin k, ∑ u : Fin s, ∑ v : Fin s,
              ((C u : Int) * (C v : Int)) * ((e u)[col] * (e v)[col]) := by
            refine Finset.sum_congr rfl (fun col _ => ?_)
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            ring
      _ = ∑ u : Fin s, ∑ col : Fin k, ∑ v : Fin s,
            ((C u : Int) * (C v : Int)) * ((e u)[col] * (e v)[col]) := Finset.sum_comm
      _ = ∑ u : Fin s, ∑ v : Fin s, ∑ col : Fin k,
            ((C u : Int) * (C v : Int)) * ((e u)[col] * (e v)[col]) := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ u : Fin s, ∑ v : Fin s,
            (C u : Int) * (C v : Int) * (e u).dotProduct (e v) := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
            rw [dotProduct_eq_sum, Finset.mul_sum]
  rw [hexpand]
  calc
    (∑ u : Fin s, ∑ v : Fin s, (C u : Int) * (C v : Int) * (e u).dotProduct (e v))
        ≤ ∑ u : Fin s, ∑ v : Fin s, (C u : Int) * (C v : Int) * M := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
          exact mul_le_mul_of_nonneg_left (hdot u v) (by positivity)
    _ = ((∑ u : Fin s, C u : Nat) : Int) ^ 2 * M := by
          push_cast
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Ghost representation invariant for the inner pairwise Euclidean loop on `(j, j + 1)`.
Tracks exact nonnegative coefficient rows `rowA, rowC` in terms of `signedBlockRow`,
the exact linear-combination conservation law, and the Zero-Cascade L1 bound. -/
structure PairInv {k s : Nat} (b0 : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (j : Nat) (hj : j + 1 < s)
    (b : Hex.Matrix Int k k) (a c : Nat) (rowA rowC : Fin s → Nat) : Prop where
  repA : ∀ col : Fin k, (b.row ⟨start + j, by omega⟩)[col] =
    ∑ u : Fin s, (rowA u : Int) * (signedBlockRow b0 start hstop z u)[col]
  repC : ∀ col : Fin k, (b.row ⟨start + (j + 1), by omega⟩)[col] =
    ∑ u : Fin s, (rowC u : Int) * (signedBlockRow b0 start hstop z u)[col]
  comb : ∀ u : Fin s, a * rowA u + c * rowC u = if j ≤ u.val then (z u).natAbs else 0
  l1A : (∑ u : Fin s, rowA u) ≤ max 1 (∑ u : Fin s, (z u).natAbs)
  l1C : (∑ u : Fin s, rowC u) ≤ max 1 (∑ u : Fin s, (z u).natAbs)

private theorem pairInv_step {k s : Nat} {b0 : Hex.Matrix Int k k} {start : Nat}
    {hstop : start + s ≤ k} {z : Fin s → Int} {j : Nat} {hj : j + 1 < s}
    {b : Hex.Matrix Int k k} {a c : Nat} {rowA rowC : Fin s → Nat}
    (inv : PairInv b0 start hstop z j hj b a c rowA rowC) :
    let res := euclideanPairStep b ⟨start + j, by omega⟩ ⟨start + (j + 1), by omega⟩ a c
    ∃ rowA' rowC',
      PairInv b0 start hstop z j hj res.1 res.2.1 res.2.2 rowA' rowC' ∧
      (∀ r : Fin k, r.val ≠ start + j → r.val ≠ start + (j + 1) → res.1.row r = b.row r) := by
  let iFin : Fin k := ⟨start + j, by omega⟩
  let jFin : Fin k := ⟨start + (j + 1), by omega⟩
  have hij : iFin ≠ jFin := fun h => by
    have hv : start + j = start + (j + 1) := congrArg Fin.val h
    omega
  unfold euclideanPairStep
  by_cases hc : c = 0
  · subst hc
    rw [ite_eq_left rfl]
    exact ⟨rowA, rowC, inv, fun _ _ _ => rfl⟩
  · simp only [hc, ↓reduceIte]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      refine ⟨rowC, rowA, ⟨?_, ?_, ?_, inv.l1C, inv.l1A⟩, ?_⟩
      · intro col
        rw [Hex.Matrix.row_rowSwap_left]
        exact inv.repC col
      · intro col
        rw [Hex.Matrix.row_rowSwap_right]
        exact inv.repA col
      · intro u
        have hc' := inv.comb u
        rw [ha, zero_mul, zero_add] at hc'
        simpa using hc'
      · intro r hri hrj
        exact Hex.Matrix.row_rowSwap_of_ne b
          (fun h => hri (congrArg Fin.val h))
          (fun h => hrj (congrArg Fin.val h))
    · simp only [ha, ↓reduceIte]
      let q : Nat := a / c
      let r : Nat := a % c
      let rowA' : Fin s → Nat := fun u => rowC u + q * rowA u
      have hcomb' (u : Fin s) : c * rowA' u + r * rowA u = if j ≤ u.val then (z u).natAbs else 0 := by
        dsimp [rowA', q, r]
        have hdm : c * (a / c) + a % c = a := Nat.div_add_mod a c
        calc
          c * (rowC u + a / c * rowA u) + a % c * rowA u
              = (c * (a / c) + a % c) * rowA u + c * rowC u := by ring
          _ = a * rowA u + c * rowC u := by rw [hdm]
          _ = if j ≤ u.val then (z u).natAbs else 0 := inv.comb u
      have hl1A' : (∑ u : Fin s, rowA' u) ≤ max 1 (∑ u : Fin s, (z u).natAbs) := by
        have hcpos : 1 ≤ c := Nat.pos_of_ne_zero hc
        have hterm (u : Fin s) : rowA' u ≤ (z u).natAbs := by
          have h1 : rowA' u ≤ c * rowA' u := Nat.le_mul_of_pos_left _ hcpos
          have h2 : c * rowA' u ≤ c * rowA' u + r * rowA u := Nat.le_add_right _ _
          have h3 : (if j ≤ u.val then (z u).natAbs else 0) ≤ (z u).natAbs := by
            split_ifs <;> omega
          exact h1.trans (h2.trans ((hcomb' u).le.trans h3))
        exact (Finset.sum_le_sum (fun u _ => hterm u)).trans (le_max_right 1 _)
      refine ⟨rowA', rowA, ⟨?_, ?_, hcomb', hl1A', inv.l1A⟩, ?_⟩
      · intro col
        change ((Hex.Matrix.rowAdd (Hex.Matrix.rowSwap b iFin jFin) jFin iFin (q : Int)).row iFin)[col] = _
        rw [Hex.Matrix.row_rowAdd_dst, vec_get_ofFn]
        have h1 : (Hex.Matrix.rowSwap b iFin jFin)[iFin][col] = (b.row jFin)[col] := by
          rw [← Hex.Matrix.getElem_row, Hex.Matrix.row_rowSwap_left]
        have h2 : (Hex.Matrix.rowSwap b iFin jFin)[jFin][col] = (b.row iFin)[col] := by
          rw [← Hex.Matrix.getElem_row, Hex.Matrix.row_rowSwap_right]
        rw [h1, h2, inv.repC col, inv.repA col]
        dsimp [rowA']
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        ring
      · intro col
        rw [Hex.Matrix.row_rowAdd_src_of_ne _ _ hij.symm, Hex.Matrix.row_rowSwap_right]
        exact inv.repA col
      · intro r hri hrj
        have hri' : r ≠ iFin := fun h => hri (congrArg Fin.val h)
        have hrj' : r ≠ jFin := fun h => hrj (congrArg Fin.val h)
        rw [Hex.Matrix.row_rowAdd_of_ne _ jFin _ hri',
            Hex.Matrix.row_rowSwap_of_ne b hri' hrj']

/-- The inner Euclidean loop preserves `PairInv` at EVERY intermediate step count `fuel`,
and never touches any row other than `start + j` and `start + j + 1`. -/
private theorem pairInv_loop {k s : Nat} {b0 : Hex.Matrix Int k k} {start : Nat}
    {hstop : start + s ≤ k} {z : Fin s → Int} {j : Nat} {hj : j + 1 < s}
    (fuel : Nat) {b : Hex.Matrix Int k k} {a c : Nat} {rowA rowC : Fin s → Nat}
    (inv : PairInv b0 start hstop z j hj b a c rowA rowC) :
    let res := euclideanPairLoop b ⟨start + j, by omega⟩ ⟨start + (j + 1), by omega⟩ a c fuel
    ∃ rowA' rowC',
      PairInv b0 start hstop z j hj res.1 res.2.1 res.2.2 rowA' rowC' ∧
      (∀ r : Fin k, r.val ≠ start + j → r.val ≠ start + (j + 1) → res.1.row r = b.row r) := by
  induction fuel generalizing b a c rowA rowC with
  | zero => exact ⟨rowA, rowC, inv, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    simp only [euclideanPairLoop]
    by_cases hc : c = 0
    · subst hc
      rw [ite_eq_left rfl]
      exact ⟨rowA, rowC, inv, fun _ _ _ => rfl⟩
    · simp only [hc, ↓reduceIte]
      obtain ⟨rowA1, rowC1, inv1, hother1⟩ := pairInv_step inv
      obtain ⟨rowA2, rowC2, inv2, hother2⟩ := ih inv1
      exact ⟨rowA2, rowC2, inv2, fun r hri hrj => (hother2 r hri hrj).trans (hother1 r hri hrj)⟩

/-- Outer sweep invariant at index `j < s`:
* rows outside `[start, start + s)` equal `b0`;
* every row inside `[start, start + s)` is a nonnegative integer combination `C t` of
  `signedBlockRow` with L1 norm `≤ max 1 (∑ |z u|)`;
* rows `< j` are still untouched unit rows with `z_cur t = |z t|`;
* row `j` satisfies `z_cur j * C j u = if j ≤ u then |z u| else 0`;
* scalars above `j` are `0`. -/
structure SweepInv {k s : Nat} (b0 : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (z : Fin s → Int) (j : Nat) (hj : j < s)
    (b : Hex.Matrix Int k k) (zCur : Fin s → Nat) (C : Fin s → Fin s → Nat) : Prop where
  outside : ∀ r : Fin k, r.val < start ∨ start + s ≤ r.val → b.row r = b0.row r
  rep : ∀ t : Fin s, ∀ col : Fin k, (b.row ⟨start + t.val, by omega⟩)[col] =
    ∑ u : Fin s, (C t u : Int) * (signedBlockRow b0 start hstop z u)[col]
  prefixUnit : ∀ t : Fin s, t.val < j →
    (∀ u : Fin s, C t u = if u = t then 1 else 0) ∧ zCur t = (z t).natAbs
  active : ∀ u : Fin s, zCur ⟨j, hj⟩ * C ⟨j, hj⟩ u = if j ≤ u.val then (z u).natAbs else 0
  zeroTail : ∀ t : Fin s, j < t.val → zCur t = 0
  l1Bound : ∀ t : Fin s, (∑ u : Fin s, C t u) ≤ max 1 (∑ u : Fin s, (z u).natAbs)

private theorem sweepInv_initial {k s : Nat} (b0 : Hex.Matrix Int k k) (start : Nat)
    (hstop : start + s ≤ k) (hs : 0 < s) (z : Fin s → Int) :
    SweepInv b0 start hstop z (s - 1) (by omega)
      (negateNegRowsAux start hstop z s (le_refl s) b0) (zAbs z)
      (fun t u => if u = t then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hout
    rw [negateNegRowsAux_row]
    have hnot : ¬ (start ≤ r.val ∧ r.val < start + s) := by omega
    rw [dite_eq_right hnot]
  · intro t col
    rw [negateNegRowsAux_row]
    have hin : start ≤ start + t.val ∧ start + t.val < start + s := by omega
    rw [dite_eq_left hin]
    have hsub : (⟨start + t.val - start, by omega⟩ : Fin s) = t := Fin.ext (by dsimp; omega)
    rw [hsub]
    have hsum :
        (∑ u : Fin s, ((if u = t then 1 else 0 : Nat) : Int) *
            (signedBlockRow b0 start hstop z u)[col]) =
          (signedBlockRow b0 start hstop z t)[col] := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hut; simp [hut]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    exact hsum.symm
  · intro t _
    exact ⟨fun _ => rfl, rfl⟩
  · intro u
    dsimp [zAbs]
    by_cases hu : u.val = s - 1
    · have hueq : u = ⟨s - 1, by omega⟩ := Fin.ext hu
      rw [hueq]
      simp
    · have hlt : ¬ (s - 1 ≤ u.val) := by omega
      have hne : u ≠ ⟨s - 1, by omega⟩ := fun h => hu (congrArg Fin.val h)
      simp [hne, hlt]
  · intro t ht; omega
  · intro t
    have hsum : (∑ u : Fin s, (if u = t then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hut; simp [hut]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [hsum]
    exact le_max_left 1 _

/-- Executing `euclideanSweep` preserves `SweepInv` down to `j = 0`, and EVERY intermediate
matrix inside every inner loop step satisfies the Zero-Cascade row-norm bound. -/
private theorem sweepInv_run {k s : Nat} {b0 : Hex.Matrix Int k k} {start : Nat}
    {hstop : start + s ≤ k} {z : Fin s → Int}
    (j : Nat) (hj : j < s) {b : Hex.Matrix Int k k} {zCur : Fin s → Nat}
    {C : Fin s → Fin s → Nat}
    (inv : SweepInv b0 start hstop z j hj b zCur C) :
    let res := euclideanSweep start hstop j hj b zCur
    ∃ C', SweepInv b0 start hstop z 0 (by omega) res.1 res.2 C' := by
  induction j generalizing b zCur C with
  | zero => exact ⟨C, inv⟩
  | succ j ih =>
    simp only [euclideanSweep]
    have hpref := inv.prefixUnit ⟨j, by omega⟩ (Nat.lt_succ_self j)
    have hPairInit : PairInv b0 start hstop z j hj b (zCur ⟨j, by omega⟩) (zCur ⟨j + 1, hj⟩)
        (C ⟨j, by omega⟩) (C ⟨j + 1, hj⟩) := by
      refine ⟨inv.rep ⟨j, by omega⟩, inv.rep ⟨j + 1, hj⟩, ?_,
              inv.l1Bound ⟨j, by omega⟩, inv.l1Bound ⟨j + 1, hj⟩⟩
      intro u
      rw [hpref.1 u, hpref.2, inv.active u]
      by_cases hu : u.val = j
      · have hueq : u = ⟨j, by omega⟩ := Fin.ext hu
        rw [hueq]
        simp
      · have hne : u ≠ ⟨j, by omega⟩ := fun h => hu (congrArg Fin.val h)
        simp only [hne, ite_false, mul_zero, zero_add]
        by_cases hjle : j ≤ u.val
        · have hj1le : j + 1 ≤ u.val := by omega
          simp [hjle, hj1le]
        · have hj1nle : ¬ (j + 1 ≤ u.val) := by omega
          simp [hjle, hj1nle]
    let iFin : Fin k := ⟨start + j, by omega⟩
    let jFin : Fin k := ⟨start + (j + 1), by omega⟩
    let a := zCur ⟨j, by omega⟩
    let c := zCur ⟨j + 1, hj⟩
    obtain ⟨rowA', rowC', hPairEnd, hOther⟩ := pairInv_loop (pairFuel c) hPairInit
    have hcEnd : (euclideanPairLoop b iFin jFin a c (pairFuel c)).2.2 = 0 :=
      euclideanPairLoop_pairFuel_terminates b iFin jFin a c
    let res := euclideanPairLoop b iFin jFin a c (pairFuel c)
    let zNext : Fin s → Nat := fun u =>
      if u.val = j then res.2.1 else if u.val = j + 1 then res.2.2 else zCur u
    let CNext : Fin s → Fin s → Nat := fun t =>
      if t.val = j then rowA' else if t.val = j + 1 then rowC' else C t
    have hInvNext : SweepInv b0 start hstop z j (by omega) res.1 zNext CNext := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hout
        rw [hOther r (by omega) (by omega)]
        exact inv.outside r hout
      · intro t col
        by_cases htj : t.val = j
        · have hteq : (⟨start + t.val, by omega⟩ : Fin k) = iFin := Fin.ext (by dsimp [iFin]; omega)
          rw [hteq]
          simp only [CNext, htj, ↓reduceIte]
          exact hPairEnd.repA col
        · by_cases htj1 : t.val = j + 1
          · have hteq : (⟨start + t.val, by omega⟩ : Fin k) = jFin :=
              Fin.ext (by dsimp [jFin]; omega)
            rw [hteq]
            simp only [CNext, ite_eq_right htj, ite_eq_left htj1]
            exact hPairEnd.repC col
          · simp only [CNext, ite_eq_right htj, ite_eq_right htj1]
            rw [hOther ⟨start + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact inv.rep t col
      · intro t htlt
        have hne1 : t.val ≠ j := by omega
        have hne2 : t.val ≠ j + 1 := by omega
        simp only [CNext, zNext, ite_eq_right hne1, ite_eq_right hne2]
        exact inv.prefixUnit t (by omega)
      · intro u
        simp only [CNext, zNext, ↓reduceIte]
        have hcomb := hPairEnd.comb u
        change res.2.1 * rowA' u + res.2.2 * rowC' u = _ at hcomb
        rw [hcEnd, zero_mul, add_zero] at hcomb
        exact hcomb
      · intro t htgt
        have hne1 : t.val ≠ j := by omega
        by_cases htj1 : t.val = j + 1
        · simp only [zNext, ite_eq_right hne1, ite_eq_left htj1]
          exact hcEnd
        · simp only [zNext, ite_eq_right hne1, ite_eq_right htj1]
          exact inv.zeroTail t (by omega)
      · intro t
        dsimp [CNext]
        split_ifs
        · exact hPairEnd.l1A
        · exact hPairEnd.l1C
        · exact inv.l1Bound t
    exact ih (by omega) hInvNext

/-- **Zero-Cascade intermediate bound**: at any intermediate step `fuel` of an inner
Euclidean loop satisfying `PairInv`, both active rows have squared norm at most
`(max 1 (∑ |z u|))^2 * M`, hence `≤ (s * Z)^2 * M` when `z ≠ 0` and `∀ u, |z u| ≤ Z`. -/
theorem euclideanPairLoop_intermediate_rowNorm_bound {k s : Nat}
    {b0 : Hex.Matrix Int k k} {start : Nat} {hstop : start + s ≤ k}
    {z : Fin s → Int} {j : Nat} {hj : j + 1 < s}
    (fuel : Nat) {b : Hex.Matrix Int k k} {a c : Nat} {rowA rowC : Fin s → Nat}
    (inv : PairInv b0 start hstop z j hj b a c rowA rowC)
    {M : Int} (hM : ∀ r : Fin k, bkzRowNorm b0 r ≤ M)
    {Z : Nat} (hz : z ≠ 0) (hZ : ∀ u : Fin s, (z u).natAbs ≤ Z) :
    let b' := (euclideanPairLoop b ⟨start + j, by omega⟩ ⟨start + (j + 1), by omega⟩ a c fuel).1
    bkzRowNorm b' ⟨start + j, by omega⟩ ≤ ((s * Z : Nat) : Int) ^ 2 * M ∧
    bkzRowNorm b' ⟨start + (j + 1), by omega⟩ ≤ ((s * Z : Nat) : Int) ^ 2 * M := by
  obtain ⟨rowA', rowC', inv', _⟩ := pairInv_loop fuel inv
  have hMnn : 0 ≤ M := (bkzRowNorm_nonneg b0 ⟨start + j, by omega⟩).trans (hM _)
  have hsumPos : 1 ≤ ∑ u : Fin s, (z u).natAbs := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨u0, hu0⟩ := hex
    have h1 : 1 ≤ (z u0).natAbs := Int.natAbs_pos.mpr hu0
    exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => (z u).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
  have hsumLe : max 1 (∑ u : Fin s, (z u).natAbs) ≤ s * Z := by
    rw [max_eq_right hsumPos]
    calc
      (∑ u : Fin s, (z u).natAbs) ≤ ∑ _u : Fin s, Z := Finset.sum_le_sum (fun u _ => hZ u)
      _ = s * Z := by simp
  have heNorm (u : Fin s) : (signedBlockRow b0 start hstop z u).normSq ≤ M := by
    rw [signedBlockRow_normSq]; exact hM _
  constructor
  · unfold bkzRowNorm
    simp only [inv'.repA]
    refine (nonneg_comb_normSq_le _ rowA' M heNorm).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hMnn
    have hle : (∑ u : Fin s, rowA' u) ≤ s * Z := inv'.l1A.trans hsumLe
    have hleInt : ((∑ u : Fin s, rowA' u : Nat) : Int) ≤ ((s * Z : Nat) : Int) := by exact_mod_cast hle
    exact pow_le_pow_left₀ (by positivity) hleInt 2
  · unfold bkzRowNorm
    simp only [inv'.repC]
    refine (nonneg_comb_normSq_le _ rowC' M heNorm).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hMnn
    have hle : (∑ u : Fin s, rowC' u) ≤ s * Z := inv'.l1C.trans hsumLe
    have hleInt : ((∑ u : Fin s, rowC' u : Nat) : Int) ≤ ((s * Z : Nat) : Int) := by exact_mod_cast hle
    exact pow_le_pow_left₀ (by positivity) hleInt 2

/-- **Zero-Cascade final row-norm bound**: every row of `euclideanInsert b start stop z`
has squared norm at most `((stop - start) * Z)^2 * M` whenever `z ≠ 0`,
`∀ u, |z u| ≤ Z`, and `∀ r, bkzRowNorm b r ≤ M`. -/
theorem euclideanInsert_rowNorm_bound {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) (hz : z ≠ 0)
    (Z : Nat) (hZ : ∀ u : Fin (stop - start), (z u).natAbs ≤ Z)
    (M : Int) (hM : ∀ r : Fin k, bkzRowNorm b r ≤ M) (m : Fin k) :
    bkzRowNorm (euclideanInsert b start stop z) m ≤ (((stop - start) * Z : Nat) : Int) ^ 2 * M := by
  let s := stop - start
  have hs : 0 < s := by omega
  have hstop' : start + s ≤ k := by omega
  have hMnn : 0 ≤ M := (bkzRowNorm_nonneg b m).trans (hM m)
  have hsumPos : 1 ≤ ∑ u : Fin s, (z u).natAbs := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨u0, hu0⟩ := hex
    have h1 : 1 ≤ (z u0).natAbs := Int.natAbs_pos.mpr hu0
    exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => (z u).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
  have hsumLe : max 1 (∑ u : Fin s, (z u).natAbs) ≤ s * Z := by
    rw [max_eq_right hsumPos]
    calc
      (∑ u : Fin s, (z u).natAbs) ≤ ∑ _u : Fin s, Z := Finset.sum_le_sum (fun u _ => hZ u)
      _ = s * Z := by simp
  have h1le : (1 : Int) ≤ (((s * Z : Nat) : Int) ^ 2) := by
    have h1 : 1 ≤ s * Z := (le_max_left 1 _).trans hsumLe
    have h1Int : (1 : Int) ≤ ((s * Z : Nat) : Int) := by exact_mod_cast h1
    nlinarith
  have hinit := sweepInv_initial b start hstop' hs z
  obtain ⟨C', hEnd⟩ := sweepInv_run (s - 1) (by omega) hinit
  have hins : euclideanInsert b start stop z =
      (euclideanSweep start hstop' (s - 1) (by omega)
        (negateNegRowsAux start hstop' z s (le_refl s) b) (zAbs z)).1 := by
    unfold euclideanInsert
    rw [dite_eq_left ⟨hstart, hstop⟩]
  rw [hins]
  by_cases hm : m.val < start ∨ start + s ≤ m.val
  · have hrow := hEnd.outside m hm
    rw [bkzRowNorm_eq, hrow, ← bkzRowNorm_eq]
    calc
      bkzRowNorm b m ≤ M := hM m
      _ = 1 * M := (one_mul M).symm
      _ ≤ (((s * Z : Nat) : Int) ^ 2) * M := mul_le_mul_of_nonneg_right h1le hMnn
  · have hmIn : start ≤ m.val ∧ m.val < start + s := by omega
    let t : Fin s := ⟨m.val - start, by omega⟩
    have hmEq : m = ⟨start + t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    have heNorm (u : Fin s) : (signedBlockRow b start hstop' z u).normSq ≤ M := by
      rw [signedBlockRow_normSq]; exact hM _
    unfold bkzRowNorm
    rw [hmEq]
    simp only [hEnd.rep t]
    refine (nonneg_comb_normSq_le _ (C' t) M heNorm).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hMnn
    have hle : (∑ u : Fin s, C' t u) ≤ s * Z := (hEnd.l1Bound t).trans hsumLe
    have hleInt : ((∑ u : Fin s, C' t u : Nat) : Int) ≤ ((s * Z : Nat) : Int) := by exact_mod_cast hle
    exact pow_le_pow_left₀ (by positivity) hleInt 2

/-- Corollary of `euclideanInsert_rowNorm_bound` phrased directly with the maximum row norm
`Finset.univ.sup' _ (bkzRowNorm b)`. -/
theorem euclideanInsert_rowNorm_bound_max {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) (hz : z ≠ 0)
    (Z : Nat) (hZ : ∀ u : Fin (stop - start), (z u).natAbs ≤ Z) (m : Fin k) :
    bkzRowNorm (euclideanInsert b start stop z) m ≤
      (((stop - start) * Z : Nat) : Int) ^ 2 *
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (bkzRowNorm b) :=
  euclideanInsert_rowNorm_bound b start stop hstart hstop z hz Z hZ
    (Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (bkzRowNorm b))
    (fun r => Finset.le_sup' (bkzRowNorm b) (Finset.mem_univ r)) m

/-- **L1-tight final row-norm bound** (sharpening `euclideanInsert_rowNorm_bound`): the uniform
`(stop - start) * Z` factor is replaced by an arbitrary `L ≥ max 1 (∑ |z u|)`. With the exact
geometric coordinate bound `|z u| ≤ (3/2)^(s-1-u) √α^(s-1)` one has `L ≤ 3 (3/2)^(s-1) √α^(s-1)`,
i.e. `s²` is replaced by `9`. -/
theorem euclideanInsert_rowNorm_bound_L1 {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) (hz : z ≠ 0)
    (L : Nat) (hL : ∑ u : Fin (stop - start), (z u).natAbs ≤ L)
    (M : Int) (hM : ∀ r : Fin k, bkzRowNorm b r ≤ M) (m : Fin k) :
    bkzRowNorm (euclideanInsert b start stop z) m ≤ ((L : Nat) : Int) ^ 2 * M := by
  let s := stop - start
  have hs : 0 < s := by omega
  have hstop' : start + s ≤ k := by omega
  have hMnn : 0 ≤ M := (bkzRowNorm_nonneg b m).trans (hM m)
  have hsumPos : 1 ≤ ∑ u : Fin s, (z u).natAbs := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨u0, hu0⟩ := hex
    have h1 : 1 ≤ (z u0).natAbs := Int.natAbs_pos.mpr hu0
    exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => (z u).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
  have hsumLe : max 1 (∑ u : Fin s, (z u).natAbs) ≤ L := by
    rw [max_eq_right hsumPos]
    exact hL
  have h1le : (1 : Int) ≤ (((L : Nat) : Int) ^ 2) := by
    have h1 : 1 ≤ L := (le_max_left 1 _).trans hsumLe
    have h1Int : (1 : Int) ≤ ((L : Nat) : Int) := by exact_mod_cast h1
    nlinarith
  have hinit := sweepInv_initial b start hstop' hs z
  obtain ⟨C', hEnd⟩ := sweepInv_run (s - 1) (by omega) hinit
  have hins : euclideanInsert b start stop z =
      (euclideanSweep start hstop' (s - 1) (by omega)
        (negateNegRowsAux start hstop' z s (le_refl s) b) (zAbs z)).1 := by
    unfold euclideanInsert
    rw [dite_eq_left ⟨hstart, hstop⟩]
  rw [hins]
  by_cases hm : m.val < start ∨ start + s ≤ m.val
  · have hrow := hEnd.outside m hm
    rw [bkzRowNorm_eq, hrow, ← bkzRowNorm_eq]
    calc
      bkzRowNorm b m ≤ M := hM m
      _ = 1 * M := (one_mul M).symm
      _ ≤ (((L : Nat) : Int) ^ 2) * M := mul_le_mul_of_nonneg_right h1le hMnn
  · have hmIn : start ≤ m.val ∧ m.val < start + s := by omega
    let t : Fin s := ⟨m.val - start, by omega⟩
    have hmEq : m = ⟨start + t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    have heNorm (u : Fin s) : (signedBlockRow b start hstop' z u).normSq ≤ M := by
      rw [signedBlockRow_normSq]; exact hM _
    unfold bkzRowNorm
    rw [hmEq]
    simp only [hEnd.rep t]
    refine (nonneg_comb_normSq_le _ (C' t) M heNorm).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hMnn
    have hle : (∑ u : Fin s, C' t u) ≤ L := (hEnd.l1Bound t).trans hsumLe
    have hleInt : ((∑ u : Fin s, C' t u : Nat) : Int) ≤ ((L : Nat) : Int) := by exact_mod_cast hle
    exact pow_le_pow_left₀ (by positivity) hleInt 2

/-- Rows outside `[start, stop)` are completely unchanged by `euclideanInsert`. -/
theorem euclideanInsert_row_outside {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) (r : Fin k) (hr : r.val < start ∨ stop ≤ r.val) :
    (euclideanInsert b start stop z).row r = b.row r := by
  let s := stop - start
  have hs : 0 < s := by omega
  have hstop' : start + s ≤ k := by omega
  have hinit := sweepInv_initial b start hstop' hs z
  obtain ⟨_, hEnd⟩ := sweepInv_run (s - 1) (by omega) hinit
  have hins : euclideanInsert b start stop z =
      (euclideanSweep start hstop' (s - 1) (by omega)
        (negateNegRowsAux start hstop' z s (le_refl s) b) (zAbs z)).1 := by
    unfold euclideanInsert
    rw [dite_eq_left ⟨hstart, hstop⟩]
  rw [hins]
  exact hEnd.outside r (by omega)

/-! ## First-row divisibility and projected-norm Gram determinant bound -/

/-- Upon termination on any nonzero `z`, there exists `g ≥ 1` (the GCD of `|z_u|`)
such that `g • b'[start] = ∑ u, z u • b[start + u]`. -/
theorem euclideanInsert_first_row_divides {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) (hz : z ≠ 0) :
    ∃ g : Nat, 1 ≤ g ∧
      ∀ col : Fin k,
        (g : Int) * ((euclideanInsert b start stop z).row ⟨start, by omega⟩)[col] =
          ∑ u : Fin (stop - start), z u * (b.row ⟨start + u.val, by omega⟩)[col] := by
  let s := stop - start
  have hs : 0 < s := by omega
  have hstop' : start + s ≤ k := by omega
  have hinit := sweepInv_initial b start hstop' hs z
  obtain ⟨C', hEnd⟩ := sweepInv_run (s - 1) (by omega) hinit
  let res := euclideanSweep start hstop' (s - 1) (by omega)
    (negateNegRowsAux start hstop' z s (le_refl s) b) (zAbs z)
  have hins : euclideanInsert b start stop z = res.1 := by
    unfold euclideanInsert
    rw [dite_eq_left ⟨hstart, hstop⟩]
  let g : Nat := res.2 ⟨0, hs⟩
  have hgPos : 1 ≤ g := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨u0, hu0⟩ := hex
    have hact := hEnd.active u0
    simp only [Nat.zero_le, ↓reduceIte] at hact
    have hne : g ≠ 0 := by
      intro hg0
      have : (z u0).natAbs = 0 := by
        rw [← hact, show res.2 ⟨0, hs⟩ = 0 from hg0, zero_mul]
      exact hu0 (Int.natAbs_eq_zero.mp this)
    exact Nat.pos_of_ne_zero hne
  refine ⟨g, hgPos, fun col => ?_⟩
  rw [hins]
  have hrep := hEnd.rep ⟨0, hs⟩ col
  have hstartEq : (⟨start + 0, by omega⟩ : Fin k) = ⟨start, by omega⟩ := Fin.ext (Nat.add_zero start)
  rw [hstartEq] at hrep
  rw [hrep, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hact : g * C' ⟨0, hs⟩ u = (z u).natAbs := by
    have h := hEnd.active u
    simpa [g] using h
  calc
    (g : Int) * ((C' ⟨0, hs⟩ u : Int) * (signedBlockRow b start hstop' z u)[col])
        = (((g * C' ⟨0, hs⟩ u : Nat) : Int)) * (signedBlockRow b start hstop' z u)[col] := by
          push_cast; ring
    _ = (((z u).natAbs : Nat) : Int) * (signedBlockRow b start hstop' z u)[col] := by
          rw [hact]
    _ = z u * (b.row ⟨start + u.val, by omega⟩)[col] :=
          signedBlockRow_mul_abs b start hstop' z u col

/-- Squared Euclidean norm of the projection of `∑ u, z u • b[start + u]` orthogonal
to `span(b_0, ..., b_{start - 1})`, expressed directly in `b`'s Gram-Schmidt basis. -/
noncomputable def projectedNormSq {k : Nat} (b : Hex.Matrix Int k k) (start stop : Nat)
    (z : Fin (stop - start) → Int) : Rat :=
  if h : start < stop ∧ stop ≤ k then
    ∑ t : Fin (stop - start),
      (∑ u : Fin (stop - start),
        (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + u.val, by omega⟩ ⟨start + t.val, by omega⟩) ^ 2 *
      ((Hex.GramSchmidt.Int.basis b).row ⟨start + t.val, by omega⟩).normSq
  else
    0

theorem projectedNormSq_nonneg {k : Nat} (b : Hex.Matrix Int k k) (start stop : Nat)
    (z : Fin (stop - start) → Int) : 0 ≤ projectedNormSq b start stop z := by
  unfold projectedNormSq
  split_ifs with h
  · exact Finset.sum_nonneg (fun t _ =>
      mul_nonneg (sq_nonneg _) (orthogonal_normSq_nonneg b _))
  · exact le_rfl

/-- Upper-triangular form of `projectedNormSq` (matching `projBlockNormSq` directly):
for each block coordinate `u`, terms `t < u` vanish by `coeffs_upper` and `t = u` has
diagonal coefficient `1` by `coeffs_diag`. -/
theorem projectedNormSq_eq_upperTriangular {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) :
    projectedNormSq b start stop z =
      ∑ u : Fin (stop - start),
        ((z u : Rat) +
          ∑ t ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
              ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)) ^ 2 *
        ((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq := by
  unfold projectedNormSq
  rw [dite_eq_left ⟨hstart, hstop⟩]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 2
  have hsub :
      (∑ t : Fin (stop - start),
          (z t : Rat) *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
              ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩) =
        ∑ t ∈ Finset.Ici u,
          (z t : Rat) *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
              ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have hlt : t.val < u.val := by
      simp only [Finset.mem_Ici, not_le] at ht
      exact ht
    rw [Hex.GramSchmidt.Int.coeffs_upper b (start + t.val) (start + u.val)
        (by omega) (by omega) (by omega), mul_zero]
  rw [hsub]
  have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by
    ext t
    simp [le_iff_eq_or_lt]
  have hu_not_mem : u ∉ Finset.Ioi u := by simp
  rw [hsplit, Finset.sum_insert hu_not_mem,
      Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega), mul_one]
  congr 1
  refine Finset.sum_congr rfl fun t _ => mul_comm _ _

private theorem prefixCombination_mem_prefixSpan {k : Nat} (b : Hex.Matrix Int k k)
    (start : Nat) (hstart0 : 0 < start) (hstart : start < k) :
    Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) (start - 1) (by omega)
      (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b)
        (Hex.GramSchmidt.Int.basis b) start hstart) := by
  let c : Vector Rat (start - 1 + 1) := Vector.ofFn fun j =>
    Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start, hstart⟩ ⟨j.val, by omega⟩
  refine ⟨c, ?_⟩
  apply Vector.ext
  intro col hcol
  let colFin : Fin k := ⟨col, hcol⟩
  change (Hex.Matrix.vecMul c
      (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) (start - 1) (by omega)))[colFin] =
    (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b)
      (Hex.GramSchmidt.Int.basis b) start hstart)[colFin]
  rw [vecMul_eq_sum]
  -- Expand prefixCombination entrywise
  have hfold : ∀ (m : Nat) (hm : m ≤ start),
      (Fin.foldl m (fun acc (j : Fin m) =>
          acc + Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start, hstart⟩
            ⟨j.val, by omega⟩ • (Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩)
        (0 : Vector Rat k))[colFin] =
        ∑ j : Fin m,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start, hstart⟩ ⟨j.val, by omega⟩ *
            ((Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩)[colFin] := by
    intro m hm
    induction m with
    | zero => simp [Fin.foldl]
    | succ m ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      rw [vec_get_add, vec_get_smul]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
  rw [Hex.GramSchmidt.prefixCombination, hfold start (le_refl start)]
  have hEq : start - 1 + 1 = start := by omega
  refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => ?_)
  have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) (start - 1) (by omega)).row j =
      (Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩ := by
    simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows, vec_get_ofFn]
  rw [hrow]
  simp only [c, vec_get_ofFn]

private theorem vecMul_prefix_mem_prefixSpan {k : Nat} (M : Hex.Matrix Rat k k)
    (start : Nat) (hstart0 : 0 < start) (hstart : start < k)
    (w : Vector Rat k) (hzero : ∀ j : Fin k, start ≤ j.val → w[j] = 0) :
    Hex.GramSchmidt.prefixSpan M (start - 1) (by omega) (Hex.Matrix.vecMul w M) := by
  let wPref : Vector Rat (start - 1 + 1) := Vector.ofFn fun j => w[(⟨j.val, by omega⟩ : Fin k)]
  refine ⟨wPref, ?_⟩
  apply Vector.ext
  intro col hcol
  let colFin : Fin k := ⟨col, hcol⟩
  change (Hex.Matrix.vecMul wPref (Hex.GramSchmidt.prefixRows M (start - 1) (by omega)))[colFin] =
    (Hex.Matrix.vecMul w M)[colFin]
  rw [vecMul_eq_sum, vecMul_eq_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin k => j.val < start))]
  · refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩, Fin.ext rfl⟩)
      (fun j _ => ?_)
    simp only [wPref, Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows,
      vec_get_ofFn]
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    rw [hzero j hj, zero_mul]

private theorem prefixSpan_sub {k : Nat} (M : Hex.Matrix Rat k k) (p : Nat) (hp : p < k)
    {x y : Vector Rat k} (hx : Hex.GramSchmidt.prefixSpan M p hp x)
    (hy : Hex.GramSchmidt.prefixSpan M p hp y) :
    Hex.GramSchmidt.prefixSpan M p hp (x - y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨cx - cy, ?_⟩
  apply Vector.ext
  intro col hcol
  let colFin : Fin k := ⟨col, hcol⟩
  change (Hex.Matrix.vecMul (cx - cy) _)[colFin] =
    (Hex.Matrix.vecMul cx _ - Hex.Matrix.vecMul cy _)[colFin]
  rw [vec_get_sub, vecMul_eq_sum, vecMul_eq_sum, vecMul_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [vec_get_sub]
  ring

private theorem prefixSpan_smul {k : Nat} (M : Hex.Matrix Rat k k) (p : Nat) (hp : p < k)
    (a : Rat) {x : Vector Rat k} (hx : Hex.GramSchmidt.prefixSpan M p hp x) :
    Hex.GramSchmidt.prefixSpan M p hp (a • x) := by
  rcases hx with ⟨cx, rfl⟩
  refine ⟨a • cx, ?_⟩
  apply Vector.ext
  intro col hcol
  let colFin : Fin k := ⟨col, hcol⟩
  change (Hex.Matrix.vecMul (a • cx) _)[colFin] = (a • Hex.Matrix.vecMul cx _)[colFin]
  rw [vec_get_smul, vecMul_eq_sum, vecMul_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [vec_get_smul]
  ring

private theorem dotProduct_eq_zero_of_prefixSpan {k : Nat} (M : Hex.Matrix Rat k k)
    (p : Nat) (hp : p < k) {w u : Vector Rat k}
    (hw : Hex.GramSchmidt.prefixSpan M p hp w)
    (horth : ∀ i : Fin (p + 1), (M.row ⟨i.val, by omega⟩).dotProduct u = 0) :
    w.dotProduct u = 0 := by
  rcases hw with ⟨coeffs, rfl⟩
  rw [dotProduct_eq_sum]
  calc
    (∑ col : Fin k, (Hex.Matrix.vecMul coeffs (Hex.GramSchmidt.prefixRows M p hp))[col] * u[col])
        = ∑ col : Fin k, ∑ i : Fin (p + 1),
            coeffs[i] * (((Hex.GramSchmidt.prefixRows M p hp).row i)[col] * u[col]) := by
          refine Finset.sum_congr rfl (fun col _ => ?_)
          rw [vecMul_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i : Fin (p + 1), coeffs[i] *
          ((Hex.GramSchmidt.prefixRows M p hp).row i).dotProduct u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [dotProduct_eq_sum, Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hrow : (Hex.GramSchmidt.prefixRows M p hp).row i = M.row ⟨i.val, by omega⟩ := by
            simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows,
              vec_get_ofFn]
          rw [hrow, horth i, mul_zero]

private theorem row_representation_entry {n m : Nat} (b : Hex.Matrix Int n m)
    (i : Fin n) (col : Fin m) :
    ∑ j : Fin n,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
          ((Hex.GramSchmidt.Int.basis b).row j)[col] =
      ((b.row i)[col] : Rat) := by
  have hdecomp := congrArg (fun v : Vector Rat m => v[col])
    (Hex.GramSchmidt.Int.basis_decomposition b i.val i.isLt)
  rw [vec_get_map, vec_get_add] at hdecomp
  have hfold : ∀ (r : Nat) (hr : r ≤ i.val),
      (Fin.foldl r (fun acc (j : Fin r) =>
          acc + Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i
            ⟨j.val, by omega⟩ • (Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩)
        (0 : Vector Rat m))[col] =
        ∑ j : Fin r,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨j.val, by omega⟩ *
            ((Hex.GramSchmidt.Int.basis b).row ⟨j.val, by omega⟩)[col] := by
    intro r hr
    induction r with
    | zero => simp [Fin.foldl]
    | succ r ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, vec_get_add, vec_get_smul]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
  have hpref :
      (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b)
        (Hex.GramSchmidt.Int.basis b) i.val i.isLt)[col] =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
            ((Hex.GramSchmidt.Int.basis b).row j)[col] := by
    rw [Hex.GramSchmidt.prefixCombination, hfold i.val le_rfl]
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hpref] at hdecomp
  have hsub :
      (∑ j : Fin n,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
            ((Hex.GramSchmidt.Int.basis b).row j)[col]) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ i.val),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
            ((Hex.GramSchmidt.Int.basis b).row j)[col] := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    rw [Hex.GramSchmidt.Int.coeffs_upper b i.val j.val i.isLt j.isLt hj, zero_mul]
  have hsplit :
      Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi_not : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
  rw [hsub, hsplit, Finset.sum_insert hi_not,
    Hex.GramSchmidt.Int.coeffs_diag b i.val i.isLt, one_mul, ← hdecomp]

/-- **Projected-norm Gram determinant inequality**:
inserting `z ≠ 0` on `[start, stop)` yields
`gramDet b' (start + 1) ≤ gramDet b start * projectedNormSq b start stop z`. -/
theorem euclideanInsert_gramDet_le_projected {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hind : b.independent) (z : Fin (stop - start) → Int) (hz : z ≠ 0) :
    (Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) (start + 1) (by omega) : Rat) ≤
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : Rat) * projectedNormSq b start stop z := by
  let s := stop - start
  let b' := euclideanInsert b start stop z
  have hind' : b'.independent := euclideanInsert_independent b start stop z hind
  obtain ⟨g, hgPos, hdiv⟩ := euclideanInsert_first_row_divides b start stop hstart hstop z hz
  -- Build the full Gram-Schmidt coefficient vector of v = ∑ u, z u • b[start + u] in b's GS basis.
  let cFull : Vector Rat k := Vector.ofFn fun j =>
    ∑ u : Fin s, (z u : Rat) *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + u.val, by omega⟩ j
  let cPref : Vector Rat k := Vector.ofFn fun j => if j.val < start then cFull[j] else 0
  let cBlock : Vector Rat k := Vector.ofFn fun j =>
    if start ≤ j.val ∧ j.val < stop then cFull[j] else 0
  let u1 : Vector Rat k := Hex.Matrix.vecMul cBlock (Hex.GramSchmidt.Int.basis b)
  let u2 : Vector Rat k := (g : Rat) • (Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩
  -- Step 1: vRat = vecMul cPref (basis b) + u1 = u2 + g • prefixCombination(b', start)
  have hcFull_zero_above (j : Fin k) (hj : stop ≤ j.val) : cFull[j] = 0 := by
    simp only [cFull, vec_get_ofFn]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [Hex.GramSchmidt.Int.coeffs_upper b (start + u.val) j.val (by omega) j.isLt (by omega),
        mul_zero]
  have hvec_eq :
      Hex.Matrix.vecMul cPref (Hex.GramSchmidt.Int.basis b) + u1 =
        u2 + (g : Rat) • Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
          (Hex.GramSchmidt.Int.basis b') start (by omega) := by
    apply Vector.ext
    intro col hcol
    let colFin : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul cPref (Hex.GramSchmidt.Int.basis b) + u1)[colFin] =
      (u2 + (g : Rat) • Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
        (Hex.GramSchmidt.Int.basis b') start (by omega))[colFin]
    rw [vec_get_add, vec_get_add, vecMul_eq_sum, vecMul_eq_sum,
        ← Finset.sum_add_distrib]
    have hL :
        (∑ j : Fin k, (cPref[j] * ((Hex.GramSchmidt.Int.basis b).row j)[colFin] +
            cBlock[j] * ((Hex.GramSchmidt.Int.basis b).row j)[colFin])) =
          ∑ u : Fin s, (z u : Rat) * ((b.row ⟨start + u.val, by omega⟩)[colFin] : Rat) := by
      have hsplit : ∀ j : Fin k, cPref[j] + cBlock[j] = cFull[j] := by
        intro j
        simp only [cPref, cBlock, vec_get_ofFn]
        by_cases hj1 : j.val < start
        · have hj2 : ¬ (start ≤ j.val ∧ j.val < stop) := by omega
          simp [hj1, hj2]
        · by_cases hj2 : j.val < stop
          · have h2 : start ≤ j.val ∧ j.val < stop := by omega
            simp [hj1, h2]
          · have h2 : ¬ (start ≤ j.val ∧ j.val < stop) := by omega
            simp [hj1, h2, (hcFull_zero_above j (by omega)).symm]
      calc
        (∑ j : Fin k, (cPref[j] * ((Hex.GramSchmidt.Int.basis b).row j)[colFin] +
            cBlock[j] * ((Hex.GramSchmidt.Int.basis b).row j)[colFin]))
            = ∑ j : Fin k, cFull[j] * ((Hex.GramSchmidt.Int.basis b).row j)[colFin] := by
              refine Finset.sum_congr rfl (fun j _ => by rw [← add_mul, hsplit j])
        _ = ∑ j : Fin k, ∑ u : Fin s,
              (z u : Rat) * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + u.val, by omega⟩ j * ((Hex.GramSchmidt.Int.basis b).row j)[colFin]) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp only [cFull, vec_get_ofFn, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u : Fin s, (z u : Rat) *
              ∑ j : Fin k, Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + u.val, by omega⟩ j * ((Hex.GramSchmidt.Int.basis b).row j)[colFin] := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
        _ = ∑ u : Fin s, (z u : Rat) * ((b.row ⟨start + u.val, by omega⟩)[colFin] : Rat) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [row_representation_entry b ⟨start + u.val, by omega⟩ colFin]
    have hR :
        u2[colFin] + ((g : Rat) • Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
            (Hex.GramSchmidt.Int.basis b') start (by omega))[colFin] =
          ∑ u : Fin s, (z u : Rat) * ((b.row ⟨start + u.val, by omega⟩)[colFin] : Rat) := by
      have hdecomp := congrArg (fun v : Vector Rat k => v[colFin])
        (Hex.GramSchmidt.Int.basis_decomposition b' start (by omega))
      have hmap : (Vector.map (fun x : Int => (x : Rat)) (b'.row ⟨start, by omega⟩))[colFin] =
          ((b'.row ⟨start, by omega⟩)[colFin] : Rat) :=
        vec_get_map (fun x : Int => (x : Rat)) _ colFin
      rw [hmap, vec_get_add] at hdecomp
      have hu2c : u2[colFin] = (g : Rat) * ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩)[colFin] :=
        vec_get_smul (g : Rat) _ colFin
      rw [hu2c, vec_get_smul, ← mul_add, ← hdecomp]
      have hdivRat : ((g : Rat) * ((b'.row ⟨start, by omega⟩)[colFin] : Rat)) =
          ∑ u : Fin s, (z u : Rat) * ((b.row ⟨start + u.val, by omega⟩)[colFin] : Rat) := by
        have h := congrArg (fun x : Int => (x : Rat)) (hdiv colFin)
        simpa [b'] using h
      exact hdivRat
    rw [hL, hR]
  -- Step 2: u1.normSq = projectedNormSq b start stop z
  have hu1_normSq : u1.normSq = projectedNormSq b start stop z := by
    have hs_def : s = stop - start := rfl
    have horth : ∀ i j : Fin k, i ≠ j →
        ((Hex.GramSchmidt.Int.basis b).row i).dotProduct
          ((Hex.GramSchmidt.Int.basis b).row j) = 0 := fun i j hij =>
      Hex.GramSchmidt.Int.basis_orthogonal b i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
    rw [Hex.GramSchmidt.normSq_vecMul_of_orthogonal _ _ horth]
    rw [show Fin.foldl k (fun acc j => acc + cBlock[j] * cBlock[j] *
        ((Hex.GramSchmidt.Int.basis b).row j).normSq) 0 =
        ∑ j : Fin k, cBlock[j] ^ 2 * ((Hex.GramSchmidt.Int.basis b).row j).normSq by
      simpa only [pow_two] using fold_sum (fun j : Fin k =>
        cBlock[j] * cBlock[j] * ((Hex.GramSchmidt.Int.basis b).row j).normSq)]
    unfold projectedNormSq
    rw [dite_eq_left ⟨hstart, hstop⟩]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin k =>
        start ≤ j.val ∧ j.val < stop))]
    · refine Finset.sum_bij (fun j hj => ⟨j.val - start, by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b'' hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - start = b''.val - start := congrArg Fin.val hab
          exact Fin.ext (by omega))
        (fun t _ => ⟨⟨start + t.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => ?_)
      have hj' := (Finset.mem_filter.mp hj).2
      have hjEq : (⟨start + (j.val - start), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simp only [cBlock, cFull, vec_get_ofFn, hj', and_self, ↓reduceIte, hjEq]
      rfl
    · intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [cBlock, vec_get_ofFn, hj, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), zero_mul]
  -- Step 3: u2.normSq = g^2 * ||(basis b').row start||^2
  have hu2_normSq : u2.normSq = (g : Rat) ^ 2 *
      ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩).normSq := by
    simp only [u2, Vector.normSq, dotProduct_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun col _ => ?_)
    rw [vec_get_smul]
    ring
  -- Step 4: u1.normSq = u2.normSq via orthogonality of (u1 - u2) to both u1 and u2
  have hnorm_eq : u1.normSq = u2.normSq := by
    by_cases hstart0 : start = 0
    · have hcPref0 : cPref = 0 := by
        apply Vector.ext
        intro i hi
        let iFin : Fin k := ⟨i, hi⟩
        have hlt : ¬ (iFin.val < start) := by dsimp [iFin]; omega
        change cPref[iFin] = (0 : Vector Rat k)[iFin]
        simp only [cPref, vec_get_ofFn, vec_get_zero, ite_eq_right hlt]
      have hvec0 : Hex.Matrix.vecMul cPref (Hex.GramSchmidt.Int.basis b) = 0 := by
        apply Vector.ext
        intro col hcol
        let colFin : Fin k := ⟨col, hcol⟩
        change (Hex.Matrix.vecMul cPref (Hex.GramSchmidt.Int.basis b))[colFin] =
          (0 : Vector Rat k)[colFin]
        rw [vecMul_eq_sum, vec_get_zero]
        exact Finset.sum_eq_zero (fun j _ => by rw [hcPref0, vec_get_zero, zero_mul])
      have hpfx0 : Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
          (Hex.GramSchmidt.Int.basis b') start (by omega) = 0 := by
        subst hstart0; rfl
      have hu12 : u1 = u2 := by
        apply Vector.ext
        intro col hcol
        let colFin : Fin k := ⟨col, hcol⟩
        have h := congrArg (fun v : Vector Rat k => v[colFin]) hvec_eq
        rw [hvec0, hpfx0, vec_get_add, vec_get_add, vec_get_zero] at h
        have hg0 : ((g : Rat) • (0 : Vector Rat k))[colFin] = 0 := by
          rw [vec_get_smul, vec_get_zero, mul_zero]
        rw [hg0, zero_add, add_zero] at h
        exact h
      rw [hu12]
    · have hpos : 0 < start := Nat.pos_of_ne_zero hstart0
      let p : Nat := start - 1
      have hp_def : p = start - 1 := rfl
      have hp : p < k := by omega
      -- Both castIntMatrix prefixes agree on 0..start-1
      have hcastPrefEq :
          Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b') p hp =
            Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b) p hp := by
        apply Hex.Matrix.ext_getElem
        intro r col
        simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.getElem_ofRows, vec_get_ofFn,
          Hex.Matrix.getElem_row, Hex.GramSchmidt.castIntMatrix, vec_get_map, mat_rows_get]
        have hrow := euclideanInsert_row_outside b start stop hstart hstop z
          ⟨r.val, by omega⟩ (Or.inl (by dsimp; omega))
        have hentry := congrArg (fun v : Vector Int k => v[col]) hrow
        exact congrArg (fun x : Int => (x : Rat)) hentry
      have hspanEq : ∀ w : Vector Rat k,
          Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b') p hp w ↔
            Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) p hp w := by
        intro w
        rw [Hex.GramSchmidt.Int.basis_span b' p hp w,
            Hex.GramSchmidt.Int.basis_span b p hp w]
        simp only [Hex.GramSchmidt.prefixSpan, hcastPrefEq]
      -- u1 - u2 = g • prefixComb(b', start) - vecMul cPref (basis b) lies in prefixSpan (basis b) p
      have hdiff_eq : u1 - u2 =
          (g : Rat) • Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
            (Hex.GramSchmidt.Int.basis b') start (by omega) -
          Hex.Matrix.vecMul cPref (Hex.GramSchmidt.Int.basis b) := by
        apply Vector.ext
        intro col hcol
        have h := congrArg (fun v : Vector Rat k => v[col]) hvec_eq
        rw [Vector.getElem_add, Vector.getElem_add] at h
        rw [Vector.getElem_sub, Vector.getElem_sub]
        linarith
      have hdiff_span_b : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) p hp (u1 - u2) := by
        rw [hdiff_eq]
        refine prefixSpan_sub _ p hp ?_ ?_
        · exact (hspanEq _).mp (prefixSpan_smul _ p hp (g : Rat)
            (prefixCombination_mem_prefixSpan b' start hpos (by omega)))
        · exact vecMul_prefix_mem_prefixSpan _ start hpos (by omega) cPref
            (fun j hj => by simp only [cPref, vec_get_ofFn, show ¬ (j.val < start) by omega, ↓reduceIte])
      have hdiff_span_b' : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b') p hp (u1 - u2) :=
        (hspanEq _).mpr hdiff_span_b
      -- (u1 - u2) ⊥ u1
      have horth1 : (u1 - u2).dotProduct u1 = 0 := by
        apply dotProduct_eq_zero_of_prefixSpan (Hex.GramSchmidt.Int.basis b) p hp hdiff_span_b
        intro i
        rw [dotProduct_eq_sum]
        calc
          (∑ col : Fin k, ((Hex.GramSchmidt.Int.basis b).row ⟨i.val, by omega⟩)[col] * u1[col])
              = ∑ col : Fin k, ∑ j : Fin k,
                  cBlock[j] * (((Hex.GramSchmidt.Int.basis b).row ⟨i.val, by omega⟩)[col] *
                    ((Hex.GramSchmidt.Int.basis b).row j)[col]) := by
                refine Finset.sum_congr rfl (fun col _ => ?_)
                dsimp [u1]
                rw [show (Hex.Matrix.vecMul cBlock (Hex.GramSchmidt.Int.basis b))[col.val] =
                    ∑ j : Fin k, cBlock[j.val] * ((Hex.GramSchmidt.Int.basis b).row j)[col.val] from
                  vecMul_eq_sum cBlock (Hex.GramSchmidt.Int.basis b) col, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ j : Fin k, cBlock[j] *
                ((Hex.GramSchmidt.Int.basis b).row ⟨i.val, by omega⟩).dotProduct
                  ((Hex.GramSchmidt.Int.basis b).row j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => by rw [dotProduct_eq_sum, Finset.mul_sum])
          _ = 0 := by
                refine Finset.sum_eq_zero (fun j _ => ?_)
                by_cases hj : start ≤ j.val ∧ j.val < stop
                · rw [Hex.GramSchmidt.Int.basis_orthogonal b i.val j.val (by omega) j.isLt
                      (by omega), mul_zero]
                · simp only [cBlock, vec_get_ofFn, hj, ↓reduceIte, zero_mul]
      -- (u1 - u2) ⊥ u2
      have horth2 : (u1 - u2).dotProduct u2 = 0 := by
        apply dotProduct_eq_zero_of_prefixSpan (Hex.GramSchmidt.Int.basis b') p hp hdiff_span_b'
        intro i
        rw [dotProduct_eq_sum]
        calc
          (∑ col : Fin k, ((Hex.GramSchmidt.Int.basis b').row ⟨i.val, by omega⟩)[col] * u2[col])
              = (g : Rat) * ((Hex.GramSchmidt.Int.basis b').row ⟨i.val, by omega⟩).dotProduct
                  ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩) := by
                rw [dotProduct_eq_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun col _ => ?_)
                dsimp [u2]
                rw [Vector.getElem_smul]
                change _ * ((g : Rat) * _) = _
                ring
          _ = 0 := by
                rw [Hex.GramSchmidt.Int.basis_orthogonal b' i.val start (by omega) (by omega)
                    (by omega), mul_zero]
      -- From (u1 - u2)·u1 = 0 and (u1 - u2)·u2 = 0 deduce u1·u1 = u2·u2
      have hexp1 : (u1 - u2).dotProduct u1 = u1.normSq - u2.dotProduct u1 := by
        simp only [Vector.normSq, dotProduct_eq_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun col _ => ?_)
        rw [vec_get_sub]; ring
      have hexp2 : (u1 - u2).dotProduct u2 = u1.dotProduct u2 - u2.normSq := by
        simp only [Vector.normSq, dotProduct_eq_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun col _ => ?_)
        rw [vec_get_sub]; ring
      have hcomm : u1.dotProduct u2 = u2.dotProduct u1 := by
        simp only [dotProduct_eq_sum]
        refine Finset.sum_congr rfl (fun col _ => mul_comm _ _)
      linarith
  -- Step 5: combine with g ≥ 1 and basis_normSq
  have hgSq : (1 : Rat) ≤ (g : Rat) ^ 2 := by
    have hg1 : (1 : Rat) ≤ (g : Rat) := by exact_mod_cast hgPos
    nlinarith
  have hnormLe : ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩).normSq ≤
      projectedNormSq b start stop z := by
    have hnn := orthogonal_normSq_nonneg b' ⟨start, by omega⟩
    calc
      ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩).normSq
          = 1 * ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩).normSq := (one_mul _).symm
      _ ≤ (g : Rat) ^ 2 * ((Hex.GramSchmidt.Int.basis b').row ⟨start, by omega⟩).normSq :=
          mul_le_mul_of_nonneg_right hgSq hnn
      _ = u2.normSq := hu2_normSq.symm
      _ = u1.normSq := hnorm_eq.symm
      _ = projectedNormSq b start stop z := hu1_normSq
  have hratio := Hex.GramSchmidt.Int.basis_normSq b' hind' start (by omega)
  have hdetEq : Hex.GramSchmidt.Int.gramDet b' start (by omega) =
      Hex.GramSchmidt.Int.gramDet b start (by omega) :=
    euclideanInsert_gramDet_eq_outside b start stop z start (by omega) (Or.inl le_rfl)
  have hdetPos : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : Rat) := by
    by_cases hs0 : start = 0
    · subst hs0; simp [Hex.GramSchmidt.Int.gramDet_zero]
    · exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b hind start (by omega) (Nat.pos_of_ne_zero hs0)
  rw [hratio, hdetEq] at hnormLe
  rw [mul_comm]
  exact (div_le_iff₀ hdetPos).mp hnormLe

/-- **Powered Minkowski/block-SVP Gram determinant inequality**:
if `z ≠ 0` achieves `(projectedNormSq b start stop z : ℝ) ^ s * d_start ≤ (gammaBarRat s : ℝ) ^ s * d_stop`,
then after `euclideanInsert`:
`(gramDet b' (start + 1) : ℝ) ^ s ≤ (gammaBarRat s : ℝ) ^ s * (gramDet b start : ℝ) ^ (s - 1) * (gramDet b stop : ℝ)`. -/
theorem euclideanInsert_gramDet_pow_le {k : Nat} (gammaBarRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hind : b.independent) (z : Fin (stop - start) → Int) (hz : z ≠ 0)
    (hshort :
      (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
      (gammaBarRat (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ)) :
    (Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) (start + 1) (by omega) : ℝ) ^
        (stop - start) ≤
      (gammaBarRat (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hrat := euclideanInsert_gramDet_le_projected b start stop hstart hstop hind z hz
  have hreal :
      (Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) (start + 1) (by omega) : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (projectedNormSq b start stop z : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_natCast, Rat.cast_mul] using h
  have hpow :
      (Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) (start + 1) (by omega) : ℝ) ^ s ≤
        ((Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (projectedNormSq b start stop z : ℝ)) ^ s :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hreal s
  have hdSplit :
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ s =
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  calc
    (Hex.GramSchmidt.Int.gramDet (euclideanInsert b start stop z) (start + 1) (by omega) : ℝ) ^ s
        ≤ ((Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
            (projectedNormSq b start stop z : ℝ)) ^ s := hpow
    _ = (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          ((projectedNormSq b start stop z : ℝ) ^ s *
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
          rw [mul_pow, hdSplit]; ring
    _ ≤ (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          ((gammaBarRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ)) :=
          mul_le_mul_of_nonneg_left hshort (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (gammaBarRat s : ℝ) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

end HermiteSVP.Bkz
