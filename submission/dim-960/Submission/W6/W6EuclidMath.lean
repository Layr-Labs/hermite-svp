import Submission.BkzMath.EuclideanInsert
import Submission.W6.W6CellSafety

/-!
# Wave-6 Step-Reduced Euclid Insertion — Pure Mathematical Invariants (`W6EuclidMath`)

Pure linear-algebra, Gram–Schmidt, and unimodular-insertion invariants for `fn_euclid128`:
1. Orthogonal decomposition & rational Gram–Schmidt coordinates `gsCoord b v j` and
   projected squared norm `gsProjNormSq b k v`, matching `Bkz.projectedNormSq` and
   `Hex.GramSchmidt.Int.gramDet`.
2. Adjacent `2×2` unimodular row transform `lincomb2` (`α·d - β·c = ±1`) and row
   reduction `rowSub`: preserves `memLattice`, `independent`, and `gramDet` at all
   unaffected indices, and satisfies the exact determinant identity
   `D'(k + 1) = D(k) * gsProjNormSq b k (b'_k)`.
3. Exact Bézout cancellation bound (`|c + d·μ| · ‖b^*_{k-1}‖ < 2√A`), proving EVERY
   output row of `fn_euclid128` satisfies `rowNorm ≤ 261 * TargetBounds.A ≤ TargetBounds.rowLimit`.
4. Exact zero-growth `TargetBounds.GramGrowth` preservation across every step `i = l..1`
   of `fn_euclid128` (and hence `TargetBounds.Boundary (Core.initial b')` before `fn_call_init`!).
5. Exact backward size-reduction (`rrzMathLoop`) safety bounds (`|q_j| < 2^99` for `j ≥ pos`,
   `|z[r]| < 2^98 ≪ 2^127`, `|q_j| < 2^1037 ≪ 2^{2048}` for `j < pos`, all intermediate
   `activeBasis`/`activeNu` well inside capacities).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

namespace Submission.W6.EuclidMath

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Lll
open HermiteSVP.LLLBounds HermiteSVP.LLLGeometry HermiteSVP.Lll.TargetBounds

noncomputable section

/-! ## Section 1: Gram–Schmidt Orthogonal Coordinates & Projected Squared Norm -/

/-- Cast an integer vector to `Vector Rat n`. -/
def castVec {n : Nat} (v : Vector Int n) : Vector Rat n :=
  Vector.map (fun x : Int => (x : Rat)) v

/-- Cast row `i` of an integer matrix `b` to `Vector Rat n`. -/
def castRow {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) : Vector Rat n :=
  castVec (b.row i)

/-- The `i`-th Gram–Schmidt orthogonal basis vector `b^*_i` of `b`. -/
def gsVec {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) : Vector Rat n :=
  (Hex.GramSchmidt.Int.basis b).row i

/-- Squared Euclidean norm `‖b^*_i‖^2`. -/
def gsNormSq {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) : Rat :=
  (gsVec b i).normSq

/-- Gram–Schmidt coefficient `μ_{i, j}` of row `i` along `b^*_j`. -/
def gsMu {n : Nat} (b : Hex.Matrix Int n n) (i j : Fin n) : Rat :=
  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j

/-- Totalized `gsMu` indexed by `i : Nat` (`0` out of range) for clean `Finset.range`/`Finset.Ico` sums. -/
def gsMuNat {n : Nat} (b : Hex.Matrix Int n n) (i : Nat) (j : Fin n) : Rat :=
  if hi : i < n then gsMu b ⟨i, hi⟩ j else 0

theorem gsMuNat_eq {n : Nat} (b : Hex.Matrix Int n n) {i : Nat} (hi : i < n) (j : Fin n) :
    gsMuNat b i j = gsMu b ⟨i, hi⟩ j := dif_pos hi

theorem gsMuNat_diag {n : Nat} (b : Hex.Matrix Int n n) (j : Fin n) :
    gsMuNat b j.1 j = 1 := by
  rw [gsMuNat_eq b j.isLt j, gsMu, Hex.GramSchmidt.Int.coeffs_diag b j.1 j.isLt]

theorem gsMuNat_upper {n : Nat} (b : Hex.Matrix Int n n) {i : Nat} (hi : i < n) (j : Fin n) (hlt : i < j.1) :
    gsMuNat b i j = 0 := by
  rw [gsMuNat_eq b hi j, gsMu, Hex.GramSchmidt.Int.coeffs_upper b i j.1 hi j.isLt hlt]

/-- Rational dot product of `u, v : Vector Rat n` as a `Finset.sum`. -/
theorem rat_dotProduct_eq_sum {n : Nat} (u v : Vector Rat n) :
    u.dotProduct v = ∑ c : Fin n, u[c] * v[c] := by
  have hfold : ∀ {m : Nat} (f : Fin m → Rat),
      Fin.foldl m (fun total i => total + f i) 0 = ∑ i, f i := by
    intro m f
    have h := List.sum_ofFn (f := f)
    rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
    simpa only [Fin.foldl_eq_finRange_foldl] using h
  simpa only [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
    hfold (fun i : Fin n => u[i] * v[i])

theorem rat_normSq_eq_sum {n : Nat} (v : Vector Rat n) :
    v.normSq = ∑ c : Fin n, v[c] ^ 2 := by
  simp only [Vector.normSq, rat_dotProduct_eq_sum, pow_two]

theorem rat_normSq_nonneg {n : Nat} (v : Vector Rat n) : 0 ≤ v.normSq := by
  rw [rat_normSq_eq_sum]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem castVec_normSq {n : Nat} (v : Vector Int n) :
    (castVec v).normSq = (v.normSq : Rat) := by
  rw [rat_normSq_eq_sum]
  have hv : v.normSq = ∑ c : Fin n, v[c] ^ 2 := by
    have hfold : ∀ (f : Fin n → Int), Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
      intro f; have h := List.sum_ofFn (f := f)
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    simpa only [Vector.normSq, Vector.dotProduct, Fin.foldl_eq_finRange_foldl, pow_two] using
      hfold (fun i : Fin n => v[i] * v[i])
  rw [hv, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ((Vector.map (fun x : Int => (x : Rat)) v)[c.1]) ^ 2 = ((v[c.1] ^ 2 : Int) : Rat)
  rw [Vector.getElem_map]; push_cast; rfl

theorem castRow_normSq {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) :
    (castRow b i).normSq = (rowNorm b i : Rat) := by
  rw [castRow, castVec_normSq, rowNorm_eq]

theorem gramDet_pos_nat {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (k : Nat) (hk : k ≤ n) :
    0 < Hex.GramSchmidt.Int.gramDet b k hk := by
  cases k with
  | zero => rw [Hex.GramSchmidt.Int.gramDet_zero]; omega
  | succ k' => exact Hex.GramSchmidt.Int.gramDet_pos b hind (k' + 1) hk (Nat.succ_pos _)

theorem gsNormSq_eq_det_div {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (i : Fin n) :
    gsNormSq b i =
      (Hex.GramSchmidt.Int.gramDet b (i.1 + 1) (by omega) : Rat) /
      (Hex.GramSchmidt.Int.gramDet b i.1 (by omega) : Rat) :=
  Hex.GramSchmidt.Int.basis_normSq b hind i.1 i.isLt

theorem gsNormSq_pos {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (i : Fin n) :
    0 < gsNormSq b i := by
  rw [gsNormSq_eq_det_div hind i]
  exact div_pos (by exact_mod_cast gramDet_pos_nat hind (i.1 + 1) (by omega))
    (by exact_mod_cast gramDet_pos_nat hind i.1 (by omega))

theorem gsVec_orthogonal {n : Nat} (b : Hex.Matrix Int n n) {i j : Fin n} (hij : i ≠ j) :
    (gsVec b i).dotProduct (gsVec b j) = 0 :=
  Hex.GramSchmidt.Int.basis_orthogonal b i.1 j.1 i.isLt j.isLt (fun h => hij (Fin.ext h))

/-- Exact rational Gram–Schmidt coordinate `⟨v, b^*_j⟩ / ‖b^*_j‖^2` of `v` along `b^*_j`. -/
def gsCoord {n : Nat} (b : Hex.Matrix Int n n) (v : Vector Rat n) (j : Fin n) : Rat :=
  v.dotProduct (gsVec b j) / gsNormSq b j

/-- Squared norm of the orthogonal projection of `v` onto `span(b_0..b_{k-1})^\perp`. -/
def gsProjNormSq {n : Nat} (b : Hex.Matrix Int n n) (k : Nat) (v : Vector Rat n) : Rat :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1), (gsCoord b v j) ^ 2 * gsNormSq b j

theorem gsCoord_add {n : Nat} (b : Hex.Matrix Int n n) (u v : Vector Rat n) (j : Fin n) :
    gsCoord b (u + v) j = gsCoord b u j + gsCoord b v j := by
  unfold gsCoord
  rw [rat_dotProduct_eq_sum, rat_dotProduct_eq_sum, rat_dotProduct_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  change (u + v)[c.1] * (gsVec b j)[c.1] = u[c.1] * (gsVec b j)[c.1] + v[c.1] * (gsVec b j)[c.1]
  rw [Vector.getElem_add]; ring

theorem gsCoord_sub {n : Nat} (b : Hex.Matrix Int n n) (u v : Vector Rat n) (j : Fin n) :
    gsCoord b (u - v) j = gsCoord b u j - gsCoord b v j := by
  unfold gsCoord
  rw [rat_dotProduct_eq_sum, rat_dotProduct_eq_sum, rat_dotProduct_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  change (u - v)[c.1] * (gsVec b j)[c.1] = u[c.1] * (gsVec b j)[c.1] - v[c.1] * (gsVec b j)[c.1]
  rw [Vector.getElem_sub]; ring

theorem gsCoord_smul {n : Nat} (b : Hex.Matrix Int n n) (a : Rat) (v : Vector Rat n) (j : Fin n) :
    gsCoord b (a • v) j = a * gsCoord b v j := by
  unfold gsCoord
  rw [rat_dotProduct_eq_sum, rat_dotProduct_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  change (a • v)[c.1] * (gsVec b j)[c.1] = a * (v[c.1] * (gsVec b j)[c.1])
  rw [Vector.getElem_smul]; change (a * v[c.1]) * _ = _; ring

theorem gsCoord_zero {n : Nat} (b : Hex.Matrix Int n n) (j : Fin n) :
    gsCoord b 0 j = 0 := by
  unfold gsCoord; rw [rat_dotProduct_eq_sum]
  have : ∑ c : Fin n, (0 : Vector Rat n)[c] * (gsVec b j)[c] = 0 :=
    Finset.sum_eq_zero fun c _ => by change (0 : Vector Rat n)[c.1] * _ = 0; rw [Vector.getElem_zero, zero_mul]
  rw [this, zero_div]

theorem gsCoord_gsVec {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (i j : Fin n) :
    gsCoord b (gsVec b i) j = if i = j then 1 else 0 := by
  unfold gsCoord
  by_cases h : i = j
  · subst h; rw [if_pos rfl]; exact div_self (ne_of_gt (gsNormSq_pos hind i))
  · rw [if_neg h, gsVec_orthogonal b h, zero_div]

private theorem foldl_vec_add_getElem {n : Nat} (m : Nat) (f : Fin m → Vector Rat n) (col : Fin n) :
    (Fin.foldl m (fun acc j => acc + f j) (0 : Vector Rat n))[col] = ∑ j : Fin m, (f j)[col] := by
  induction m with
  | zero =>
    simp only [Fin.foldl_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact Vector.getElem_zero col.1 col.isLt
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    have hadd : ∀ (x y : Vector Rat n), (x + y)[col] = x[col] + y[col] := fun x y => by
      change (x + y)[col.1] = x[col.1] + y[col.1]; rw [Vector.getElem_add]
    rw [hadd, ih (fun j => f j.castSucc)]

/-- Entrywise expansion of row `i` in `b`'s Gram–Schmidt basis: `b_i = ∑_{j} μ_{i, j} • b^*_j`. -/
theorem castRow_eq_sum_gsVec {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) (col : Fin n) :
    (castRow b i)[col] = ∑ j : Fin n, gsMu b i j * (gsVec b j)[col] := by
  have hdecomp := congrArg (fun v : Vector Rat n => v[col])
    (Hex.GramSchmidt.Int.basis_decomposition b i.1 i.isLt)
  have hpref : (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b)
      (Hex.GramSchmidt.Int.basis b) i.1 i.isLt)[col] =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), gsMu b i j * (gsVec b j)[col] := by
    rw [Hex.GramSchmidt.prefixCombination]
    have hfold := foldl_vec_add_getElem i.1 (fun j : Fin i.1 =>
      gsMu b i ⟨j.1, by omega⟩ • gsVec b ⟨j.1, by omega⟩) col
    have hsmul : ∀ (a : Rat) (x : Vector Rat n), (a • x)[col] = a * x[col] := fun a x => by
      change (a • x)[col.1] = a * x[col.1]; rw [Vector.getElem_smul]; rfl
    exact hfold.trans (by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => hsmul _ _))
  have hsub : (∑ j : Fin n, gsMu b i j * (gsVec b j)[col]) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), gsMu b i j * (gsVec b j)[col] := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b i.1 j.1 i.isLt j.isLt hj, zero_mul]
  have hsplit : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hsub, hsplit, Finset.sum_insert (by simp), gsMu, Hex.GramSchmidt.Int.coeffs_diag b i.1 i.isLt, one_mul, ← hpref]
  have hadd : ∀ (x y : Vector Rat n), (x + y)[col] = x[col] + y[col] := fun x y => by
    change (x + y)[col.1] = x[col.1] + y[col.1]; rw [Vector.getElem_add]
  rw [← hadd]; exact hdecomp

/-- Exact Gram–Schmidt coordinate of row `i` of `b` is `μ_{i, j}`! -/
theorem gsCoord_castRow {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (i j : Fin n) :
    gsCoord b (castRow b i) j = gsMu b i j := by
  unfold gsCoord
  rw [rat_dotProduct_eq_sum]
  have hdot : (∑ c : Fin n, (castRow b i)[c] * (gsVec b j)[c]) =
      gsMu b i j * gsNormSq b j := by
    calc (∑ c : Fin n, (castRow b i)[c] * (gsVec b j)[c])
        = ∑ c : Fin n, (∑ r : Fin n, gsMu b i r * (gsVec b r)[c]) * (gsVec b j)[c] :=
            Finset.sum_congr rfl fun c _ => by rw [castRow_eq_sum_gsVec b i c]
      _ = ∑ c : Fin n, ∑ r : Fin n, gsMu b i r * ((gsVec b r)[c] * (gsVec b j)[c]) :=
            Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin n, gsMu b i r * (gsVec b r).dotProduct (gsVec b j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
      _ = gsMu b i j * (gsVec b j).dotProduct (gsVec b j) :=
            Finset.sum_eq_single j (fun r _ hrj => by rw [gsVec_orthogonal b hrj, mul_zero]) (fun h => absurd (Finset.mem_univ j) h)
      _ = gsMu b i j * gsNormSq b j := rfl
  rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind j))]

/-- Any linear combination of rows of `b` has exact Parseval norm identity `v.normSq = gsProjNormSq b 0 v`. -/
theorem normSq_eq_gsProjNormSq_zero {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (w : Fin n → Rat) (v : Vector Rat n) (hv : ∀ c : Fin n, v[c] = ∑ i : Fin n, w i * (castRow b i)[c]) :
    v.normSq = gsProjNormSq b 0 v := by
  let coeff : Fin n → Rat := fun j => ∑ i : Fin n, w i * gsMu b i j
  have hv_gs : ∀ c : Fin n, v[c] = ∑ j : Fin n, coeff j * (gsVec b j)[c] := fun c => by
    rw [hv c]
    calc (∑ i : Fin n, w i * (castRow b i)[c])
        = ∑ i : Fin n, w i * ∑ j : Fin n, gsMu b i j * (gsVec b j)[c] :=
            Finset.sum_congr rfl fun i _ => by rw [castRow_eq_sum_gsVec b i c]
      _ = ∑ i : Fin n, ∑ j : Fin n, (w i * gsMu b i j) * (gsVec b j)[c] :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, (∑ i : Fin n, w i * gsMu b i j) * (gsVec b j)[c] := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hcoord : ∀ j : Fin n, gsCoord b v j = coeff j := fun j => by
    unfold gsCoord; rw [rat_dotProduct_eq_sum]
    have hdot : (∑ c : Fin n, v[c] * (gsVec b j)[c]) = coeff j * gsNormSq b j := by
      calc (∑ c : Fin n, v[c] * (gsVec b j)[c])
          = ∑ c : Fin n, ∑ r : Fin n, coeff r * ((gsVec b r)[c] * (gsVec b j)[c]) :=
              Finset.sum_congr rfl fun c _ => by rw [hv_gs c, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin n, coeff r * (gsVec b r).dotProduct (gsVec b j) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = coeff j * gsNormSq b j :=
              Finset.sum_eq_single j (fun r _ hrj => by rw [gsVec_orthogonal b hrj, mul_zero]) (fun h => absurd (Finset.mem_univ j) h)
    rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind j))]
  rw [Vector.normSq, rat_dotProduct_eq_sum]
  calc (∑ c : Fin n, v[c] * v[c])
      = ∑ c : Fin n, ∑ j : Fin n, coeff j * ((gsVec b j)[c] * v[c]) :=
          Finset.sum_congr rfl fun c _ => by rw [hv_gs c, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, coeff j * (∑ c : Fin n, v[c] * (gsVec b j)[c]) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ j : Fin n, (gsCoord b v j) ^ 2 * gsNormSq b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hd : ∑ c : Fin n, v[c] * (gsVec b j)[c] = gsCoord b v j * gsNormSq b j := by
            rw [← rat_dotProduct_eq_sum]; unfold gsCoord; exact (div_mul_cancel₀ _ (ne_of_gt (gsNormSq_pos hind j))).symm
          rw [hd, hcoord j]; ring
    _ = gsProjNormSq b 0 v := by
          unfold gsProjNormSq; congr 1; ext j; simp

theorem gsProjNormSq_nonneg {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (k : Nat) (v : Vector Rat n) :
    0 ≤ gsProjNormSq b k v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (gsNormSq_pos hind j).le

theorem gsProjNormSq_anti {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) {k1 k2 : Nat}
    (hk : k1 ≤ k2) (v : Vector Rat n) :
    gsProjNormSq b k2 v ≤ gsProjNormSq b k1 v := by
  unfold gsProjNormSq
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => mul_nonneg (sq_nonneg _) (gsNormSq_pos hind j).le)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

theorem gsCoord_sq_mul_le_gsProjNormSq {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (k : Nat) (v : Vector Rat n) (j : Fin n) (hj : k ≤ j.1) :
    (gsCoord b v j) ^ 2 * gsNormSq b j ≤ gsProjNormSq b k v := by
  unfold gsProjNormSq
  exact Finset.single_le_sum (fun r _ => mul_nonneg (sq_nonneg _) (gsNormSq_pos hind r).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Matching `gsProjNormSq b pos v` with `Bkz.projectedNormSq b pos (pos + s) z`! -/
theorem gsProjNormSq_eq_projectedNormSq {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (pos s : Nat) (hs1 : 1 ≤ s) (hstop : pos + s ≤ n) (z : Fin s → Int)
    (v : Vector Rat n) (hv : ∀ c : Fin n, v[c] = ∑ u : Fin s, (z u : Rat) * (castRow b ⟨pos + u.1, by omega⟩)[c]) :
    gsProjNormSq b pos v = projectedNormSq b pos (pos + s) (fun u => z ⟨u.1, by have := u.isLt; omega⟩) := by
  have hcv : ∀ j : Fin n, gsCoord b v j = ∑ u : Fin s, (z u : Rat) * gsMu b ⟨pos + u.1, by omega⟩ j := fun j => by
    unfold gsCoord; rw [rat_dotProduct_eq_sum]
    have hdot : (∑ c : Fin n, v[c] * (gsVec b j)[c]) =
        (∑ u : Fin s, (z u : Rat) * gsMu b ⟨pos + u.1, by omega⟩ j) * gsNormSq b j := by
      calc (∑ c : Fin n, v[c] * (gsVec b j)[c])
          = ∑ c : Fin n, ∑ u : Fin s, (z u : Rat) * ((castRow b ⟨pos + u.1, by omega⟩)[c] * (gsVec b j)[c]) :=
              Finset.sum_congr rfl fun c _ => by rw [hv c, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : Fin s, (z u : Rat) * (castRow b ⟨pos + u.1, by omega⟩).dotProduct (gsVec b j) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = ∑ u : Fin s, (z u : Rat) * (gsMu b ⟨pos + u.1, by omega⟩ j * gsNormSq b j) :=
              Finset.sum_congr rfl fun u _ => by
                have hc := gsCoord_castRow hind ⟨pos + u.1, by omega⟩ j
                unfold gsCoord at hc
                rw [← (div_eq_iff (ne_of_gt (gsNormSq_pos hind j))).mp hc]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind j))]
  unfold gsProjNormSq projectedNormSq
  rw [dite_eq_left ⟨by omega, hstop⟩]
  have hsub : Finset.univ.filter (fun j : Fin n => pos ≤ j.1 ∧ j.1 < pos + s) ⊆
      Finset.univ.filter (fun j : Fin n => pos ≤ j.1) := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun j hj => ⟨j.1 - pos, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b' hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv' := congrArg Fin.val hab; dsimp at hv'; exact Fin.ext (by omega))
      (fun u _ => ⟨⟨pos + u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun j hj => ?_)
    have hj' := (Finset.mem_filter.mp hj).2
    have hjeq : (⟨pos + (j.1 - pos), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    rw [hcv j, hjeq]; congr 2
    refine Finset.sum_bij (fun u _ => ⟨u.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun u _ => ⟨⟨u.1, by have := u.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun u _ => rfl)
  · intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hge : pos + s ≤ j.1 := by omega
    have hz0 : gsCoord b v j = 0 := by
      rw [hcv j]; refine Finset.sum_eq_zero fun u _ => ?_
      rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b (pos + u.1) j.1 (by omega) j.isLt (by omega), mul_zero]
    rw [hz0, zero_pow (by decide), zero_mul]

/-- Exact `gramDet` identity when `b'` matches `b` on rows `0..k-1`:
`(gramDet b' (k + 1) : Rat) = (gramDet b k : Rat) * gsProjNormSq b k (castRow b' ⟨k, hk⟩)`. -/
theorem gramDet_succ_eq_proj {n : Nat} {b b' : Hex.Matrix Int n n}
    (hind : b.independent) (hind' : b'.independent) (k : Nat) (hk : k < n)
    (hpref : ∀ i : Fin n, i.1 < k → b'.row i = b.row i)
    (hdetK : Hex.GramSchmidt.Int.gramDet b' k (by omega) = Hex.GramSchmidt.Int.gramDet b k (by omega))
    (hrow_span : ∃ w : Fin n → Rat, ∀ c : Fin n, (castRow b' ⟨k, hk⟩)[c] = ∑ i : Fin n, w i * (castRow b i)[c]) :
    (Hex.GramSchmidt.Int.gramDet b' (k + 1) (by omega) : Rat) =
      (Hex.GramSchmidt.Int.gramDet b k (by omega) : Rat) * gsProjNormSq b k (castRow b' ⟨k, hk⟩) := by
  obtain ⟨w, hw⟩ := hrow_span
  -- First show `gsVec b' ⟨k, hk⟩` has the same normSq as `gsProjNormSq b k (castRow b' ⟨k, hk⟩)`!
  -- Write `castRow b' k = u_pref + u_tail` in `b`'s GS basis (`j < k` vs `j ≥ k`).
  -- And `castRow b' k = gsVec b' k + prefixComb b' k`.
  -- Since `b'` and `b` agree on `0..k-1`, `prefixSpan(gsVec b', k-1) = prefixSpan(gsVec b, k-1)`!
  -- Hence `u_tail - gsVec b' k ∈ prefixSpan(gsVec b, k-1)` is orthogonal to BOTH `u_tail` and `gsVec b' k`,
  -- so `u_tail.normSq = (gsVec b' k).normSq`!
  let v := castRow b' ⟨k, hk⟩
  let uTail : Vector Rat n := Vector.ofFn fun c =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1), gsCoord b v j * (gsVec b j)[c]
  let uPref : Vector Rat n := Vector.ofFn fun c =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), gsCoord b v j * (gsVec b j)[c]
  have hv_split : ∀ c : Fin n, v[c] = uPref[c] + uTail[c] := fun c => by
    -- Expand v in b's GS basis
    let coeff : Fin n → Rat := fun j => ∑ i : Fin n, w i * gsMu b i j
    have hv_gs : ∀ col : Fin n, v[col] = ∑ j : Fin n, coeff j * (gsVec b j)[col] := fun col => by
      rw [hw col]
      calc (∑ i : Fin n, w i * (castRow b i)[col])
          = ∑ i : Fin n, ∑ j : Fin n, (w i * gsMu b i j) * (gsVec b j)[col] :=
              Finset.sum_congr rfl fun i _ => by rw [castRow_eq_sum_gsVec b i col, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, coeff j * (gsVec b j)[col] := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have hcoord : ∀ j : Fin n, gsCoord b v j = coeff j := fun j => by
      unfold gsCoord; rw [rat_dotProduct_eq_sum]
      have hdot : (∑ col : Fin n, v[col] * (gsVec b j)[col]) = coeff j * gsNormSq b j := by
        calc (∑ col : Fin n, v[col] * (gsVec b j)[col])
            = ∑ col : Fin n, ∑ r : Fin n, coeff r * ((gsVec b r)[col] * (gsVec b j)[col]) :=
                Finset.sum_congr rfl fun col _ => by rw [hv_gs col, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ r : Fin n, coeff r * (gsVec b r).dotProduct (gsVec b j) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
          _ = coeff j * gsNormSq b j :=
                Finset.sum_eq_single j (fun r _ hrj => by rw [gsVec_orthogonal b hrj, mul_zero]) (fun h => absurd (Finset.mem_univ j) h)
      rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind j))]
    rw [hv_gs c]
    have hfilt : (∑ j : Fin n, coeff j * (gsVec b j)[c]) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), coeff j * (gsVec b j)[c]) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1), coeff j * (gsVec b j)[c]) := by
      have := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k)
        (fun j => coeff j * (gsVec b j)[c])).symm
      rw [this]; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp
    rw [hfilt]; simp only [uPref, uTail]
    change _ = (Vector.ofFn _)[c.1] + (Vector.ofFn _)[c.1]
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by rw [hcoord j]
  -- Compute uTail.normSq = gsProjNormSq b k v
  have huTail_norm : uTail.normSq = gsProjNormSq b k v := by
    rw [Vector.normSq, rat_dotProduct_eq_sum]
    calc (∑ c : Fin n, uTail[c] * uTail[c])
        = ∑ c : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1),
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => k ≤ r.1),
              gsCoord b v j * gsCoord b v r * ((gsVec b j)[c] * (gsVec b r)[c]) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [uTail]; change (Vector.ofFn _)[c.1] * (Vector.ofFn _)[c.1] = _
            rw [Vector.getElem_ofFn, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1),
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => k ≤ r.1),
              gsCoord b v j * gsCoord b v r * (gsVec b j).dotProduct (gsVec b r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1), (gsCoord b v j) ^ 2 * gsNormSq b j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_eq_single j (fun r _ hrj => by rw [gsVec_orthogonal b (Ne.symm hrj), mul_zero])
              (fun h => absurd hj h)]
            change _ * gsNormSq b j = _; ring
      _ = gsProjNormSq b k v := rfl
  -- Show `(gsVec b' ⟨k, hk⟩).normSq = uTail.normSq`
  have hnorm_eq : (gsVec b' ⟨k, hk⟩).normSq = uTail.normSq := by
    let u2 := gsVec b' ⟨k, hk⟩
    have hdecomp' := Hex.GramSchmidt.Int.basis_decomposition b' k hk
    -- Show `uTail` is orthogonal to `b_0..b_{k-1}` (and hence to `b'_0..b'_{k-1}` and `gsVec b' 0..k-1`)!
    -- Specifically, `uTail - u2 = prefixComb b' k - uPref`, which is a linear comb of `gsVec b 0..k-1`
    -- AND of `gsVec b' 0..k-1` (since `prefixSpan` of `0..k-1` is identical for `b` and `b'`)!
    by_cases hk0 : k = 0
    · subst hk0
      have hup0 : ∀ c : Fin n, uPref[c] = 0 := fun c => by
        simp only [uPref]; change (Vector.ofFn _)[c.1] = 0; rw [Vector.getElem_ofFn]
        refine Finset.sum_eq_zero fun j hj => ?_; simp at hj
      have hu_eq : u2 = uTail := by
        apply Vector.ext; intro c hc
        have h1 := congrArg (fun x : Vector Rat n => x[c]) hdecomp'
        have hpc0 : (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
            (Hex.GramSchmidt.Int.basis b') 0 hk)[c] = 0 := Vector.getElem_zero c hc
        have h2 := hv_split ⟨c, hc⟩
        rw [Vector.getElem_add, hpc0, add_zero] at h1
        change (castRow b' ⟨0, hk⟩)[c] = u2[c] at h1
        have h3 := hup0 ⟨c, hc⟩; change uPref[c] = 0 at h3
        change (castRow b' ⟨0, hk⟩)[c] = uPref[c] + uTail[c] at h2
        linarith
      change u2.normSq = uTail.normSq; rw [hu_eq]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let p := k - 1
      have hp : p < n := by omega
      have hcastEq : Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b') p hp =
          Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b) p hp := by
        apply Hex.Matrix.ext_getElem; intro r col
        have hr := hpref ⟨r.1, by omega⟩ (by dsimp; omega)
        have hrc : (b'.row ⟨r.1, by omega⟩)[col.1] = (b.row ⟨r.1, by omega⟩)[col.1] :=
          congrArg (fun v : Vector Int n => v[col.1]) hr
        change ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b') p hp).row r)[col.1] =
          ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b) p hp).row r)[col.1]
        simp only [Hex.GramSchmidt.prefixRows, Hex.GramSchmidt.castIntMatrix, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
        change ((Vector.ofFn fun j : Fin (p + 1) =>
          (Vector.map (fun row => Vector.map (fun x : Int => (x : Rat)) row) b'.rows)[j.1])[r.1])[col.1] =
          ((Vector.ofFn fun j : Fin (p + 1) =>
            (Vector.map (fun row => Vector.map (fun x : Int => (x : Rat)) row) b.rows)[j.1])[r.1])[col.1]
        rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_map, Vector.getElem_map,
          Vector.getElem_map, Vector.getElem_map]
        change (b'.rows[r.1][col.1] : Rat) = (b.rows[r.1][col.1] : Rat)
        simp only [Hex.Matrix.rows, Hex.Vector.ofFn'_eq_ofFn, Vector.getElem_ofFn]
        exact congrArg (fun x : Int => (x : Rat)) hrc
      have hspanEq : ∀ x : Vector Rat n,
          Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b') p hp x ↔
            Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) p hp x := fun x => by
        rw [Hex.GramSchmidt.Int.basis_span b' p hp x, Hex.GramSchmidt.Int.basis_span b p hp x]
        simp only [Hex.GramSchmidt.prefixSpan, hcastEq]
      have hvm : ∀ (w : Vector Rat (p + 1)) (M : Hex.Matrix Rat (p + 1) n) (col : Nat) (hcol : col < n),
          (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin (p + 1), w[i] * (M.row i)[col] := fun w M col hcol => by
        change (w * M)[(⟨col, hcol⟩ : Fin n)] = _
        rw [Hex.Matrix.getElem_vecMul, rat_dotProduct_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Hex.Matrix.getElem_col, ← Hex.Matrix.getElem_row, mul_comm]; rfl
      -- `uPref ∈ prefixSpan (basis b) p`
      have hup_span : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) p hp uPref := by
        refine ⟨Vector.ofFn fun i => gsCoord b v ⟨i.1, by omega⟩, ?_⟩
        apply Vector.ext; intro col hcol
        change (Hex.Matrix.vecMul _ _)[col] = uPref[col]
        rw [hvm _ _ col hcol]; simp only [uPref]; change _ = (Vector.ofFn _)[col]; rw [Vector.getElem_ofFn]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) p hp).row i =
            gsVec b ⟨i.1, by omega⟩ := by
          simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
          change (Vector.ofFn _)[i.1] = _; rw [Vector.getElem_ofFn]; rfl
        rw [hrow]
        change (Vector.ofFn _)[i.1] * _ = _; rw [Vector.getElem_ofFn]; rfl
      -- `prefixComb b' k ∈ prefixSpan (basis b') p`
      have hpc_span : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b') p hp
          (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b')
            (Hex.GramSchmidt.Int.basis b') k hk) := by
        refine ⟨Vector.ofFn fun i => gsMu b' ⟨k, hk⟩ ⟨i.1, by omega⟩, ?_⟩
        apply Vector.ext; intro col hcol
        change (Hex.Matrix.vecMul _ _)[col] = _
        rw [hvm _ _ col hcol, Hex.GramSchmidt.prefixCombination]
        have hfold := foldl_vec_add_getElem k (fun j : Fin k =>
          gsMu b' ⟨k, hk⟩ ⟨j.1, by omega⟩ • gsVec b' ⟨j.1, by omega⟩) ⟨col, hcol⟩
        have hsmul : ∀ (a : Rat) (x : Vector Rat n), (a • x)[(⟨col, hcol⟩ : Fin n)] = a * x[col] := fun a x => by
          change (a • x)[col] = a * x[col]; rw [Vector.getElem_smul]; rfl
        change _ = (Fin.foldl k (fun acc (j : Fin k) => acc + gsMu b' ⟨k, hk⟩ ⟨j.1, by omega⟩ • gsVec b' ⟨j.1, by omega⟩) (0 : Vector Rat n))[(⟨col, hcol⟩ : Fin n)]
        rw [hfold]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b'' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
        have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b') p hp).row i =
            gsVec b' ⟨i.1, by omega⟩ := by
          simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
          change (Vector.ofFn _)[i.1] = _; rw [Vector.getElem_ofFn]; rfl
        rw [hrow, hsmul]
        change (Vector.ofFn _)[i.1] * _ = _; rw [Vector.getElem_ofFn]
      -- Therefore `uTail - u2 = prefixComb b' k - uPref ∈ prefixSpan(basis b, p)`!
      have hdiff_span_b : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b) p hp (uTail - u2) := by
        obtain ⟨c1, hc1⟩ := (hspanEq _).mp hpc_span
        obtain ⟨c2, hc2⟩ := hup_span
        refine ⟨c1 - c2, ?_⟩
        apply Vector.ext; intro col hcol
        have h1 := congrArg (fun x : Vector Rat n => x[col]) hc1
        have h2 := congrArg (fun x : Vector Rat n => x[col]) hc2
        have h3 := congrArg (fun x : Vector Rat n => x[col]) hdecomp'
        have h4 := hv_split ⟨col, hcol⟩
        change (Hex.Matrix.vecMul (c1 - c2) _)[col] = (uTail - u2)[col]
        rw [hvm _ _ col hcol, Vector.getElem_sub]
        have hsub_vm : ∑ i : Fin (p + 1), (c1 - c2)[i] *
              ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) p hp).row i)[col] =
            (Hex.Matrix.vecMul c1 (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) p hp))[col] -
            (Hex.Matrix.vecMul c2 (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b) p hp))[col] := by
          rw [hvm _ _ col hcol, hvm _ _ col hcol, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            change (c1 - c2)[i.1] * _ = c1[i.1] * _ - c2[i.1] * _
            rw [Vector.getElem_sub]; ring
        rw [hsub_vm, h1, h2]
        change (castRow b' ⟨k, hk⟩)[col] = (u2 + Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b') (Hex.GramSchmidt.Int.basis b') k hk)[col] at h3
        rw [Vector.getElem_add] at h3
        change (castRow b' ⟨k, hk⟩)[col] = uPref[col] + uTail[col] at h4
        linarith
      have hdiff_span_b' := (hspanEq _).mpr hdiff_span_b
      have hdot_span : ∀ (M : Hex.Matrix Int n n) (x y : Vector Rat n),
          Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis M) p hp x →
          (∀ i : Fin (p + 1), (gsVec M ⟨i.1, by omega⟩).dotProduct y = 0) →
          x.dotProduct y = 0 := fun M x y ⟨cw, hcw⟩ horth => by
        rw [← hcw, rat_dotProduct_eq_sum]
        have hvm' : ∀ col : Fin n, (Hex.Matrix.vecMul cw (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) p hp))[col] =
            ∑ i : Fin (p + 1), cw[i] * (gsVec M ⟨i.1, by omega⟩)[col] := fun col => by
          change (Hex.Matrix.vecMul cw _)[col.1] = _
          rw [hvm _ _ col.1 col.isLt]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) p hp).row i =
              gsVec M ⟨i.1, by omega⟩ := by
            simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
            change (Vector.ofFn _)[i.1] = _; rw [Vector.getElem_ofFn]; rfl
          rw [hrow]; rfl
        calc (∑ col : Fin n, (Hex.Matrix.vecMul cw _)[col] * y[col])
            = ∑ col : Fin n, ∑ i : Fin (p + 1), cw[i] * ((gsVec M ⟨i.1, by omega⟩)[col] * y[col]) :=
                Finset.sum_congr rfl fun col _ => by rw [hvm' col, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin (p + 1), cw[i] * (gsVec M ⟨i.1, by omega⟩).dotProduct y := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
          _ = 0 := Finset.sum_eq_zero fun i _ => by rw [horth i, mul_zero]
      have ho1 : (uTail - u2).dotProduct uTail = 0 := hdot_span b _ _ hdiff_span_b fun i => by
        rw [rat_dotProduct_eq_sum]
        calc (∑ col : Fin n, (gsVec b ⟨i.1, by omega⟩)[col] * uTail[col])
            = ∑ col : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1),
                gsCoord b v j * ((gsVec b ⟨i.1, by omega⟩)[col] * (gsVec b j)[col]) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              simp only [uTail]; change _ * (Vector.ofFn _)[col.1] = _
              rw [Vector.getElem_ofFn, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1),
                gsCoord b v j * (gsVec b ⟨i.1, by omega⟩).dotProduct (gsVec b j) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
          _ = 0 := Finset.sum_eq_zero fun j hj => by
              have hj' := (Finset.mem_filter.mp hj).2
              rw [gsVec_orthogonal b (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
      have ho2 : (uTail - u2).dotProduct u2 = 0 := hdot_span b' _ _ hdiff_span_b' fun i =>
        gsVec_orthogonal b' (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have he1 : (uTail - u2).dotProduct uTail = uTail.normSq - u2.dotProduct uTail := by
        simp only [Vector.normSq, rat_dotProduct_eq_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          change (uTail - u2)[c.1] * uTail[c.1] = uTail[c.1] * uTail[c.1] - u2[c.1] * uTail[c.1]
          rw [Vector.getElem_sub]; ring
      have he2 : (uTail - u2).dotProduct u2 = uTail.dotProduct u2 - u2.normSq := by
        simp only [Vector.normSq, rat_dotProduct_eq_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          change (uTail - u2)[c.1] * u2[c.1] = uTail[c.1] * u2[c.1] - u2[c.1] * u2[c.1]
          rw [Vector.getElem_sub]; ring
      have hcomm : uTail.dotProduct u2 = u2.dotProduct uTail := by
        simp only [rat_dotProduct_eq_sum]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      linarith
  have hratio := gsNormSq_eq_det_div hind' ⟨k, hk⟩
  rw [hdetK] at hratio
  have hdk_pos : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b k (by omega) : Rat) := by
    exact_mod_cast gramDet_pos_nat hind k (by omega)
  have hgn : gsNormSq b' ⟨k, hk⟩ = gsProjNormSq b k v := hnorm_eq.trans huTail_norm
  rw [hgn] at hratio
  exact ((div_eq_iff (ne_of_gt hdk_pos)).mp hratio.symm).trans (mul_comm _ _)

/-! ## Section 2: Unimodular Matrix Action (`matApply`), `lincomb2`, and `rowSub` -/

/-- Apply an integer row-operation matrix `U` on the left to `b`. -/
def matApply {n : Nat} (U : Matrix (Fin n) (Fin n) Int) (b : Hex.Matrix Int n n) : Hex.Matrix Int n n :=
  HexMatrixTheory.matrixEquiv.symm (U * HexMatrixTheory.matrixEquiv b)

theorem matApply_entry {n : Nat} (U : Matrix (Fin n) (Fin n) Int) (b : Hex.Matrix Int n n) (i j : Fin n) :
    ((matApply U b).row i)[j] = ∑ r : Fin n, U i r * (b.row r)[j] := by
  rw [Hex.Matrix.getElem_row, ← HexMatrixTheory.matrixEquiv_apply, matApply, Equiv.apply_symm_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => by rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row]

theorem matApply_memLattice_iff {n : Nat} {U : Matrix (Fin n) (Fin n) Int}
    (hdet : U.det = 1 ∨ U.det = -1) (b : Hex.Matrix Int n n) (v : Vector Int n) :
    Hex.Matrix.memLattice (matApply U b) v ↔ Hex.Matrix.memLattice b v := by
  let Uinv : Matrix (Fin n) (Fin n) Int := U.det • U.adjugate
  have hmul1 : Uinv * U = 1 := by
    dsimp only [Uinv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases hdet with h | h <;> simp [h]
  have hmul2 : U * Uinv = 1 := by
    dsimp only [Uinv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hdet with h | h <;> simp [h]
  have hmem_mul : ∀ (M : Matrix (Fin n) (Fin n) Int) (X : Hex.Matrix Int n n),
      Hex.Matrix.memLattice (matApply M X) v → Hex.Matrix.memLattice X v := by
    intro M X ⟨cv, hc⟩
    refine ⟨Vector.ofFn fun r => ∑ i : Fin n, cv[i] * M i r, ?_⟩
    apply Vector.ext; intro col hcol
    have he := congrArg (fun x : Vector Int n => x[col]) hc
    change (cv * matApply M X)[(⟨col, hcol⟩ : Fin n)] = v[col] at he
    change ((Vector.ofFn fun r => ∑ i : Fin n, cv[i] * M i r) * X)[(⟨col, hcol⟩ : Fin n)] = v[col]
    rw [← he, Hex.Matrix.getElem_vecMul, Hex.Matrix.getElem_vecMul,
      HexMatrixTheory.dotProduct_eq, HexMatrixTheory.dotProduct_eq]
    unfold dotProduct
    simp only [HexMatrixTheory.vectorEquiv_apply]
    have hL : (∑ r : Fin n, (X.col ⟨col, hcol⟩)[r] * (Vector.ofFn fun r => ∑ i : Fin n, cv[i] * M i r)[r]) =
        ∑ i : Fin n, cv[i] * ∑ r : Fin n, M i r * (X.row r)[(⟨col, hcol⟩ : Fin n)] := by
      calc (∑ r : Fin n, (X.col ⟨col, hcol⟩)[r] * (Vector.ofFn fun r => ∑ i : Fin n, cv[i] * M i r)[r])
          = ∑ r : Fin n, ∑ i : Fin n, cv[i] * (M i r * (X.row r)[(⟨col, hcol⟩ : Fin n)]) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              change _ * (Vector.ofFn _)[r.1] = _; rw [Vector.getElem_ofFn, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]; ring
        _ = ∑ i : Fin n, cv[i] * ∑ r : Fin n, M i r * (X.row r)[(⟨col, hcol⟩ : Fin n)] := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcr : ((matApply M X).col ⟨col, hcol⟩)[i] = ((matApply M X).row i)[(⟨col, hcol⟩ : Fin n)] := by
      rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]
    rw [hcr, matApply_entry, mul_comm]
  constructor
  · exact hmem_mul U b
  · intro h
    have hb_eq : matApply Uinv (matApply U b) = b := by
      unfold matApply; rw [Equiv.apply_symm_apply, ← Matrix.mul_assoc, hmul1, Matrix.one_mul, Equiv.symm_apply_apply]
    rw [← hb_eq] at h
    exact hmem_mul Uinv (matApply U b) h

theorem matApply_independent {n : Nat} {U : Matrix (Fin n) (Fin n) Int}
    (hdet : U.det = 1 ∨ U.det = -1) {b : Hex.Matrix Int n n} (hind : b.independent) :
    (matApply U b).independent := by
  apply HermiteSVP.LLLInputBasis.independent_of_det
  rw [matApply, Equiv.apply_symm_apply, Matrix.det_mul]
  have hb_det : (HexMatrixTheory.matrixEquiv b).det ≠ 0 := by
    intro h0
    have hsq := HermiteSVP.LLLInputBasis.gramDet_square b
    rw [h0, zero_pow (by decide)] at hsq
    have hpos := gramDet_pos_nat hind n le_rfl
    omega
  rcases hdet with h | h <;> rw [h] <;> simp [hb_det]

/-- If `U` is block-lower-triangular at `k` (`U i j = 0` for `i < k ≤ j`) and its top-left `k × k`
block has determinant `±1`, then `gramDet (matApply U b) k = gramDet b k`! -/
theorem matApply_gramDet_eq {n : Nat} {U : Matrix (Fin n) (Fin n) Int} {b : Hex.Matrix Int n n}
    (k : Nat) (hk : k ≤ n)
    (hblock : ∀ (i j : Fin n), i.1 < k → k ≤ j.1 → U i j = 0)
    (hdetk : (U.submatrix (Fin.castLE hk) (Fin.castLE hk)).det = 1 ∨
             (U.submatrix (Fin.castLE hk) (Fin.castLE hk)).det = -1) :
    Hex.GramSchmidt.Int.gramDet (matApply U b) k hk = Hex.GramSchmidt.Int.gramDet b k hk := by
  let B := HexMatrixTheory.matrixEquiv b
  let Usub : Matrix (Fin k) (Fin k) Int := U.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let Btop : Matrix (Fin k) (Fin n) Int := B.submatrix (Fin.castLE hk) id
  have hgram_eq : ∀ (X : Hex.Matrix Int n n),
      HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt X k hk) =
        ((HexMatrixTheory.matrixEquiv X).submatrix (Fin.castLE hk) id) *
        ((HexMatrixTheory.matrixEquiv X).submatrix (Fin.castLE hk) id).transpose := fun X => by
    rw [Hex.GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram,
      HexMatrixTheory.matrixEquiv_principalSubmatrix]
    ext i j
    rw [Matrix.submatrix_apply, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_gramMatrix,
      HexMatrixTheory.dotProduct_eq, Matrix.mul_apply]
    unfold dotProduct
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq,
      HexMatrixTheory.matrixEquiv_apply, HexMatrixTheory.matrixEquiv_apply,
      HexMatrixTheory.vectorEquiv_apply, HexMatrixTheory.vectorEquiv_apply,
      Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
  have htop : (HexMatrixTheory.matrixEquiv (matApply U b)).submatrix (Fin.castLE hk) id = Usub * Btop := by
    ext i c
    rw [Matrix.submatrix_apply, id_eq, matApply, Equiv.apply_symm_apply, Matrix.mul_apply, Matrix.mul_apply]
    symm
    have hsplit : ∑ r : Fin n, U (Fin.castLE hk i) r * B r c =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 < k), U (Fin.castLE hk i) r * B r c := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      rw [hblock (Fin.castLE hk i) r i.isLt hr, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun r _ => Fin.castLE hk r)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => rfl)
  have hdet_eq : (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt (matApply U b) k hk)).det =
      (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk)).det := by
    rw [hgram_eq (matApply U b), hgram_eq b, htop, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Btop, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rcases hdetk with h | h <;> rw [h] <;> ring
  unfold Hex.GramSchmidt.Int.gramDet
  rw [HexMatrixTheory.bareiss_eq_mathlib_det, HexMatrixTheory.bareiss_eq_mathlib_det, hdet_eq]

/-- `2×2` adjacent row transformation matrix on rows `(r1, r1 + 1)` with entries `(α, β; c, d)`. -/
def mat2x2 (n r1 : Nat) (hr : r1 + 1 < n) (α β c d : Int) : Matrix (Fin n) (Fin n) Int :=
  fun i j =>
    if i.1 = r1 ∧ j.1 = r1 then α
    else if i.1 = r1 ∧ j.1 = r1 + 1 then β
    else if i.1 = r1 + 1 ∧ j.1 = r1 then c
    else if i.1 = r1 + 1 ∧ j.1 = r1 + 1 then d
    else if i = j then 1 else 0

/-- Elementary row-subtraction matrix `row r -= q * row j` (`j < r`). -/
def matRowSub (n r j : Nat) (q : Int) : Matrix (Fin n) (Fin n) Int :=
  fun a b => if a.1 = r ∧ b.1 = j then -q else if a = b then 1 else 0

/-- Determinant of a unit lower-triangular `k × k` integer matrix is `1`. -/
theorem det_unit_lower_tri {k : Nat} (M : Matrix (Fin k) (Fin k) Int)
    (hlo : ∀ i j : Fin k, i.1 < j.1 → M i j = 0) (hdiag : ∀ i : Fin k, M i i = 1) :
    M.det = 1 := by
  have htri : M.BlockTriangular OrderDual.toDual := fun i j hij => hlo i j hij
  rw [Matrix.det_of_lowerTriangular M htri]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- Determinant of `mat2x2` (or its top-left `k × k` block for `r1 + 1 < k`) equals `α * d - β * c`! -/
theorem det_mat2x2_sub {n k r1 : Nat} (hr : r1 + 1 < k) (hk : k ≤ n) (α β c d : Int) :
    ((mat2x2 n r1 (by omega) α β c d).submatrix (Fin.castLE hk) (Fin.castLE hk)).det = α * d - β * c := by
  let M := (mat2x2 n r1 (by omega) α β c d).submatrix (Fin.castLE hk) (Fin.castLE hk)
  let r1f : Fin k := ⟨r1, by omega⟩
  let r2f : Fin k := ⟨r1 + 1, hr⟩
  have hne : r1f ≠ r2f := by intro h; have := congrArg Fin.val h; dsimp [r1f, r2f] at this; omega
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : Int) * (∏ i : Fin k, M (σ i) i) =
      if σ = 1 then α * d
      else if σ = Equiv.swap r1f r2f then -(β * c)
      else 0 := by
    intro σ
    by_cases h1 : σ = 1
    · subst h1
      rw [if_pos rfl, Equiv.Perm.sign_one]; simp only [Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
      have hprod : ∏ i : Fin k, M i i = M r1f r1f * M r2f r2f := by
        rw [← Finset.prod_subset (s₁ := {r1f, r2f}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair hne]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
          simp only [M, Matrix.submatrix_apply, mat2x2, Fin.val_castLE, r1f, r2f] at hi ⊢
          split_ifs <;> omega
      rw [hprod]
      have hm1 : M r1f r1f = α := by simp [M, mat2x2, r1f]
      have hm2 : M r2f r2f = d := by simp [M, mat2x2, r2f]
      rw [hm1, hm2]
    · by_cases h2 : σ = Equiv.swap r1f r2f
      · subst h2
        rw [if_neg h1, if_pos rfl, Equiv.Perm.sign_swap hne]
        have hprod : ∏ i : Fin k, M (Equiv.swap r1f r2f i) i = M r2f r1f * M r1f r2f := by
          rw [← Finset.prod_subset (s₁ := {r1f, r2f}) (Finset.subset_univ _)]
          · rw [Finset.prod_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
            have hne1 : i.1 ≠ r1 := fun h => hi.1 (Fin.ext h)
            have hne2 : i.1 ≠ r1 + 1 := fun h => hi.2 (Fin.ext h)
            simp only [M, Matrix.submatrix_apply, mat2x2, Fin.val_castLE]
            split_ifs <;> omega
        rw [hprod]
        have hm1 : M r2f r1f = c := by simp [M, mat2x2, r1f, r2f]
        have hm2 : M r1f r2f = β := by simp [M, mat2x2, r1f, r2f]
        rw [hm1, hm2]; simp [mul_comm]
      · rw [if_neg h1, if_neg h2]
        -- Since σ ∉ {1, swap r1f r2f}, there exists i with M (σ i) i = 0!
        have hex : ∃ i : Fin k, M (σ i) i = 0 := by
          by_contra hall; push_neg at hall
          have hfix : ∀ i : Fin k, i ≠ r1f → i ≠ r2f → σ i = i := fun i hi1 hi2 => by
            by_contra hne_s
            apply hall i
            have hn1 : i.1 ≠ r1 := fun h => hi1 (Fin.ext h)
            have hn2 : i.1 ≠ r1 + 1 := fun h => hi2 (Fin.ext h)
            simp only [M, Matrix.submatrix_apply, mat2x2, Fin.val_castLE]
            split_ifs with c1 c2 c3 c4 c5
            · omega
            · omega
            · omega
            · omega
            · exact absurd (Fin.ext (by simpa using congrArg Fin.val c5)) hne_s
            · rfl
          have hsr1 : σ r1f = r1f ∨ σ r1f = r2f := by
            by_contra hnot; push_neg at hnot
            apply hall r1f
            have h1' : (σ r1f).1 ≠ r1 := fun h => hnot.1 (Fin.ext h)
            have h2' : (σ r1f).1 ≠ r1 + 1 := fun h => hnot.2 (Fin.ext h)
            have hr1v : r1f.1 = r1 := rfl
            simp only [M, Matrix.submatrix_apply, mat2x2, Fin.val_castLE, hr1v]
            split_ifs with c1 c2 c3 c4 c5
            · omega
            · omega
            · omega
            · omega
            · exact absurd (Fin.ext (by simpa using congrArg Fin.val c5)) hnot.1
            · rfl
          rcases hsr1 with hsr | hsr
          · apply h1; ext i
            by_cases hi1 : i = r1f
            · rw [hi1, hsr]; rfl
            · by_cases hi2 : i = r2f
              · subst hi2
                have hsr2 : σ r2f = r2f := by
                  by_contra hnr2
                  have hne1 : σ r2f ≠ r1f := by rw [← hsr]; exact σ.injective.ne hne.symm
                  have hbad := hfix (σ r2f) hne1 hnr2
                  exact hnr2 (σ.injective hbad)
                exact congrArg Fin.val hsr2
              · exact congrArg Fin.val (hfix i hi1 hi2)
          · apply h2; ext i
            by_cases hi1 : i = r1f
            · rw [hi1, hsr, Equiv.swap_apply_left]
            · by_cases hi2 : i = r2f
              · subst hi2; rw [Equiv.swap_apply_right]
                have hsr2 : σ r2f = r1f := by
                  by_contra hnr1
                  have hne2 : σ r2f ≠ r2f := fun h => hne (σ.injective (hsr.trans h.symm))
                  have hbad := hfix (σ r2f) hnr1 hne2
                  exact hne2 (σ.injective hbad)
                exact congrArg Fin.val hsr2
              · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]; exact congrArg Fin.val (hfix i hi1 hi2)
        obtain ⟨i, hi⟩ := hex
        have hp0 : ∏ j : Fin k, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [hp0, mul_zero]
  change ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : Int) * ∏ i : Fin k, M (σ i) i = α * d - β * c
  simp_rw [hterm]
  have hsw_ne : Equiv.swap r1f r2f ≠ (1 : Equiv.Perm (Fin k)) := by
    intro h; have := Equiv.congr_fun h r1f; simp [hne.symm] at this
  have hrem : ∑ x ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
      (if x = Equiv.swap r1f r2f then -(β * c) else 0) = -(β * c) := by
    rw [Finset.sum_ite_eq' (Finset.univ.erase 1) (Equiv.swap r1f r2f)]
    simp [hsw_ne]
  have hsplit : ∑ x : Equiv.Perm (Fin k), (if x = 1 then α * d else if x = Equiv.swap r1f r2f then -(β * c) else 0) =
      α * d + ∑ x ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), (if x = Equiv.swap r1f r2f then -(β * c) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k)))]
    simp only [↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]
  rw [hsplit, hrem]; ring

/-- Adjacent `2×2` unimodular row transform `(r1, r1+1) ← (α·r1 + β·r2, c·r1 + d·r2)`. -/
def lincomb2 {n : Nat} (b : Hex.Matrix Int n n) (r1 : Nat) (hr : r1 + 1 < n) (α β c d : Int) : Hex.Matrix Int n n :=
  matApply (mat2x2 n r1 hr α β c d) b

theorem lincomb2_row_r1 {n : Nat} (b : Hex.Matrix Int n n) (r1 : Nat) (hr : r1 + 1 < n)
    (α β c d : Int) (col : Fin n) :
    ((lincomb2 b r1 hr α β c d).row ⟨r1, by omega⟩)[col] =
      α * (b.row ⟨r1, by omega⟩)[col] + β * (b.row ⟨r1 + 1, hr⟩)[col] := by
  rw [lincomb2, matApply_entry]
  have hne : (⟨r1, by omega⟩ : Fin n) ≠ ⟨r1 + 1, hr⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.sum_subset (s₁ := {⟨r1, by omega⟩, ⟨r1 + 1, hr⟩}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]; simp [mat2x2]
  · intro r _ hrm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hrm
    have hz : mat2x2 n r1 hr α β c d ⟨r1, by omega⟩ r = 0 := by
      simp only [mat2x2]; split_ifs with c1 c2 c3 c4 c5
      · omega
      · omega
      · omega
      · omega
      · exact absurd (congrArg Fin.val c5).symm hrm.1
      · rfl
    rw [hz, zero_mul]

theorem lincomb2_row_r2 {n : Nat} (b : Hex.Matrix Int n n) (r1 : Nat) (hr : r1 + 1 < n)
    (α β c d : Int) (col : Fin n) :
    ((lincomb2 b r1 hr α β c d).row ⟨r1 + 1, hr⟩)[col] =
      c * (b.row ⟨r1, by omega⟩)[col] + d * (b.row ⟨r1 + 1, hr⟩)[col] := by
  rw [lincomb2, matApply_entry]
  have hne : (⟨r1, by omega⟩ : Fin n) ≠ ⟨r1 + 1, hr⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.sum_subset (s₁ := {⟨r1, by omega⟩, ⟨r1 + 1, hr⟩}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]; simp [mat2x2]
  · intro r _ hrm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hrm
    have hz : mat2x2 n r1 hr α β c d ⟨r1 + 1, hr⟩ r = 0 := by
      simp only [mat2x2]; split_ifs with c1 c2 c3 c4 c5
      · omega
      · omega
      · omega
      · omega
      · exact absurd (congrArg Fin.val c5).symm hrm.2
      · rfl
    rw [hz, zero_mul]

theorem lincomb2_row_other {n : Nat} (b : Hex.Matrix Int n n) (r1 : Nat) (hr : r1 + 1 < n)
    (α β c d : Int) (i : Fin n) (h1 : i.1 ≠ r1) (h2 : i.1 ≠ r1 + 1) :
    (lincomb2 b r1 hr α β c d).row i = b.row i := by
  apply Vector.ext; intro col hcol
  change ((lincomb2 b r1 hr α β c d).row i)[(⟨col, hcol⟩ : Fin n)] = (b.row i)[(⟨col, hcol⟩ : Fin n)]
  rw [lincomb2, matApply_entry]
  rw [Finset.sum_eq_single i]
  · have hm : mat2x2 n r1 hr α β c d i i = 1 := by simp only [mat2x2]; split_ifs <;> omega
    rw [hm, one_mul]
  · intro r _ hri
    have hm : mat2x2 n r1 hr α β c d i r = 0 := by
      simp only [mat2x2]; split_ifs with c1 c2 c3 c4 c5
      · omega
      · omega
      · omega
      · omega
      · exact absurd c5.symm hri
      · rfl
    rw [hm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem lincomb2_unimodular {n : Nat} {b : Hex.Matrix Int n n} (r1 : Nat) (hr : r1 + 1 < n)
    {α β c d : Int} (hdet : α * d - β * c = 1 ∨ α * d - β * c = -1) (hind : b.independent) :
    (lincomb2 b r1 hr α β c d).independent ∧
    (∀ v, Hex.Matrix.memLattice (lincomb2 b r1 hr α β c d) v ↔ Hex.Matrix.memLattice b v) ∧
    (∀ k (hk : k ≤ n), k ≠ r1 + 1 →
      Hex.GramSchmidt.Int.gramDet (lincomb2 b r1 hr α β c d) k hk = Hex.GramSchmidt.Int.gramDet b k hk) := by
  have hfull : (mat2x2 n r1 hr α β c d).det = α * d - β * c := by
    have hsub := det_mat2x2_sub (n := n) (k := n) hr le_rfl α β c d
    have heq : (mat2x2 n r1 hr α β c d).submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl) = mat2x2 n r1 hr α β c d := by
      ext i j; rfl
    rwa [heq] at hsub
  have hdetU : (mat2x2 n r1 hr α β c d).det = 1 ∨ (mat2x2 n r1 hr α β c d).det = -1 := by rw [hfull]; exact hdet
  refine ⟨matApply_independent hdetU hind, matApply_memLattice_iff hdetU b, fun k hk hne => ?_⟩
  apply matApply_gramDet_eq k hk
  · intro i j hi hj
    simp only [mat2x2]
    split_ifs with c1 c2 c3 c4 c5
    · omega
    · omega
    · omega
    · omega
    · subst c5; omega
    · rfl
  · by_cases hle : k ≤ r1
    · left
      apply det_unit_lower_tri
      · intro i j hij
        simp only [Matrix.submatrix_apply, mat2x2, Fin.val_castLE]
        split_ifs with c1 c2 c3 c4 c5
        · omega
        · omega
        · omega
        · omega
        · have := congrArg Fin.val c5; simp at this; omega
        · rfl
      · intro i
        simp only [Matrix.submatrix_apply, mat2x2, Fin.val_castLE]
        split_ifs <;> omega
    · rw [det_mat2x2_sub (by omega) hk α β c d]; exact hdet

/-- Single row subtraction `row r -= q * row j` (`j < r`): preserves `independent`, `memLattice`, AND ALL `gramDet`! -/
def rowSub {n : Nat} (b : Hex.Matrix Int n n) (r j : Nat) (q : Int) : Hex.Matrix Int n n :=
  matApply (matRowSub n r j q) b

theorem rowSub_row_self {n : Nat} (b : Hex.Matrix Int n n) {r j : Nat} (hjr : j < r) (hr : r < n)
    (q : Int) (col : Fin n) :
    ((rowSub b r j q).row ⟨r, hr⟩)[col] = (b.row ⟨r, hr⟩)[col] - q * (b.row ⟨j, by omega⟩)[col] := by
  rw [rowSub, matApply_entry]
  have hne : (⟨r, hr⟩ : Fin n) ≠ ⟨j, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.sum_subset (s₁ := {⟨r, hr⟩, ⟨j, by omega⟩}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]; simp only [matRowSub, hne, ↓reduceIte, and_true, and_false, show r ≠ j by omega]; ring
  · intro i _ him
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at him
    have hz : matRowSub n r j q ⟨r, hr⟩ i = 0 := by
      simp only [matRowSub]; split_ifs with c1 c2
      · omega
      · exact absurd (congrArg Fin.val c2).symm him.1
      · rfl
    rw [hz, zero_mul]

theorem rowSub_row_other {n : Nat} (b : Hex.Matrix Int n n) {r j : Nat} (q : Int)
    (i : Fin n) (hir : i.1 ≠ r) : (rowSub b r j q).row i = b.row i := by
  apply Vector.ext; intro col hcol
  change ((rowSub b r j q).row i)[(⟨col, hcol⟩ : Fin n)] = (b.row i)[(⟨col, hcol⟩ : Fin n)]
  rw [rowSub, matApply_entry, Finset.sum_eq_single i]
  · have hm : matRowSub n r j q i i = 1 := by simp only [matRowSub]; split_ifs <;> omega
    rw [hm, one_mul]
  · intro t _ hti
    have hm : matRowSub n r j q i t = 0 := by
      simp only [matRowSub]; split_ifs with c1 c2
      · omega
      · exact absurd c2.symm hti
      · rfl
    rw [hm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem rowSub_unimodular {n : Nat} {b : Hex.Matrix Int n n} {r j : Nat} (hjr : j < r) (hr : r < n)
    (q : Int) (hind : b.independent) :
    (rowSub b r j q).independent ∧
    (∀ v, Hex.Matrix.memLattice (rowSub b r j q) v ↔ Hex.Matrix.memLattice b v) ∧
    (∀ k (hk : k ≤ n), Hex.GramSchmidt.Int.gramDet (rowSub b r j q) k hk = Hex.GramSchmidt.Int.gramDet b k hk) := by
  have hdetU : (matRowSub n r j q).det = 1 := det_unit_lower_tri _
    (fun a c hac => by
      simp only [matRowSub]; split_ifs with c1 c2
      · omega
      · exact absurd (congrArg Fin.val c2) (by omega)
      · rfl)
    (fun a => by simp only [matRowSub]; split_ifs <;> omega)
  refine ⟨matApply_independent (Or.inl hdetU) hind, matApply_memLattice_iff (Or.inl hdetU) b, fun k hk => ?_⟩
  apply matApply_gramDet_eq k hk
  · intro a c ha hc
    simp only [matRowSub]; split_ifs with c1 c2
    · omega
    · subst c2; omega
    · rfl
  · left
    apply det_unit_lower_tri
    · intro a c hac
      simp only [Matrix.submatrix_apply, matRowSub, Fin.val_castLE]
      split_ifs with c1 c2
      · omega
      · have := congrArg Fin.val c2; simp at this; omega
      · rfl
    · intro a
      simp only [Matrix.submatrix_apply, matRowSub, Fin.val_castLE]
      split_ifs <;> omega


/-! ## Section 3: Exact Backward Size-Reduction (`rrzMathLoop`) & Zero-Overflow Bounds -/

/-- Exact nearest-integer quotient matching `fn_reduce_row_with_z`:
`floor((2 * nu + D) / (2 * D))`. -/
def nearestQuot (nu D : Int) : Int :=
  (2 * nu + D).fdiv (2 * D)

theorem nearestQuot_centered {nu D : Int} (hD : 0 < D) :
    2 * |nu - nearestQuot nu D * D| ≤ D := by
  unfold nearestQuot
  have h2D : 0 < 2 * D := by omega
  have hmod := Int.mul_fdiv_add_fmod (2 * nu + D) (2 * D)
  have hlo : 0 ≤ (2 * nu + D).fmod (2 * D) := Int.fmod_nonneg_of_pos _ h2D
  have hhi : (2 * nu + D).fmod (2 * D) < 2 * D := Int.fmod_lt_of_pos _ h2D
  have heq : 2 * (nu - (2 * nu + D).fdiv (2 * D) * D) = (2 * nu + D).fmod (2 * D) - D := by linarith
  have habs : |2 * (nu - (2 * nu + D).fdiv (2 * D) * D)| ≤ D := abs_le.mpr ⟨by omega, by omega⟩
  rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at habs
  exact habs

theorem nearestQuot_abs_le {nu D : Int} (hD : 0 < D) {B : Rat} (hB : 0 ≤ B)
    (hmu : |(nu : Rat) / (D : Rat)| ≤ B) :
    |(nearestQuot nu D : Rat)| ≤ B + 1 / 2 := by
  have hDpos : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have hc : |(nu : Rat) / (D : Rat) - (nearestQuot nu D : Rat)| ≤ 1 / 2 := by
    have h1 : (2 : Rat) * |(nu : Rat) - (nearestQuot nu D : Rat) * (D : Rat)| ≤ (D : Rat) := by
      exact_mod_cast nearestQuot_centered hD
    have h2 : (nu : Rat) / (D : Rat) - (nearestQuot nu D : Rat) =
        ((nu : Rat) - (nearestQuot nu D : Rat) * (D : Rat)) / (D : Rat) := by field_simp [ne_of_gt hDpos]
    rw [h2, abs_div, abs_of_pos hDpos]
    exact (div_le_iff₀ hDpos).mpr (by linarith)
  have htri : |(nearestQuot nu D : Rat)| ≤ |(nu : Rat) / (D : Rat)| + |(nu : Rat) / (D : Rat) - (nearestQuot nu D : Rat)| := by
    have := abs_sub_le (nearestQuot nu D : Rat) ((nu : Rat) / (D : Rat)) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
  linarith

/-- Integer Gram determinant `D_0(j)` as an `Int` (matching `TargetBounds.dAt`). -/
def detAt {n : Nat} (b : Hex.Matrix Int n n) (j : Nat) : Int :=
  if h : j ≤ n then (Hex.GramSchmidt.Int.gramDet b j h : Int) else 0

theorem detAt_eq {n : Nat} (b : Hex.Matrix Int n n) (j : Nat) (hj : j ≤ n) :
    detAt b j = (Hex.GramSchmidt.Int.gramDet b j hj : Int) := dif_pos hj

theorem detAt_pos {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent) (j : Nat) (hj : j ≤ n) :
    0 < detAt b j := by
  rw [detAt_eq b j hj]; exact_mod_cast gramDet_pos_nat hind j hj

theorem gsNormSq_le_A_of_gramGrowth {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (hgram : TargetBounds.GramGrowth n (detAt b)) (i : Fin n) :
    gsNormSq b i ≤ (TargetBounds.A : Rat) := by
  rw [gsNormSq_eq_det_div hind i]
  have hdi : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b i.1 (by omega) : Rat) := by
    exact_mod_cast gramDet_pos_nat hind i.1 (by omega)
  apply (div_le_iff₀ hdi).mpr
  have hg := hgram.growth i.1 i.isLt
  rw [detAt_eq b (i.1 + 1) (by omega), detAt_eq b i.1 (by omega)] at hg
  exact_mod_cast hg

/-- Row `i` of `b` is size-reduced against `0..i-1` in `b` iff `2 * |μ_{i, j}| ≤ 1` for all `j < i`. -/
theorem gsMu_abs_le_half_of_prefixSizeReduced {n : Nat} {b : Hex.Matrix Int n n} {k : Nat}
    (hred : HermiteSVP.W6.CellSafety.PrefixSizeReduced b k) {i j : Fin n} (hi : i.1 < k) (hji : j.1 < i.1) :
    2 * |gsMu b i j| ≤ 1 := by
  have h4 := hred i.1 j.1 hi i.isLt hji
  have hsq : (2 * |gsMu b i j|) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sq_abs]
    have h4' : 4 * (gsMu b i j * gsMu b i j) ≤ 1 := by
      simpa [gsMu, mul_assoc] using h4
    linarith
  nlinarith [abs_nonneg (gsMu b i j)]

/-- Subtract `q • b.row j` from an integer vector `u`. -/
def vecSubMul {n : Nat} (u : Vector Int n) (q : Int) (row : Vector Int n) : Vector Int n :=
  Vector.ofFn fun c => u[c] - q * row[c]

theorem gsCoord_vecSubMul {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (u : Vector Int n) (j : Fin n) (q : Int) (r : Fin n) :
    gsCoord b (castVec (vecSubMul u q (b.row j))) r =
      gsCoord b (castVec u) r - (q : Rat) * gsMu b j r := by
  have hvec : castVec (vecSubMul u q (b.row j)) = castVec u - (q : Rat) • castRow b j := by
    apply Vector.ext; intro c hc
    change (Vector.map (fun x : Int => (x : Rat)) (vecSubMul u q (b.row j)))[c] =
      (castVec u - (q : Rat) • castRow b j)[c]
    rw [Vector.getElem_map, Vector.getElem_sub, Vector.getElem_smul]
    simp only [vecSubMul, castVec, castRow, Vector.getElem_ofFn, Vector.getElem_map]
    change ((u[c] - q * (b.row j)[c] : Int) : Rat) = (u[c] : Rat) - (q : Rat) * ((b.row j)[c] : Rat)
    push_cast; rfl
  rw [hvec, gsCoord_sub, gsCoord_smul, gsCoord_castRow hind j r]

/-- Pure vector-level model of `fn_reduce_row_with_z` (`rrz_j_loop` for `j = cnt - 1` down to `0`). -/
def rrzMathLoop {n : Nat} (b0 : Hex.Matrix Int n n) (pos g_val : Nat) :
    Nat → Vector Int n × (Nat → Int) → Vector Int n × (Nat → Int)
  | 0, st => st
  | j + 1, (u, z) =>
    if hj : j < n then
      let D := detAt b0 (j + 1)
      let nu := ((D : Rat) * gsCoord b0 (castVec u) ⟨j, hj⟩).num
      let q := nearestQuot nu D
      let u' := if q = 0 then u else vecSubMul u q (b0.row ⟨j, hj⟩)
      let z' := if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
      rrzMathLoop b0 pos g_val j (u', z')
    else (u, z)

/-- Every integer vector `u` has exact integer scaled GS coefficient `D_0(j+1) * gsCoord b0 (castVec u) j`
when `u` is an integer combination of rows of `b0` (in fact, for ANY integer vector in `span_ℤ(b0)`!). -/
theorem scaled_gsCoord_is_int {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    (u : Vector Int n) (hmem : Hex.Matrix.memLattice b0 u) (j : Fin n) :
    ∃ nu : Int, (nu : Rat) = (detAt b0 (j.1 + 1) : Rat) * gsCoord b0 (castVec u) j := by
  obtain ⟨cv, hc⟩ := hmem
  have hvalid := Core.initial_valid b0
  have hcast : ∀ col : Fin n, (castVec u)[col] = ∑ i : Fin n, (cv[i] : Rat) * (castRow b0 i)[col] := fun col => by
    have he := congrArg (fun x : Vector Int n => x[col]) hc
    change (cv * b0)[col] = u[col] at he
    rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he
    unfold dotProduct at he
    change (Vector.map (fun x : Int => (x : Rat)) u)[col.1] = _
    rw [Vector.getElem_map]
    change (u[col] : Rat) = _
    rw [← he, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcr : (b0.col col)[i] = (b0.row i)[col] := by rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]
    change (((b0.col col)[i] * cv[i] : Int) : Rat) = _
    rw [hcr]
    change (((b0.row i)[col.1] * cv[i.1] : Int) : Rat) = (cv[i.1] : Rat) * (Vector.map (fun x : Int => (x : Rat)) (b0.row i))[col.1]
    rw [Vector.getElem_map]; push_cast; ring
  have hcoord : gsCoord b0 (castVec u) j = ∑ i : Fin n, (cv[i] : Rat) * gsMu b0 i j := by
    unfold gsCoord; rw [rat_dotProduct_eq_sum]
    have hdot : (∑ col : Fin n, (castVec u)[col] * (gsVec b0 j)[col]) =
        (∑ i : Fin n, (cv[i] : Rat) * gsMu b0 i j) * gsNormSq b0 j := by
      calc (∑ col : Fin n, (castVec u)[col] * (gsVec b0 j)[col])
          = ∑ col : Fin n, ∑ i : Fin n, (cv[i] : Rat) * ((castRow b0 i)[col] * (gsVec b0 j)[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [hcast col, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, (cv[i] : Rat) * (castRow b0 i).dotProduct (gsVec b0 j) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = ∑ i : Fin n, (cv[i] : Rat) * (gsMu b0 i j * gsNormSq b0 j) :=
              Finset.sum_congr rfl fun i _ => by
                have hcr := gsCoord_castRow hind i j; unfold gsCoord at hcr
                rw [← (div_eq_iff (ne_of_gt (gsNormSq_pos hind j))).mp hcr]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind j))]
  have hterm_int : ∀ i : Fin n, ∃ t : Int, (t : Rat) = (detAt b0 (j.1 + 1) : Rat) * gsMu b0 i j := fun i => by
    by_cases hlt : j.1 < i.1
    · refine ⟨Nu (Core.initial b0) i j, ?_⟩
      have hbr := HexLLLTheory.lllState_ν_eq_coeffs (Core.initial b0) hvalid i.1 j.1 i.isLt j.isLt hlt
      have hd : (D (Core.initial b0) j.succ : Int) = detAt b0 (j.1 + 1) := by
        rw [detAt_eq b0 (j.1 + 1) (by omega)]; unfold D; exact_mod_cast hvalid.d_eq (j.1 + 1) (by omega)
      rw [← hd]; exact hbr
    · by_cases heq : i = j
      · subst heq; refine ⟨detAt b0 (i.1 + 1), ?_⟩
        rw [gsMu, Hex.GramSchmidt.Int.coeffs_diag b0 i.1 i.isLt, mul_one]
      · refine ⟨0, ?_⟩
        have hgt : i.1 < j.1 := by omega
        rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 i.1 j.1 i.isLt j.isLt hgt, mul_zero, Int.cast_zero]
  choose t ht using hterm_int
  refine ⟨∑ i : Fin n, cv[i] * t i, ?_⟩
  rw [hcoord, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, ht i]; ring

/-- Bound `‖u‖^2` of ANY lattice vector `u` from its GS coordinates and tail projection! -/
theorem normSq_le_of_gsCoords {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    (hgram : TargetBounds.GramGrowth n (detAt b0))
    (u : Vector Int n) (hmem : Hex.Matrix.memLattice b0 u)
    (cnt k_lim : Nat) (hcnt : cnt ≤ k_lim) (hk : k_lim ≤ n)
    (B : Rat) (hB : 0 ≤ B)
    (hlo : ∀ j : Fin n, j.1 < cnt → |gsCoord b0 (castVec u) j| ≤ B)
    (hmid : ∀ j : Fin n, cnt ≤ j.1 → j.1 < k_lim → 2 * |gsCoord b0 (castVec u) j| ≤ 1)
    (htail : Rat) (ht : gsProjNormSq b0 k_lim (castVec u) ≤ htail * (TargetBounds.A : Rat)) :
    (u.normSq : Rat) ≤ ((cnt : Rat) * B ^ 2 + ((k_lim - cnt : Nat) : Rat) / 4 + htail) * (TargetBounds.A : Rat) := by
  obtain ⟨cv, hc⟩ := hmem
  have hcast : ∀ col : Fin n, (castVec u)[col] = ∑ i : Fin n, (cv[i] : Rat) * (castRow b0 i)[col] := fun col => by
    have he := congrArg (fun x : Vector Int n => x[col]) hc
    change (cv * b0)[col] = u[col] at he
    rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he; unfold dotProduct at he
    change (Vector.map (fun x : Int => (x : Rat)) u)[col.1] = _
    rw [Vector.getElem_map]
    change (u[col] : Rat) = _
    rw [← he, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by
      have hcr : (b0.col col)[i] = (b0.row i)[col] := by rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]
      change (((b0.col col)[i] * cv[i] : Int) : Rat) = _
      rw [hcr]
      change (((b0.row i)[col.1] * cv[i.1] : Int) : Rat) = (cv[i.1] : Rat) * (Vector.map (fun x : Int => (x : Rat)) (b0.row i))[col.1]
      rw [Vector.getElem_map]; push_cast; ring
  rw [← castVec_normSq, normSq_eq_gsProjNormSq_zero hind (fun i => (cv[i] : Rat)) (castVec u) hcast]
  have hA : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
  let f : Fin n → Rat := fun j => (gsCoord b0 (castVec u) j) ^ 2 * gsNormSq b0 j
  have hsplit1 : gsProjNormSq b0 0 (castVec u) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_lim), f j) + gsProjNormSq b0 k_lim (castVec u) := by
    unfold gsProjNormSq
    have h0 : Finset.univ.filter (fun j : Fin n => 0 ≤ j.1) = Finset.univ := by ext j; simp
    rw [h0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k_lim) f]
    congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp
  have hsplit2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_lim), f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < cnt), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim), f j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin n => j.1 < k_lim)) (fun j : Fin n => j.1 < cnt) f]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp; omega
    · apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp; omega
  have hsum_lo : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < cnt), f j) ≤ (cnt : Rat) * B ^ 2 * (TargetBounds.A : Rat) := by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < cnt), f j)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => j.1 < cnt), B ^ 2 * (TargetBounds.A : Rat) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := (Finset.mem_filter.mp hj).2
            have hsq : (gsCoord b0 (castVec u) j) ^ 2 ≤ B ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith only [hB, abs_nonneg (gsCoord b0 (castVec u) j)]) (hlo j hj')
            exact mul_le_mul hsq (gsNormSq_le_A_of_gramGrowth hind hgram j) (gsNormSq_pos hind j).le (sq_nonneg B)
      _ = ((Finset.univ.filter (fun j : Fin n => j.1 < cnt)).card : Rat) * (B ^ 2 * (TargetBounds.A : Rat)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cnt : Rat) * B ^ 2 * (TargetBounds.A : Rat) := by
            have hcard : (Finset.univ.filter (fun j : Fin n => j.1 < cnt)).card ≤ cnt := by
              have h1 : (Finset.univ.filter (fun j : Fin n => j.1 < cnt)).image Fin.val ⊆ Finset.range cnt := fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              calc (Finset.univ.filter (fun j : Fin n => j.1 < cnt)).card
                  = ((Finset.univ.filter (fun j : Fin n => j.1 < cnt)).image Fin.val).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.range cnt).card := Finset.card_le_card h1
                _ = cnt := Finset.card_range cnt
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (sq_nonneg B) hA)
  have hsum_mid : (∑ j ∈ Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim), f j) ≤
      (((k_lim - cnt : Nat) : Rat) / 4) * (TargetBounds.A : Rat) := by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim), f j)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim), (1 / 4 : Rat) * (TargetBounds.A : Rat) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := (Finset.mem_filter.mp hj).2
            have hm := hmid j hj'.1 hj'.2
            have hsq : (gsCoord b0 (castVec u) j) ^ 2 ≤ 1 / 4 := by
              rw [← sq_abs]; nlinarith only [hm, abs_nonneg (gsCoord b0 (castVec u) j)]
            exact mul_le_mul hsq (gsNormSq_le_A_of_gramGrowth hind hgram j) (gsNormSq_pos hind j).le (by norm_num)
      _ = ((Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).card : Rat) * ((1 / 4 : Rat) * (TargetBounds.A : Rat)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((k_lim - cnt : Nat) : Rat) / 4) * (TargetBounds.A : Rat) := by
            have hcard : (Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).card ≤ k_lim - cnt := by
              have h1 : (Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).image Fin.val ⊆ Finset.Ico cnt k_lim := fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
              calc (Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).card
                  = ((Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).image Fin.val).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.Ico cnt k_lim).card := Finset.card_le_card h1
                _ = k_lim - cnt := Nat.card_Ico cnt k_lim
            have hc' : ((Finset.univ.filter (fun j : Fin n => cnt ≤ j.1 ∧ j.1 < k_lim)).card : Rat) ≤ ((k_lim - cnt : Nat) : Rat) := by
              exact_mod_cast hcard
            have h4 : (0 : Rat) ≤ (1 / 4 : Rat) * (TargetBounds.A : Rat) := mul_nonneg (by norm_num) hA
            calc _ ≤ ((k_lim - cnt : Nat) : Rat) * ((1 / 4 : Rat) * (TargetBounds.A : Rat)) :=
                    mul_le_mul_of_nonneg_right hc' h4
              _ = (((k_lim - cnt : Nat) : Rat) / 4) * (TargetBounds.A : Rat) := by ring
  linarith only [hsplit1, hsplit2, hsum_lo, hsum_mid, ht]

/-- Any entry of an integer vector `u` satisfies `|u[c]|^2 ≤ u.normSq`. -/
theorem entry_sq_le_normSq {n : Nat} (u : Vector Int n) (c : Fin n) :
    u[c] ^ 2 ≤ u.normSq := by
  have hv : u.normSq = ∑ i : Fin n, u[i] ^ 2 := by
    have hfold : ∀ (f : Fin n → Int), Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
      intro f; have h := List.sum_ofFn (f := f)
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    simpa only [Vector.normSq, Vector.dotProduct, Fin.foldl_eq_finRange_foldl, pow_two] using
      hfold (fun i : Fin n => u[i] * u[i])
  rw [hv]
  exact Finset.single_le_sum (fun i _ => sq_nonneg u[i]) (Finset.mem_univ c)

/-- Numeric helper: `(3/2 : Rat) ^ 175 < 2 ^ 103`. -/
theorem three_halves_pow_175_lt : ((3 : Rat) / 2) ^ 175 < (2 : Rat) ^ 103 := by norm_num

/-- Numeric helper: `(3/2 : Rat) ^ t ≤ (3/2 : Rat) ^ 146` for `t ≤ 146`. -/
theorem three_halves_pow_le {t m : Nat} (htm : t ≤ m) :
    ((3 : Rat) / 2) ^ t ≤ ((3 : Rat) / 2) ^ m :=
  pow_le_pow_right₀ (by norm_num) htm

/-- Numeric helper: `(3/2 : Rat) ^ t ≤ (2 : Rat) ^ t` for all `t`. -/
theorem three_halves_pow_le_two_pow (t : Nat) : ((3 : Rat) / 2) ^ t ≤ (2 : Rat) ^ t :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) t

/-- Exact downward triangular bound on `z[0..len-1]`:
if `|z r + ∑_{m=r+1}^{len-1} z m * μ_{m, r}| ≤ C` with `2 * |μ_{m, r}| ≤ 1` for all `r < len`,
then `|z r| ≤ C * (3/2) ^ (len - 1 - r)` for all `r < len`! -/
theorem triangular_z_bound {len : Nat} (z : Nat → Int) (μ : Nat → Nat → Rat) (C : Rat) (hC : 0 ≤ C)
    (hmu : ∀ r m, r < m → m < len → 2 * |μ m r| ≤ 1)
    (heq : ∀ r, r < len → |(z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r| ≤ C) :
    ∀ r, r < len → |(z r : Rat)| ≤ C * ((3 : Rat) / 2) ^ (len - 1 - r) := by
  -- Induct on `d = len - 1 - r`!
  suffices h : ∀ d r, r < len → len - 1 - r = d → |(z r : Rat)| ≤ C * ((3 : Rat) / 2) ^ d by
    intro r hr; exact h (len - 1 - r) r hr rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hr hd
    have hsum_le : |∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r| ≤
        (1 / 2 : Rat) * ∑ m ∈ Finset.Ico (r + 1) len, C * ((3 : Rat) / 2) ^ (len - 1 - m) := by
      calc |∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r|
          ≤ ∑ m ∈ Finset.Ico (r + 1) len, |(z m : Rat) * μ m r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico (r + 1) len, (1 / 2 : Rat) * (C * ((3 : Rat) / 2) ^ (len - 1 - m)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' := Finset.mem_Ico.mp hm
            rw [abs_mul]
            have hzm := ih (len - 1 - m) (by omega) m hm'.2 rfl
            have hmu_m : |μ m r| ≤ 1 / 2 := by linarith only [hmu r m (by omega) hm'.2]
            calc |(z m : Rat)| * |μ m r|
                ≤ (C * ((3 : Rat) / 2) ^ (len - 1 - m)) * (1 / 2 : Rat) :=
                  mul_le_mul hzm hmu_m (abs_nonneg _) (mul_nonneg hC (by positivity))
              _ = _ := by ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    -- Geometric sum: `∑_{k=0}^{d-1} (3/2)^k = 2 * ((3/2)^d - 1)`!
    have hgeom : ∀ k : Nat, ∑ i ∈ Finset.range k, ((3 : Rat) / 2) ^ i = 2 * (((3 : Rat) / 2) ^ k - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
    have hsum_eq : ∑ m ∈ Finset.Ico (r + 1) len, C * ((3 : Rat) / 2) ^ (len - 1 - m) =
        C * (2 * (((3 : Rat) / 2) ^ d - 1)) := by
      rw [← Finset.mul_sum, ← hgeom d]; congr 1
      refine Finset.sum_bij (fun m _ => len - 1 - m)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
        (fun a ha b hb hab => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun i hi => ⟨len - 1 - i, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega), by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ => rfl)
    have htri : |(z r : Rat)| ≤ |(z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r| +
        |∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r| := by
      have := abs_add_le ((z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r)
        (-(∑ m ∈ Finset.Ico (r + 1) len, (z m : Rat) * μ m r))
      rw [add_neg_cancel_right, abs_neg] at this; exact this
    have h1 := heq r hr
    rw [hsum_eq] at hsum_le
    linarith only [htri, h1, hsum_le]

/-! ## Section 4: `EuclidStepInv` — Complete Algebraic Invariant of `eu_outer` (`i = l..0`) -/

/-- Exact Bézout cancellation bound for row `r2' = c·b_{k-1} + d·w_k`:
`|(c + d·μ) · ‖b^*_{k-1}‖|^2 < 4 · A` when `g·α = a`, `g·β = g_k`, `0 ≤ d < β`, `α·d - β·c = 1`,
and `|(a + g_k·μ) · ‖b^*_{k-1}‖|^2 < A`! -/
theorem bezout_row2_cancel_bound {α c a : Int} {g β d g_k : Nat} {μ bStarSq A : Rat}
    (hg : 1 ≤ g) (hβ : 1 ≤ β) (hd : d < β)
    (hga : (g : Int) * α = a) (hgβ : g * β = g_k) (hdet : α * (d : Int) - (β : Int) * c = 1)
    (hbPos : 0 < bStarSq) (hbLe : bStarSq ≤ A)
    (hproj : ((a : Rat) + (g_k : Rat) * μ) ^ 2 * bStarSq ≤ A) :
    ((c : Rat) + (d : Rat) * μ) ^ 2 * bStarSq ≤ 4 * A := by
  have hβ_pos : (0 : Rat) < (β : Rat) := by exact_mod_cast (by omega : 0 < β)
  have hgk_pos : (0 : Rat) < (g_k : Rat) := by
    have : 0 < g_k := by rw [← hgβ]; exact Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hgaR : (g : Rat) * (α : Rat) = (a : Rat) := by exact_mod_cast hga
  have hgβR : (g : Rat) * (β : Rat) = (g_k : Rat) := by exact_mod_cast hgβ
  have hdetR : (α : Rat) * (d : Rat) - (β : Rat) * (c : Rat) = 1 := by exact_mod_cast hdet
  have hcancel : (c : Rat) + (d : Rat) * μ =
      ((d : Rat) / (g_k : Rat)) * ((a : Rat) + (g_k : Rat) * μ) - 1 / (β : Rat) := by
    have hβ_ne : (β : Rat) ≠ 0 := ne_of_gt hβ_pos
    have hgk_ne : (g_k : Rat) ≠ 0 := ne_of_gt hgk_pos
    field_simp [hβ_ne, hgk_ne]
    rw [← hgaR, ← hgβR]
    linear_combination -(g : Rat) * (β : Rat) * hdetR
  have hd_ratio : ((d : Rat) / (g_k : Rat)) ^ 2 ≤ 1 := by
    have hdgk : (d : Rat) ≤ (g_k : Rat) := by
      have : d ≤ g_k := by rw [← hgβ]; exact le_trans (le_of_lt hd) (Nat.le_mul_of_pos_left β (by omega))
      exact_mod_cast this
    have h1 : (d : Rat) / (g_k : Rat) ≤ 1 := (div_le_one hgk_pos).mpr hdgk
    have h0 : 0 ≤ (d : Rat) / (g_k : Rat) := div_nonneg (Nat.cast_nonneg d) hgk_pos.le
    nlinarith only [h1, h0]
  have hinvβ : (1 / (β : Rat)) ^ 2 ≤ 1 := by
    have h1 : (1 : Rat) / (β : Rat) ≤ 1 := (div_le_one hβ_pos).mpr (by exact_mod_cast hβ)
    have h0 : 0 ≤ (1 : Rat) / (β : Rat) := div_nonneg (by norm_num) hβ_pos.le
    nlinarith only [h1, h0]
  -- Use `(x - y)^2 ≤ 2*x^2 + 2*y^2`!
  have hsq2 : ((c : Rat) + (d : Rat) * μ) ^ 2 ≤
      2 * (((d : Rat) / (g_k : Rat)) ^ 2 * ((a : Rat) + (g_k : Rat) * μ) ^ 2) + 2 * (1 / (β : Rat)) ^ 2 := by
    rw [hcancel]; nlinarith only [sq_nonneg (((d : Rat) / (g_k : Rat)) * ((a : Rat) + (g_k : Rat) * μ) + 1 / (β : Rat))]
  have hterm1 : ((d : Rat) / (g_k : Rat)) ^ 2 * (((a : Rat) + (g_k : Rat) * μ) ^ 2 * bStarSq) ≤ A := by
    calc _ ≤ 1 * (((a : Rat) + (g_k : Rat) * μ) ^ 2 * bStarSq) :=
            mul_le_mul_of_nonneg_right hd_ratio (mul_nonneg (sq_nonneg _) hbPos.le)
      _ ≤ A := by linarith only [hproj]
  have hterm2 : (1 / (β : Rat)) ^ 2 * bStarSq ≤ A := by
    calc _ ≤ 1 * bStarSq := mul_le_mul_of_nonneg_right hinvβ hbPos.le
      _ ≤ A := by linarith only [hbLe]
  calc ((c : Rat) + (d : Rat) * μ) ^ 2 * bStarSq
      ≤ (2 * (((d : Rat) / (g_k : Rat)) ^ 2 * ((a : Rat) + (g_k : Rat) * μ) ^ 2) + 2 * (1 / (β : Rat)) ^ 2) * bStarSq :=
        mul_le_mul_of_nonneg_right hsq2 hbPos.le
    _ = 2 * (((d : Rat) / (g_k : Rat)) ^ 2 * (((a : Rat) + (g_k : Rat) * μ) ^ 2 * bStarSq)) +
        2 * ((1 / (β : Rat)) ^ 2 * bStarSq) := by ring
    _ ≤ 2 * A + 2 * A := by linarith only [hterm1, hterm2]
    _ = 4 * A := by ring

/-- Exact zero-growth `GramGrowth` preservation across step `i` of `eu_outer`:
given `D'(pos + i) * g_{i-1}^2 = D_0(pos + i - 1) * ‖π_{pos+i-1}(v)‖^2`,
`D'(pos + i + 1) * g_i^2 = D_0(pos + i) * ‖π_{pos+i}(v)‖^2`, `g_{i-1} ≤ g_i`,
and `‖π_{pos+i}(v)‖^2 ≤ ‖π_{pos+i-1}(v)‖^2 ≤ A`, both new ratios `D'(pos+i)/D'(pos+i-1)` and
`D'(pos+i+1)/D'(pos+i)` are `≤ A`! -/
theorem gramGrowth_euclid_step {n pos i : Nat} {b0 bPrev bNext : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hindN : bNext.independent) (hi : 1 ≤ i) (hhi : pos + i < n)
    (hgram0 : TargetBounds.GramGrowth n (detAt b0))
    (hgramP : TargetBounds.GramGrowth n (detAt bPrev))
    (hdetEq : ∀ k (hk : k ≤ n), k ≠ pos + i →
      Hex.GramSchmidt.Int.gramDet bNext k hk = Hex.GramSchmidt.Int.gramDet bPrev k hk)
    (hdetPref : Hex.GramSchmidt.Int.gramDet bPrev (pos + i - 1) (by omega) =
      Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega))
    {gPrev gCur : Nat} (hgP : 1 ≤ gPrev) (hgLe : gPrev ≤ gCur)
    {pPrev pCur : Rat} (hpCurPos : 0 < pCur) (hpMono : pCur ≤ pPrev) (hpLeA : pPrev ≤ (TargetBounds.A : Rat))
    (hnewD : (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat) * (gPrev : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) * pPrev)
    (holdD : (Hex.GramSchmidt.Int.gramDet bPrev (pos + i + 1) (by omega) : Rat) * (gCur : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : Rat) * pCur) :
    TargetBounds.GramGrowth n (detAt bNext) := by
  refine ⟨by rw [detAt_eq bNext 0 (Nat.zero_le _), Hex.GramSchmidt.Int.gramDet_zero]; rfl,
    fun k hk => detAt_pos hindN k hk, fun k hk => ?_⟩
  by_cases h1 : k + 1 = pos + i
  · -- Ratio at `k = pos + i - 1`: `D'(pos+i) / D'(pos+i-1) = pPrev / gPrev^2 ≤ pPrev ≤ A`!
    have hk_eq : k = pos + i - 1 := by omega
    rw [detAt_eq bNext (k + 1) (by omega), detAt_eq bNext k (by omega)]
    have hdk : Hex.GramSchmidt.Int.gramDet bNext k (by omega) =
        Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) := by
      rw [hdetEq k (by omega) (by omega)]; subst hk_eq; exact hdetPref
    rw [hdk]
    have h1' : Hex.GramSchmidt.Int.gramDet bNext (k + 1) (by omega) =
        Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) := by congr 1
    rw [h1']
    suffices hR : (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat) ≤
        (TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) by
      exact_mod_cast hR
    have hg1 : (1 : Rat) ≤ (gPrev : Rat) ^ 2 := by
      have hg1' : (1 : Rat) ≤ (gPrev : Rat) := by exact_mod_cast hgP
      nlinarith only [hg1']
    have hdN_nn : (0 : Rat) ≤ (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat) := by positivity
    have hd0_nn : (0 : Rat) ≤ (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) := by positivity
    linarith only [hnewD, mul_le_mul_of_nonneg_left hg1 hdN_nn, mul_le_mul_of_nonneg_left hpLeA hd0_nn]
  · by_cases h2 : k = pos + i
    · -- Ratio at `k = pos + i`: `D'(pos+i+1) / D'(pos+i) = b0*_{pos+i-1}^2 * (pCur/pPrev) * (gPrev/gCur)^2 ≤ b0*_{pos+i-1}^2 ≤ A`!
      subst h2
      rw [detAt_eq bNext (pos + i + 1) (by omega), detAt_eq bNext (pos + i) (by omega)]
      rw [hdetEq (pos + i + 1) (by omega) (by omega)]
      suffices hR : (Hex.GramSchmidt.Int.gramDet bPrev (pos + i + 1) (by omega) : Rat) ≤
          (TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat) by
        exact_mod_cast hR
      have hgP_pos : (0 : Rat) < (gPrev : Rat) ^ 2 := by positivity
      have hgC_pos : (0 : Rat) < (gCur : Rat) ^ 2 := by
        have : 0 < gCur := by omega
        positivity
      have hgSqLe : (gPrev : Rat) ^ 2 ≤ (gCur : Rat) ^ 2 := by
        have : (gPrev : Rat) ≤ (gCur : Rat) := by exact_mod_cast hgLe
        nlinarith only [this, Nat.cast_nonneg (α := Rat) gPrev]
      have hd0_grow : (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : Rat) ≤
          (TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) := by
        have hg := hgram0.growth (pos + i - 1) (by omega)
        rw [detAt_eq b0 (pos + i - 1 + 1) (by omega), detAt_eq b0 (pos + i - 1) (by omega)] at hg
        have heq : pos + i - 1 + 1 = pos + i := by omega
        have hg' : (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : Int) ≤
            TargetBounds.A * (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Int) := by
          simpa only [heq] using hg
        exact_mod_cast hg'
      have hd0_nn : (0 : Rat) ≤ (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) := by positivity
      have hdP_nn : (0 : Rat) ≤ (Hex.GramSchmidt.Int.gramDet bPrev (pos + i + 1) (by omega) : Rat) := by positivity
      have hA_nn : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
      -- Multiply target inequality by `gCur^2 > 0`!
      have hmul : (Hex.GramSchmidt.Int.gramDet bPrev (pos + i + 1) (by omega) : Rat) * (gCur : Rat) ^ 2 ≤
          ((TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat)) * (gCur : Rat) ^ 2 := by
        calc (Hex.GramSchmidt.Int.gramDet bPrev (pos + i + 1) (by omega) : Rat) * (gCur : Rat) ^ 2
            = (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : Rat) * pCur := holdD
          _ ≤ ((TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat)) * pPrev :=
              mul_le_mul hd0_grow hpMono hpCurPos.le (mul_nonneg hA_nn hd0_nn)
          _ = (TargetBounds.A : Rat) * ((Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by omega) : Rat) * pPrev) := by ring
          _ = (TargetBounds.A : Rat) * ((Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat) * (gPrev : Rat) ^ 2) := by rw [← hnewD]
          _ = ((TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat)) * (gPrev : Rat) ^ 2 := by ring
          _ ≤ ((TargetBounds.A : Rat) * (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by omega) : Rat)) * (gCur : Rat) ^ 2 :=
              mul_le_mul_of_nonneg_left hgSqLe (mul_nonneg hA_nn (by positivity))
      exact le_of_mul_le_mul_right hmul hgC_pos
    · -- Unchanged ratio!
      rw [detAt_eq bNext (k + 1) (by omega), detAt_eq bNext k (by omega),
        hdetEq (k + 1) (by omega) h1, hdetEq k (by omega) h2]
      have hg := hgramP.growth k hk
      rw [detAt_eq bPrev (k + 1) (by omega), detAt_eq bPrev k (by omega)] at hg
      exact hg

/-- Core mathematical state invariant at step `i` (`0 ≤ i ≤ l`) of `eu_outer`:
all properties needed to prove EVERY safety, overflow, determinant, and `TargetBounds.Boundary`
theorem for `fn_euclid128`! -/
structure EuclidMathInv {n : Nat} (b0 : Hex.Matrix Int n n) (pos s_eff l : Nat)
    (vRat : Vector Rat n) (R_sq : Rat)
    (i : Nat) (bCur : Hex.Matrix Int n n) (g : Nat) (z : Nat → Int) : Prop where
  hpos_l : pos + l < n
  hi_le : i ≤ l
  ind : bCur.independent
  mem : ∀ v, Hex.Matrix.memLattice bCur v ↔ Hex.Matrix.memLattice b0 v
  pref_row : ∀ r : Fin n, r.1 < pos + i → bCur.row r = b0.row r
  suf_row : ∀ r : Fin n, pos + l < r.1 → bCur.row r = b0.row r
  pref_det : ∀ k (hk : k ≤ n), k ≤ pos + i →
    Hex.GramSchmidt.Int.gramDet bCur k hk = Hex.GramSchmidt.Int.gramDet b0 k hk
  suf_det : ∀ k (hk : k ≤ n), pos + l + 1 ≤ k →
    Hex.GramSchmidt.Int.gramDet bCur k hk = Hex.GramSchmidt.Int.gramDet b0 k hk
  gram : TargetBounds.GramGrowth n (detAt bCur)
  rows : ∀ r : Fin n, r.1 ≤ pos + l → rowNorm bCur r ≤ 261 * TargetBounds.A
  hg_pos : 1 ≤ g
  hg_lt : g < 8192
  hz_i : z i = (g : Int)
  hz_hi : ∀ r, i < r → r < s_eff → z r = 0
  -- Exact vector congruence in b0's GS basis for ALL j ≥ pos!
  hvec : ∀ j : Fin n, pos ≤ j.1 →
    gsCoord b0 vRat j =
      (∑ r ∈ Finset.range i, (z r : Rat) * gsMuNat b0 (pos + r) j) +
      (g : Rat) * gsCoord b0 (castRow bCur ⟨pos + i, by have := hpos_l; have := hi_le; omega⟩) j
  -- Row `pos + i` is size-reduced against `b0_0..b0_{pos+i-1}`!
  hred_cur : ∀ j : Fin n, j.1 < pos + i → 2 * |gsCoord b0 (castRow bCur ⟨pos + i, by have := hpos_l; have := hi_le; omega⟩) j| ≤ 1
  -- Exact determinant identity at `pos + i + 1`!
  hdet_cur : (Hex.GramSchmidt.Int.gramDet bCur (pos + i + 1) (by have := hpos_l; have := hi_le; omega) : Rat) * (g : Rat) ^ 2 =
    (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by have := hpos_l; have := hi_le; omega) : Rat) * gsProjNormSq b0 (pos + i) vRat
  -- Every row `r ≤ pos + l` lies in the integer span of `b0[0..pos + l]`!
  blk_span : ∀ r : Fin n, r.1 ≤ pos + l →
    ∃ c : Fin (pos + l + 1) → Int, ∀ col : Fin n,
      (bCur.row r)[col] = ∑ j : Fin (pos + l + 1), c j * (b0.row ⟨j.1, by have := hpos_l; omega⟩)[col]

/-- From `EuclidMathInv` at `i ≥ 1`, deduce `|z (i - 1)| < 3072` AND `|z r| < 2^98` for all `r < i`! -/
theorem EuclidMathInv.z_bounds {n pos s_eff l i g : Nat} {b0 bCur : Hex.Matrix Int n n}
    {vRat : Vector Rat n} {R_sq : Rat} {z : Nat → Int}
    (hind0 : b0.independent) (hred0 : HermiteSVP.W6.CellSafety.PrefixSizeReduced b0 (pos + s_eff))
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff)
    (hratio : ∀ (r : Nat) (hr : r < s_eff), R_sq ≤ 2 ^ 24 * gsNormSq b0 ⟨pos + r, by omega⟩)
    (hshort : gsProjNormSq b0 pos vRat ≤ 2 * R_sq)
    (inv : EuclidMathInv b0 pos s_eff l vRat R_sq i bCur g z) :
    (1 ≤ i → |z (i - 1)| < 12288) ∧
    (∀ r < i, |z r| < 2 ^ 117) := by
  have hi_le := inv.hi_le
  have hc_bd : ∀ (r : Nat) (hr : r < i), |gsCoord b0 vRat ⟨pos + r, by omega⟩| < 8192 := fun r hr => by
    have hgn_pos := gsNormSq_pos hind0 ⟨pos + r, by omega⟩
    have h1 := gsCoord_sq_mul_le_gsProjNormSq hind0 pos vRat ⟨pos + r, by omega⟩ (by dsimp; omega)
    have h2 := hratio r (by omega)
    have hsq : (gsCoord b0 vRat ⟨pos + r, by omega⟩) ^ 2 ≤ 2 ^ 25 := by
      have : (gsCoord b0 vRat ⟨pos + r, by omega⟩) ^ 2 * gsNormSq b0 ⟨pos + r, by omega⟩ ≤
          2 ^ 25 * gsNormSq b0 ⟨pos + r, by omega⟩ := by linarith only [h1, h2, hshort]
      exact le_of_mul_le_mul_right this hgn_pos
    rw [← sq_abs] at hsq
    have h8192 : (2 ^ 25 : Rat) < 8192 ^ 2 := by norm_num
    nlinarith only [hsq, h8192, abs_nonneg (gsCoord b0 vRat ⟨pos + r, by omega⟩)]
  have htri_eq : ∀ (r : Nat) (hr : r < i),
      |(z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) i, (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩| < 12288 := fun r hr => by
    have hv := inv.hvec ⟨pos + r, by omega⟩ (by dsimp; omega)
    have hsum_split : ∑ m ∈ Finset.range i, (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
        (z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) i, (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ := by
      have hsub : Finset.Ico r i ⊆ Finset.range i := fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      rw [← Finset.sum_subset hsub]
      · have hins : Finset.Ico r i = insert r (Finset.Ico (r + 1) i) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), gsMuNat_diag b0 ⟨pos + r, by omega⟩, mul_one]
      · intro m hm1 hm2
        simp only [Finset.mem_range] at hm1; simp only [Finset.mem_Ico, not_and_or, not_le] at hm2
        have hlt : m < r := by omega
        rw [gsMuNat_upper b0 (by omega) ⟨pos + r, by omega⟩ (by dsimp; omega), mul_zero]
    rw [hsum_split] at hv
    have hmu_cur := inv.hred_cur ⟨pos + r, by omega⟩ (by dsimp; omega)
    have hg_le : (g : Rat) ≤ 8191 := by exact_mod_cast (by have := inv.hg_lt; omega : g ≤ 8191)
    have hgc : |(g : Rat) * gsCoord b0 (castRow bCur ⟨pos + i, by omega⟩) ⟨pos + r, by omega⟩| ≤ 8191 / 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
      have h1 : |gsCoord b0 (castRow bCur ⟨pos + i, by omega⟩) ⟨pos + r, by omega⟩| ≤ 1 / 2 := by linarith only [hmu_cur]
      calc _ ≤ 8191 * (1 / 2 : Rat) := mul_le_mul hg_le h1 (abs_nonneg _) (by norm_num)
        _ = 8191 / 2 := by ring
    have hc1 := hc_bd r hr
    have heq2 : (z r : Rat) + ∑ m ∈ Finset.Ico (r + 1) i, (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
        gsCoord b0 vRat ⟨pos + r, by omega⟩ - (g : Rat) * gsCoord b0 (castRow bCur ⟨pos + i, by omega⟩) ⟨pos + r, by omega⟩ := by
      linarith only [hv]
    rw [heq2]
    have hsub_le := abs_sub (gsCoord b0 vRat ⟨pos + r, by omega⟩)
      ((g : Rat) * gsCoord b0 (castRow bCur ⟨pos + i, by omega⟩) ⟨pos + r, by omega⟩)
    linarith only [hsub_le, hc1, hgc]
  have htb := triangular_z_bound (len := i) z
    (fun m r => if hm : m < i then if hr : r < i then gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ else 0 else 0)
    (12288 : Rat) (by norm_num)
    (fun r m hrm hm => by
      have hr : r < i := by omega
      simp only [hm, hr, ↓reduceDIte]
      rw [gsMuNat_eq b0 (by omega : pos + m < n)]
      exact gsMu_abs_le_half_of_prefixSizeReduced hred0 (by dsimp; omega) (by dsimp; omega))
    (fun r hr => by
      have hcongr : ∑ m ∈ Finset.Ico (r + 1) i, (z m : Rat) *
            (if hm : m < i then if hr' : r < i then gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ else 0 else 0) =
          ∑ m ∈ Finset.Ico (r + 1) i, (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ := by
        refine Finset.sum_congr rfl fun m hm => by
          have hm' := Finset.mem_Ico.mp hm; simp only [hm'.2, hr, ↓reduceDIte]
      rw [hcongr]; exact (htri_eq r hr).le)
  refine ⟨fun hi1 => ?_, fun r hr => ?_⟩
  · have hlast := htri_eq (i - 1) (by omega)
    rw [show Finset.Ico (i - 1 + 1) i = ∅ from Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero] at hlast
    exact_mod_cast (show ((|z (i - 1)| : Int) : Rat) < 12288 by rw [Int.cast_abs]; exact hlast)
  · have hbound := htb r hr
    have hp : ((3 : Rat) / 2) ^ (i - 1 - r) ≤ ((3 : Rat) / 2) ^ 175 := three_halves_pow_le (by omega)
    have hlt : |(z r : Rat)| < (2 : Rat) ^ 117 := by
      have h175 := three_halves_pow_175_lt
      calc |(z r : Rat)| ≤ 12288 * ((3 : Rat) / 2) ^ (i - 1 - r) := hbound
        _ ≤ 12288 * ((3 : Rat) / 2) ^ 175 := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ < 12288 * (2 : Rat) ^ 103 := mul_lt_mul_of_pos_left h175 (by norm_num)
        _ < (2 : Rat) ^ 14 * (2 : Rat) ^ 103 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
        _ = (2 : Rat) ^ 117 := by rw [← pow_add]
    exact_mod_cast (show ((|z r| : Int) : Rat) < ((2 : Int) ^ 117 : Rat) by rw [Int.cast_abs]; push_cast; exact hlt)

/-- From `EuclidMathInv` at `i = 0`, we immediately obtain `TargetBounds.Boundary (Core.initial bFinal)`
AND the exact strict determinant decrease! -/
theorem EuclidMathInv.final_boundary {n pos s_eff l g : Nat} {b0 bFinal : Hex.Matrix Int n n}
    {vRat : Vector Rat n} {R_sq : Rat} {z : Nat → Int}
    (inv : EuclidMathInv b0 pos s_eff l vRat R_sq 0 bFinal g z)
    (hrows_lim : ∀ r : Fin n, rowNorm b0 r ≤ TargetBounds.rowLimit) :
    TargetBounds.Boundary (Core.initial bFinal) ∧
    (Hex.GramSchmidt.Int.gramDet bFinal (pos + 1) (by have := inv.hpos_l; omega) : Rat) * (g : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 pos (by have := inv.hpos_l; omega) : Rat) * gsProjNormSq b0 pos vRat := by
  have hvalid := Core.initial_valid bFinal
  have hdAt_eq : dAt (Core.initial bFinal) = detAt bFinal := by
    funext k; unfold dAt detAt
    split_ifs with h1 h2
    · unfold D; exact_mod_cast hvalid.d_eq k h1
    · omega
    · omega
    · rfl
  refine ⟨⟨hvalid, inv.ind, by rw [hdAt_eq]; exact inv.gram, fun r => ?_⟩, by simpa using inv.hdet_cur⟩
  by_cases hrl : r.1 ≤ pos + l
  · have hr := inv.rows r hrl
    have hlim : 261 * TargetBounds.A ≤ TargetBounds.rowLimit := by
      unfold TargetBounds.A TargetBounds.rowLimit
      calc (261 : Int) * (2 : Int) ^ 1098
          ≤ (2 : Int) ^ 11 * (2 : Int) ^ 1098 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
        _ = (2 : Int) ^ 1109 := by rw [← pow_add]
    exact hr.trans hlim
  · change rowNorm bFinal r ≤ TargetBounds.rowLimit
    rw [rowNorm_eq, inv.suf_row r (by omega), ← rowNorm_eq]; exact hrows_lim r

/-! ## Section 5: Initialization, `rrzMathLoop` Safety, & `eu_outer` Step Preservation -/

/-- Exact integer scaled GS coefficient `(D_0(j+1) : Rat) * gsCoord b0 (castVec u) j` as an `Int`
when `u ∈ memLattice b0`. -/
def scaledGsCoord {n : Nat} (b0 : Hex.Matrix Int n n) (u : Vector Int n) (j : Fin n) : Int :=
  ((detAt b0 (j.1 + 1) : Rat) * gsCoord b0 (castVec u) j).num

theorem scaledGsCoord_cast {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    (u : Vector Int n) (hmem : Hex.Matrix.memLattice b0 u) (j : Fin n) :
    (scaledGsCoord b0 u j : Rat) = (detAt b0 (j.1 + 1) : Rat) * gsCoord b0 (castVec u) j := by
  obtain ⟨nu, hnu⟩ := scaled_gsCoord_is_int hind u hmem j
  unfold scaledGsCoord; rw [← hnu, Rat.num_intCast]

theorem memLattice_row {n : Nat} (b : Hex.Matrix Int n n) (r : Fin n) :
    Hex.Matrix.memLattice b (b.row r) := by
  refine ⟨Vector.ofFn fun i => if i = r then (1 : Int) else 0, ?_⟩
  apply Vector.ext; intro col hcol
  change ((Vector.ofFn (n := n) fun i => if i = r then (1 : Int) else 0) * b)[(⟨col, hcol⟩ : Fin n)] = (b.row r)[col]
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq]; unfold dotProduct
  simp only [HexMatrixTheory.vectorEquiv_apply]
  rw [Finset.sum_eq_single r]
  · change (b.col ⟨col, hcol⟩)[r] * (Vector.ofFn _)[r.1] = (b.row r)[col]
    rw [Vector.getElem_ofFn, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one, Hex.Matrix.getElem_col, ← Hex.Matrix.getElem_row]; rfl
  · intro i _ hir
    change (b.col ⟨col, hcol⟩)[i] * (Vector.ofFn _)[i.1] = 0
    rw [Vector.getElem_ofFn, if_neg hir, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem memLattice_vecSubMul {n : Nat} {b0 : Hex.Matrix Int n n} {u : Vector Int n}
    (hu : Hex.Matrix.memLattice b0 u) (j : Fin n) (q : Int) :
    Hex.Matrix.memLattice b0 (vecSubMul u q (b0.row j)) := by
  obtain ⟨cu, hcu⟩ := hu
  refine ⟨Vector.ofFn fun i => cu[i] - if i = j then q else 0, ?_⟩
  apply Vector.ext; intro col hcol
  change ((Vector.ofFn (n := n) fun i => cu[i] - if i = j then q else 0) * b0)[(⟨col, hcol⟩ : Fin n)] = (vecSubMul u q (b0.row j))[col]
  have he := congrArg (fun x : Vector Int n => x[col]) hcu
  change (cu * b0)[(⟨col, hcol⟩ : Fin n)] = u[col] at he
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he ⊢
  unfold dotProduct at he ⊢
  simp only [HexMatrixTheory.vectorEquiv_apply] at he ⊢
  simp only [vecSubMul, Vector.getElem_ofFn]
  change ∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * (Vector.ofFn fun i => cu[i] - if i = j then q else 0)[i] =
    u[col] - q * (b0.row j)[col]
  rw [← he]
  have hsub : ∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * (cu[i] - if i = j then q else 0) =
      (∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * cu[i]) -
      (∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * (if i = j then q else 0)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hsing : ∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * (if i = j then q else 0) = q * (b0.row j)[col] := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Hex.Matrix.getElem_col, ← Hex.Matrix.getElem_row, mul_comm]; rfl
    · intro i _ hij; rw [if_neg hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  convert hsub.trans (by rw [hsing]) using 1
  refine Finset.sum_congr rfl fun i _ => by change _ * (Vector.ofFn _)[i.1] = _; rw [Vector.getElem_ofFn]

/-- Row-matrix version of `rrzMathLoop` applying `rowSub` sequentially on row `row` for `j = cnt - 1` down to `0`. -/
def rrzMatLoop {n : Nat} (b0 : Hex.Matrix Int n n) (row : Nat) :
    Nat → Hex.Matrix Int n n → Hex.Matrix Int n n
  | 0, b => b
  | j + 1, b =>
    if hj : j < n then
      if hr : row < n then
        let D := detAt b0 (j + 1)
        let nu := scaledGsCoord b0 (b.row ⟨row, hr⟩) ⟨j, hj⟩
        let q := nearestQuot nu D
        let b' := if q = 0 then b else rowSub b row j q
        rrzMatLoop b0 row j b'
      else b
    else b

/-- `rrzMatLoop` preserves `independent`, `memLattice`, ALL `gramDet`, all rows `≠ row`,
and updates row `row` identically to `(rrzMathLoop b0 pos g_val cnt (b.row row, z)).1`! -/
theorem rrzMatLoop_props {n : Nat} {b0 b : Hex.Matrix Int n n} {row cnt pos g_val : Nat}
    (hind : b.independent) (hrow : row < n) (hcnt : cnt ≤ row)
    (hpref : ∀ i : Fin n, i.1 < cnt → b.row i = b0.row i) (z : Nat → Int) :
    let b' := rrzMatLoop b0 row cnt b
    b'.independent ∧
    (∀ v, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v) ∧
    (∀ k (hk : k ≤ n), Hex.GramSchmidt.Int.gramDet b' k hk = Hex.GramSchmidt.Int.gramDet b k hk) ∧
    (∀ i : Fin n, i.1 ≠ row → b'.row i = b.row i) ∧
    b'.row ⟨row, hrow⟩ = (rrzMathLoop b0 pos g_val cnt (b.row ⟨row, hrow⟩, z)).1 := by
  induction cnt generalizing b z with
  | zero => exact ⟨hind, fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | succ j ih =>
    have hj : j < n := by omega
    dsimp only [rrzMatLoop, rrzMathLoop]
    simp only [dif_pos hj, dif_pos hrow]
    set D := detAt b0 (j + 1)
    set nu := scaledGsCoord b0 (b.row ⟨row, hrow⟩) ⟨j, hj⟩
    set q := nearestQuot nu D
    have hnu_eq : ((D : Rat) * gsCoord b0 (castVec (b.row ⟨row, hrow⟩)) ⟨j, hj⟩).num = nu := rfl
    rw [hnu_eq]
    let z' : Nat → Int := if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
    by_cases hq : q = 0
    · rw [if_pos hq, if_pos hq, if_neg (by intro h; exact h.1 hq)]
      exact ih hind (by omega) (fun i hi => hpref i (by omega)) z
    · rw [if_neg hq, if_neg hq]
      obtain ⟨hind1, hmem1, hdet1⟩ := rowSub_unimodular (b := b) (by omega : j < row) hrow q hind
      have hrow1 : (rowSub b row j q).row ⟨row, hrow⟩ = vecSubMul (b.row ⟨row, hrow⟩) q (b0.row ⟨j, hj⟩) := by
        apply Vector.ext; intro c hc
        change ((rowSub b row j q).row ⟨row, hrow⟩)[(⟨c, hc⟩ : Fin n)] = (vecSubMul (b.row ⟨row, hrow⟩) q (b0.row ⟨j, hj⟩))[c]
        rw [rowSub_row_self b (by omega) hrow q ⟨c, hc⟩]
        simp only [vecSubMul, Vector.getElem_ofFn]; rw [hpref ⟨j, hj⟩ (by dsimp; omega)]
      have hpref1 : ∀ i : Fin n, i.1 < j → (rowSub b row j q).row i = b0.row i := fun i hi => by
        rw [rowSub_row_other b q i (by omega)]; exact hpref i (by omega)
      obtain ⟨hind2, hmem2, hdet2, hoth2, hself2⟩ := ih hind1 (by omega) hpref1 z'
      refine ⟨hind2, fun v => (hmem2 v).trans (hmem1 v), fun k hk => (hdet2 k hk).trans (hdet1 k hk),
        fun i hi => (hoth2 i hi).trans (rowSub_row_other b q i hi), ?_⟩
      rw [hself2, hrow1]

/-- `rrzMatLoop` preserves integer span inside `b0[0..bound]` whenever `cnt ≤ row ≤ bound < n`! -/
theorem rrzMatLoop_preserves_span {n bound row cnt : Nat} {b0 b : Hex.Matrix Int n n}
    (hb_lt : bound < n) (hrow : row ≤ bound) (hcnt : cnt ≤ row)
    (hpref : ∀ i : Fin n, i.1 < cnt → b.row i = b0.row i)
    (hspan : ∀ r : Fin n, r.1 ≤ bound →
      ∃ c : Fin (bound + 1) → Int, ∀ col : Fin n,
        (b.row r)[col] = ∑ j : Fin (bound + 1), c j * (b0.row ⟨j.1, by omega⟩)[col]) :
    ∀ r : Fin n, r.1 ≤ bound →
      ∃ c : Fin (bound + 1) → Int, ∀ col : Fin n,
        ((rrzMatLoop b0 row cnt b).row r)[col] = ∑ j : Fin (bound + 1), c j * (b0.row ⟨j.1, by omega⟩)[col] := by
  induction cnt generalizing b with
  | zero => exact hspan
  | succ j ih =>
    have hj : j < n := by omega
    have hrow_lt : row < n := by omega
    dsimp only [rrzMatLoop]
    rw [dif_pos hj, dif_pos hrow_lt]
    set q := nearestQuot (scaledGsCoord b0 (b.row ⟨row, hrow_lt⟩) ⟨j, hj⟩) (detAt b0 (j + 1))
    by_cases hq : q = 0
    · rw [if_pos hq]
      exact ih (by omega) (fun i hi => hpref i (by omega)) hspan
    · rw [if_neg hq]
      refine ih (by omega) (fun i hi => by rw [rowSub_row_other b q i (by omega)]; exact hpref i (by omega)) ?_
      intro r hr
      by_cases hrr : r.1 = row
      · obtain ⟨c0, hc0⟩ := hspan ⟨row, hrow_lt⟩ hrow
        refine ⟨fun u => c0 u - if u.1 = j then q else 0, fun col => ?_⟩
        have hreq : r = ⟨row, hrow_lt⟩ := Fin.ext hrr
        rw [hreq, rowSub_row_self b (by omega) hrow_lt q col, hpref ⟨j, hj⟩ (by dsimp; omega), hc0 col]
        have hsub : ∑ u : Fin (bound + 1), (c0 u - if u.1 = j then q else 0) * (b0.row ⟨u.1, by omega⟩)[col] =
            (∑ u : Fin (bound + 1), c0 u * (b0.row ⟨u.1, by omega⟩)[col]) -
            (∑ u : Fin (bound + 1), (if u.1 = j then q else 0) * (b0.row ⟨u.1, by omega⟩)[col]) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        have hsing : ∑ u : Fin (bound + 1), (if u.1 = j then q else 0) * (b0.row ⟨u.1, by omega⟩)[col] =
            q * (b0.row ⟨j, hj⟩)[col] := by
          rw [Finset.sum_eq_single ⟨j, by omega⟩]
          · simp
          · intro u _ hne; have hne' : u.1 ≠ j := fun h => hne (Fin.ext h); simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsub, hsing]
      · rw [rowSub_row_other b q r hrr]; exact hspan r hr

/-- Pure step-safety predicate for `rrzMathLoop` (maps 1-to-1 onto `RrzLoopSafe` in `W6ExecEuclid.lean`!). -/
def RrzMathSafe {n : Nat} (b0 : Hex.Matrix Int n n) (pos g_val : Nat) :
    Nat → Vector Int n → (Nat → Int) → Prop
  | 0, _, _ => True
  | j + 1, u, z =>
    if hj : j < n then
      let D := detAt b0 (j + 1)
      let nu := scaledGsCoord b0 u ⟨j, hj⟩
      let q := nearestQuot nu D
      let u' := if q = 0 then u else vecSubMul u q (b0.row ⟨j, hj⟩)
      let z' := if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
      0 < D ∧
      |nu| < (2 : Int) ^ (32 * 52737) ∧
      |D| < (2 : Int) ^ (32 * 35137) ∧
      |q| < (2 : Int) ^ (32 * 64) ∧
      (q ≠ 0 →
        (g_val ≠ 0 → pos ≤ j →
          j - pos < 192 ∧ |q| < 2 ^ 126 ∧ |q * (g_val : Int)| < 2 ^ 127 ∧
          |z (j - pos) + (g_val : Int) * q| < 2 ^ 127) ∧
        (∀ c : Fin n, |u[c]| < (2 : Int) ^ (32 * 17618) ∧ |(b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ (32 * 19) ∧
          |u[c] - q * (b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ (32 * 17618)) ∧
        (∀ r (hr : r < j), |scaledGsCoord b0 u ⟨r, by omega⟩| < (2 : Int) ^ (32 * 52737) ∧
          |scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, by omega⟩| < (2 : Int) ^ (32 * 35137) ∧
          |scaledGsCoord b0 u ⟨r, by omega⟩ - q * scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, by omega⟩| < (2 : Int) ^ (32 * 52737)) ∧
        |nu - q * D| < (2 : Int) ^ (32 * 52737)) ∧
      RrzMathSafe b0 pos g_val j u' z'
    else True

private theorem pow2_1098_1024_lt_35137 : (2 : Int) ^ (1098 * 1024) < (2 : Int) ^ (32 * 35137) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1098_1024_1039_lt_52737 : (2 : Int) ^ (1098 * 1024 + 1039) < (2 : Int) ^ (32 * 52737) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1098_1024_1040_lt_52737 : (2 : Int) ^ (1098 * 1024 + 1040) < (2 : Int) ^ (32 * 52737) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1098_1024_lt_52737 : (2 : Int) ^ (1098 * 1024) < (2 : Int) ^ (32 * 52737) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1039_lt_64 : (2 : Int) ^ 1039 < (2 : Int) ^ (32 * 64) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1600_lt_17618 : (2 : Int) ^ 1600 < (2 : Int) ^ (32 * 17618) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_1601_lt_17618 : (2 : Int) ^ 1601 < (2 : Int) ^ (32 * 17618) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_555_lt_19 : (2 : Int) ^ 555 < (2 : Int) ^ (32 * 19) :=
  pow_lt_pow_right₀ (by norm_num) (by omega)
private theorem pow2_24000_1098_1024_lt_35137 :
    (24000 : Int) * (2 : Int) ^ (1098 * 1024) < (2 : Int) ^ (32 * 35137) := by
  calc (24000 : Int) * (2 : Int) ^ (1098 * 1024)
      < (2 : Int) ^ 15 * (2 : Int) ^ (1098 * 1024) := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
    _ = (2 : Int) ^ (15 + 1098 * 1024) := (pow_add (2 : Int) 15 (1098 * 1024)).symm
    _ < (2 : Int) ^ (32 * 35137) := pow_lt_pow_right₀ (by norm_num) (by decide)

/-- Master safety & postcondition theorem for `rrzMathLoop` (`cnt = k_lim` down to `0`)! -/
theorem rrzMathLoop_safe_and_post {n pos g_val k_lim cnt : Nat} {b0 : Hex.Matrix Int n n}
    (hn : n ≤ 1024) (hind0 : b0.independent) (hred0 : HermiteSVP.W6.CellSafety.PrefixSizeReduced b0 k_lim)
    (hgram0 : TargetBounds.GramGrowth n (detAt b0))
    (hrows0 : ∀ r : Fin n, r.1 < k_lim → rowNorm b0 r ≤ 261 * TargetBounds.A)
    (hk : k_lim ≤ n) (hcnt : cnt ≤ k_lim) (hpos : pos ≤ k_lim) (hkpos : k_lim - pos < 175) (hg : g_val < 8192)
    (u : Vector Int n) (hmem : Hex.Matrix.memLattice b0 u) (z : Nat → Int)
    (M0 : Rat) (hM0 : 0 ≤ M0) (hM0_le : M0 ≤ 24576)
    (hlo : ∀ j : Fin n, j.1 < cnt → |gsCoord b0 (castVec u) j| ≤ ((3 : Rat) / 2) ^ (k_lim - cnt) * (M0 + 1) - 1)
    (hmid : ∀ j : Fin n, cnt ≤ j.1 → j.1 < k_lim → 2 * |gsCoord b0 (castVec u) j| ≤ 1)
    (htail : gsProjNormSq b0 k_lim (castVec u) ≤ 5 * (TargetBounds.A : Rat))
    -- Optional z congruence when g_val ≠ 0
    (vRat : Vector Rat n)
    (hv_bd : ∀ (r : Nat) (hr : r < k_lim - pos), |gsCoord b0 vRat ⟨pos + r, by omega⟩| < 8192)
    (hz_eq : g_val ≠ 0 → ∀ (r : Nat) (hr : r < k_lim - pos),
      gsCoord b0 vRat ⟨pos + r, by omega⟩ =
        (z r : Rat) +
        (∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩) +
        (g_val : Rat) * gsCoord b0 (castVec u) ⟨pos + r, by omega⟩)
    (hz_lo_bd : g_val ≠ 0 → ∀ r, r < cnt - pos → |z r| < (2 : Int) ^ 117) :
    let res := rrzMathLoop b0 pos g_val cnt (u, z)
    RrzMathSafe b0 pos g_val cnt u z ∧
    Hex.Matrix.memLattice b0 res.1 ∧
    (∀ j : Fin n, j.1 < k_lim → 2 * |gsCoord b0 (castVec res.1) j| ≤ 1) ∧
    (∀ j : Fin n, k_lim ≤ j.1 → gsCoord b0 (castVec res.1) j = gsCoord b0 (castVec u) j) ∧
    res.1.normSq ≤ 261 * TargetBounds.A ∧
    (∀ c : Fin n, |res.1[c]| < (2 : Int) ^ (32 * 19)) ∧
    (∀ r : Fin n, r.1 < k_lim → |scaledGsCoord b0 res.1 r| < (2 : Int) ^ (32 * 35137)) ∧
    (g_val ≠ 0 → ∀ (r : Nat) (hr : r < k_lim - pos),
      gsCoord b0 vRat ⟨pos + r, by omega⟩ =
        (res.2 r : Rat) +
        (∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (res.2 m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩) +
        (g_val : Rat) * gsCoord b0 (castVec res.1) ⟨pos + r, by omega⟩) ∧
    (∀ r, k_lim - pos ≤ r → res.2 r = z r) := by
  have hdet_pow : ∀ m (hm : m ≤ n), detAt b0 m ≤ (2 : Int) ^ (1098 * 1024) := fun m hm => by
    have hp := hgram0.power m hm
    have hm1024 : m ≤ 1024 := le_trans hm hn
    calc detAt b0 m ≤ TargetBounds.A ^ m := hp
      _ ≤ TargetBounds.A ^ 1024 := pow_le_pow_right₀ (by unfold TargetBounds.A; exact one_le_pow₀ (by norm_num)) hm1024
      _ = (2 : Int) ^ (1098 * 1024) := by unfold TargetBounds.A; rw [← pow_mul]
  induction cnt generalizing u z with
  | zero =>
    have hnormR : (u.normSq : Rat) ≤ 261 * (TargetBounds.A : Rat) := by
      have h1 := normSq_le_of_gsCoords hind0 hgram0 u hmem 0 k_lim (Nat.zero_le _) hk 0 le_rfl
        (fun _ h => absurd h (Nat.not_lt_zero _)) (fun j _ hj => hmid j (Nat.zero_le _) hj) 5 htail
      have hkl : (k_lim : Rat) / 4 ≤ 256 := by
        have h1024 : (k_lim : Rat) ≤ 1024 := by exact_mod_cast (le_trans hk hn)
        linarith only [h1024]
      have hA : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
      simp only [Nat.cast_zero, zero_mul, zero_add] at h1
      calc (u.normSq : Rat) ≤ ((k_lim : Rat) / 4 + 5) * (TargetBounds.A : Rat) := by simpa using h1
        _ ≤ (256 + 5) * (TargetBounds.A : Rat) := mul_le_mul_of_nonneg_right (by linarith only [hkl]) hA
        _ = 261 * (TargetBounds.A : Rat) := by ring
    have hnormI : u.normSq ≤ 261 * TargetBounds.A := by exact_mod_cast hnormR
    refine ⟨trivial, hmem, fun j hj => hmid j (Nat.zero_le _) hj, fun _ _ => rfl, hnormI,
      fun c => ?_, fun r hr => ?_, hz_eq, fun _ _ => rfl⟩
    · have hsq := (entry_sq_le_normSq u c).trans hnormI
      have hlt : 261 * TargetBounds.A < ((2 : Int) ^ (32 * 19)) ^ 2 := by
        unfold TargetBounds.A
        calc (261 : Int) * (2 : Int) ^ 1098
            < (2 : Int) ^ 12 * (2 : Int) ^ 1098 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
          _ = (2 : Int) ^ 1110 := by rw [← pow_add]
          _ < (2 : Int) ^ (32 * 19 * 2) := pow_lt_pow_right₀ (by norm_num) (by decide)
          _ = ((2 : Int) ^ (32 * 19)) ^ 2 := by rw [pow_mul]
      have hsq2 : |u[c]| ^ 2 < ((2 : Int) ^ (32 * 19)) ^ 2 := by rw [sq_abs]; exact lt_of_le_of_lt hsq hlt
      have hpos : (0 : Int) < (2 : Int) ^ (32 * 19) := pow_pos (by norm_num) _
      by_contra hge; push_neg at hge
      have := mul_le_mul hge hge hpos.le (abs_nonneg u[c]); rw [← sq, ← sq] at this; exact not_le_of_gt hsq2 this
    · have hcast := scaledGsCoord_cast hind0 u hmem r
      have hr1_le : r.1 + 1 ≤ n := r.isLt
      have hD_pos := detAt_pos hind0 (r.1 + 1) hr1_le
      have hD_le := hdet_pow (r.1 + 1) hr1_le
      have hm := hmid r (Nat.zero_le _) hr
      have habsR : ((|scaledGsCoord b0 u r| : Int) : Rat) ≤ (detAt b0 (r.1 + 1) : Rat) / 2 := by
        rw [Int.cast_abs, hcast, abs_mul, abs_of_pos (by exact_mod_cast hD_pos)]
        have hhalf : |gsCoord b0 (castVec u) r| ≤ 1 / 2 := by linarith only [hm]
        nlinarith only [hhalf, show (0 : Rat) ≤ (detAt b0 (r.1 + 1) : Rat) by exact_mod_cast hD_pos.le]
      have habsI : |scaledGsCoord b0 u r| ≤ detAt b0 (r.1 + 1) := by
        have : ((|scaledGsCoord b0 u r| : Int) : Rat) ≤ (detAt b0 (r.1 + 1) : Rat) := by
          linarith only [habsR, show (0 : Rat) ≤ (detAt b0 (r.1 + 1) : Rat) by exact_mod_cast hD_pos.le]
        exact_mod_cast this
      exact lt_of_le_of_lt (habsI.trans hD_le) pow2_1098_1024_lt_35137
  | succ j ih =>
    have hj : j < n := by omega
    have hj1_le : j + 1 ≤ n := by omega
    simp only [rrzMathLoop, RrzMathSafe, hj, ↓reduceDIte]
    set D := detAt b0 (j + 1)
    set nu := scaledGsCoord b0 u ⟨j, hj⟩
    set q := nearestQuot nu D
    let u' := if q = 0 then u else vecSubMul u q (b0.row ⟨j, hj⟩)
    let z' := if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
    have hD_pos : 0 < D := detAt_pos hind0 (j + 1) hj1_le
    -- Current coordinate bound `B = (3/2)^t * (M0 + 1) - 1` (`t = k_lim - (j + 1)`)
    set t := k_lim - (j + 1)
    set B : Rat := ((3 : Rat) / 2) ^ t * (M0 + 1) - 1
    have hB_nn : 0 ≤ B := by
      have h1 : (1 : Rat) ≤ ((3 : Rat) / 2) ^ t := one_le_pow₀ (by norm_num)
      have h2 : (1 : Rat) ≤ M0 + 1 := by linarith only [hM0]
      dsimp only [B]; nlinarith only [h1, h2]
    have hmu_j : |gsCoord b0 (castVec u) ⟨j, hj⟩| ≤ B := hlo ⟨j, hj⟩ (by dsimp; omega)
    have hnu_cast : (nu : Rat) = (D : Rat) * gsCoord b0 (castVec u) ⟨j, hj⟩ := scaledGsCoord_cast hind0 u hmem ⟨j, hj⟩
    have hnu_div : (nu : Rat) / (D : Rat) = gsCoord b0 (castVec u) ⟨j, hj⟩ := by
      rw [hnu_cast, mul_div_cancel_left₀ _ (ne_of_gt (by exact_mod_cast hD_pos : (0 : Rat) < (D : Rat)))]
    have hq_rat : |(q : Rat)| ≤ B + 1 / 2 := nearestQuot_abs_le hD_pos hB_nn (by rw [hnu_div]; exact hmu_j)
    -- Coordinate updates on `u'` (ZERO huge-power hypotheses in context!)
    have hu'_mem : Hex.Matrix.memLattice b0 u' := by
      dsimp only [u']; split_ifs
      · exact hmem
      · exact memLattice_vecSubMul hmem ⟨j, hj⟩ q
    have hu'_coord : ∀ r : Fin n,
        gsCoord b0 (castVec u') r = gsCoord b0 (castVec u) r - (q : Rat) * gsMu b0 ⟨j, hj⟩ r := fun r => by
      dsimp only [u']; split_ifs with hq0
      · rw [hq0, Int.cast_zero, zero_mul, sub_zero]
      · exact gsCoord_vecSubMul hind0 u ⟨j, hj⟩ q r
    have hlo' : ∀ r : Fin n, r.1 < j →
        |gsCoord b0 (castVec u') r| ≤ ((3 : Rat) / 2) ^ (k_lim - j) * (M0 + 1) - 1 := fun r hr => by
      rw [hu'_coord r]
      have hr1 := hlo r (by omega)
      have hmu_jr := gsMu_abs_le_half_of_prefixSizeReduced hred0 (i := ⟨j, hj⟩) (by dsimp; omega) (by dsimp; omega)
      have htri : |gsCoord b0 (castVec u) r - (q : Rat) * gsMu b0 ⟨j, hj⟩ r| ≤
          |gsCoord b0 (castVec u) r| + |(q : Rat)| * |gsMu b0 ⟨j, hj⟩ r| := by
        have := abs_sub (gsCoord b0 (castVec u) r) ((q : Rat) * gsMu b0 ⟨j, hj⟩ r)
        rw [abs_mul] at this; exact this
      have hmul : |(q : Rat)| * |gsMu b0 ⟨j, hj⟩ r| ≤ (B + 1 / 2) * (1 / 2 : Rat) :=
        mul_le_mul hq_rat (by linarith only [hmu_jr]) (abs_nonneg _) (by linarith only [hB_nn])
      have hpow_succ : ((3 : Rat) / 2) ^ (k_lim - j) = ((3 : Rat) / 2) * ((3 : Rat) / 2) ^ t := by
        rw [show k_lim - j = t + 1 by omega, pow_succ']
      rw [hpow_succ]; dsimp only [B] at hr1 hmul ⊢; linarith only [htri, hr1, hmul]
    have hmid' : ∀ r : Fin n, j ≤ r.1 → r.1 < k_lim → 2 * |gsCoord b0 (castVec u') r| ≤ 1 := fun r hr1 hr2 => by
      rw [hu'_coord r]
      by_cases hrj : r.1 = j
      · have hreq : r = ⟨j, hj⟩ := Fin.ext hrj
        subst hreq
        rw [gsMu, Hex.GramSchmidt.Int.coeffs_diag b0 j hj, mul_one]
        have hDposR : (0 : Rat) < (D : Rat) := by exact_mod_cast hD_pos
        have h1 : (2 : Rat) * |(nu : Rat) - (q : Rat) * (D : Rat)| ≤ (D : Rat) := by
          exact_mod_cast nearestQuot_centered hD_pos
        have heq : gsCoord b0 (castVec u) ⟨j, hj⟩ - (q : Rat) = ((nu : Rat) - (q : Rat) * (D : Rat)) / (D : Rat) := by
          rw [← hnu_div]; field_simp [ne_of_gt hDposR]
        rw [heq, abs_div, abs_of_pos hDposR]
        have hdiv := (div_le_iff₀ hDposR).mpr (by linarith only [h1] : |(nu : Rat) - (q : Rat) * (D : Rat)| ≤ (1 / 2 : Rat) * (D : Rat))
        linarith only [hdiv]
      · rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 j r.1 hj r.isLt (by omega), mul_zero, sub_zero]
        exact hmid r (by omega) hr2
    have htail_eq : ∀ r : Fin n, k_lim ≤ r.1 → gsCoord b0 (castVec u') r = gsCoord b0 (castVec u) r := fun r hr => by
      rw [hu'_coord r, gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 j r.1 hj r.isLt (by omega), mul_zero, sub_zero]
    have htail' : gsProjNormSq b0 k_lim (castVec u') ≤ 5 * (TargetBounds.A : Rat) := by
      have heq : gsProjNormSq b0 k_lim (castVec u') = gsProjNormSq b0 k_lim (castVec u) := by
        unfold gsProjNormSq; refine Finset.sum_congr rfl fun r hr => ?_
        rw [htail_eq r (Finset.mem_filter.mp hr).2]
      rw [heq]; exact htail
    -- z congruence preserved!
    have hz_eq' : g_val ≠ 0 → ∀ (r : Nat) (hr : r < k_lim - pos),
        gsCoord b0 vRat ⟨pos + r, by omega⟩ =
          (z' r : Rat) +
          (∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩) +
          (g_val : Rat) * gsCoord b0 (castVec u') ⟨pos + r, by omega⟩ := fun hg0 r hr => by
      have hold := hz_eq hg0 r hr
      rw [hu'_coord ⟨pos + r, by omega⟩]
      by_cases hcond : q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j
      · have hz'_def : ∀ idx, z' idx = if idx = j - pos then z (j - pos) + (g_val : Int) * q else z idx := fun idx => by
          by_cases h : idx = j - pos
          · subst h; simp only [z', if_pos hcond, Function.update_self, ↓reduceIte]
          · simp only [z', if_pos hcond, Function.update_of_ne h, if_neg h]
        by_cases hr1 : pos + r < j
        · have hne_r : r ≠ j - pos := by omega
          have hmem_jp : j - pos ∈ Finset.Ico (r + 1) (k_lim - pos) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hsum_diff : ∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
              (∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩) +
              ((g_val : Rat) * (q : Rat)) * gsMu b0 ⟨j, hj⟩ ⟨pos + r, by omega⟩ := by
            rw [← Finset.add_sum_erase _ _ hmem_jp, ← Finset.add_sum_erase _ (fun m => (z m : Rat) * _) hmem_jp]
            have her : ∑ m ∈ (Finset.Ico (r + 1) (k_lim - pos)).erase (j - pos), (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
                ∑ m ∈ (Finset.Ico (r + 1) (k_lim - pos)).erase (j - pos), (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ :=
              Finset.sum_congr rfl fun m hm => by rw [hz'_def m, if_neg (Finset.ne_of_mem_erase hm)]
            rw [her, hz'_def (j - pos), if_pos rfl, gsMuNat_eq b0 (by omega), show (⟨pos + (j - pos), by omega⟩ : Fin n) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)]; push_cast; ring
          rw [hz'_def r, if_neg hne_r, hsum_diff]; linarith only [hold]
        · by_cases hr2 : pos + r = j
          · have hreq : r = j - pos := by omega
            have hfeq : (⟨pos + r, by omega⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
            have hsum_eq : ∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
                ∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ :=
              Finset.sum_congr rfl fun m hm => by
                have := Finset.mem_Ico.mp hm; rw [hz'_def m, if_neg (by omega)]
            rw [hz'_def r, if_pos hreq, hsum_eq, hfeq, gsMu, Hex.GramSchmidt.Int.coeffs_diag b0 j hj, mul_one, ← hreq]
            push_cast; linarith only [hfeq ▸ hold]
          · have hsum_eq : ∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
                ∑ m ∈ Finset.Ico (r + 1) (k_lim - pos), (z m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ :=
              Finset.sum_congr rfl fun m hm => by
                have := Finset.mem_Ico.mp hm; rw [hz'_def m, if_neg (by omega)]
            rw [hz'_def r, if_neg (by omega), hsum_eq, gsMu,
              Hex.GramSchmidt.Int.coeffs_upper b0 j (pos + r) hj (by omega) (by omega), mul_zero, sub_zero]
            exact hold
      · have hz'_eq : z' = z := if_neg hcond
        rw [hz'_eq]
        by_cases hq0 : q = 0
        · rw [hq0, Int.cast_zero, zero_mul, sub_zero]; exact hold
        · have hjlt : j < pos := by omega
          rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 j (pos + r) hj (by omega) (by omega), mul_zero, sub_zero]
          exact hold
    have hz_lo_bd' : g_val ≠ 0 → ∀ r, r < j - pos → |z' r| < (2 : Int) ^ 117 := fun hg0 r hr => by
      have hzeq : z' r = z r := by
        dsimp only [z']; split_ifs with hc
        · exact Function.update_of_ne (by omega) _ _
        · rfl
      rw [hzeq]; exact hz_lo_bd hg0 r (by omega)
    -- Apply IH to `(u', z')` BEFORE introducing ANY huge-power bounds into context!
    obtain ⟨hsafe_rec, hmem_fin, hred_fin, htail_fin, hnorm_fin, hcb_fin, hnu_fin, hz_fin, hz_hi_fin⟩ :=
      ih (by omega) u' hu'_mem z' hlo' hmid' htail' hv_bd hz_eq' hz_lo_bd'
    have hz_hi_step : ∀ r, k_lim - pos ≤ r → z' r = z r := fun r hr => by
      dsimp only [z']; split_ifs with hc
      · exact Function.update_of_ne (by omega) _ _
      · rfl
    -- Now prove the `j ≥ pos` small-coordinate safety branch (still ZERO huge powers in context!)
    have hstep_z : q ≠ 0 → g_val ≠ 0 → pos ≤ j →
        j - pos < 192 ∧ |q| < 2 ^ 126 ∧ |q * (g_val : Int)| < 2 ^ 127 ∧
        |z (j - pos) + (g_val : Int) * q| < 2 ^ 127 := fun hq_ne hg0 hpos_le => by
      have hz'_jp : z' (j - pos) = z (j - pos) + (g_val : Int) * q := by
        have hc : q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j := ⟨hq_ne, hg0, hpos_le⟩
        simp only [z', if_pos hc, Function.update_self]
      have hz'_bd : |z' (j - pos)| < (2 : Int) ^ 117 := by
        let len := k_lim - j
        have htb := triangular_z_bound (len := len)
          (fun a => z' (j - pos + a))
          (fun a b => if ha : j + a < n then if hb : j + b < n then gsMu b0 ⟨j + a, ha⟩ ⟨j + b, hb⟩ else 0 else 0)
          (12288 : Rat) (by norm_num)
          (fun a b hab hb => by
            simp only [show j + b < n by omega, show j + a < n by omega, ↓reduceDIte]
            exact gsMu_abs_le_half_of_prefixSizeReduced hred0 (by dsimp; omega) (by dsimp; omega))
          (fun a ha => by
            have h1 := hz_eq' hg0 (j - pos + a) (by omega)
            have hmu_u' := hmid' ⟨pos + (j - pos + a), by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have hv1 := hv_bd (j - pos + a) (by omega)
            have hg_le : (g_val : Rat) ≤ 8191 := by exact_mod_cast (by omega : g_val ≤ 8191)
            have hgu : |(g_val : Rat) * gsCoord b0 (castVec u') ⟨pos + (j - pos + a), by omega⟩| ≤ 8191 / 2 := by
              rw [abs_mul, show |(g_val : Rat)| = (g_val : Rat) from abs_of_nonneg (Nat.cast_nonneg g_val)]
              have hhalf : |gsCoord b0 (castVec u') ⟨pos + (j - pos + a), by omega⟩| ≤ 1 / 2 := by linarith only [hmu_u']
              calc _ ≤ 8191 * (1 / 2 : Rat) := mul_le_mul hg_le hhalf (abs_nonneg _) (by norm_num)
                _ = 8191 / 2 := by ring
            have hsum_eq : ∑ m ∈ Finset.Ico (a + 1) len, (z' (j - pos + m) : Rat) *
                  (if hm : j + m < n then if ha' : j + a < n then gsMu b0 ⟨j + m, hm⟩ ⟨j + a, ha'⟩ else 0 else 0) =
                ∑ m ∈ Finset.Ico (j - pos + a + 1) (k_lim - pos), (z' m : Rat) *
                  gsMuNat b0 (pos + m) ⟨pos + (j - pos + a), by omega⟩ := by
              refine Finset.sum_bij (fun m _ => j - pos + m)
                (fun m hm => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega))
                (fun x _ y _ hxy => by omega)
                (fun m hm => ⟨m - (j - pos), Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega), by have := Finset.mem_Ico.mp hm; omega⟩)
                (fun m hm => by
                  have hm' := Finset.mem_Ico.mp hm
                  simp only [show j + m < n by omega, show j + a < n by omega, ↓reduceDIte]
                  rw [gsMuNat_eq b0 (by omega : pos + (j - pos + m) < n)]
                  congr 1; congr 1 <;> (apply Fin.ext; dsimp; omega))
            rw [hsum_eq]
            have heq2 : (z' (j - pos + a) : Rat) + ∑ m ∈ Finset.Ico (j - pos + a + 1) (k_lim - pos),
                  (z' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + (j - pos + a), by omega⟩ =
                gsCoord b0 vRat ⟨pos + (j - pos + a), by omega⟩ -
                  (g_val : Rat) * gsCoord b0 (castVec u') ⟨pos + (j - pos + a), by omega⟩ := by linarith only [h1]
            rw [heq2]
            have hsub := abs_sub (gsCoord b0 vRat ⟨pos + (j - pos + a), by omega⟩)
              ((g_val : Rat) * gsCoord b0 (castVec u') ⟨pos + (j - pos + a), by omega⟩)
            linarith only [hsub, hv1, hgu])
        have h0 := htb 0 (by omega)
        simp only [Nat.add_zero, Nat.sub_zero] at h0
        have hp := three_halves_pow_le (t := len - 1) (m := 175) (by omega)
        have h175 := three_halves_pow_175_lt
        have hR : ((|z' (j - pos)| : Int) : Rat) < ((2 : Int) ^ 117 : Rat) := by
          rw [Int.cast_abs]; push_cast
          calc |(z' (j - pos) : Rat)| ≤ 12288 * ((3 : Rat) / 2) ^ (len - 1) := h0
            _ ≤ 12288 * ((3 : Rat) / 2) ^ 175 := mul_le_mul_of_nonneg_left hp (by norm_num)
            _ < 12288 * (2 : Rat) ^ 103 := mul_lt_mul_of_pos_left h175 (by norm_num)
            _ < (2 : Rat) ^ 14 * (2 : Rat) ^ 103 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
            _ = (2 : Rat) ^ 117 := by rw [← pow_add]
        exact_mod_cast hR
      have hz_old_bd : |z (j - pos)| < (2 : Int) ^ 117 := hz_lo_bd hg0 (j - pos) (by omega)
      have hqg_eq : q * (g_val : Int) = z' (j - pos) - z (j - pos) := by rw [mul_comm]; linarith only [hz'_jp]
      have hqg118 : |q * (g_val : Int)| < (2 : Int) ^ 118 := by
        rw [hqg_eq]
        have htri := abs_sub (z' (j - pos)) (z (j - pos))
        have hpow : (2 : Int) ^ 117 + (2 : Int) ^ 117 = (2 : Int) ^ 118 := by ring
        linarith only [htri, hz'_bd, hz_old_bd, hpow]
      have hqg127 : |q * (g_val : Int)| < (2 : Int) ^ 127 :=
        lt_trans hqg118 (pow_lt_pow_right₀ (by norm_num) (by decide))
      have hq_le_qg : |q| ≤ |q * (g_val : Int)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g_val)]
        have hg1 : (1 : Int) ≤ (g_val : Int) := by exact_mod_cast (by omega : 1 ≤ g_val)
        nlinarith only [hg1, abs_nonneg q]
      have hq126 : |q| < (2 : Int) ^ 126 :=
        lt_of_le_of_lt hq_le_qg (lt_trans hqg118 (pow_lt_pow_right₀ (by norm_num) (by decide)))
      rw [← hz'_jp]
      exact ⟨by omega, hq126, hqg127,
        lt_trans hz'_bd (pow_lt_pow_right₀ (by norm_num) (by decide))⟩
    -- Now prove the giant-power bounds (using ZERO `omega` once giant powers enter context!)
    have ht_le : t ≤ 1024 := by omega
    have hB_lt_1039 : B + 1 < (2 : Rat) ^ 1039 := by
      dsimp only [B]
      have h1 : ((3 : Rat) / 2) ^ t ≤ (2 : Rat) ^ 1024 :=
        (three_halves_pow_le_two_pow t).trans (pow_le_pow_right₀ (by norm_num) ht_le)
      have h2 : M0 + 1 ≤ 24577 := by linarith only [hM0_le]
      calc ((3 : Rat) / 2) ^ t * (M0 + 1) - 1 + 1 = ((3 : Rat) / 2) ^ t * (M0 + 1) := by ring
        _ ≤ (2 : Rat) ^ 1024 * 24577 := mul_le_mul h1 h2 (by linarith only [hM0]) (pow_nonneg (by norm_num) _)
        _ < (2 : Rat) ^ 1024 * (2 : Rat) ^ 15 := mul_lt_mul_of_pos_left (by norm_num) (pow_pos (by norm_num) _)
        _ = (2 : Rat) ^ 1039 := by rw [← pow_add]
    have hq_lt_1039 : |q| < (2 : Int) ^ 1039 := by
      have hR : ((|q| : Int) : Rat) < ((2 : Int) ^ 1039 : Rat) := by
        rw [Int.cast_abs]; push_cast; linarith only [hq_rat, hB_lt_1039]
      exact_mod_cast hR
    have hq_bd : |q| < (2 : Int) ^ (32 * 64) := lt_trans hq_lt_1039 pow2_1039_lt_64
    have hD_le : D ≤ (2 : Int) ^ (1098 * 1024) := hdet_pow (j + 1) hj1_le
    have hD_bd : |D| < (2 : Int) ^ (32 * 35137) := by
      rw [abs_of_pos hD_pos]; exact lt_of_le_of_lt hD_le pow2_1098_1024_lt_35137
    have hnu_bd : |nu| < (2 : Int) ^ (32 * 52737) := by
      have hR : ((|nu| : Int) : Rat) < ((2 : Int) ^ (1098 * 1024 + 1039) : Rat) := by
        rw [Int.cast_abs, hnu_cast, abs_mul, abs_of_pos (by exact_mod_cast hD_pos)]
        have hDr : (D : Rat) ≤ (2 : Rat) ^ (1098 * 1024) := by exact_mod_cast hD_le
        calc (D : Rat) * |gsCoord b0 (castVec u) ⟨j, hj⟩|
            ≤ (2 : Rat) ^ (1098 * 1024) * B := mul_le_mul hDr hmu_j (abs_nonneg _) (pow_nonneg (by norm_num) _)
          _ < (2 : Rat) ^ (1098 * 1024) * (2 : Rat) ^ 1039 := mul_lt_mul_of_pos_left (by linarith only [hB_lt_1039]) (pow_pos (by norm_num) _)
          _ = ((2 : Int) ^ (1098 * 1024 + 1039) : Rat) := by rw [← pow_add]; push_cast; rfl
      have hI : |nu| < (2 : Int) ^ (1098 * 1024 + 1039) := by exact_mod_cast hR
      exact lt_trans hI pow2_1098_1024_1039_lt_52737
    have hnu_after_bd : |nu - q * D| < (2 : Int) ^ (32 * 52737) := by
      have hc := nearestQuot_centered (nu := nu) hD_pos
      have h1 : |nu - q * D| ≤ D := by linarith only [hc, abs_nonneg (nu - q * D)]
      exact lt_of_le_of_lt (h1.trans hD_le) pow2_1098_1024_lt_52737
    have hstep_c : ∀ c : Fin n, |u[c]| < (2 : Int) ^ (32 * 17618) ∧ |(b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ (32 * 19) ∧
        |u[c] - q * (b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ (32 * 17618) := fun c => by
      have hj1_le_1024 : j + 1 ≤ 1024 := le_trans hj1_le hn
      have ht_le_1024 : k_lim - (j + 1) ≤ 1024 := ht_le
      have hu_norm := normSq_le_of_gsCoords hind0 hgram0 u hmem (j + 1) k_lim hcnt hk B hB_nn hlo hmid 5 htail
      have hu_norm_lt : (u.normSq : Rat) < ((2 : Int) ^ 3200 : Rat) := by
        have hBsq : B ^ 2 < (2 : Rat) ^ 2078 := by
          have hB1 : B < (2 : Rat) ^ 1039 := by linarith only [hB_lt_1039]
          have hmul := mul_lt_mul'' hB1 hB1 hB_nn hB_nn
          rw [← sq, ← pow_add] at hmul; exact hmul
        have h1 : ((j + 1 : Nat) : Rat) ≤ 1024 := by exact_mod_cast hj1_le_1024
        have h2 : ((k_lim - (j + 1) : Nat) : Rat) / 4 ≤ 256 := by
          have h1024 : ((k_lim - (j + 1) : Nat) : Rat) ≤ 1024 := by exact_mod_cast ht_le_1024
          linarith only [h1024]
        have hA : (TargetBounds.A : Rat) = (2 : Rat) ^ 1098 := by unfold TargetBounds.A; push_cast; rfl
        have hcoef : (1024 * (2 : Rat) ^ 2078 + 256 + 5) < (2 : Rat) ^ 2089 := by
          have h11 : (2 : Rat) ^ 2089 = 2048 * (2 : Rat) ^ 2078 := by
            rw [show (2048 : Rat) = (2 : Rat) ^ 11 by norm_num, ← pow_add]
          have h261 : (256 + 5 : Rat) < (2 : Rat) ^ 2078 := lt_of_lt_of_le (by norm_num : (256 + 5 : Rat) < (2 : Rat) ^ 9)
            (pow_le_pow_right₀ (by norm_num) (by decide))
          have hpos2078 : (0 : Rat) < (2 : Rat) ^ 2078 := pow_pos (by norm_num) _
          rw [h11]; generalize (2 : Rat) ^ 2078 = T at h261 hpos2078 ⊢
          linarith only [h261, hpos2078]
        calc (u.normSq : Rat)
            ≤ (((j + 1 : Nat) : Rat) * B ^ 2 + ((k_lim - (j + 1) : Nat) : Rat) / 4 + 5) * (TargetBounds.A : Rat) := hu_norm
          _ ≤ (1024 * (2 : Rat) ^ 2078 + 256 + 5) * (2 : Rat) ^ 1098 := by
              rw [hA]; apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
              have hm := mul_le_mul h1 hBsq.le (sq_nonneg B) (by norm_num); linarith only [hm, h2]
          _ < (2 : Rat) ^ 2089 * (2 : Rat) ^ 1098 := mul_lt_mul_of_pos_right hcoef (pow_pos (by norm_num) _)
          _ = (2 : Rat) ^ 3187 := by rw [← pow_add]
          _ < ((2 : Int) ^ 3200 : Rat) := by push_cast; exact pow_lt_pow_right₀ (by norm_num) (by decide)
      have hu_c : |u[c]| < (2 : Int) ^ 1600 := by
        have hI : u.normSq < (2 : Int) ^ 3200 := by exact_mod_cast hu_norm_lt
        have hsq : (u[c] ^ 2 : Int) < (2 : Int) ^ 3200 := lt_of_le_of_lt (entry_sq_le_normSq u c) hI
        rw [← sq_abs] at hsq
        have hpow : (2 : Int) ^ 3200 = ((2 : Int) ^ 1600) ^ 2 := by rw [← pow_mul]
        rw [hpow] at hsq
        have hpos : (0 : Int) < (2 : Int) ^ 1600 := pow_pos (by norm_num) _
        by_contra hge; push_neg at hge
        have := mul_le_mul hge hge hpos.le (abs_nonneg u[c]); rw [← sq, ← sq] at this; exact not_le_of_gt hsq this
      have hb_c : |(b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ 555 := by
        have hsq : ((b0.row ⟨j, hj⟩)[c]) ^ 2 ≤ 261 * TargetBounds.A :=
          (entry_sq_le_normSq (b0.row ⟨j, hj⟩) c).trans ((rowNorm_eq b0 ⟨j, hj⟩).symm ▸ hrows0 ⟨j, hj⟩ (by dsimp; omega))
        have hlt : 261 * TargetBounds.A < ((2 : Int) ^ 555) ^ 2 := by
          unfold TargetBounds.A
          calc (261 : Int) * (2 : Int) ^ 1098
              < (2 : Int) ^ 12 * (2 : Int) ^ 1098 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
            _ = (2 : Int) ^ 1110 := by rw [← pow_add]
            _ = ((2 : Int) ^ 555) ^ 2 := by rw [← pow_mul]
        have hsq2 : |(b0.row ⟨j, hj⟩)[c]| ^ 2 < ((2 : Int) ^ 555) ^ 2 := by rw [sq_abs]; exact lt_of_le_of_lt hsq hlt
        have hpos : (0 : Int) < (2 : Int) ^ 555 := pow_pos (by norm_num) _
        by_contra hge; push_neg at hge
        have := mul_le_mul hge hge hpos.le (abs_nonneg _); rw [← sq, ← sq] at this; exact not_le_of_gt hsq2 this
      have hdiff_c : |u[c] - q * (b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ 1601 := by
        have htri := abs_sub u[c] (q * (b0.row ⟨j, hj⟩)[c])
        rw [abs_mul] at htri
        have hprod : |q| * |(b0.row ⟨j, hj⟩)[c]| < (2 : Int) ^ 1039 * (2 : Int) ^ 555 :=
          mul_lt_mul'' hq_lt_1039 hb_c (abs_nonneg _) (abs_nonneg _)
        have hpow : (2 : Int) ^ 1039 * (2 : Int) ^ 555 = (2 : Int) ^ 1594 := by rw [← pow_add]
        have h1594 : (2 : Int) ^ 1594 < (2 : Int) ^ 1600 := pow_lt_pow_right₀ (by norm_num) (by decide)
        have h1601 : (2 : Int) ^ 1600 + (2 : Int) ^ 1600 = (2 : Int) ^ 1601 :=
          ((pow_succ (2 : Int) 1600).trans (mul_two _)).symm
        exact lt_of_le_of_lt htri (h1601 ▸ add_lt_add hu_c (lt_trans (hpow ▸ hprod) h1594))
      exact ⟨lt_trans hu_c pow2_1600_lt_17618, lt_trans hb_c pow2_555_lt_19, lt_trans hdiff_c pow2_1601_lt_17618⟩
    have hstep_r : ∀ r (hr : r < j), |scaledGsCoord b0 u ⟨r, Nat.lt_trans hr hj⟩| < (2 : Int) ^ (32 * 52737) ∧
        |scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, Nat.lt_trans hr hj⟩| < (2 : Int) ^ (32 * 35137) ∧
        |scaledGsCoord b0 u ⟨r, Nat.lt_trans hr hj⟩ - q * scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, Nat.lt_trans hr hj⟩| < (2 : Int) ^ (32 * 52737) := fun r hr => by
      have hr_n : r < n := Nat.lt_trans hr hj
      have hr1_n : r + 1 ≤ n := hr_n
      have hr_j1 : r < j + 1 := Nat.lt_succ_of_lt hr
      have hDr_pos := detAt_pos hind0 (r + 1) hr1_n
      have hDr_le := hdet_pow (r + 1) hr1_n
      have h1_c := scaledGsCoord_cast hind0 u hmem ⟨r, hr_n⟩
      have h1_bd : |scaledGsCoord b0 u ⟨r, hr_n⟩| < (2 : Int) ^ (1098 * 1024 + 1039) := by
        have hR : ((|scaledGsCoord b0 u ⟨r, hr_n⟩| : Int) : Rat) < ((2 : Int) ^ (1098 * 1024 + 1039) : Rat) := by
          rw [Int.cast_abs, h1_c, abs_mul, abs_of_pos (by exact_mod_cast hDr_pos)]
          have hDrR : (detAt b0 (r + 1) : Rat) ≤ (2 : Rat) ^ (1098 * 1024) := by exact_mod_cast hDr_le
          calc _ ≤ (2 : Rat) ^ (1098 * 1024) * B := mul_le_mul hDrR (hlo ⟨r, hr_n⟩ hr_j1) (abs_nonneg _) (pow_nonneg (by norm_num) _)
            _ < (2 : Rat) ^ (1098 * 1024) * (2 : Rat) ^ 1039 := mul_lt_mul_of_pos_left (by linarith only [hB_lt_1039]) (pow_pos (by norm_num) _)
            _ = ((2 : Int) ^ (1098 * 1024 + 1039) : Rat) := by rw [← pow_add]; push_cast; rfl
        exact_mod_cast hR
      have h2_c := scaledGsCoord_cast hind0 (b0.row ⟨j, hj⟩) (memLattice_row b0 ⟨j, hj⟩) ⟨r, hr_n⟩
      have h2_bd : |scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩| ≤ detAt b0 (r + 1) := by
        have hR : ((|scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩| : Int) : Rat) ≤ (detAt b0 (r + 1) : Rat) := by
          rw [Int.cast_abs, h2_c, abs_mul, abs_of_pos (by exact_mod_cast hDr_pos)]
          have hcr : gsCoord b0 (castVec (b0.row ⟨j, hj⟩)) ⟨r, hr_n⟩ = gsMu b0 ⟨j, hj⟩ ⟨r, hr_n⟩ :=
            gsCoord_castRow hind0 ⟨j, hj⟩ ⟨r, hr_n⟩
          rw [hcr]
          have hm := gsMu_abs_le_half_of_prefixSizeReduced hred0 (i := ⟨j, hj⟩) (j := ⟨r, hr_n⟩) (by dsimp; omega) hr
          nlinarith only [hm, show (0 : Rat) ≤ (detAt b0 (r + 1) : Rat) by exact_mod_cast hDr_pos.le]
        exact_mod_cast hR
      have h3_bd : |scaledGsCoord b0 u ⟨r, hr_n⟩ - q * scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩| <
          (2 : Int) ^ (1098 * 1024 + 1040) := by
        have htri := abs_sub (scaledGsCoord b0 u ⟨r, hr_n⟩) (q * scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩)
        rw [abs_mul] at htri
        have hprod : |q| * |scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩| < (2 : Int) ^ 1039 * (2 : Int) ^ (1098 * 1024) := by
          have h1 : |q| * |scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨r, hr_n⟩| ≤ |q| * (2 : Int) ^ (1098 * 1024) :=
            mul_le_mul_of_nonneg_left (h2_bd.trans hDr_le) (abs_nonneg q)
          have h2 : |q| * (2 : Int) ^ (1098 * 1024) < (2 : Int) ^ 1039 * (2 : Int) ^ (1098 * 1024) :=
            mul_lt_mul_of_pos_right hq_lt_1039 (pow_pos (by norm_num) _)
          exact lt_of_le_of_lt h1 h2
        have hpow1 : (2 : Int) ^ 1039 * (2 : Int) ^ (1098 * 1024) = (2 : Int) ^ (1098 * 1024 + 1039) := by
          rw [mul_comm, ← pow_add]
        have hpow2 : (2 : Int) ^ (1098 * 1024 + 1039) + (2 : Int) ^ (1098 * 1024 + 1039) =
            (2 : Int) ^ (1098 * 1024 + 1040) :=
          ((pow_succ (2 : Int) (1098 * 1024 + 1039)).trans (mul_two _)).symm
        exact lt_of_le_of_lt htri (hpow2 ▸ add_lt_add h1_bd (hpow1 ▸ hprod))
      exact ⟨lt_trans h1_bd pow2_1098_1024_1039_lt_52737,
        lt_of_le_of_lt (h2_bd.trans hDr_le) pow2_1098_1024_lt_35137,
        lt_trans h3_bd pow2_1098_1024_1040_lt_52737⟩
    refine ⟨⟨hD_pos, hnu_bd, hD_bd, hq_bd, fun hq_ne => ⟨hstep_z hq_ne, hstep_c, hstep_r, hnu_after_bd⟩, hsafe_rec⟩,
      hmem_fin, hred_fin, fun r hr => (htail_fin r hr).trans (htail_eq r hr), hnorm_fin, hcb_fin, hnu_fin, hz_fin,
      fun r hr => (hz_hi_fin r hr).trans (hz_hi_step r hr)⟩

/-- Base case (`i = l`): proves `1 ≤ l`, `z0 l < 2048`, and `EuclidMathInv` at `i = l`! -/
theorem euclid_init_inv {n pos s_eff l : Nat} {b0 : Hex.Matrix Int n n}
    {z0 : Nat → Int} {R_sq : Rat}
    (hn : n ≤ 1024) (hind0 : b0.independent) (hred0 : HermiteSVP.W6.CellSafety.PrefixSizeReduced b0 (pos + s_eff))
    (hgram0 : TargetBounds.GramGrowth n (detAt b0))
    (hs1 : 1 ≤ s_eff) (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n)
    (hl : l < s_eff) (hzl_pos : 0 < z0 l) (hzl_hi : ∀ r, l < r → r < s_eff → z0 r = 0)
    (hratio : ∀ (r : Nat) (hr : r < s_eff), R_sq ≤ 2 ^ 24 * gsNormSq b0 ⟨pos + r, by omega⟩)
    (hshort : projectedNormSq b0 pos (pos + s_eff) (fun u => z0 u.1) ≤ 2 * R_sq)
    (hdec : projectedNormSq b0 pos (pos + s_eff) (fun u => z0 u.1) < gsNormSq b0 ⟨pos, by omega⟩) :
    let vRat : Vector Rat n := Vector.ofFn fun c =>
      ∑ u : Fin s_eff, (z0 u.1 : Rat) * (castRow b0 ⟨pos + u.1, by omega⟩)[c]
    1 ≤ l ∧ z0 l < 8192 ∧
    gsProjNormSq b0 pos vRat = projectedNormSq b0 pos (pos + s_eff) (fun u => z0 u.1) ∧
    EuclidMathInv b0 pos s_eff l vRat R_sq l b0 (z0 l).toNat z0 := by
  intro vRat
  have hv_def : ∀ c : Fin n, vRat[c] = ∑ u : Fin s_eff, (z0 u.1 : Rat) * (castRow b0 ⟨pos + u.1, by omega⟩)[c] := fun c => by
    simp only [vRat]; change (Vector.ofFn _)[c.1] = _; rw [Vector.getElem_ofFn]
  have hproj_eq : gsProjNormSq b0 pos vRat = projectedNormSq b0 pos (pos + s_eff) (fun u => z0 u.1) := by
    have h := gsProjNormSq_eq_projectedNormSq hind0 pos s_eff hs1 hstop (fun u => z0 u.1) vRat hv_def
    exact h
  have hcv : ∀ j : Fin n, gsCoord b0 vRat j =
      ∑ u : Fin s_eff, (z0 u.1 : Rat) * gsMu b0 ⟨pos + u.1, by omega⟩ j := fun j => by
    unfold gsCoord; rw [rat_dotProduct_eq_sum]
    have hdot : (∑ c : Fin n, vRat[c] * (gsVec b0 j)[c]) =
        (∑ u : Fin s_eff, (z0 u.1 : Rat) * gsMu b0 ⟨pos + u.1, by omega⟩ j) * gsNormSq b0 j := by
      calc (∑ c : Fin n, vRat[c] * (gsVec b0 j)[c])
          = ∑ c : Fin n, ∑ u : Fin s_eff, (z0 u.1 : Rat) * ((castRow b0 ⟨pos + u.1, by omega⟩)[c] * (gsVec b0 j)[c]) :=
              Finset.sum_congr rfl fun c _ => by rw [hv_def c, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : Fin s_eff, (z0 u.1 : Rat) * (castRow b0 ⟨pos + u.1, by omega⟩).dotProduct (gsVec b0 j) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by rw [rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = ∑ u : Fin s_eff, (z0 u.1 : Rat) * (gsMu b0 ⟨pos + u.1, by omega⟩ j * gsNormSq b0 j) :=
              Finset.sum_congr rfl fun u _ => by
                have hcr := gsCoord_castRow hind0 ⟨pos + u.1, by omega⟩ j; unfold gsCoord at hcr
                rw [← (div_eq_iff (ne_of_gt (gsNormSq_pos hind0 j))).mp hcr]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt (gsNormSq_pos hind0 j))]
  have hcv_l : gsCoord b0 vRat ⟨pos + l, by omega⟩ = (z0 l : Rat) := by
    rw [hcv ⟨pos + l, by omega⟩]
    rw [Finset.sum_eq_single ⟨l, hl⟩]
    · rw [gsMu, Hex.GramSchmidt.Int.coeffs_diag b0 (pos + l) (by omega), mul_one]
    · intro u _ hul
      by_cases hlt : u.1 < l
      · rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 (pos + u.1) (pos + l) (by omega) (by omega) (by omega), mul_zero]
      · have hgt : l < u.1 := by have : u.1 ≠ l := fun h => hul (Fin.ext h); omega
        rw [hzl_hi u.1 hgt u.isLt, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Prove `1 ≤ l` (if `l = 0`, `gsProjNormSq b0 pos vRat ≥ (z0 0)^2 * b^*_pos^2 ≥ b^*_pos^2`, contradicting `hdec`)
  have hl1 : 1 ≤ l := by
    by_contra h0; have hl0 : l = 0 := by omega
    have h1 := gsCoord_sq_mul_le_gsProjNormSq hind0 pos vRat ⟨pos, by omega⟩ le_rfl
    have hcv0 : gsCoord b0 vRat ⟨pos, by omega⟩ = (z0 0 : Rat) := by simpa [hl0] using hcv_l
    rw [hcv0, hproj_eq] at h1
    have hz1 : (1 : Rat) ≤ (z0 0 : Rat) ^ 2 := by
      have hz0_pos : 0 < z0 0 := by rwa [hl0] at hzl_pos
      have : (1 : Rat) ≤ (z0 0 : Rat) := by exact_mod_cast (by omega : 1 ≤ z0 0)
      nlinarith only [this]
    have hbpos := gsNormSq_pos hind0 ⟨pos, by omega⟩
    linarith only [h1, hdec, mul_le_mul_of_nonneg_right hz1 hbpos.le]
  -- Prove `z0 l < 8192`
  have hzl_lt : z0 l < 8192 := by
    have h1 := gsCoord_sq_mul_le_gsProjNormSq hind0 pos vRat ⟨pos + l, by omega⟩ (by dsimp; omega)
    rw [hcv_l, hproj_eq] at h1
    have h2 := hratio l hl
    have hgn_pos := gsNormSq_pos hind0 ⟨pos + l, by omega⟩
    have hsq : (z0 l : Rat) ^ 2 ≤ 2 ^ 25 := by
      have : (z0 l : Rat) ^ 2 * gsNormSq b0 ⟨pos + l, by omega⟩ ≤ 2 ^ 25 * gsNormSq b0 ⟨pos + l, by omega⟩ := by linarith only [h1, h2, hshort]
      exact le_of_mul_le_mul_right this hgn_pos
    have hR : (z0 l : Rat) < 8192 := by
      have h8192 : (2 ^ 25 : Rat) < 8192 ^ 2 := by norm_num
      nlinarith only [hsq, h8192, show (0 : Rat) ≤ (z0 l : Rat) by exact_mod_cast hzl_pos.le]
    exact_mod_cast hR
  -- Prove `rowNorm b0 r ≤ 261 * A` for every row `r` (since `b0` is `PrefixSizeReduced n`!)
  have hrows0 : ∀ r : Fin n, r.1 ≤ pos + l → rowNorm b0 r ≤ 261 * TargetBounds.A := fun r hrl => by
    have htail_r : gsProjNormSq b0 r.1 (castVec (b0.row r)) ≤ 5 * (TargetBounds.A : Rat) := by
      have hfilt : gsProjNormSq b0 r.1 (castVec (b0.row r)) = gsNormSq b0 r := by
        unfold gsProjNormSq
        rw [Finset.sum_eq_single r]
        · rw [show castVec (b0.row r) = castRow b0 r from rfl, gsCoord_castRow hind0 r r, gsMu,
            Hex.GramSchmidt.Int.coeffs_diag b0 r.1 r.isLt, one_pow, one_mul]
        · intro j hj hne
          have hj' := (Finset.mem_filter.mp hj).2
          have hgt : r.1 < j.1 := by have : r.1 ≠ j.1 := fun h => hne (Fin.ext h.symm); omega
          rw [show castVec (b0.row r) = castRow b0 r from rfl, gsCoord_castRow hind0 r j, gsMu,
            Hex.GramSchmidt.Int.coeffs_upper b0 r.1 j.1 r.isLt j.isLt hgt, zero_pow (by decide), zero_mul]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩) h
      rw [hfilt]
      have hle := gsNormSq_le_A_of_gramGrowth hind0 hgram0 r
      have hA : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
      linarith only [hle, hA]
    have h1 := normSq_le_of_gsCoords hind0 hgram0 (b0.row r) (memLattice_row b0 r) 0 r.1 (Nat.zero_le _) r.isLt.le
      0 le_rfl (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun j _ hj => by
        rw [show castVec (b0.row r) = castRow b0 r from rfl, gsCoord_castRow hind0 r j]
        exact gsMu_abs_le_half_of_prefixSizeReduced hred0 (by omega) hj) 5 htail_r
    have hr1 : ((r.1 - 0 : Nat) : Rat) / 4 ≤ 256 := by
      have : (r.1 : Rat) ≤ 1024 := by exact_mod_cast (by omega : r.1 ≤ 1024)
      simp only [Nat.sub_zero]; linarith only [this]
    have hA : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
    have hR : ((b0.row r).normSq : Rat) ≤ 261 * (TargetBounds.A : Rat) := by
      simp only [Nat.cast_zero, zero_mul, zero_add] at h1
      calc _ ≤ (((r.1 - 0 : Nat) : Rat) / 4 + 5) * (TargetBounds.A : Rat) := h1
        _ ≤ (256 + 5) * (TargetBounds.A : Rat) := mul_le_mul_of_nonneg_right (by linarith only [hr1]) hA
        _ = 261 * (TargetBounds.A : Rat) := by ring
    rw [rowNorm_eq]; exact_mod_cast hR
  -- Prove exact `hdet_cur` at `i = l`: `gsProjNormSq b0 (pos + l) vRat = (z0 l)^2 * gsNormSq b0 (pos + l)`
  have hproj_l : gsProjNormSq b0 (pos + l) vRat = ((z0 l).toNat : Rat) ^ 2 * gsNormSq b0 ⟨pos + l, by omega⟩ := by
    unfold gsProjNormSq
    rw [Finset.sum_eq_single ⟨pos + l, by omega⟩]
    · rw [hcv_l, show ((z0 l).toNat : Rat) = (z0 l : Rat) by exact_mod_cast Int.toNat_of_nonneg hzl_pos.le]
    · intro j hj hne
      have hj' := (Finset.mem_filter.mp hj).2
      have hgt : pos + l < j.1 := by have : pos + l ≠ j.1 := fun h => hne (Fin.ext h.symm); omega
      have h0 : gsCoord b0 vRat j = 0 := by
        rw [hcv j]; refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hul : u.1 ≤ l
        · rw [gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 (pos + u.1) j.1 (by omega) j.isLt (by omega), mul_zero]
        · rw [hzl_hi u.1 (by omega) u.isLt, Int.cast_zero, zero_mul]
      rw [h0, zero_pow (by decide), zero_mul]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨pos + l, by omega⟩ : Fin n), (by dsimp; omega)⟩) h
  have hdet_l : (Hex.GramSchmidt.Int.gramDet b0 (pos + l + 1) (by omega) : Rat) * ((z0 l).toNat : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (pos + l) (by omega) : Rat) * gsProjNormSq b0 (pos + l) vRat := by
    rw [hproj_l, gsNormSq_eq_det_div hind0 ⟨pos + l, by omega⟩]
    have hdpos : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b0 (pos + l) (by omega) : Rat) := by
      exact_mod_cast gramDet_pos_nat hind0 (pos + l) (by omega)
    field_simp [ne_of_gt hdpos]
  refine ⟨hl1, hzl_lt, hproj_eq,
    ⟨by omega, le_rfl, hind0, fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      hgram0, hrows0, by omega, by omega, (Int.toNat_of_nonneg hzl_pos.le).symm, hzl_hi,
      fun j hj => ?_, fun j hj => by rw [gsCoord_castRow hind0]; exact gsMu_abs_le_half_of_prefixSizeReduced hred0 (by dsimp; omega) hj,
      hdet_l, fun r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
        rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
        · simp
        · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h⟩⟩⟩
  rw [hcv j, gsCoord_castRow hind0 ⟨pos + l, by omega⟩ j,
    show ((z0 l).toNat : Rat) = (z0 l : Rat) by exact_mod_cast Int.toNat_of_nonneg hzl_pos.le]
  have hsub : Finset.univ.filter (fun u : Fin s_eff => u.1 ≤ l) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hsplit : Finset.univ.filter (fun u : Fin s_eff => u.1 ≤ l) =
        insert ⟨l, hl⟩ (Finset.univ.filter (fun u : Fin s_eff => u.1 < l)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
    congr 1
    refine Finset.sum_bij (fun u _ => u.1)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun a _ b' _ hab => Fin.ext hab)
      (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun u hu => by have hu' := (Finset.mem_filter.mp hu).2; rw [gsMuNat_eq b0 (by omega)])
  · intro u _ hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
    rw [hzl_hi u.1 hu u.isLt, Int.cast_zero, zero_mul]

/-- Step transition (Branch A: `z (i - 1) = 0`): swapping rows `(pos + i - 1, pos + i)`
preserves `EuclidMathInv` from `i` to `i - 1`! -/
theorem euclid_step_swap {n pos s_eff l i g : Nat} {b0 bCur : Hex.Matrix Int n n}
    {vRat : Vector Rat n} {R_sq : Rat} {z : Nat → Int}
    (hind0 : b0.independent) (hgram0 : TargetBounds.GramGrowth n (detAt b0))
    (hstop : pos + s_eff ≤ n) (hl : l < s_eff) (hi : 1 ≤ i)
    (hdec : gsProjNormSq b0 pos vRat < gsNormSq b0 ⟨pos, by omega⟩)
    (inv : EuclidMathInv b0 pos s_eff l vRat R_sq i bCur g z)
    (hz0 : z (i - 1) = 0) :
    let r1 := pos + i - 1
    let bNext := lincomb2 bCur r1 (by have := inv.hi_le; omega) 0 1 1 0
    let zNext := Function.update (Function.update z (i - 1) (g : Int)) i 0
    EuclidMathInv b0 pos s_eff l vRat R_sq (i - 1) bNext g zNext := by
  intro r1 bNext zNext
  have hr1_lt : r1 + 1 < n := by have := inv.hi_le; omega
  have hr1_eq : r1 + 1 = pos + i := by omega
  have hr1_pos : pos + (i - 1) = r1 := by omega
  obtain ⟨hindN, hmemN, hdetN⟩ := lincomb2_unimodular r1 hr1_lt (Or.inr (by norm_num : (0 : Int) * 0 - 1 * 1 = -1)) inv.ind
  have hbNext_r1 : bNext.row ⟨r1, by omega⟩ = bCur.row ⟨pos + i, by have := inv.hi_le; omega⟩ := by
    apply Vector.ext; intro c hc
    change (bNext.row ⟨r1, by omega⟩)[(⟨c, hc⟩ : Fin n)] = _
    rw [lincomb2_row_r1]; simp [hr1_eq]
  have hbNext_r2 : bNext.row ⟨pos + i, by have := inv.hi_le; omega⟩ = bCur.row ⟨r1, by omega⟩ := by
    apply Vector.ext; intro c hc
    have : (⟨pos + i, by have := inv.hi_le; omega⟩ : Fin n) = ⟨r1 + 1, hr1_lt⟩ := Fin.ext hr1_eq.symm
    rw [this]; change (bNext.row ⟨r1 + 1, hr1_lt⟩)[(⟨c, hc⟩ : Fin n)] = _
    rw [lincomb2_row_r2]; simp
  -- Exact vector congruence for `j ≥ pos`
  have hvecN : ∀ j : Fin n, pos ≤ j.1 →
      gsCoord b0 vRat j =
        (∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j) +
        (g : Rat) * gsCoord b0 (castRow bNext ⟨pos + (i - 1), by have := inv.hi_le; omega⟩) j := fun j hj => by
    have hv := inv.hvec j hj
    have hsplit : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hz0, Int.cast_zero, zero_mul, zero_add] at hv
    have hsum : ∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j =
        ∑ r ∈ Finset.range (i - 1), (z r : Rat) * gsMuNat b0 (pos + r) j :=
      Finset.sum_congr rfl fun r hr => by
        have hr' := Finset.mem_range.mp hr
        dsimp only [zNext]
        rw [Function.update_of_ne (by omega : r ≠ i), Function.update_of_ne (by omega : r ≠ i - 1)]
    have hrow : castRow bNext ⟨pos + (i - 1), by have := inv.hi_le; omega⟩ =
        castRow bCur ⟨pos + i, by have := inv.hi_le; omega⟩ := by
      unfold castRow; rw [show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos, hbNext_r1]
    rw [hsum, hrow]; exact hv
  -- Exact `gramDet` identity at `pos + (i - 1) + 1 = pos + i = r1 + 1`!
  have hdet_new : (Hex.GramSchmidt.Int.gramDet bNext (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) * (g : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) * gsProjNormSq b0 (pos + (i - 1)) vRat := by
    have hrow_mem : Hex.Matrix.memLattice b0 (bNext.row ⟨r1, by omega⟩) :=
      (inv.mem _).mp (by rw [hbNext_r1]; exact memLattice_row bCur _)
    obtain ⟨cw, hcw⟩ := hrow_mem
    have hrow_span : ∃ w : Fin n → Rat, ∀ c : Fin n, (castRow bNext ⟨r1, by omega⟩)[c] = ∑ r : Fin n, w r * (castRow b0 r)[c] := by
      refine ⟨fun r => (cw[r] : Rat), fun c => ?_⟩
      have he := congrArg (fun x : Vector Int n => x[c]) hcw
      change (cw * b0)[c] = (bNext.row ⟨r1, by omega⟩)[c] at he
      rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he; unfold dotProduct at he
      change (Vector.map (fun x : Int => (x : Rat)) (bNext.row ⟨r1, by omega⟩))[c.1] = _
      rw [Vector.getElem_map]
      change ((bNext.row ⟨r1, by omega⟩)[c] : Rat) = _
      rw [← he, Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by
        have hcr : (b0.col c)[r] = (b0.row r)[c] := by rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]
        change (((b0.col c)[r] * cw[r] : Int) : Rat) = _
        rw [hcr]
        change (((b0.row r)[c.1] * cw[r.1] : Int) : Rat) = (cw[r.1] : Rat) * (Vector.map (fun x : Int => (x : Rat)) (b0.row r))[c.1]
        rw [Vector.getElem_map]; push_cast; ring
    have hgd := gramDet_succ_eq_proj hind0 hindN r1 (by omega)
      (fun r hr => (lincomb2_row_other bCur r1 hr1_lt 0 1 1 0 r (by omega) (by omega)).trans (inv.pref_row r (by omega)))
      ((hdetN r1 (by omega) (by omega)).trans (inv.pref_det r1 (by omega) (by omega))) hrow_span
    -- And `g^2 * gsProjNormSq b0 r1 (castRow bNext r1) = gsProjNormSq b0 r1 vRat`!
    have hproj_eq : (g : Rat) ^ 2 * gsProjNormSq b0 r1 (castRow bNext ⟨r1, by omega⟩) = gsProjNormSq b0 r1 vRat := by
      unfold gsProjNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hv := hvecN j (by omega)
      have hsum0 : ∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr' := Finset.mem_range.mp hr
          rw [gsMuNat_upper b0 (by have := inv.hi_le; omega) j (by omega), mul_zero]
      rw [hsum0, zero_add, show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos] at hv
      rw [hv]; ring
    have hheq : pos + (i - 1) + 1 = r1 + 1 := by omega
    have h1 : (Hex.GramSchmidt.Int.gramDet bNext (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) =
        (Hex.GramSchmidt.Int.gramDet bNext (r1 + 1) (by omega) : Rat) := by congr 2
    have h2 : (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) =
        (Hex.GramSchmidt.Int.gramDet b0 r1 (by omega) : Rat) := by congr 2
    rw [h1, h2, hr1_pos, hgd, mul_assoc, mul_comm (gsProjNormSq b0 r1 (castRow bNext ⟨r1, by omega⟩)), hproj_eq]
  -- `gsProjNormSq b0 (pos + i) vRat > 0` because `g ≥ 1` and `gramDet > 0`
  have hpCur_pos : 0 < gsProjNormSq b0 (pos + i) vRat := by
    have h1 := inv.hdet_cur
    have hL : 0 < (Hex.GramSchmidt.Int.gramDet bCur (pos + i + 1) (by have := inv.hi_le; omega) : Rat) * (g : Rat) ^ 2 :=
      mul_pos (by exact_mod_cast gramDet_pos_nat inv.ind (pos + i + 1) (by have := inv.hi_le; omega))
        (sq_pos_of_pos (by exact_mod_cast (by have := inv.hg_pos; omega : 0 < g)))
    have hD : 0 < (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by have := inv.hi_le; omega) : Rat) := by
      exact_mod_cast gramDet_pos_nat hind0 (pos + i) (by have := inv.hi_le; omega)
    nlinarith only [h1, hL, hD]
  have hpPrev_leA : gsProjNormSq b0 (pos + (i - 1)) vRat ≤ (TargetBounds.A : Rat) :=
    (gsProjNormSq_anti hind0 (by omega : pos ≤ pos + (i - 1)) vRat).trans
      (hdec.le.trans (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨pos, by omega⟩))
  have hgramN : TargetBounds.GramGrowth n (detAt bNext) :=
    gramGrowth_euclid_step hind0 hindN hi (by have := inv.hi_le; omega) hgram0 inv.gram
      (fun k hk hne => hdetN k hk (by omega))
      (inv.pref_det (pos + i - 1) (by have := inv.hi_le; omega) (by omega))
      inv.hg_pos le_rfl hpCur_pos (gsProjNormSq_anti hind0 (by omega : pos + i - 1 ≤ pos + i) vRat)
      (by simpa only [hr1_pos] using hpPrev_leA)
      (by
        have h1 : (Hex.GramSchmidt.Int.gramDet bNext (pos + i) (by have := inv.hi_le; omega) : Rat) =
            (Hex.GramSchmidt.Int.gramDet bNext (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) := by congr 2; omega
        have h2 : (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by have := inv.hi_le; omega) : Rat) =
            (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) := by congr 2; omega
        rw [h1, h2]; simpa only [hr1_pos] using hdet_new) inv.hdet_cur
  refine ⟨inv.hpos_l, by have := inv.hi_le; omega, hindN, fun v => (hmemN v).trans (inv.mem v),
    fun r hr => (lincomb2_row_other bCur r1 hr1_lt 0 1 1 0 r (by omega) (by omega)).trans (inv.pref_row r (by omega)),
    fun r hr => (lincomb2_row_other bCur r1 hr1_lt 0 1 1 0 r (by have := inv.hi_le; omega) (by have := inv.hi_le; omega)).trans (inv.suf_row r hr),
    fun k hk hle => (hdetN k hk (by omega)).trans (inv.pref_det k hk (by omega)),
    fun k hk hge => (hdetN k hk (by have := inv.hi_le; omega)).trans (inv.suf_det k hk hge),
    hgramN, fun r hrl => ?_, inv.hg_pos, inv.hg_lt,
    by dsimp only [zNext]; rw [Function.update_of_ne (by omega : i - 1 ≠ i), Function.update_self],
    fun r hr1 hr2 => by
      dsimp only [zNext]
      by_cases hri : r = i
      · subst hri; rw [Function.update_self]
      · rw [Function.update_of_ne hri, Function.update_of_ne (by omega : r ≠ i - 1)]
        exact inv.hz_hi r (by omega) hr2,
    hvecN, fun j hj => ?_, hdet_new, fun r hr => by
      by_cases h1 : r.1 = r1
      · have hreq : r = ⟨r1, by omega⟩ := Fin.ext h1; rw [hreq, hbNext_r1]
        exact inv.blk_span ⟨pos + i, by have := inv.hi_le; omega⟩ (by dsimp; have := inv.hi_le; omega)
      · by_cases h2 : r.1 = pos + i
        · have hreq : r = ⟨pos + i, by have := inv.hi_le; omega⟩ := Fin.ext h2; rw [hreq, hbNext_r2]
          exact inv.blk_span ⟨r1, by omega⟩ (by dsimp; have := inv.hi_le; omega)
        · rw [lincomb2_row_other bCur r1 hr1_lt 0 1 1 0 r h1 (by omega)]; exact inv.blk_span r hr⟩
  · -- `rowNorm bNext r ≤ 261 * A`
    by_cases h1 : r.1 = r1
    · have hreq : r = ⟨r1, by omega⟩ := Fin.ext h1; rw [hreq, rowNorm_eq, hbNext_r1, ← rowNorm_eq]
      exact inv.rows ⟨pos + i, by have := inv.hi_le; omega⟩ (by dsimp; have := inv.hi_le; omega)
    · by_cases h2 : r.1 = pos + i
      · have hreq : r = ⟨pos + i, by have := inv.hi_le; omega⟩ := Fin.ext h2; rw [hreq, rowNorm_eq, hbNext_r2, ← rowNorm_eq]
        exact inv.rows ⟨r1, by omega⟩ (by dsimp; have := inv.hi_le; omega)
      · rw [rowNorm_eq, lincomb2_row_other bCur r1 hr1_lt 0 1 1 0 r h1 (by omega), ← rowNorm_eq]; exact inv.rows r hrl
  · -- `hred_cur`: row `r1` of `bNext` is old row `pos + i`, already size-reduced against `0..pos+i-1`!
    have : castRow bNext ⟨pos + (i - 1), by have := inv.hi_le; omega⟩ =
        castRow bCur ⟨pos + i, by have := inv.hi_le; omega⟩ := by
      unfold castRow; rw [show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos, hbNext_r1]
    rw [this]; exact inv.hred_cur j (by omega)

/-- Step transition (Branch B: `z (i - 1) ≠ 0`): `lincomb2(α, β; c, d)` + `rrzMatLoop` on row `pos + i` (`g_val = 0`)
+ `rrzMatLoop` on row `pos + i - 1` (`g_val = g'`) proves ALL safety preconditions (`hfitB1/B2/N1/N2`,
`RrzMathSafe` for both calls) AND preserves `EuclidMathInv` from `i` to `i - 1`! -/
theorem euclid_step_bezout {n pos s_eff l i g g' β d : Nat} {α c : Int}
    {b0 bCur : Hex.Matrix Int n n} {vRat : Vector Rat n} {R_sq : Rat} {z : Nat → Int}
    (hn : n ≤ 1024) (hind0 : b0.independent) (hred0 : HermiteSVP.W6.CellSafety.PrefixSizeReduced b0 (pos + s_eff))
    (hgram0 : TargetBounds.GramGrowth n (detAt b0))
    (hrows0 : ∀ r : Fin n, r.1 ≤ pos + l → rowNorm b0 r ≤ 261 * TargetBounds.A)
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff) (hi : 1 ≤ i)
    (hratio : ∀ (r : Nat) (hr : r < s_eff), R_sq ≤ 2 ^ 24 * gsNormSq b0 ⟨pos + r, by omega⟩)
    (hshort : gsProjNormSq b0 pos vRat ≤ 2 * R_sq)
    (hdec : gsProjNormSq b0 pos vRat < gsNormSq b0 ⟨pos, by omega⟩)
    (inv : EuclidMathInv b0 pos s_eff l vRat R_sq i bCur g z)
    (hg'1 : 1 ≤ g') (hg'le : g' ≤ g) (hβ1 : 1 ≤ β) (hβle : β ≤ g) (hd : d < β)
    (hga : (g' : Int) * α = z (i - 1)) (hgβ : g' * β = g)
    (hdet1 : α * (d : Int) - (β : Int) * c = 1)
    (hα_le : |α| ≤ |z (i - 1)|) (hc_le : |c| ≤ |z (i - 1)| + 1) :
    let r1 := pos + i - 1
    let r2 := pos + i
    let b1 := lincomb2 bCur r1 (by have := inv.hi_le; omega) α β c d
    let b2 := rrzMatLoop b0 r2 r1 b1
    let b3 := rrzMatLoop b0 r1 r1 b2
    let z0' := Function.update (Function.update z (i - 1) (g' : Int)) i 0
    let zNext := (rrzMathLoop b0 pos g' r1 (b2.row ⟨r1, by have := inv.hi_le; omega⟩, z0')).2
    -- 1. All lincomb_pair fit bounds
    (∀ col : Fin n,
      |α * (bCur.row ⟨r1, by have := inv.hi_le; omega⟩)[col] + β * (bCur.row ⟨r2, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19) ∧
      |c * (bCur.row ⟨r1, by have := inv.hi_le; omega⟩)[col] + d * (bCur.row ⟨r2, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19)) ∧
    (∀ j : Fin n, j.1 < r1 →
      |α * scaledGsCoord b0 (bCur.row ⟨r1, by have := inv.hi_le; omega⟩) j + β * scaledGsCoord b0 (bCur.row ⟨r2, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137) ∧
      |c * scaledGsCoord b0 (bCur.row ⟨r1, by have := inv.hi_le; omega⟩) j + d * scaledGsCoord b0 (bCur.row ⟨r2, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) ∧
    -- 2. Safety & final bounds for rrz(row = r2, k_lim = r1, g_val = 0)
    RrzMathSafe b0 pos 0 r1 (b1.row ⟨r2, by have := inv.hi_le; omega⟩) z0' ∧
    (∀ col : Fin n, |(b2.row ⟨r2, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19)) ∧
    (∀ j : Fin n, j.1 < r1 → |scaledGsCoord b0 (b2.row ⟨r2, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) ∧
    -- 3. Safety & final bounds for rrz(row = r1, k_lim = r1, g_val = g')
    RrzMathSafe b0 pos g' r1 (b2.row ⟨r1, by have := inv.hi_le; omega⟩) z0' ∧
    (∀ col : Fin n, |(b3.row ⟨r1, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19)) ∧
    (∀ j : Fin n, j.1 < r1 → |scaledGsCoord b0 (b3.row ⟨r1, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) ∧
    -- 4. Next invariant at `i - 1`!
    EuclidMathInv b0 pos s_eff l vRat R_sq (i - 1) b3 g' zNext := by
  intro r1 r2 b1 b2 b3 z0' zNext
  have hi_le := inv.hi_le
  have hr1_lt : r1 + 1 < n := by omega
  have hr1_eq : r1 + 1 = r2 := by omega
  have hr1_pos : pos + (i - 1) = r1 := by omega
  have hz_bds := inv.z_bounds hind0 hred0 hs155 hstop hl hratio hshort
  have ha_lt : |z (i - 1)| < 12288 := hz_bds.1 hi
  have hα_lt : |α| < 12288 := lt_of_le_of_lt hα_le ha_lt
  have hc_lt : |c| ≤ 12288 := by omega
  have hβ_lt : β < 8192 := lt_of_le_of_lt hβle inv.hg_lt
  have hd_lt : d < 8192 := lt_trans hd hβ_lt
  -- 1. Lincomb fit bounds
  have hfitB : ∀ col : Fin n,
      |α * (bCur.row ⟨r1, by omega⟩)[col] + β * (bCur.row ⟨r2, by omega⟩)[col]| < (2 : Int) ^ (32 * 19) ∧
      |c * (bCur.row ⟨r1, by omega⟩)[col] + d * (bCur.row ⟨r2, by omega⟩)[col]| < (2 : Int) ^ (32 * 19) := fun col => by
    have hb_entry : ∀ idx : Fin n, idx.1 ≤ pos + l → |(bCur.row idx)[col]| < (2 : Int) ^ 555 := fun idx hidx => by
      have hsq : ((bCur.row idx)[col]) ^ 2 ≤ 261 * TargetBounds.A :=
        (entry_sq_le_normSq (bCur.row idx) col).trans ((rowNorm_eq bCur idx).symm ▸ inv.rows idx hidx)
      have hlt : 261 * TargetBounds.A < ((2 : Int) ^ 555) ^ 2 := by
        unfold TargetBounds.A
        calc (261 : Int) * (2 : Int) ^ 1098
            < (2 : Int) ^ 12 * (2 : Int) ^ 1098 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
          _ = (2 : Int) ^ 1110 := by rw [← pow_add]
          _ = ((2 : Int) ^ 555) ^ 2 := by rw [← pow_mul]
      have hsq2 : |(bCur.row idx)[col]| ^ 2 < ((2 : Int) ^ 555) ^ 2 := by rw [sq_abs]; exact lt_of_le_of_lt hsq hlt
      have hpos : (0 : Int) < (2 : Int) ^ 555 := pow_pos (by norm_num) _
      by_contra hge; push_neg at hge
      have := mul_le_mul hge hge hpos.le (abs_nonneg _); rw [← sq, ← sq] at this; exact not_le_of_gt hsq2 this
    have h1 := hb_entry ⟨r1, by omega⟩ (by dsimp; omega); have h2 := hb_entry ⟨r2, by omega⟩ (by dsimp; omega)
    have h555 : (24000 : Int) * (2 : Int) ^ 555 < (2 : Int) ^ (32 * 19) := by
      calc (24000 : Int) * (2 : Int) ^ 555
          < (2 : Int) ^ 15 * (2 : Int) ^ 555 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
        _ = (2 : Int) ^ 570 := by rw [← pow_add]
        _ < (2 : Int) ^ (32 * 19) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hP555 : (0 : Int) ≤ (2 : Int) ^ 555 := pow_nonneg (by norm_num) _
    constructor
    · have htri := abs_add_le (α * (bCur.row ⟨r1, by omega⟩)[col]) ((β : Int) * (bCur.row ⟨r2, by omega⟩)[col])
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg β)] at htri
      have ht1 : |α| * |(bCur.row ⟨r1, by omega⟩)[col]| ≤ 12288 * (2 : Int) ^ 555 :=
        mul_le_mul hα_lt.le h1.le (abs_nonneg _) (by norm_num)
      have ht2 : (β : Int) * |(bCur.row ⟨r2, by omega⟩)[col]| ≤ 8192 * (2 : Int) ^ 555 :=
        mul_le_mul (by exact_mod_cast hβ_lt.le) h2.le (abs_nonneg _) (by norm_num)
      have ht3 : (12288 + 8192 : Int) * (2 : Int) ^ 555 ≤ 24000 * (2 : Int) ^ 555 :=
        mul_le_mul_of_nonneg_right (by norm_num) hP555
      have hsum : 12288 * (2 : Int) ^ 555 + 8192 * (2 : Int) ^ 555 = (12288 + 8192 : Int) * (2 : Int) ^ 555 :=
        (add_mul 12288 8192 ((2 : Int) ^ 555)).symm
      exact lt_of_le_of_lt (htri.trans ((add_le_add ht1 ht2).trans (hsum ▸ ht3))) h555
    · have htri := abs_add_le (c * (bCur.row ⟨r1, by omega⟩)[col]) ((d : Int) * (bCur.row ⟨r2, by omega⟩)[col])
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at htri
      have ht1 : |c| * |(bCur.row ⟨r1, by omega⟩)[col]| ≤ 12288 * (2 : Int) ^ 555 :=
        mul_le_mul hc_lt h1.le (abs_nonneg _) (by norm_num)
      have ht2 : (d : Int) * |(bCur.row ⟨r2, by omega⟩)[col]| ≤ 8192 * (2 : Int) ^ 555 :=
        mul_le_mul (by exact_mod_cast hd_lt.le) h2.le (abs_nonneg _) (by norm_num)
      have ht3 : (12288 + 8192 : Int) * (2 : Int) ^ 555 ≤ 24000 * (2 : Int) ^ 555 :=
        mul_le_mul_of_nonneg_right (by norm_num) hP555
      have hsum : 12288 * (2 : Int) ^ 555 + 8192 * (2 : Int) ^ 555 = (12288 + 8192 : Int) * (2 : Int) ^ 555 :=
        (add_mul 12288 8192 ((2 : Int) ^ 555)).symm
      exact lt_of_le_of_lt (htri.trans ((add_le_add ht1 ht2).trans (hsum ▸ ht3))) h555
  have hfitN : ∀ j : Fin n, j.1 < r1 →
      |α * scaledGsCoord b0 (bCur.row ⟨r1, by omega⟩) j + β * scaledGsCoord b0 (bCur.row ⟨r2, by omega⟩) j| < (2 : Int) ^ (32 * 35137) ∧
      |c * scaledGsCoord b0 (bCur.row ⟨r1, by omega⟩) j + d * scaledGsCoord b0 (bCur.row ⟨r2, by omega⟩) j| < (2 : Int) ^ (32 * 35137) := fun j hj => by
    have hr1_n : r1 < n := by omega
    have hr2_n : r2 < n := by omega
    have hj1_le : j.1 + 1 ≤ n := j.isLt
    have hj1_1024 : j.1 + 1 ≤ 1024 := le_trans hj1_le hn
    have hr1_lt_pi : r1 < pos + i := by omega
    have hj_lt_pi : j.1 < pos + i := by omega
    have hDj_pos := detAt_pos hind0 (j.1 + 1) hj1_le
    have hnu_le : ∀ row (hrm : Hex.Matrix.memLattice b0 row), 2 * |gsCoord b0 (castVec row) j| ≤ 1 →
        |scaledGsCoord b0 row j| ≤ detAt b0 (j.1 + 1) := fun row hrm hmu => by
      have hc := scaledGsCoord_cast hind0 row hrm j
      have hR : ((|scaledGsCoord b0 row j| : Int) : Rat) ≤ (detAt b0 (j.1 + 1) : Rat) := by
        rw [Int.cast_abs, hc, abs_mul, abs_of_pos (by exact_mod_cast hDj_pos)]
        nlinarith only [hmu, show (0 : Rat) ≤ (detAt b0 (j.1 + 1) : Rat) by exact_mod_cast hDj_pos.le]
      exact_mod_cast hR
    have hn1_d : |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| ≤ detAt b0 (j.1 + 1) :=
      hnu_le _ (by rw [inv.pref_row ⟨r1, hr1_n⟩ hr1_lt_pi]; exact memLattice_row b0 _)
        (by rw [inv.pref_row ⟨r1, hr1_n⟩ hr1_lt_pi, show castVec (b0.row ⟨r1, hr1_n⟩) = castRow b0 ⟨r1, hr1_n⟩ from rfl,
          gsCoord_castRow hind0]; exact gsMu_abs_le_half_of_prefixSizeReduced hred0 (by dsimp; omega) hj)
    have hn2_d : |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| ≤ detAt b0 (j.1 + 1) :=
      hnu_le _ ((inv.mem _).mp (memLattice_row bCur _)) (inv.hred_cur j hj_lt_pi)
    have hDj_le : detAt b0 (j.1 + 1) ≤ (2 : Int) ^ (1098 * 1024) := by
      have hp := hgram0.power (j.1 + 1) hj1_le
      calc detAt b0 (j.1 + 1) ≤ TargetBounds.A ^ (j.1 + 1) := hp
        _ ≤ TargetBounds.A ^ 1024 := pow_le_pow_right₀ (by unfold TargetBounds.A; exact one_le_pow₀ (by norm_num)) hj1_1024
        _ = (2 : Int) ^ (1098 * 1024) := by unfold TargetBounds.A; rw [← pow_mul]
    have hn1 : |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| ≤ (2 : Int) ^ (1098 * 1024) := hn1_d.trans hDj_le
    have hn2 : |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| ≤ (2 : Int) ^ (1098 * 1024) := hn2_d.trans hDj_le
    have hPnn : (0 : Int) ≤ (2 : Int) ^ (1098 * 1024) := pow_nonneg (by norm_num) _
    constructor
    · have htri := abs_add_le (α * scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j) ((β : Int) * scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j)
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg β)] at htri
      have ht1 : |α| * |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| ≤ 12288 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul hα_lt.le hn1 (abs_nonneg _) (by norm_num)
      have ht2 : (β : Int) * |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| ≤ 8192 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul (by exact_mod_cast hβ_lt.le) hn2 (abs_nonneg _) (by norm_num)
      have ht3 : (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) ≤ 24000 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul_of_nonneg_right (by norm_num) hPnn
      have hsum : 12288 * (2 : Int) ^ (1098 * 1024) + 8192 * (2 : Int) ^ (1098 * 1024) = (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) :=
        (add_mul 12288 8192 ((2 : Int) ^ (1098 * 1024))).symm
      calc |α * scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j + ↑β * scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j|
          ≤ |α| * |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| + ↑β * |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| := htri
        _ ≤ 12288 * (2 : Int) ^ (1098 * 1024) + 8192 * (2 : Int) ^ (1098 * 1024) := add_le_add ht1 ht2
        _ = (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) := hsum
        _ ≤ 24000 * (2 : Int) ^ (1098 * 1024) := ht3
        _ < (2 : Int) ^ (32 * 35137) := pow2_24000_1098_1024_lt_35137
    · have htri := abs_add_le (c * scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j) ((d : Int) * scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j)
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at htri
      have ht1 : |c| * |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| ≤ 12288 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul hc_lt hn1 (abs_nonneg _) (by norm_num)
      have ht2 : (d : Int) * |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| ≤ 8192 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul (by exact_mod_cast hd_lt.le) hn2 (abs_nonneg _) (by norm_num)
      have ht3 : (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) ≤ 24000 * (2 : Int) ^ (1098 * 1024) :=
        mul_le_mul_of_nonneg_right (by norm_num) hPnn
      have hsum : 12288 * (2 : Int) ^ (1098 * 1024) + 8192 * (2 : Int) ^ (1098 * 1024) = (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) :=
        (add_mul 12288 8192 ((2 : Int) ^ (1098 * 1024))).symm
      calc |c * scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j + ↑d * scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j|
          ≤ |c| * |scaledGsCoord b0 (bCur.row ⟨r1, hr1_n⟩) j| + ↑d * |scaledGsCoord b0 (bCur.row ⟨r2, hr2_n⟩) j| := htri
        _ ≤ 12288 * (2 : Int) ^ (1098 * 1024) + 8192 * (2 : Int) ^ (1098 * 1024) := add_le_add ht1 ht2
        _ = (12288 + 8192 : Int) * (2 : Int) ^ (1098 * 1024) := hsum
        _ ≤ 24000 * (2 : Int) ^ (1098 * 1024) := ht3
        _ < (2 : Int) ^ (32 * 35137) := pow2_24000_1098_1024_lt_35137
  -- Unimodularity of `b1 = lincomb2 bCur r1 α β c d`
  obtain ⟨hind1, hmem1, hdet_b1⟩ := lincomb2_unimodular r1 hr1_lt (Or.inl hdet1) inv.ind
  have hcast_b1_r1 : castRow b1 ⟨r1, by omega⟩ = (α : Rat) • castRow b0 ⟨r1, by omega⟩ + (β : Rat) • castRow bCur ⟨r2, by omega⟩ := by
    apply Vector.ext; intro col hcol
    unfold castRow castVec
    rw [Vector.getElem_add, Vector.getElem_smul, Vector.getElem_smul,
      Vector.getElem_map, Vector.getElem_map, Vector.getElem_map]
    have hlc := lincomb2_row_r1 bCur r1 hr1_lt α β c d ⟨col, hcol⟩
    have hfin : (⟨r1 + 1, hr1_lt⟩ : Fin n) = ⟨r2, by omega⟩ := Fin.ext hr1_eq
    change ((b1.row ⟨r1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] : Rat) = _
    rw [hlc, inv.pref_row ⟨r1, by omega⟩ (by dsimp; omega), hfin]; push_cast; rfl
  have hcast_b1_r2 : castRow b1 ⟨r2, by omega⟩ = (c : Rat) • castRow b0 ⟨r1, by omega⟩ + (d : Rat) • castRow bCur ⟨r2, by omega⟩ := by
    apply Vector.ext; intro col hcol
    have hr2_fin : (⟨r2, by omega⟩ : Fin n) = ⟨r1 + 1, hr1_lt⟩ := Fin.ext hr1_eq.symm
    rw [hr2_fin]; unfold castRow castVec
    rw [Vector.getElem_add, Vector.getElem_smul, Vector.getElem_smul,
      Vector.getElem_map, Vector.getElem_map, Vector.getElem_map]
    have hlc := lincomb2_row_r2 bCur r1 hr1_lt α β c d ⟨col, hcol⟩
    change ((b1.row ⟨r1 + 1, hr1_lt⟩)[(⟨col, hcol⟩ : Fin n)] : Rat) = _
    rw [hlc, inv.pref_row ⟨r1, by omega⟩ (by dsimp; omega)]; push_cast; rfl
  -- Exact GS coordinates of `b1.row r1` and `b1.row r2`!
  have hcoord_b1_r1 : ∀ j : Fin n, gsCoord b0 (castRow b1 ⟨r1, by omega⟩) j =
      (α : Rat) * gsMu b0 ⟨r1, by omega⟩ j + (β : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j := fun j => by
    rw [hcast_b1_r1, gsCoord_add, gsCoord_smul, gsCoord_smul, gsCoord_castRow hind0]
  have hcoord_b1_r2 : ∀ j : Fin n, gsCoord b0 (castRow b1 ⟨r2, by omega⟩) j =
      (c : Rat) * gsMu b0 ⟨r1, by omega⟩ j + (d : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j := fun j => by
    rw [hcast_b1_r2, gsCoord_add, gsCoord_smul, gsCoord_smul, gsCoord_castRow hind0]
  -- Initial coordinate bounds `< 3072 ≤ 6144` on `j < r1` for BOTH `b1.row r1` and `b1.row r2`
  have hlo_b1_r1 : ∀ j : Fin n, j.1 < r1 → |gsCoord b0 (castVec (b1.row ⟨r1, by omega⟩)) j| ≤ 24576 := fun j hj => by
    rw [show castVec (b1.row ⟨r1, by omega⟩) = castRow b1 ⟨r1, by omega⟩ from rfl, hcoord_b1_r1 j]
    have h1 := gsMu_abs_le_half_of_prefixSizeReduced hred0 (i := ⟨r1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    have h2 := inv.hred_cur j (by omega)
    have htri := abs_add_le ((α : Rat) * gsMu b0 ⟨r1, by omega⟩ j) ((β : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j)
    rw [abs_mul, abs_mul, show |(β : Rat)| = (β : Rat) from abs_of_nonneg (Nat.cast_nonneg β)] at htri
    have hαR : |(α : Rat)| ≤ 12288 := by exact_mod_cast hα_lt.le
    have hβR : (β : Rat) ≤ 8192 := by exact_mod_cast hβ_lt.le
    nlinarith only [h1, h2, htri, hαR, hβR, abs_nonneg (gsMu b0 ⟨r1, by omega⟩ j), abs_nonneg (gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j)]
  have hlo_b1_r2 : ∀ j : Fin n, j.1 < r1 → |gsCoord b0 (castVec (b1.row ⟨r2, by omega⟩)) j| ≤ 24576 := fun j hj => by
    rw [show castVec (b1.row ⟨r2, by omega⟩) = castRow b1 ⟨r2, by omega⟩ from rfl, hcoord_b1_r2 j]
    have h1 := gsMu_abs_le_half_of_prefixSizeReduced hred0 (i := ⟨r1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    have h2 := inv.hred_cur j (by omega)
    have htri := abs_add_le ((c : Rat) * gsMu b0 ⟨r1, by omega⟩ j) ((d : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j)
    rw [abs_mul, abs_mul, show |(d : Rat)| = (d : Rat) from abs_of_nonneg (Nat.cast_nonneg d)] at htri
    have hcR : |(c : Rat)| ≤ 12288 := by exact_mod_cast hc_lt
    have hdR : (d : Rat) ≤ 8192 := by exact_mod_cast hd_lt.le
    nlinarith only [h1, h2, htri, hcR, hdR, abs_nonneg (gsMu b0 ⟨r1, by omega⟩ j), abs_nonneg (gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j)]
  -- Tail projection norm bounds `≤ 5 * A` for BOTH `b1.row r1` and `b1.row r2`!
  -- First show `g' * gsCoord b0 (castRow b1 r1) j = gsCoord b0 vRat j` for all `j ≥ r1`!
  have hvec_b1_r1 : ∀ j : Fin n, pos ≤ j.1 →
      gsCoord b0 vRat j =
        (∑ r ∈ Finset.range (i - 1), (z0' r : Rat) * gsMuNat b0 (pos + r) j) +
        (g' : Rat) * gsCoord b0 (castRow b1 ⟨r1, by omega⟩) j := fun j hj => by
    have hv := inv.hvec j hj
    have hsplit : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hv
    have hsum : ∑ r ∈ Finset.range (i - 1), (z0' r : Rat) * gsMuNat b0 (pos + r) j =
        ∑ r ∈ Finset.range (i - 1), (z r : Rat) * gsMuNat b0 (pos + r) j :=
      Finset.sum_congr rfl fun r hr => by
        have hr' := Finset.mem_range.mp hr
        dsimp only [z0']
        rw [Function.update_of_ne (by omega : r ≠ i), Function.update_of_ne (by omega : r ≠ i - 1)]
    rw [hsum, hcoord_b1_r1 j]
    have hgaR : (g' : Rat) * (α : Rat) = (z (i - 1) : Rat) := by exact_mod_cast hga
    have hgβR : (g' : Rat) * (β : Rat) = (g : Rat) := by exact_mod_cast hgβ
    rw [gsMuNat_eq b0 (by omega), show (⟨pos + (i - 1), by omega⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos] at hv
    calc gsCoord b0 vRat j
        = (z (i - 1) : Rat) * gsMu b0 ⟨r1, by omega⟩ j +
            (∑ r ∈ Finset.range (i - 1), (z r : Rat) * gsMuNat b0 (pos + r) j) +
            (g : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j := hv
      _ = (∑ r ∈ Finset.range (i - 1), (z r : Rat) * gsMuNat b0 (pos + r) j) +
            (g' : Rat) * ((α : Rat) * gsMu b0 ⟨r1, by omega⟩ j + (β : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j) := by
          rw [← hgaR, ← hgβR]; ring
  have hproj_b1_r1 : (g' : Rat) ^ 2 * gsProjNormSq b0 r1 (castRow b1 ⟨r1, by omega⟩) = gsProjNormSq b0 r1 vRat := by
    unfold gsProjNormSq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    have hv := hvec_b1_r1 j (by omega)
    have hsum0 : ∑ r ∈ Finset.range (i - 1), (z0' r : Rat) * gsMuNat b0 (pos + r) j = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hr' := Finset.mem_range.mp hr
        rw [gsMuNat_upper b0 (by omega) j (by omega), mul_zero]
    rw [hsum0, zero_add] at hv; rw [hv]; ring
  have htail_b1_r1 : gsProjNormSq b0 r1 (castVec (b1.row ⟨r1, by omega⟩)) ≤ 5 * (TargetBounds.A : Rat) := by
    have h1 : gsProjNormSq b0 r1 (castRow b1 ⟨r1, by omega⟩) ≤ gsProjNormSq b0 r1 vRat := by
      have hg1 : (1 : Rat) ≤ (g' : Rat) ^ 2 := by
        have hg1' : (1 : Rat) ≤ (g' : Rat) := by exact_mod_cast hg'1
        nlinarith only [hg1']
      have hnn := gsProjNormSq_nonneg hind0 r1 (castRow b1 ⟨r1, by omega⟩)
      nlinarith only [hproj_b1_r1, mul_le_mul_of_nonneg_right hg1 hnn]
    have h2 : gsProjNormSq b0 r1 vRat ≤ (TargetBounds.A : Rat) :=
      (gsProjNormSq_anti hind0 (by omega : pos ≤ r1) vRat).trans
        (hdec.le.trans (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨pos, by omega⟩))
    have hA : (0 : Rat) ≤ (TargetBounds.A : Rat) := by unfold TargetBounds.A; push_cast; exact pow_nonneg (by norm_num) _
    exact (h1.trans h2).trans (by linarith only [hA])
  -- Now prove the miracle cancellation bound `gsProjNormSq b0 r1 (castRow b1 r2) ≤ 5 * A`!
  have htail_b1_r2 : gsProjNormSq b0 r1 (castVec (b1.row ⟨r2, by omega⟩)) ≤ 5 * (TargetBounds.A : Rat) := by
    change gsProjNormSq b0 r1 (castRow b1 ⟨r2, by omega⟩) ≤ 5 * (TargetBounds.A : Rat)
    unfold gsProjNormSq
    have hsplit : Finset.univ.filter (fun j : Fin n => r1 ≤ j.1) =
        insert ⟨r1, by omega⟩ (Finset.univ.filter (fun j : Fin n => r2 ≤ j.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    -- Term `j = r1`: `((c + d * μ)^2 * b^*_{r1}^2) ≤ 4 * A` by `bezout_row2_cancel_bound`!
    have hterm_r1 : (gsCoord b0 (castRow b1 ⟨r2, by omega⟩) ⟨r1, by omega⟩) ^ 2 * gsNormSq b0 ⟨r1, by omega⟩ ≤
        4 * (TargetBounds.A : Rat) := by
      rw [hcoord_b1_r2 ⟨r1, by omega⟩, gsMu, Hex.GramSchmidt.Int.coeffs_diag b0 r1 (by omega), mul_one]
      have hv_r1 : gsCoord b0 vRat ⟨r1, by omega⟩ =
          (z (i - 1) : Rat) + (g : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) ⟨r1, by omega⟩ := by
        have hv := inv.hvec ⟨r1, by omega⟩ (by dsimp; omega)
        have hsp : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)] at hv
        have hs0 : ∑ r ∈ Finset.range (i - 1), (z r : Rat) * gsMuNat b0 (pos + r) ⟨r1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr' := Finset.mem_range.mp hr
            rw [gsMuNat_upper b0 (by omega) ⟨r1, by omega⟩ (by dsimp; omega), mul_zero]
        rw [hs0, add_zero, hr1_pos, gsMuNat_diag b0 ⟨r1, by omega⟩, mul_one] at hv
        exact hv
      have hproj_r1 : ((z (i - 1) : Rat) + (g : Rat) * gsCoord b0 (castRow bCur ⟨r2, by omega⟩) ⟨r1, by omega⟩) ^ 2 *
          gsNormSq b0 ⟨r1, by omega⟩ ≤ (TargetBounds.A : Rat) := by
        rw [← hv_r1]
        exact (gsCoord_sq_mul_le_gsProjNormSq hind0 pos vRat ⟨r1, by omega⟩ (by dsimp; omega)).trans
          (hdec.le.trans (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨pos, by omega⟩))
      exact bezout_row2_cancel_bound hg'1 hβ1 hd hga hgβ hdet1
        (gsNormSq_pos hind0 ⟨r1, by omega⟩) (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨r1, by omega⟩) hproj_r1
    -- Terms `j ≥ r2`: `gsCoord b0 (b1.row r2) j = (d / g) * gsCoord b0 vRat j`, so sum `≤ (d/g)^2 * ‖π_{r2}(v)‖^2 ≤ A`!
    have hterm_tail : ∑ j ∈ Finset.univ.filter (fun j : Fin n => r2 ≤ j.1),
        (gsCoord b0 (castRow b1 ⟨r2, by omega⟩) j) ^ 2 * gsNormSq b0 j ≤ (TargetBounds.A : Rat) := by
      have hg_posR : (0 : Rat) < (g : Rat) := by exact_mod_cast (by have := inv.hg_pos; omega : 0 < g)
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => r2 ≤ j.1),
          (gsCoord b0 (castRow b1 ⟨r2, by omega⟩) j) ^ 2 * gsNormSq b0 j =
          ((d : Rat) / (g : Rat)) ^ 2 * gsProjNormSq b0 r2 vRat := by
        unfold gsProjNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        rw [hcoord_b1_r2 j, gsMu, Hex.GramSchmidt.Int.coeffs_upper b0 r1 j.1 (by omega) j.isLt (by omega), mul_zero, zero_add]
        have hv := inv.hvec j (by omega)
        have hs0 : ∑ r ∈ Finset.range i, (z r : Rat) * gsMuNat b0 (pos + r) j = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr' := Finset.mem_range.mp hr
            rw [gsMuNat_upper b0 (by omega) j (by omega), mul_zero]
        rw [hs0, zero_add] at hv
        have hcg : gsCoord b0 (castRow bCur ⟨r2, by omega⟩) j = gsCoord b0 vRat j / (g : Rat) :=
          (eq_div_iff (ne_of_gt hg_posR)).mpr (by rw [mul_comm]; exact hv.symm)
        rw [hcg]; ring
      rw [hsum_eq]
      have hdg : ((d : Rat) / (g : Rat)) ^ 2 ≤ 1 := by
        have h1 : (d : Rat) ≤ (g : Rat) := by exact_mod_cast (le_trans (le_of_lt hd) hβle)
        have h2 : (d : Rat) / (g : Rat) ≤ 1 := (div_le_one hg_posR).mpr h1
        have h0 : 0 ≤ (d : Rat) / (g : Rat) := div_nonneg (Nat.cast_nonneg d) hg_posR.le
        nlinarith only [h2, h0]
      have hp2 : gsProjNormSq b0 r2 vRat ≤ (TargetBounds.A : Rat) :=
        (gsProjNormSq_anti hind0 (by omega : pos ≤ r2) vRat).trans
          (hdec.le.trans (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨pos, by omega⟩))
      calc ((d : Rat) / (g : Rat)) ^ 2 * gsProjNormSq b0 r2 vRat
          ≤ 1 * gsProjNormSq b0 r2 vRat := mul_le_mul_of_nonneg_right hdg (gsProjNormSq_nonneg hind0 r2 vRat)
        _ ≤ (TargetBounds.A : Rat) := by linarith only [hp2]
    linarith only [hterm_r1, hterm_tail]
  -- 2. Apply `rrzMathLoop_safe_and_post` to Call 1 (`row = r2`, `k_lim = r1`, `g_val = 0`)
  have hv_bd : ∀ (r : Nat) (hr : r < r1 - pos), |gsCoord b0 vRat ⟨pos + r, by omega⟩| < 8192 := fun r hr => by
    have hgn_pos := gsNormSq_pos hind0 ⟨pos + r, by omega⟩
    have h1 := gsCoord_sq_mul_le_gsProjNormSq hind0 pos vRat ⟨pos + r, by omega⟩ (by dsimp; omega)
    have h2 := hratio r (by omega)
    have hsq : (gsCoord b0 vRat ⟨pos + r, by omega⟩) ^ 2 ≤ 2 ^ 25 := by
      have : (gsCoord b0 vRat ⟨pos + r, by omega⟩) ^ 2 * gsNormSq b0 ⟨pos + r, by omega⟩ ≤
          2 ^ 25 * gsNormSq b0 ⟨pos + r, by omega⟩ := by linarith only [h1, hshort, h2]
      exact le_of_mul_le_mul_right this hgn_pos
    rw [← sq_abs] at hsq
    have h8192 : (2 ^ 25 : Rat) < 8192 ^ 2 := by norm_num
    nlinarith only [hsq, h8192, abs_nonneg (gsCoord b0 vRat ⟨pos + r, by omega⟩)]
  have hb1_r2_mem : Hex.Matrix.memLattice b0 (b1.row ⟨r2, by omega⟩) :=
    (inv.mem _).mp ((hmem1 _).mp (memLattice_row b1 _))
  have hred_r1 : HermiteSVP.W6.CellSafety.PrefixSizeReduced b0 r1 := fun a b ha hn' hba => hred0 a b (by omega) hn' hba
  have hrows_r1 : ∀ r : Fin n, r.1 < r1 → rowNorm b0 r ≤ 261 * TargetBounds.A := fun r hr => hrows0 r (by omega)
  obtain ⟨hsafe2, _, _, _, hnorm2, hcb2, hnu2, _, _⟩ :=
    rrzMathLoop_safe_and_post hn hind0 hred_r1 hgram0 hrows_r1 (by omega : r1 ≤ n) le_rfl (by omega : pos ≤ r1)
      (by omega) (by decide : 0 < 8192) (b1.row ⟨r2, by omega⟩) hb1_r2_mem z0' 24576 (by norm_num) le_rfl
      (fun j hj => by simp only [Nat.sub_self, pow_zero, one_mul]; linarith only [hlo_b1_r2 j hj])
      (fun _ h1 h2 => by omega) htail_b1_r2 vRat hv_bd (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hb1_pref : ∀ r : Fin n, r.1 < r1 → b1.row r = b0.row r := fun r hr =>
    (lincomb2_row_other bCur r1 hr1_lt α β c d r (by omega) (by omega)).trans (inv.pref_row r (by omega))
  obtain ⟨hind2, hmem2, hdet2, hoth2, hself2⟩ :=
    rrzMatLoop_props (row := r2) (cnt := r1) (pos := pos) (g_val := 0) hind1 (by omega) (by omega) hb1_pref z0'
  -- Note `b2.row r1 = b1.row r1`!
  have hb2_r1 : b2.row ⟨r1, by omega⟩ = b1.row ⟨r1, by omega⟩ := hoth2 ⟨r1, by omega⟩ (by dsimp; omega)
  have hb2_pref : ∀ r : Fin n, r.1 < r1 → b2.row r = b0.row r := fun r hr =>
    (hoth2 r (by omega)).trans (hb1_pref r hr)
  -- 3. Apply `rrzMathLoop_safe_and_post` to Call 2 (`row = r1`, `k_lim = r1`, `g_val = g'`)
  have hb2_r1_mem : Hex.Matrix.memLattice b0 (b2.row ⟨r1, by omega⟩) := by
    rw [hb2_r1]; exact (inv.mem _).mp ((hmem1 _).mp (memLattice_row b1 _))
  have hz0'_eq : g' ≠ 0 → ∀ (r : Nat) (hr : r < r1 - pos),
      gsCoord b0 vRat ⟨pos + r, by omega⟩ =
        (z0' r : Rat) +
        (∑ m ∈ Finset.Ico (r + 1) (r1 - pos), (z0' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩) +
        (g' : Rat) * gsCoord b0 (castVec (b2.row ⟨r1, by omega⟩)) ⟨pos + r, by omega⟩ := fun _ r hr => by
    have hv := hvec_b1_r1 ⟨pos + r, by omega⟩ (by dsimp; omega)
    rw [hb2_r1]; change gsCoord b0 vRat ⟨pos + r, by omega⟩ = _
    have hsum_split : ∑ m ∈ Finset.range (i - 1), (z0' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ =
        (z0' r : Rat) + ∑ m ∈ Finset.Ico (r + 1) (r1 - pos), (z0' m : Rat) * gsMuNat b0 (pos + m) ⟨pos + r, by omega⟩ := by
      have hre : r1 - pos = i - 1 := by omega
      rw [hre]
      have hsub : Finset.Ico r (i - 1) ⊆ Finset.range (i - 1) := fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      rw [← Finset.sum_subset hsub]
      · have hins : Finset.Ico r (i - 1) = insert r (Finset.Ico (r + 1) (i - 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), gsMuNat_diag b0 ⟨pos + r, by omega⟩, mul_one]
      · intro m hm1 hm2
        simp only [Finset.mem_range] at hm1; simp only [Finset.mem_Ico, not_and_or, not_le] at hm2
        rw [gsMuNat_upper b0 (by omega) ⟨pos + r, by omega⟩ (by dsimp; omega), mul_zero]
    rw [hsum_split] at hv; exact hv
  obtain ⟨hsafe3, _, hred3, htail3_eq, hnorm3, hcb3, hnu3, hz3_eq, hz3_hi⟩ :=
    rrzMathLoop_safe_and_post hn hind0 hred_r1 hgram0 hrows_r1 (by omega : r1 ≤ n) le_rfl (by omega : pos ≤ r1)
      (by omega) (lt_of_le_of_lt hg'le inv.hg_lt) (b2.row ⟨r1, by omega⟩) hb2_r1_mem z0'
      24576 (by norm_num) le_rfl
      (fun j hj => by rw [hb2_r1]; simp only [Nat.sub_self, pow_zero, one_mul]; linarith only [hlo_b1_r1 j hj])
      (fun _ h1 h2 => by omega) (by rw [hb2_r1]; exact htail_b1_r1) vRat hv_bd hz0'_eq
      (fun _ r hr => by
        have hzeq : z0' r = z r := by
          dsimp only [z0']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hzeq]; exact hz_bds.2 r (by omega))
  obtain ⟨hind3, hmem3, hdet3, hoth3, hself3⟩ :=
    rrzMatLoop_props (row := r1) (cnt := r1) (pos := pos) (g_val := g') hind2 (by omega) le_rfl hb2_pref z0'
  -- 4. Verify `EuclidMathInv` for `b3, g', zNext` at `i - 1`!
  have hdet_b3_eq : ∀ k (hk : k ≤ n), k ≠ r2 →
      Hex.GramSchmidt.Int.gramDet b3 k hk = Hex.GramSchmidt.Int.gramDet bCur k hk := fun k hk hne =>
    (hdet3 k hk).trans ((hdet2 k hk).trans (hdet_b1 k hk (by omega)))
  have hvecN : ∀ j : Fin n, pos ≤ j.1 →
      gsCoord b0 vRat j =
        (∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j) +
        (g' : Rat) * gsCoord b0 (castRow b3 ⟨pos + (i - 1), by have := inv.hi_le; omega⟩) j := fun j hj => by
    have hre : r1 - pos = i - 1 := by omega
    by_cases hlt : j.1 < r1
    · have hj_eq : (⟨pos + (j.1 - pos), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hz3 := hz3_eq (by omega) (j.1 - pos) (by omega)
      rw [hj_eq, ← hself3] at hz3
      have hsum_eq : ∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j =
          (zNext (j.1 - pos) : Rat) + ∑ m ∈ Finset.Ico (j.1 - pos + 1) (r1 - pos), (zNext m : Rat) * gsMuNat b0 (pos + m) j := by
        rw [hre]
        have hsub : Finset.Ico (j.1 - pos) (i - 1) ⊆ Finset.range (i - 1) := fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub]
        · have hins : Finset.Ico (j.1 - pos) (i - 1) = insert (j.1 - pos) (Finset.Ico (j.1 - pos + 1) (i - 1)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp), show pos + (j.1 - pos) = j.1 by omega, gsMuNat_diag b0 j, mul_one]
        · intro m hm1 hm2
          simp only [Finset.mem_range] at hm1; simp only [Finset.mem_Ico, not_and_or, not_le] at hm2
          rw [gsMuNat_upper b0 (by omega) j (by omega), mul_zero]
      rw [hsum_eq, show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos]
      exact hz3
    · have hge : r1 ≤ j.1 := by omega
      have hs0 : ∑ r ∈ Finset.range (i - 1), (zNext r : Rat) * gsMuNat b0 (pos + r) j = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr' := Finset.mem_range.mp hr
          rw [gsMuNat_upper b0 (by omega) j (by omega), mul_zero]
      have hs0' : ∑ r ∈ Finset.range (i - 1), (z0' r : Rat) * gsMuNat b0 (pos + r) j = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr' := Finset.mem_range.mp hr
          rw [gsMuNat_upper b0 (by omega) j (by omega), mul_zero]
      have hv1 := hvec_b1_r1 j hj
      rw [hs0', zero_add] at hv1
      rw [hs0, zero_add, show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos,
        castRow, hself3, htail3_eq j hge, hb2_r1]
      exact hv1
  -- Exact `gramDet` at `r2 = pos + (i - 1) + 1`!
  have hdet_new : (Hex.GramSchmidt.Int.gramDet b3 (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) * (g' : Rat) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) * gsProjNormSq b0 (pos + (i - 1)) vRat := by
    have hrow_mem : Hex.Matrix.memLattice b0 (b3.row ⟨r1, by omega⟩) :=
      (inv.mem _).mp ((hmem1 _).mp ((hmem2 _).mp ((hmem3 _).mp (memLattice_row b3 _))))
    obtain ⟨cw, hcw⟩ := hrow_mem
    have hrow_span : ∃ w : Fin n → Rat, ∀ col : Fin n, (castRow b3 ⟨r1, by omega⟩)[col] = ∑ r : Fin n, w r * (castRow b0 r)[col] := by
      refine ⟨fun r => (cw[r] : Rat), fun col => ?_⟩
      have he := congrArg (fun x : Vector Int n => x[col]) hcw
      change (cw * b0)[col] = (b3.row ⟨r1, by omega⟩)[col] at he
      rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he; unfold dotProduct at he
      change (Vector.map (fun x : Int => (x : Rat)) (b3.row ⟨r1, by omega⟩))[col.1] = _
      rw [Vector.getElem_map]
      change ((b3.row ⟨r1, by omega⟩)[col] : Rat) = _
      rw [← he, Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by
        have hcr : (b0.col col)[r] = (b0.row r)[col] := by rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row]
        change (((b0.col col)[r] * cw[r] : Int) : Rat) = _
        rw [hcr]
        change (((b0.row r)[col.1] * cw[r.1] : Int) : Rat) = (cw[r.1] : Rat) * (Vector.map (fun x : Int => (x : Rat)) (b0.row r))[col.1]
        rw [Vector.getElem_map]; push_cast; ring
    have hgd := gramDet_succ_eq_proj hind0 hind3 r1 (by omega)
      (fun r hr => (hoth3 r (by omega)).trans (hb2_pref r hr))
      ((hdet_b3_eq r1 (by omega) (by omega)).trans (inv.pref_det r1 (by omega) (by omega))) hrow_span
    have hproj_b3 : gsProjNormSq b0 r1 (castRow b3 ⟨r1, by omega⟩) = gsProjNormSq b0 r1 (castRow b1 ⟨r1, by omega⟩) := by
      unfold gsProjNormSq; refine Finset.sum_congr rfl fun j hj => ?_
      rw [castRow, hself3, htail3_eq j (Finset.mem_filter.mp hj).2, hb2_r1]; rfl
    rw [hproj_b3] at hgd
    have h1 : (Hex.GramSchmidt.Int.gramDet b3 (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) =
        (Hex.GramSchmidt.Int.gramDet b3 (r1 + 1) (by omega) : Rat) := by congr 2; omega
    have h2 : (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) =
        (Hex.GramSchmidt.Int.gramDet b0 r1 (by omega) : Rat) := by congr 2
    rw [h1, h2, hr1_pos, hgd, mul_assoc, mul_comm (gsProjNormSq b0 r1 (castRow b1 ⟨r1, by omega⟩)), hproj_b1_r1]
  have hpCur_pos : 0 < gsProjNormSq b0 r2 vRat := by
    have h1 := inv.hdet_cur
    have hL : 0 < (Hex.GramSchmidt.Int.gramDet bCur (r2 + 1) (by have := inv.hi_le; omega) : Rat) * (g : Rat) ^ 2 :=
      mul_pos (by exact_mod_cast gramDet_pos_nat inv.ind (r2 + 1) (by have := inv.hi_le; omega))
        (sq_pos_of_pos (by exact_mod_cast (by have := inv.hg_pos; omega : 0 < g)))
    have hD : 0 < (Hex.GramSchmidt.Int.gramDet b0 r2 (by have := inv.hi_le; omega) : Rat) := by
      exact_mod_cast gramDet_pos_nat hind0 r2 (by have := inv.hi_le; omega)
    nlinarith only [h1, hL, hD]
  have hpPrev_leA : gsProjNormSq b0 r1 vRat ≤ (TargetBounds.A : Rat) :=
    (gsProjNormSq_anti hind0 (by omega : pos ≤ r1) vRat).trans
      (hdec.le.trans (gsNormSq_le_A_of_gramGrowth hind0 hgram0 ⟨pos, by omega⟩))
  have hgram3 : TargetBounds.GramGrowth n (detAt b3) :=
    gramGrowth_euclid_step hind0 hind3 hi (by have := inv.hi_le; omega) hgram0 inv.gram
      hdet_b3_eq (inv.pref_det r1 (by omega) (by omega)) hg'1 hg'le hpCur_pos
      (gsProjNormSq_anti hind0 (by omega) vRat) hpPrev_leA
      (by
        have h1 : (Hex.GramSchmidt.Int.gramDet b3 (pos + i) (by have := inv.hi_le; omega) : Rat) =
            (Hex.GramSchmidt.Int.gramDet b3 (pos + (i - 1) + 1) (by have := inv.hi_le; omega) : Rat) := by congr 2; omega
        have h2 : (Hex.GramSchmidt.Int.gramDet b0 (pos + i - 1) (by have := inv.hi_le; omega) : Rat) =
            (Hex.GramSchmidt.Int.gramDet b0 (pos + (i - 1)) (by have := inv.hi_le; omega) : Rat) := by congr 2; omega
        rw [h1, h2]; simpa only [hr1_pos] using hdet_new) inv.hdet_cur
  refine ⟨hfitB, hfitN, hsafe2, fun col => by rw [hself2]; exact hcb2 col,
    fun j hj => by rw [hself2]; exact hnu2 j hj,
    hsafe3, fun col => by rw [hself3]; exact hcb3 col,
    fun j hj => by rw [hself3]; exact hnu3 j hj,
    ⟨inv.hpos_l, by have := inv.hi_le; omega, hind3, fun v => (hmem3 v).trans ((hmem2 v).trans ((hmem1 v).trans (inv.mem v))),
      fun r hr => (hoth3 r (by omega)).trans (hb2_pref r (by omega)),
      fun r hr => (hoth3 r (by have := inv.hi_le; omega)).trans ((hoth2 r (by have := inv.hi_le; omega)).trans
        ((lincomb2_row_other bCur r1 hr1_lt α β c d r (by have := inv.hi_le; omega) (by have := inv.hi_le; omega)).trans (inv.suf_row r hr))),
      fun k hk hle => (hdet_b3_eq k hk (by omega)).trans (inv.pref_det k hk (by omega)),
      fun k hk hge => (hdet_b3_eq k hk (by have := inv.hi_le; omega)).trans (inv.suf_det k hk hge),
      hgram3, fun r hrl => ?_, hg'1, lt_of_le_of_lt hg'le inv.hg_lt,
      (hz3_hi (i - 1) (by omega)).trans (by dsimp only [z0']; rw [Function.update_of_ne (by omega : i - 1 ≠ i), Function.update_self]),
      fun r hr1 hr2 => (hz3_hi r (by omega)).trans (by
        dsimp only [z0']
        by_cases hri : r = i
        · subst hri; rw [Function.update_self]
        · rw [Function.update_of_ne hri, Function.update_of_ne (by omega : r ≠ i - 1)]
          exact inv.hz_hi r (by omega) hr2),
      hvecN, fun j hj => by
        rw [show (⟨pos + (i - 1), _⟩ : Fin n) = ⟨r1, by omega⟩ from Fin.ext hr1_pos, castRow, hself3]
        exact hred3 j (by omega),
      hdet_new, ?_⟩⟩
  · by_cases h1 : r.1 = r1
    · have hreq : r = ⟨r1, by omega⟩ := Fin.ext h1; rw [hreq, rowNorm_eq, hself3]; exact hnorm3
    · by_cases h2 : r.1 = r2
      · have hreq : r = ⟨r2, by omega⟩ := Fin.ext h2; rw [hreq, rowNorm_eq, hoth3 ⟨r2, by omega⟩ (by dsimp; omega), hself2]; exact hnorm2
      · rw [rowNorm_eq, hoth3 r h1, hoth2 r h2, lincomb2_row_other bCur r1 hr1_lt α β c d r h1 (by omega), ← rowNorm_eq]
        exact inv.rows r hrl
  · have hspan1 : ∀ r : Fin n, r.1 ≤ pos + l →
        ∃ cf : Fin (pos + l + 1) → Int, ∀ col : Fin n,
          (b1.row r)[col] = ∑ j : Fin (pos + l + 1), cf j * (b0.row ⟨j.1, by have := inv.hpos_l; omega⟩)[col] := fun r hr => by
      by_cases h1 : r.1 = r1
      · obtain ⟨c1, hc1⟩ := inv.blk_span ⟨r1, by omega⟩ (by dsimp; have := inv.hi_le; omega)
        obtain ⟨c2, hc2⟩ := inv.blk_span ⟨r2, by have := inv.hi_le; omega⟩ (by dsimp; have := inv.hi_le; omega)
        refine ⟨fun u => α * c1 u + (β : Int) * c2 u, fun col => ?_⟩
        have hreq : r = ⟨r1, by omega⟩ := Fin.ext h1
        rw [hreq, lincomb2_row_r1 bCur r1 hr1_lt α β c d col,
          show (⟨r1 + 1, hr1_lt⟩ : Fin n) = ⟨r2, by have := inv.hi_le; omega⟩ from Fin.ext hr1_eq,
          hc1 col, hc2 col, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      · by_cases h2 : r.1 = r2
        · obtain ⟨c1, hc1⟩ := inv.blk_span ⟨r1, by omega⟩ (by dsimp; have := inv.hi_le; omega)
          obtain ⟨c2, hc2⟩ := inv.blk_span ⟨r2, by have := inv.hi_le; omega⟩ (by dsimp; have := inv.hi_le; omega)
          refine ⟨fun u => c * c1 u + (d : Int) * c2 u, fun col => ?_⟩
          have hreq : r = ⟨r1 + 1, hr1_lt⟩ := Fin.ext (h2.trans hr1_eq.symm)
          rw [hreq, lincomb2_row_r2 bCur r1 hr1_lt α β c d col,
            show (⟨r1 + 1, hr1_lt⟩ : Fin n) = ⟨r2, by have := inv.hi_le; omega⟩ from Fin.ext hr1_eq,
            hc1 col, hc2 col, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        · rw [lincomb2_row_other bCur r1 hr1_lt α β c d r h1 (by omega)]; exact inv.blk_span r hr
    have hspan2 := rrzMatLoop_preserves_span (bound := pos + l) (row := r2) (cnt := r1) (b0 := b0) (b := b1)
      inv.hpos_l (by have := inv.hi_le; omega) (by omega) hb1_pref hspan1
    exact rrzMatLoop_preserves_span (bound := pos + l) (row := r1) (cnt := r1) (b0 := b0) (b := b2)
      inv.hpos_l (by have := inv.hi_le; omega) le_rfl hb2_pref hspan2

#print axioms gramDet_succ_eq_proj
#print axioms lincomb2_unimodular
#print axioms rowSub_unimodular
#print axioms bezout_row2_cancel_bound
#print axioms gramGrowth_euclid_step
#print axioms EuclidMathInv.z_bounds
#print axioms EuclidMathInv.final_boundary
#print axioms rrzMathLoop_safe_and_post
#print axioms euclid_init_inv
#print axioms euclid_step_swap
#print axioms euclid_step_bezout

end

end Submission.W6.EuclidMath

