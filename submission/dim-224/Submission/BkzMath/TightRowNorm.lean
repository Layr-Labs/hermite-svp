import Submission.BkzMath.BkzCertTable

/-!
# Tight post-insertion row-norm bound (`δ = 99/100`)

Sharpens the `max_r ‖b_r‖² ≤ (50/37)^(k-1) * A₀` bound of `lll_reduced_rowNorm_le_99_100`
that sits in the `postInsertBoundCheck99` entry certificate.

The old bound only uses the *top* index (`‖b*_j‖² ≤ α^(k-1-j) A₀`). Here we add the **determinant
(Hadamard) bound**: for a `(δ, 1/2)`-LLL-reduced basis `B` of the lattice of `B₀`

* `det(B)² = gramDet B k = gramDet B₀ k ≤ ∏ ‖b₀_r‖² ≤ A₀^k` (Hadamard through the GSO),
* `gramDet B j ≥ 1` is a positive integer,
* `‖b*_i‖² ≥ α^{-(i-j)} ‖b*_j‖²` for `i ≥ j` (Lovász telescoping),

so `(‖b*_j‖²)^(k-j) ≤ α^{(k-j)(k-j-1)/2} * A₀^k` (`lll_gso_normSq_pow_le_99_100`), i.e.
`‖b*_j‖² ≲ α^{(k-1-j)/2} A₀^{k/(k-j)}` — half the exponent of the old bound for small `j`.
The bound is turned into a root-free cleared-denominator `Nat` profile
(`tightX`, scaled by `tightD k = 80^(k-1) * 37^(k-1)`, quantised through an exact 8th-root
`tightRoot8`), combined with the old bound by `min`, and summed (`tightScan`) into a single
row-norm certificate `tightM`.  `tightCheckAt` / `postInsertTightCheck` is the `Bool` check.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat

private theorem fold_sum_tight {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem vecMul_entry_tight {R : Type*} [CommSemiring R] {n m : Nat}
    (w : _root_.Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec]
  have hdot : ∀ u v : _root_.Vector R n, u.dotProduct v = ∑ i : Fin n, u[i] * v[i] := fun u v => by
    simpa only [_root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
      fold_sum_tight (fun i : Fin n => u[i] * v[i])
  rw [hdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

private theorem basis_normSq_nonneg_tight {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  have hdot : ((Hex.GramSchmidt.Int.basis b).row j).normSq =
      ∑ col : Fin m, ((Hex.GramSchmidt.Int.basis b).row j)[col] ^ 2 := by
    simpa only [_root_.Vector.normSq, _root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl,
      pow_two] using fold_sum_tight (fun col : Fin m =>
        ((Hex.GramSchmidt.Int.basis b).row j)[col] * ((Hex.GramSchmidt.Int.basis b).row j)[col])
  rw [hdot]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact Gram-Schmidt decomposition of a row norm:
`‖b_i‖² = ‖b*_i‖² + ∑_{j<i} μ_{ij}² ‖b*_j‖²`. -/
theorem bkzRowNorm_gso_decomp {k : Nat} (B : Hex.Matrix Int k k) (i : Fin k) :
    (bkzRowNorm B i : Rat) =
      ((Hex.GramSchmidt.Int.basis B).row i).normSq +
        ∑ j : Fin i.val,
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := by
  let ei : _root_.Vector Int k := _root_.Vector.ofFn (fun t : Fin k => if t = i then 1 else 0)
  have hei_mul : Hex.Matrix.vecMul ei B = B.row i := by
    apply _root_.Vector.ext
    intro col hcol
    let colFin : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul ei B)[colFin] = (B.row i)[colFin]
    rw [vecMul_entry_tight, Finset.sum_eq_single i]
    · simp [ei]
    · intro t _ ht; simp [ei, ht]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let w : _root_.Vector Rat k :=
    Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : Rat)) ei)
      (Hex.GramSchmidt.Int.coeffs B)
  have hw_eq : ∀ j : Fin k,
      w[j] = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j := by
    intro j
    dsimp only [w]
    rw [vecMul_entry_tight, Finset.sum_eq_single i]
    · have hei_i : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i.val] = 1
        rw [_root_.Vector.getElem_map _ i.isLt]
        simp [ei]
      rw [hei_i, one_mul]
      rfl
    · intro t _ ht
      have hei_t : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t.val] = 0
        rw [_root_.Vector.getElem_map _ t.isLt]
        simp [ei, ht]
      rw [hei_t, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B).row a).dotProduct ((Hex.GramSchmidt.Int.basis B).row b) = 0 :=
    fun a b hab =>
      Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hdecomp :
      (bkzRowNorm B i : Rat) =
        ((Hex.GramSchmidt.Int.basis B).row i).normSq +
          ∑ j : Fin i.val,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := by
    have hfull :
        (bkzRowNorm B i : Rat) =
          ∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      rw [bkzRowNorm_eq, ← hei_mul, ← Hex.GramSchmidt.Int.normSq_map_intCast,
        Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ei,
        Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
      have hfold := fold_sum_tight (fun j : Fin k =>
        w[j] * w[j] * ((Hex.GramSchmidt.Int.basis B).row j).normSq)
      rw [hfold]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j, pow_two]
    rw [hfull]
    have hsub :
        (∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≤ i.val),
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [Hex.GramSchmidt.Int.coeffs_upper B i.val j.val i.isLt j.isLt hj]
      simp
    have hsplit :
        Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) =
          insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hi_not : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    rw [hsub, hsplit, Finset.sum_insert hi_not,
      Hex.GramSchmidt.Int.coeffs_diag B i.val i.isLt, one_pow, one_mul]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
      (fun _ _ => rfl)
  exact hdecomp

theorem gso_normSq_le_rowNorm {k : Nat} (B : Hex.Matrix Int k k) (i : Fin k) :
    ((Hex.GramSchmidt.Int.basis B).row i).normSq ≤ (bkzRowNorm B i : Rat) := by
  rw [bkzRowNorm_gso_decomp]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (basis_normSq_nonneg_tight B _))

/-- Triangular numbers `0 + 1 + ... + (d - 1)`. -/
def triNum : Nat → Nat
  | 0 => 0
  | d + 1 => triNum d + d

theorem triNum_two_mul_add (d : Nat) : 2 * triNum d + d = d * d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [triNum]; nlinarith [ih]

theorem gsnp_zero_tight {k : Nat} (B : Hex.Matrix Int k k) (hk : 0 ≤ k) :
    Hex.GramSchmidt.Int.gramSchmidtNormProduct B 0 hk = 1 := by
  simp [Hex.GramSchmidt.Int.gramSchmidtNormProduct]

theorem gsnp_nonneg_tight {k : Nat} (B : Hex.Matrix Int k k) :
    ∀ (n : Nat) (hn : n ≤ k), 0 ≤ Hex.GramSchmidt.Int.gramSchmidtNormProduct B n hn := by
  intro n
  induction n with
  | zero => intro hn; rw [gsnp_zero_tight]; exact zero_le_one
  | succ n ih =>
    intro hn
    rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B n hn]
    exact mul_nonneg (ih (by omega)) (basis_normSq_nonneg_tight B _)

/-- Hadamard's inequality (through the Gram-Schmidt norm product). -/
theorem gsnp_le_pow_tight {k : Nat} (B₀ : Hex.Matrix Int k k) (A : Rat)
    (hA : ∀ i : Fin k, ((Hex.GramSchmidt.Int.basis B₀).row i).normSq ≤ A) :
    ∀ (n : Nat) (hn : n ≤ k),
      Hex.GramSchmidt.Int.gramSchmidtNormProduct B₀ n hn ≤ A ^ n := by
  intro n
  induction n with
  | zero => intro hn; rw [gsnp_zero_tight]; simp
  | succ n ih =>
    intro hn
    have hlt : n < k := by omega
    have hnn := basis_normSq_nonneg_tight B₀ ⟨n, hlt⟩
    have hAn := hA ⟨n, hlt⟩
    rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B₀ n hn, pow_succ]
    exact mul_le_mul (ih (by omega)) hAn hnn (pow_nonneg (hnn.trans hAn) n)

theorem gramDet_le_pow_of_rowNorm {k : Nat} (B₀ : Hex.Matrix Int k k) (hind0 : B₀.independent)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀) :
    ((Hex.GramSchmidt.Int.gramDet B₀ k le_rfl : Nat) : Rat) ≤ (A₀ : Rat) ^ k := by
  rw [Hex.GramSchmidt.Int.gramDet_eq_prod_normSq B₀ hind0 k le_rfl]
  exact gsnp_le_pow_tight B₀ (A₀ : Rat)
    (fun i => (gso_normSq_le_rowNorm B₀ i).trans (by exact_mod_cast hA₀ i)) k le_rfl

/-- Two bases of the same lattice have the same full Gram determinant. -/
theorem lattice_gramDet_eq {k : Nat} (B₀ B : Hex.Matrix Int k k) (hk : 0 < k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v) :
    Hex.GramSchmidt.Int.gramDet B k le_rfl = Hex.GramSchmidt.Int.gramDet B₀ k le_rfl := by
  have hmul : ∀ (C C' : Hex.Matrix Int k k),
      (∀ r : Fin k, ∃ u : _root_.Vector Int k, Hex.Matrix.vecMul u C = C'.row r) →
      ∃ U : _root_.Matrix (Fin k) (Fin k) Int,
        U * HexMatrixTheory.matrixEquiv C = HexMatrixTheory.matrixEquiv C' := by
    intro C C' h
    choose U hU using h
    refine ⟨_root_.Matrix.of (fun r c => (U r)[c]), ?_⟩
    ext r col
    rw [Matrix.mul_apply, HexMatrixTheory.matrixEquiv_apply]
    have hentry := congrArg (fun v : _root_.Vector Int k => v[col]) (hU r)
    rw [vecMul_entry_tight] at hentry
    calc
      ∑ c : Fin k, _root_.Matrix.of (fun r c => (U r)[c]) r c * HexMatrixTheory.matrixEquiv C c col
          = ∑ c : Fin k, (U r)[c] * (C.row c)[col] := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.of_apply, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row]
      _ = (C'.row r)[col] := hentry
      _ = C'[r][col] := Hex.Matrix.getElem_row C' r col
  obtain ⟨U, hU⟩ := hmul B B₀
    (fun r => (hlattice (B₀.row r)).mpr (Hex.Matrix.row_memLattice B₀ r))
  obtain ⟨U', hU'⟩ := hmul B₀ B
    (fun r => (hlattice (B.row r)).mp (Hex.Matrix.row_memLattice B r))
  have hd0 : (HexMatrixTheory.matrixEquiv B₀).det = U.det * (HexMatrixTheory.matrixEquiv B).det := by
    rw [← hU, Matrix.det_mul]
  have hd : (HexMatrixTheory.matrixEquiv B).det = U'.det * (HexMatrixTheory.matrixEquiv B₀).det := by
    rw [← hU', Matrix.det_mul]
  have hgd0 : 0 < Hex.GramSchmidt.Int.gramDet B₀ k le_rfl :=
    Hex.GramSchmidt.Int.gramDet_pos B₀ hind0 k le_rfl hk
  have hne : (HexMatrixTheory.matrixEquiv B₀).det ≠ 0 := by
    intro h0
    have hsq := bkzGramDet_square B₀
    rw [h0] at hsq
    omega
  have hab : U.det * U'.det = 1 := by
    have h1 : (HexMatrixTheory.matrixEquiv B₀).det * (U.det * U'.det) =
        (HexMatrixTheory.matrixEquiv B₀).det * 1 := by
      calc (HexMatrixTheory.matrixEquiv B₀).det * (U.det * U'.det)
          = U.det * (U'.det * (HexMatrixTheory.matrixEquiv B₀).det) := by ring
        _ = U.det * (HexMatrixTheory.matrixEquiv B).det := by rw [← hd]
        _ = (HexMatrixTheory.matrixEquiv B₀).det := hd0.symm
        _ = (HexMatrixTheory.matrixEquiv B₀).det * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hne h1
  have hunit : U.det = 1 ∨ U.det = -1 :=
    Int.isUnit_iff.mp ⟨⟨U.det, U'.det, hab, (mul_comm _ _).trans hab⟩, rfl⟩
  have hsq : (HexMatrixTheory.matrixEquiv B).det ^ 2 = (HexMatrixTheory.matrixEquiv B₀).det ^ 2 := by
    rcases hunit with h | h <;> rw [hd0, h] <;> ring
  have e1 := bkzGramDet_square B
  have e2 := bkzGramDet_square B₀
  have : ((Hex.GramSchmidt.Int.gramDet B k le_rfl : Nat) : Int) =
      ((Hex.GramSchmidt.Int.gramDet B₀ k le_rfl : Nat) : Int) := by rw [e1, e2, hsq]
  exact_mod_cast this

theorem one_le_gsnp_tight {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent) (j : Nat)
    (hj : j ≤ k) :
    (1 : Rat) ≤ Hex.GramSchmidt.Int.gramSchmidtNormProduct B j hj := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; rw [gsnp_zero_tight]
  · rw [← Hex.GramSchmidt.Int.gramDet_eq_prod_normSq B hind j hj]
    have h1 : 1 ≤ Hex.GramSchmidt.Int.gramDet B j hj :=
      Hex.GramSchmidt.Int.gramDet_pos B hind j hj hpos
    exact_mod_cast h1

/-- Lovász telescoping lifted to Gram-Schmidt norm products:
`gsnp(j) * ‖b*_j‖^(2d) ≤ α^{T(d)} * gsnp(j + d)`. -/
theorem gso_prefix_lower {k : Nat} (B : Hex.Matrix Int k k)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (j : Nat) (hj : j < k) :
    ∀ (d n : Nat) (hn : n ≤ k) (_hdn : j + d = n),
      Hex.GramSchmidt.Int.gramSchmidtNormProduct B j (by omega) *
          (((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq) ^ d ≤
        (50 / 37 : Rat) ^ triNum d * Hex.GramSchmidt.Int.gramSchmidtNormProduct B n hn := by
  intro d
  induction d with
  | zero =>
    intro n hn hdn
    subst hdn
    simp [triNum]
  | succ d ih =>
    intro n hn hdn
    subst hdn
    have hd : j + d ≤ k := by omega
    have hjd : j + d < k := by omega
    have hih := ih (j + d) hd rfl
    have hnn_j := basis_normSq_nonneg_tight B ⟨j, hj⟩
    have hnn_n := basis_normSq_nonneg_tight B ⟨j + d, hjd⟩
    have hg_n := gsnp_nonneg_tight B (j + d) hd
    have htele := Hex.Internal.LLLCore.teleBoundAdd B hred
      (by norm_num : (1 / 2 : Rat) * (1 / 2) < 99 / 100) j d hjd
    have hα : (1 : Rat) / ((99 : Rat) / 100 - 1 / 2 * (1 / 2)) = 50 / 37 := by norm_num
    rw [hα] at htele
    have htele' : ((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq ≤
        (50 / 37 : Rat) ^ d * ((Hex.GramSchmidt.Int.basis B).row ⟨j + d, hjd⟩).normSq := htele
    have hsucc : Hex.GramSchmidt.Int.gramSchmidtNormProduct B (j + (d + 1)) hn =
        Hex.GramSchmidt.Int.gramSchmidtNormProduct B (j + d) hd *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j + d, hjd⟩).normSq :=
      Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B (j + d) hn
    rw [hsucc, pow_succ]
    have hαT : (0 : Rat) ≤ (50 / 37 : Rat) ^ triNum d := by positivity
    calc Hex.GramSchmidt.Int.gramSchmidtNormProduct B j (by omega) *
          (((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq ^ d *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq)
        = (Hex.GramSchmidt.Int.gramSchmidtNormProduct B j (by omega) *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq ^ d) *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq := by ring
      _ ≤ ((50 / 37 : Rat) ^ triNum d * Hex.GramSchmidt.Int.gramSchmidtNormProduct B (j + d) hd) *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq :=
          mul_le_mul_of_nonneg_right hih hnn_j
      _ ≤ ((50 / 37 : Rat) ^ triNum d * Hex.GramSchmidt.Int.gramSchmidtNormProduct B (j + d) hd) *
            ((50 / 37 : Rat) ^ d * ((Hex.GramSchmidt.Int.basis B).row ⟨j + d, hjd⟩).normSq) :=
          mul_le_mul_of_nonneg_left htele' (mul_nonneg hαT hg_n)
      _ = (50 / 37 : Rat) ^ (triNum d + d) *
            (Hex.GramSchmidt.Int.gramSchmidtNormProduct B (j + d) hd *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j + d, hjd⟩).normSq) := by
          rw [pow_add]; ring

/-- **Determinant (Hadamard) bound on the Gram-Schmidt norms of an LLL-reduced basis**:
`(‖b*_j‖²)^(k-j) ≤ α^{T(k-j)} * A₀^k` with `α = 50/37`, `T(m) = m (m - 1) / 2`. -/
theorem lll_gso_normSq_pow_le_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent) (hind : B.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (j : Fin k) :
    (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ (k - j.val) ≤
      (50 / 37 : Rat) ^ triNum (k - j.val) * (A₀ : Rat) ^ k := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hpre := gso_prefix_lower B hred j.val j.isLt (k - j.val) k le_rfl (by omega)
  have hg1 := one_le_gsnp_tight B hind j.val j.isLt.le
  have hBnn := basis_normSq_nonneg_tight B j
  have hαT : (0 : Rat) ≤ (50 / 37 : Rat) ^ triNum (k - j.val) := by positivity
  have hdet : ((Hex.GramSchmidt.Int.gramDet B k le_rfl : Nat) : Rat) =
      ((Hex.GramSchmidt.Int.gramDet B₀ k le_rfl : Nat) : Rat) := by
    exact_mod_cast lattice_gramDet_eq B₀ B hk hind0 hlattice
  have hhad := gramDet_le_pow_of_rowNorm B₀ hind0 A₀ hA₀
  have hgk : Hex.GramSchmidt.Int.gramSchmidtNormProduct B k le_rfl =
      ((Hex.GramSchmidt.Int.gramDet B k le_rfl : Nat) : Rat) :=
    (Hex.GramSchmidt.Int.gramDet_eq_prod_normSq B hind k le_rfl).symm
  calc (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ (k - j.val)
      = 1 * (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ (k - j.val) := (one_mul _).symm
    _ ≤ Hex.GramSchmidt.Int.gramSchmidtNormProduct B j.val (by omega) *
          (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ (k - j.val) :=
        mul_le_mul_of_nonneg_right hg1 (pow_nonneg hBnn _)
    _ ≤ (50 / 37 : Rat) ^ triNum (k - j.val) *
          Hex.GramSchmidt.Int.gramSchmidtNormProduct B k le_rfl := hpre
    _ = (50 / 37 : Rat) ^ triNum (k - j.val) *
          ((Hex.GramSchmidt.Int.gramDet B k le_rfl : Nat) : Rat) := by rw [hgk]
    _ ≤ (50 / 37 : Rat) ^ triNum (k - j.val) * (A₀ : Rat) ^ k :=
        mul_le_mul_of_nonneg_left (hdet.le.trans hhad) hαT

/-! ## Root-free cleared-denominator profile -/

def tightRootGo (A : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi else
      if A ≤ ((lo + hi) / 2) ^ 8 then tightRootGo A fuel lo ((lo + hi) / 2)
      else tightRootGo A fuel ((lo + hi) / 2) hi

theorem tightRootGo_pow (A : Nat) :
    ∀ (fuel lo hi : Nat), A ≤ hi ^ 8 → A ≤ tightRootGo A fuel lo hi ^ 8 := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h; simpa [tightRootGo] using h
  | succ f ih =>
    intro lo hi h
    simp only [tightRootGo]
    split_ifs with h1 h2
    · exact h
    · exact ih lo _ h2
    · exact ih _ hi h

/-- Upper `8`-th root of `A` (within `1` of the true value). -/
def tightRoot8 (A : Nat) : Nat := tightRootGo A 80 0 (2 ^ (Nat.log2 A / 8 + 2))

theorem le_tightRoot8_pow (A : Nat) : A ≤ tightRoot8 A ^ 8 := by
  refine tightRootGo_pow A 80 0 _ ?_
  have h1 : A < 2 ^ (Nat.log2 A + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 A + 1) ≤ (2 ^ (Nat.log2 A / 8 + 2)) ^ 8 := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (h1.trans_le h2).le

theorem one_le_tightRoot8 {A : Nat} (hA : 1 ≤ A) : 1 ≤ tightRoot8 A := by
  by_contra h
  have h0 : tightRoot8 A = 0 := by omega
  have := le_tightRoot8_pow A
  rw [h0] at this
  simp at this
  omega

/-- Scaling denominator: `tightD k = 80^(k-1) * 37^(k-1)`. -/
def tightD (k : Nat) : Nat := 80 ^ (k - 1) * 37 ^ (k - 1)

/-- Quantisation index `⌈8 j / (k - j)⌉`. -/
def tightC (k j : Nat) : Nat := (8 * j + (k - j) - 1) / (k - j)

/-- Determinant-based scaled GSO bound: `‖b*_j‖² * D ≤ 93^(m-1) 80^j 37^(k-1) A A8^c`. -/
def tightX23 (k A j : Nat) : Nat :=
  93 ^ (k - j - 1) * 80 ^ j * 37 ^ (k - 1) * A * tightRoot8 A ^ tightC k j

/-- Old top-index scaled GSO bound `‖b*_j‖² * D ≤ 50^(k-1-j) 37^j 80^(k-1) A`. -/
def tightX1 (k A j : Nat) : Nat := 50 ^ (k - 1 - j) * 37 ^ j * 80 ^ (k - 1) * A

def tightX (k A j : Nat) : Nat := min (tightX23 k A j) (tightX1 k A j)

def tightScan (xs : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let r := tightScan xs n
    let x := xs n
    (r.1 + x, max r.2 (4 * x + r.1))

theorem tightScan_fst (xs : Nat → Nat) (n : Nat) :
    (tightScan xs n).1 = ∑ j ∈ Finset.range n, xs j := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tightScan, ih, Finset.sum_range_succ]

theorem tightScan_snd_ge (xs : Nat → Nat) (n i : Nat) (hi : i < n) :
    4 * xs i + ∑ j ∈ Finset.range i, xs j ≤ (tightScan xs n).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [tightScan]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact (ih h).trans (le_max_left _ _)
    · subst h
      exact le_max_of_le_right (le_of_eq (by rw [tightScan_fst]))

/-- The scanned row-norm certificate: `max_i (4 X_i + ∑_{j<i} X_j)`. -/
def tightM (k A : Nat) : Nat := (tightScan (tightX k A) k).2

/-- The `Bool` check: with `L² ≤ 9 * 225^(s-1) / 74^(s-1)` and `‖row‖² * 4D ≤ M`,
every post-insert entry is `< 2^144`. -/
def tightCheckAt (k s A : Nat) : Bool :=
  decide (9 * 225 ^ (s - 1) * tightM k A < 74 ^ (s - 1) * (4 * tightD k) * (2 ^ 144) ^ 2)

/-- Post-insertion check at maximum dimension `n` (entries `< 2^(riscvDimensionEntryBits n)`). -/
def postInsertTightCheck (n k beta : Nat) : Bool :=
  tightCheckAt k (min k beta) (k * (2 ^ riscvDimensionEntryBits n) ^ 2)

theorem tightX23_cast (k A j : Nat) (hj : j < k) :
    (tightX23 k A j : Rat) = (93 / 80 : Rat) ^ (k - j - 1) * (A : Rat) *
      (tightRoot8 A : Rat) ^ tightC k j * (tightD k : Rat) := by
  obtain ⟨m', hm'⟩ : ∃ m', m' = k - j - 1 := ⟨_, rfl⟩
  have hk1 : k - 1 = m' + j := by omega
  simp only [tightX23, tightD]
  push_cast
  rw [← hm', hk1, div_pow]
  field_simp
  ring

theorem tightX1_cast (k A j : Nat) (hj : j < k) :
    (tightX1 k A j : Rat) = (50 / 37 : Rat) ^ (k - 1 - j) * (A : Rat) * (tightD k : Rat) := by
  obtain ⟨e, he⟩ : ∃ e, e = k - 1 - j := ⟨_, rfl⟩
  have hk1 : k - 1 = e + j := by omega
  simp only [tightX1, tightD]
  push_cast
  rw [← he, hk1, div_pow]
  field_simp
  ring

/-- **Scaled GSO bound** (min of the old top-index bound and the determinant-based bound). -/
theorem tightX_bound {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent) (hind : B.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A : Nat) (hA1 : 1 ≤ A) (hA : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (A : Int))
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (j : Fin k) :
    (((Hex.GramSchmidt.Int.basis B).row j).normSq) * (tightD k : Rat) ≤
      (tightX k A j.val : Rat) := by
  have hBnn := basis_normSq_nonneg_tight B j
  have hjk : j.val < k := j.isLt
  have hD : (0 : Rat) ≤ (tightD k : Rat) := by positivity
  -- Old bound.
  have hF1 : (((Hex.GramSchmidt.Int.basis B).row j).normSq) * (tightD k : Rat) ≤
      (tightX1 k A j.val : Rat) := by
    have h := lll_reduced_gso_normSq_le B₀ B hind0 hlattice (A : Int) hA (δ := 99 / 100)
      (by norm_num) (by norm_num) hred j
    norm_num only [show (1 : Rat) / ((99 : Rat) / 100 - 1 / 4) = 50 / 37 by norm_num] at h
    rw [tightX1_cast k A j.val hjk]
    have h' : (((Hex.GramSchmidt.Int.basis B).row j).normSq) ≤
        (50 / 37 : Rat) ^ (k - 1 - j.val) * (A : Rat) := by
      simpa only [Int.cast_natCast] using h
    exact mul_le_mul_of_nonneg_right h' hD
  -- Determinant bound.
  have hF23 : (((Hex.GramSchmidt.Int.basis B).row j).normSq) * (tightD k : Rat) ≤
      (tightX23 k A j.val : Rat) := by
    have hpow := lll_gso_normSq_pow_le_99_100 B₀ B hind0 hind hlattice (A : Int) hA hred j
    simp only [Int.cast_natCast] at hpow
    rw [tightX23_cast k A j.val hjk]
    obtain ⟨m', hm'⟩ : ∃ m', k - j.val = m' + 1 := ⟨k - j.val - 1, by omega⟩
    have hA8 : (1 : Rat) ≤ (tightRoot8 A : Rat) := by exact_mod_cast one_le_tightRoot8 hA1
    have hAq : (1 : Rat) ≤ (A : Rat) := by exact_mod_cast hA1
    have hA_le : (A : Rat) ≤ ((tightRoot8 A : Rat)) ^ 8 := by exact_mod_cast le_tightRoot8_pow A
    have hcm : 8 * j.val ≤ tightC k j.val * (k - j.val) := by
      have hdiv := Nat.div_add_mod' (8 * j.val + (k - j.val) - 1) (k - j.val)
      have hmod := Nat.mod_lt (8 * j.val + (k - j.val) - 1) (show 0 < k - j.val by omega)
      unfold tightC
      omega
    set Y : Rat := (93 / 80 : Rat) ^ (k - j.val - 1) * (A : Rat) *
      (tightRoot8 A : Rat) ^ tightC k j.val with hY
    have hYnn : 0 ≤ Y := by positivity
    have h1 : ((k - j.val - 1) * (k - j.val)) = 2 * triNum (k - j.val) := by
      rw [hm']
      have := triNum_two_mul_add (m' + 1)
      simp only [Nat.add_sub_cancel]
      nlinarith [this]
    have hr : (A : Rat) ^ j.val ≤ (tightRoot8 A : Rat) ^ (tightC k j.val * (k - j.val)) := by
      calc (A : Rat) ^ j.val ≤ (((tightRoot8 A : Rat)) ^ 8) ^ j.val :=
            pow_le_pow_left₀ (by positivity) hA_le _
        _ = (tightRoot8 A : Rat) ^ (8 * j.val) := by rw [← pow_mul]
        _ ≤ (tightRoot8 A : Rat) ^ (tightC k j.val * (k - j.val)) :=
            pow_le_pow_right₀ hA8 hcm
    have hYpow : (50 / 37 : Rat) ^ triNum (k - j.val) * (A : Rat) ^ k ≤ Y ^ (k - j.val) := by
      have hk' : k = (k - j.val) + j.val := by omega
      calc (50 / 37 : Rat) ^ triNum (k - j.val) * (A : Rat) ^ k
          = (50 / 37 : Rat) ^ triNum (k - j.val) * ((A : Rat) ^ (k - j.val) * (A : Rat) ^ j.val) := by
            rw [← pow_add, ← hk']
        _ ≤ ((93 / 80 : Rat) ^ 2) ^ triNum (k - j.val) *
              ((A : Rat) ^ (k - j.val) *
                (tightRoot8 A : Rat) ^ (tightC k j.val * (k - j.val))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
              (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = Y ^ (k - j.val) := by
            rw [hY, mul_pow, mul_pow, ← pow_mul, ← pow_mul, h1, pow_mul]
            ring
    have hBY : (((Hex.GramSchmidt.Int.basis B).row j).normSq) ≤ Y :=
      (pow_le_pow_iff_left₀ hBnn hYnn (by omega)).mp (hpow.trans hYpow)
    exact mul_le_mul_of_nonneg_right hBY hD
  rw [tightX, Nat.cast_min]
  exact le_min hF23 hF1

/-- **Tight row-norm certificate.** -/
theorem tight_rowNorm_mul_le {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent) (hind : B.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A : Nat) (hA1 : 1 ≤ A) (hA : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (A : Int))
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    (bkzRowNorm B i : Rat) * (4 * (tightD k : Rat)) ≤
      ((4 * tightX k A i.val + ∑ j ∈ Finset.range i.val, tightX k A j : Nat) : Rat) := by
  have hD : (0 : Rat) ≤ (tightD k : Rat) := by positivity
  rw [bkzRowNorm_gso_decomp]
  have hμ : ∀ j : Fin i.val,
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 ≤
        (1 : Rat) / 4 := by
    intro j
    have hs := hred.1 i.val j.val i.isLt j.isLt
    have hsq :
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ ≤
        (1 / 2 : Rat) * (1 / 2) := hs
    rw [pow_two]
    linarith
  have hS : (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) ≤
      ∑ j : Fin i.val, (1 / 4 : Rat) *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hμ j) (basis_normSq_nonneg_tight B _)
  have e1 : (4 * (tightD k : Rat)) * (∑ j : Fin i.val, (1 / 4 : Rat) *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) =
      ∑ j : Fin i.val, ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq *
        (tightD k : Rat) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hbi := tightX_bound B₀ B hind0 hind hlattice A hA1 hA hred i
  have hbj : ∀ j : Fin i.val,
      ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq * (tightD k : Rat) ≤
        (tightX k A j.val : Rat) := fun j =>
    tightX_bound B₀ B hind0 hind hlattice A hA1 hA hred ⟨j.val, by omega⟩
  have hsumj : (∑ j : Fin i.val,
      ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq * (tightD k : Rat)) ≤
      ∑ j ∈ Finset.range i.val, (tightX k A j : Rat) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (tightX k A j : Rat)) i.val]
    exact Finset.sum_le_sum fun j _ => hbj j
  push_cast
  calc (((Hex.GramSchmidt.Int.basis B).row i).normSq + (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq)) * (4 * (tightD k : Rat))
      ≤ (((Hex.GramSchmidt.Int.basis B).row i).normSq + ∑ j : Fin i.val, (1 / 4 : Rat) *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) * (4 * (tightD k : Rat)) :=
        mul_le_mul_of_nonneg_right (add_le_add_right hS _) (by positivity)
    _ = 4 * (((Hex.GramSchmidt.Int.basis B).row i).normSq * (tightD k : Rat)) +
          (4 * (tightD k : Rat)) * (∑ j : Fin i.val, (1 / 4 : Rat) *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) := by ring
    _ = 4 * (((Hex.GramSchmidt.Int.basis B).row i).normSq * (tightD k : Rat)) +
          ∑ j : Fin i.val, ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq *
            (tightD k : Rat) := by rw [e1]
    _ ≤ 4 * (tightX k A i.val : Rat) + ∑ j ∈ Finset.range i.val, (tightX k A j : Rat) :=
        add_le_add (by linarith) hsumj

theorem tight_rowNorm_le_tightM {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent) (hind : B.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A : Nat) (hA1 : 1 ≤ A) (hA : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (A : Int))
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    bkzRowNorm B i * (4 * (tightD k : Int)) ≤ (tightM k A : Int) := by
  have h := tight_rowNorm_mul_le B₀ B hind0 hind hlattice A hA1 hA hred i
  have h2 : (4 * tightX k A i.val + ∑ j ∈ Finset.range i.val, tightX k A j) ≤ tightM k A :=
    tightScan_snd_ge (tightX k A) k i.val i.isLt
  have h3 : ((4 * tightX k A i.val + ∑ j ∈ Finset.range i.val, tightX k A j : Nat) : Rat) ≤
      (tightM k A : Rat) := by exact_mod_cast h2
  have h4 := h.trans h3
  exact_mod_cast h4

theorem postInsertTight_all_of_list {n beta : Nat}
    (h : (List.range n).all (fun i => postInsertTightCheck n (i + 1) beta) = true) :
    ∀ j, 1 ≤ j → j ≤ n → postInsertTightCheck n j beta = true := by
  intro j hj1 hjn
  rw [List.all_eq_true] at h
  have := h (j - 1) (List.mem_range.mpr (by omega))
  rwa [show j - 1 + 1 = j by omega] at this

end HermiteSVP.Bkz
