module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Foundations for Primal Basis Compression

Pure-Mathlib unconditional foundations (Sections 1–3) for Project 1 (Primal Basis Compression):

1. **Norms, `rootDet`, Frobenius Bounds, Spectral Determinant Bound, and Perturbation Transfer:**
   - `opNorm_le_frobNorm`, `frobNorm_le_of_upperTriangular`,
     `frobNorm_le_of_upperTriangular_uniform` (saving the `√2` upper-triangular factor).
   - `abs_det_le_of_bound` (pure spectral proof via `Aᵀ * A`, zero `MeasureTheory` dependency).
   - `transfer_of_relative_error` for arbitrary `‖F‖₂ ≤ η < 1`.

2. **Generalized Min-Covolume Prefix Spread (`min_prefix_spread`):**
   - For any rank `t ≥ 1`, positive GS lengths `r : Fin t → ℝ`, and arbitrary step ratio
     `r_i ≤ q * r_{i+1}` (`q ≥ 1`), selects `1 ≤ k ≤ t` minimizing `(∏_{i < k} r_i)^(1/k)` with
     `g_k ≤ g_t` and two-sided spread `r_a / r_b ≤ q^(k - 1)` for all `a, b < k`.

3. **Diagonal Scaling & Diagonal Flooring (`diagonalFloor`):**
   - Exact lifting soundness `‖A *ᵥ z‖₂ ≤ ‖A_fl *ᵥ z‖₂`, triangularity & size-reduction
     preservation, exact determinant/covolume scaling, spread reduction
     `max r'_i / min r'_j ≤ max 1 (max r_i / τ)`, and exact worst-case covolume product/power
     bounds `∏ d_i ≤ ∏_{m < k} max 1 (q^m / (M / τ)) ≤ q^((k - 1 - L)(k - L) / 2)`.
-/

@[expose] public section

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Primal

/-! ## 1. Core Definitions, Norms, `rootDet`, and Spectral Determinant Bound -/

/-- Real `n × n` matrix. -/
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Integer `n × n` matrix. -/
abbrev IntMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Ambient `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Continuous linear map induced by a real square matrix on `ℝ^n`. -/
noncomputable abbrev action {n : ℕ} (A : Square n) : Space n →L[ℝ] Space n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

/-- Cast an integer matrix entrywise into `ℝ`. -/
def castIntMatrix {n : ℕ} (Z : IntMatrix n) : Square n :=
  Z.map (fun z : ℤ => (z : ℝ))

/-- Cast an integer vector entrywise into `Fin n → ℝ`. -/
def realVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (z i : ℝ)

/-- Embed an integer vector into `EuclideanSpace ℝ (Fin n)`. -/
def intVec {n : ℕ} (z : Fin n → ℤ) : Space n :=
  WithLp.toLp 2 (realVec z)

/-- Euclidean `ℓ₂`-norm of a coordinate vector `v : Fin n → ℝ`. -/
noncomputable def l2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

/-- Frobenius norm `√(∑_{i, j} A_{ij}²)` of a real matrix. -/
noncomputable def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)

/-- Determinant-relative scale `d^(1/n)`. -/
noncomputable def rootDet (d : ℝ) (n : ℕ) : ℝ :=
  d ^ ((n : ℝ)⁻¹)

/-- Leading `k × k` principal submatrix of a `t × t` matrix. -/
def leading {t k : ℕ} (A : Square t) (hkt : k ≤ t) : Square k :=
  A.submatrix (Fin.castLE hkt) (Fin.castLE hkt)

theorem leading_isUpperTriangular {t k : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (hkt : k ≤ t) : (leading A hkt).IsUpperTriangular := by
  intro i j hij
  exact htri (show Fin.castLE hkt j < Fin.castLE hkt i from hij)

/-- Zero-pad an integer vector from `Fin k` to `Fin t` (`k ≤ t`). -/
def padVec {t k : ℕ} (_hkt : k ≤ t) (z : Fin k → ℤ) : Fin t → ℤ :=
  fun i => if hi : i.val < k then z ⟨i.val, hi⟩ else 0

theorem rootDet_nonneg {d : ℝ} {n : ℕ} (hd : 0 ≤ d) : 0 ≤ rootDet d n :=
  Real.rpow_nonneg hd _

theorem rootDet_pos {d : ℝ} {n : ℕ} (hd : 0 < d) : 0 < rootDet d n :=
  Real.rpow_pos_of_pos hd _

theorem rootDet_mul {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootDet (a * b) n = rootDet a n * rootDet b n := by
  simp only [rootDet, Real.mul_rpow ha hb]

theorem rootDet_pow {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0) :
    rootDet (a ^ n) n = a :=
  Real.pow_rpow_inv_natCast ha hn

theorem rootDet_pow_self {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hn : n ≠ 0) :
    (rootDet d n) ^ n = d :=
  Real.rpow_inv_natCast_pow hd hn

theorem rootDet_le_rootDet {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) :
    rootDet a n ≤ rootDet b n :=
  Real.rpow_le_rpow ha hab (by positivity)

/-- Exact root-free comparison of normalized scales from squared Gram determinants. -/
theorem gram_scale_le_iff {a b : ℝ} {i j : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : i ≠ 0) (hj : j ≠ 0) :
    rootDet (Real.sqrt a) i ≤ rootDet (Real.sqrt b) j ↔ a ^ j ≤ b ^ i := by
  have hia : 0 ≤ rootDet (Real.sqrt a) i := rootDet_nonneg (Real.sqrt_nonneg _)
  have hjb : 0 ≤ rootDet (Real.sqrt b) j := rootDet_nonneg (Real.sqrt_nonneg _)
  have hpowA : (rootDet (Real.sqrt a) i) ^ i = Real.sqrt a :=
    rootDet_pow_self (Real.sqrt_nonneg _) hi
  have hpowB : (rootDet (Real.sqrt b) j) ^ j = Real.sqrt b :=
    rootDet_pow_self (Real.sqrt_nonneg _) hj
  have hq : i * j * 2 ≠ 0 := by positivity
  have hEqA : (rootDet (Real.sqrt a) i) ^ (i * j * 2) = a ^ j := by
    rw [show i * j * 2 = i * 2 * j by ring, pow_mul, pow_mul, hpowA, Real.sq_sqrt ha]
  have hEqB : (rootDet (Real.sqrt b) j) ^ (i * j * 2) = b ^ i := by
    rw [show i * j * 2 = j * 2 * i by ring, pow_mul, pow_mul, hpowB, Real.sq_sqrt hb]
  rw [← hEqA, ← hEqB]
  exact (pow_le_pow_iff_left₀ hia hjb hq).symm

theorem castIntMatrix_det {n : ℕ} (Z : IntMatrix n) :
    (castIntMatrix Z).det = (Z.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Z).symm

theorem castIntMatrix_mulVec {n : ℕ} (Z : IntMatrix n) (z : Fin n → ℤ) :
    castIntMatrix Z *ᵥ realVec z = realVec (Z *ᵥ z) := by
  ext i
  simp only [castIntMatrix, realVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul]

theorem l2Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l2Norm v :=
  norm_nonneg _

theorem l2Norm_sq {n : ℕ} (v : Fin n → ℝ) :
    (l2Norm v) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  simpa only [l2Norm] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

theorem l2Norm_eq_sqrt {n : ℕ} (v : Fin n → ℝ) :
    l2Norm v = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  rw [← l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg v)]

theorem l2Norm_mulVec {n : ℕ} (A : Square n) (x : Fin n → ℝ) :
    l2Norm (A *ᵥ x) = ‖action A (WithLp.toLp 2 x)‖ := by
  rw [l2Norm, ← Matrix.toEuclideanCLM_toLp]

theorem l2Norm_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, norm_eq_zero]
  constructor
  · intro h
    funext i
    exact congrArg (fun x : Space n => x i) h
  · intro h
    rw [h]
    rfl

theorem realVec_injective {n : ℕ} : Function.Injective (@realVec n) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

theorem realVec_ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) : realVec z ≠ 0 := by
  intro h
  apply hz
  apply realVec_injective
  rw [h]
  funext i
  simp only [realVec, Pi.zero_apply, Int.cast_zero]

theorem intVec_ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) : intVec z ≠ 0 := by
  intro h
  apply realVec_ne_zero hz
  funext i
  exact congrArg (fun x : Space n => x i) h

theorem frobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (frobNorm A) ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  unfold frobNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Euclidean operator norm is bounded by the Frobenius norm. -/
theorem opNorm_le_frobNorm {n : ℕ} (E : Square n) :
    ‖action E‖ ≤ frobNorm E := by
  refine (action E).opNorm_le_bound (frobNorm_nonneg E) fun x => ?_
  have hrow (i : Fin n) :
      ((action E x) i) ^ 2 ≤ (∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => E i j) (fun j => x j)
    simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      EuclideanSpace.real_norm_sq_eq] using hcs
  apply le_of_sq_le_sq _ (mul_nonneg (frobNorm_nonneg E) (norm_nonneg x))
  calc
    ‖action E x‖ ^ 2 = ∑ i : Fin n, ((action E x) i) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (action E x)
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 := by
      rw [← Finset.sum_mul]
    _ = (frobNorm E * ‖x‖) ^ 2 := by
      rw [mul_pow, frobNorm_sq]

/-- Tightened Frobenius norm bound for an upper-triangular matrix with per-column bounds:
`‖F‖_F ≤ √(∑_{j} (j + 1) * c_j²)`. -/
theorem frobNorm_le_of_upperTriangular {n : ℕ} (F : Square n)
    (htri : F.IsUpperTriangular) (c : Fin n → ℝ)
    (hF : ∀ i j, i ≤ j → |F i j| ≤ c j) :
    frobNorm F ≤ Real.sqrt (∑ j : Fin n, ((j.val + 1 : ℝ) * (c j) ^ 2)) := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcol : ∑ i : Fin n, (F i j) ^ 2 ≤
      ∑ i : Fin n, if i ≤ j then (c j) ^ 2 else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hij
    · rw [← sq_abs (F i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF i j hij) 2
    · have hlt : j < i := lt_of_not_ge hij
      rw [htri hlt, zero_pow two_ne_zero]
  refine hcol.trans_eq ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun i : Fin n => i ≤ j)).card = j.val + 1 := by
    have heq : Finset.univ.filter (fun i : Fin n => i ≤ j) = Finset.Iic j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [heq, Fin.card_Iic]
  rw [hcard]
  push_cast
  rfl

/-- Equivalent double-sum form of the upper-triangular Frobenius sum:
`∑_{i ≤ j} c_j² = ∑_{j} (j + 1) * c_j²`. -/
theorem sum_upperTriangular_eq {n : ℕ} (c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then (c j) ^ 2 else 0) =
      ∑ j : Fin n, ((j.val + 1 : ℝ) * (c j) ^ 2) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun i : Fin n => i ≤ j)).card = j.val + 1 := by
    have heq : Finset.univ.filter (fun i : Fin n => i ≤ j) = Finset.Iic j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [heq, Fin.card_Iic]
  rw [hcard]
  push_cast
  rfl

private theorem two_mul_sum_succ (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, (j + 1)) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Uniform upper-triangular Frobenius bound saving the `√2` factor:
`‖F‖_F ≤ √(n * (n + 1) / 2) * C`. -/
theorem frobNorm_le_of_upperTriangular_uniform {n : ℕ} (F : Square n)
    (htri : F.IsUpperTriangular) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i j, i ≤ j → |F i j| ≤ C) :
    frobNorm F ≤ Real.sqrt (((n : ℝ) * ((n : ℝ) + 1)) / 2) * C := by
  have h1 := frobNorm_le_of_upperTriangular F htri (fun _ => C) hF
  have hsum : (∑ j : Fin n, ((j.val + 1 : ℝ) * C ^ 2)) =
      (((n : ℝ) * ((n : ℝ) + 1)) / 2) * C ^ 2 := by
    rw [← Finset.sum_mul]
    congr 1
    have hnat : 2 * (∑ j : Fin n, (j.val + 1)) = n * (n + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) n]
      exact two_mul_sum_succ n
    have hreal : (2 : ℝ) * (∑ j : Fin n, (j.val + 1 : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  refine h1.trans_eq ?_
  rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq hC]

private theorem action_mul_apply {n : ℕ} (A B : Square n) (x : Space n) :
    action (A * B) x = action A (action B x) :=
  DFunLike.congr_fun (map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B) x

private theorem action_add_one {n : ℕ} (E : Square n) (x : Space n) :
    action (1 + E) x = x + action E x := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  change f (1 + E) x = x + f E x
  rw [map_add, map_one]
  rfl

private theorem action_smul_apply {n : ℕ} (s : ℝ) (A : Square n) (x : Space n) :
    action (s • A) x = s • action A x :=
  DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) s A) x

/-- Spectral proof of `|det A| ≤ c^n` whenever `‖A x‖ ≤ c * ‖x‖` for all `x` (`c ≥ 0`). -/
theorem abs_det_le_of_bound {n : ℕ} (A : Square n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Space n, ‖action A x‖ ≤ c * ‖x‖) : |A.det| ≤ c ^ n := by
  let M : Square n := Aᵀ * A
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  have heig_eq (i : Fin n) :
      hM.eigenvalues i = ‖action A (hM.eigenvectorBasis i)‖ ^ 2 := by
    have he := hM.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at he
    rw [he]
    have hdot :
        dotProduct (⇑(hM.eigenvectorBasis i)) (M *ᵥ ⇑(hM.eigenvectorBasis i)) =
          dotProduct (A *ᵥ ⇑(hM.eigenvectorBasis i)) (A *ᵥ ⇑(hM.eigenvectorBasis i)) := by
      simp only [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hdot, EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, sq]
  have heig_nonneg (i : Fin n) : 0 ≤ hM.eigenvalues i := by
    rw [heig_eq i]
    exact sq_nonneg _
  have heig_le (i : Fin n) : hM.eigenvalues i ≤ c ^ 2 := by
    rw [heig_eq i]
    have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hAx : ‖action A (hM.eigenvectorBasis i)‖ ≤ c := by
      simpa only [hnorm, mul_one] using h (hM.eigenvectorBasis i)
    exact pow_le_pow_left₀ (norm_nonneg _) hAx 2
  have hdet_sq : |A.det| ^ 2 ≤ (c ^ n) ^ 2 := by
    calc
      |A.det| ^ 2 = A.det ^ 2 := sq_abs A.det
      _ = Aᵀ.det * A.det := by rw [Matrix.det_transpose, sq]
      _ = M.det := by rw [← Matrix.det_mul]
      _ = ∏ i : Fin n, hM.eigenvalues i := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.det_eq_prod_eigenvalues
      _ ≤ ∏ _i : Fin n, c ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ => heig_nonneg i) (fun i _ => heig_le i)
      _ = (c ^ 2) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (c ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_sq_le_sq hdet_sq (pow_nonneg hc n)

/-- Two-sided norm distortion of `I + F` under operator-norm bound `‖F‖₂ ≤ η`. -/
theorem perturbation_bounds {n : ℕ} (F : Square n) {η : ℝ}
    (hF : ‖action F‖ ≤ η) (x : Space n) :
    (1 - η) * ‖x‖ ≤ ‖action (1 + F) x‖ ∧
    ‖action (1 + F) x‖ ≤ (1 + η) * ‖x‖ := by
  have hx := (action F).le_opNorm x
  have hFx : ‖action F x‖ ≤ η * ‖x‖ :=
    hx.trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  rw [action_add_one]
  constructor
  · have ht := norm_sub_le (x + action F x) (action F x)
    rw [add_sub_cancel_right] at ht
    linarith
  · exact (norm_add_le _ _).trans (by linarith)

/-- `I + F` is nonsingular whenever `‖F‖₂ ≤ η < 1`. -/
theorem perturbation_det_ne_zero {n : ℕ} (F : Square n) {η : ℝ}
    (hF : ‖action F‖ ≤ η) (hη : η < 1) :
    (1 + F).det ≠ 0 := by
  have hinj : Function.Injective (action (1 + F)) := by
    intro x y hxy
    have hz : action (1 + F) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h := (perturbation_bounds F hF (x - y)).1
    rw [hz, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h (by linarith)) (norm_nonneg _)))
  have hdet : LinearMap.det (action (1 + F) : Space n →ₗ[ℝ] Space n) ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr hinj
  rwa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin] at hdet

theorem action_injective_of_det_ne_zero {n : ℕ} (A : Square n) (hA : A.det ≠ 0) :
    Function.Injective (action A) := by
  intro x y h
  have hz := congrArg (action A⁻¹) h
  rw [← action_mul_apply, ← action_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)] at hz
  have h1 (z : Space n) : action (1 : Square n) z = z :=
    DFunLike.congr_fun (map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))) z
  simpa only [h1] using hz

/-- General relative-perturbation transfer for any `‖F‖₂ ≤ η < 1`:
a `γ`-short vector for `R = (I + F)(s • A)` is `((1 + η) / (1 - η)) * γ`-short for `A`. -/
theorem transfer_of_relative_error {n : ℕ} (hn : n ≠ 0) (A R F : Square n)
    {s γ η : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hR : R = (1 + F) * (s • A)) (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (x : Space n) (hshort : ‖action R x‖ ≤ γ * rootDet |R.det| n) :
    R.det ≠ 0 ∧
      ‖action A x‖ ≤ ((1 + η) / (1 - η)) * γ * rootDet |A.det| n := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hFd := perturbation_det_ne_zero F hF hη
  have hFR : |(1 + F).det| ≤ (1 + η) ^ n :=
    abs_det_le_of_bound (1 + F) (by linarith) fun y => (perturbation_bounds F hF y).2
  have hd : R.det = (1 + F).det * (s ^ n * A.det) := by
    rw [hR, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
  have hdroot : rootDet |R.det| n ≤ (1 + η) * s * rootDet |A.det| n := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.le _),
      rootDet_mul (abs_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (abs_nonneg _)),
      rootDet_mul (pow_nonneg hs.le _) (abs_nonneg _), rootDet_pow hs.le hn]
    have hh : rootDet |(1 + F).det| n ≤ 1 + η := by
      have hmono := rootDet_le_rootDet (n := n) (abs_nonneg _) hFR
      rwa [rootDet_pow (by linarith) hn] at hmono
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le (rootDet_nonneg (abs_nonneg _)))
  have hl := (perturbation_bounds F hF (action (s • A) x)).1
  rw [← action_mul_apply, ← hR, action_smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at hl
  have htop := hshort.trans (mul_le_mul_of_nonneg_left hdroot hγ)
  refine ⟨by rw [hd]; exact mul_ne_zero hFd (mul_ne_zero (pow_ne_zero _ hs.ne') hA), ?_⟩
  have h1m : 0 < 1 - η := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos h1m hs)
  calc
    ((1 - η) * s) * ‖action A x‖ ≤ ‖action R x‖ := by simpa only [mul_assoc] using hl
    _ ≤ γ * ((1 + η) * s * rootDet |A.det| n) := htop
    _ = ((1 - η) * s) * (((1 + η) / (1 - η)) * γ * rootDet |A.det| n) := by
      field_simp [h1m.ne']

/-- For upper-triangular `F`, `det (I + F) = ∏_i (1 + F_{ii})`. -/
theorem upperTriangular_one_add_det {n : ℕ} (F : Square n) (htri : F.IsUpperTriangular) :
    (1 + F).det = ∏ i : Fin n, (1 + F i i) := by
  have h1F : (1 + F).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt (show j < i from hij)
    simp only [Matrix.add_apply, Matrix.one_apply_ne hne, htri hij, add_zero]
  rw [Matrix.det_of_isUpperTriangular h1F]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.one_apply_eq]

/-- Tighter determinant upper bound for upper-triangular `F` with diagonal bound `|F_{ii}| ≤ η_diag`. -/
theorem abs_det_one_add_le_of_upperTriangular {n : ℕ} (F : Square n)
    (htri : F.IsUpperTriangular) {η_diag : ℝ}
    (hdiag : ∀ i : Fin n, |F i i| ≤ η_diag) :
    |(1 + F).det| ≤ (1 + η_diag) ^ n := by
  rw [upperTriangular_one_add_det F htri, Finset.abs_prod]
  calc
    ∏ i : Fin n, |1 + F i i| ≤ ∏ _i : Fin n, (1 + η_diag) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      calc
        |1 + F i i| ≤ |1| + |F i i| := abs_add_le 1 (F i i)
        _ = 1 + |F i i| := by rw [abs_one]
        _ ≤ 1 + η_diag := by linarith [hdiag i]
    _ = (1 + η_diag) ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (y : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- AM-GM determinant-root upper bound for upper-triangular `F`:
`|(I + F).det|^(1/n) ≤ 1 + (1/n) ∑_i |F_{ii}| ≤ 1 + δ_det`. -/
theorem rootDet_one_add_le_of_upperTriangular_amgm {n : ℕ} (hn : n ≠ 0) (F : Square n)
    (htri : F.IsUpperTriangular) {δ_det : ℝ}
    (havg : (∑ i : Fin n, |F i i|) / (n : ℝ) ≤ δ_det) :
    rootDet |(1 + F).det| n ≤ 1 + δ_det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [upperTriangular_one_add_det F htri, Finset.abs_prod, rootDet,
    finset_prod_rpow _ _ _ (fun _ _ => abs_nonneg _)]
  have hw_sum : (∑ _i : Fin n, ((n : ℝ)⁻¹)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => (n : ℝ)⁻¹) (fun i => |1 + F i i|)
    (fun _ _ => inv_nonneg.mpr hn_pos.le) hw_sum (fun _ _ => abs_nonneg _)
  refine hamgm.trans ?_
  calc
    ∑ i : Fin n, (n : ℝ)⁻¹ * |1 + F i i|
        ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * (1 + |F i i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      calc
        |1 + F i i| ≤ |1| + |F i i| := abs_add_le 1 (F i i)
        _ = 1 + |F i i| := by rw [abs_one]
    _ = (∑ _i : Fin n, (n : ℝ)⁻¹) + (∑ i : Fin n, |F i i|) / (n : ℝ) := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_inv_mul]
    _ = 1 + (∑ i : Fin n, |F i i|) / (n : ℝ) := by rw [hw_sum]
    _ ≤ 1 + δ_det := by linarith

/-- Sharpened relative-perturbation transfer for upper-triangular `F` using the AM-GM average
diagonal bound `(1/n) ∑_i |F_{ii}| ≤ δ_det`, replacing `(1 + η) / (1 - η)` by
`(1 + δ_det) / (1 - η)` (with `δ_det ≪ η`, saving ~1 full bit of precision). -/
theorem transfer_of_upperTriangular_amgm {n : ℕ} (hn : n ≠ 0) (A R F : Square n)
    {s γ η δ_det : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hR : R = (1 + F) * (s • A)) (htri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin n, |F i i|) / (n : ℝ) ≤ δ_det)
    (x : Space n) (hshort : ‖action R x‖ ≤ γ * rootDet |R.det| n) :
    R.det ≠ 0 ∧
      ‖action A x‖ ≤ ((1 + δ_det) / (1 - η)) * γ * rootDet |A.det| n := by
  have hFd := perturbation_det_ne_zero F hF hη
  have hh : rootDet |(1 + F).det| n ≤ 1 + δ_det :=
    rootDet_one_add_le_of_upperTriangular_amgm hn F htri havg
  have hd : R.det = (1 + F).det * (s ^ n * A.det) := by
    rw [hR, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
  have hdroot : rootDet |R.det| n ≤ (1 + δ_det) * s * rootDet |A.det| n := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.le _),
      rootDet_mul (abs_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (abs_nonneg _)),
      rootDet_mul (pow_nonneg hs.le _) (abs_nonneg _), rootDet_pow hs.le hn]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le (rootDet_nonneg (abs_nonneg _)))
  have hl := (perturbation_bounds F hF (action (s • A) x)).1
  rw [← action_mul_apply, ← hR, action_smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at hl
  have htop := hshort.trans (mul_le_mul_of_nonneg_left hdroot hγ)
  refine ⟨by rw [hd]; exact mul_ne_zero hFd (mul_ne_zero (pow_ne_zero _ hs.ne') hA), ?_⟩
  have h1m : 0 < 1 - η := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos h1m hs)
  calc
    ((1 - η) * s) * ‖action A x‖ ≤ ‖action R x‖ := by simpa only [mul_assoc] using hl
    _ ≤ γ * ((1 + δ_det) * s * rootDet |A.det| n) := htop
    _ = ((1 - η) * s) * (((1 + δ_det) / (1 - η)) * γ * rootDet |A.det| n) := by
      field_simp [h1m.ne']

/-- Sharpened relative-perturbation transfer for upper-triangular `F` with uniform diagonal
bound `|F_{ii}| ≤ η_diag`. -/
theorem transfer_of_upperTriangular_error {n : ℕ} (hn : n ≠ 0) (A R F : Square n)
    {s γ η η_diag : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hR : R = (1 + F) * (s • A)) (htri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i : Fin n, |F i i| ≤ η_diag)
    (x : Space n) (hshort : ‖action R x‖ ≤ γ * rootDet |R.det| n) :
    R.det ≠ 0 ∧
      ‖action A x‖ ≤ ((1 + η_diag) / (1 - η)) * γ * rootDet |A.det| n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have havg : (∑ i : Fin n, |F i i|) / (n : ℝ) ≤ η_diag := by
    rw [div_le_iff₀ hn_pos]
    calc
      ∑ i : Fin n, |F i i| ≤ ∑ _i : Fin n, η_diag :=
        Finset.sum_le_sum fun i _ => hdiag i
      _ = η_diag * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact transfer_of_upperTriangular_amgm hn A R F hs hγ hA hR htri hF hη havg x hshort

/-! ## 2. Generalized Min-Covolume Prefix Spread -/

/-- Natural-indexed extension of `r : Fin t → ℝ` (zero outside `0 .. t - 1`). -/
def natExt {t : ℕ} (r : Fin t → ℝ) (i : ℕ) : ℝ :=
  if hi : i < t then r ⟨i, hi⟩ else 0

/-- Product of the first `k` Gram–Schmidt lengths `∏_{i < k} r_i`. -/
def prefixProd {t : ℕ} (r : Fin t → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, natExt r i

/-- Geometric mean `(∏_{i < k} r_i)^(1/k)` of the first `k` Gram–Schmidt lengths. -/
noncomputable def prefixGeoMean {t : ℕ} (r : Fin t → ℝ) (k : ℕ) : ℝ :=
  rootDet (prefixProd r k) k

theorem prefixProd_eq_fin {t k : ℕ} (r : Fin t → ℝ) (hkt : k ≤ t) :
    prefixProd r k = ∏ i : Fin k, r (Fin.castLE hkt i) := by
  unfold prefixProd
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : i.val < t := lt_of_lt_of_le i.isLt hkt
  simp only [natExt, dite_eq_left hi, Fin.castLE]

theorem prefixProd_pos {t k : ℕ} (r : Fin t → ℝ) (hr : ∀ i : Fin t, 0 < r i)
    (hkt : k ≤ t) : 0 < prefixProd r k := by
  rw [prefixProd_eq_fin r hkt]
  exact Finset.prod_pos fun i _ => hr (Fin.castLE hkt i)

theorem prefixGeoMean_pos {t k : ℕ} (r : Fin t → ℝ) (hr : ∀ i : Fin t, 0 < r i)
    (hkt : k ≤ t) : 0 < prefixGeoMean r k :=
  rootDet_pos (prefixProd_pos r hr hkt)

/-- Root-free comparison of prefix geometric means via integer powers of squared products. -/
theorem prefixGeoMean_le_iff_sqProd {t i j : ℕ} (r : Fin t → ℝ)
    (hr : ∀ m : Fin t, 0 < r m) (hi0 : 0 < i) (hj0 : 0 < j)
    (hit : i ≤ t) (hjt : j ≤ t) :
    prefixGeoMean r i ≤ prefixGeoMean r j ↔
      ((prefixProd r i) ^ 2) ^ j ≤ ((prefixProd r j) ^ 2) ^ i := by
  have hpi := prefixProd_pos r hr hit
  have hpj := prefixProd_pos r hr hjt
  simpa only [prefixGeoMean, Real.sqrt_sq hpi.le, Real.sqrt_sq hpj.le] using
    gram_scale_le_iff (sq_nonneg (prefixProd r i)) (sq_nonneg (prefixProd r j))
      hi0.ne' hj0.ne'

/-- General Lovász step ratio: if `|a| ≤ η_sr * x`, `δ * x² ≤ y² + a²`, and
`1 ≤ q² * (δ - η_sr²)`, then `x ≤ q * y`. -/
theorem lovasz_step_ratio {x y a δ η_sr q : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 ≤ q)
    (hs : |a| ≤ η_sr * x) (hl : δ * x ^ 2 ≤ y ^ 2 + a ^ 2)
    (hparam : 1 ≤ q ^ 2 * (δ - η_sr ^ 2)) :
    x ≤ q * y := by
  have ha : a ^ 2 ≤ (η_sr * x) ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) hs 2
  have hdiff : (δ - η_sr ^ 2) * x ^ 2 ≤ y ^ 2 := by nlinarith only [ha, hl]
  apply (sq_le_sq₀ hx.le (mul_nonneg hq hy.le)).mp
  have hmul : q ^ 2 * ((δ - η_sr ^ 2) * x ^ 2) ≤ q ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_left hdiff (sq_nonneg q)
  have h1 : x ^ 2 ≤ (q ^ 2 * (δ - η_sr ^ 2)) * x ^ 2 := by
    nlinarith only [hparam, sq_nonneg x]
  nlinarith only [hmul, h1]

/-- Standard LLL (`δ = 99/100`, `η_sr = 1/2`) gives `r_i ≤ (7/6) * r_{i+1}`. -/
theorem lovasz_ratio_99_100 {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : |a| ≤ (1 / 2) * x) (hl : (99 / 100) * x ^ 2 ≤ y ^ 2 + a ^ 2) :
    x ≤ (7 / 6) * y :=
  lovasz_step_ratio hx hy (by norm_num) hs hl (by norm_num)

/-- Fixed-point LLL (`δ = 99/100`, `η_sr = 501/1000`) still gives `r_i ≤ (7/6) * r_{i+1}`. -/
theorem lovasz_ratio_99_100_fp {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : |a| ≤ (501 / 1000) * x) (hl : (99 / 100) * x ^ 2 ≤ y ^ 2 + a ^ 2) :
    x ≤ (7 / 6) * y :=
  lovasz_step_ratio hx hy (by norm_num) hs hl (by norm_num)

/-- Step-bound chaining: if `r_i ≤ q * r_{i+1}` (`q ≥ 1`), then `r_a ≤ q^(b - a) * r_b`
for all `a ≤ b < t`. -/
theorem step_chain {t : ℕ} (r : Fin t → ℝ) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    {a b : Fin t} (hab : a ≤ b) :
    r a ≤ q ^ (b.val - a.val) * r b := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨a_val, ha⟩ := a
  obtain ⟨b_val, hb⟩ := b
  change a_val ≤ b_val at hab
  induction b_val with
  | zero =>
    have ha0 : a_val = 0 := by omega
    subst ha0
    simp only [Nat.sub_self, pow_zero, one_mul, le_refl]
  | succ m ih =>
    by_cases ham : a_val ≤ m
    · have hm : m < t := by omega
      have h1 : r ⟨a_val, ha⟩ ≤ q ^ (m - a_val) * r ⟨m, hm⟩ := ih hm ham
      have h2 : r ⟨m, hm⟩ ≤ q * r ⟨m + 1, hb⟩ := hstep m hb
      calc
        r ⟨a_val, ha⟩ ≤ q ^ (m - a_val) * r ⟨m, hm⟩ := h1
        _ ≤ q ^ (m - a_val) * (q * r ⟨m + 1, hb⟩) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 _)
        _ = q ^ (m + 1 - a_val) * r ⟨m + 1, hb⟩ := by
          rw [show m + 1 - a_val = (m - a_val) + 1 by omega, pow_succ, mul_assoc]
    · have heq : a_val = m + 1 := by omega
      subst heq
      simp only [Nat.sub_self, pow_zero, one_mul, le_refl]

/-- In a min-covolume prefix `k`, the last diagonal entry satisfies `r_{k-1} ≤ g_k`. -/
theorem min_prefix_last_le_geoMean {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    r ⟨k - 1, by omega⟩ ≤ prefixGeoMean r k := by
  have hgpos : 0 < prefixGeoMean r k := prefixGeoMean_pos r hr hkt
  have hprev : (prefixGeoMean r k) ^ (k - 1) ≤ prefixProd r (k - 1) := by
    by_cases h1 : k - 1 = 0
    · simp only [h1, pow_zero, prefixProd, Finset.range_zero, Finset.prod_empty, le_refl]
    · have hh : prefixGeoMean r k ≤ prefixGeoMean r (k - 1) := hmin (k - 1) (by omega) (by omega)
      have hpow : (prefixGeoMean r (k - 1)) ^ (k - 1) = prefixProd r (k - 1) :=
        rootDet_pow_self (prefixProd_pos r hr (by omega)).le h1
      rw [← hpow]
      exact pow_le_pow_left₀ hgpos.le hh _
  apply le_of_mul_le_mul_left _ (pow_pos hgpos (k - 1))
  calc
    (prefixGeoMean r k) ^ (k - 1) * r ⟨k - 1, by omega⟩
        ≤ prefixProd r (k - 1) * r ⟨k - 1, by omega⟩ :=
      mul_le_mul_of_nonneg_right hprev (hr _).le
    _ = prefixProd r k := by
      unfold prefixProd
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_eq, Finset.prod_range_succ]
      simp only [natExt, dite_eq_left (show k - 1 < t by omega)]
    _ = (prefixGeoMean r k) ^ (k - 1) * prefixGeoMean r k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
      exact (rootDet_pow_self (prefixProd_pos r hr hkt).le hk0.ne').symm

/-- In a min-covolume prefix `k` with step bound `q ≥ 1`, every prefix entry `b < k`
satisfies `g_k ≤ q^b * r_b`. -/
theorem min_prefix_geoMean_le_scaled {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hkt : k ≤ t) (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j)
    (b : Fin k) :
    prefixGeoMean r k ≤ q ^ b.val * r (Fin.castLE hkt b) := by
  have hq0 : 0 ≤ q := by linarith
  have hb1 : b.val + 1 ≤ t := by omega
  apply (hmin (b.val + 1) (by omega) hb1).trans
  have hp : prefixProd r (b.val + 1) ≤ (q ^ b.val * r (Fin.castLE hkt b)) ^ (b.val + 1) := by
    rw [prefixProd_eq_fin r hb1]
    calc
      ∏ i : Fin (b.val + 1), r (Fin.castLE hb1 i)
          ≤ ∏ _i : Fin (b.val + 1), (q ^ b.val * r (Fin.castLE hkt b)) := by
        refine Finset.prod_le_prod₀ (fun i _ => (hr _).le) fun i _ => ?_
        have hib : Fin.castLE hb1 i ≤ Fin.castLE hkt b := by
          change i.val ≤ b.val
          omega
        have hc := step_chain r hq hstep hib
        refine hc.trans (mul_le_mul_of_nonneg_right ?_ (hr _).le)
        exact pow_le_pow_right₀ hq (by change b.val - i.val ≤ b.val; omega)
      _ = (q ^ b.val * r (Fin.castLE hkt b)) ^ (b.val + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold prefixGeoMean
  have hnn : 0 ≤ q ^ b.val * r (Fin.castLE hkt b) :=
    mul_nonneg (pow_nonneg hq0 _) (hr _).le
  rw [← rootDet_pow hnn (Nat.succ_ne_zero b.val)]
  exact rootDet_le_rootDet (prefixProd_pos r hr hb1).le hp

/-- Sharper pairwise ratio bound in a min-covolume `q`-reduced prefix:
- if `a ≤ b`, `r_a ≤ q^(b - a) * r_b`;
- if `b < a`, `r_a ≤ q^(k - 1 - a + b) * r_b`. -/
theorem min_prefix_pair_bound {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j)
    (a b : Fin k) :
    (a ≤ b → r (Fin.castLE hkt a) ≤ q ^ (b.val - a.val) * r (Fin.castLE hkt b)) ∧
    (b < a → r (Fin.castLE hkt a) ≤ q ^ (k - 1 - a.val + b.val) * r (Fin.castLE hkt b)) := by
  have hq0 : 0 ≤ q := by linarith
  constructor
  · intro hab
    exact step_chain r hq hstep (show Fin.castLE hkt a ≤ Fin.castLE hkt b from hab)
  · intro _hba
    have hlast := min_prefix_last_le_geoMean r hr hk0 hkt hmin
    have hpre := min_prefix_geoMean_le_scaled r hr hq hstep hkt hmin b
    have hchain := step_chain r hq hstep
      (a := Fin.castLE hkt a) (b := ⟨k - 1, by omega⟩) (by change a.val ≤ k - 1; omega)
    calc
      r (Fin.castLE hkt a)
          ≤ q ^ (k - 1 - a.val) * r ⟨k - 1, by omega⟩ := hchain
      _ ≤ q ^ (k - 1 - a.val) * (q ^ b.val * r (Fin.castLE hkt b)) :=
        mul_le_mul_of_nonneg_left (hlast.trans hpre) (pow_nonneg hq0 _)
      _ = q ^ (k - 1 - a.val + b.val) * r (Fin.castLE hkt b) := by
        rw [pow_add, mul_assoc]

private theorem two_mul_sum_range (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => rfl
    | succ p =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Tight half-exponent geometric-mean bound in a min-covolume `q`-reduced prefix:
`g_k² ≤ q^b * r_b²` for every `b < k`. -/
theorem min_prefix_geoMean_sq_le {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hkt : k ≤ t) (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j)
    (b : Fin k) :
    (prefixGeoMean r k) ^ 2 ≤ q ^ b.val * (r (Fin.castLE hkt b)) ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hb1 : b.val + 1 ≤ t := by omega
  have hle : prefixGeoMean r k ≤ prefixGeoMean r (b.val + 1) := hmin (b.val + 1) (by omega) hb1
  have hgk_nn : 0 ≤ prefixGeoMean r k := (prefixGeoMean_pos r hr hkt).le
  have hgb_nn : 0 ≤ prefixGeoMean r (b.val + 1) := (prefixGeoMean_pos r hr hb1).le
  refine (pow_le_pow_left₀ hgk_nn hle 2).trans ?_
  have hprod_le :
      prefixProd r (b.val + 1) ≤
        q ^ (∑ i : Fin (b.val + 1), (b.val - i.val)) * (r (Fin.castLE hkt b)) ^ (b.val + 1) := by
    rw [prefixProd_eq_fin r hb1]
    calc
      ∏ i : Fin (b.val + 1), r (Fin.castLE hb1 i)
          ≤ ∏ i : Fin (b.val + 1), (q ^ (b.val - i.val) * r (Fin.castLE hkt b)) := by
        refine Finset.prod_le_prod₀ (fun i _ => (hr _).le) fun i _ => ?_
        have hib : Fin.castLE hb1 i ≤ Fin.castLE hkt b := by change i.val ≤ b.val; omega
        exact step_chain r hq hstep hib
      _ = (∏ i : Fin (b.val + 1), q ^ (b.val - i.val)) *
            ∏ _i : Fin (b.val + 1), r (Fin.castLE hkt b) := Finset.prod_mul_distrib
      _ = q ^ (∑ i : Fin (b.val + 1), (b.val - i.val)) *
            (r (Fin.castLE hkt b)) ^ (b.val + 1) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_exp : 2 * (∑ i : Fin (b.val + 1), (b.val - i.val)) = b.val * (b.val + 1) := by
    have heq : (∑ i : Fin (b.val + 1), (b.val - i.val)) = ∑ j ∈ Finset.range (b.val + 1), j := by
      rw [Fin.sum_univ_eq_sum_range (fun i => b.val - i) (b.val + 1)]
      exact Finset.sum_range_reflect (fun j => j) (b.val + 1)
    rw [heq, two_mul_sum_range (b.val + 1), Nat.add_sub_cancel, mul_comm]
  have hpow :
      ((prefixGeoMean r (b.val + 1)) ^ 2) ^ (b.val + 1) ≤
        (q ^ b.val * (r (Fin.castLE hkt b)) ^ 2) ^ (b.val + 1) := by
    have hlhs : ((prefixGeoMean r (b.val + 1)) ^ 2) ^ (b.val + 1) = (prefixProd r (b.val + 1)) ^ 2 := by
      unfold prefixGeoMean
      rw [← pow_mul, mul_comm, pow_mul,
        rootDet_pow_self (prefixProd_pos r hr hb1).le (Nat.succ_ne_zero b.val)]
    rw [hlhs]
    calc
      (prefixProd r (b.val + 1)) ^ 2
          ≤ (q ^ (∑ i : Fin (b.val + 1), (b.val - i.val)) *
              (r (Fin.castLE hkt b)) ^ (b.val + 1)) ^ 2 :=
        pow_le_pow_left₀ (prefixProd_pos r hr hb1).le hprod_le 2
      _ = q ^ (2 * ∑ i : Fin (b.val + 1), (b.val - i.val)) *
            ((r (Fin.castLE hkt b)) ^ 2) ^ (b.val + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (∑ i : Fin (b.val + 1), (b.val - i.val)) 2,
          mul_comm (b.val + 1) 2]
      _ = (q ^ b.val * (r (Fin.castLE hkt b)) ^ 2) ^ (b.val + 1) := by
        rw [hsum_exp, pow_mul, ← mul_pow]
  exact (pow_le_pow_iff_left₀ (sq_nonneg _)
    (mul_nonneg (pow_nonneg hq0.le _) (sq_nonneg _)) (Nat.succ_ne_zero b.val)).mp hpow

/-- Tight half-exponent entry bound in a min-covolume `q`-reduced prefix:
for `0 < a < k`, `r_a² ≤ q^(k - 1 - a) * g_k²`. -/
theorem min_prefix_entry_sq_le {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j)
    (a : Fin k) (ha0 : 0 < a.val) :
    (r (Fin.castLE hkt a)) ^ 2 ≤ q ^ (k - 1 - a.val) * (prefixGeoMean r k) ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hgpos : 0 < prefixGeoMean r k := prefixGeoMean_pos r hr hkt
  have hat : a.val ≤ t := by omega
  have hga : (prefixGeoMean r k) ^ a.val ≤ prefixProd r a.val := by
    have hh : prefixGeoMean r k ≤ prefixGeoMean r a.val := hmin a.val (by omega) hat
    have hpow := rootDet_pow_self (prefixProd_pos r hr hat).le ha0.ne'
    rw [← hpow]
    exact pow_le_pow_left₀ hgpos.le hh a.val
  let m : ℕ := k - a.val
  have hm0 : m ≠ 0 := by omega
  have htail_split :
      prefixProd r k =
        prefixProd r a.val * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩ := by
    unfold prefixProd
    have hkm : k = a.val + m := by omega
    conv_lhs => rw [hkm]
    rw [Finset.prod_range_add,
      ← Fin.prod_univ_eq_prod_range (fun j => natExt r (a.val + j)) m]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [natExt, dite_eq_left (show a.val + j.val < t by omega)]
  have htail_lb :
      (r (Fin.castLE hkt a)) ^ m ≤
        q ^ (∑ j : Fin m, j.val) * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩ := by
    calc
      (r (Fin.castLE hkt a)) ^ m = ∏ _j : Fin m, r (Fin.castLE hkt a) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin m, (q ^ j.val * r ⟨a.val + j.val, by omega⟩) := by
        refine Finset.prod_le_prod₀ (fun _ _ => (hr _).le) fun j _ => ?_
        have hle : Fin.castLE hkt a ≤ (⟨a.val + j.val, by omega⟩ : Fin t) := by
          change a.val ≤ a.val + j.val
          omega
        simpa only [Fin.val_castLE, Nat.add_sub_cancel_left] using step_chain r hq hstep hle
      _ = (∏ j : Fin m, q ^ j.val) * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩ :=
        Finset.prod_mul_distrib
      _ = q ^ (∑ j : Fin m, j.val) * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩ := by
        rw [Finset.prod_pow_eq_pow_sum]
  have hsum_exp : 2 * (∑ j : Fin m, j.val) = (k - 1 - a.val) * m := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j) m, two_mul_sum_range m, mul_comm]
    have hsub : m - 1 = k - 1 - a.val := by omega
    rw [hsub]
  have hmul_pow :
      ((r (Fin.castLE hkt a)) ^ 2) ^ m * ((prefixGeoMean r k) ^ 2) ^ a.val ≤
        (q ^ (k - 1 - a.val) * (prefixGeoMean r k) ^ 2) ^ m * ((prefixGeoMean r k) ^ 2) ^ a.val := by
    have hrhs_eq :
        (q ^ (k - 1 - a.val) * (prefixGeoMean r k) ^ 2) ^ m * ((prefixGeoMean r k) ^ 2) ^ a.val =
          q ^ ((k - 1 - a.val) * m) * (prefixProd r k) ^ 2 := by
      unfold prefixGeoMean
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show m + a.val = k by omega, ← pow_mul,
        mul_comm 2 k, pow_mul (rootDet (prefixProd r k) k) k 2,
        rootDet_pow_self (prefixProd_pos r hr hkt).le hk0.ne']
    rw [hrhs_eq]
    calc
      ((r (Fin.castLE hkt a)) ^ 2) ^ m * ((prefixGeoMean r k) ^ 2) ^ a.val
          = ((r (Fin.castLE hkt a)) ^ m) ^ 2 * ((prefixGeoMean r k) ^ a.val) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 m, mul_comm 2 a.val]
      _ ≤ (q ^ (∑ j : Fin m, j.val) * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩) ^ 2 *
            (prefixProd r a.val) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg (hr _).le _) htail_lb 2)
          (pow_le_pow_left₀ (pow_nonneg hgpos.le _) hga 2) (sq_nonneg _) (sq_nonneg _)
      _ = q ^ (2 * ∑ j : Fin m, j.val) *
            (prefixProd r a.val * ∏ j : Fin m, r ⟨a.val + j.val, by omega⟩) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (∑ j : Fin m, j.val) 2]
        ring
      _ = q ^ ((k - 1 - a.val) * m) * (prefixProd r k) ^ 2 := by
        rw [hsum_exp, ← htail_split]
  have hcancel := le_of_mul_le_mul_right hmul_pow (pow_pos (sq_pos_of_pos hgpos) a.val)
  exact (pow_le_pow_iff_left₀ (sq_nonneg _)
    (mul_nonneg (pow_nonneg hq0.le _) (sq_nonneg _)) hm0).mp hcancel

/-- **Tight Half-Exponent Rising Spread Bound:**
For any `b < a < k` in a min-covolume `q`-reduced prefix,
`(r_a / r_b)² ≤ q^(k - 1 - (a - b))` (half the exponent of the naive chain!). -/
theorem min_prefix_rising_sq_bound {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j)
    {a b : Fin k} (hba : b < a) :
    (r (Fin.castLE hkt a) / r (Fin.castLE hkt b)) ^ 2 ≤ q ^ (k - 1 - a.val + b.val) := by
  have hq0 : 0 ≤ q := by linarith
  have ha0 : 0 < a.val := lt_of_le_of_lt (Nat.zero_le b.val) hba
  have h1 := min_prefix_entry_sq_le r hr hq hstep hk0 hkt hmin a ha0
  have h2 := min_prefix_geoMean_sq_le r hr hq hstep hkt hmin b
  have hrb : 0 < r (Fin.castLE hkt b) := hr _
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hrb)]
  calc
    (r (Fin.castLE hkt a)) ^ 2
        ≤ q ^ (k - 1 - a.val) * (prefixGeoMean r k) ^ 2 := h1
    _ ≤ q ^ (k - 1 - a.val) * (q ^ b.val * (r (Fin.castLE hkt b)) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 _)
    _ = q ^ (k - 1 - a.val + b.val) * (r (Fin.castLE hkt b)) ^ 2 := by
      rw [pow_add, mul_assoc]

/-- Any prefix `k` minimizing `prefixGeoMean r` over `1 .. t` satisfies `g_k ≤ g_t` and
two-sided spread `r_a / r_b ≤ q^(k - 1)` for all `a, b < k`. -/
theorem min_prefix_spread_of_minimizer {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    prefixGeoMean r k ≤ prefixGeoMean r t ∧
      ∀ a b : Fin k, r (Fin.castLE hkt a) / r (Fin.castLE hkt b) ≤ q ^ (k - 1) := by
  refine ⟨hmin t (by omega) le_rfl, fun a b => ?_⟩
  rw [div_le_iff₀ (hr (Fin.castLE hkt b))]
  have hpair := min_prefix_pair_bound r hr hq hstep hk0 hkt hmin a b
  by_cases hab : a ≤ b
  · exact (hpair.1 hab).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (by omega)) (hr _).le)
  · have hba : b < a := lt_of_not_ge hab
    exact (hpair.2 hba).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (by omega)) (hr _).le)

/-- **Generalized Min-Covolume Prefix Spread Theorem:**
For any rank `t ≥ 1`, positive GS lengths `r : Fin t → ℝ`, and step bound
`r_i ≤ q * r_{i+1}` (`q ≥ 1`), there exists a prefix rank `1 ≤ k ≤ t` minimizing
`prefixGeoMean r`, satisfying `g_k ≤ g_t` and `r_a / r_b ≤ q^(k - 1)` for all `a, b < k`. -/
theorem min_prefix_spread {t : ℕ} (ht : 0 < t) (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩) :
    ∃ (k : ℕ) (hk0 : 0 < k) (hkt : k ≤ t),
      (∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) ∧
      prefixGeoMean r k ≤ prefixGeoMean r t ∧
      ∀ a b : Fin k, r (Fin.castLE hkt a) / r (Fin.castLE hkt b) ≤ q ^ (k - 1) := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 t) (prefixGeoMean r)
    ⟨t, Finset.mem_Icc.mpr ⟨ht, le_rfl⟩⟩
  obtain ⟨hk0, hkt⟩ := Finset.mem_Icc.mp hk
  have hmin' : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j :=
    fun j hj1 hjt => hmin j (Finset.mem_Icc.mpr ⟨hj1, hjt⟩)
  obtain ⟨hgt, hspread⟩ := min_prefix_spread_of_minimizer r hr hq hstep hk0 hkt hmin'
  exact ⟨k, hk0, hkt, hmin', hgt, hspread⟩

/-! ## 3. Diagonal Scaling and Diagonal Flooring -/

/-- Left-diagonal row scaling `diag(d) * A`. -/
def diagonalScale {k : ℕ} (d : Fin k → ℝ) (A : Square k) : Square k :=
  Matrix.diagonal d * A

/-- Flooring multiplier `d_i = max 1 (τ / r_i) ≥ 1`. -/
noncomputable def floorFactor {k : ℕ} (r : Fin k → ℝ) (τ : ℝ) (i : Fin k) : ℝ :=
  max 1 (τ / r i)

/-- Diagonal flooring `A_fl = diag(max 1 (τ / A_{ii})) * A`. -/
noncomputable def diagonalFloor {k : ℕ} (A : Square k) (τ : ℝ) : Square k :=
  diagonalScale (floorFactor (fun i => A i i) τ) A

theorem diagonalScale_apply {k : ℕ} (d : Fin k → ℝ) (A : Square k) (i j : Fin k) :
    diagonalScale d A i j = d i * A i j := by
  simp only [diagonalScale, Matrix.diagonal_mul]

/-- Exact lifting soundness for any row scaling `d_i ≥ 1`: `‖A *ᵥ x‖₂ ≤ ‖(diag(d) * A) *ᵥ x‖₂`. -/
theorem diagonalScale_lift_norm {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (A : Square k) (x : Fin k → ℝ) :
    l2Norm (A *ᵥ x) ≤ l2Norm (diagonalScale d A *ᵥ x) := by
  apply le_of_sq_le_sq _ (l2Norm_nonneg _)
  rw [l2Norm_sq, l2Norm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul : (diagonalScale d A *ᵥ x) i = d i * (A *ᵥ x) i := by
    simp only [diagonalScale, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rw [hmul, mul_pow]
  have hd2 : 1 ≤ (d i) ^ 2 := by nlinarith only [hd i]
  nlinarith only [hd2, sq_nonneg ((A *ᵥ x) i)]

/-- Integer-coordinate lifting soundness for `diag(d) * A` with `d_i ≥ 1`. -/
theorem diagonalScale_lift_norm_int {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (A : Square k) (z : Fin k → ℤ) :
    l2Norm (A *ᵥ realVec z) ≤ l2Norm (diagonalScale d A *ᵥ realVec z) :=
  diagonalScale_lift_norm d hd A (realVec z)

theorem diagonalScale_isUpperTriangular {k : ℕ} (d : Fin k → ℝ) (A : Square k)
    (htri : A.IsUpperTriangular) : (diagonalScale d A).IsUpperTriangular := by
  intro i j hij
  rw [diagonalScale_apply, htri hij, mul_zero]

theorem diagonalScale_size_reduced {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i)
    (A : Square k) {η_sr : ℝ} (hsize : ∀ i j, i < j → |A i j| ≤ η_sr * A i i) :
    ∀ i j, i < j → |diagonalScale d A i j| ≤ η_sr * diagonalScale d A i i := by
  intro i j hij
  rw [diagonalScale_apply, diagonalScale_apply, abs_mul, abs_of_nonneg (hd i)]
  have h := mul_le_mul_of_nonneg_left (hsize i j hij) (hd i)
  linarith

theorem diagonalScale_det {k : ℕ} (d : Fin k → ℝ) (A : Square k) :
    (diagonalScale d A).det = (∏ i : Fin k, d i) * A.det := by
  simp only [diagonalScale, Matrix.det_mul, Matrix.det_diagonal]

theorem diagonalScale_rootDet {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) (A : Square k) :
    rootDet |(diagonalScale d A).det| k =
      rootDet (∏ i : Fin k, d i) k * rootDet |A.det| k := by
  have hp : 0 ≤ ∏ i : Fin k, d i := Finset.prod_nonneg fun i _ => hd i
  rw [diagonalScale_det, abs_mul, abs_of_nonneg hp, rootDet_mul hp (abs_nonneg _)]

theorem one_le_floorFactor {k : ℕ} (r : Fin k → ℝ) (τ : ℝ) (i : Fin k) :
    1 ≤ floorFactor r τ i :=
  le_max_left 1 _

theorem floorFactor_pos {k : ℕ} (r : Fin k → ℝ) (τ : ℝ) (i : Fin k) :
    0 < floorFactor r τ i :=
  lt_of_lt_of_le zero_lt_one (one_le_floorFactor r τ i)

theorem floorFactor_mul_diag {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (τ : ℝ) (i : Fin k) :
    floorFactor r τ i * r i = max (r i) τ := by
  unfold floorFactor
  rw [max_mul_of_nonneg _ _ (hr i).le, one_mul, div_mul_cancel₀ _ (hr i).ne']

/-- **(2a) Diagonal Flooring Lifting Soundness:**
`∀ z : Fin k → ℤ, ‖A *ᵥ z‖₂ ≤ ‖A_fl *ᵥ z‖₂`. -/
theorem diagonalFloor_lift_norm_int {k : ℕ} (A : Square k) (τ : ℝ) (z : Fin k → ℤ) :
    l2Norm (A *ᵥ realVec z) ≤ l2Norm (diagonalFloor A τ *ᵥ realVec z) :=
  diagonalScale_lift_norm_int _ (one_le_floorFactor _ τ) A z

/-- **(2b.1) Diagonal Flooring Preserves Upper Triangularity.** -/
theorem diagonalFloor_isUpperTriangular {k : ℕ} (A : Square k) (τ : ℝ)
    (htri : A.IsUpperTriangular) : (diagonalFloor A τ).IsUpperTriangular :=
  diagonalScale_isUpperTriangular _ A htri

/-- **(2b.2) Diagonal Flooring Diagonal Entries:** `(A_fl)_{ii} = max (A_{ii}) τ`. -/
theorem diagonalFloor_diag {k : ℕ} (A : Square k) (hpos : ∀ i, 0 < A i i) (τ : ℝ) (i : Fin k) :
    diagonalFloor A τ i i = max (A i i) τ := by
  unfold diagonalFloor
  rw [diagonalScale_apply]
  exact floorFactor_mul_diag (fun m => A m m) hpos τ i

theorem diagonalFloor_diag_pos {k : ℕ} (A : Square k) (hpos : ∀ i, 0 < A i i) (τ : ℝ) (i : Fin k) :
    0 < diagonalFloor A τ i i := by
  rw [diagonalFloor_diag A hpos τ i]
  exact lt_of_lt_of_le (hpos i) (le_max_left _ _)

/-- **(2b.3) Diagonal Flooring Preserves Size Reduction:**
if `|A_{ij}| ≤ A_{ii} / 2` for `i < j`, then `|(A_fl)_{ij}| ≤ r'_i / 2`. -/
theorem diagonalFloor_size_reduced {k : ℕ} (A : Square k) (τ : ℝ)
    (hsize : ∀ i j, i < j → |A i j| ≤ A i i / 2) :
    ∀ i j, i < j → |diagonalFloor A τ i j| ≤ diagonalFloor A τ i i / 2 := by
  have h := diagonalScale_size_reduced (floorFactor (fun m => A m m) τ)
    (fun i => (floorFactor_pos _ τ i).le) A (η_sr := 1 / 2)
    (fun i j hij => by simpa only [one_div, inv_mul_eq_div] using hsize i j hij)
  intro i j hij
  simpa only [diagonalFloor, one_div, inv_mul_eq_div] using h i j hij

/-- **(2c.1) Exact Determinant Scaling:** `det A_fl = (∏ d_i) * det A`. -/
theorem diagonalFloor_det {k : ℕ} (A : Square k) (τ : ℝ) :
    (diagonalFloor A τ).det = (∏ i : Fin k, floorFactor (fun m => A m m) τ i) * A.det :=
  diagonalScale_det _ A

/-- **(2c.2) Exact Covolume-Root Scaling:** `g(A_fl) = (∏ d_i)^(1/k) * g(A)`. -/
theorem diagonalFloor_rootDet {k : ℕ} (A : Square k) (τ : ℝ) :
    rootDet |(diagonalFloor A τ).det| k =
      rootDet (∏ i : Fin k, floorFactor (fun m => A m m) τ i) k * rootDet |A.det| k :=
  diagonalScale_rootDet _ (fun i => (floorFactor_pos _ τ i).le) A

/-- **(2d.1) Pairwise Spread Reduction:** `r'_i / r'_j ≤ max 1 (r_i / τ)`. -/
theorem diagonalFloor_spread_pair {k : ℕ} (r : Fin k → ℝ) {τ : ℝ} (hτ : 0 < τ) (i j : Fin k) :
    max (r i) τ / max (r j) τ ≤ max 1 (r i / τ) := by
  have hj : τ ≤ max (r j) τ := le_max_right _ _
  have hdiv : max (r i) τ / max (r j) τ ≤ max (r i) τ / τ :=
    div_le_div_of_nonneg_left (le_trans hτ.le (le_max_right _ _)) hτ hj
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hτ.le), mul_inv_cancel₀ hτ.ne',
    ← div_eq_mul_inv, max_comm]

/-- **(2d.2) Max/Min Spread Reduction:**
`max r'_i / min r'_j ≤ max 1 (max r_i / τ)`. -/
theorem diagonalFloor_spread_max_min {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let r' : Fin k → ℝ := fun i => max (r i) τ
    Finset.univ.sup' hne r' / Finset.univ.inf' hne r' ≤
      max 1 (Finset.univ.sup' hne r / τ) := by
  intro hne r'
  have hmin : τ ≤ Finset.univ.inf' hne r' :=
    Finset.le_inf' hne _ fun j _ => le_max_right (r j) τ
  have hmax : Finset.univ.sup' hne r' ≤ max (Finset.univ.sup' hne r) τ :=
    Finset.sup'_le hne _ fun i hi =>
      max_le_max_right τ (Finset.le_sup' r hi)
  have hnn : 0 ≤ Finset.univ.sup' hne r' :=
    le_trans hτ.le (le_trans (le_max_right (r ⟨0, hk⟩) τ)
      (Finset.le_sup' r' (Finset.mem_univ ⟨0, hk⟩)))
  calc
    Finset.univ.sup' hne r' / Finset.univ.inf' hne r'
        ≤ Finset.univ.sup' hne r' / τ := div_le_div_of_nonneg_left hnn hτ hmin
    _ ≤ max (Finset.univ.sup' hne r) τ / τ := div_le_div_of_nonneg_right hmax hτ.le
    _ = max 1 (Finset.univ.sup' hne r / τ) := by
      rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hτ.le), mul_inv_cancel₀ hτ.ne',
        ← div_eq_mul_inv, max_comm]

/-- Cyclic shift bijection `i ↦ (i - a) mod k` on `Fin k`. -/
private def cyclicShiftEquiv {k : ℕ} (a : Fin k) : Fin k ≃ Fin k where
  toFun i :=
    if h : a.val ≤ i.val then ⟨i.val - a.val, by omega⟩
    else ⟨k - a.val + i.val, by omega⟩
  invFun m :=
    if h : m.val < k - a.val then ⟨a.val + m.val, by omega⟩
    else ⟨m.val - (k - a.val), by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h : a.val ≤ i.val
    · simp only [dite_eq_left h]
      have h1 : i.val - a.val < k - a.val := by omega
      simp only [dite_eq_left h1]
      omega
    · simp only [dite_eq_right h]
      have h1 : ¬ (k - a.val + i.val < k - a.val) := by omega
      simp only [dite_eq_right h1]
      omega
  right_inv m := by
    ext
    dsimp only
    by_cases h : m.val < k - a.val
    · simp only [dite_eq_left h]
      have h1 : a.val ≤ a.val + m.val := by omega
      simp only [dite_eq_left h1]
      omega
    · simp only [dite_eq_right h]
      have h1 : ¬ (a.val ≤ m.val - (k - a.val)) := by omega
      simp only [dite_eq_right h1]
      omega

/-- **Pointwise Permutation Domination Theorem:**
For every min-covolume `q`-reduced prefix with maximum `M = max r_i`, there exists a cyclic
shift permutation `σ : Equiv.Perm (Fin k)` such that `M / r_i ≤ q^(σ i)` for all `i : Fin k`. -/
theorem pointwise_perm_domination {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    let rk : Fin k → ℝ := fun i => r (Fin.castLE hkt i)
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne rk
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, M / rk i ≤ q ^ (σ i).val := by
  intro rk hne M
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_sup' hne rk
  have hMa : M = rk a := ha_eq
  refine ⟨cyclicShiftEquiv a, fun i => ?_⟩
  have hri : 0 < rk i := hr (Fin.castLE hkt i)
  rw [hMa, div_le_iff₀ hri]
  have hpair := min_prefix_pair_bound r hr hq hstep hk0 hkt hmin a i
  by_cases hai : a ≤ i
  · have hpi : (cyclicShiftEquiv a i).val = i.val - a.val := by
      simp only [cyclicShiftEquiv, Equiv.coe_fn_mk,
        dite_eq_left (show a.val ≤ i.val from hai)]
    rw [hpi]
    exact hpair.1 hai
  · have hia : i < a := lt_of_not_ge hai
    have hpi : (cyclicShiftEquiv a i).val = k - a.val + i.val := by
      simp only [cyclicShiftEquiv, Equiv.coe_fn_mk,
        dite_eq_right (show ¬ a.val ≤ i.val from hai)]
    rw [hpi]
    exact (hpair.2 hia).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (by omega)) hri.le)

/-- **Exact Worst-Case Diagonal-Flooring Covolume Product Bound:**
Over ALL min-covolume `q`-reduced prefixes with maximum diagonal `M = max r_i`,
`∏_{i < k} max 1 (τ / r_i) ≤ ∏_{m < k} max 1 (q^m / (M / τ))` (attained by `r_i = M q⁻ⁱ`). -/
theorem diagonalFloor_worstCase_prod_le {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q τ : ℝ} (hq : 1 ≤ q) (hτ : 0 < τ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    let rk : Fin k → ℝ := fun i => r (Fin.castLE hkt i)
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne rk
    ∏ i : Fin k, floorFactor rk τ i ≤
      ∏ m : Fin k, max 1 (q ^ m.val / (M / τ)) := by
  intro rk hne M
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_sup' hne rk
  have hMa : M = rk a := ha_eq
  have hMpos : 0 < M := hMa ▸ hr (Fin.castLE hkt a)
  have hSpos : 0 < M / τ := div_pos hMpos hτ
  let π := cyclicShiftEquiv a
  have hterm (i : Fin k) :
      floorFactor rk τ i ≤ max 1 (q ^ (π i).val / (M / τ)) := by
    unfold floorFactor
    refine max_le_max_left 1 ?_
    have hri : 0 < rk i := hr (Fin.castLE hkt i)
    have hrewrite : τ / rk i = (M / rk i) / (M / τ) := by
      field_simp [hMpos.ne', hri.ne', hτ.ne']
    rw [hrewrite]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    rw [hMa, div_le_iff₀ hri]
    have hpair := min_prefix_pair_bound r hr hq hstep hk0 hkt hmin a i
    by_cases hai : a ≤ i
    · have hpi : (π i).val = i.val - a.val := by
        simp only [π, cyclicShiftEquiv, Equiv.coe_fn_mk,
          dite_eq_left (show a.val ≤ i.val from hai)]
      rw [hpi]
      exact hpair.1 hai
    · have hia : i < a := lt_of_not_ge hai
      have hpi : (π i).val = k - a.val + i.val := by
        simp only [π, cyclicShiftEquiv, Equiv.coe_fn_mk,
          dite_eq_right (show ¬ a.val ≤ i.val from hai)]
      rw [hpi]
      exact (hpair.2 hia).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq (by omega)) hri.le)
  calc
    ∏ i : Fin k, floorFactor rk τ i
        ≤ ∏ i : Fin k, max 1 (q ^ (π i).val / (M / τ)) :=
      Finset.prod_le_prod₀ (fun i _ => (floorFactor_pos rk τ i).le) (fun i _ => hterm i)
    _ = ∏ m : Fin k, max 1 (q ^ m.val / (M / τ)) :=
      Equiv.prod_comp π (fun m : Fin k => max 1 (q ^ m.val / (M / τ)))

/-- **Sharp Rearrangement Bound for Upper-Triangular Frobenius Weight Sum (with Diagonal Flooring):**
For any min-covolume `q`-reduced prefix with maximum `M = max r_i` and floor threshold `τ > 0`,
`∑_{j < k} (j + 1) * (M / max r_j τ)² ≤ ∑_{j < k} (j + 1) * min(max 1 (M / τ), q^j)²`. -/
theorem diagonalFloor_worstCase_frobSum_le {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q τ : ℝ} (hq : 1 ≤ q) (hτ : 0 < τ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    let rk : Fin k → ℝ := fun i => r (Fin.castLE hkt i)
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne rk
    let S_fl : ℝ := max 1 (M / τ)
    ∑ j : Fin k, ((j.val + 1 : ℝ) * (M / max (rk j) τ) ^ 2) ≤
      ∑ j : Fin k, ((j.val + 1 : ℝ) * (min S_fl (q ^ j.val)) ^ 2) := by
  intro rk hne M S_fl
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_sup' hne rk
  have hMa : M = rk a := ha_eq
  have hMpos : 0 < M := hMa ▸ hr (Fin.castLE hkt a)
  let π : Equiv.Perm (Fin k) := cyclicShiftEquiv a
  have hbound (j : Fin k) : M / max (rk j) τ ≤ min S_fl (q ^ (π j).val) := by
    refine le_min ?_ ?_
    · exact (div_le_div_of_nonneg_left hMpos.le hτ (le_max_right _ _)).trans (le_max_right 1 _)
    · have hrj : 0 < rk j := hr (Fin.castLE hkt j)
      have hdiv : M / max (rk j) τ ≤ M / rk j :=
        div_le_div_of_nonneg_left hMpos.le hrj (le_max_left _ _)
      refine hdiv.trans ?_
      rw [hMa, div_le_iff₀ hrj]
      have hpair := min_prefix_pair_bound r hr hq hstep hk0 hkt hmin a j
      by_cases haj : a ≤ j
      · have hpj : (π j).val = j.val - a.val := by
          simp only [π, cyclicShiftEquiv, Equiv.coe_fn_mk,
            dite_eq_left (show a.val ≤ j.val from haj)]
        rw [hpj]
        exact hpair.1 haj
      · have hja : j < a := lt_of_not_ge haj
        have hpj : (π j).val = k - a.val + j.val := by
          simp only [π, cyclicShiftEquiv, Equiv.coe_fn_mk,
            dite_eq_right (show ¬ a.val ≤ j.val from haj)]
        rw [hpj]
        exact (hpair.2 hja).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hq (by omega)) hrj.le)
  let f : Fin k → ℝ := fun j => (j.val + 1 : ℝ)
  let g : Fin k → ℝ := fun m => (min S_fl (q ^ m.val)) ^ 2
  have hmono_f : Monotone f := by
    intro i j hij
    have : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
    dsimp only [f]
    linarith
  have hmono_g : Monotone g := by
    intro i j hij
    have hnn : 0 ≤ min S_fl (q ^ i.val) :=
      le_min (le_trans zero_le_one (le_max_left 1 _)) (pow_nonneg (by linarith) _)
    exact pow_le_pow_left₀ hnn (min_le_min_left S_fl (pow_le_pow_right₀ hq hij)) 2
  have hmv : Monovary f g := hmono_f.monovary hmono_g
  calc
    ∑ j : Fin k, ((j.val + 1 : ℝ) * (M / max (rk j) τ) ^ 2)
        ≤ ∑ j : Fin k, f j * g (π j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hpos_j : 0 ≤ (j.val + 1 : ℝ) := by positivity
      have hnn : 0 ≤ M / max (rk j) τ :=
        div_nonneg hMpos.le (le_trans hτ.le (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (hbound j) 2) hpos_j
    _ ≤ ∑ j : Fin k, f j * g j :=
      hmv.sum_mul_comp_perm_le_sum_mul (σ := π)

/-- **Sharp Rearrangement Bound (Unfloored):**
`∑_{j < k} (j + 1) * (M / r_j)² ≤ ∑_{j < k} (j + 1) * q^(2j)`, saving an extra `√k` factor
on top of the `√2` upper-triangular saving (~4–5 bits at `k = 1024`). -/
theorem min_prefix_unfloored_frobSum_le {t k : ℕ} (r : Fin t → ℝ)
    (hr : ∀ i : Fin t, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t → prefixGeoMean r k ≤ prefixGeoMean r j) :
    let rk : Fin k → ℝ := fun i => r (Fin.castLE hkt i)
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne rk
    ∑ j : Fin k, ((j.val + 1 : ℝ) * (M / rk j) ^ 2) ≤
      ∑ j : Fin k, ((j.val + 1 : ℝ) * (q ^ j.val) ^ 2) := by
  intro rk hne M
  let τ : ℝ := Finset.univ.inf' hne rk
  have hτ_pos : 0 < τ :=
    (Finset.lt_inf'_iff hne).mpr fun j _ => hr (Fin.castLE hkt j)
  have hmax_eq (j : Fin k) : max (rk j) τ = rk j :=
    max_eq_left (Finset.inf'_le rk (Finset.mem_univ j))
  have h1 := diagonalFloor_worstCase_frobSum_le r hr hq hτ_pos hstep hk0 hkt hmin
  have hrew :
      (∑ j : Fin k, ((j.val + 1 : ℝ) * (M / rk j) ^ 2)) =
        ∑ j : Fin k, ((j.val + 1 : ℝ) * (M / max (rk j) τ) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmax_eq j]
  rw [hrew]
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  have hnn : 0 ≤ min (max 1 (M / τ)) (q ^ j.val) :=
    le_min (le_trans zero_le_one (le_max_left 1 _)) (pow_nonneg (by linarith) _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (min_le_right _ _) 2) (by positivity)

private theorem two_mul_sum_sub (k L : ℕ) :
    2 * (∑ m ∈ Finset.range k, (m - L)) = (k - 1 - L) * (k - L) := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.zero_sub]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases h : L < n
    · obtain ⟨d, hd⟩ : ∃ d, n - L = d + 1 := ⟨n - L - 1, by omega⟩
      have h1 : n - 1 - L = d := by omega
      have h2 : n + 1 - 1 - L = d + 1 := by omega
      have h3 : n + 1 - L = d + 2 := by omega
      rw [h1, h2, h3, hd]
      ring
    · have h1 : n - L = 0 := by omega
      have h2 : n - 1 - L = 0 := by omega
      have h3 : n + 1 - 1 - L = 0 := by omega
      rw [h1, h2, h3]
      ring

/-- Closed-form quadratic exponent bound for the worst-case diagonal-flooring product:
if `q^L ≤ S`, then `∏_{m < k} max 1 (q^m / S) ≤ q^((k - 1 - L) * (k - L) / 2)`. -/
theorem diagonalFloor_worstCase_pow_le {k L : ℕ} {q S : ℝ}
    (hq : 1 ≤ q) (hS : q ^ L ≤ S) :
    ∏ m : Fin k, max 1 (q ^ m.val / S) ≤ q ^ ((k - 1 - L) * (k - L) / 2) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hSpos : 0 < S := lt_of_lt_of_le (pow_pos hq0 L) hS
  have hterm (m : Fin k) : max 1 (q ^ m.val / S) ≤ q ^ (m.val - L) := by
    refine max_le (one_le_pow₀ hq) ?_
    rw [div_le_iff₀ hSpos]
    calc
      q ^ m.val ≤ q ^ ((m.val - L) + L) := pow_le_pow_right₀ hq (by omega)
      _ = q ^ (m.val - L) * q ^ L := pow_add q (m.val - L) L
      _ ≤ q ^ (m.val - L) * S := mul_le_mul_of_nonneg_left hS (pow_nonneg hq0.le _)
  have hprod : ∏ m : Fin k, max 1 (q ^ m.val / S) ≤
      q ^ (∑ m : Fin k, (m.val - L)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => le_trans zero_le_one (le_max_left _ _))
      (fun m _ => hterm m)
  refine hprod.trans (pow_le_pow_right₀ hq ?_)
  have hsum : 2 * (∑ m : Fin k, (m.val - L)) = (k - 1 - L) * (k - L) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => m - L) k]
    exact two_mul_sum_sub k L
  omega

end Compressor.Primal
