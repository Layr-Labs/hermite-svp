import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Universal Exact Voronoi Engine for Dimension `d = 6` (`γ_6^6 = 64/3`, Barnes 1957)

Self-contained mathematical engine proving `exactHermite_6` from verified pure-`ℤ` certificates:
1. Matrix / Frobenius / Hadamard AM–GM / finite unimodular minimization over `M = 7` perfect forms.
2. Symmetric-21 encoding, pointed Farkas (`cone_mem_of_dual_nonneg`), Local-to-Global Polytope
   Completeness (`local_to_global_polytope`), and Double Description Method (`ddm_step_subset`).
3. `O(log n)` binary-trie `RTree` + pure-`ℤ` computable DDM verifier `checkDDMCert` + `checkDDMCert_sound`
   + `zero_of_checkA0Inv`.
4. Exact finite automorphism/stabilizer groups `IsAut6`, `IsStab6`, minimal-vector completeness
   via Cholesky box (`min_vecs_complete_of_box`), pure-`ℤ` depth-1 & depth-2 tangent-cone verifiers
   (`checkDirWitnesses_sound`, `checkDepth2Orbit_sound`), and master theorem `l2g_form_inCone`.
5. Exact closed-form `K_6` edge-weight lemma (`k6_edge_weights`) for `D_6`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.VoronoiExact6Engine

open scoped BigOperators Matrix RealInnerProductSpace
open InnerProductSpace

/-! ## Section 1: Matrix Casts, Frobenius Coercivity, Hadamard AM–GM, & Finite Minimization -/

abbrev matQ2R {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Rat.cast : ℚ → ℝ)

abbrev matZ2Q {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  A.map (Int.cast : ℤ → ℚ)

abbrev matZ2R {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Int.cast : ℤ → ℝ)

theorem matQ2R_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℚ) :
    matQ2R (A * B) = matQ2R A * matQ2R B := by
  ext i j; simp [matQ2R, Matrix.mul_apply]

theorem matQ2R_one {d : Nat} : matQ2R (1 : Matrix (Fin d) (Fin d) ℚ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matQ2R, Matrix.one_apply, h]

theorem matQ2R_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) :
    matQ2R Aᵀ = (matQ2R A)ᵀ := by
  ext i j; rfl

theorem matQ2R_diagonal {d : Nat} (v : Fin d → ℚ) :
    matQ2R (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : ℝ)) := by
  ext i j; by_cases h : i = j <;> simp [matQ2R, Matrix.diagonal_apply, h]

theorem matQ2R_matZ2Q {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) :
    matQ2R (matZ2Q A) = matZ2R A := by
  ext i j; simp [matQ2R, matZ2Q, matZ2R]

theorem matZ2Q_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℤ) :
    matZ2Q (A * B) = matZ2Q A * matZ2Q B := by
  ext i j; simp [matZ2Q, Matrix.mul_apply]

theorem matZ2Q_one {d : Nat} : matZ2Q (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j; simp [matZ2Q, Matrix.one_apply]

theorem matZ2Q_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) :
    matZ2Q Aᵀ = (matZ2Q A)ᵀ := by
  ext i j; rfl

theorem matZ2R_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℤ) :
    matZ2R (A * B) = matZ2R A * matZ2R B := by
  ext i j; simp [matZ2R, Matrix.mul_apply]

theorem matZ2R_one {d : Nat} : matZ2R (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j; simp [matZ2R, Matrix.one_apply]

theorem matZ2R_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) :
    matZ2R Aᵀ = (matZ2R A)ᵀ := by
  ext i j; rfl

def frobSq {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

theorem frobSq_nonneg {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_eq_trace_mul_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq A = Matrix.trace (Aᵀ * A) := by
  unfold frobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem frobSq_mul_le {d : Nat} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  calc ∑ i : Fin d, ∑ j : Fin d, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, (B k j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin d, ∑ k : Fin d, (A i k) ^ 2) * (∑ j : Fin d, ∑ k : Fin d, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin d, ∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, ∑ j : Fin d, (B k j) ^ 2) := by
        congr 1; exact Finset.sum_comm

theorem vec_norm_sq_le_frob_mul {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, (A.mulVec v i) ^ 2 ≤ frobSq A * ∑ j : Fin d, (v j) ^ 2 := by
  unfold frobSq
  calc ∑ i : Fin d, (A.mulVec v i) ^ 2
      ≤ ∑ i : Fin d, (∑ j : Fin d, (A i j) ^ 2) * (∑ j : Fin d, (v j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    _ = (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ∑ j : Fin d, (v j) ^ 2 := by
        rw [← Finset.sum_mul]

def quadVal {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j

theorem quadVal_conj {d : Nat} (A U : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadVal (Uᵀ * A * U) v = quadVal A (U.mulVec v) := by
  unfold quadVal Matrix.mulVec dotProduct
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∀ i j : Fin d,
      v i * (∑ x : Fin d, (∑ y : Fin d, U y i * A y x) * U x j) * v j =
      ∑ y : Fin d, ∑ x : Fin d, (U y i * v i) * A y x * (U x j * v j) := fun i j => by
    rw [Finset.mul_sum, Finset.sum_mul]
    trans ∑ x : Fin d, ∑ y : Fin d, (U y i * v i) * A y x * (U x j * v j)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    · exact Finset.sum_comm
  have h2 : ∑ i : Fin d, ∑ j : Fin d, ∑ y : Fin d, ∑ x : Fin d, (U y i * v i) * A y x * (U x j * v j) =
      ∑ y : Fin d, ∑ x : Fin d, (∑ i : Fin d, U y i * v i) * A y x * (∑ j : Fin d, U x j * v j) := by
    trans ∑ i : Fin d, ∑ y : Fin d, ∑ x : Fin d, (U y i * v i) * A y x * (∑ j : Fin d, U x j * v j)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_mul, Finset.sum_mul]
  simpa only [h1] using h2

theorem trace_eq_double_sum {d : Nat} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : Bᵀ = B) :
    Matrix.trace (A * B) = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : B j i = B i j := by
    have := congrFun (congrFun hB i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]

theorem trace_utdu_eq_frob {d : Nat} (L Rinv : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ)
    (hD : ∀ i, 0 < D i) (U : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (Uᵀ * (Lᵀ * Matrix.diagonal D * L) * U * (Rinv * Rinvᵀ)) =
      frobSq (Matrix.diagonal (fun i => Real.sqrt (D i)) * L * U * Rinv) := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (D i))
  have hS_sq : Sᵀ * S = Matrix.diagonal D := by
    ext i j
    simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · exact Real.mul_self_sqrt (hD i).le
    · rfl
  rw [frobSq_eq_trace_mul_transpose]
  have h1 : Matrix.trace (Uᵀ * (Lᵀ * Matrix.diagonal D * L) * U * (Rinv * Rinvᵀ)) =
      Matrix.trace (Rinvᵀ * (Uᵀ * (Lᵀ * (Sᵀ * S) * L) * U) * Rinv) := by
    rw [← hS_sq]
    have hassoc : Uᵀ * (Lᵀ * (Sᵀ * S) * L) * U * (Rinv * Rinvᵀ) =
        (Uᵀ * (Lᵀ * (Sᵀ * S) * L) * U * Rinv) * Rinvᵀ := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  congr 1
  simp only [S, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Hadamard inequality + AM–GM: for any `M : Matrix (Fin d) (Fin d) ℝ` (`0 < d`),
`(M.det)^2 ≤ (frobSq M / d)^d`. -/
theorem det_sq_le_frobSq_div_pow {d : Nat} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    M.det ^ 2 ≤ (frobSq M / (d : ℝ)) ^ d := by
  by_cases hdet : M.det = 0
  · rw [hdet, zero_pow (by decide)]; exact pow_nonneg (div_nonneg (frobSq_nonneg M) (by positivity)) d
  let e0 : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => M i j)
  have hf_toMat : e0.toBasis.toMatrix f = M := by
    ext i j; rw [Module.Basis.toMatrix_apply]
    have hf_eq : f j = ∑ r : Fin d, M r j • e0 r := by
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective; ext r
      simp [f, e0, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hf_eq, map_sum]; simp
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
  let ob : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := gramSchmidtOrthonormalBasis hcard f
  let R : Matrix (Fin d) (Fin d) ℝ := ob.toBasis.toMatrix f
  have hupper : R.IsUpperTriangular := gramSchmidtOrthonormalBasis_inv_isUpperTriangular hcard f
  let Q : Matrix (Fin d) (Fin d) ℝ := e0.toBasis.toMatrix ob.toBasis
  have hQR : Q * R = M := by
    rw [← hf_toMat]; exact Module.Basis.toMatrix_mul_toMatrix e0.toBasis ob.toBasis f
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j
    have hq_ij : ∀ a b, Q a b = (ob b) a := fun a b => by
      change e0.toBasis.repr (ob b) a = (ob b) a
      simpa [e0] using e0.repr_apply_apply (ob b) a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin d, Qᵀ i k * Q k j = ⟪ob i, ob j⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.transpose_apply, hq_ij, RCLike.inner_apply, conj_trivial]
      ring
    rw [hsum, orthonormal_iff_ite.mp ob.orthonormal i j]
  have hQdet2 : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQTQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith only [h1]
  have hMdet2 : M.det ^ 2 = ∏ j : Fin d, (R j j) ^ 2 := by
    rw [← hQR, Matrix.det_mul, mul_pow, hQdet2, one_mul, Matrix.det_of_isUpperTriangular hupper, Finset.prod_pow]
  have hcol_le : ∀ j : Fin d, (R j j) ^ 2 ≤ ∑ i : Fin d, (M i j) ^ 2 := fun j => by
    have hnorm1 : ∑ i : Fin d, (M i j) ^ 2 = ‖f j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, Real.norm_eq_abs, sq_abs]
    have hnorm2 : ‖f j‖ ^ 2 = ∑ i : Fin d, (R i j) ^ 2 := by
      rw [← ob.repr.norm_map (f j), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [hnorm1, hnorm2]
    exact Finset.single_le_sum (f := fun i => (R i j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hprod_le : ∏ j : Fin d, (R j j) ^ 2 ≤ ∏ j : Fin d, (∑ i : Fin d, (M i j) ^ 2) := by
    have hgen : ∀ S : Finset (Fin d), ∏ j ∈ S, (R j j) ^ 2 ≤ ∏ j ∈ S, (∑ i : Fin d, (M i j) ^ 2) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hcol_le a) ih (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact hgen Finset.univ
  have hamgm : ∏ j : Fin d, (∑ i : Fin d, (M i j) ^ 2) ^ ((1 : ℝ) / (d : ℝ)) ≤
      ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * (∑ i : Fin d, (M i j) ^ 2) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (d : ℝ))
      (fun j => ∑ i : Fin d, (M i j) ^ 2)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, (Nat.cast_pos.mpr hd).ne'])
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_eq : ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * (∑ i : Fin d, (M i j) ^ 2) = frobSq M / (d : ℝ) := by
    rw [← Finset.mul_sum]; unfold frobSq; rw [Finset.sum_comm]; ring
  rw [hsum_eq] at hamgm
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) hamgm d
  have hlhs_eq : (∏ j : Fin d, (∑ i : Fin d, (M i j) ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d =
      ∏ j : Fin d, (∑ i : Fin d, (M i j) ^ 2) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      one_div_mul_cancel (Nat.cast_pos.mpr hd).ne', Real.rpow_one]
  rw [hlhs_eq] at hpow
  exact hMdet2.le.trans (hprod_le.trans hpow)

/-- Core Voronoi AM–GM determinant lower bound from a conic decomposition of `Y = U0 (Q Qᵀ) U0ᵀ`. -/
theorem det_ge_of_cone_decomp {d : Nat} (hd : 0 < d)
    {P L : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ}
    {R_s Q U0 U0inv : Matrix (Fin d) (Fin d) ℝ}
    (hL_ut : L.IsUpperTriangular) (hL_diag : ∀ i, L i i = 1)
    (hD_pos : ∀ i, 0 < D i)
    (hP_eq : P = Lᵀ * Matrix.diagonal D * L)
    (hRQ : R_s * Q = 1)
    (hU0_inv : U0 * U0inv = 1)
    (hU0_det : U0.det ^ 2 = 1)
    (hH_min : ∀ v : Fin d → ℤ, v ≠ 0 →
      (1 : ℝ) ≤ ∑ i : Fin d, ∑ j : Fin d, (v i : ℝ) * ((U0invᵀ * (R_sᵀ * R_s) * U0inv) i j) * (v j : ℝ))
    {m : Nat} (vs : Fin m → Fin d → ℤ) (lam : Fin m → ℝ)
    (hvs_ne : ∀ r, vs r ≠ 0)
    (hlam_nn : ∀ r, 0 ≤ lam r)
    (hvs_P : ∀ r, ∑ i : Fin d, ∑ j : Fin d, (vs r i : ℝ) * P i j * (vs r j : ℝ) = 1)
    (hY_eq : U0 * (Q * Qᵀ) * U0ᵀ = Matrix.of (fun i j => ∑ r : Fin m, lam r * (vs r i : ℝ) * (vs r j : ℝ))) :
    ∏ i : Fin d, D i ≤ R_s.det ^ 2 := by
  let Y : Matrix (Fin d) (Fin d) ℝ := U0 * (Q * Qᵀ) * U0ᵀ
  let H : Matrix (Fin d) (Fin d) ℝ := U0invᵀ * (R_sᵀ * R_s) * U0inv
  have hQR : Q * R_s = 1 := mul_eq_one_comm.mp hRQ
  have hU0invU0 : U0inv * U0 = 1 := mul_eq_one_comm.mp hU0_inv
  have hHY : H * Y = 1 := by
    dsimp only [H, Y]
    have h1 : (U0invᵀ * (R_sᵀ * R_s) * U0inv) * (U0 * (Q * Qᵀ) * U0ᵀ) =
        U0invᵀ * R_sᵀ * (R_s * (U0inv * U0) * Q) * Qᵀ * U0ᵀ := by simp only [Matrix.mul_assoc]
    rw [h1, hU0invU0, Matrix.mul_one, hRQ, Matrix.mul_one]
    have h2 : U0invᵀ * R_sᵀ * Qᵀ * U0ᵀ = (U0 * (Q * R_s) * U0inv)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h2, hQR, Matrix.mul_one, hU0_inv, Matrix.transpose_one]
  have htr_eq : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      Matrix.trace (A * Y) = ∑ r : Fin m, lam r * (∑ i : Fin d, ∑ j : Fin d, (vs r i : ℝ) * A i j * (vs r j : ℝ)) := by
    intro A
    unfold Matrix.trace Matrix.diag
    have hYij : ∀ i j, Y i j = ∑ r : Fin m, lam r * (vs r i : ℝ) * (vs r j : ℝ) := fun i j => by
      dsimp only [Y]; rw [hY_eq]; rfl
    have h1 : ∀ i : Fin d, (A * Y) i i =
        ∑ r : Fin m, lam r * (∑ j : Fin d, (vs r i : ℝ) * A i j * (vs r j : ℝ)) := fun i => by
      rw [Matrix.mul_apply]
      simp_rw [hYij, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
  have htrP : Matrix.trace (P * Y) = ∑ r : Fin m, lam r := by
    rw [htr_eq P]; refine Finset.sum_congr rfl fun r _ => by rw [hvs_P r, mul_one]
  have htrH : Matrix.trace (H * Y) = (d : ℝ) := by
    rw [hHY]; unfold Matrix.trace Matrix.diag; simp
  have htrP_le_d : Matrix.trace (P * Y) ≤ (d : ℝ) := by
    rw [htrP, ← htrH, htr_eq H]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 := hH_min (vs r) (hvs_ne r)
    nlinarith only [h1, hlam_nn r]
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (D i)) * L * U0 * Q
  have hfrob : frobSq M = Matrix.trace (P * Y) := by
    rw [frobSq_eq_trace_mul_transpose]
    have hMTM : Mᵀ * M = Qᵀ * U0ᵀ * P * U0 * Q := by
      dsimp only [M]
      have hdiag : Matrix.diagonal (fun i => Real.sqrt (D i)) * Matrix.diagonal (fun i => Real.sqrt (D i)) = Matrix.diagonal D := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hD_pos i).le
      calc (Matrix.diagonal (fun i => Real.sqrt (D i)) * L * U0 * Q)ᵀ * (Matrix.diagonal (fun i => Real.sqrt (D i)) * L * U0 * Q)
          = Qᵀ * U0ᵀ * (Lᵀ * (Matrix.diagonal (fun i => Real.sqrt (D i)) * Matrix.diagonal (fun i => Real.sqrt (D i))) * L) * U0 * Q := by
              simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Qᵀ * U0ᵀ * P * U0 * Q := by rw [hdiag, ← hP_eq]
    rw [hMTM]
    calc Matrix.trace (Qᵀ * U0ᵀ * P * U0 * Q)
        = Matrix.trace ((Qᵀ * U0ᵀ) * (P * U0 * Q)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((P * U0 * Q) * (Qᵀ * U0ᵀ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (P * Y) := by dsimp only [Y]; simp only [Matrix.mul_assoc]
  have hMdet2 : M.det ^ 2 = (∏ i : Fin d, D i) * Q.det ^ 2 := by
    dsimp only [M]
    have hLdet : L.det = 1 := by rw [Matrix.det_of_isUpperTriangular hL_ut]; simp [hL_diag]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hLdet, mul_one,
      mul_pow, mul_pow, hU0_det, mul_one, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hD_pos i).le
  have hRQ_det : R_s.det ^ 2 * Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hRQ; rw [Matrix.det_mul, Matrix.det_one] at h1
    nlinarith only [h1]
  have hhad := det_sq_le_frobSq_div_pow hd M
  rw [hMdet2, hfrob] at hhad
  have hdiv_le1 : Matrix.trace (P * Y) / (d : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hd)]; exact htrP_le_d
  have htr_nn : 0 ≤ Matrix.trace (P * Y) := by rw [← hfrob]; exact frobSq_nonneg M
  have hpow_le1 : (Matrix.trace (P * Y) / (d : ℝ)) ^ d ≤ 1 :=
    pow_le_one₀ (div_nonneg htr_nn (by positivity)) hdiv_le1
  have hprodQ_le1 : (∏ i : Fin d, D i) * Q.det ^ 2 ≤ 1 := hhad.trans hpow_le1
  have hR2_pos : 0 < R_s.det ^ 2 := by
    have hne : R_s.det ≠ 0 := fun h => by rw [h, zero_pow (by decide), zero_mul] at hRQ_det; norm_num at hRQ_det
    exact sq_pos_of_ne_zero hne
  have hmul := mul_le_mul_of_nonneg_left hprodQ_le1 hR2_pos.le
  rw [mul_one] at hmul
  have hlhs : R_s.det ^ 2 * ((∏ i : Fin d, D i) * Q.det ^ 2) = ∏ i : Fin d, D i := by
    calc R_s.det ^ 2 * ((∏ i : Fin d, D i) * Q.det ^ 2)
        = (∏ i : Fin d, D i) * (R_s.det ^ 2 * Q.det ^ 2) := by ring
      _ = ∏ i : Fin d, D i := by rw [hRQ_det, mul_one]
  rwa [hlhs] at hmul

/-- Existence of a nonzero shortest integer lattice vector for any invertible `R : Matrix (Fin d) (Fin d) ℝ`. -/
theorem exists_shortest_int_vec {d : Nat} (hd : 0 < d)
    (R Q : Matrix (Fin d) (Fin d) ℝ) (hRQ : R * Q = 1) :
    ∃ v0 : Fin d → ℤ, v0 ≠ 0 ∧
      0 < ∑ i : Fin d, (R.mulVec (fun j => (v0 j : ℝ)) i) ^ 2 ∧
      ∀ v : Fin d → ℤ, v ≠ 0 →
        ∑ i : Fin d, (R.mulVec (fun j => (v0 j : ℝ)) i) ^ 2 ≤
        ∑ i : Fin d, (R.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
  have hQR : Q * R = 1 := mul_eq_one_comm.mp hRQ
  let e0 : Fin d → ℤ := fun j => if j = ⟨0, hd⟩ then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h ⟨0, hd⟩; simp [e0] at this
  let normSq : (Fin d → ℤ) → ℝ := fun v => ∑ i : Fin d, (R.mulVec (fun j => (v j : ℝ)) i) ^ 2
  let B : ℝ := normSq e0
  let K : ℤ := Int.ceil (frobSq Q * B + 1) + 1
  have hK_pos : 1 ≤ K := by
    have hnn : 0 ≤ frobSq Q * B := mul_nonneg (frobSq_nonneg Q) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have : (1 : ℝ) ≤ (Int.ceil (frobSq Q * B + 1) : ℝ) := by linarith [Int.le_ceil (frobSq Q * B + 1)]
    have : (1 : ℤ) ≤ Int.ceil (frobSq Q * B + 1) := by exact_mod_cast this
    omega
  let S : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-K) K).filter (fun v => v ≠ 0)
  have he0_mem : e0 ∈ S := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => Finset.mem_Icc.mpr ?_, he0_ne⟩
    dsimp only [e0]; split_ifs <;> omega
  obtain ⟨v0, hv0_mem, hv0_min⟩ := Finset.exists_min_image S normSq ⟨e0, he0_mem⟩
  have hv0_ne : v0 ≠ 0 := (Finset.mem_filter.mp hv0_mem).2
  have hvec_coercive : ∀ v : Fin d → ℤ, ∑ j : Fin d, (v j : ℝ) ^ 2 ≤ frobSq Q * normSq v := fun v => by
    have hmul : Q.mulVec (R.mulVec (fun j => (v j : ℝ))) = fun j => (v j : ℝ) := by
      rw [Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]
    have h1 := vec_norm_sq_le_frob_mul Q (R.mulVec (fun j => (v j : ℝ)))
    rwa [hmul] at h1
  have hv0_pos : 0 < normSq v0 := by
    have hne : ∃ j : Fin d, v0 j ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv0_ne (funext hall)
    obtain ⟨j0, hj0⟩ := hne
    have h1 : (1 : ℝ) ≤ (v0 j0 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (v0 j0) ^ 2 := by have hpos : (0 : ℤ) < (v0 j0) ^ 2 := sq_pos_of_ne_zero hj0; omega
      exact_mod_cast this
    have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin d, (v0 j : ℝ) ^ 2 :=
      h1.trans (Finset.single_le_sum (f := fun j => (v0 j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j0))
    have hc := hvec_coercive v0
    by_contra hle; push Not at hle
    have h0 : normSq v0 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [h0, mul_zero] at hc; linarith
  refine ⟨v0, hv0_ne, hv0_pos, fun v hv_ne => ?_⟩
  by_cases hleB : normSq v ≤ B
  · have hv_mem : v ∈ S := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => Finset.mem_Icc.mpr ?_, hv_ne⟩
      have hj_sq : (v j : ℝ) ^ 2 ≤ frobSq Q * B :=
        (Finset.single_le_sum (f := fun j => (v j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          ((hvec_coercive v).trans (mul_le_mul_of_nonneg_left hleB (frobSq_nonneg Q)))
      have hj_abs : |(v j : ℝ)| ≤ (K : ℝ) := by
        have hK_ge : frobSq Q * B + 1 ≤ (K : ℝ) := by
          have := Int.le_ceil (frobSq Q * B + 1)
          have h1 : (Int.ceil (frobSq Q * B + 1) : ℝ) + 1 = (K : ℝ) := by dsimp only [K]; push_cast; rfl
          linarith
        have hsq : |(v j : ℝ)| ^ 2 ≤ (K : ℝ) ^ 2 := by
          rw [sq_abs]; nlinarith [frobSq_nonneg Q, hK_ge]
        nlinarith [abs_nonneg (v j : ℝ), hK_ge, frobSq_nonneg Q]
      have h := abs_le.mp hj_abs
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    exact hv0_min v hv_mem
  · push_neg at hleB
    exact (hv0_min e0 he0_mem).trans hleB.le

/-- Existence of global minimizer `(k_0, U_0)` of `tr(Uᵀ P_k U (Q Qᵀ))` over `Fin M × GL_d(ℤ)`. -/
theorem exists_voronoi_min {d M : Nat} (hM : 0 < M)
    (P L Linv : Fin M → Matrix (Fin d) (Fin d) ℝ) (D : Fin M → Fin d → ℝ)
    (R_s Q : Matrix (Fin d) (Fin d) ℝ) (hRQ : R_s * Q = 1)
    (hD_pos : ∀ k i, 0 < D k i)
    (hP_eq : ∀ k, P k = (L k)ᵀ * Matrix.diagonal (D k) * L k)
    (hLinv : ∀ k, Linv k * L k = 1) :
    ∃ (k0 : Fin M) (U0 U0inv : Matrix (Fin d) (Fin d) ℤ),
      U0 * U0inv = 1 ∧ U0inv * U0 = 1 ∧
      ∀ (k : Fin M) (U Uinv : Matrix (Fin d) (Fin d) ℤ),
        U * Uinv = 1 → Uinv * U = 1 →
        Matrix.trace ((matZ2R U0)ᵀ * P k0 * matZ2R U0 * (Q * Qᵀ)) ≤
        Matrix.trace ((matZ2R U)ᵀ * P k * matZ2R U * (Q * Qᵀ)) := by
  classical
  let X : Matrix (Fin d) (Fin d) ℝ := Q * Qᵀ
  let obj : Fin M × Matrix (Fin d) (Fin d) ℤ → ℝ :=
    fun p => Matrix.trace ((matZ2R p.2)ᵀ * P p.1 * matZ2R p.2 * X)
  let B : ℝ := obj (⟨0, hM⟩, 1)
  let cInv : Fin M → ℝ := fun k =>
    frobSq (Linv k * Matrix.diagonal (fun i => (Real.sqrt (D k i))⁻¹)) * frobSq R_s
  let C_coerc : ℝ := (∑ k : Fin M, cInv k) + 1
  have hcoerc : ∀ k (U : Matrix (Fin d) (Fin d) ℤ), frobSq (matZ2R U) ≤ C_coerc * obj (k, U) := by
    intro k U
    let Dsq := Matrix.diagonal (fun i => Real.sqrt (D k i))
    let Dinv := Matrix.diagonal (fun i => (Real.sqrt (D k i))⁻¹)
    let E := Dsq * L k * matZ2R U * Q
    have hE_frob : frobSq E = obj (k, U) := by
      rw [frobSq_eq_trace_mul_transpose]
      have hDD : Dsq * Dsq = Matrix.diagonal (D k) := by
        dsimp only [Dsq]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hD_pos k i).le
      have hETE : Eᵀ * E = Qᵀ * (matZ2R U)ᵀ * P k * matZ2R U * Q := by
        dsimp only [E]
        calc (Dsq * L k * matZ2R U * Q)ᵀ * (Dsq * L k * matZ2R U * Q)
            = Qᵀ * (matZ2R U)ᵀ * ((L k)ᵀ * (Dsq * Dsq) * L k) * matZ2R U * Q := by
                simp only [Matrix.transpose_mul, Dsq, Matrix.diagonal_transpose, Matrix.mul_assoc]
          _ = Qᵀ * (matZ2R U)ᵀ * P k * matZ2R U * Q := by rw [hDD, ← hP_eq k]
      rw [hETE]
      calc Matrix.trace (Qᵀ * (matZ2R U)ᵀ * P k * matZ2R U * Q)
          = Matrix.trace (Qᵀ * ((matZ2R U)ᵀ * P k * matZ2R U * Q)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((matZ2R U)ᵀ * P k * matZ2R U * Q) * Qᵀ) := Matrix.trace_mul_comm _ _
        _ = obj (k, U) := by dsimp only [obj, X]; simp only [Matrix.mul_assoc]
    have hDinvD : Dinv * Dsq = 1 := by
      dsimp only [Dinv, Dsq]; rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hD_pos k i)).ne'
    have hQR : Q * R_s = 1 := mul_eq_one_comm.mp hRQ
    have hU_eq : matZ2R U = (Linv k * Dinv) * E * R_s := by
      dsimp only [E]; symm
      calc (Linv k * Dinv) * (Dsq * L k * matZ2R U * Q) * R_s
          = Linv k * (Dinv * Dsq) * L k * matZ2R U * (Q * R_s) := by simp only [Matrix.mul_assoc]
        _ = (Linv k * L k) * matZ2R U := by rw [hDinvD, Matrix.mul_one, hQR, Matrix.mul_one]
        _ = matZ2R U := by rw [hLinv k, Matrix.one_mul]
    have h1 : frobSq (matZ2R U) ≤ frobSq (Linv k * Dinv) * frobSq E * frobSq R_s := by
      rw [hU_eq]
      exact (frobSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobSq_mul_le _ _) (frobSq_nonneg _))
    have hck : cInv k ≤ C_coerc := by
      dsimp only [C_coerc]
      have hle : cInv k ≤ ∑ k' : Fin M, cInv k' :=
        Finset.single_le_sum (fun k' _ => mul_nonneg (frobSq_nonneg _) (frobSq_nonneg _)) (Finset.mem_univ k)
      linarith
    calc frobSq (matZ2R U)
        ≤ cInv k * obj (k, U) := by rw [← hE_frob]; dsimp only [cInv]; linarith only [h1]
      _ ≤ C_coerc * obj (k, U) := mul_le_mul_of_nonneg_right hck (hE_frob ▸ frobSq_nonneg E)
  have hC_pos : 0 < C_coerc := by
    dsimp only [C_coerc]
    have hnn : 0 ≤ ∑ k : Fin M, cInv k := Finset.sum_nonneg fun k _ => mul_nonneg (frobSq_nonneg _) (frobSq_nonneg _)
    linarith
  let K : ℤ := Int.ceil (Real.sqrt (max 0 (C_coerc * max 0 B))) + 1
  have hK_ge1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ Real.sqrt (max 0 (C_coerc * max 0 B)) := Real.sqrt_nonneg _
    have hc : (0 : ℤ) ≤ Int.ceil (Real.sqrt (max 0 (C_coerc * max 0 B))) := Int.ceil_nonneg this
    omega
  let box : Finset (Matrix (Fin d) (Fin d) ℤ) :=
    Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d => Finset.Icc (-K) K
  let valid : Finset (Fin M × Matrix (Fin d) (Fin d) ℤ) :=
    (Finset.univ ×ˢ box).filter fun p => ∃ Uinv : Matrix (Fin d) (Fin d) ℤ, p.2 * Uinv = 1 ∧ Uinv * p.2 = 1
  have h1_in : (⟨0, hM⟩, (1 : Matrix (Fin d) (Fin d) ℤ)) ∈ valid := by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨1, mul_one 1, mul_one 1⟩⟩
    have hbox : ((1 : Matrix (Fin d) (Fin d) ℤ) : Fin d → Fin d → ℤ) ∈
        Fintype.piFinset (fun _ : Fin d => Fintype.piFinset fun _ : Fin d => Finset.Icc (-K) K) :=
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_Icc.mpr (by rw [Matrix.one_apply]; split_ifs <;> omega)
    exact hbox
  obtain ⟨⟨k0, U0⟩, hmem0, hmin0⟩ := valid.exists_min_image obj ⟨(⟨0, hM⟩, 1), h1_in⟩
  obtain ⟨U0inv, h0a, h0b⟩ := (Finset.mem_filter.mp hmem0).2
  refine ⟨k0, U0, U0inv, h0a, h0b, fun k U Uinv ha hb => ?_⟩
  by_cases hle : obj (k, U) ≤ B
  · have hUbox : U ∈ box := by
      have hbox : (U : Fin d → Fin d → ℤ) ∈
          Fintype.piFinset (fun _ : Fin d => Fintype.piFinset fun _ : Fin d => Finset.Icc (-K) K) :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (by
          have hfnn : 0 ≤ obj (k, U) := by
            have h1 := frobSq_nonneg (matZ2R U); have h2 := hcoerc k U; nlinarith
          have hsq : ((U i j : ℝ)) ^ 2 ≤ C_coerc * max 0 B := by
            have hterm : ((U i j : ℝ)) ^ 2 ≤ frobSq (matZ2R U) := by
              unfold frobSq
              have hrow : ((U i j : ℝ)) ^ 2 ≤ ∑ j' : Fin d, (matZ2R U i j') ^ 2 :=
                Finset.single_le_sum (f := fun j' => (matZ2R U i j') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              exact hrow.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            calc ((U i j : ℝ)) ^ 2 ≤ frobSq (matZ2R U) := hterm
              _ ≤ C_coerc * obj (k, U) := hcoerc k U
              _ ≤ C_coerc * max 0 B := mul_le_mul_of_nonneg_left (hle.trans (le_max_right 0 B)) hC_pos.le
          have habs : |(U i j : ℝ)| ≤ (K : ℝ) := by
            have h1 : |(U i j : ℝ)| ≤ Real.sqrt (max 0 (C_coerc * max 0 B)) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq.trans (le_max_right 0 _))
            have h2 := Int.le_ceil (Real.sqrt (max 0 (C_coerc * max 0 B)))
            have hK_r : (K : ℝ) = (Int.ceil (Real.sqrt (max 0 (C_coerc * max 0 B))) : ℝ) + 1 := by
              dsimp only [K]; push_cast; rfl
            linarith
          rw [← Int.cast_abs] at habs
          exact abs_le.mp (by exact_mod_cast habs))
      exact hbox
    exact hmin0 (k, U) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, hUbox⟩, ⟨Uinv, ha, hb⟩⟩)
  · exact (hmin0 (⟨0, hM⟩, 1) h1_in).trans (by linarith)

/-! ## Section 2: Symmetric-21 Encoding, Matrix Action, & Universal Cone Theorems (A, B, C) -/

def vdot {N : Nat} (a b : Fin N → ℝ) : ℝ := ∑ i : Fin N, a i * b i

theorem vdot_comm {N : Nat} (a b : Fin N → ℝ) : vdot a b = vdot b a :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem vdot_smul_left {N : Nat} (c : ℝ) (a b : Fin N → ℝ) : vdot (c • a) b = c * vdot a b := by
  unfold vdot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

theorem vdot_smul_right {N : Nat} (c : ℝ) (a b : Fin N → ℝ) : vdot a (c • b) = c * vdot a b := by
  rw [vdot_comm, vdot_smul_left, vdot_comm]

theorem vdot_add_left {N : Nat} (a1 a2 b : Fin N → ℝ) : vdot (a1 + a2) b = vdot a1 b + vdot a2 b := by
  unfold vdot; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by simp [add_mul]

theorem vdot_sub_left {N : Nat} (a1 a2 b : Fin N → ℝ) : vdot (a1 - a2) b = vdot a1 b - vdot a2 b := by
  unfold vdot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by simp [sub_mul]

def InCone {N K : Nat} (R : Fin K → (Fin N → ℝ)) (x : Fin N → ℝ) : Prop :=
  ∃ c : Fin K → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ j, x j = ∑ i : Fin K, c i * R i j

def symPairs21 : Fin 21 → Fin 6 × Fin 6 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
            (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                    (2, 2), (2, 3), (2, 4), (2, 5),
                            (3, 3), (3, 4), (3, 5),
                                    (4, 4), (4, 5),
                                            (5, 5)]

def sym6ToVec21 (F : Matrix (Fin 6) (Fin 6) ℝ) : Fin 21 → ℝ :=
  fun p => F (symPairs21 p).1 (symPairs21 p).2

def vec21ToSym6 (x : Fin 21 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![x 0,  x 1,  x 2,  x 3,  x 4,  x 5],
    ![x 1,  x 6,  x 7,  x 8,  x 9,  x 10],
    ![x 2,  x 7,  x 11, x 12, x 13, x 14],
    ![x 3,  x 8,  x 12, x 15, x 16, x 17],
    ![x 4,  x 9,  x 13, x 16, x 18, x 19],
    ![x 5,  x 10, x 14, x 17, x 19, x 20]
  ]

theorem vec21ToSym6_transpose (x : Fin 21 → ℝ) : (vec21ToSym6 x)ᵀ = vec21ToSym6 x := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sym6ToVec21_vec21ToSym6 (x : Fin 21 → ℝ) : sym6ToVec21 (vec21ToSym6 x) = x := by
  funext p; fin_cases p <;> rfl

theorem vec21ToSym6_sym6ToVec21 {F : Matrix (Fin 6) (Fin 6) ℝ} (hF : Fᵀ = F) :
    vec21ToSym6 (sym6ToVec21 F) = F := by
  have hFs : ∀ a b : Fin 6, F b a = F a b := fun a b => by
    have := congrFun (congrFun hF a) b; simpa [Matrix.transpose_apply] using this
  ext i j; fin_cases i <;> fin_cases j <;> simp only [vec21ToSym6, sym6ToVec21, symPairs21,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    first | rfl | exact hFs _ _

theorem vec21ToSym6_add (x y : Fin 21 → ℝ) :
    vec21ToSym6 (x + y) = vec21ToSym6 x + vec21ToSym6 y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem vec21ToSym6_sub (x y : Fin 21 → ℝ) :
    vec21ToSym6 (x - y) = vec21ToSym6 x - vec21ToSym6 y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem vec21ToSym6_smul (c : ℝ) (x : Fin 21 → ℝ) :
    vec21ToSym6 (c • x) = c • vec21ToSym6 x := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def matAction21 (U : Matrix (Fin 6) (Fin 6) ℤ) (x : Fin 21 → ℝ) : Fin 21 → ℝ :=
  sym6ToVec21 ((matZ2R U)ᵀ * vec21ToSym6 x * matZ2R U)

theorem matAction21_one (x : Fin 21 → ℝ) : matAction21 1 x = x := by
  simp only [matAction21, matZ2R_one, Matrix.transpose_one, one_mul, mul_one, sym6ToVec21_vec21ToSym6]

theorem matAction21_mul (U1 U2 : Matrix (Fin 6) (Fin 6) ℤ) (x : Fin 21 → ℝ) :
    matAction21 (U1 * U2) x = matAction21 U2 (matAction21 U1 x) := by
  have hsym : ((matZ2R U1)ᵀ * vec21ToSym6 x * matZ2R U1)ᵀ = (matZ2R U1)ᵀ * vec21ToSym6 x * matZ2R U1 := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, vec21ToSym6_transpose, Matrix.mul_assoc]
  unfold matAction21
  rw [vec21ToSym6_sym6ToVec21 hsym, matZ2R_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem matAction21_add (U : Matrix (Fin 6) (Fin 6) ℤ) (x y : Fin 21 → ℝ) :
    matAction21 U (x + y) = matAction21 U x + matAction21 U y := by
  funext p; unfold matAction21 sym6ToVec21
  rw [vec21ToSym6_add, Matrix.mul_add, Matrix.add_mul]; rfl

theorem matAction21_sub (U : Matrix (Fin 6) (Fin 6) ℤ) (x y : Fin 21 → ℝ) :
    matAction21 U (x - y) = matAction21 U x - matAction21 U y := by
  funext p; unfold matAction21 sym6ToVec21
  rw [vec21ToSym6_sub, Matrix.mul_sub, Matrix.sub_mul]; rfl

theorem matAction21_smul (U : Matrix (Fin 6) (Fin 6) ℤ) (c : ℝ) (x : Fin 21 → ℝ) :
    matAction21 U (c • x) = c • matAction21 U x := by
  funext p; unfold matAction21 sym6ToVec21
  rw [vec21ToSym6_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

def yToVec21 (Y : Matrix (Fin 6) (Fin 6) ℝ) : Fin 21 → ℝ :=
  fun p =>
    let ij := symPairs21 p
    (if ij.1 = ij.2 then (1 : ℝ) else 2) * Y ij.1 ij.2

def ray21Z (v : Fin 6 → ℤ) : Fin 21 → ℤ :=
  fun p =>
    let ij := symPairs21 p
    (if ij.1 = ij.2 then (1 : ℤ) else 2) * (v ij.1 * v ij.2)

theorem ray21Z_neg (v : Fin 6 → ℤ) : ray21Z (-v) = ray21Z v := by
  funext p; simp [ray21Z]

def vecZ2R {N : Nat} (v : Fin N → ℤ) : Fin N → ℝ := fun i => (v i : ℝ)

def vecOfL (xs : List Int) : Fin 21 → ℝ := fun i => (xs.getD i.val 0 : ℝ)

def listToSym6Z (w : List Int) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![w.getD 0 0,  w.getD 1 0,  w.getD 2 0,  w.getD 3 0,  w.getD 4 0,  w.getD 5 0],
    ![w.getD 1 0,  w.getD 6 0,  w.getD 7 0,  w.getD 8 0,  w.getD 9 0,  w.getD 10 0],
    ![w.getD 2 0,  w.getD 7 0,  w.getD 11 0, w.getD 12 0, w.getD 13 0, w.getD 14 0],
    ![w.getD 3 0,  w.getD 8 0,  w.getD 12 0, w.getD 15 0, w.getD 16 0, w.getD 17 0],
    ![w.getD 4 0,  w.getD 9 0,  w.getD 13 0, w.getD 16 0, w.getD 18 0, w.getD 19 0],
    ![w.getD 5 0,  w.getD 10 0, w.getD 14 0, w.getD 17 0, w.getD 19 0, w.getD 20 0]
  ]

theorem listToSym6Z_transpose (w : List Int) : (listToSym6Z w)ᵀ = listToSym6Z w := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem vec21ToSym6_vecOfL (w : List Int) : vec21ToSym6 (vecOfL w) = matZ2R (listToSym6Z w) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sym6ToVec21_listToSym6Z (w : List Int) :
    sym6ToVec21 (matZ2R (listToSym6Z w)) = vecOfL w := by
  funext p; fin_cases p <;> rfl

theorem vdot_sym6_y {F Y : Matrix (Fin 6) (Fin 6) ℝ} (hF : Fᵀ = F) (hY : Yᵀ = Y) :
    vdot (sym6ToVec21 F) (yToVec21 Y) = ∑ i : Fin 6, ∑ j : Fin 6, F i j * Y i j := by
  have hFs : ∀ a b : Fin 6, F b a = F a b := fun a b => by
    have := congrFun (congrFun hF a) b; simpa [Matrix.transpose_apply] using this
  have hYs : ∀ a b : Fin 6, Y b a = Y a b := fun a b => by
    have := congrFun (congrFun hY a) b; simpa [Matrix.transpose_apply] using this
  unfold vdot sym6ToVec21 yToVec21
  conv_rhs => simp only [Fin.sum_univ_six, hFs, hYs]
  conv_lhs =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, symPairs21, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, hFs, hYs]
  ring

theorem vdot_sym6_ray {F : Matrix (Fin 6) (Fin 6) ℝ} (hF : Fᵀ = F) (v : Fin 6 → ℤ) :
    vdot (sym6ToVec21 F) (vecZ2R (ray21Z v)) = quadVal F (fun i => (v i : ℝ)) := by
  have hFs : ∀ a b : Fin 6, F b a = F a b := fun a b => by
    have := congrFun (congrFun hF a) b; simpa [Matrix.transpose_apply] using this
  unfold vdot sym6ToVec21 vecZ2R ray21Z quadVal
  conv_rhs => simp only [Fin.sum_univ_six, hFs]
  conv_lhs =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, symPairs21, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.isValue, Fin.reduceEq, ↓reduceIte, Int.cast_mul, Int.cast_one,
      Int.cast_ofNat, one_mul, hFs]
  ring

theorem vdot_matAction21_ray' (U : Matrix (Fin 6) (Fin 6) ℤ) (x : Fin 21 → ℝ) (v : Fin 6 → ℤ) :
    vdot (matAction21 U x) (vecZ2R (ray21Z v)) = vdot x (vecZ2R (ray21Z (U.mulVec v))) := by
  have hsym1 : ((matZ2R U)ᵀ * vec21ToSym6 x * matZ2R U)ᵀ = (matZ2R U)ᵀ * vec21ToSym6 x * matZ2R U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, vec21ToSym6_transpose, Matrix.mul_assoc]
  have hmv : (matZ2R U).mulVec (fun i => (v i : ℝ)) = fun i => ((U.mulVec v i : ℤ) : ℝ) := by
    funext i; simp [Matrix.mulVec, dotProduct, matZ2R]
  unfold matAction21
  rw [vdot_sym6_ray hsym1, quadVal_conj, hmv, ← vdot_sym6_ray (vec21ToSym6_transpose x), sym6ToVec21_vec21ToSym6]

/-- Theorem A: Finite-dimensional pointed Farkas lemma (`cone(R)` is closed). -/
theorem cone_mem_of_dual_nonneg {N K : Nat} (R : Fin K → (Fin N → ℝ))
    (p : Fin N → ℝ) (hp : ∀ i, vdot p (R i) = 1)
    {y : Fin N → ℝ} (hy_pos : 0 < vdot p y)
    (hdual : ∀ f : Fin N → ℝ, (∀ i, 0 ≤ vdot f (R i)) → 0 ≤ vdot f y) :
    InCone R y := by
  classical
  let S : Finset (Fin N → ℝ) := Finset.univ.image R
  let y1 : Fin N → ℝ := (vdot p y)⁻¹ • y
  have hy1_mem : y1 ∈ convexHull ℝ (S : Set (Fin N → ℝ)) := by
    by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (S : Set (Fin N → ℝ))) :=
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
    have hconv : Convex ℝ (convexHull ℝ (S : Set (Fin N → ℝ))) := convex_convexHull ℝ _
    obtain ⟨f, s, hfs_le, hfs_gt⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    let fv : Fin N → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin N → ℝ, f x = vdot fv x := by
      intro x
      have hx : x = ∑ k : Fin N, x k • Pi.single k (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      unfold vdot fv
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; ring
    let g : Fin N → ℝ := fun k => s * p k - fv k
    have hg_R : ∀ i, 0 ≤ vdot g (R i) := by
      intro i
      have hdot : vdot g (R i) = s * vdot p (R i) - vdot fv (R i) := by
        unfold vdot g; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hdot, hp i, mul_one, ← hf_eq (R i)]
      have hlt : f (R i) < s := hfs_le (R i) (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem R (Finset.mem_univ i))))
      linarith
    have hg_y := hdual g hg_R
    have hgy1 : vdot g y1 = (vdot p y)⁻¹ * vdot g y := by
      dsimp only [y1]; unfold vdot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hgy1_neg : vdot g y1 < 0 := by
      have hdot : vdot g y1 = s * vdot p y1 - vdot fv y1 := by
        unfold vdot g; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have hpy1 : vdot p y1 = 1 := by
        have : vdot p y1 = (vdot p y)⁻¹ * vdot p y := by
          dsimp only [y1]; unfold vdot; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [this, inv_mul_cancel₀ hy_pos.ne']
      rw [hdot, hpy1, mul_one, ← hf_eq y1]; linarith
    have hgy1_nn : 0 ≤ vdot g y1 := by rw [hgy1]; exact mul_nonneg (inv_nonneg.mpr hy_pos.le) hg_y
    linarith
  rw [Finset.convexHull_eq] at hy1_mem
  obtain ⟨w, hw_nn, hw_sum1, hw_eq⟩ := hy1_mem
  refine ⟨fun i => vdot p y * (w (R i) / ((Finset.univ.filter (fun j => R j = R i)).card : ℝ)),
    fun i => mul_nonneg hy_pos.le (div_nonneg (hw_nn (R i) (Finset.mem_image_of_mem R (Finset.mem_univ i))) (Nat.cast_nonneg _)),
    fun k => ?_⟩
  have hy_from_y1 : y k = vdot p y * y1 k := by
    dsimp only [y1]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
  have hcm : S.centerMass w id = ∑ v ∈ S, w v • v := Finset.centerMass_eq_of_sum_1 S id hw_sum1
  rw [hy_from_y1, ← hw_eq, hcm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := R) (t := S) (fun i _ => Finset.mem_image_of_mem R (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hfib_ne : (Finset.univ.filter (fun i : Fin K => R i = v)).Nonempty := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hcard_pos : ((Finset.univ.filter (fun i : Fin K => R i = v)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hfib_ne).ne'
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin K => R i = v),
      vdot p y * (w (R i) / ((Finset.univ.filter (fun j => R j = R i)).card : ℝ)) * R i k =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin K => R i = v),
        vdot p y * (w v / ((Finset.univ.filter (fun j => R j = v)).card : ℝ)) * v k :=
    Finset.sum_congr rfl fun i hi => by
      have hri : R i = v := (Finset.mem_filter.mp hi).2
      simp only [hri]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos]

/-- Theorem B: Local-to-Global Polytope Completeness! -/
theorem local_to_global_polytope {N K : Nat}
    (u : Fin N → ℝ) (A : Fin K → (Fin N → ℝ))
    (E : Finset (Fin N → ℝ)) (hE_ne : E.Nonempty)
    (hE_in : ∀ e ∈ E, vdot u e = 1 ∧ ∀ i, 0 ≤ vdot (A i) e)
    (hlocal : ∀ e ∈ E, ∀ d : Fin N → ℝ,
      vdot u d = 0 → (∀ i, vdot (A i) e = 0 → 0 ≤ vdot (A i) d) →
      ∃ c : (Fin N → ℝ) → ℝ, (∀ e' ∈ E, 0 ≤ c e') ∧ ∀ k, d k = ∑ e' ∈ E, c e' * (e' k - e k))
    {x : Fin N → ℝ} (hx_u : vdot u x = 1) (hx_A : ∀ i, 0 ≤ vdot (A i) x) :
    x ∈ convexHull ℝ (E : Set (Fin N → ℝ)) := by
  by_contra hx_not
  have hcomp : IsCompact (convexHull ℝ (E : Set (Fin N → ℝ))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) E.finite_toSet
  have hconv : Convex ℝ (convexHull ℝ (E : Set (Fin N → ℝ))) := convex_convexHull ℝ _
  obtain ⟨f, s, hfs_le, hfs_gt⟩ :=
    geometric_hahn_banach_closed_point hconv hcomp.isClosed hx_not
  obtain ⟨e0, he0_mem, he0_max⟩ := E.exists_max_image f hE_ne
  let d : Fin N → ℝ := fun k => x k - e0 k
  have hdu : vdot u d = 0 := by
    have : vdot u d = vdot u x - vdot u e0 := by
      unfold vdot d; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hx_u, (hE_in e0 he0_mem).1, sub_self]
  have hdA : ∀ i, vdot (A i) e0 = 0 → 0 ≤ vdot (A i) d := by
    intro i hi0
    have : vdot (A i) d = vdot (A i) x - vdot (A i) e0 := by
      unfold vdot d; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hi0, sub_zero]; exact hx_A i
  obtain ⟨c, hc_nn, hd_eq⟩ := hlocal e0 he0_mem d hdu hdA
  have hd_fun : d = ∑ e' ∈ E, c e' • (e' - e0) := by
    funext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; exact hd_eq k
  have hfx_le : f x - f e0 ≤ 0 := by
    have hfd : f d = f x - f e0 := by
      have : d = x - e0 := rfl
      rw [this, map_sub]
    rw [← hfd, hd_fun, map_sum]
    refine Finset.sum_nonpos fun e' he' => ?_
    rw [map_smul, smul_eq_mul, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (hc_nn e' he') (sub_nonpos.mpr (he0_max e' he'))
  have hfe0_lt : f e0 < s := hfs_le e0 (subset_convexHull ℝ _ he0_mem)
  linarith

/-- Theorem C: Exact Double Description Method (DDM) step! -/
theorem ddm_step_subset {N m m' : Nat}
    (E : Fin m → (Fin N → ℝ)) (E' : Fin m' → (Fin N → ℝ)) (h : Fin N → ℝ)
    (hkeep : ∀ i : Fin m, 0 ≤ vdot h (E i) → InCone E' (E i))
    (hpair : ∀ i j : Fin m, 0 < vdot h (E i) → vdot h (E j) < 0 →
      InCone E' (fun k => (-vdot h (E j)) * E i k + vdot h (E i) * E j k))
    {d : Fin N → ℝ} (hd : InCone E d) (hh : 0 ≤ vdot h d) :
    InCone E' d := by
  classical
  obtain ⟨c, hc_nn, hd_eq⟩ := hd
  let Spos : Finset (Fin m) := Finset.univ.filter (fun i => 0 < vdot h (E i))
  let Szero : Finset (Fin m) := Finset.univ.filter (fun i => vdot h (E i) = 0)
  let Sneg : Finset (Fin m) := Finset.univ.filter (fun i => vdot h (E i) < 0)
  have hdisj1 : Disjoint Spos Szero := Finset.disjoint_left.mpr fun i h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; linarith
  have hdisj2 : Disjoint (Spos ∪ Szero) Sneg := Finset.disjoint_left.mpr fun i h1 h2 => by
    have b := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (Finset.mem_filter.mp h1).2; linarith
    · have a := (Finset.mem_filter.mp h1).2; linarith
  have huniv : Spos ∪ Szero ∪ Sneg = Finset.univ := by
    ext i; simp only [Spos, Szero, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (vdot h (E i)) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inr heq)
    · exact Or.inl (Or.inl hgt)
  let P : ℝ := ∑ i ∈ Spos, c i * vdot h (E i)
  let Q : ℝ := ∑ j ∈ Sneg, c j * (-vdot h (E j))
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hc_nn i) (Finset.mem_filter.mp hi).2.le
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun j hj =>
    mul_nonneg (hc_nn j) (by linarith [(Finset.mem_filter.mp hj).2])
  have hPQ : Q ≤ P := by
    have hdot : vdot h d = ∑ i : Fin m, c i * vdot h (E i) := by
      unfold vdot
      simp_rw [hd_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hpart : ∑ i : Fin m, c i * vdot h (E i) = P - Q := by
      rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hz0 : ∑ i ∈ Szero, c i * vdot h (E i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero]
      rw [hz0, add_zero]
      dsimp only [P, Q]; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hcomb : ∀ {ι : Type} (T : Finset ι) (w : ι → ℝ) (v : ι → Fin N → ℝ),
      (∀ t ∈ T, 0 ≤ w t) → (∀ t ∈ T, InCone E' (v t)) →
      InCone E' (fun k => ∑ t ∈ T, w t * v t k) := by
    intro ι T w v hw hv
    choose coeff hcnn hceq using hv
    refine ⟨fun a => ∑ t ∈ T, if ht : t ∈ T then w t * coeff t ht a else 0,
      fun a => Finset.sum_nonneg fun t _ => by
        by_cases ht : t ∈ T
        · simp only [ht, ↓reduceDIte]; exact mul_nonneg (hw t ht) (hcnn t ht a)
        · simp only [ht, ↓reduceDIte, le_rfl],
      fun k => ?_⟩
    dsimp only
    have h1 : ∑ t ∈ T, w t * v t k = ∑ t ∈ T, (if ht : t ∈ T then w t * (∑ a : Fin m', coeff t ht a * E' a k) else 0) :=
      Finset.sum_congr rfl fun t ht => by simp only [ht, ↓reduceDIte, hceq t ht k]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [ht, ↓reduceDIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hpart_vec : ∀ k, d k = (∑ i ∈ Spos, c i * E i k) + (∑ i ∈ Szero, c i * E i k) + (∑ j ∈ Sneg, c j * E j k) := by
    intro k; rw [hd_eq k, ← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hadd : ∀ {x y : Fin N → ℝ}, InCone E' x → InCone E' y → InCone E' (fun k => x k + y k) := by
    intro x y ⟨cx, hx1, hx2⟩ ⟨cy, hy1, hy2⟩
    refine ⟨fun a => cx a + cy a, fun a => add_nonneg (hx1 a) (hy1 a), fun k => ?_⟩
    dsimp only; rw [hx2 k, hy2 k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  by_cases hQ0 : Q = 0
  · have hcj0 : ∀ j ∈ Sneg, c j = 0 := by
      intro j hj
      have hterm0 : c j * (-vdot h (E j)) = 0 := by
        have hle : c j * (-vdot h (E j)) ≤ Q :=
          Finset.single_le_sum (f := fun x => c x * (-vdot h (E x)))
            (fun x hx => mul_nonneg (hc_nn x) (by linarith [(Finset.mem_filter.mp hx).2])) hj
        have hge : 0 ≤ c j * (-vdot h (E j)) := mul_nonneg (hc_nn j) (by linarith [(Finset.mem_filter.mp hj).2])
        linarith
      have hpos : 0 < -vdot h (E j) := by linarith [(Finset.mem_filter.mp hj).2]
      exact (mul_eq_zero.mp hterm0).resolve_right hpos.ne'
    have hneg0 : ∀ k, ∑ j ∈ Sneg, c j * E j k = 0 := fun k => Finset.sum_eq_zero fun j hj => by rw [hcj0 j hj, zero_mul]
    have hdeq' : d = fun k => (∑ i ∈ Spos, c i * E i k) + (∑ i ∈ Szero, c i * E i k) := by
      funext k; rw [hpart_vec k, hneg0 k, add_zero]
    rw [hdeq']
    exact hadd
      (hcomb Spos c E (fun i _ => hc_nn i) (fun i hi => hkeep i (Finset.mem_filter.mp hi).2.le))
      (hcomb Szero c E (fun i _ => hc_nn i) (fun i hi => hkeep i (Finset.mem_filter.mp hi).2.ge))
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
    have hPpos : 0 < P := lt_of_lt_of_le hQpos hPQ
    have h1m : 0 ≤ 1 - Q / P := by rw [sub_nonneg, div_le_one hPpos]; exact hPQ
    have hdeq' : d = fun k =>
        ((∑ i ∈ Spos, ((1 - Q / P) * c i) * E i k) + (∑ i ∈ Szero, c i * E i k)) +
        (∑ p ∈ Spos ×ˢ Sneg, (c p.1 * c p.2 / P) * ((-vdot h (E p.2)) * E p.1 k + vdot h (E p.1) * E p.2 k)) := by
      funext k; rw [hpart_vec k]
      have hprod : ∑ p ∈ Spos ×ˢ Sneg, (c p.1 * c p.2 / P) * ((-vdot h (E p.2)) * E p.1 k + vdot h (E p.1) * E p.2 k) =
          (Q / P) * (∑ i ∈ Spos, c i * E i k) + (∑ j ∈ Sneg, c j * E j k) := by
        rw [Finset.sum_product]
        have hrew : ∀ i ∈ Spos,
            ∑ j ∈ Sneg, (c i * c j / P) * ((-vdot h (E j)) * E i k + vdot h (E i) * E j k) =
            (Q / P) * (c i * E i k) + (c i * vdot h (E i) / P) * (∑ j ∈ Sneg, c j * E j k) := by
          intro i _
          have hsplit : ∀ j ∈ Sneg,
              (c i * c j / P) * ((-vdot h (E j)) * E i k + vdot h (E i) * E j k) =
              (c j * (-vdot h (E j))) * (c i * E i k / P) + (c i * vdot h (E i) / P) * (c j * E j k) := fun j _ => by ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [Q]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have hPdiv : ∑ i ∈ Spos, c i * vdot h (E i) / P = 1 := by
          rw [← Finset.sum_div]; exact div_self hPpos.ne'
        rw [hPdiv, one_mul]
      rw [hprod]
      have hpos_sum : ∑ i ∈ Spos, ((1 - Q / P) * c i) * E i k = (1 - Q / P) * ∑ i ∈ Spos, c i * E i k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpos_sum]; ring
    rw [hdeq']
    refine hadd (hadd ?_ ?_) ?_
    · exact hcomb Spos (fun i => (1 - Q / P) * c i) E
        (fun i _ => mul_nonneg h1m (hc_nn i))
        (fun i hi => hkeep i (Finset.mem_filter.mp hi).2.le)
    · exact hcomb Szero c E (fun i _ => hc_nn i) (fun i hi => hkeep i (Finset.mem_filter.mp hi).2.ge)
    · exact hcomb (Spos ×ˢ Sneg) (fun p => c p.1 * c p.2 / P)
        (fun p k => (-vdot h (E p.2)) * E p.1 k + vdot h (E p.1) * E p.2 k)
        (fun p _ => div_nonneg (mul_nonneg (hc_nn p.1) (hc_nn p.2)) hPpos.le)
        (fun p hp => by
          have ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact hpair p.1 p.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

/-! ## Section 3: Fast `O(log n)` Binary-Trie `RTree` & Pure-`ℤ` Computable DDM Checker -/

inductive RTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : RTree α)

def RTree.get {α : Type} (d : α) : RTree α → Nat → α
  | .empty, _ => d
  | .leaf v, _ => v
  | .node l r, n => if n % 2 = 0 then l.get d (n / 2) else r.get d (n / 2)

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

private theorem splitEvenOdd_getD {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat),
      (splitEvenOdd xs).1.getD k d = xs.getD (2 * k) d ∧
      (splitEvenOdd xs).2.getD k d = xs.getD (2 * k + 1) d
  | [], _ => ⟨rfl, rfl⟩
  | [a], 0 => ⟨rfl, rfl⟩
  | [a], _ + 1 => ⟨rfl, rfl⟩
  | a :: b :: rest, 0 => ⟨rfl, rfl⟩
  | a :: b :: rest, k + 1 => by
    have ih := splitEvenOdd_getD d rest k
    simpa [splitEvenOdd, List.getD, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] using ih

def RTree.ofListAux {α : Type} : Nat → List α → RTree α
  | _, [] => .empty
  | 0, a :: _ => .leaf a
  | _ + 1, [a] => .leaf a
  | fuel + 1, a :: b :: rest =>
    let p := splitEvenOdd (a :: b :: rest)
    .node (ofListAux fuel p.1) (ofListAux fuel p.2)

private theorem splitEvenOdd_len_eq {α : Type} :
    ∀ (xs : List α), (splitEvenOdd xs).1.length = (xs.length + 1) / 2 ∧ (splitEvenOdd xs).2.length = xs.length / 2
  | [] => by simp [splitEvenOdd]
  | [_] => by simp [splitEvenOdd]
  | _ :: _ :: rest => by
    have ih := splitEvenOdd_len_eq rest
    simp only [splitEvenOdd, List.length_cons]; omega

theorem RTree.ofListAux_get {α : Type} (d : α) :
    ∀ (fuel : Nat) (xs : List α) (n : Nat), xs.length ≤ 2 ^ fuel → n < xs.length →
      (RTree.ofListAux fuel xs).get d n = xs.getD n d
  | _, [], n, _, hn => by simp at hn
  | 0, a :: rest, n, hlen, hn => by
    have hn0 : n = 0 := by simp only [List.length_cons, Nat.pow_zero] at hlen hn; omega
    subst hn0; rfl
  | fuel + 1, [a], n, _, hn => by
    have hn0 : n = 0 := by simp only [List.length_singleton] at hn; omega
    subst hn0; rfl
  | fuel + 1, a :: b :: rest, n, hlen, hn => by
    simp only [RTree.ofListAux, RTree.get]
    have hsp := splitEvenOdd_len_eq (a :: b :: rest)
    have hgd := splitEvenOdd_getD d (a :: b :: rest) (n / 2)
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    split_ifs with hev
    · rw [RTree.ofListAux_get d fuel _ (n / 2) (by omega) (by omega), hgd.1, show 2 * (n / 2) = n by omega]
    · rw [RTree.ofListAux_get d fuel _ (n / 2) (by omega) (by omega), hgd.2, show 2 * (n / 2) + 1 = n by omega]

def RTree.ofList {α : Type} (xs : List α) : RTree α := RTree.ofListAux 10 xs

theorem RTree.ofList_get {α : Type} (d : α) (xs : List α) (hxs : xs.length ≤ 1024) {n : Nat} (hn : n < xs.length) :
    (RTree.ofList xs).get d n = xs.getD n d :=
  RTree.ofListAux_get d 10 xs n (by omega) hn

/-! ### Pure-`ℤ` Length-21 Vector Arithmetic & DDM Soundness -/

def dot21Go : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => dot21Go xs ys (acc + x * y)
  | _, _, acc => acc

def dot21L (a b : List Int) : Int := dot21Go a b 0

private theorem dot21Go_eq_sum : ∀ (n : Nat) (a b : List Int) (acc : Int),
    a.length = n → b.length = n →
    (dot21Go a b acc : ℝ) = (acc : ℝ) + ∑ i : Fin n, (a.getD i.val 0 : ℝ) * (b.getD i.val 0 : ℝ)
  | 0, [], [], acc, _, _ => by simp [dot21Go]
  | n + 1, x :: xs, y :: ys, acc, ha, hb => by
    have ih := dot21Go_eq_sum n xs ys (acc + x * y) (by simpa using ha) (by simpa using hb)
    simp only [dot21Go]
    rw [ih, Fin.sum_univ_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, Int.cast_add, Int.cast_mul]
    ring

theorem dot21L_eq_vdot {a b : List Int} (ha : a.length = 21) (hb : b.length = 21) :
    (dot21L a b : ℝ) = vdot (vecOfL a) (vecOfL b) := by
  have h := dot21Go_eq_sum 21 a b 0 ha hb
  simpa [dot21L, vdot, vecOfL] using h

def scale21L (s : Int) (a : List Int) : List Int := a.map (fun x => s * x)

def linComb21L (s1 : Int) (a : List Int) (s2 : Int) (b : List Int) : List Int :=
  List.zipWith (fun x y => s1 * x + s2 * y) a b

def zero21L : List Int := List.replicate 21 0

def sumTerms21 (tree : RTree (List Int)) : List (Nat × Nat) → List Int
  | [] => zero21L
  | (idx, c) :: rest =>
    let v := tree.get zero21L idx
    let acc := sumTerms21 tree rest
    linComb21L (c : Int) v 1 acc

private theorem zero21L_len : zero21L.length = 21 := by decide

private theorem zero21L_getD (k : Nat) : zero21L.getD k 0 = 0 := by
  unfold zero21L
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem linComb21L_len {s1 s2 : Int} {a b : List Int} (ha : a.length = 21) (hb : b.length = 21) :
    (linComb21L s1 a s2 b).length = 21 := by
  simp [linComb21L, ha, hb]

private theorem linComb21L_getD {s1 s2 : Int} {a b : List Int} (ha : a.length = 21) (hb : b.length = 21)
    {k : Nat} (hk : k < 21) :
    (linComb21L s1 a s2 b).getD k 0 = s1 * a.getD k 0 + s2 * b.getD k 0 := by
  have hlt : k < (List.zipWith (fun x y => s1 * x + s2 * y) a b).length := by simp [ha, hb, hk]
  simp only [linComb21L, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_zipWith,
    List.getElem?_eq_getElem (by omega : k < a.length), List.getElem?_eq_getElem (by omega : k < b.length)]

private theorem scale21L_getD {s : Int} {a : List Int} (ha : a.length = 21) {k : Nat} (hk : k < 21) :
    (scale21L s a).getD k 0 = s * a.getD k 0 := by
  have hlt : k < (a.map (fun x => s * x)).length := by simp [ha, hk]
  simp only [scale21L, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map,
    List.getElem?_eq_getElem (by omega : k < a.length)]

private theorem sumTerms21_spec (E : List (List Int)) (hE_len : E.length ≤ 1024)
    (hE21 : ∀ v ∈ E, v.length = 21) (terms : List (Nat × Nat))
    (ht_ok : terms.all (fun p => Nat.blt p.1 E.length && Nat.blt 0 p.2) = true) :
    (sumTerms21 (RTree.ofList E) terms).length = 21 ∧
    InCone (fun i : Fin E.length => vecOfL (E.getD i.val zero21L)) (vecOfL (sumTerms21 (RTree.ofList E) terms)) := by
  induction terms with
  | nil =>
    refine ⟨zero21L_len, ⟨fun _ => 0, fun _ => le_rfl, fun k => ?_⟩⟩
    simp only [sumTerms21, vecOfL, zero21L_getD, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht_ok
    obtain ⟨⟨hlt_b, hpos_b⟩, hps_ok⟩ := ht_ok
    have hlt : p.1 < E.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlt_b)
    obtain ⟨hlen_ps, ⟨c, hc_nn, hc_eq⟩⟩ := ih hps_ok
    have hv_eq : (RTree.ofList E).get zero21L p.1 = E.getD p.1 zero21L := RTree.ofList_get zero21L E hE_len hlt
    have hv_mem : E.getD p.1 zero21L ∈ E := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have hv21 : (E.getD p.1 zero21L).length = 21 := hE21 _ hv_mem
    refine ⟨by simp only [sumTerms21, hv_eq]; exact linComb21L_len hv21 hlen_ps, ?_⟩
    let idxFin : Fin E.length := ⟨p.1, hlt⟩
    refine ⟨fun i => c i + (if i = idxFin then (p.2 : ℝ) else 0),
      fun i => add_nonneg (hc_nn i) (by split_ifs <;> positivity), fun k => ?_⟩
    simp only [sumTerms21, hv_eq, vecOfL]
    rw [linComb21L_getD hv21 hlen_ps k.isLt]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, one_mul]
    have hacc := hc_eq k
    simp only [vecOfL] at hacc
    rw [hacc]
    have hsum : ∑ i : Fin E.length, (c i + if i = idxFin then (p.2 : ℝ) else 0) * ((E.getD i.val zero21L).getD k.val 0 : ℝ) =
        (∑ i : Fin E.length, c i * ((E.getD i.val zero21L).getD k.val 0 : ℝ)) +
        (p.2 : ℝ) * ((E.getD p.1 zero21L).getD k.val 0 : ℝ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idxFin]
      · simp [idxFin]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ idxFin) h
    rw [hsum]; ring

/-- One step of a pure-`ℤ` DDM certificate. -/
structure DDMStepData where
  h_idx        : Nat
  E_next       : List (List Int)
  keep_map     : List (Nat × Nat)
  pair_decomps : List (Nat × Nat × Nat × List (Nat × Nat))

def intEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem intEq_sound {a b : Int} (h : intEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [intEq] at h ⊢ <;> exact h

def eqListInt : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && eqListInt xs ys
  | _, _ => false

theorem eqListInt_sound : ∀ {a b : List Int}, eqListInt a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqListInt, Bool.and_eq_true] at h
    rw [intEq_sound h.1, eqListInt_sound h.2]
  | [], _ :: _, h => by simp [eqListInt] at h
  | _ :: _, [], h => by simp [eqListInt] at h

def filterNeg (h : List Int) : Nat → List (List Int) → List (Nat × List Int × Int)
  | _, [] => []
  | oj, v2 :: vs =>
    let d2 := dot21L h v2
    if d2 < 0 then (oj, v2, -d2) :: filterNeg h (oj + 1) vs
    else filterNeg h (oj + 1) vs

private theorem filterNeg_mem (h : List Int) : ∀ (oj : Nat) (xs : List (List Int)) (k : Nat),
    k < xs.length → dot21L h (xs.getD k zero21L) < 0 →
    (oj + k, xs.getD k zero21L, -dot21L h (xs.getD k zero21L)) ∈ filterNeg h oj xs
  | _, [], k, hk, _ => by simp at hk
  | oj, v2 :: vs, 0, _, hlt => by
    simp only [List.getD_cons_zero, Nat.add_zero] at hlt ⊢
    unfold filterNeg; simp only [hlt, ↓reduceIte, List.mem_cons, true_or]
  | oj, v2 :: vs, k + 1, hk, hlt => by
    simp only [List.getD_cons_succ] at hlt ⊢
    have ih := filterNeg_mem h (oj + 1) vs k (by simpa using hk) hlt
    rw [show oj + 1 + k = oj + (k + 1) by omega] at ih
    unfold filterNeg; dsimp only
    split_ifs
    · exact List.mem_cons_of_mem _ ih
    · exact ih

private theorem filterNeg_len21 (h : List Int) : ∀ (oj : Nat) (xs : List (List Int)),
    (∀ v ∈ xs, v.length = 21) →
    ∀ p ∈ filterNeg h oj xs, p.2.1.length = 21
  | _, [], _, _, hp => by simp [filterNeg] at hp
  | oj, v2 :: vs, hxs, p, hp => by
    unfold filterNeg at hp; dsimp only at hp
    split_ifs at hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hxs v2 (List.mem_cons_self ..)
      · exact filterNeg_len21 h (oj + 1) vs (fun x hx => hxs x (List.mem_cons_of_mem v2 hx)) p hp'
    · exact filterNeg_len21 h (oj + 1) vs (fun x hx => hxs x (List.mem_cons_of_mem v2 hx)) p hp

def checkKeepList (E_cur : List (List Int)) (h : List Int) (tNext : RTree (List Int))
    (nNext : Nat) (kmap : List (Nat × Nat)) : Bool :=
  let rec go (idx : Nat) : List (List Int) → List (Nat × Nat) → Bool
    | [], [] => true
    | v :: vs, km =>
      if dot21L h v ≥ 0 then
        match km with
        | (oi, ni) :: km' => Nat.beq oi idx && Nat.blt ni nNext && eqListInt (tNext.get zero21L ni) v && go (idx + 1) vs km'
        | [] => false
      else
        go (idx + 1) vs km
    | [], _ :: _ => false
  go 0 E_cur kmap

/-- Direct index-tracking pair-decomposition verifier with precomputed negative rays & `eqListInt`! -/
def checkPairList (E_cur : List (List Int)) (h : List Int) (tNext : RTree (List Int))
    (nNext : Nat) (pdecomps : List (Nat × Nat × Nat × List (Nat × Nat))) : Bool :=
  let negs := filterNeg h 0 E_cur
  let rec goNeg (oi : Nat) (v1 : List Int) (d1 : Int) :
      List (Nat × List Int × Int) → List (Nat × Nat × Nat × List (Nat × Nat)) → Option (List (Nat × Nat × Nat × List (Nat × Nat)))
    | [], rem => some rem
    | (oj, v2, nd2) :: ns, (pi, pj, den, terms) :: rem1 =>
      let w := linComb21L nd2 v1 d1 v2
      if Nat.beq pi oi && Nat.beq pj oj && Nat.blt 0 den &&
         terms.all (fun p => Nat.blt p.1 nNext && Nat.blt 0 p.2) &&
         eqListInt (scale21L (den : Int) w) (sumTerms21 tNext terms) then
        goNeg oi v1 d1 ns rem1
      else none
    | _ :: _, [] => none
  let rec goPos (oi : Nat) : List (List Int) → List (Nat × Nat × Nat × List (Nat × Nat)) → Bool
    | [], [] => true
    | v1 :: ps, rem =>
      let d1 := dot21L h v1
      if 0 < d1 then
        match goNeg oi v1 d1 negs rem with
        | some rem' => goPos (oi + 1) ps rem'
        | none => false
      else
        goPos (oi + 1) ps rem
    | [], _ :: _ => false
  goPos 0 E_cur pdecomps

def checkDDMStep (rows : List (List Int)) (E_cur : List (List Int)) (st : DDMStepData) : Bool :=
  let h := rows.getD st.h_idx zero21L
  let nNext := st.E_next.length
  let tNext := RTree.ofList st.E_next
  Nat.blt st.h_idx rows.length &&
  Nat.ble nNext 1024 &&
  st.E_next.all (fun v => Nat.beq v.length 21) &&
  checkKeepList E_cur h tNext nNext st.keep_map &&
  checkPairList E_cur h tNext nNext st.pair_decomps

private theorem checkKeepList_sound (E_cur : List (List Int)) (h : List Int)
    (E_next : List (List Int)) (hN1024 : E_next.length ≤ 1024)
    (kmap : List (Nat × Nat))
    (hchk : checkKeepList E_cur h (RTree.ofList E_next) E_next.length kmap = true) :
    ∀ (i : Fin E_cur.length), 0 ≤ dot21L h (E_cur.getD i.val zero21L) →
      ∃ ni : Fin E_next.length, E_next.getD ni.val zero21L = E_cur.getD i.val zero21L := by
  have hrec : ∀ (idx : Nat) (xs : List (List Int)) (km : List (Nat × Nat)),
      checkKeepList.go h (RTree.ofList E_next) E_next.length idx xs km = true →
      ∀ (k : Nat) (hk : k < xs.length), 0 ≤ dot21L h (xs.getD k zero21L) →
        ∃ ni : Fin E_next.length, E_next.getD ni.val zero21L = xs.getD k zero21L := by
    intro idx xs
    induction xs generalizing idx with
    | nil => intro _ _ k hk; simp at hk
    | cons v vs ih =>
      intro km hgo k hk hnn
      unfold checkKeepList.go at hgo
      split_ifs at hgo with hv
      · cases km with
        | nil => simp at hgo
        | cons pair km' =>
          simp only [Bool.and_eq_true] at hgo
          obtain ⟨⟨⟨_, hni_b⟩, hveq_b⟩, hgo'⟩ := hgo
          have hveq := eqListInt_sound hveq_b
          have hni : pair.2 < E_next.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hni_b)
          cases k with
          | zero =>
            refine ⟨⟨pair.2, hni⟩, ?_⟩
            rw [← RTree.ofList_get zero21L E_next hN1024 hni, hveq]; rfl
          | succ k' => exact ih (idx + 1) km' hgo' k' (by simpa using hk) (by simpa using hnn)
      · cases k with
        | zero => simp at hnn; omega
        | succ k' => exact ih (idx + 1) km hgo k' (by simpa using hk) (by simpa using hnn)
  intro i hnn
  exact hrec 0 E_cur kmap hchk i.val i.isLt hnn

private theorem checkPairList_sound (E_cur : List (List Int)) (h : List Int)
    (E_next : List (List Int)) (hN1024 : E_next.length ≤ 1024)
    (hCur21 : ∀ v ∈ E_cur, v.length = 21) (hNext21 : ∀ v ∈ E_next, v.length = 21)
    (pdecomps : List (Nat × Nat × Nat × List (Nat × Nat)))
    (hchk : checkPairList E_cur h (RTree.ofList E_next) E_next.length pdecomps = true) :
    ∀ (i j : Fin E_cur.length),
      0 < dot21L h (E_cur.getD i.val zero21L) →
      dot21L h (E_cur.getD j.val zero21L) < 0 →
      InCone (fun r : Fin E_next.length => vecOfL (E_next.getD r.val zero21L))
        (fun k => (-(dot21L h (E_cur.getD j.val zero21L) : ℝ)) * vecOfL (E_cur.getD i.val zero21L) k +
          (dot21L h (E_cur.getD i.val zero21L) : ℝ) * vecOfL (E_cur.getD j.val zero21L) k) := by
  let tNext := RTree.ofList E_next
  let negs := filterNeg h 0 E_cur
  have hnegs21 : ∀ p ∈ negs, p.2.1.length = 21 := filterNeg_len21 h 0 E_cur hCur21
  have hneg_ok : ∀ (oi : Nat) (v1 : List Int) (hv1_21 : v1.length = 21) (d1 : Int)
      (ns : List (Nat × List Int × Int)) (rem rem' : List (Nat × Nat × Nat × List (Nat × Nat))),
      (∀ p ∈ ns, p.2.1.length = 21) →
      checkPairList.goNeg tNext E_next.length oi v1 d1 ns rem = some rem' →
      ∀ p ∈ ns,
        InCone (fun r : Fin E_next.length => vecOfL (E_next.getD r.val zero21L))
          (fun m => (p.2.2 : ℝ) * vecOfL v1 m + (d1 : ℝ) * vecOfL p.2.1 m) := by
    intro oi v1 hv1_21 d1 ns
    induction ns with
    | nil => intro _ _ _ _ p hp; simp at hp
    | cons entry ns ih =>
      rcases entry with ⟨oj, v2, nd2⟩
      intro rem rem' hns21 hgo p hp
      cases rem with
      | nil => simp [checkPairList.goNeg] at hgo
      | cons dec rem1 =>
        rcases dec with ⟨pi, pj, den, terms⟩
        unfold checkPairList.goNeg at hgo
        dsimp only at hgo
        split_ifs at hgo with hcond
        · simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨⟨⟨_, _⟩, hden_b⟩, hterms_ok⟩, hscale_b⟩ := hcond
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hscale_eq := eqListInt_sound hscale_b
            have hden_pos : (0 : ℝ) < (den : ℝ) := by
              exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hden_b))
            have hv2_21 : v2.length = 21 := hns21 (oj, v2, nd2) (List.mem_cons_self ..)
            obtain ⟨_, ⟨c, hc_nn, hc_eq⟩⟩ := sumTerms21_spec E_next hN1024 hNext21 terms hterms_ok
            refine ⟨fun r => c r / (den : ℝ), fun r => div_nonneg (hc_nn r) hden_pos.le, fun m => ?_⟩
            have hw21 : (linComb21L nd2 v1 d1 v2).length = 21 := linComb21L_len hv1_21 hv2_21
            have hm_eq := congrArg (fun l => l.getD m.val 0) hscale_eq
            rw [scale21L_getD hw21 m.isLt, linComb21L_getD hv1_21 hv2_21 m.isLt] at hm_eq
            have hm_r : (den : ℝ) * ((nd2 : ℝ) * vecOfL v1 m + (d1 : ℝ) * vecOfL v2 m) =
                vecOfL (sumTerms21 tNext terms) m := by
              have hcast := congrArg (Int.cast : Int → ℝ) hm_eq
              simpa only [vecOfL, Int.cast_mul, Int.cast_add, Int.cast_natCast] using hcast
            rw [hc_eq m] at hm_r
            have hsum_div : ∑ r : Fin E_next.length, c r / (den : ℝ) * vecOfL (E_next.getD r.val zero21L) m =
                (∑ r : Fin E_next.length, c r * vecOfL (E_next.getD r.val zero21L) m) / (den : ℝ) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hsum_div, ← hm_r, mul_div_cancel_left₀ _ hden_pos.ne']
          · exact ih rem1 rem' (fun x hx => hns21 x (List.mem_cons_of_mem _ hx)) hgo p hp'
  have hpos_ok : ∀ (oi : Nat) (ps : List (List Int)) (rem : List (Nat × Nat × Nat × List (Nat × Nat))),
      (∀ v ∈ ps, v.length = 21) →
      checkPairList.goPos h tNext E_next.length negs oi ps rem = true →
      ∀ (k : Nat) (hk : k < ps.length), 0 < dot21L h (ps.getD k zero21L) →
        ∀ p ∈ negs,
          InCone (fun r : Fin E_next.length => vecOfL (E_next.getD r.val zero21L))
            (fun m => (p.2.2 : ℝ) * vecOfL (ps.getD k zero21L) m +
              (dot21L h (ps.getD k zero21L) : ℝ) * vecOfL p.2.1 m) := by
    intro oi ps
    induction ps generalizing oi with
    | nil => intro _ _ _ k hk; simp at hk
    | cons v1 vs ih =>
      intro rem hps21 hgo k hk hpos p hp
      unfold checkPairList.goPos at hgo
      dsimp only at hgo
      split_ifs at hgo with hd1
      · cases hgn : checkPairList.goNeg tNext E_next.length oi v1 (dot21L h v1) negs rem with
        | none => rw [hgn] at hgo; simp at hgo
        | some rem' =>
          rw [hgn] at hgo
          cases k with
          | zero =>
            simp only [List.getD_cons_zero]
            exact hneg_ok oi v1 (hps21 v1 (List.mem_cons_self ..)) (dot21L h v1) negs rem rem' hnegs21 hgn p hp
          | succ k' =>
            exact ih (oi + 1) rem' (fun x hx => hps21 x (List.mem_cons_of_mem v1 hx)) hgo k' (by simpa using hk) (by simpa using hpos) p hp
      · cases k with
        | zero => simp only [List.getD_cons_zero] at hpos; omega
        | succ k' =>
          exact ih (oi + 1) rem (fun x hx => hps21 x (List.mem_cons_of_mem v1 hx)) hgo k' (by simpa using hk) (by simpa using hpos) p hp
  intro i j hi hj
  have hmem := filterNeg_mem h 0 E_cur j.val j.isLt hj
  have hres := hpos_ok 0 E_cur pdecomps hCur21 hchk i.val i.isLt hi _ hmem
  simpa only [Int.cast_neg] using hres

theorem checkDDMStep_sound (rows : List (List Int)) (hR21 : ∀ r ∈ rows, r.length = 21)
    (E_cur : List (List Int)) (hCur21 : ∀ v ∈ E_cur, v.length = 21) (st : DDMStepData)
    (hchk : checkDDMStep rows E_cur st = true)
    {d : Fin 21 → ℝ}
    (hd_cur : InCone (fun i : Fin E_cur.length => vecOfL (E_cur.getD i.val zero21L)) d)
    (hd_rows : ∀ r ∈ rows, 0 ≤ vdot (vecOfL r) d) :
    (∀ v ∈ st.E_next, v.length = 21) ∧
    InCone (fun r : Fin st.E_next.length => vecOfL (st.E_next.getD r.val zero21L)) d := by
  unfold checkDDMStep at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hh_b, hN_b⟩, hNext21_b⟩, hkeep_b⟩, hpair_b⟩ := hchk
  have hh_lt : st.h_idx < rows.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hh_b)
  have hN1024 : st.E_next.length ≤ 1024 := Nat.le_of_ble_eq_true hN_b
  have hNext21 : ∀ v ∈ st.E_next, v.length = 21 := fun v hv => Nat.eq_of_beq_eq_true (hNext21_b v hv)
  refine ⟨hNext21, ?_⟩
  let h := rows.getD st.h_idx zero21L
  have hh_mem : h ∈ rows := by
    dsimp only [h]; simp only [List.getD, List.getElem?_eq_getElem hh_lt, Option.getD_some]
    exact List.getElem_mem hh_lt
  have hh21 : h.length = 21 := hR21 h hh_mem
  have hE21_at : ∀ i : Fin E_cur.length, (E_cur.getD i.val zero21L).length = 21 := fun i => by
    have : E_cur.getD i.val zero21L ∈ E_cur := by
      simp only [List.getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]; exact List.getElem_mem i.isLt
    exact hCur21 _ this
  have hkeep_fn := checkKeepList_sound E_cur h st.E_next hN1024 st.keep_map hkeep_b
  have hpair_fn := checkPairList_sound E_cur h st.E_next hN1024 hCur21 hNext21 st.pair_decomps hpair_b
  apply ddm_step_subset (E := fun i : Fin E_cur.length => vecOfL (E_cur.getD i.val zero21L))
    (E' := fun r : Fin st.E_next.length => vecOfL (st.E_next.getD r.val zero21L)) (h := vecOfL h)
  · intro i hnn
    have hnnZ : 0 ≤ dot21L h (E_cur.getD i.val zero21L) := by
      rw [← dot21L_eq_vdot hh21 (hE21_at i)] at hnn; exact_mod_cast hnn
    obtain ⟨ni, hni_eq⟩ := hkeep_fn i hnnZ
    refine ⟨fun r => if r = ni then 1 else 0, fun r => by dsimp only; split_ifs <;> norm_num, fun k => ?_⟩
    rw [Finset.sum_eq_single ni]
    · simp only [↓reduceIte, one_mul, hni_eq]
    · intro r _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ ni) hm
  · intro i j hi hj
    have hiZ : 0 < dot21L h (E_cur.getD i.val zero21L) := by
      rw [← dot21L_eq_vdot hh21 (hE21_at i)] at hi; exact_mod_cast hi
    have hjZ : dot21L h (E_cur.getD j.val zero21L) < 0 := by
      rw [← dot21L_eq_vdot hh21 (hE21_at j)] at hj; exact_mod_cast hj
    have h1 := hpair_fn i j hiZ hjZ
    simpa only [dot21L_eq_vdot hh21 (hE21_at i), dot21L_eq_vdot hh21 (hE21_at j)] using h1
  · exact hd_cur
  · exact hd_rows h hh_mem

/-- Full pure-`ℤ` DDM certificate: initial `21×21` basis inverse + sequence of `DDMStepData` steps. -/
structure DDMCertData where
  chosen     : List Nat
  A0_inv_lcm : Nat
  A0_inv_Z   : List (List Int)
  E0         : List (List Int)
  E0_mults   : List Nat
  steps      : List DDMStepData

def checkA0Inv (A0 : List (List Int)) (A0_inv_Z : List (List Int)) (lcmVal : Nat) : Bool :=
  Nat.blt 0 lcmVal &&
  Nat.beq A0.length 21 &&
  Nat.beq A0_inv_Z.length 21 &&
  A0_inv_Z.all (fun r => Nat.beq r.length 21) &&
  (List.range 21).all fun r =>
    let rowInv := A0_inv_Z.getD r zero21L
    (List.range 21).all fun c =>
      let s := (List.range 21).foldl (fun acc k => acc + rowInv.getD k 0 * (A0.getD k zero21L).getD c 0) 0
      decide (s = if r = c then (lcmVal : Int) else 0)

def checkE0Cols (nEq : Nat) (A0_inv_Z : List (List Int)) (E0 : List (List Int)) (mults : List Nat) : Bool :=
  Nat.beq E0.length (21 - nEq) &&
  Nat.beq mults.length (21 - nEq) &&
  E0.all (fun v => Nat.beq v.length 21) &&
  (List.range (21 - nEq)).all fun c =>
    let q := mults.getD c 0
    let v := E0.getD c zero21L
    Nat.blt 0 q &&
    (List.range 21).all fun r =>
      decide ((A0_inv_Z.getD r zero21L).getD (nEq + c) 0 = (q : Int) * v.getD r 0)

def finalRays (cert : DDMCertData) : List (List Int) :=
  match cert.steps.getLast? with
  | some st => st.E_next
  | none => cert.E0

def checkDDMSteps (rows : List (List Int)) : List (List Int) → List DDMStepData → Bool
  | _, [] => true
  | E_cur, st :: rest => checkDDMStep rows E_cur st && checkDDMSteps rows st.E_next rest

def checkDDMCert (eqs rows : List (List Int)) (cert : DDMCertData) : Bool :=
  let A0 := eqs ++ cert.chosen.map (fun idx => rows.getD idx zero21L)
  cert.chosen.all (fun idx => Nat.blt idx rows.length) &&
  checkA0Inv A0 cert.A0_inv_Z cert.A0_inv_lcm &&
  checkE0Cols eqs.length cert.A0_inv_Z cert.E0 cert.E0_mults &&
  checkDDMSteps rows cert.E0 cert.steps

private theorem foldl_sum21 (f : Nat → Int) :
    ∀ (k : Nat) (acc : Int),
      (((List.range k).foldl (fun a i => a + f i) acc : Int) : ℝ) = (acc : ℝ) + ∑ i : Fin k, (f i.val : ℝ)
  | 0, acc => by simp
  | k + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Int.cast_add,
      foldl_sum21 f k acc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

/-- Reuses `checkA0Inv` to prove `d = 0` whenever `vdot r d = 0` for all 21 rows of `A0`! -/
theorem zero_of_checkA0Inv (A0 A0_inv_Z : List (List Int)) (lcmVal : Nat)
    (hchk : checkA0Inv A0 A0_inv_Z lcmVal = true)
    {d : Fin 21 → ℝ} (hd0 : ∀ r ∈ A0, vdot (vecOfL r) d = 0) : d = 0 := by
  unfold checkA0Inv at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hlcm_b, hA0len_b⟩, _⟩, _⟩, hmat_id⟩ := hchk
  have hlcm_pos : (0 : ℝ) < (lcmVal : ℝ) := by
    exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlcm_b))
  have hA0_len : A0.length = 21 := Nat.eq_of_beq_eq_true hA0len_b
  funext r
  have hid : (lcmVal : ℝ) * d r =
      ∑ k : Fin 21, ((A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d := by
    have hstep1 : ∑ k : Fin 21, ((A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d =
        ∑ c : Fin 21, (∑ k : Fin 21, ((A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) *
          ((A0.getD k.val zero21L).getD c.val 0 : ℝ)) * d c := by
      unfold vdot vecOfL
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hstep1]
    have hinner : ∀ c : Fin 21,
        ∑ k : Fin 21, ((A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * ((A0.getD k.val zero21L).getD c.val 0 : ℝ) =
        if r = c then (lcmVal : ℝ) else 0 := by
      intro c
      have hmc := hmat_id r.val (List.mem_range.mpr r.isLt) c.val (List.mem_range.mpr c.isLt)
      have hf := foldl_sum21 (fun k => (A0_inv_Z.getD r.val zero21L).getD k 0 * (A0.getD k zero21L).getD c.val 0) 21 0
      rw [hmc] at hf
      simp only [Int.cast_zero, zero_add, Int.cast_mul] at hf
      rw [← hf]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        simp [hrc, hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  have hzero : ∑ k : Fin 21, ((A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk_lt : k.val < A0.length := by omega
    have hmem : A0.getD k.val zero21L ∈ A0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; exact List.getElem_mem hk_lt
    rw [hd0 _ hmem, mul_zero]
  rw [hzero] at hid
  exact (mul_eq_zero.mp hid).resolve_left hlcm_pos.ne'

/-- Master soundness theorem for `checkDDMCert`: ANY vector `d` satisfying `eqs · d = 0` and
`rows · d ≥ 0` lies in `InCone (finalRays cert) d`! -/
theorem checkDDMCert_sound (eqs rows : List (List Int))
    (hR21 : ∀ r ∈ rows, r.length = 21)
    (cert : DDMCertData) (hchk : checkDDMCert eqs rows cert = true)
    {d : Fin 21 → ℝ}
    (hd_eq : ∀ e ∈ eqs, vdot (vecOfL e) d = 0)
    (hd_rows : ∀ r ∈ rows, 0 ≤ vdot (vecOfL r) d) :
    (∀ v ∈ finalRays cert, v.length = 21) ∧
    InCone (fun i : Fin (finalRays cert).length => vecOfL ((finalRays cert).getD i.val zero21L)) d := by
  unfold checkDDMCert at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hch_lt, hA0_chk⟩, hE0_chk⟩, hsteps_chk⟩ := hchk
  let A0 := eqs ++ cert.chosen.map (fun idx => rows.getD idx zero21L)
  unfold checkA0Inv at hA0_chk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA0_chk
  obtain ⟨⟨⟨⟨hlcm_b, hA0len_b⟩, _⟩, _⟩, hmat_id⟩ := hA0_chk
  have hlcm_pos : (0 : ℝ) < (cert.A0_inv_lcm : ℝ) := by
    exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlcm_b))
  have hA0_len : A0.length = 21 := Nat.eq_of_beq_eq_true hA0len_b
  unfold checkE0Cols at hE0_chk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hE0_chk
  obtain ⟨⟨⟨hE0len_b, _⟩, hE021_b⟩, hcol_match⟩ := hE0_chk
  have hE0_len : cert.E0.length = 21 - eqs.length := Nat.eq_of_beq_eq_true hE0len_b
  have hE0_21 : ∀ v ∈ cert.E0, v.length = 21 := fun v hv => Nat.eq_of_beq_eq_true (hE021_b v hv)
  have hne_le : eqs.length ≤ 21 := by
    have : eqs.length ≤ A0.length := by dsimp only [A0]; simp
    omega
  have hd_E0 : InCone (fun i : Fin cert.E0.length => vecOfL (cert.E0.getD i.val zero21L)) d := by
    refine ⟨fun c => ((cert.E0_mults.getD c.val 0 : ℝ) * vdot (vecOfL (A0.getD (eqs.length + c.val) zero21L)) d) / (cert.A0_inv_lcm : ℝ),
      fun c => ?_, fun r => ?_⟩
    · refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hlcm_pos.le
      have hc_lt : c.val < cert.chosen.length := by
        have hlen_app : A0.length = eqs.length + cert.chosen.length := by dsimp only [A0]; simp
        omega
      have hgetA : A0.getD (eqs.length + c.val) zero21L = rows.getD (cert.chosen.getD c.val 0) zero21L := by
        dsimp only [A0]
        simp only [List.getD, List.getElem?_append_right (Nat.le_add_right eqs.length c.val),
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hc_lt, Option.map_some, Option.getD_some]
      rw [hgetA]
      have hidx_mem : cert.chosen.getD c.val 0 ∈ cert.chosen := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt]; exact List.getElem_mem hc_lt
      have hidx_lt : cert.chosen.getD c.val 0 < rows.length :=
        Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (hch_lt _ hidx_mem))
      have hrmem : rows.getD (cert.chosen.getD c.val 0) zero21L ∈ rows := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; exact List.getElem_mem hidx_lt
      exact hd_rows _ hrmem
    · have hid : (cert.A0_inv_lcm : ℝ) * d r =
          ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d := by
        have hstep1 : ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d =
            ∑ c : Fin 21, (∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) *
              ((A0.getD k.val zero21L).getD c.val 0 : ℝ)) * d c := by
          unfold vdot vecOfL
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hstep1]
        have hinner : ∀ c : Fin 21,
            ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * ((A0.getD k.val zero21L).getD c.val 0 : ℝ) =
            if r = c then (cert.A0_inv_lcm : ℝ) else 0 := by
          intro c
          have hmc := hmat_id r.val (List.mem_range.mpr r.isLt) c.val (List.mem_range.mpr c.isLt)
          have hf := foldl_sum21 (fun k => (cert.A0_inv_Z.getD r.val zero21L).getD k 0 * (A0.getD k zero21L).getD c.val 0) 21 0
          dsimp only [A0] at hf
          rw [hmc] at hf
          simp only [Int.cast_zero, zero_add, Int.cast_mul] at hf
          change ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) *
            (((eqs ++ cert.chosen.map (fun idx => rows.getD idx zero21L)).getD k.val zero21L).getD c.val 0 : ℝ) = _
          rw [← hf]
          by_cases hrc : r = c
          · subst hrc; simp
          · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
            simp [hrc, hne]
        simp_rw [hinner]
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      have hzero_eqs : ∀ k : Fin 21, k.val < eqs.length → vdot (vecOfL (A0.getD k.val zero21L)) d = 0 := by
        intro k hk
        have hgetE : A0.getD k.val zero21L = eqs.getD k.val zero21L := by
          dsimp only [A0]; simp only [List.getD, List.getElem?_append_left hk]
        rw [hgetE]
        have hemem : eqs.getD k.val zero21L ∈ eqs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
        exact hd_eq _ hemem
      have hsplit : ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d =
          ∑ c : Fin cert.E0.length, ((cert.E0_mults.getD c.val 0 : ℝ) * vdot (vecOfL (A0.getD (eqs.length + c.val) zero21L)) d) *
            vecOfL (cert.E0.getD c.val zero21L) r := by
        have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin 21 => eqs.length ≤ k.val),
              ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d =
            ∑ c : Fin cert.E0.length,
              ((cert.A0_inv_Z.getD r.val zero21L).getD (eqs.length + c.val) 0 : ℝ) * vdot (vecOfL (A0.getD (eqs.length + c.val) zero21L)) d := by
          refine Finset.sum_bij (fun k hk => ⟨k.val - eqs.length, by have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k1 hk1 k2 hk2 heq
            have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
          · intro c _
            refine ⟨⟨eqs.length + c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩
          · intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            simp only [show eqs.length + (k.val - eqs.length) = k.val by omega]
        have hfilt : ∑ k : Fin 21, ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d =
            ∑ k ∈ Finset.univ.filter (fun k : Fin 21 => eqs.length ≤ k.val),
              ((cert.A0_inv_Z.getD r.val zero21L).getD k.val 0 : ℝ) * vdot (vecOfL (A0.getD k.val zero21L)) d := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hk
          · rfl
          · rw [hzero_eqs k (by omega), mul_zero]
        rw [hfilt, hbij]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcm := (hcol_match c.val (List.mem_range.mpr (by omega))).2 r.val (List.mem_range.mpr r.isLt)
        have hcm_r : ((cert.A0_inv_Z.getD r.val zero21L).getD (eqs.length + c.val) 0 : ℝ) =
            (cert.E0_mults.getD c.val 0 : ℝ) * vecOfL (cert.E0.getD c.val zero21L) r := by
          have := congrArg (Int.cast : Int → ℝ) hcm
          simpa only [vecOfL, Int.cast_mul, Int.cast_natCast] using this
        rw [hcm_r]; ring
      rw [hsplit] at hid
      have hdiv : d r = (∑ c : Fin cert.E0.length,
          ((cert.E0_mults.getD c.val 0 : ℝ) * vdot (vecOfL (A0.getD (eqs.length + c.val) zero21L)) d) *
            vecOfL (cert.E0.getD c.val zero21L) r) / (cert.A0_inv_lcm : ℝ) := by
        rw [← hid, mul_div_cancel_left₀ _ hlcm_pos.ne']
      rw [hdiv, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => by ring
  have hfold : ∀ (steps : List DDMStepData) (E_cur : List (List Int)),
      (∀ v ∈ E_cur, v.length = 21) →
      InCone (fun i : Fin E_cur.length => vecOfL (E_cur.getD i.val zero21L)) d →
      checkDDMSteps rows E_cur steps = true →
      let E_fin := match steps.getLast? with | some st => st.E_next | none => E_cur
      (∀ v ∈ E_fin, v.length = 21) ∧
      InCone (fun i : Fin E_fin.length => vecOfL (E_fin.getD i.val zero21L)) d := by
    intro steps
    induction steps with
    | nil => intro E_cur h21 hc _; exact ⟨h21, hc⟩
    | cons st rest ih =>
      intro E_cur h21 hc hst
      simp only [checkDDMSteps, Bool.and_eq_true] at hst
      obtain ⟨hnext21, hnextC⟩ := checkDDMStep_sound rows hR21 E_cur h21 st hst.1 hc hd_rows
      have hres := ih st.E_next hnext21 hnextC hst.2
      cases rest with
      | nil => exact hres
      | cons st2 rest2 =>
        dsimp only at hres ⊢
        rw [List.getLast?_cons_cons]
        exact hres
  exact hfold cert.steps cert.E0 hE0_21 hd_E0 hsteps_chk

/-! ## Section 4: Finite `Aut`/`Stab` Groups, Minimal-Vector Completeness, & Depth-1/Depth-2 Local-to-Global -/

/-- Exact automorphism group `IsAut6 P U`: unimodular `U` preserving `P` (`Uᵀ P U = P`). -/
def IsAut6 (P : Matrix (Fin 6) (Fin 6) ℚ) (U : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  (∃ Uinv : Matrix (Fin 6) (Fin 6) ℤ, U * Uinv = 1 ∧ Uinv * U = 1) ∧
  (matZ2Q U)ᵀ * P * matZ2Q U = P

/-- Stabilizer subgroup `IsStab6 P W U`: `U ∈ IsAut6 P` fixing symmetric matrix `W` (`Uᵀ W U = W`). -/
def IsStab6 (P : Matrix (Fin 6) (Fin 6) ℚ) (W : Matrix (Fin 6) (Fin 6) ℤ) (U : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  IsAut6 P U ∧ Uᵀ * W * U = W

theorem isAut6_one (P : Matrix (Fin 6) (Fin 6) ℚ) : IsAut6 P 1 :=
  ⟨⟨1, mul_one 1, mul_one 1⟩, by rw [matZ2Q_one, Matrix.transpose_one, one_mul, mul_one]⟩

theorem isAut6_mul {P : Matrix (Fin 6) (Fin 6) ℚ} {U1 U2 : Matrix (Fin 6) (Fin 6) ℤ}
    (h1 : IsAut6 P U1) (h2 : IsAut6 P U2) : IsAut6 P (U1 * U2) := by
  obtain ⟨⟨U1i, h1a, h1b⟩, hP1⟩ := h1
  obtain ⟨⟨U2i, h2a, h2b⟩, hP2⟩ := h2
  refine ⟨⟨U2i * U1i, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc U2, h2a, one_mul, h1a],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc U1i, h1b, one_mul, h2b]⟩, ?_⟩
  calc (matZ2Q (U1 * U2))ᵀ * P * matZ2Q (U1 * U2)
      = (matZ2Q U2)ᵀ * ((matZ2Q U1)ᵀ * P * matZ2Q U1) * matZ2Q U2 := by
          rw [matZ2Q_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P := by rw [hP1, hP2]

theorem isAut6_inv {P : Matrix (Fin 6) (Fin 6) ℚ} {U Uinv : Matrix (Fin 6) (Fin 6) ℤ}
    (hU : IsAut6 P U) (ha : U * Uinv = 1) (hb : Uinv * U = 1) : IsAut6 P Uinv := by
  obtain ⟨_, hP⟩ := hU
  have hqA : matZ2Q U * matZ2Q Uinv = 1 := by rw [← matZ2Q_mul, ha, matZ2Q_one]
  refine ⟨⟨U, hb, ha⟩, ?_⟩
  calc (matZ2Q Uinv)ᵀ * P * matZ2Q Uinv
      = (matZ2Q Uinv)ᵀ * ((matZ2Q U)ᵀ * P * matZ2Q U) * matZ2Q Uinv := by rw [hP]
    _ = (matZ2Q U * matZ2Q Uinv)ᵀ * P * (matZ2Q U * matZ2Q Uinv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P := by rw [hqA, Matrix.transpose_one, one_mul, mul_one]

theorem isStab6_one (P : Matrix (Fin 6) (Fin 6) ℚ) (W : Matrix (Fin 6) (Fin 6) ℤ) : IsStab6 P W 1 :=
  ⟨isAut6_one P, by rw [Matrix.transpose_one, one_mul, mul_one]⟩

theorem isStab6_mul {P : Matrix (Fin 6) (Fin 6) ℚ} {W U1 U2 : Matrix (Fin 6) (Fin 6) ℤ}
    (h1 : IsStab6 P W U1) (h2 : IsStab6 P W U2) : IsStab6 P W (U1 * U2) :=
  ⟨isAut6_mul h1.1 h2.1, by
    calc (U1 * U2)ᵀ * W * (U1 * U2)
        = U2ᵀ * (U1ᵀ * W * U1) * U2 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W := by rw [h1.2, h2.2]⟩

theorem isStab6_inv {P : Matrix (Fin 6) (Fin 6) ℚ} {W U Uinv : Matrix (Fin 6) (Fin 6) ℤ}
    (hU : IsStab6 P W U) (ha : U * Uinv = 1) (hb : Uinv * U = 1) : IsStab6 P W Uinv :=
  ⟨isAut6_inv hU.1 ha hb, by
    calc Uinvᵀ * W * Uinv = Uinvᵀ * (Uᵀ * W * U) * Uinv := by rw [hU.2]
      _ = (U * Uinv)ᵀ * W * (U * Uinv) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W := by rw [ha, Matrix.transpose_one, one_mul, mul_one]⟩

/-- Finiteness of `IsAut6 P` (and hence any subgroup `IsStab6 P W`). -/
theorem isAut6_finite {P L Linv : Matrix (Fin 6) (Fin 6) ℚ} {D : Fin 6 → ℚ}
    (hUtdu : P = Lᵀ * Matrix.diagonal D * L) (hLinv : Linv * L = 1) (hDpos : ∀ i, 0 < D i) :
    Set.Finite { U : Matrix (Fin 6) (Fin 6) ℤ | IsAut6 P U } := by
  let Sinv : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal (fun i => (Real.sqrt (D i : ℝ))⁻¹)
  let Mk : Matrix (Fin 6) (Fin 6) ℝ := matQ2R Linv * Sinv
  let C : ℝ := frobSq Mk * Matrix.trace (matQ2R P) + 1
  let B : ℤ := Int.ceil (Real.sqrt (max 0 C)) + 1
  let box : Finset (Matrix (Fin 6) (Fin 6) ℤ) :=
    Fintype.piFinset fun _ : Fin 6 => Fintype.piFinset fun _ : Fin 6 => Finset.Icc (-B) B
  refine Set.Finite.subset box.finite_toSet ?_
  intro U hU
  obtain ⟨_, hP_eq⟩ := hU
  rw [Finset.mem_coe]
  let W : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal (fun i => Real.sqrt (D i : ℝ)) * matQ2R L * matZ2R U * 1
  have hU_eq : matZ2R U = Mk * W := by
    have hSS : Sinv * Matrix.diagonal (fun i => Real.sqrt (D i : ℝ)) = 1 := by
      ext a b; simp only [Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hDpos a)).ne'
      · rfl
    have hLL : matQ2R Linv * matQ2R L = 1 := by rw [← matQ2R_mul, hLinv, matQ2R_one]
    dsimp only [Mk, W]; rw [mul_one]
    calc matZ2R U = 1 * matZ2R U := (one_mul _).symm
      _ = (matQ2R Linv * (1 * matQ2R L)) * matZ2R U := by rw [one_mul (matQ2R L), hLL]
      _ = (matQ2R Linv * ((Sinv * Matrix.diagonal (fun i => Real.sqrt (D i : ℝ))) * matQ2R L)) * matZ2R U := by rw [hSS]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hW_tr : frobSq W = Matrix.trace (matQ2R P) := by
    have hP : matQ2R P = (matQ2R L)ᵀ * Matrix.diagonal (fun i => (D i : ℝ)) * matQ2R L := by
      rw [hUtdu, matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_diagonal]
    have h1 := (trace_utdu_eq_frob (matQ2R L) (1 : Matrix (Fin 6) (Fin 6) ℝ) (fun i => (D i : ℝ))
      (fun i => by exact_mod_cast hDpos i) (matZ2R U)).symm
    have hP_r : (matZ2R U)ᵀ * matQ2R P * matZ2R U = matQ2R P := by
      have hq : matQ2R ((matZ2Q U)ᵀ * P * matZ2Q U) = matQ2R P := congrArg matQ2R hP_eq
      rwa [matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_matZ2Q] at hq
    rw [← hP, Matrix.transpose_one, one_mul, mul_one, hP_r, mul_one] at h1
    dsimp only [W]; rw [mul_one]; exact h1
  have hfrob : frobSq (matZ2R U) ≤ C := by
    calc frobSq (matZ2R U) = frobSq (Mk * W) := by rw [hU_eq]
      _ ≤ frobSq Mk * frobSq W := frobSq_mul_le Mk W
      _ = frobSq Mk * Matrix.trace (matQ2R P) := by rw [hW_tr]
      _ ≤ C := by dsimp only [C]; linarith
  have hrow_isAut : ∀ i j, ((U i j : ℝ)) ^ 2 ≤ ∑ j' : Fin 6, (matZ2R U i j') ^ 2 := fun i j =>
    Finset.single_le_sum (f := fun j' => (matZ2R U i j') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hbox : (U : Fin 6 → Fin 6 → ℤ) ∈
      Fintype.piFinset (fun _ : Fin 6 => Fintype.piFinset fun _ : Fin 6 => Finset.Icc (-B) B) :=
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (by
      have hsq : ((U i j : ℝ)) ^ 2 ≤ C :=
        (hrow_isAut i j).trans ((Finset.single_le_sum (f := fun i' => ∑ j' : Fin 6, (matZ2R U i' j') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hfrob)
      have habs : |(U i j : ℝ)| ≤ (B : ℝ) := by
        have h1 : |(U i j : ℝ)| ≤ Real.sqrt (max 0 C) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq.trans (le_max_right 0 C))
        have h2 := Int.le_ceil (Real.sqrt (max 0 C))
        have hBr : (B : ℝ) = (Int.ceil (Real.sqrt (max 0 C)) : ℝ) + 1 := by dsimp only [B]; push_cast; rfl
        linarith
      rw [← Int.cast_abs] at habs
      exact abs_le.mp (by exact_mod_cast habs))
  exact hbox

theorem isStab6_finite {P L Linv : Matrix (Fin 6) (Fin 6) ℚ} {D : Fin 6 → ℚ} {W : Matrix (Fin 6) (Fin 6) ℤ}
    (hUtdu : P = Lᵀ * Matrix.diagonal D * L) (hLinv : Linv * L = 1) (hDpos : ∀ i, 0 < D i) :
    Set.Finite { U : Matrix (Fin 6) (Fin 6) ℤ | IsStab6 P W U } :=
  (isAut6_finite hUtdu hLinv hDpos).subset fun _ h => h.1

/-- Cholesky coordinate bound: if `P = Lᵀ D L`, `Linv * L = 1`, `D > 0`, and `xᵀ P x = 1`, then
`x_i^2 ≤ ∑_k Linv_{i,k}^2 / D_k`! Combined with one finite box `decide`, proves `x ∈ ±vs`! -/
theorem cholesky_coord_bound {P L Linv : Matrix (Fin 6) (Fin 6) ℚ} {D : Fin 6 → ℚ}
    (hUtdu : P = Lᵀ * Matrix.diagonal D * L) (hLinv : Linv * L = 1) (hDpos : ∀ i, 0 < D i)
    (x : Fin 6 → ℤ) (hx : quadVal (matQ2R P) (fun i => (x i : ℝ)) = 1) (i : Fin 6) :
    ((x i : ℝ)) ^ 2 ≤ ∑ k : Fin 6, ((Linv i k : ℝ)) ^ 2 / (D k : ℝ) := by
  let xv : Fin 6 → ℝ := fun j => (x j : ℝ)
  let y : Fin 6 → ℝ := (matQ2R L).mulVec xv
  have hLy : ∑ k : Fin 6, (D k : ℝ) * (y k) ^ 2 = 1 := by
    have hP : matQ2R P = (matQ2R L)ᵀ * Matrix.diagonal (fun k => (D k : ℝ)) * matQ2R L := by
      rw [hUtdu, matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_diagonal]
    have hq := hx
    rw [hP, quadVal_conj] at hq
    unfold quadVal at hq
    have hdiag : ∑ a : Fin 6, ∑ b : Fin 6, y a * Matrix.diagonal (fun k => (D k : ℝ)) a b * y b =
        ∑ k : Fin 6, (D k : ℝ) * (y k) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [Matrix.diagonal_apply]; ring
      · intro b _ hne; simp [Matrix.diagonal_apply, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [← hdiag]; exact hq
  have hxi : xv i = ∑ k : Fin 6, (Linv i k : ℝ) * y k := by
    have hLL : (matQ2R Linv) * (matQ2R L) = 1 := by rw [← matQ2R_mul, hLinv, matQ2R_one]
    have hmul : (matQ2R Linv).mulVec y = xv := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
    have hi := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, matQ2R] using hi.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin 6 => (Linv i k : ℝ) / Real.sqrt (D k : ℝ))
    (fun k : Fin 6 => Real.sqrt (D k : ℝ) * y k)
  have hlhs : ∑ k : Fin 6, ((Linv i k : ℝ) / Real.sqrt (D k : ℝ)) * (Real.sqrt (D k : ℝ) * y k) = xv i := by
    rw [hxi]; refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (D k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hDpos k)).ne'
    field_simp [hsq]
  have hrhs1 : ∑ k : Fin 6, ((Linv i k : ℝ) / Real.sqrt (D k : ℝ)) ^ 2 =
      ∑ k : Fin 6, ((Linv i k : ℝ)) ^ 2 / (D k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, Real.sq_sqrt (by exact_mod_cast (hDpos k).le)]
  have hrhs2 : ∑ k : Fin 6, (Real.sqrt (D k : ℝ) * y k) ^ 2 = 1 := by
    rw [← hLy]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (hDpos k).le)]
  rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
  exact hcs

/-- `sumRays vs` = `∑_{v ∈ vs} ray21Z v` is AUTOMATICALLY invariant under any unimodular `U`
that permutes `±vs`! Handles BOTH `u = sumRays vs` under `IsAut6` AND `u1 = sumRays act_vs` under `IsStab6`! -/
def sumRays (vs : List (Fin 6 → ℤ)) : Fin 21 → ℝ :=
  fun k => (vs.foldl (fun acc v => acc + ray21Z v k) 0 : Int)

theorem vdot_sumRays (vs : List (Fin 6 → ℤ)) (x : Fin 21 → ℝ) :
    vdot (sumRays vs) x = (vs.map (fun v => vdot x (vecZ2R (ray21Z v)))).sum := by
  have hfold : ∀ (l : List (Fin 6 → ℤ)) (k : Fin 21) (acc : Int),
      ((l.foldl (fun a v => a + ray21Z v k) acc : Int) : ℝ) =
      (acc : ℝ) + (l.map (fun v => (ray21Z v k : ℝ))).sum := by
    intro l k
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, add_assoc]
  have hsum : ∀ (l : List (Fin 6 → ℤ)),
      ∑ k : Fin 21, (l.map (fun v => (ray21Z v k : ℝ))).sum * x k =
      (l.map (fun v => vdot x (vecZ2R (ray21Z v)))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1; unfold vdot vecZ2R; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  conv_lhs => unfold vdot sumRays
  simpa only [hfold vs _ 0, Int.cast_zero, zero_add] using hsum vs

theorem vdot_sumRays_invariant (vs : List (Fin 6 → ℤ))
    (hnd : vs.Nodup) (hnoNeg : ∀ v ∈ vs, ∀ w ∈ vs, v ≠ -w)
    {U Uinv : Matrix (Fin 6) (Fin 6) ℤ} (hUa : U * Uinv = 1) (hUb : Uinv * U = 1)
    (hperm : ∀ v ∈ vs, ∃ w ∈ vs, U.mulVec v = w ∨ U.mulVec v = -w)
    (x : Fin 21 → ℝ) :
    vdot (sumRays vs) (matAction21 U x) = vdot (sumRays vs) x := by
  classical
  rw [vdot_sumRays, vdot_sumRays]
  have htoFinset : ∀ (f : (Fin 6 → ℤ) → ℝ), (vs.map f).sum = ∑ v ∈ vs.toFinset, f v := fun f => by
    rw [List.sum_toFinset _ hnd]
  rw [htoFinset, htoFinset]
  -- Define canonical map `g : vs.toFinset → vs.toFinset` sending `v` to the unique `w ∈ vs` with `U v = ±w`!
  have hex : ∀ v ∈ vs.toFinset, ∃ w ∈ vs.toFinset, U.mulVec v = w ∨ U.mulVec v = -w := fun v hv => by
    obtain ⟨w, hw, h⟩ := hperm v (List.mem_toFinset.mp hv)
    exact ⟨w, List.mem_toFinset.mpr hw, h⟩
  choose g hg_mem hg_eq using hex
  have hg_inj : ∀ v1 (h1 : v1 ∈ vs.toFinset) v2 (h2 : v2 ∈ vs.toFinset), g v1 h1 = g v2 h2 → v1 = v2 := by
    intro v1 h1 v2 h2 heq
    have h1' := hg_eq v1 h1; have h2' := hg_eq v2 h2; rw [heq] at h1'
    have hUinj : ∀ a b : Fin 6 → ℤ, U.mulVec a = U.mulVec b → a = b := fun a b h => by
      have := congrArg Uinv.mulVec h; simpa [Matrix.mulVec_mulVec, hUb] using this
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact hUinj _ _ (h1'.trans h2'.symm)
    · exfalso
      have hneg : v1 = -v2 := hUinj v1 (-v2) (by rw [Matrix.mulVec_neg, h1', h2', neg_neg])
      exact hnoNeg v1 (List.mem_toFinset.mp h1) v2 (List.mem_toFinset.mp h2) hneg
    · exfalso
      have hneg : v1 = -v2 := hUinj v1 (-v2) (by rw [Matrix.mulVec_neg, h1', h2'])
      exact hnoNeg v1 (List.mem_toFinset.mp h1) v2 (List.mem_toFinset.mp h2) hneg
    · exact hUinj _ _ (by rw [h1', h2'])
  -- Bijection on finite set `vs.toFinset`: injective endomap is surjective!
  let gf : (Fin 6 → ℤ) → (Fin 6 → ℤ) := fun v => if hv : v ∈ vs.toFinset then g v hv else v
  have hmaps : Set.MapsTo gf (vs.toFinset : Set (Fin 6 → ℤ)) (vs.toFinset : Set (Fin 6 → ℤ)) := fun v hv => by
    simp only [Finset.mem_coe] at hv ⊢; simp only [gf, hv, ↓reduceDIte]; exact hg_mem v hv
  have hinj : Set.InjOn gf (vs.toFinset : Set (Fin 6 → ℤ)) := fun v1 h1 v2 h2 heq => by
    simp only [Finset.mem_coe] at h1 h2; simp only [gf, h1, h2, ↓reduceDIte] at heq
    exact hg_inj v1 h1 v2 h2 heq
  have hsurj : Set.SurjOn gf (vs.toFinset : Set (Fin 6 → ℤ)) (vs.toFinset : Set (Fin 6 → ℤ)) :=
    Finset.surjOn_of_injOn_of_card_le gf hmaps hinj le_rfl
  refine Finset.sum_bij (fun v hv => g v hv) (fun v hv => hg_mem v hv) hg_inj ?_ ?_
  · intro w hw
    obtain ⟨v, hv, hgv⟩ := hsurj (Finset.mem_coe.mpr hw)
    have hv' : v ∈ vs.toFinset := Finset.mem_coe.mp hv
    refine ⟨v, hv', ?_⟩
    simpa only [gf, hv', ↓reduceDIte] using hgv
  · intro v hv
    rw [vdot_matAction21_ray']
    rcases hg_eq v hv with heq | heq
    · rw [heq]
    · rw [heq, ray21Z_neg]

/-! ### Pure-`ℤ` Computable `6×6` Matrix Arithmetic for `decide +kernel` -/

def zero6L : List Int := [0, 0, 0, 0, 0, 0]

def listToMat6Z (M : List (List Int)) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => (M.getD i.val zero6L).getD j.val 0

def mat6DotL (A B : List (List Int)) (r c : Nat) : Int :=
  (List.range 6).foldl (fun acc k => acc + (A.getD r zero6L).getD k 0 * (B.getD k zero6L).getD c 0) 0

def mat6MulL (A B : List (List Int)) : List (List Int) :=
  (List.range 6).map fun r => (List.range 6).map fun c => mat6DotL A B r c

def mat6TransL (A : List (List Int)) : List (List Int) :=
  (List.range 6).map fun r => (List.range 6).map fun c => (A.getD c zero6L).getD r 0

def sym21ToMat6L (w : List Int) : List (List Int) :=
  [ [w.getD 0 0,  w.getD 1 0,  w.getD 2 0,  w.getD 3 0,  w.getD 4 0,  w.getD 5 0],
    [w.getD 1 0,  w.getD 6 0,  w.getD 7 0,  w.getD 8 0,  w.getD 9 0,  w.getD 10 0],
    [w.getD 2 0,  w.getD 7 0,  w.getD 11 0, w.getD 12 0, w.getD 13 0, w.getD 14 0],
    [w.getD 3 0,  w.getD 8 0,  w.getD 12 0, w.getD 15 0, w.getD 16 0, w.getD 17 0],
    [w.getD 4 0,  w.getD 9 0,  w.getD 13 0, w.getD 16 0, w.getD 18 0, w.getD 19 0],
    [w.getD 5 0,  w.getD 10 0, w.getD 14 0, w.getD 17 0, w.getD 19 0, w.getD 20 0] ]

def mat6ToSym21L (M : List (List Int)) : List Int :=
  let g (i j : Nat) : Int := (M.getD i zero6L).getD j 0
  [ g 0 0, g 0 1, g 0 2, g 0 3, g 0 4, g 0 5,
           g 1 1, g 1 2, g 1 3, g 1 4, g 1 5,
                  g 2 2, g 2 3, g 2 4, g 2 5,
                         g 3 3, g 3 4, g 3 5,
                                g 4 4, g 4 5,
                                       g 5 5 ]

/-- Computes `Uᵀ * W * U` (for symmetric `W` in 21-vector form) purely in `ℤ`! -/
def conjSym21L (U : List (List Int)) (w : List Int) : List Int :=
  mat6ToSym21L (mat6MulL (mat6TransL U) (mat6MulL (sym21ToMat6L w) U))

def checkMat6Eq (A B : List (List Int)) : Bool :=
  (List.range 6).all fun r => (List.range 6).all fun c =>
    decide ((A.getD r zero6L).getD c 0 = (B.getD r zero6L).getD c 0)

def idMat6L : List (List Int) :=
  [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]

/-- Fast pure-`ℤ` check that `U ∈ IsAut6 (P4 / 4)` with inverse `Uinv`! -/
def checkAut6L (P4 U Uinv : List (List Int)) : Bool :=
  checkMat6Eq (mat6MulL U Uinv) idMat6L &&
  checkMat6Eq (mat6MulL Uinv U) idMat6L &&
  checkMat6Eq (mat6MulL (mat6TransL U) (mat6MulL P4 U)) P4

/-- Fast pure-`ℤ` check that `H ∈ IsStab6 (P4 / 4) (listToSym6Z w)` with inverse `Hinv`! -/
def checkStab6L (P4 : List (List Int)) (w : List Int) (H Hinv : List (List Int)) : Bool :=
  checkAut6L P4 H Hinv &&
  decide (conjSym21L H w = w)

private theorem foldl_sum6 (f : Nat → Int) :
    ∀ (k : Nat) (acc : Int),
      (List.range k).foldl (fun a i => a + f i) acc = acc + ∑ i : Fin k, f i.val
  | 0, acc => by simp
  | k + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_sum6 f k acc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

theorem listToMat6Z_mulL (A B : List (List Int)) :
    listToMat6Z (mat6MulL A B) = listToMat6Z A * listToMat6Z B := by
  ext i j
  simp only [listToMat6Z, mat6MulL, mat6DotL, Matrix.of_apply, Matrix.mul_apply]
  have hi : i.val < 6 := i.isLt; have hj : j.val < 6 := j.isLt
  have h1 : (((List.range 6).map fun r => (List.range 6).map fun c =>
      (List.range 6).foldl (fun acc k => acc + (A.getD r zero6L).getD k 0 * (B.getD k zero6L).getD c 0) 0).getD i.val zero6L).getD j.val 0 =
      (List.range 6).foldl (fun acc k => acc + (A.getD i.val zero6L).getD k 0 * (B.getD k zero6L).getD j.val 0) 0 := by
    simp only [List.getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [h1, foldl_sum6 (fun k => (A.getD i.val zero6L).getD k 0 * (B.getD k zero6L).getD j.val 0) 6 0, zero_add]

theorem listToMat6Z_transL (A : List (List Int)) :
    listToMat6Z (mat6TransL A) = (listToMat6Z A)ᵀ := by
  ext i j
  simp only [listToMat6Z, mat6TransL, Matrix.of_apply, Matrix.transpose_apply]
  have hi : i.val < 6 := i.isLt; have hj : j.val < 6 := j.isLt
  simp only [List.getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem listToMat6Z_idMat6L : listToMat6Z idMat6L = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem listToMat6Z_sym21ToMat6L (w : List Int) : listToMat6Z (sym21ToMat6L w) = listToSym6Z w := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem checkMat6Eq_sound {A B : List (List Int)} (h : checkMat6Eq A B = true) :
    listToMat6Z A = listToMat6Z B := by
  unfold checkMat6Eq at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  ext i j; exact h i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)

theorem vecOfL_conjSym21L (U : List (List Int)) (w : List Int) :
    vecOfL (conjSym21L U w) = matAction21 (listToMat6Z U) (vecOfL w) := by
  have hM : listToMat6Z (mat6MulL (mat6TransL U) (mat6MulL (sym21ToMat6L w) U)) =
      (listToMat6Z U)ᵀ * listToSym6Z w * listToMat6Z U := by
    rw [listToMat6Z_mulL, listToMat6Z_transL, listToMat6Z_mulL, listToMat6Z_sym21ToMat6L, Matrix.mul_assoc]
  have hMR : matZ2R (listToMat6Z (mat6MulL (mat6TransL U) (mat6MulL (sym21ToMat6L w) U))) =
      (matZ2R (listToMat6Z U))ᵀ * vec21ToSym6 (vecOfL w) * matZ2R (listToMat6Z U) := by
    rw [hM, matZ2R_mul, matZ2R_mul, matZ2R_transpose, vec21ToSym6_vecOfL]
  funext p
  unfold conjSym21L matAction21
  rw [← hMR]
  fin_cases p <;> rfl

theorem checkAut6L_sound {P : Matrix (Fin 6) (Fin 6) ℚ} {P4 U Uinv : List (List Int)}
    (hP4 : matZ2Q (listToMat6Z P4) = (4 : ℚ) • P)
    (hchk : checkAut6L P4 U Uinv = true) :
    IsAut6 P (listToMat6Z U) ∧ listToMat6Z U * listToMat6Z Uinv = 1 ∧ listToMat6Z Uinv * listToMat6Z U = 1 := by
  unfold checkAut6L at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk
  have ha : listToMat6Z U * listToMat6Z Uinv = 1 := by
    rw [← listToMat6Z_mulL, ← listToMat6Z_idMat6L]; exact checkMat6Eq_sound h1
  have hb : listToMat6Z Uinv * listToMat6Z U = 1 := by
    rw [← listToMat6Z_mulL, ← listToMat6Z_idMat6L]; exact checkMat6Eq_sound h2
  have hP4_eq : (listToMat6Z U)ᵀ * listToMat6Z P4 * listToMat6Z U = listToMat6Z P4 := by
    have := checkMat6Eq_sound h3
    rw [listToMat6Z_mulL, listToMat6Z_transL, listToMat6Z_mulL] at this
    rwa [Matrix.mul_assoc]
  have hP_eq : (matZ2Q (listToMat6Z U))ᵀ * P * matZ2Q (listToMat6Z U) = P := by
    have hq : (matZ2Q (listToMat6Z U))ᵀ * matZ2Q (listToMat6Z P4) * matZ2Q (listToMat6Z U) = matZ2Q (listToMat6Z P4) := by
      rw [← matZ2Q_transpose, ← matZ2Q_mul, ← matZ2Q_mul, hP4_eq]
    rw [hP4, Matrix.mul_smul, Matrix.smul_mul] at hq
    ext i j
    have hij := congrFun (congrFun hq i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    linarith
  exact ⟨⟨⟨listToMat6Z Uinv, ha, hb⟩, hP_eq⟩, ha, hb⟩

theorem checkStab6L_sound {P : Matrix (Fin 6) (Fin 6) ℚ} {P4 : List (List Int)} {w : List Int}
    (hw21 : w.length = 21)
    {H Hinv : List (List Int)}
    (hP4 : matZ2Q (listToMat6Z P4) = (4 : ℚ) • P)
    (hchk : checkStab6L P4 w H Hinv = true) :
    IsStab6 P (listToSym6Z w) (listToMat6Z H) ∧ listToMat6Z H * listToMat6Z Hinv = 1 ∧ listToMat6Z Hinv * listToMat6Z H = 1 := by
  unfold checkStab6L at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hAut, hconj⟩ := hchk
  obtain ⟨hA, ha, hb⟩ := checkAut6L_sound hP4 hAut
  refine ⟨⟨hA, ?_⟩, ha, hb⟩
  have hv := congrArg vecOfL hconj
  rw [vecOfL_conjSym21L] at hv
  have hsym : ((matZ2R (listToMat6Z H))ᵀ * vec21ToSym6 (vecOfL w) * matZ2R (listToMat6Z H))ᵀ =
      (matZ2R (listToMat6Z H))ᵀ * vec21ToSym6 (vecOfL w) * matZ2R (listToMat6Z H) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, vec21ToSym6_transpose, Matrix.mul_assoc]
  have hM := congrArg vec21ToSym6 hv
  unfold matAction21 at hM
  rw [vec21ToSym6_sym6ToVec21 hsym, vec21ToSym6_vecOfL, ← matZ2R_transpose, ← matZ2R_mul, ← matZ2R_mul] at hM
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [matZ2R, Matrix.map_apply] at hij
  exact Int.cast_injective hij

/-! ### Fast Unrolled `Vec6`/`Mat6` Witness Verifiers (`6x` Faster in Lean Kernel) -/

structure Vec6 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int

structure Mat6 where
  r0 : Vec6
  r1 : Vec6
  r2 : Vec6
  r3 : Vec6
  r4 : Vec6
  r5 : Vec6

def Vec6.dot (u v : Vec6) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4 + u.x5 * v.x5

def Vec6.beq (u v : Vec6) : Bool :=
  intEq u.x0 v.x0 && intEq u.x1 v.x1 && intEq u.x2 v.x2 &&
  intEq u.x3 v.x3 && intEq u.x4 v.x4 && intEq u.x5 v.x5

def Vec6.ofList? : List Int → Option Vec6
  | [x0, x1, x2, x3, x4, x5] => some ⟨x0, x1, x2, x3, x4, x5⟩
  | _ => none

def Vec6.toFun (v : Vec6) : Fin 6 → ℤ
  | ⟨0, _⟩ => v.x0
  | ⟨1, _⟩ => v.x1
  | ⟨2, _⟩ => v.x2
  | ⟨3, _⟩ => v.x3
  | ⟨4, _⟩ => v.x4
  | ⟨5, _⟩ => v.x5

def Mat6.toMatrix (M : Mat6) : Matrix (Fin 6) (Fin 6) ℤ
  | ⟨0, _⟩, j => M.r0.toFun j
  | ⟨1, _⟩, j => M.r1.toFun j
  | ⟨2, _⟩, j => M.r2.toFun j
  | ⟨3, _⟩, j => M.r3.toFun j
  | ⟨4, _⟩, j => M.r4.toFun j
  | ⟨5, _⟩, j => M.r5.toFun j

def Mat6.ofList? : List (List Int) → Option Mat6
  | [a0, a1, a2, a3, a4, a5] =>
    match Vec6.ofList? a0, Vec6.ofList? a1, Vec6.ofList? a2, Vec6.ofList? a3, Vec6.ofList? a4, Vec6.ofList? a5 with
    | some r0, some r1, some r2, some r3, some r4, some r5 => some ⟨r0, r1, r2, r3, r4, r5⟩
    | _, _, _, _, _, _ => none
  | _ => none

def Mat6.ofSym21? : List Int → Option Mat6
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] =>
    some ⟨⟨w0, w1, w2, w3, w4, w5⟩,
          ⟨w1, w6, w7, w8, w9, w10⟩,
          ⟨w2, w7, w11, w12, w13, w14⟩,
          ⟨w3, w8, w12, w15, w16, w17⟩,
          ⟨w4, w9, w13, w16, w18, w19⟩,
          ⟨w5, w10, w14, w17, w19, w20⟩⟩
  | _ => none

def Mat6.one : Mat6 :=
  ⟨⟨1,0,0,0,0,0⟩, ⟨0,1,0,0,0,0⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,0,1,0,0⟩, ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩⟩

def Mat6.trans (A : Mat6) : Mat6 :=
  ⟨⟨A.r0.x0, A.r1.x0, A.r2.x0, A.r3.x0, A.r4.x0, A.r5.x0⟩,
   ⟨A.r0.x1, A.r1.x1, A.r2.x1, A.r3.x1, A.r4.x1, A.r5.x1⟩,
   ⟨A.r0.x2, A.r1.x2, A.r2.x2, A.r3.x2, A.r4.x2, A.r5.x2⟩,
   ⟨A.r0.x3, A.r1.x3, A.r2.x3, A.r3.x3, A.r4.x3, A.r5.x3⟩,
   ⟨A.r0.x4, A.r1.x4, A.r2.x4, A.r3.x4, A.r4.x4, A.r5.x4⟩,
   ⟨A.r0.x5, A.r1.x5, A.r2.x5, A.r3.x5, A.r4.x5, A.r5.x5⟩⟩

def Mat6.mulRow (r : Vec6) (Bt : Mat6) : Vec6 :=
  ⟨r.dot Bt.r0, r.dot Bt.r1, r.dot Bt.r2, r.dot Bt.r3, r.dot Bt.r4, r.dot Bt.r5⟩

def Mat6.mul (A B : Mat6) : Mat6 :=
  let Bt := B.trans
  ⟨mulRow A.r0 Bt, mulRow A.r1 Bt, mulRow A.r2 Bt, mulRow A.r3 Bt, mulRow A.r4 Bt, mulRow A.r5 Bt⟩

def Mat6.beq (A B : Mat6) : Bool :=
  A.r0.beq B.r0 && A.r1.beq B.r1 && A.r2.beq B.r2 && A.r3.beq B.r3 && A.r4.beq B.r4 && A.r5.beq B.r5

def Mat6.checkSym (M : Mat6) : Bool :=
  intEq M.r0.x1 M.r1.x0 && intEq M.r0.x2 M.r2.x0 && intEq M.r0.x3 M.r3.x0 && intEq M.r0.x4 M.r4.x0 && intEq M.r0.x5 M.r5.x0 &&
  intEq M.r1.x2 M.r2.x1 && intEq M.r1.x3 M.r3.x1 && intEq M.r1.x4 M.r4.x1 && intEq M.r1.x5 M.r5.x1 &&
  intEq M.r2.x3 M.r3.x2 && intEq M.r2.x4 M.r4.x2 && intEq M.r2.x5 M.r5.x2 &&
  intEq M.r3.x4 M.r4.x3 && intEq M.r3.x5 M.r5.x3 &&
  intEq M.r4.x5 M.r5.x4

def Mat6.conjSym21 (Ut U M : Mat6) : List Int :=
  let B := (M.mul U).trans
  let r0 := Ut.r0; let r1 := Ut.r1; let r2 := Ut.r2; let r3 := Ut.r3; let r4 := Ut.r4; let r5 := Ut.r5
  [ r0.dot B.r0, r0.dot B.r1, r0.dot B.r2, r0.dot B.r3, r0.dot B.r4, r0.dot B.r5,
                 r1.dot B.r1, r1.dot B.r2, r1.dot B.r3, r1.dot B.r4, r1.dot B.r5,
                              r2.dot B.r2, r2.dot B.r3, r2.dot B.r4, r2.dot B.r5,
                                           r3.dot B.r3, r3.dot B.r4, r3.dot B.r5,
                                                        r4.dot B.r4, r4.dot B.r5,
                                                                     r5.dot B.r5 ]

def Mat6.checkConjEq (Ut U M : Mat6) : Bool :=
  let B := (M.mul U).trans
  let r0 := Ut.r0; let r1 := Ut.r1; let r2 := Ut.r2; let r3 := Ut.r3; let r4 := Ut.r4; let r5 := Ut.r5
  intEq (r0.dot B.r0) M.r0.x0 && intEq (r0.dot B.r1) M.r0.x1 && intEq (r0.dot B.r2) M.r0.x2 &&
  intEq (r0.dot B.r3) M.r0.x3 && intEq (r0.dot B.r4) M.r0.x4 && intEq (r0.dot B.r5) M.r0.x5 &&
  intEq (r1.dot B.r1) M.r1.x1 && intEq (r1.dot B.r2) M.r1.x2 && intEq (r1.dot B.r3) M.r1.x3 &&
  intEq (r1.dot B.r4) M.r1.x4 && intEq (r1.dot B.r5) M.r1.x5 &&
  intEq (r2.dot B.r2) M.r2.x2 && intEq (r2.dot B.r3) M.r2.x3 && intEq (r2.dot B.r4) M.r2.x4 &&
  intEq (r2.dot B.r5) M.r2.x5 &&
  intEq (r3.dot B.r3) M.r3.x3 && intEq (r3.dot B.r4) M.r3.x4 && intEq (r3.dot B.r5) M.r3.x5 &&
  intEq (r4.dot B.r4) M.r4.x4 && intEq (r4.dot B.r5) M.r4.x5 &&
  intEq (r5.dot B.r5) M.r5.x5

def eqScaledLin21 (p a b : Int) : List Int → List Int → List Int → Bool
  | [], [], [] => true
  | x :: xs, y :: ys, z :: zs => intEq (p * x) (a * y + b * z) && eqScaledLin21 p a b xs ys zs
  | _, _, _ => false

private theorem eqScaledLin21_sound (p a b : Int) :
    ∀ (xs ys zs : List Int), eqScaledLin21 p a b xs ys zs = true →
      ∀ (k : Nat), k < xs.length →
        p * xs.getD k 0 = a * ys.getD k 0 + b * zs.getD k 0
  | [], [], [], _, k, hk => by simp at hk
  | x :: xs, y :: ys, z :: zs, h, k, hk => by
    simp only [eqScaledLin21, Bool.and_eq_true] at h
    cases k with
    | zero => simpa only [List.getD_cons_zero] using intEq_sound h.1
    | succ k' => exact eqScaledLin21_sound p a b xs ys zs h.2 k' (by simpa using hk)
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, h, _, _ | _ :: _, [], _, h, _, _ | _ :: _, _ :: _, [], h, _, _ => by
    simp [eqScaledLin21] at h

private theorem Mat6.ofList?_sound {L : List (List Int)} {M : Mat6} (h : Mat6.ofList? L = some M) :
    listToMat6Z L = M.toMatrix := by
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?] at h
  rcases a0 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  rcases a2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  rcases a3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  rcases a4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  rcases a5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp [Mat6.ofList?, Vec6.ofList?] at h
  subst h; ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem Mat6.ofSym21?_sound {w : List Int} {M : Mat6} (h : Mat6.ofSym21? w = some M) :
    listToSym6Z w = M.toMatrix := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ |
    ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp [Mat6.ofSym21?] at h
  subst h; ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem Mat6.ofSym21?_sym {w : List Int} {M : Mat6} (h : Mat6.ofSym21? w = some M) :
    M.toMatrixᵀ = M.toMatrix := by
  rw [← Mat6.ofSym21?_sound h]; ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem Mat6.one_toMatrix : Mat6.one.toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem Mat6.trans_toMatrix (A : Mat6) : A.trans.toMatrix = A.toMatrixᵀ := by
  rcases A with ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem Mat6.mul_toMatrix (A B : Mat6) : (A.mul B).toMatrix = A.toMatrix * B.toMatrix := by
  rcases A with ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩
  rcases B with ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Mat6.mul, Mat6.mulRow, Mat6.trans, Vec6.dot, Mat6.toMatrix, Vec6.toFun,
      Matrix.mul_apply, Fin.sum_univ_six, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem Vec6.beq_sound {u v : Vec6} (h : u.beq v = true) : u = v := by
  rcases u with ⟨u0,u1,u2,u3,u4,u5⟩; rcases v with ⟨v0,v1,v2,v3,v4,v5⟩
  simp only [Vec6.beq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
  rw [intEq_sound h0, intEq_sound h1, intEq_sound h2, intEq_sound h3, intEq_sound h4, intEq_sound h5]

private theorem Mat6.beq_sound {A B : Mat6} (h : A.beq B = true) : A.toMatrix = B.toMatrix := by
  rcases A with ⟨a0,a1,a2,a3,a4,a5⟩; rcases B with ⟨b0,b1,b2,b3,b4,b5⟩
  simp only [Mat6.beq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
  rw [Vec6.beq_sound h0, Vec6.beq_sound h1, Vec6.beq_sound h2, Vec6.beq_sound h3, Vec6.beq_sound h4, Vec6.beq_sound h5]

private theorem Mat6.checkSym_sound {M : Mat6} (h : M.checkSym = true) : M.toMatrixᵀ = M.toMatrix := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩
  simp only [Mat6.checkSym, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h04⟩,h05⟩,h12⟩,h13⟩,h14⟩,h15⟩,h23⟩,h24⟩,h25⟩,h34⟩,h35⟩,h45⟩
  have h01 := intEq_sound h01; have h02 := intEq_sound h02; have h03 := intEq_sound h03; have h04 := intEq_sound h04; have h05 := intEq_sound h05
  have h12 := intEq_sound h12; have h13 := intEq_sound h13; have h14 := intEq_sound h14; have h15 := intEq_sound h15
  have h23 := intEq_sound h23; have h24 := intEq_sound h24; have h25 := intEq_sound h25
  have h34 := intEq_sound h34; have h35 := intEq_sound h35; have h45 := intEq_sound h45
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.transpose_apply, Mat6.toMatrix, Vec6.toFun] <;> omega

private theorem Mat6.checkConjEq_sound {U M : Mat6} (hMsym : M.toMatrixᵀ = M.toMatrix)
    (h : Mat6.checkConjEq U.trans U M = true) :
    U.toMatrixᵀ * M.toMatrix * U.toMatrix = M.toMatrix := by
  let C : Matrix (Fin 6) (Fin 6) ℤ := U.toMatrixᵀ * M.toMatrix * U.toMatrix
  have hCsym : Cᵀ = C := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hMsym, Matrix.mul_assoc]
  have hC_eq : C = (U.trans.mul (M.mul U)).toMatrix := by
    rw [Mat6.mul_toMatrix, Mat6.mul_toMatrix, Mat6.trans_toMatrix, ← Matrix.mul_assoc]
  have hentry : ∀ (i j : Fin 6), (U.trans.mul (M.mul U)).toMatrix i j = C i j := fun i j => congrFun (congrFun hC_eq.symm i) j
  unfold Mat6.checkConjEq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h03⟩,h04⟩,h05⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h22⟩,h23⟩,h24⟩,h25⟩,h33⟩,h34⟩,h35⟩,h44⟩,h45⟩,h55⟩
  have hup : ∀ (i j : Fin 6), i.val ≤ j.val → C i j = M.toMatrix i j := by
    intro i j hij
    have hm : C i j = (U.trans.mul (M.mul U)).toMatrix i j := (hentry i j).symm
    rw [hm]
    fin_cases i <;> fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.reduceFinMk, Fin.val_mk] at hij <;> try omega
    · exact intEq_sound h00
    · exact intEq_sound h01
    · exact intEq_sound h02
    · exact intEq_sound h03
    · exact intEq_sound h04
    · exact intEq_sound h05
    · exact intEq_sound h11
    · exact intEq_sound h12
    · exact intEq_sound h13
    · exact intEq_sound h14
    · exact intEq_sound h15
    · exact intEq_sound h22
    · exact intEq_sound h23
    · exact intEq_sound h24
    · exact intEq_sound h25
    · exact intEq_sound h33
    · exact intEq_sound h34
    · exact intEq_sound h35
    · exact intEq_sound h44
    · exact intEq_sound h45
    · exact intEq_sound h55
  ext i j
  change C i j = M.toMatrix i j
  by_cases hij : i.val ≤ j.val
  · exact hup i j hij
  · have hji : j.val ≤ i.val := by omega
    have h1 : C i j = C j i := by
      have := congrFun (congrFun hCsym i) j; simpa [Matrix.transpose_apply] using this.symm
    have h2 : M.toMatrix i j = M.toMatrix j i := by
      have := congrFun (congrFun hMsym i) j; simpa [Matrix.transpose_apply] using this.symm
    rw [h1, h2]; exact hup j i hji

private theorem Mat6.conjSym21_spec {U M : Mat6} {w : List Int} (hw : Mat6.ofSym21? w = some M) :
    vecOfL (Mat6.conjSym21 U.trans U M) = matAction21 U.toMatrix (vecOfL w) := by
  have hM : (U.trans.mul (M.mul U)).toMatrix = U.toMatrixᵀ * listToSym6Z w * U.toMatrix := by
    rw [Mat6.mul_toMatrix, Mat6.mul_toMatrix, Mat6.trans_toMatrix, Mat6.ofSym21?_sound hw, Matrix.mul_assoc]
  have hMR : matZ2R (U.trans.mul (M.mul U)).toMatrix =
      (matZ2R U.toMatrix)ᵀ * vec21ToSym6 (vecOfL w) * matZ2R U.toMatrix := by
    rw [hM, matZ2R_mul, matZ2R_mul, matZ2R_transpose, vec21ToSym6_vecOfL]
  funext p
  unfold matAction21
  rw [← hMR]
  fin_cases p <;> rfl

/-! ### Pure-`ℤ` Depth-1 & Depth-2 Tangent-Cone Witness Verifiers & Master `l2g_form_inCone` Theorem -/

/-- Witness expressing a DDM ray `r` as a positive multiple of `e' - e` where `e' = Uᵀ · e_tgt`! -/
structure DirWitnessData where
  tgt_orb   : Nat
  U_aut     : List (List Int)
  U_aut_inv : List (List Int)
  p         : Nat
  q         : Nat

def checkDirWitnessList (P4 : List (List Int)) (orbW : List (List Int)) (orbU : List Nat)
    (w_src : List Int) (u_src : Nat) (rays : List (List Int)) (wits : List DirWitnessData) : Bool :=
  match Mat6.ofList? P4 with
  | some P4m =>
    let nW := orbW.length
    let nU := orbU.length
    let orbWm := RTree.ofList (orbW.map Mat6.ofSym21?)
    let orbUt := RTree.ofList orbU
    P4m.checkSym &&
    Nat.ble nW 1024 &&
    Nat.ble nU 1024 &&
    Nat.beq rays.length wits.length &&
    (List.zip rays wits).all fun (e, wit) =>
      Nat.blt wit.tgt_orb nW &&
      Nat.blt wit.tgt_orb nU &&
      Nat.blt 0 wit.p &&
      Nat.blt 0 wit.q &&
      match Mat6.ofList? wit.U_aut, Mat6.ofList? wit.U_aut_inv, orbWm.get none wit.tgt_orb with
      | some U, some Uinv, some Wt =>
        let Ut := U.trans
        (U.mul Uinv).beq Mat6.one &&
        Mat6.checkConjEq Ut U P4m &&
        let u_tgt := orbUt.get 0 wit.tgt_orb
        let wm := Mat6.conjSym21 Ut U Wt
        eqScaledLin21 (wit.p : Int) ((wit.q : Int) * (u_src : Int)) (-((wit.q : Int) * (u_tgt : Int))) e wm w_src
      | _, _, _ => false
  | none => false

/-- Witness for a depth-2 vertex `d0` or a depth-2 tangent-cone ray `r2`! -/
def checkStabWitnessList (P4 : List (List Int)) (w_src : List Int)
    (subD0 : List (List Int)) (subU1 : List Nat)
    (d0_src : List Int) (u1_src : Nat) (rays : List (List Int)) (wits : List DirWitnessData) : Bool :=
  match Mat6.ofList? P4, Mat6.ofSym21? w_src with
  | some P4m, some Wm =>
    let nD0 := subD0.length
    let nU1 := subU1.length
    let subD0m := RTree.ofList (subD0.map Mat6.ofSym21?)
    let subU1t := RTree.ofList subU1
    P4m.checkSym &&
    Nat.ble nD0 1024 &&
    Nat.ble nU1 1024 &&
    Nat.beq rays.length wits.length &&
    (List.zip rays wits).all fun (e, wit) =>
      Nat.blt wit.tgt_orb nD0 &&
      Nat.blt wit.tgt_orb nU1 &&
      Nat.blt 0 wit.p &&
      Nat.blt 0 wit.q &&
      match Mat6.ofList? wit.U_aut, Mat6.ofList? wit.U_aut_inv, subD0m.get none wit.tgt_orb with
      | some H, some Hinv, some D0t =>
        let Ht := H.trans
        (H.mul Hinv).beq Mat6.one &&
        Mat6.checkConjEq Ht H P4m &&
        Mat6.checkConjEq Ht H Wm &&
        let u1_tgt := subU1t.get 0 wit.tgt_orb
        let dm := Mat6.conjSym21 Ht H D0t
        eqScaledLin21 (wit.p : Int) ((wit.q : Int) * (u1_src : Int)) (-((wit.q : Int) * (u1_tgt : Int))) e dm d0_src
      | _, _, _ => false
  | _, _ => false

private theorem isAut6_of_mat6 {P : Matrix (Fin 6) (Fin 6) ℚ} {P4 : List (List Int)} {P4m U Uinv : Mat6}
    (hP4 : matZ2Q (listToMat6Z P4) = (4 : ℚ) • P)
    (hP4m : Mat6.ofList? P4 = some P4m) (hP4sym : P4m.checkSym = true)
    (hUinv : (U.mul Uinv).beq Mat6.one = true)
    (hUconj : Mat6.checkConjEq U.trans U P4m = true) :
    IsAut6 P U.toMatrix := by
  have ha : U.toMatrix * Uinv.toMatrix = 1 := by
    rw [← Mat6.mul_toMatrix, ← Mat6.one_toMatrix]; exact Mat6.beq_sound hUinv
  have hb : Uinv.toMatrix * U.toMatrix = 1 := mul_eq_one_comm.mp ha
  have hP4_eq : U.toMatrixᵀ * listToMat6Z P4 * U.toMatrix = listToMat6Z P4 := by
    rw [Mat6.ofList?_sound hP4m]
    exact Mat6.checkConjEq_sound (Mat6.checkSym_sound hP4sym) hUconj
  have hP_eq : (matZ2Q U.toMatrix)ᵀ * P * matZ2Q U.toMatrix = P := by
    have hq : (matZ2Q U.toMatrix)ᵀ * matZ2Q (listToMat6Z P4) * matZ2Q U.toMatrix = matZ2Q (listToMat6Z P4) := by
      rw [← matZ2Q_transpose, ← matZ2Q_mul, ← matZ2Q_mul, hP4_eq]
    rw [hP4, Matrix.mul_smul, Matrix.smul_mul] at hq
    ext i j
    have hij := congrFun (congrFun hq i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    linarith
  exact ⟨⟨Uinv.toMatrix, ha, hb⟩, hP_eq⟩

/-- Soundness of `checkDirWitnessList`: every ray `e` in `rays` equals `c * (e' - e_src)` with `c > 0`
and `e' ∈ E_set`! -/
theorem checkDirWitnessList_sound {P : Matrix (Fin 6) (Fin 6) ℚ} {P4 : List (List Int)}
    (hP4 : matZ2Q (listToMat6Z P4) = (4 : ℚ) • P)
    (orbW : List (List Int)) (orbU : List Nat)
    (hW21 : ∀ w ∈ orbW, w.length = 21) (hUpos : ∀ u ∈ orbU, 0 < u)
    (w_src : List Int) (hw_src21 : w_src.length = 21) (u_src : Nat) (hu_src : 0 < u_src)
    (rays : List (List Int)) (hR21 : ∀ r ∈ rays, r.length = 21)
    (wits : List DirWitnessData)
    (hchk : checkDirWitnessList P4 orbW orbU w_src u_src rays wits = true) :
    ∀ i : Fin rays.length, ∃ (j : Fin orbW.length) (U : Matrix (Fin 6) (Fin 6) ℤ) (c : ℝ),
      IsAut6 P U ∧ 0 < c ∧
      vecOfL (rays.getD i.val zero21L) =
        c • ((((orbU.getD j.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (orbW.getD j.val zero21L))) -
             (((u_src : ℝ))⁻¹ • vecOfL w_src)) := by
  unfold checkDirWitnessList at hchk
  cases hP4m : Mat6.ofList? P4 with
  | none => rw [hP4m] at hchk; simp at hchk
  | some P4m =>
    rw [hP4m] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨hP4sym, hnW_b⟩, hnU_b⟩, hlen_b⟩, hall⟩ := hchk
    have hnW1024 : orbW.length ≤ 1024 := Nat.le_of_ble_eq_true hnW_b
    have hnU1024 : orbU.length ≤ 1024 := Nat.le_of_ble_eq_true hnU_b
    have hlen : rays.length = wits.length := Nat.eq_of_beq_eq_true hlen_b
    intro i
    let e := rays.getD i.val zero21L
    let wit := wits.getD i.val ⟨0, [], [], 0, 0⟩
    have hzip_mem : (e, wit) ∈ List.zip rays wits := by
      have hlt_z : i.val < (List.zip rays wits).length := by rw [List.length_zip]; omega
      have hget : (List.zip rays wits)[i.val] = (e, wit) := by
        simp only [e, wit, List.getElem_zip, List.getD, List.getElem?_eq_getElem i.isLt,
          List.getElem?_eq_getElem (by omega : i.val < wits.length), Option.getD_some]
      rw [← hget]; exact List.getElem_mem hlt_z
    have hwi := hall (e, wit) hzip_mem
    simp only [Bool.and_eq_true] at hwi
    obtain ⟨⟨⟨⟨htgtW_b, htgtU_b⟩, hp_b⟩, hq_b⟩, hbody⟩ := hwi
    have htgtW : wit.tgt_orb < orbW.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htgtW_b)
    have htgtU : wit.tgt_orb < orbU.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htgtU_b)
    have hp_pos : (0 : ℝ) < (wit.p : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hp_b))
    have hq_pos : (0 : ℝ) < (wit.q : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hq_b))
    have hu_src_pos : (0 : ℝ) < (u_src : ℝ) := by exact_mod_cast hu_src
    have hu_tgt_mem : orbU.getD wit.tgt_orb 0 ∈ orbU := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htgtU]; exact List.getElem_mem htgtU
    have hu_tgt_pos : (0 : ℝ) < (orbU.getD wit.tgt_orb 0 : ℝ) := by exact_mod_cast (hUpos _ hu_tgt_mem)
    have hWm_get : (RTree.ofList (orbW.map Mat6.ofSym21?)).get none wit.tgt_orb =
        Mat6.ofSym21? (orbW.getD wit.tgt_orb zero21L) := by
      rw [RTree.ofList_get none _ (by simp [hnW1024]) (by simp [htgtW])]
      simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem htgtW, Option.map_some, Option.getD_some]
    have hUt_get : (RTree.ofList orbU).get 0 wit.tgt_orb = orbU.getD wit.tgt_orb 0 :=
      RTree.ofList_get 0 orbU hnU1024 htgtU
    rw [hWm_get] at hbody
    cases hUm : Mat6.ofList? wit.U_aut with
    | none => rw [hUm] at hbody; simp at hbody
    | some U =>
      cases hUim : Mat6.ofList? wit.U_aut_inv with
      | none => rw [hUm, hUim] at hbody; simp at hbody
      | some Uinv =>
        cases hWtm : Mat6.ofSym21? (orbW.getD wit.tgt_orb zero21L) with
        | none => rw [hUm, hUim, hWtm] at hbody; simp at hbody
        | some Wt =>
          rw [hUm, hUim, hWtm, hUt_get] at hbody
          simp only [Bool.and_eq_true] at hbody
          obtain ⟨⟨hUinv_b, hP4c_b⟩, hlin_b⟩ := hbody
          have hAut := isAut6_of_mat6 hP4 hP4m hP4sym hUinv_b hP4c_b
          let u_tgt := orbU.getD wit.tgt_orb 0
          let w_tgt := orbW.getD wit.tgt_orb zero21L
          have he21 : e.length = 21 := hR21 e (by
            dsimp only [e]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; exact List.getElem_mem i.isLt)
          refine ⟨⟨wit.tgt_orb, htgtW⟩, U.toMatrix,
            (wit.q : ℝ) * (u_src : ℝ) * (u_tgt : ℝ) / (wit.p : ℝ),
            hAut, by positivity, ?_⟩
          funext k
          have hk_eq := eqScaledLin21_sound _ _ _ _ _ _ hlin_b k.val (by omega)
          have hk_r := congrArg (Int.cast : Int → ℝ) hk_eq
          simp only [Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_natCast] at hk_r
          have hwm_k : ((Mat6.conjSym21 U.trans U Wt).getD k.val 0 : ℝ) =
              matAction21 U.toMatrix (vecOfL w_tgt) k := congrFun (Mat6.conjSym21_spec hWtm) k
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vecOfL] at hwm_k ⊢
          change ((e.getD k.val 0 : Int) : ℝ) = _
          rw [← hwm_k]
          have h1 : (wit.p : ℝ) * ((e.getD k.val 0 : Int) : ℝ) =
              (wit.q : ℝ) * (u_src : ℝ) * ((Mat6.conjSym21 U.trans U Wt).getD k.val 0 : ℝ) -
              (wit.q : ℝ) * (u_tgt : ℝ) * (w_src.getD k.val 0 : ℝ) := by linarith
          have hu_tgt_ne : ((orbU.getD wit.tgt_orb 0 : Nat) : ℝ) ≠ 0 := hu_tgt_pos.ne'
          dsimp only [u_tgt] at h1 ⊢
          field_simp [hp_pos.ne', hu_src_pos.ne', hu_tgt_ne]
          nlinarith only [h1, hu_src_pos, hu_tgt_pos]

/-- Soundness of `checkStabWitnessList`: identical to `checkDirWitnessList_sound`, inside `IsStab6`! -/
theorem checkStabWitnessList_sound {P : Matrix (Fin 6) (Fin 6) ℚ} {P4 : List (List Int)}
    (hP4 : matZ2Q (listToMat6Z P4) = (4 : ℚ) • P)
    (w_src : List Int) (hw_src21 : w_src.length = 21)
    (subD0 : List (List Int)) (subU1 : List Nat)
    (hD21 : ∀ w ∈ subD0, w.length = 21) (hU1pos : ∀ u ∈ subU1, 0 < u)
    (d0_src : List Int) (hd0_src21 : d0_src.length = 21) (u1_src : Nat) (hu1_src : 0 < u1_src)
    (rays : List (List Int)) (hR21 : ∀ r ∈ rays, r.length = 21)
    (wits : List DirWitnessData)
    (hchk : checkStabWitnessList P4 w_src subD0 subU1 d0_src u1_src rays wits = true) :
    ∀ i : Fin rays.length, ∃ (j : Fin subD0.length) (H : Matrix (Fin 6) (Fin 6) ℤ) (c : ℝ),
      IsStab6 P (listToSym6Z w_src) H ∧ 0 < c ∧
      vecOfL (rays.getD i.val zero21L) =
        c • ((((subU1.getD j.val 0 : ℝ))⁻¹ • matAction21 H (vecOfL (subD0.getD j.val zero21L))) -
             (((u1_src : ℝ))⁻¹ • vecOfL d0_src)) := by
  unfold checkStabWitnessList at hchk
  cases hP4m : Mat6.ofList? P4 with
  | none => rw [hP4m] at hchk; simp at hchk
  | some P4m =>
    cases hWm : Mat6.ofSym21? w_src with
    | none => rw [hP4m, hWm] at hchk; simp at hchk
    | some Wm =>
      rw [hP4m, hWm] at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      obtain ⟨⟨⟨⟨hP4sym, hnD_b⟩, hnU_b⟩, hlen_b⟩, hall⟩ := hchk
      have hnD1024 : subD0.length ≤ 1024 := Nat.le_of_ble_eq_true hnD_b
      have hnU1024 : subU1.length ≤ 1024 := Nat.le_of_ble_eq_true hnU_b
      have hlen : rays.length = wits.length := Nat.eq_of_beq_eq_true hlen_b
      intro i
      let e := rays.getD i.val zero21L
      let wit := wits.getD i.val ⟨0, [], [], 0, 0⟩
      have hzip_mem : (e, wit) ∈ List.zip rays wits := by
        have hlt_z : i.val < (List.zip rays wits).length := by rw [List.length_zip]; omega
        have hget : (List.zip rays wits)[i.val] = (e, wit) := by
          simp only [e, wit, List.getElem_zip, List.getD, List.getElem?_eq_getElem i.isLt,
            List.getElem?_eq_getElem (by omega : i.val < wits.length), Option.getD_some]
        rw [← hget]; exact List.getElem_mem hlt_z
      have hwi := hall (e, wit) hzip_mem
      simp only [Bool.and_eq_true] at hwi
      obtain ⟨⟨⟨⟨htgtW_b, htgtU_b⟩, hp_b⟩, hq_b⟩, hbody⟩ := hwi
      have htgtW : wit.tgt_orb < subD0.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htgtW_b)
      have htgtU : wit.tgt_orb < subU1.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htgtU_b)
      have hp_pos : (0 : ℝ) < (wit.p : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hp_b))
      have hq_pos : (0 : ℝ) < (wit.q : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hq_b))
      have hu1_src_pos : (0 : ℝ) < (u1_src : ℝ) := by exact_mod_cast hu1_src
      have hu1_tgt_mem : subU1.getD wit.tgt_orb 0 ∈ subU1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htgtU]; exact List.getElem_mem htgtU
      have hu1_tgt_pos : (0 : ℝ) < (subU1.getD wit.tgt_orb 0 : ℝ) := by exact_mod_cast (hU1pos _ hu1_tgt_mem)
      have hDm_get : (RTree.ofList (subD0.map Mat6.ofSym21?)).get none wit.tgt_orb =
          Mat6.ofSym21? (subD0.getD wit.tgt_orb zero21L) := by
        rw [RTree.ofList_get none _ (by simp [hnD1024]) (by simp [htgtW])]
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem htgtW, Option.map_some, Option.getD_some]
      have hUt_get : (RTree.ofList subU1).get 0 wit.tgt_orb = subU1.getD wit.tgt_orb 0 :=
        RTree.ofList_get 0 subU1 hnU1024 htgtU
      rw [hDm_get] at hbody
      cases hHm : Mat6.ofList? wit.U_aut with
      | none => rw [hHm] at hbody; simp at hbody
      | some H =>
        cases hHim : Mat6.ofList? wit.U_aut_inv with
        | none => rw [hHm, hHim] at hbody; simp at hbody
        | some Hinv =>
          cases hD0tm : Mat6.ofSym21? (subD0.getD wit.tgt_orb zero21L) with
          | none => rw [hHm, hHim, hD0tm] at hbody; simp at hbody
          | some D0t =>
            rw [hHm, hHim, hD0tm, hUt_get] at hbody
            simp only [Bool.and_eq_true] at hbody
            obtain ⟨⟨⟨hHinv_b, hP4c_b⟩, hWc_b⟩, hlin_b⟩ := hbody
            have hAut := isAut6_of_mat6 hP4 hP4m hP4sym hHinv_b hP4c_b
            have hWfix : H.toMatrixᵀ * listToSym6Z w_src * H.toMatrix = listToSym6Z w_src := by
              rw [Mat6.ofSym21?_sound hWm]
              exact Mat6.checkConjEq_sound (Mat6.ofSym21?_sym hWm) hWc_b
            have hStab : IsStab6 P (listToSym6Z w_src) H.toMatrix := ⟨hAut, hWfix⟩
            let u1_tgt := subU1.getD wit.tgt_orb 0
            let d0_tgt := subD0.getD wit.tgt_orb zero21L
            have he21 : e.length = 21 := hR21 e (by
              dsimp only [e]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; exact List.getElem_mem i.isLt)
            refine ⟨⟨wit.tgt_orb, htgtW⟩, H.toMatrix,
              (wit.q : ℝ) * (u1_src : ℝ) * (u1_tgt : ℝ) / (wit.p : ℝ),
              hStab, by positivity, ?_⟩
            funext k
            have hk_eq := eqScaledLin21_sound _ _ _ _ _ _ hlin_b k.val (by omega)
            have hk_r := congrArg (Int.cast : Int → ℝ) hk_eq
            simp only [Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_natCast] at hk_r
            have hdm_k : ((Mat6.conjSym21 H.trans H D0t).getD k.val 0 : ℝ) =
                matAction21 H.toMatrix (vecOfL d0_tgt) k := congrFun (Mat6.conjSym21_spec hD0tm) k
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vecOfL] at hdm_k ⊢
            change ((e.getD k.val 0 : Int) : ℝ) = _
            rw [← hdm_k]
            have h1 : (wit.p : ℝ) * ((e.getD k.val 0 : Int) : ℝ) =
                (wit.q : ℝ) * (u1_src : ℝ) * ((Mat6.conjSym21 H.trans H D0t).getD k.val 0 : ℝ) -
                (wit.q : ℝ) * (u1_tgt : ℝ) * (d0_src.getD k.val 0 : ℝ) := by linarith
            have hu1_tgt_ne : ((subU1.getD wit.tgt_orb 0 : Nat) : ℝ) ≠ 0 := hu1_tgt_pos.ne'
            dsimp only [u1_tgt] at h1 ⊢
            field_simp [hp_pos.ne', hu1_src_pos.ne', hu1_tgt_ne]
            nlinarith only [h1, hu1_src_pos, hu1_tgt_pos]

/-- Helper: if `d ∈ InCone rays` and each ray `r_i = c_i • (e'_i - e)` with `c_i ≥ 0` and `e'_i ∈ E`,
then `d = ∑_{e' ∈ E} w(e') • (e' - e)` with `w ≥ 0`! -/
theorem tangent_of_inCone_diffs {N K : Nat} (E : Finset (Fin N → ℝ)) (e : Fin N → ℝ)
    (rays : Fin K → (Fin N → ℝ))
    (hray : ∀ i : Fin K, ∃ e' ∈ E, ∃ s : ℝ, 0 ≤ s ∧ rays i = s • (e' - e))
    {d : Fin N → ℝ} (hd : InCone rays d) :
    ∃ w : (Fin N → ℝ) → ℝ, (∀ e' ∈ E, 0 ≤ w e') ∧ ∀ k, d k = ∑ e' ∈ E, w e' * (e' k - e k) := by
  classical
  obtain ⟨c, hc_nn, hd_eq⟩ := hd
  choose e' he'_mem s hs_nn hray_eq using hray
  refine ⟨fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin K => e' i = x), c i * s i,
    fun x _ => Finset.sum_nonneg fun i _ => mul_nonneg (hc_nn i) (hs_nn i), fun k => ?_⟩
  rw [hd_eq k]
  have h1 : ∑ i : Fin K, c i * rays i k = ∑ i : Fin K, (c i * s i) * (e' i k - e k) :=
    Finset.sum_congr rfl fun i _ => by rw [hray_eq i]; simp [Pi.smul_apply, Pi.sub_apply, mul_assoc]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := e') (t := E) (fun i _ => he'_mem i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => by
    have hix : e' i = x := (Finset.mem_filter.mp hi).2
    rw [hix]

/-- Depth-2 Local-to-Global Tangent-Cone Completeness!
Reduces the tangent cone at a high-valency vertex `e_src = (1/u_src) • w_src` (`E_6` orb 9 or `E_6*` orb 2)
to checking ONLY its `IsStab6` sub-orbit representatives via a second call to `local_to_global_polytope`! -/
theorem depth2_tangent_complete {P L Linv : Matrix (Fin 6) (Fin 6) ℚ} {D : Fin 6 → ℚ}
    (hUtdu : P = Lᵀ * Matrix.diagonal D * L) (hLinv : Linv * L = 1) (hDpos : ∀ i, 0 < D i)
    (vs : List (Fin 6 → ℤ)) (hvs_nd : vs.Nodup) (hvs_noNeg : ∀ v ∈ vs, ∀ w ∈ vs, v ≠ -w)
    (hAut_perm : ∀ U, IsAut6 P U → ∀ v ∈ vs, ∃ w ∈ vs, U.mulVec v = w ∨ U.mulVec v = -w)
    (E : Finset (Fin 21 → ℝ))
    {w_src : List Int} (hw_src21 : w_src.length = 21) (u_src : Nat) (hu_src : 0 < u_src)
    (hE_stab : ∀ e' ∈ E, ∀ H, IsStab6 P (listToSym6Z w_src) H → matAction21 H e' ∈ E)
    (actVs : List (Fin 6 → ℤ)) (hact_sub : ∀ v ∈ actVs, v ∈ vs)
    (hact_nd : actVs.Nodup)
    (hact_zero : ∀ v ∈ actVs, vdot (vecOfL w_src) (vecZ2R (ray21Z v)) = 0)
    (hact_iff : ∀ v ∈ vs, vdot (vecOfL w_src) (vecZ2R (ray21Z v)) = 0 → v ∈ actVs)
    -- Nullspace certificate: `vdot u d = 0 ∧ (∀ v ∈ actVs, vdot (ray21 v) d = 0) → d = 0`!
    (hnull : ∀ d : Fin 21 → ℝ, vdot (sumRays vs) d = 0 → (∀ v ∈ actVs, vdot d (vecZ2R (ray21Z v)) = 0) → d = 0)
    -- Sub-orbit representatives `subD0` with `u1_dot_d0 > 0`
    {M2 : Nat} (hM2 : 0 < M2)
    (subD0 : Fin M2 → (Fin 21 → ℝ)) (subU1 : Fin M2 → ℝ) (hsubU1_pos : ∀ m, 0 < subU1 m)
    (hsub_u0 : ∀ m, vdot (sumRays vs) (subD0 m) = 0)
    (hsub_u1 : ∀ m, vdot (sumRays actVs) (subD0 m) = subU1 m)
    (hsub_act : ∀ m, ∀ v ∈ actVs, 0 ≤ vdot (subD0 m) (vecZ2R (ray21Z v)))
    -- Each sub-orbit rep `subD0 m` is a positive multiple of `e'_m - e_src` (`e'_m ∈ E`)!
    (hsub_diff : ∀ m, ∃ e' ∈ E, ∃ s : ℝ, 0 ≤ s ∧ subD0 m = s • (e' - (((u_src : ℝ))⁻¹ • vecOfL w_src)))
    -- Tangent cone at each sub-orbit rep `subD0 m` is covered by `IsStab6` images of `subD0`!
    (hsub_loc : ∀ m, ∀ d' : Fin 21 → ℝ,
      vdot (sumRays vs) d' = 0 → vdot (sumRays actVs) d' = 0 →
      (∀ v ∈ actVs, vdot (subD0 m) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d' (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ m' : Fin M2, ∃ H, IsStab6 P (listToSym6Z w_src) H ∧
          x = (subU1 m')⁻¹ • matAction21 H (subD0 m')) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d' k = ∑ x ∈ S, c x * (x k - ((subU1 m)⁻¹ • subD0 m) k))
    {d : Fin 21 → ℝ}
    (hd_u : vdot (sumRays vs) d = 0)
    (hd_act : ∀ v ∈ actVs, 0 ≤ vdot d (vecZ2R (ray21Z v))) :
    ∃ w : (Fin 21 → ℝ) → ℝ, (∀ e' ∈ E, 0 ≤ w e') ∧
      ∀ k, d k = ∑ e' ∈ E, w e' * (e' k - (((u_src : ℝ))⁻¹ • vecOfL w_src) k) := by
  classical
  let e_src : Fin 21 → ℝ := ((u_src : ℝ))⁻¹ • vecOfL w_src
  let u := sumRays vs
  let u1 := sumRays actVs
  have hact_noNeg : ∀ v ∈ actVs, ∀ w ∈ actVs, v ≠ -w := fun v hv w hw => hvs_noNeg v (hact_sub v hv) w (hact_sub w hw)
  -- Every `H ∈ IsStab6` fixes `e_src` and permutes `±actVs`, hence preserves `u` and `u1`!
  have hStab_fix_w : ∀ H, IsStab6 P (listToSym6Z w_src) H → matAction21 H (vecOfL w_src) = vecOfL w_src := by
    intro H hH
    unfold matAction21
    rw [vec21ToSym6_vecOfL, ← matZ2R_transpose, ← matZ2R_mul, ← matZ2R_mul, hH.2, sym6ToVec21_listToSym6Z]
  have hStab_fix_e : ∀ H, IsStab6 P (listToSym6Z w_src) H → matAction21 H e_src = e_src := by
    intro H hH; dsimp only [e_src]; rw [matAction21_smul, hStab_fix_w H hH]
  have hStab_perm_act : ∀ H, IsStab6 P (listToSym6Z w_src) H →
      ∀ v ∈ actVs, ∃ w ∈ actVs, H.mulVec v = w ∨ H.mulVec v = -w := by
    intro H hH v hv
    obtain ⟨w, hw_vs, hHw⟩ := hAut_perm H hH.1 v (hact_sub v hv)
    have hw_zero : vdot (vecOfL w_src) (vecZ2R (ray21Z w)) = 0 := by
      have h1 := hact_zero v hv
      rw [← hStab_fix_w H hH, vdot_matAction21_ray'] at h1
      rcases hHw with hHw | hHw
      · rwa [hHw] at h1
      · rwa [hHw, ray21Z_neg] at h1
    exact ⟨w, hact_iff w hw_vs hw_zero, hHw⟩
  have hStab_u : ∀ H, IsStab6 P (listToSym6Z w_src) H → ∀ x, vdot u (matAction21 H x) = vdot u x := by
    intro H hH x; obtain ⟨⟨Hinv, ha, hb⟩, _⟩ := hH.1
    exact vdot_sumRays_invariant vs hvs_nd hvs_noNeg ha hb (hAut_perm H hH.1) x
  have hStab_u1 : ∀ H, IsStab6 P (listToSym6Z w_src) H → ∀ x, vdot u1 (matAction21 H x) = vdot u1 x := by
    intro H hH x; obtain ⟨⟨Hinv, ha, hb⟩, _⟩ := hH.1
    exact vdot_sumRays_invariant actVs hact_nd hact_noNeg ha hb (hStab_perm_act H hH) x
  -- Check `vdot u1 d`: either `0` (so `d = 0` by `hnull`) or `> 0` (apply `local_to_global_polytope`!)
  have hdu1_nn : 0 ≤ vdot u1 d := by
    rw [vdot_sumRays]
    exact List.sum_nonneg fun r hr => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      exact hd_act v hv
  by_cases hdu1_0 : vdot u1 d = 0
  · have hlist_zero : ∀ (l : List ℝ), (∀ r ∈ l, (0 : ℝ) ≤ r) → l.sum = 0 → ∀ r ∈ l, r = 0 := by
      intro l; induction l with
      | nil => intro _ _ r hr; cases hr
      | cons a as ih =>
        intro hnn hsum r hr
        have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
        have has : 0 ≤ as.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
        simp only [List.sum_cons] at hsum
        rcases List.mem_cons.mp hr with rfl | hr'
        · linarith
        · exact ih (fun x hx => hnn x (List.mem_cons_of_mem a hx)) (by linarith) r hr'
    have hall0 : ∀ v ∈ actVs, vdot d (vecZ2R (ray21Z v)) = 0 := by
      intro v hv
      rw [vdot_sumRays] at hdu1_0
      have hnonneg : ∀ r ∈ actVs.map (fun v => vdot d (vecZ2R (ray21Z v))), (0 : ℝ) ≤ r := fun r hr => by
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hr; exact hd_act v' hv'
      exact hlist_zero _ hnonneg hdu1_0 _ (List.mem_map_of_mem hv)
    have hd0 : d = 0 := hnull d hd_u hall0
    refine ⟨fun _ => 0, fun _ _ => le_rfl, fun k => by simp [hd0]⟩
  · have hdu1_pos : 0 < vdot u1 d := lt_of_le_of_ne hdu1_nn (Ne.symm hdu1_0)
    -- Build finite vertex set `E2` = `{ (subU1 m)⁻¹ • matAction21 H (subD0 m) | m : Fin M2, H ∈ IsStab6 }`!
    let stabSet : Finset (Matrix (Fin 6) (Fin 6) ℤ) :=
      (isStab6_finite hUtdu hLinv hDpos (W := listToSym6Z w_src)).toFinset
    have hmem_stab : ∀ H, H ∈ stabSet ↔ IsStab6 P (listToSym6Z w_src) H := fun H => Set.Finite.mem_toFinset _
    let mkVert : Fin M2 × Matrix (Fin 6) (Fin 6) ℤ → (Fin 21 → ℝ) :=
      fun p => (subU1 p.1)⁻¹ • matAction21 p.2 (subD0 p.1)
    let E2 : Finset (Fin 21 → ℝ) := (Finset.univ ×ˢ stabSet).image mkVert
    have hE2_ne : E2.Nonempty := ⟨mkVert (⟨0, hM2⟩, 1), Finset.mem_image_of_mem mkVert
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, (hmem_stab 1).mpr (isStab6_one P _)⟩)⟩
    -- Build inequality list `A` = `u`, `-u`, and `ray21Z v` for `v ∈ actVs`!
    let K2 : Nat := actVs.length + 2
    let A2 : Fin K2 → (Fin 21 → ℝ) := fun idx =>
      if h : idx.val < actVs.length then vecZ2R (ray21Z (actVs.getD idx.val 0))
      else if idx.val = actVs.length then u
      else -u
    have hA2_iff : ∀ y : Fin 21 → ℝ, (∀ idx : Fin K2, 0 ≤ vdot (A2 idx) y) ↔
        (vdot u y = 0 ∧ ∀ v ∈ actVs, 0 ≤ vdot y (vecZ2R (ray21Z v))) := by
      intro y; constructor
      · intro hA
        have hpos := hA ⟨actVs.length, by omega⟩
        have hneg := hA ⟨actVs.length + 1, by omega⟩
        simp only [A2, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hpos
        have hneg' : 0 ≤ vdot (-u) y := by
          have : ¬(actVs.length + 1 < actVs.length) := by omega
          have : actVs.length + 1 ≠ actVs.length := by omega
          simpa only [A2, *, ↓reduceDIte, ↓reduceIte] using hneg
        have hvu : vdot (-u) y = -vdot u y := by unfold vdot; simp [Finset.sum_neg_distrib]
        have hu0 : vdot u y = 0 := by linarith
        refine ⟨hu0, fun v hv => ?_⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        have hkA := hA ⟨k, by omega⟩
        simp only [A2, hk, ↓reduceDIte] at hkA
        rw [vdot_comm]
        simpa only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some] using hkA
      · rintro ⟨hu0, hact⟩ idx
        dsimp only [A2]
        split_ifs with h1 h2
        · rw [vdot_comm]
          have hv : actVs.getD idx.val 0 ∈ actVs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact List.getElem_mem h1
          exact hact _ hv
        · rw [hu0]
        · have : vdot (-u) y = -vdot u y := by unfold vdot; simp [Finset.sum_neg_distrib]
          rw [this, hu0, neg_zero]
    have hE2_in : ∀ x ∈ E2, vdot u1 x = 1 ∧ ∀ idx : Fin K2, 0 ≤ vdot (A2 idx) x := by
      intro x hx
      obtain ⟨⟨m, H⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      have hH : IsStab6 P (listToSym6Z w_src) H := (hmem_stab H).mp (Finset.mem_product.mp hp).2
      refine ⟨?_, (hA2_iff _).mpr ⟨?_, ?_⟩⟩
      · dsimp only [mkVert]; rw [vdot_smul_right, hStab_u1 H hH, hsub_u1 m, inv_mul_cancel₀ (hsubU1_pos m).ne']
      · dsimp only [mkVert]; rw [vdot_smul_right, hStab_u H hH, hsub_u0 m, mul_zero]
      · intro v hv
        dsimp only [mkVert]; rw [vdot_smul_left, vdot_matAction21_ray']
        obtain ⟨w, hw, hHw⟩ := hStab_perm_act H hH v hv
        refine mul_nonneg (inv_nonneg.mpr (hsubU1_pos m).le) ?_
        rcases hHw with hHw | hHw
        · rw [hHw]; exact hsub_act m w hw
        · rw [hHw, ray21Z_neg]; exact hsub_act m w hw
    have hE2_local : ∀ x ∈ E2, ∀ d' : Fin 21 → ℝ,
        vdot u1 d' = 0 → (∀ idx : Fin K2, vdot (A2 idx) x = 0 → 0 ≤ vdot (A2 idx) d') →
        ∃ c : (Fin 21 → ℝ) → ℝ, (∀ x' ∈ E2, 0 ≤ c x') ∧ ∀ k, d' k = ∑ x' ∈ E2, c x' * (x' k - x k) := by
      intro x hx d' hd'u1 hd'A
      obtain ⟨⟨m, H⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      have hH : IsStab6 P (listToSym6Z w_src) H := (hmem_stab H).mp (Finset.mem_product.mp hp).2
      obtain ⟨⟨Hinv, ha, hb⟩, _⟩ := hH.1
      have hHinv : IsStab6 P (listToSym6Z w_src) Hinv := isStab6_inv hH ha hb
      -- Check `vdot u d' = 0` (since both `u` and `-u` are active at `x`!)
      have hd'u : vdot u d' = 0 := by
        have hxu : vdot u (mkVert (m, H)) = 0 := ((hA2_iff _).mp (hE2_in _ hx).2).1
        have hp1 := hd'A ⟨actVs.length, by omega⟩ (by simp [A2, hxu])
        have hn1 := hd'A ⟨actVs.length + 1, by omega⟩ (by
          have h1 : ¬(actVs.length + 1 < actVs.length) := by omega
          have h2 : actVs.length + 1 ≠ actVs.length := by omega
          have hv : vdot (-u) (mkVert (m, H)) = -vdot u (mkVert (m, H)) := by unfold vdot; simp [Finset.sum_neg_distrib]
          simp [A2, h1, h2, hv, hxu])
        have h1 : ¬(actVs.length + 1 < actVs.length) := by omega
        have h2 : actVs.length + 1 ≠ actVs.length := by omega
        have hv : vdot (-u) d' = -vdot u d' := by unfold vdot; simp [Finset.sum_neg_distrib]
        simp only [A2, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hp1
        simp only [A2, h1, h2, ↓reduceDIte, ↓reduceIte, hv] at hn1
        linarith
      -- Pull `d'` back to `d0' = matAction21 Hinv d'` at representative `subD0 m`!
      let d0' : Fin 21 → ℝ := matAction21 Hinv d'
      have hd0'_u : vdot u d0' = 0 := by dsimp only [d0']; rw [hStab_u Hinv hHinv, hd'u]
      have hd0'_u1 : vdot u1 d0' = 0 := by dsimp only [d0']; rw [hStab_u1 Hinv hHinv, hd'u1]
      have hd0'_act : ∀ v ∈ actVs, vdot (subD0 m) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d0' (vecZ2R (ray21Z v)) := by
        intro v hv hv0
        obtain ⟨w, hw, hHinvw⟩ := hStab_perm_act Hinv hHinv v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hray_eq : ray21Z (Hinv.mulVec v) = ray21Z actVs[k] := by
          rcases hHinvw with h | h
          · rw [h]
          · rw [h, ray21Z_neg]
        have hx_zero : vdot (A2 ⟨k, by omega⟩) (mkVert (m, H)) = 0 := by
          simp only [A2, hk, ↓reduceDIte]
          rw [vdot_comm]; dsimp only [mkVert]
          rw [vdot_smul_left, vdot_matAction21_ray']
          have hget : actVs.getD k 0 = actVs[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
          rw [hget]
          have hH_back : ray21Z (H.mulVec actVs[k]) = ray21Z v := by
            rcases hHinvw with h | h
            · rw [← h, Matrix.mulVec_mulVec, ha, Matrix.one_mulVec]
            · have : H.mulVec actVs[k] = -v := by
                have := congrArg H.mulVec h; rw [Matrix.mulVec_mulVec, ha, Matrix.one_mulVec, Matrix.mulVec_neg] at this
                exact neg_eq_iff_eq_neg.mp this.symm
              rw [this, ray21Z_neg]
          rw [hH_back, hv0, mul_zero]
        have hd'_ge := hd'A ⟨k, by omega⟩ hx_zero
        simp only [A2, hk, ↓reduceDIte] at hd'_ge
        have hget : actVs.getD k 0 = actVs[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
        rw [hget, vdot_comm] at hd'_ge
        dsimp only [d0']; rw [vdot_matAction21_ray', hray_eq]; exact hd'_ge
      obtain ⟨c0, hc0_supp, hc0_nn, S0, hd0'_eq⟩ := hsub_loc m d0' hd0'_u hd0'_u1 hd0'_act
      -- Push forward by `H`: `d' = matAction21 H d0'`!
      have hd'_push : ∀ k, d' k = matAction21 H d0' k := fun k => by
        dsimp only [d0']; rw [← matAction21_mul, hb, matAction21_one]
      have hS0_sub : ∀ y ∈ S0, c0 y ≠ 0 → matAction21 H y ∈ E2 := by
        intro y _ hcne
        obtain ⟨m', H', hH', rfl⟩ := hc0_supp y hcne
        have hmem : mkVert (m', H' * H) ∈ E2 :=
          Finset.mem_image_of_mem mkVert (Finset.mem_product.mpr ⟨Finset.mem_univ m',
            (hmem_stab (H' * H)).mpr (isStab6_mul hH' hH)⟩)
        rw [matAction21_smul, ← matAction21_mul]
        exact hmem
      -- Push `S0` forward into `E2`!
      refine ⟨fun x' => ∑ y ∈ S0.filter (fun y => matAction21 H y = x'), c0 y,
        fun _ _ => Finset.sum_nonneg fun y _ => hc0_nn y, fun k => ?_⟩
      have hd0'_fun : d0' = ∑ y ∈ S0, c0 y • (y - (subU1 m)⁻¹ • subD0 m) := by
        funext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; exact hd0'_eq j
      have hpush_sum : ∀ (T : Finset (Fin 21 → ℝ)),
          matAction21 H (∑ y ∈ T, c0 y • (y - (subU1 m)⁻¹ • subD0 m)) =
          ∑ y ∈ T, c0 y • (matAction21 H y - mkVert (m, H)) := by
        intro T; induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have : matAction21 H 0 = 0 := by
            have := matAction21_smul H 0 0; simpa using this
          exact this
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, matAction21_add, ih, matAction21_smul, matAction21_sub,
            matAction21_smul]
      rw [hd'_push k, hd0'_fun, hpush_sum S0]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hfilt_zero : ∑ y ∈ S0, c0 y * (matAction21 H y k - mkVert (m, H) k) =
          ∑ y ∈ S0.filter (fun y => c0 y ≠ 0), c0 y * (matAction21 H y k - mkVert (m, H) k) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => by split_ifs with h <;> simp_all
      rw [hfilt_zero]
      rw [← Finset.sum_fiberwise_of_maps_to (g := matAction21 H) (t := E2) (fun y hy => by
        have := Finset.mem_filter.mp hy; exact hS0_sub y this.1 this.2)]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_mul]
      have hsame : ∑ y ∈ (S0.filter fun y => c0 y ≠ 0).filter (fun y => matAction21 H y = x'),
          c0 y * (matAction21 H y k - mkVert (m, H) k) =
          ∑ y ∈ S0.filter (fun y => matAction21 H y = x'), c0 y * (x' k - mkVert (m, H) k) := by
        rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hc : c0 y = 0 <;> by_cases hm : matAction21 H y = x' <;> simp [hc, hm]
      exact hsame
    -- Apply `local_to_global_polytope` to `d1 = (vdot u1 d)⁻¹ • d`!
    let d1 : Fin 21 → ℝ := (vdot u1 d)⁻¹ • d
    have hd1_mem : d1 ∈ convexHull ℝ (E2 : Set (Fin 21 → ℝ)) :=
      local_to_global_polytope u1 A2 E2 hE2_ne hE2_in hE2_local
        (by dsimp only [d1]; rw [vdot_smul_right, inv_mul_cancel₀ hdu1_pos.ne'])
        ((hA2_iff d1).mpr ⟨by dsimp only [d1]; rw [vdot_smul_right, hd_u, mul_zero],
          fun v hv => by dsimp only [d1]; rw [vdot_smul_left]; exact mul_nonneg (inv_nonneg.mpr hdu1_pos.le) (hd_act v hv)⟩)
    rw [Finset.convexHull_eq] at hd1_mem
    obtain ⟨lam, hlam_nn, hlam_sum1, hlam_eq⟩ := hd1_mem
    -- Every `x ∈ E2` is a nonnegative multiple of `e' - e_src` for some `e' ∈ E`!
    have hE2_diff : ∀ x ∈ E2, ∃ e' ∈ E, ∃ s : ℝ, 0 ≤ s ∧ x = s • (e' - e_src) := by
      intro x hx
      obtain ⟨⟨m, H⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      have hH : IsStab6 P (listToSym6Z w_src) H := (hmem_stab H).mp (Finset.mem_product.mp hp).2
      obtain ⟨e', he'_mem, s, hs_nn, hsub_eq⟩ := hsub_diff m
      refine ⟨matAction21 H e', hE_stab e' he'_mem H hH, (subU1 m)⁻¹ * s,
        mul_nonneg (inv_nonneg.mpr (hsubU1_pos m).le) hs_nn, ?_⟩
      dsimp only [mkVert]
      rw [hsub_eq, matAction21_smul, matAction21_sub, hStab_fix_e H hH, smul_smul]
    choose e_of he_of_mem s_of hs_of_nn hx_of_eq using hE2_diff
    have hd_eq : ∀ k, d k = ∑ x ∈ E2, (vdot u1 d * lam x) * x k := fun k => by
      have hcm := Finset.centerMass_eq_of_sum_1 E2 id hlam_sum1
      have hk := congrFun (hcm.symm.trans hlam_eq) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id, d1] at hk
      have hmul := congrArg (fun t => vdot u1 d * t) hk
      rw [← mul_assoc, mul_inv_cancel₀ hdu1_pos.ne', one_mul, Finset.mul_sum] at hmul
      rw [← hmul]; refine Finset.sum_congr rfl fun x _ => by ring
    refine ⟨fun e' => ∑ x ∈ E2.filter (fun x => if hx : x ∈ E2 then e_of x hx = e' else False),
        if hx : x ∈ E2 then vdot u1 d * lam x * s_of x hx else 0,
      fun _ _ => Finset.sum_nonneg fun x _ => by
        by_cases hx : x ∈ E2
        · simp only [hx, ↓reduceDIte]; exact mul_nonneg (mul_nonneg hdu1_pos.le (hlam_nn x hx)) (hs_of_nn x hx)
        · simp only [hx, ↓reduceDIte, le_rfl],
      fun k => ?_⟩
    rw [hd_eq k]
    have hrew : ∑ x ∈ E2, (vdot u1 d * lam x) * x k =
        ∑ x ∈ E2, (if hx : x ∈ E2 then vdot u1 d * lam x * s_of x hx else 0) *
          ((if hx : x ∈ E2 then e_of x hx else e_src) k - e_src k) :=
      Finset.sum_congr rfl fun x hx => by
        simp only [hx, ↓reduceDIte]
        have hxk := congrFun (hx_of_eq x hx) k
        rw [hxk]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hrew]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => if hx : x ∈ E2 then e_of x hx else e_src) (t := E)
      (fun x hx => by simp only [hx, ↓reduceDIte]; exact he_of_mem x hx)]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx, ↓reduceDIte]
    by_cases he : e_of x hx = e' <;> simp [he, e_src]

private theorem push_tangent_sum {N : Nat} (E S0 : Finset (Fin N → ℝ))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (c0 : (Fin N → ℝ) → ℝ) (e : Fin N → ℝ)
    (hc0_nn : ∀ y, 0 ≤ c0 y)
    (hmaps : ∀ y ∈ S0, c0 y ≠ 0 → g y ∈ E) :
    ∃ c : (Fin N → ℝ) → ℝ, (∀ e' ∈ E, 0 ≤ c e') ∧
      ∀ k, ∑ y ∈ S0, c0 y * (g y k - e k) = ∑ e' ∈ E, c e' * (e' k - e k) := by
  classical
  refine ⟨fun e' => ∑ y ∈ S0.filter (fun y => g y = e'), c0 y,
    fun _ _ => Finset.sum_nonneg fun y _ => hc0_nn y, fun k => ?_⟩
  have hfilt : ∑ y ∈ S0, c0 y * (g y k - e k) =
      ∑ y ∈ S0.filter (fun y => c0 y ≠ 0), c0 y * (g y k - e k) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => by split_ifs with h <;> simp_all
  rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := E) (fun y hy => by
    have := Finset.mem_filter.mp hy; exact hmaps y this.1 this.2)]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_mul, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hc : c0 y = 0 <;> by_cases hm : g y = e'
  · simp [hc, hm]
  · simp [hc, hm]
  · simp [hc, hm]
  · simp [hc, hm]

/-- Master Local-to-Global Theorem for a perfect form (`E_6` or `E_6*`)!
Given:
- `P = Lᵀ D L`, `Linv * L = 1`, `D > 0`, `vs` with `vᵀ P v = 1`, `vs.Nodup`, `no ±v` duplicates,
- `hAut_perm`: every `U ∈ IsAut6 P` permutes `±vs` (proved once via `cholesky_coord_bound` + finite box!),
- `hnull`: `∀ f, (∀ v ∈ vs, vdot f (ray21Z v) = 0) → f = 0` (proved once via `zero_of_checkA0Inv`!),
- `M` orbit representatives `orbW : Fin M → Fin 21 → ℝ` with `u_dot_w > 0`, `∀ v ∈ vs, 0 ≤ vdot (orbW j) (ray21 v)`,
  `0 ≤ vdot (matAction21 U (orbW j)) (yToVec21 Y)` for all `U ∈ IsAut6 P`,
  AND tangent-cone completeness at each orbit representative `j` (from either `checkDDMCert_sound` + `checkDirWitnessList_sound`
  OR `depth2_tangent_complete`!),
concludes `InCone (fun r : Fin vs.length => vecZ2R (ray21Z (vs.getD r.val 0))) (yToVec21 Y)`! -/
theorem l2g_form_inCone {P L Linv : Matrix (Fin 6) (Fin 6) ℚ} {D : Fin 6 → ℚ}
    (hUtdu : P = Lᵀ * Matrix.diagonal D * L) (hLinv : Linv * L = 1) (hDpos : ∀ i, 0 < D i)
    (hPsym : (matQ2R P)ᵀ = matQ2R P)
    (vs : List (Fin 6 → ℤ)) (hvs_nd : vs.Nodup) (hvs_noNeg : ∀ v ∈ vs, ∀ w ∈ vs, v ≠ -w)
    (hvs_P : ∀ v ∈ vs, quadVal (matQ2R P) (fun i => (v i : ℝ)) = 1)
    (hAut_perm : ∀ U, IsAut6 P U → ∀ v ∈ vs, ∃ w ∈ vs, U.mulVec v = w ∨ U.mulVec v = -w)
    (hnull : ∀ f : Fin 21 → ℝ, (∀ v ∈ vs, vdot f (vecZ2R (ray21Z v)) = 0) → f = 0)
    {M : Nat} (hM : 0 < M)
    (orbW : Fin M → (Fin 21 → ℝ)) (orbU : Fin M → ℝ) (horbU_pos : ∀ j, 0 < orbU j)
    (horb_u : ∀ j, vdot (sumRays vs) (orbW j) = orbU j)
    (horb_nn : ∀ j, ∀ v ∈ vs, 0 ≤ vdot (orbW j) (vecZ2R (ray21Z v)))
    {Y : Matrix (Fin 6) (Fin 6) ℝ} (hYsym : Yᵀ = Y) (hPY_pos : 0 < Matrix.trace (matQ2R P * Y))
    (horb_Y : ∀ j : Fin M, ∀ U, IsAut6 P U → 0 ≤ vdot (matAction21 U (orbW j)) (yToVec21 Y))
    -- Tangent-cone completeness at each of the `M` orbit representatives!
    (horb_loc : ∀ j : Fin M, ∀ d : Fin 21 → ℝ,
      vdot (sumRays vs) d = 0 →
      (∀ v ∈ vs, vdot (orbW j) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin M, ∃ U, IsAut6 P U ∧ x = (orbU j')⁻¹ • matAction21 U (orbW j')) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - ((orbU j)⁻¹ • orbW j) k)) :
    InCone (fun r : Fin vs.length => vecZ2R (ray21Z (vs.getD r.val 0))) (yToVec21 Y) := by
  classical
  let p : Fin 21 → ℝ := sym6ToVec21 (matQ2R P)
  have hp_ray : ∀ r : Fin vs.length, vdot p (vecZ2R (ray21Z (vs.getD r.val 0))) = 1 := fun r => by
    have hv : vs.getD r.val 0 ∈ vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.isLt]; exact List.getElem_mem r.isLt
    dsimp only [p]; rw [vdot_sym6_ray hPsym]; exact hvs_P _ hv
  have hpy_pos : 0 < vdot p (yToVec21 Y) := by
    dsimp only [p]; rw [vdot_sym6_y hPsym hYsym, ← trace_eq_double_sum _ _ hYsym]; exact hPY_pos
  apply cone_mem_of_dual_nonneg (fun r : Fin vs.length => vecZ2R (ray21Z (vs.getD r.val 0))) p hp_ray hpy_pos
  intro f hf_nn
  have hf_mem : ∀ v ∈ vs, 0 ≤ vdot f (vecZ2R (ray21Z v)) := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have := hf_nn ⟨k, hk⟩
    simpa only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some] using this
  let u := sumRays vs
  have hAut_u : ∀ U, IsAut6 P U → ∀ x, vdot u (matAction21 U x) = vdot u x := by
    intro U hU x; have ⟨⟨Uinv, ha, hb⟩, _⟩ := hU
    exact vdot_sumRays_invariant vs hvs_nd hvs_noNeg ha hb (hAut_perm U hU) x
  have hfu_nn : 0 ≤ vdot u f := by
    rw [vdot_sumRays]
    exact List.sum_nonneg fun r hr => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr; exact hf_mem v hv
  by_cases hfu0 : vdot u f = 0
  · have hlist_zero : ∀ (l : List ℝ), (∀ r ∈ l, (0 : ℝ) ≤ r) → l.sum = 0 → ∀ r ∈ l, r = 0 := by
      intro l; induction l with
      | nil => intro _ _ r hr; cases hr
      | cons a as ih =>
        intro hnn hsum r hr
        have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
        have has : 0 ≤ as.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
        simp only [List.sum_cons] at hsum
        rcases List.mem_cons.mp hr with rfl | hr'
        · linarith
        · exact ih (fun x hx => hnn x (List.mem_cons_of_mem a hx)) (by linarith) r hr'
    have hall0 : ∀ v ∈ vs, vdot f (vecZ2R (ray21Z v)) = 0 := by
      intro v hv
      rw [vdot_sumRays] at hfu0
      have hnonneg : ∀ r ∈ vs.map (fun v => vdot f (vecZ2R (ray21Z v))), (0 : ℝ) ≤ r := fun r hr => by
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hr; exact hf_mem v' hv'
      exact hlist_zero _ hnonneg hfu0 _ (List.mem_map_of_mem hv)
    have hf0 : f = 0 := hnull f hall0
    rw [hf0]; unfold vdot; simp
  · have hfu_pos : 0 < vdot u f := lt_of_le_of_ne hfu_nn (Ne.symm hfu0)
    -- Build finite polytope vertex set `E` = `{ (orbU j)⁻¹ • matAction21 U (orbW j) | j, U ∈ IsAut6 P }`!
    let autSet : Finset (Matrix (Fin 6) (Fin 6) ℤ) := (isAut6_finite hUtdu hLinv hDpos).toFinset
    have hmem_aut : ∀ U, U ∈ autSet ↔ IsAut6 P U := fun U => Set.Finite.mem_toFinset _
    let mkE : Fin M × Matrix (Fin 6) (Fin 6) ℤ → (Fin 21 → ℝ) :=
      fun q => (orbU q.1)⁻¹ • matAction21 q.2 (orbW q.1)
    let E : Finset (Fin 21 → ℝ) := (Finset.univ ×ˢ autSet).image mkE
    have hE_ne : E.Nonempty := ⟨mkE (⟨0, hM⟩, 1), Finset.mem_image_of_mem mkE
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, (hmem_aut 1).mpr (isAut6_one P)⟩)⟩
    let A : Fin vs.length → (Fin 21 → ℝ) := fun r => vecZ2R (ray21Z (vs.getD r.val 0))
    have hE_in : ∀ e ∈ E, vdot u e = 1 ∧ ∀ r : Fin vs.length, 0 ≤ vdot (A r) e := by
      intro e he
      obtain ⟨⟨j, U⟩, hp, rfl⟩ := Finset.mem_image.mp he
      have hU : IsAut6 P U := (hmem_aut U).mp (Finset.mem_product.mp hp).2
      refine ⟨?_, fun r => ?_⟩
      · dsimp only [mkE]; rw [vdot_smul_right, hAut_u U hU, horb_u j, inv_mul_cancel₀ (horbU_pos j).ne']
      · dsimp only [mkE, A]; rw [vdot_comm, vdot_smul_left, vdot_matAction21_ray']
        have hv : vs.getD r.val 0 ∈ vs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.isLt]; exact List.getElem_mem r.isLt
        obtain ⟨w, hw, hUw⟩ := hAut_perm U hU _ hv
        refine mul_nonneg (inv_nonneg.mpr (horbU_pos j).le) ?_
        rcases hUw with hUw | hUw
        · rw [hUw]; exact horb_nn j w hw
        · rw [hUw, ray21Z_neg]; exact horb_nn j w hw
    have hE_local : ∀ e ∈ E, ∀ d : Fin 21 → ℝ,
        vdot u d = 0 → (∀ r : Fin vs.length, vdot (A r) e = 0 → 0 ≤ vdot (A r) d) →
        ∃ c : (Fin 21 → ℝ) → ℝ, (∀ e' ∈ E, 0 ≤ c e') ∧ ∀ k, d k = ∑ e' ∈ E, c e' * (e' k - e k) := by
      intro e he d hdu hdA
      obtain ⟨⟨j, U⟩, hp, rfl⟩ := Finset.mem_image.mp he
      have hU : IsAut6 P U := (hmem_aut U).mp (Finset.mem_product.mp hp).2
      have ⟨⟨Uinv, ha, hb⟩, _⟩ := hU
      have hUinv : IsAut6 P Uinv := isAut6_inv hU ha hb
      let d0 : Fin 21 → ℝ := matAction21 Uinv d
      have hd0_u : vdot u d0 = 0 := by dsimp only [d0]; rw [hAut_u Uinv hUinv, hdu]
      have hd0_act : ∀ v ∈ vs, vdot (orbW j) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d0 (vecZ2R (ray21Z v)) := by
        intro v hv hv0
        obtain ⟨w, hw, hUw⟩ := hAut_perm Uinv hUinv v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hray_eq : ray21Z (Uinv.mulVec v) = ray21Z vs[k] := by
          rcases hUw with h | h
          · rw [h]
          · rw [h, ray21Z_neg]
        have he_zero : vdot (A ⟨k, hk⟩) (mkE (j, U)) = 0 := by
          dsimp only [A, mkE]; rw [vdot_comm, vdot_smul_left, vdot_matAction21_ray']
          have hget : vs.getD k 0 = vs[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
          rw [hget]
          have hU_back : ray21Z (U.mulVec vs[k]) = ray21Z v := by
            rcases hUw with h | h
            · rw [← h, Matrix.mulVec_mulVec, ha, Matrix.one_mulVec]
            · have : U.mulVec vs[k] = -v := by
                have := congrArg U.mulVec h; rw [Matrix.mulVec_mulVec, ha, Matrix.one_mulVec, Matrix.mulVec_neg] at this
                exact neg_eq_iff_eq_neg.mp this.symm
              rw [this, ray21Z_neg]
          rw [hU_back, hv0, mul_zero]
        have hd_ge := hdA ⟨k, hk⟩ he_zero
        dsimp only [A] at hd_ge
        have hget : vs.getD k 0 = vs[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
        rw [hget, vdot_comm] at hd_ge
        dsimp only [d0]; rw [vdot_matAction21_ray', hray_eq]; exact hd_ge
      obtain ⟨c0, hc0_supp, hc0_nn, S0, hd0_eq⟩ := horb_loc j d0 hd0_u hd0_act
      have hd_push : ∀ k, d k = matAction21 U d0 k := fun k => by
        dsimp only [d0]; rw [← matAction21_mul, hb, matAction21_one]
      have hS0_sub : ∀ y ∈ S0, c0 y ≠ 0 → matAction21 U y ∈ E := by
        intro y _ hcne
        obtain ⟨j', U', hU', rfl⟩ := hc0_supp y hcne
        have hmem : mkE (j', U' * U) ∈ E :=
          Finset.mem_image_of_mem mkE (Finset.mem_product.mpr ⟨Finset.mem_univ j',
            (hmem_aut (U' * U)).mpr (isAut6_mul hU' hU)⟩)
        rw [matAction21_smul, ← matAction21_mul]
        exact hmem
      have hd0_fun : d0 = ∑ y ∈ S0, c0 y • (y - (orbU j)⁻¹ • orbW j) := by
        funext m; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; exact hd0_eq m
      have hpush_sum : ∀ (T : Finset (Fin 21 → ℝ)),
          matAction21 U (∑ y ∈ T, c0 y • (y - (orbU j)⁻¹ • orbW j)) =
          ∑ y ∈ T, c0 y • (matAction21 U y - mkE (j, U)) := by
        intro T; induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have := matAction21_smul U 0 0; simpa using this
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, matAction21_add, ih, matAction21_smul, matAction21_sub,
            matAction21_smul]
      obtain ⟨c_out, hc_out_nn, hc_out_eq⟩ := push_tangent_sum E S0 (matAction21 U) c0 (mkE (j, U)) hc0_nn hS0_sub
      refine ⟨c_out, hc_out_nn, fun k => ?_⟩
      rw [hd_push k, hd0_fun, hpush_sum S0]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact hc_out_eq k
    -- Apply `local_to_global_polytope` to `x = (vdot u f)⁻¹ • f`!
    let x : Fin 21 → ℝ := (vdot u f)⁻¹ • f
    have hx_mem : x ∈ convexHull ℝ (E : Set (Fin 21 → ℝ)) :=
      local_to_global_polytope u A E hE_ne hE_in hE_local
        (by dsimp only [x]; rw [vdot_smul_right, inv_mul_cancel₀ hfu_pos.ne'])
        (fun r => by dsimp only [x, A]; rw [vdot_comm, vdot_smul_left]; exact mul_nonneg (inv_nonneg.mpr hfu_pos.le) (hf_nn r))
    rw [Finset.convexHull_eq] at hx_mem
    obtain ⟨w, hw_nn, hw_sum1, hw_eq⟩ := hx_mem
    have hcm := Finset.centerMass_eq_of_sum_1 E id hw_sum1
    have hx_eq : x = ∑ e ∈ E, w e • e := (hcm.symm.trans hw_eq).symm
    have hxY_nn : 0 ≤ vdot x (yToVec21 Y) := by
      rw [hx_eq]
      have hdot_sum : vdot (∑ e ∈ E, w e • e) (yToVec21 Y) = ∑ e ∈ E, w e * vdot e (yToVec21 Y) := by
        unfold vdot; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot_sum]
      refine Finset.sum_nonneg fun e he => mul_nonneg (hw_nn e he) ?_
      obtain ⟨⟨j, U⟩, hp, rfl⟩ := Finset.mem_image.mp he
      have hU : IsAut6 P U := (hmem_aut U).mp (Finset.mem_product.mp hp).2
      dsimp only [mkE]; rw [vdot_smul_left]
      exact mul_nonneg (inv_nonneg.mpr (horbU_pos j).le) (horb_Y j U hU)
    have hf_eq : f = vdot u f • x := by dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ hfu_pos.ne', one_smul]
    rw [hf_eq, vdot_smul_left]
    exact mul_nonneg hfu_pos.le hxY_nn

/-! ## Section 5: Exact Closed-Form `K_6` Edge-Weight Lemma (for `D_6`!) -/

/-- Exact closed-form `K_6` edge-weight lemma:
given `s : Fin 6 → ℝ` with `s i ≥ 0` and `2 * s i ≤ ∑ k, s k`, produces symmetric nonnegative
edge weights `w : Fin 6 → Fin 6 → ℝ` with `w i i = 0` and `∑ j, w i j = s i / 2`! -/
theorem k6_edge_weights (s : Fin 6 → ℝ) (hnn : ∀ i, 0 ≤ s i) (hdom : ∀ i, 2 * s i ≤ ∑ k : Fin 6, s k) :
    ∃ w : Fin 6 → Fin 6 → ℝ,
      (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j : Fin 6, w i j = s i / 2) := by
  have hsorted : ∀ a : Fin 6 → ℝ,
      (∀ i, 0 ≤ a i) → a 0 ≤ a 1 → a 1 ≤ a 2 → a 2 ≤ a 3 → a 3 ≤ a 4 → a 4 ≤ a 5 →
      a 5 ≤ a 0 + a 1 + a 2 + a 3 + a 4 →
      ∃ w : Fin 6 → Fin 6 → ℝ,
        (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
        (∀ i, ∑ j : Fin 6, w i j = a i / 2) := by
    intro a ha h01 h12 h23 h34 h45 h5le
    have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2; have ha3 := ha 3; have ha4 := ha 4; have ha5 := ha 5
    have hk5 : ∀ b : Fin 5 → ℝ,
        (∀ i, 0 ≤ b i) → b 0 ≤ b 1 → b 1 ≤ b 2 → b 2 ≤ b 3 → b 3 ≤ b 4 →
        b 4 ≤ b 0 + b 1 + b 2 + b 3 →
        ∃ w : Fin 5 → Fin 5 → ℝ,
          (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
          (∀ i, ∑ j : Fin 5, w i j = b i / 2) := by
      intro b hb hb01 hb12 hb23 hb34 hb4le
      have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3; have hb4 := hb 4
      by_cases hbig : b 0 + b 1 + b 2 ≤ b 3 + b 4
      · let S3 : ℝ := b 0 + b 1 + b 2
        let e34 : ℝ := (b 3 + b 4 - S3) / 4
        let r3 : ℝ := (b 3 - b 4 + S3) / 4
        let r4 : ℝ := (b 4 - b 3 + S3) / 4
        by_cases hS0 : S3 = 0
        · have hz0 : b 0 = 0 := by dsimp only [S3] at hS0; linarith
          have hz1 : b 1 = 0 := by dsimp only [S3] at hS0; linarith
          have hz2 : b 2 = 0 := by dsimp only [S3] at hS0; linarith
          have h34eq : b 3 = b 4 := by linarith
          let w : Fin 5 → Fin 5 → ℝ := fun i j =>
            if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then b 3 / 2 else 0
          refine ⟨w, fun i j => by fin_cases i <;> fin_cases j <;> simp [w],
            fun i => by fin_cases i <;> simp [w],
            fun i j => by fin_cases i <;> fin_cases j <;> simp [w] <;> linarith,
            fun i => by fin_cases i <;> simp [w, Fin.sum_univ_five, hz0, hz1, hz2, h34eq]⟩
        · have hSpos : 0 < S3 := lt_of_le_of_ne (by dsimp only [S3]; linarith) (Ne.symm hS0)
          have hr3_nn : 0 ≤ r3 := by dsimp only [r3, S3]; linarith
          have hr4_nn : 0 ≤ r4 := by dsimp only [r4, S3]; linarith
          have he34_nn : 0 ≤ e34 := by dsimp only [e34, S3]; linarith
          let w : Fin 5 → Fin 5 → ℝ := fun i j =>
            if i = j then 0
            else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then e34
            else if i = 3 ∧ j ≠ 4 then (b j / S3) * r3
            else if j = 3 ∧ i ≠ 4 then (b i / S3) * r3
            else if i = 4 ∧ j ≠ 3 then (b j / S3) * r4
            else if j = 4 ∧ i ≠ 3 then (b i / S3) * r4
            else 0
          refine ⟨w, ?_, fun i => by simp [w], ?_, ?_⟩
          · intro i j; fin_cases i <;> fin_cases j <;> simp [w]
          · intro i j; fin_cases i <;> fin_cases j <;> simp [w] <;>
              first | exact he34_nn | exact mul_nonneg (div_nonneg (by linarith) hSpos.le) (by linarith)
          · intro i; fin_cases i <;> simp [Fin.sum_univ_five, w] <;>
              (dsimp only [e34, r3, r4, S3] at hSpos ⊢; field_simp [hSpos.ne']; ring)
      · push_neg at hbig
        let S4 : ℝ := b 0 + b 1 + b 2 + b 3
        have hS4pos : 0 < S4 := by dsimp only [S4]; linarith
        have hfac_nn : 0 ≤ 1 - b 4 / S4 := by rw [sub_nonneg, div_le_one hS4pos]; dsimp only [S4]; linarith
        let fac : ℝ := 1 - b 4 / S4
        let c0 : ℝ := fac * b 0; let c1 : ℝ := fac * b 1; let c2 : ℝ := fac * b 2; let c3 : ℝ := fac * b 3
        have hce23 : 0 ≤ c2 + c3 - (c0 + c1) := by dsimp only [c0, c1, c2, c3]; nlinarith
        have hcr2 : 0 ≤ c2 - c3 + (c0 + c1) := by dsimp only [c0, c1, c2, c3]; nlinarith
        have hcr3 : 0 ≤ c3 - c2 + (c0 + c1) := by dsimp only [c0, c1, c2, c3]; nlinarith
        let S2 : ℝ := c0 + c1
        let e23 : ℝ := (c2 + c3 - S2) / 4
        let r2 : ℝ := (c2 - c3 + S2) / 4
        let r3 : ℝ := (c3 - c2 + S2) / 4
        have hb01_pos : 0 < b 0 + b 1 := by linarith
        let w : Fin 5 → Fin 5 → ℝ := fun i j =>
          if i = j then 0
          else if i = 4 then (b j / S4) * (b 4 / 2)
          else if j = 4 then (b i / S4) * (b 4 / 2)
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then e23
          else if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then (b 0 / (b 0 + b 1)) * r2
          else if (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (b 1 / (b 0 + b 1)) * r2
          else if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then (b 0 / (b 0 + b 1)) * r3
          else if (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then (b 1 / (b 0 + b 1)) * r3
          else 0
        refine ⟨w, ?_, fun i => by simp [w], ?_, ?_⟩
        · intro i j; fin_cases i <;> fin_cases j <;> simp [w]
        · intro i j; fin_cases i <;> fin_cases j <;> simp [w] <;>
            first
              | exact div_nonneg hce23 (by norm_num)
              | exact mul_nonneg (div_nonneg (by linarith) hb01_pos.le) (div_nonneg hcr2 (by norm_num))
              | exact mul_nonneg (div_nonneg (by linarith) hb01_pos.le) (div_nonneg hcr3 (by norm_num))
              | exact mul_nonneg (div_nonneg (by linarith) hS4pos.le) (by linarith)
        · intro i; fin_cases i <;> simp [Fin.sum_univ_five, w] <;>
            (dsimp only [e23, r2, r3, S2, c0, c1, c2, c3, fac, S4] at hb01_pos hS4pos ⊢; field_simp [hb01_pos.ne', hS4pos.ne']; try ring)
    by_cases hbig : a 0 + a 1 + a 2 + a 3 ≤ a 4 + a 5
    · let S4 : ℝ := a 0 + a 1 + a 2 + a 3
      let e45 : ℝ := (a 4 + a 5 - S4) / 4
      let r4 : ℝ := (a 4 - a 5 + S4) / 4
      let r5 : ℝ := (a 5 - a 4 + S4) / 4
      by_cases hS0 : S4 = 0
      · have hz0 : a 0 = 0 := by dsimp only [S4] at hS0; linarith
        have hz1 : a 1 = 0 := by dsimp only [S4] at hS0; linarith
        have hz2 : a 2 = 0 := by dsimp only [S4] at hS0; linarith
        have hz3 : a 3 = 0 := by dsimp only [S4] at hS0; linarith
        have h45eq : a 4 = a 5 := by linarith
        let w : Fin 6 → Fin 6 → ℝ := fun i j => if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then a 4 / 2 else 0
        refine ⟨w, fun i j => by fin_cases i <;> fin_cases j <;> simp [w],
          fun i => by fin_cases i <;> simp [w],
          fun i j => by fin_cases i <;> fin_cases j <;> simp [w] <;> linarith,
          fun i => by fin_cases i <;> simp [w, Fin.sum_univ_six, hz0, hz1, hz2, hz3, h45eq]⟩
      · have hSpos : 0 < S4 := lt_of_le_of_ne (by dsimp only [S4]; linarith) (Ne.symm hS0)
        have he45_nn : 0 ≤ e45 := by dsimp only [e45, S4]; linarith
        have hr4_nn : 0 ≤ r4 := by dsimp only [r4, S4]; linarith
        have hr5_nn : 0 ≤ r5 := by dsimp only [r5, S4]; linarith
        let w : Fin 6 → Fin 6 → ℝ := fun i j =>
          if i = j then 0
          else if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then e45
          else if i = 4 ∧ j ≠ 5 then (a j / S4) * r4
          else if j = 4 ∧ i ≠ 5 then (a i / S4) * r4
          else if i = 5 ∧ j ≠ 4 then (a j / S4) * r5
          else if j = 5 ∧ i ≠ 4 then (a i / S4) * r5
          else 0
        refine ⟨w, ?_, fun i => by simp [w], ?_, ?_⟩
        · intro i j; fin_cases i <;> fin_cases j <;> simp [w]
        · intro i j; fin_cases i <;> fin_cases j <;> simp [w] <;>
            first | exact he45_nn | exact mul_nonneg (div_nonneg (by linarith) hSpos.le) (by linarith)
        · intro i; fin_cases i <;> simp [Fin.sum_univ_six, w] <;>
            (dsimp only [e45, r4, r5, S4] at hSpos ⊢; field_simp [hSpos.ne']; ring)
    · push_neg at hbig
      let S5 : ℝ := a 0 + a 1 + a 2 + a 3 + a 4
      have hS5pos : 0 < S5 := by dsimp only [S5]; linarith
      have hfac_nn : 0 ≤ 1 - a 5 / S5 := by rw [sub_nonneg, div_le_one hS5pos]; dsimp only [S5]; linarith
      let fac : ℝ := 1 - a 5 / S5
      let b : Fin 5 → ℝ := fun i => fac * a ⟨i.val, by omega⟩
      obtain ⟨w5, hw5_sym, hw5_diag, hw5_nn, hw5_sum⟩ := hk5 b
        (fun i => mul_nonneg hfac_nn (ha _))
        (mul_le_mul_of_nonneg_left h01 hfac_nn) (mul_le_mul_of_nonneg_left h12 hfac_nn)
        (mul_le_mul_of_nonneg_left h23 hfac_nn) (mul_le_mul_of_nonneg_left h34 hfac_nn)
        (by
          have h4 : a 4 ≤ a 0 + a 1 + a 2 + a 3 := by linarith
          change fac * a 4 ≤ fac * a 0 + fac * a 1 + fac * a 2 + fac * a 3
          nlinarith [hfac_nn])
      let w : Fin 6 → Fin 6 → ℝ := fun i j =>
        if i = j then 0
        else if hi : i.val < 5 then
          if hj : j.val < 5 then w5 ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else (a i / S5) * (a 5 / 2)
        else (a j / S5) * (a 5 / 2)
      refine ⟨w, ?_, fun i => by simp [w], ?_, ?_⟩
      · intro i j; dsimp only [w]
        by_cases hij : i = j
        · simp [hij]
        · rw [if_neg hij, if_neg (Ne.symm hij)]
          by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
          · simp only [hi, hj, ↓reduceDIte]; exact hw5_sym _ _
          · simp only [hi, hj, ↓reduceDIte]
          · simp only [hi, hj, ↓reduceDIte]
          · exfalso; exact hij (Fin.ext (by omega))
      · intro i j; dsimp only [w]
        split_ifs with h1 h2 h3
        · exact le_rfl
        · exact hw5_nn _ _
        · exact mul_nonneg (div_nonneg (ha i) hS5pos.le) (by linarith)
        · exact mul_nonneg (div_nonneg (ha j) hS5pos.le) (by linarith)
      · intro i
        by_cases hi : i.val < 5
        · have hsum_split : ∑ j : Fin 6, w i j =
              (∑ j : Fin 5, w5 ⟨i.val, hi⟩ j) + (a i / S5) * (a 5 / 2) := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [w]
              by_cases hij : i = j.castSucc
              · subst hij; simp only [↓reduceIte]
                rw [show (⟨(j.castSucc : Fin 6).val, hi⟩ : Fin 5) = j from Fin.ext rfl, hw5_diag j]
              · have hj5 : (j.castSucc : Fin 6).val < 5 := j.isLt
                simp only [hij, hi, hj5, ↓reduceIte, ↓reduceDIte]; rfl
            · dsimp only [w]
              have hne : i ≠ Fin.last 5 := fun h => by have := congrArg Fin.val h; simp at this; omega
              have h5 : ¬((Fin.last 5 : Fin 6).val < 5) := by simp
              simp only [hne, hi, h5, ↓reduceIte, ↓reduceDIte]
          rw [hsum_split, hw5_sum ⟨i.val, hi⟩]
          dsimp only [b, fac, S5] at hS5pos ⊢; field_simp [hS5pos.ne']; try ring
        · have hi5 : i = 5 := Fin.ext (by omega)
          subst hi5
          rw [Fin.sum_univ_six]
          simp [w]
          dsimp only [S5] at hS5pos ⊢; field_simp [hS5pos.ne']; try ring
  let σ := Tuple.sort s
  let a : Fin 6 → ℝ := s ∘ σ
  have hmono : Monotone a := Tuple.monotone_sort s
  have hsum_eq : ∑ k : Fin 6, a k = ∑ k : Fin 6, s k := Equiv.sum_comp σ s
  have ha5 : a 5 ≤ a 0 + a 1 + a 2 + a 3 + a 4 := by
    have h1 := hdom (σ 5)
    rw [← hsum_eq, Fin.sum_univ_six] at h1
    change 2 * a 5 ≤ _ at h1; linarith
  obtain ⟨wa, hwa_sym, hwa_diag, hwa_nn, hwa_sum⟩ := hsorted a (fun i => hnn (σ i))
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) ha5
  refine ⟨fun i j => wa (σ.symm i) (σ.symm j),
    fun i j => hwa_sym _ _, fun i => hwa_diag _, fun i j => hwa_nn _ _, fun i => ?_⟩
  have hcomp := Equiv.sum_comp σ.symm (fun k => wa (σ.symm i) k)
  rw [hcomp, hwa_sum (σ.symm i)]
  simp [a]

#print axioms exists_voronoi_min
#print axioms det_ge_of_cone_decomp
#print axioms cone_mem_of_dual_nonneg
#print axioms local_to_global_polytope
#print axioms ddm_step_subset
#print axioms checkDDMCert_sound
#print axioms zero_of_checkA0Inv
#print axioms checkDirWitnessList_sound
#print axioms checkStabWitnessList_sound
#print axioms depth2_tangent_complete
#print axioms l2g_form_inCone
#print axioms k6_edge_weights

end HermiteSVP.Bkz.VoronoiExact6Engine
