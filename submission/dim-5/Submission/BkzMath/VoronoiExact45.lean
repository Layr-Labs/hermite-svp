import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Exact Voronoi Perfect-Form Proofs of Korkine–Zolotarev's Constants (`d = 4, 5`)

Proves:
- `exactHermite_4`: `γ_4^4 ≤ 4` (`γ_4² ≤ √2`, attained by `D_4`),
- `exactHermite_5`: `γ_5^5 ≤ 8` (`γ_5² ≤ 8^(1/5) ≈ 1.51571657`, attained by `D_5`, Korkine–Zolotarev 1877!).

Method (100% elementary linear algebra + Hadamard AM–GM + closed-form `D_d` Voronoi graph):
1. Scale `R` so the shortest nonzero lattice vector has squared norm `1` (`vᵀ G v ≥ 1` for all `v ≠ 0`).
2. Minimize `tr(Uᵀ P_k U X)` (with `X = G⁻¹`) over the finite set of perfect forms `P_k` and `U ∈ GL_d(ℤ)`
   (global minimum exists by Frobenius-norm coercivity + `Finset.exists_min_image`).
3. At the minimizer `(k_0, U_0)`, set `Y = U_0 X U_0ᵀ` and `H = (U_0⁻¹)ᵀ G U_0⁻¹`:
   - On simplicial forms (`A_4`, `A_5`, `A_5^3`), all `N = d(d+1)/2` facet transitions map to `D_d` with `ρ = 1`,
     giving `λ_j = tr(F_j Y) ≥ 0` and `Y = ∑_j λ_j (v_j v_jᵀ)`.
   - On `D_d`, signed-permutation invariance + the `3` (`d=4`) or `4` (`d=5`) facet orbits give `s_i ≥ 0`
     and `2 s_i ≤ ∑_k s_k` for `s_i = (Y_e)_ii - ∑_{j≠i} |(Y_e)_ij|`; our closed-form `K_4`/`K_5` edge-weight
     lemma then expresses `Y = ∑_{i<j} (λ⁺ v⁺ (v⁺)ᵀ + λ⁻ v⁻ (v⁻)ᵀ)` over the `D_d` roots!
4. Then `tr(P_{k_0} Y) = ∑ λ ≤ ∑ λ (vᵀ H v) = tr(H Y) = d`, and Hadamard + AM–GM on `diag(√D) L U_0 R⁻¹`
   gives `det(P_{k_0}) / det(G) ≤ (tr(P_{k_0} Y) / d)^d ≤ 1`, hence `det(G) ≥ det(P_{k_0}) ≥ 1 / γ_d^d`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

namespace HermiteSVP.Bkz.VoronoiExact45

open scoped BigOperators Matrix RealInnerProductSpace
open InnerProductSpace

/-! ## Section 1: Generic Matrix, Frobenius, Hadamard AM–GM, & Finite-Minimization Engine -/

abbrev matQ2R {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Rat.cast : ℚ → ℝ)

abbrev matZ2R {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Int.cast : ℤ → ℝ)

abbrev matZ2Q {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  A.map (Int.cast : ℤ → ℚ)

private theorem matQ2R_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℚ) :
    matQ2R (A * B) = matQ2R A * matQ2R B := by
  ext i j; simp [matQ2R, Matrix.mul_apply]

private theorem matQ2R_one {d : Nat} : matQ2R (1 : Matrix (Fin d) (Fin d) ℚ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matQ2R, Matrix.one_apply, h]

private theorem matQ2R_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℚ) :
    matQ2R Aᵀ = (matQ2R A)ᵀ := by
  ext i j; simp [matQ2R]

private theorem matQ2R_diagonal {d : Nat} (v : Fin d → ℚ) :
    matQ2R (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : ℝ)) := by
  ext i j; by_cases h : i = j <;> simp [matQ2R, Matrix.diagonal_apply, h]

private theorem matQ2R_matZ2Q {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) :
    matQ2R (matZ2Q A) = matZ2R A := by
  ext i j; simp [matQ2R, matZ2Q, matZ2R]

private theorem matZ2R_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℤ) :
    matZ2R (A * B) = matZ2R A * matZ2R B := by
  ext i j; simp [matZ2R, Matrix.mul_apply]

private theorem matZ2R_one {d : Nat} : matZ2R (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j; simp [matZ2R, Matrix.one_apply]

private theorem matZ2Q_mul {d : Nat} (A B : Matrix (Fin d) (Fin d) ℤ) :
    matZ2Q (A * B) = matZ2Q A * matZ2Q B := by
  ext i j; simp [matZ2Q, Matrix.mul_apply]

private theorem matZ2Q_one {d : Nat} : matZ2Q (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j; simp [matZ2Q, Matrix.one_apply]

private theorem matZ2Q_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℤ) :
    matZ2Q Aᵀ = (matZ2Q A)ᵀ := by
  ext i j; simp [matZ2Q]

private theorem matZ2Q_inj {d : Nat} {A B : Matrix (Fin d) (Fin d) ℤ}
    (h : matZ2Q A = matZ2Q B) : A = B := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [matZ2Q, Matrix.map_apply] at hij
  exact Int.cast_injective hij

private def frobSq {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

private theorem frobSq_nonneg {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSq_eq_trace_mul_transpose {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq A = Matrix.trace (Aᵀ * A) := by
  unfold frobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem frobSq_mul_le {d : Nat} (A B : Matrix (Fin d) (Fin d) ℝ) :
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

private theorem entry_sq_le_frobSq {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (A i j) ^ 2 ≤ frobSq A := by
  unfold frobSq
  have h1 : (A i j) ^ 2 ≤ ∑ j' : Fin d, (A i j') ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem vec_norm_sq_le_frob_mul {d : Nat} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, (A.mulVec v i) ^ 2 ≤ frobSq A * ∑ j : Fin d, (v j) ^ 2 := by
  unfold frobSq
  calc ∑ i : Fin d, (A.mulVec v i) ^ 2
      ≤ ∑ i : Fin d, (∑ j : Fin d, (A i j) ^ 2) * (∑ j : Fin d, (v j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    _ = (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ∑ j : Fin d, (v j) ^ 2 := by
        rw [← Finset.sum_mul]

/-- Hadamard inequality + AM–GM: for any `M : Matrix (Fin d) (Fin d) ℝ` (`0 < d`),
`(M.det)^2 ≤ (frobSq M / d)^d`! Zero spectral theorem, proved in 25 lines via `gramSchmidtOrthonormalBasis`! -/
private theorem det_sq_le_frobSq_div_pow {d : Nat} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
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

/-- Core 5-line Voronoi AM–GM determinant lower bound! -/
private theorem det_ge_of_cone_decomp {d : Nat} (hd : 0 < d)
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
    (pow_le_one₀ (div_nonneg htr_nn (by positivity)) hdiv_le1)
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

/-- Existence of a nonzero shortest integer lattice vector for any invertible `R : Matrix (Fin d) (Fin d) ℝ`! -/
private theorem exists_shortest_int_vec {d : Nat} (hd : 0 < d)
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
      have hj_int : -K ≤ v j ∧ v j ≤ K := by
        have h := abs_le.mp hj_abs
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      exact hj_int
    exact hv0_min v hv_mem
  · push_neg at hleB
    exact (hv0_min e0 he0_mem).trans hleB.le

/-- Existence of global minimizer `(k_0, U_0)` of `tr(Uᵀ P_k U (Q Qᵀ))` over `Fin M × GL_d(ℤ)`! -/
private theorem exists_voronoi_min {d M : Nat} (hM : 0 < M)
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
  have hB_nn : 0 ≤ B := by
    have h1 := hcoerc ⟨0, hM⟩ 1
    have hC_pos : 0 < C_coerc := by
      dsimp only [C_coerc]; linarith [Finset.sum_nonneg (s := Finset.univ) (f := cInv) (fun k _ => mul_nonneg (frobSq_nonneg _) (frobSq_nonneg _))]
    have h0 := frobSq_nonneg (matZ2R (1 : Matrix (Fin d) (Fin d) ℤ))
    nlinarith only [h1, hC_pos, h0]
  let K : ℤ := Int.ceil (C_coerc * B + 1) + 1
  have hK_pos : 1 ≤ K := by
    have hC_pos : 0 < C_coerc := by
      dsimp only [C_coerc]; linarith [Finset.sum_nonneg (s := Finset.univ) (f := cInv) (fun k _ => mul_nonneg (frobSq_nonneg _) (frobSq_nonneg _))]
    have : (1 : ℝ) ≤ (Int.ceil (C_coerc * B + 1) : ℝ) := by linarith [Int.le_ceil (C_coerc * B + 1), mul_nonneg hC_pos.le hB_nn]
    have : (1 : ℤ) ≤ Int.ceil (C_coerc * B + 1) := by exact_mod_cast this
    omega
  let MatBox : Finset (Matrix (Fin d) (Fin d) ℤ) :=
    (Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d => Finset.Icc (-K) K).image Matrix.of
  let S : Finset (Fin M × Matrix (Fin d) (Fin d) ℤ) :=
    (Finset.univ ×ˢ MatBox).filter (fun p => p.2.det = 1 ∨ p.2.det = -1)
  have h1_mem : (⟨0, hM⟩, (1 : Matrix (Fin d) (Fin d) ℤ)) ∈ S := by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨fun i j => (1 : Matrix (Fin d) (Fin d) ℤ) i j, ?_, rfl⟩⟩, Or.inl Matrix.det_one⟩
    rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j
    rw [Finset.mem_Icc, Matrix.one_apply]; split_ifs <;> omega
  obtain ⟨⟨k0, U0⟩, hp0_mem, hp0_min⟩ := Finset.exists_min_image S obj ⟨_, h1_mem⟩
  have hU0_det_pm : U0.det = 1 ∨ U0.det = -1 := (Finset.mem_filter.mp hp0_mem).2
  let U0inv : Matrix (Fin d) (Fin d) ℤ := U0.det • U0.adjugate
  have hU0_sq : U0.det * U0.det = 1 := by rcases hU0_det_pm with h | h <;> simp [h]
  have hU0_r : U0 * U0inv = 1 := by
    dsimp only [U0inv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hU0_sq, one_smul]
  have hU0_l : U0inv * U0 = 1 := by
    dsimp only [U0inv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hU0_sq, one_smul]
  refine ⟨k0, U0, U0inv, hU0_r, hU0_l, fun k U Uinv hUr hUl => ?_⟩
  by_cases hleB : obj (k, U) ≤ B
  · have hU_det : U.det = 1 ∨ U.det = -1 := by
      have h1 := congrArg Matrix.det hUr; rw [Matrix.det_mul, Matrix.det_one] at h1
      exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    have hp_mem : (k, U) ∈ S := by
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨fun i j => U i j, ?_, rfl⟩⟩, hU_det⟩
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j
      rw [Finset.mem_Icc]
      have hC_pos : 0 < C_coerc := by
        dsimp only [C_coerc]; linarith [Finset.sum_nonneg (s := Finset.univ) (f := cInv) (fun k' _ => mul_nonneg (frobSq_nonneg _) (frobSq_nonneg _))]
      have hij_sq : (U i j : ℝ) ^ 2 ≤ C_coerc * B :=
        (entry_sq_le_frobSq (matZ2R U) i j).trans ((hcoerc k U).trans (mul_le_mul_of_nonneg_left hleB hC_pos.le))
      have hK_ge : C_coerc * B + 1 ≤ (K : ℝ) := by
        have := Int.le_ceil (C_coerc * B + 1)
        have h1 : (Int.ceil (C_coerc * B + 1) : ℝ) + 1 = (K : ℝ) := by dsimp only [K]; push_cast; rfl
        linarith
      have hsq : |(U i j : ℝ)| ^ 2 ≤ (K : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [mul_nonneg hC_pos.le hB_nn, hK_ge]
      have habs : |(U i j : ℝ)| ≤ (K : ℝ) := by nlinarith [abs_nonneg (U i j : ℝ), hK_ge, mul_nonneg hC_pos.le hB_nn]
      have h := abs_le.mp habs
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    exact hp0_min (k, U) hp_mem
  · push_neg at hleB
    exact (hp0_min (⟨0, hM⟩, 1) h1_mem).trans hleB.le

/-- Transfer a `ℚ` Voronoi transition `P_k + ρ • F = Uᵀ * P_t * U` to `0 ≤ tr(F * Y)` at a minimizer `(k, U0)`! -/
private theorem trace_facet_nonneg_of_min {d M : Nat}
    {P : Fin M → Matrix (Fin d) (Fin d) ℚ}
    {X : Matrix (Fin d) (Fin d) ℝ}
    {k0 tgt : Fin M} {U0 U0inv V Vinv : Matrix (Fin d) (Fin d) ℤ}
    {F : Matrix (Fin d) (Fin d) ℚ} {rho : ℚ}
    (hrho : 0 < rho)
    (hV_r : V * Vinv = 1) (hV_l : Vinv * V = 1)
    (hU0_r : U0 * U0inv = 1) (hU0_l : U0inv * U0 = 1)
    (hmin : ∀ (k : Fin M) (U Uinv : Matrix (Fin d) (Fin d) ℤ),
      U * Uinv = 1 → Uinv * U = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * matQ2R (P k0) * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R U)ᵀ * matQ2R (P k) * matZ2R U * X))
    (hflip : P k0 + rho • F = (matZ2Q V)ᵀ * P tgt * matZ2Q V) :
    0 ≤ Matrix.trace (matQ2R F * (matZ2R U0 * X * (matZ2R U0)ᵀ)) := by
  have hcomp_r : (V * U0) * (U0inv * Vinv) = 1 := by
    calc (V * U0) * (U0inv * Vinv) = V * (U0 * U0inv) * Vinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU0_r, Matrix.mul_one, hV_r]
  have hcomp_l : (U0inv * Vinv) * (V * U0) = 1 := by
    calc (U0inv * Vinv) * (V * U0) = U0inv * (Vinv * V) * U0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_l, Matrix.mul_one, hU0_l]
  have hle := hmin tgt (V * U0) (U0inv * Vinv) hcomp_r hcomp_l
  have hflipR : matQ2R (P k0) + (rho : ℝ) • matQ2R F = (matZ2R V)ᵀ * matQ2R (P tgt) * matZ2R V := by
    have h1 := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hflip
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [matQ2R, matZ2R, matZ2Q, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      Rat.cast_intCast] at hij ⊢
    exact hij
  have htr_cyc : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      Matrix.trace ((matZ2R U0)ᵀ * A * matZ2R U0 * X) = Matrix.trace (A * (matZ2R U0 * X * (matZ2R U0)ᵀ)) := fun A => by
    calc Matrix.trace ((matZ2R U0)ᵀ * A * matZ2R U0 * X)
        = Matrix.trace ((matZ2R U0)ᵀ * (A * matZ2R U0 * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A * matZ2R U0 * X) * (matZ2R U0)ᵀ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (A * (matZ2R U0 * X * (matZ2R U0)ᵀ)) := by simp only [Matrix.mul_assoc]
  have hVU_map : matZ2R (V * U0) = matZ2R V * matZ2R U0 := by
    ext i j; simp [matZ2R, Matrix.mul_apply]
  have hle2 : Matrix.trace (matQ2R (P k0) * (matZ2R U0 * X * (matZ2R U0)ᵀ)) ≤
      Matrix.trace ((matQ2R (P k0) + (rho : ℝ) • matQ2R F) * (matZ2R U0 * X * (matZ2R U0)ᵀ)) := by
    rw [← htr_cyc, hflipR, ← htr_cyc]
    simpa only [hVU_map, Matrix.transpose_mul, Matrix.mul_assoc] using hle
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hle2
  have hrhoR : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast hrho
  nlinarith only [hle2, hrhoR]

/-- Generic integer-scaled simplicial cone-decomposition transfer: given `N` integer dual facets `sFZ j`
and `scale > 0` with `∑_j sFZ_j[a,b] v_j[r] v_j[s] = (scale/2) * (δ_ar δ_bs + δ_as δ_br)`,
any symmetric `Y` equals `∑_j tr(((1/scale) • sFZ_j) * Y) * (v_j v_jᵀ)`! -/
private theorem symm_eq_simp_decomp_Z {d N : Nat} {scale halfScale : ℤ}
    (hscale : (scale : ℝ) ≠ 0) (hhalf : 2 * halfScale = scale)
    (sv : Fin N → Fin d → ℤ) (sFZ : Fin N → Matrix (Fin d) (Fin d) ℤ)
    (hdual : ∀ a b r s : Fin d, ∑ j : Fin N, sFZ j a b * sv j r * sv j s =
      halfScale * ((if a = r ∧ b = s then (1 : ℤ) else 0) + (if a = s ∧ b = r then 1 else 0)))
    (Y : Matrix (Fin d) (Fin d) ℝ) (hY_symm : Yᵀ = Y) :
    Y = Matrix.of (fun r s => ∑ j : Fin N, Matrix.trace (matQ2R (((1 : ℚ) / (scale : ℚ)) • matZ2Q (sFZ j)) * Y) * (sv j r : ℝ) * (sv j s : ℝ)) := by
  ext r s
  change Y r s = ∑ j : Fin N, Matrix.trace (matQ2R (((1 : ℚ) / (scale : ℚ)) • matZ2Q (sFZ j)) * Y) * (sv j r : ℝ) * (sv j s : ℝ)
  have hdualR : ∀ a b : Fin d, ∑ j : Fin N, ((1 : ℝ) / (scale : ℝ)) * (sFZ j a b : ℝ) * (sv j r : ℝ) * (sv j s : ℝ) =
      ((if a = r ∧ b = s then (1 : ℝ) else 0) + (if a = s ∧ b = r then 1 else 0)) / 2 := fun a b => by
    have hZ := congrArg (Int.cast : ℤ → ℝ) (hdual a b r s)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at hZ
    rw [apply_ite (Int.cast : ℤ → ℝ), apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] at hZ
    have hsum : ∑ j : Fin N, ((1 : ℝ) / (scale : ℝ)) * (sFZ j a b : ℝ) * (sv j r : ℝ) * (sv j s : ℝ) =
        ((1 : ℝ) / (scale : ℝ)) * (∑ j : Fin N, (sFZ j a b : ℝ) * (sv j r : ℝ) * (sv j s : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hZ]
    have hhR : (2 : ℝ) * (halfScale : ℝ) = (scale : ℝ) := by exact_mod_cast hhalf
    rw [← hhR]
    have hhs_ne : (halfScale : ℝ) ≠ 0 := fun h0 => hscale (by linarith only [hhR, h0])
    field_simp [hhs_ne]
  have hsym : ∀ a b : Fin d, Y b a = Y a b := fun a b => congrFun (congrFun hY_symm a) b
  have hentry : ∀ j a b, matQ2R (((1 : ℚ) / (scale : ℚ)) • matZ2Q (sFZ j)) a b = ((1 : ℝ) / (scale : ℝ)) * (sFZ j a b : ℝ) := fun j a b => by
    simp only [matQ2R, matZ2Q, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
  have hexpand : ∑ j : Fin N, Matrix.trace (matQ2R (((1 : ℚ) / (scale : ℚ)) • matZ2Q (sFZ j)) * Y) * (sv j r : ℝ) * (sv j s : ℝ) =
      ∑ a : Fin d, ∑ b : Fin d, Y b a * (∑ j : Fin N, ((1 : ℝ) / (scale : ℝ)) * (sFZ j a b : ℝ) * (sv j r : ℝ) * (sv j s : ℝ)) := by
    have htr : ∀ j : Fin N, Matrix.trace (matQ2R (((1 : ℚ) / (scale : ℚ)) • matZ2Q (sFZ j)) * Y) =
        ∑ a : Fin d, ∑ b : Fin d, ((1 : ℝ) / (scale : ℝ)) * (sFZ j a b : ℝ) * Y b a := fun j => by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => by rw [hentry j a b]
    simp_rw [htr, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexpand]
  simp_rw [hdualR]
  have h1 : ∑ a : Fin d, ∑ b : Fin d, Y b a *
      (((if a = r ∧ b = s then (1 : ℝ) else 0) + (if a = s ∧ b = r then 1 else 0)) / 2) =
      (Y s r + Y r s) / 2 := by
    have hsplit : ∀ a b : Fin d, Y b a * (((if a = r ∧ b = s then (1 : ℝ) else 0) + (if a = s ∧ b = r then 1 else 0)) / 2) =
        (if a = r ∧ b = s then Y b a / 2 else 0) + (if a = s ∧ b = r then Y b a / 2 else 0) := fun a b => by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have ha : ∑ a : Fin d, ∑ b : Fin d, (if a = r ∧ b = s then Y b a / 2 else 0) = Y s r / 2 := by
      have hinner : ∀ a : Fin d, ∑ b : Fin d, (if a = r ∧ b = s then Y b a / 2 else 0) = if a = r then Y s a / 2 else 0 := fun a => by
        by_cases h : a = r <;> simp [h]
      simp_rw [hinner]; simp
    have hb : ∑ a : Fin d, ∑ b : Fin d, (if a = s ∧ b = r then Y b a / 2 else 0) = Y r s / 2 := by
      have hinner : ∀ a : Fin d, ∑ b : Fin d, (if a = s ∧ b = r then Y b a / 2 else 0) = if a = s then Y r a / 2 else 0 := fun a => by
        by_cases h : a = s <;> simp [h]
      simp_rw [hinner]; simp
    rw [ha, hb]; ring
  rw [h1, hsym r s]; ring

/-- Signed permutation matrix `S(σ, ε)` over `ℤ`: `S a b = if b = σ a then ε a else 0`. -/
private def spMat {d : Nat} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  fun a b => if b = σ a then ε a else 0

private theorem spMat_transpose_mul {d : Nat} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (spMat σ ε)ᵀ * spMat σ ε = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [spMat, Matrix.transpose_apply]
  have hterm : ∀ k : Fin d, (if i = σ k then ε k else 0) * (if j = σ k then ε k else 0) =
      if k = σ.symm i then (if i = j then (ε k) * (ε k) else 0) else 0 := fun k => by
    by_cases hk : k = σ.symm i
    · subst hk; simp only [Equiv.apply_symm_apply, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    · have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hk, hne]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with hij
  · rcases hε (σ.symm i) with h | h <;> simp [h]
  · rfl

private theorem spMat_mul_transpose {d : Nat} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    spMat σ ε * (spMat σ ε)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [spMat, Matrix.transpose_apply]
  have hterm : ∀ k : Fin d, (if k = σ i then ε i else 0) * (if k = σ j then ε j else 0) =
      if k = σ i then (if i = j then ε i * ε i else 0) else 0 := fun k => by
    by_cases hk : k = σ i
    · subst hk; simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · simp [hk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with hij
  · rcases hε i with h | h <;> simp [h]
  · rfl

private theorem spMat_conj_apply {d : Nat} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (Y : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    (matZ2R (spMat σ ε) * Y * (matZ2R (spMat σ ε))ᵀ) a b = (ε a : ℝ) * (ε b : ℝ) * Y (σ a) (σ b) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin d, (matZ2R (spMat σ ε) * Y) a k = (ε a : ℝ) * Y (σ a) k := fun k => by
    rw [Matrix.mul_apply]
    have : ∀ l : Fin d, matZ2R (spMat σ ε) a l * Y l k = if l = σ a then (ε a : ℝ) * Y l k else 0 := fun l => by
      simp only [matZ2R, Matrix.map_apply, spMat]; split_ifs <;> simp
    simp_rw [this]; simp
  simp_rw [h1]
  have h2 : ∀ k : Fin d, ((ε a : ℝ) * Y (σ a) k) * (matZ2R (spMat σ ε))ᵀ k b =
      if k = σ b then (ε a : ℝ) * (ε b : ℝ) * Y (σ a) k else 0 := fun k => by
    simp only [Matrix.transpose_apply, matZ2R, Matrix.map_apply, spMat]
    split_ifs <;> [ring; simp]
  simp_rw [h2]; simp

/-- Closed-form `K_4` nonnegative symmetric edge weights given `s_i ≥ 0` and `2 s_i ≤ ∑_k s_k`! -/
private theorem k4_edge_weights (s : Fin 4 → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_tri : ∀ i, 2 * s i ≤ ∑ k : Fin 4, s k) :
    ∃ w : Fin 4 → Fin 4 → ℝ,
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j : Fin 4, w i j = s i) := by
  let π : Equiv.Perm (Fin 4) := (Tuple.sort (fun i => -s i))
  let t : Fin 4 → ℝ := fun i => s (π i)
  have ht_anti : Antitone t := fun i j hij => by
    have h := Tuple.monotone_sort (fun r => -s r) hij
    simp only [Function.comp_apply] at h
    dsimp only [t, π] at *; linarith only [h]
  have ht_nn : ∀ i, 0 ≤ t i := fun i => hs_nn (π i)
  have ht_sum : ∑ k : Fin 4, t k = ∑ k : Fin 4, s k := Equiv.sum_comp π s
  have ht0_le : t 0 ≤ t 1 + t 2 + t 3 := by
    have h := hs_tri (π 0); rw [← ht_sum, Fin.sum_univ_four] at h; dsimp only [t]; linarith only [h]
  have ht01 : t 1 ≤ t 0 := ht_anti (by decide)
  have ht12 : t 2 ≤ t 1 := ht_anti (by decide)
  have ht23 : t 3 ≤ t 2 := ht_anti (by decide)
  let Δ : ℝ := (t 1 + t 2 + t 3 - t 0) / 2
  let d23 : ℝ := min Δ (t 3)
  let d12 : ℝ := Δ - d23
  let d01 : ℝ := t 1 - d12
  let d02 : ℝ := t 2 - d12 - d23
  let d03 : ℝ := t 3 - d23
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [ht0_le]
  have hΔ_le2 : Δ ≤ t 2 := by dsimp only [Δ]; linarith only [ht01, ht23]
  have hd23_nn : 0 ≤ d23 := le_min hΔ_nn (ht_nn 3)
  have hd12_nn : 0 ≤ d12 := by dsimp only [d12, d23]; linarith only [min_le_left Δ (t 3)]
  have hd01_nn : 0 ≤ d01 := by dsimp only [d01, d12]; linarith only [hΔ_le2, ht12, hd23_nn]
  have hd02_nn : 0 ≤ d02 := by dsimp only [d02, d12]; linarith only [hΔ_le2]
  have hd03_nn : 0 ≤ d03 := by dsimp only [d03, d23]; linarith only [min_le_right Δ (t 3)]
  let u : Fin 4 → Fin 4 → ℝ :=
    ![![0, d01, d02, d03],
      ![d01, 0, d12, 0],
      ![d02, d12, 0, d23],
      ![d03, 0, d23, 0]]
  refine ⟨fun i j => u (π.symm i) (π.symm j), ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; generalize π.symm i = a; fin_cases a <;> rfl
  · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b; fin_cases a <;> fin_cases b <;> rfl
  · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b
    fin_cases a <;> fin_cases b <;> dsimp only [u] <;> first | exact le_rfl | exact hd01_nn | exact hd02_nn | exact hd03_nn | exact hd12_nn | exact hd23_nn
  · intro i
    dsimp only
    rw [← Equiv.sum_comp π (fun j => u (π.symm i) (π.symm j))]
    simp only [Equiv.symm_apply_apply]
    have hsi : s i = t (π.symm i) := by dsimp only [t]; simp
    rw [hsi]; generalize π.symm i = a; rw [Fin.sum_univ_four]
    fin_cases a <;> (simp [u, d01, d02, d03, d12, Δ]; try ring)

/-- Closed-form `K_5` nonnegative symmetric edge weights given `s_i ≥ 0` and `2 s_i ≤ ∑_k s_k`! -/
private theorem k5_edge_weights (s : Fin 5 → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_tri : ∀ i, 2 * s i ≤ ∑ k : Fin 5, s k) :
    ∃ w : Fin 5 → Fin 5 → ℝ,
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j : Fin 5, w i j = s i) := by
  let π : Equiv.Perm (Fin 5) := (Tuple.sort (fun i => -s i))
  let t : Fin 5 → ℝ := fun i => s (π i)
  have ht_anti : Antitone t := fun i j hij => by
    have h := Tuple.monotone_sort (fun r => -s r) hij
    simp only [Function.comp_apply] at h
    dsimp only [t, π] at *; linarith only [h]
  have ht_nn : ∀ i, 0 ≤ t i := fun i => hs_nn (π i)
  have ht_sum : ∑ k : Fin 5, t k = ∑ k : Fin 5, s k := Equiv.sum_comp π s
  have ht0_le : t 0 ≤ t 1 + t 2 + t 3 + t 4 := by
    have h := hs_tri (π 0); rw [← ht_sum, Fin.sum_univ_five] at h; dsimp only [t]; linarith only [h]
  have ht01 : t 1 ≤ t 0 := ht_anti (by decide)
  have ht12 : t 2 ≤ t 1 := ht_anti (by decide)
  have ht23 : t 3 ≤ t 2 := ht_anti (by decide)
  have ht34 : t 4 ≤ t 3 := ht_anti (by decide)
  let Δ : ℝ := (t 1 + t 2 + t 3 + t 4 - t 0) / 2
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [ht0_le]
  let d34 : ℝ := min Δ (t 4)
  have hd34_nn : 0 ≤ d34 := le_min hΔ_nn (ht_nn 4)
  have hd34_le4 : d34 ≤ t 4 := min_le_right _ _
  by_cases hcase : Δ ≤ t 4
  · have hd34_eq : d34 = Δ := min_eq_left hcase
    let u : Fin 5 → Fin 5 → ℝ :=
      ![![0, t 1, t 2, t 3 - d34, t 4 - d34],
        ![t 1, 0, 0, 0, 0],
        ![t 2, 0, 0, 0, 0],
        ![t 3 - d34, 0, 0, 0, d34],
        ![t 4 - d34, 0, 0, d34, 0]]
    refine ⟨fun i j => u (π.symm i) (π.symm j), ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; generalize π.symm i = a; fin_cases a <;> rfl
    · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b; fin_cases a <;> fin_cases b <;> rfl
    · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b
      fin_cases a <;> fin_cases b <;> simp [u] <;>
        first | exact le_rfl | exact ht_nn 1 | exact ht_nn 2 | exact hd34_nn | linarith only [hd34_le4, ht34]
    · intro i
      dsimp only
      rw [← Equiv.sum_comp π (fun j => u (π.symm i) (π.symm j))]; simp only [Equiv.symm_apply_apply]
      have hsi : s i = t (π.symm i) := by dsimp only [t]; simp
      rw [hsi]; generalize π.symm i = a; rw [Fin.sum_univ_five]
      fin_cases a <;> (simp [u]; try (rw [hd34_eq]; dsimp only [Δ]); try ring)
  · push Not at hcase
    have hd34_eq : d34 = t 4 := min_eq_right hcase.le
    let s4 : Fin 4 → ℝ := ![t 0, t 1, t 2, t 3 - d34]
    have hs4_nn : ∀ i : Fin 4, 0 ≤ s4 i := fun i => by
      fin_cases i <;> simp [s4] <;>
        first | exact ht_nn 0 | exact ht_nn 1 | exact ht_nn 2 | linarith only [hd34_eq, ht34]
    have hs4_tri : ∀ i : Fin 4, 2 * s4 i ≤ ∑ k : Fin 4, s4 k := fun i => by
      rw [Fin.sum_univ_four]
      fin_cases i <;> simp [s4] <;>
        first | (dsimp only [Δ] at hcase; linarith only [hcase, hd34_eq]) | linarith only [ht01, ht12, ht23, ht34, hd34_eq, ht_nn 4]
    obtain ⟨w4, hw4_d, hw4_s, hw4_nn, hw4_sum⟩ := k4_edge_weights s4 hs4_nn hs4_tri
    let u : Fin 5 → Fin 5 → ℝ := fun i j =>
      if hi : i.val < 4 then
        if hj : j.val < 4 then w4 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else if i.val = 3 then d34 else 0
      else if j.val = 3 then d34 else 0
    refine ⟨fun i j => u (π.symm i) (π.symm j), ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; generalize π.symm i = a; dsimp only [u]
      by_cases ha : a.val < 4
      · simp only [ha, ↓reduceDIte]; exact hw4_d ⟨a.val, ha⟩
      · have ha4 : a.val = 4 := by omega
        simp [ha, ha4]
    · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b; dsimp only [u]
      by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
      · simp only [ha, hb, ↓reduceDIte]; exact hw4_s ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · simp [ha, hb]
      · simp [ha, hb]
      · have ha4 : a.val = 4 := by omega
        have hb4 : b.val = 4 := by omega
        simp [ha, hb, ha4, hb4]
    · intro i j; dsimp only; generalize π.symm i = a; generalize π.symm j = b; dsimp only [u]
      by_cases ha : a.val < 4
      · by_cases hb : b.val < 4
        · simp only [ha, hb, ↓reduceDIte]; exact hw4_nn ⟨a.val, ha⟩ ⟨b.val, hb⟩
        · simp only [ha, hb, ↓reduceDIte]; split_ifs <;> first | exact hd34_nn | exact le_rfl
      · simp only [ha, ↓reduceDIte]; split_ifs <;> first | exact hd34_nn | exact le_rfl
    · intro i
      dsimp only
      rw [← Equiv.sum_comp π (fun j => u (π.symm i) (π.symm j))]; simp only [Equiv.symm_apply_apply]
      have hsi : s i = t (π.symm i) := by dsimp only [t]; simp
      rw [hsi]; generalize π.symm i = a; rw [Fin.sum_univ_five]
      have h0 := hw4_sum 0; have h1 := hw4_sum 1; have h2 := hw4_sum 2; have h3 := hw4_sum 3
      rw [Fin.sum_univ_four] at h0 h1 h2 h3
      simp [s4] at h0 h1 h2 h3
      fin_cases a <;> simp [u]
      · change w4 0 0 + w4 0 1 + w4 0 2 + w4 0 3 = t 0; linarith only [h0]
      · change w4 1 0 + w4 1 1 + w4 1 2 + w4 1 3 = t 1; linarith only [h1]
      · change w4 2 0 + w4 2 1 + w4 2 2 + w4 2 3 = t 2; linarith only [h2]
      · change w4 3 0 + w4 3 1 + w4 3 2 + w4 3 3 + d34 = t 3; linarith only [h3]
      · rw [hd34_eq]

private theorem conj_transpose_eq {d : Nat} (A Y : Matrix (Fin d) (Fin d) ℝ) (hY : Yᵀ = Y) :
    (A * Y * Aᵀ)ᵀ = A * Y * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY, ← Matrix.mul_assoc]

private theorem symm_of_transpose_eq {d : Nat} {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ = M) (a b : Fin d) :
    M a b = M b a :=
  congrFun (congrFun h b) a

private theorem half_sum_add_abs_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    0 ≤ (a + |b| + b) / 2 ∧ 0 ≤ (a + |b| - b) / 2 :=
  ⟨by linarith only [ha, neg_abs_le b], by linarith only [ha, le_abs_self b]⟩

/-- Generic scaling & upper-triangular reduction wrapper:
if any scaled invertible `R_s` (`vᵀ R_sᵀ R_s v ≥ 1` for all `v ≠ 0`) satisfies `C_det ≤ R_s.det ^ 2`,
then every upper-triangular `R` with positive diagonal has a nonzero `v` with
`‖R v‖² ≤ C_det^(-1/d) * (∏ R_ii²)^(1/d)`! -/
private theorem upperTriangular_of_scaled_det_ge {d : Nat} (hd : 0 < d) {C_det : ℝ} (hC_pos : 0 < C_det)
    (hmain : ∀ (R_s Q_s : Matrix (Fin d) (Fin d) ℝ), R_s * Q_s = 1 →
      (∀ v : Fin d → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin d, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2) →
      C_det ≤ R_s.det ^ 2)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR_ut : R.IsUpperTriangular) (hR_pos : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        C_det ^ (-(1 : ℝ) / (d : ℝ)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hR_det : R.det = ∏ i : Fin d, R i i := Matrix.det_of_isUpperTriangular hR_ut
  have hR_det_pos : 0 < R.det := by rw [hR_det]; exact Finset.prod_pos fun i _ => hR_pos i
  let Q : Matrix (Fin d) (Fin d) ℝ := R.det⁻¹ • R.adjugate
  have hRQ : R * Q = 1 := by
    dsimp only [Q]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hR_det_pos.ne', one_smul]
  obtain ⟨v0, hv0_ne, hv0_pos, hv0_min⟩ := exists_shortest_int_vec hd R Q hRQ
  let lam1 : ℝ := ∑ i : Fin d, (R.mulVec (fun j => (v0 j : ℝ)) i) ^ 2
  have hlam_pos : 0 < lam1 := hv0_pos
  let s : ℝ := Real.sqrt lam1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam_pos
  let R_s : Matrix (Fin d) (Fin d) ℝ := s⁻¹ • R
  let Q_s : Matrix (Fin d) (Fin d) ℝ := s • Q
  have hRsQs : R_s * Q_s = 1 := by
    dsimp only [R_s, Q_s]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, hRQ]
  have hRs_min : ∀ v : Fin d → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin d, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v hv_ne
    have hmul : ∀ i : Fin d, R_s.mulVec (fun j => (v j : ℝ)) i = s⁻¹ * R.mulVec (fun j => (v j : ℝ)) i := fun i => by
      simp only [R_s, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp_rw [hmul, mul_pow, ← Finset.mul_sum]
    have hsq : (s⁻¹) ^ 2 = lam1⁻¹ := by rw [inv_pow]; dsimp only [s]; rw [Real.sq_sqrt hlam_pos.le]
    rw [hsq, ← div_eq_inv_mul, one_le_div hlam_pos]
    exact hv0_min v hv_ne
  have hdet_ge := hmain R_s Q_s hRsQs hRs_min
  have hRs_det2 : R_s.det ^ 2 = (∏ i : Fin d, R i i ^ 2) / lam1 ^ d := by
    dsimp only [R_s]
    have hspow : ((s⁻¹) ^ d) ^ 2 = (lam1 ^ d)⁻¹ := by
      rw [← pow_mul, mul_comm d 2, pow_mul, inv_pow, Real.sq_sqrt hlam_pos.le, inv_pow]
    rw [Matrix.det_smul, Fintype.card_fin, mul_pow, hspow, hR_det, ← Finset.prod_pow, div_eq_inv_mul]
  rw [hRs_det2, le_div_iff₀ (pow_pos hlam_pos d)] at hdet_ge
  have hlam_pow : lam1 ^ d ≤ C_det⁻¹ * (∏ i : Fin d, R i i ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hC_pos]; linarith only [hdet_ge]
  have hprod_nn : 0 ≤ ∏ i : Fin d, R i i ^ 2 := Finset.prod_nonneg fun i _ => sq_nonneg _
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrpow := Real.rpow_le_rpow (pow_nonneg hlam_pos.le d) hlam_pow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))
  have hlhs_rpow : (lam1 ^ d) ^ ((1 : ℝ) / (d : ℝ)) = lam1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hd_posR.ne', Real.rpow_one]
  have hrhs_rpow : (C_det⁻¹ * ∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) =
      C_det ^ (-(1 : ℝ) / (d : ℝ)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hC_pos.le) hprod_nn, Real.inv_rpow hC_pos.le,
      ← Real.rpow_neg hC_pos.le, neg_div]
  rw [hlhs_rpow, hrhs_rpow] at hrpow
  refine ⟨v0, hv0_ne, ?_⟩
  have htri : ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v0 j : ℝ)) ^ 2 = lam1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hji : j < i := lt_of_not_ge (by simpa [Finset.mem_Ici] using hj)
    rw [hR_ut hji, zero_mul]
  rw [htri]; exact hrpow

/-! ## Exact Voronoi Star-Graph Data for `d = 4` (`M = 2` perfect forms) -/

def P4_0 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ)]]
def L4_0 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def Linv4_0 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![(0 : ℚ), (1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def D4_0 : Fin 4 → ℚ := ![(1 : ℚ), (1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2)]
def P4_1 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2), (0 : ℚ)], ![((1 : ℚ) / 2), (2 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ)]]
def L4_1 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-3 : ℚ) / 7), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((-7 : ℚ) / 6)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def Linv4_1 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 2), ((-5 : ℚ) / 7), ((-5 : ℚ) / 6)], ![(0 : ℚ), (1 : ℚ), ((3 : ℚ) / 7), ((1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((7 : ℚ) / 6)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def D4_1 : Fin 4 → ℚ := ![(1 : ℚ), ((7 : ℚ) / 4), ((3 : ℚ) / 7), ((5 : ℚ) / 12)]
def P4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ := ![P4_0, P4_1]
def L4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ := ![L4_0, L4_1]
def Linv4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ := ![Linv4_0, Linv4_1]
def D4 : Fin 2 → Fin 4 → ℚ := ![D4_0, D4_1]
def B4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![1, 1, 0, 0], ![1, -1, 1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]
def Binv4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]]
def Fe4_F1 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def U4_F1 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
def Uinv4_F1 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
def rho4_F1 : ℚ := ((1 : ℚ) / 2)
def tgt4_F1 : Fin 2 := ⟨1, by decide⟩
def Fe4_F2a : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ)]]
def U4_F2a : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![0, -1, 0, 1], ![0, 0, 1, -2], ![1, 0, 2, -2], ![0, 0, 1, -1]]
def Uinv4_F2a : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![0, 0, 1, -2], ![-1, -1, 0, 1], ![0, -1, 0, 2], ![0, -1, 0, 1]]
def rho4_F2a : ℚ := ((1 : ℚ) / 4)
def tgt4_F2a : Fin 2 := ⟨0, by decide⟩
def Fe4_F2b : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ)]]
def U4_F2b : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![-1, 1, -2, 1], ![1, -1, 1, 0], ![1, -2, 2, 0], ![0, -1, 1, -1]]
def Uinv4_F2b : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![0, 2, -1, 0], ![-1, -1, 0, -1], ![-1, -2, 1, -1], ![0, -1, 1, -1]]
def rho4_F2b : ℚ := ((1 : ℚ) / 4)
def tgt4_F2b : Fin 2 := ⟨1, by decide⟩
def sv4_1 : Fin 10 → Fin 4 → ℤ := ![
  ![0, 0, 0, 1],
  ![0, 0, 1, 0],
  ![0, 0, 1, 1],
  ![1, -1, -2, -1],
  ![1, -1, -1, -1],
  ![1, -1, -1, 0],
  ![1, 0, -1, -1],
  ![1, 0, -1, 0],
  ![1, 0, 0, 0],
  ![2, -1, -2, -1]
]
def sScale4_1 : ℤ := 2
def sFZ4_1 : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ := ![
  Matrix.of ![![0, 0, 0, 0], ![0, -2, 1, 0], ![0, 1, 0, -1], ![0, 0, -1, 2]],
  Matrix.of ![![0, -1, 1, -1], ![-1, 0, -1, 0], ![1, -1, 2, -1], ![-1, 0, -1, 0]],
  Matrix.of ![![0, -1, 0, 1], ![-1, 0, -1, 0], ![0, -1, 0, 1], ![1, 0, 1, 0]],
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]],
  Matrix.of ![![0, 0, 0, 0], ![0, 2, -1, 1], ![0, -1, 0, 0], ![0, 1, 0, 0]],
  Matrix.of ![![0, 0, 0, 0], ![0, 2, 0, -1], ![0, 0, 0, 0], ![0, -1, 0, 0]],
  Matrix.of ![![0, 1, 0, -1], ![1, 2, 0, -1], ![0, 0, 0, 0], ![-1, -1, 0, 0]],
  Matrix.of ![![0, 1, -1, 1], ![1, 2, -1, 1], ![-1, -1, 0, 0], ![1, 1, 0, 0]],
  Matrix.of ![![2, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 0, 0, 0]],
  Matrix.of ![![0, -1, 0, 0], ![-1, -2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
]
def sF4_1 : Fin 10 → Matrix (Fin 4) (Fin 4) ℚ := fun j => ((1 : ℚ) / 2) • matZ2Q (sFZ4_1 j)
def sU4_1 : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ := ![
  Matrix.of ![![-1, 0, -1, 0], ![0, -1, 0, 1], ![1, 0, 0, 2], ![0, 0, 0, 1]],
  Matrix.of ![![0, 1, 0, -1], ![0, -2, 1, 0], ![1, -2, 2, 0], ![0, -1, 1, 0]],
  Matrix.of ![![-1, 1, -1, -1], ![0, -2, 1, 0], ![1, -2, 2, 0], ![0, -1, 1, 0]],
  Matrix.of ![![0, 1, 0, -1], ![-1, -2, 0, 0], ![0, -2, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![0, 1, 0, -1], ![-1, -2, 0, 0], ![0, -3, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![0, 2, 0, -1], ![-1, -2, 0, 0], ![0, -3, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![0, 1, 0, -1], ![1, 1, 0, 0], ![1, -1, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![-1, 0, 0, -1], ![1, 1, 0, 0], ![1, -1, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![-1, 0, 0, -1], ![1, 1, 0, 0], ![2, 0, 1, 0], ![0, -1, 0, 0]],
  Matrix.of ![![-1, 0, 0, -1], ![1, 0, 0, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]]
]
def sUinv4_1 : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ := ![
  Matrix.of ![![0, 0, 1, -2], ![0, -1, 0, 1], ![-1, 0, -1, 2], ![0, 0, 0, 1]],
  Matrix.of ![![0, 0, 1, -2], ![0, -1, 0, 1], ![0, -1, 0, 2], ![-1, -1, 0, 1]],
  Matrix.of ![![0, 0, 1, -2], ![0, -1, 0, 1], ![0, -1, 0, 2], ![-1, 0, -1, 1]],
  Matrix.of ![![0, -1, 0, 2], ![0, 0, 0, -1], ![0, 0, 1, -2], ![-1, 0, 0, -1]],
  Matrix.of ![![0, -1, 0, 2], ![0, 0, 0, -1], ![0, 0, 1, -3], ![-1, 0, 0, -1]],
  Matrix.of ![![0, -1, 0, 2], ![0, 0, 0, -1], ![0, 0, 1, -3], ![-1, 0, 0, -2]],
  Matrix.of ![![0, 1, 0, 1], ![0, 0, 0, -1], ![0, -1, 1, -2], ![-1, 0, 0, -1]],
  Matrix.of ![![0, 1, 0, 1], ![0, 0, 0, -1], ![0, -1, 1, -2], ![-1, -1, 0, -1]],
  Matrix.of ![![0, 1, 0, 1], ![0, 0, 0, -1], ![0, -2, 1, -2], ![-1, -1, 0, -1]],
  Matrix.of ![![0, 1, 0, 0], ![0, -1, 0, 1], ![0, -2, 1, 0], ![-1, -1, 0, 0]]
]
def rootE4 : Fin 12 → Fin 4 → ℤ := ![
  ![1, 1, 0, 0],
  ![1, -1, 0, 0],
  ![1, 0, 1, 0],
  ![1, 0, -1, 0],
  ![1, 0, 0, 1],
  ![1, 0, 0, -1],
  ![0, 1, 1, 0],
  ![0, 1, -1, 0],
  ![0, 1, 0, 1],
  ![0, 1, 0, -1],
  ![0, 0, 1, 1],
  ![0, 0, 1, -1]
]
def rootB4 : Fin 12 → Fin 4 → ℤ := ![
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![1, 0, -1, 0],
  ![0, 1, 1, 0],
  ![1, 0, -1, -1],
  ![0, 1, 1, 1],
  ![1, -1, -1, 0],
  ![0, 0, 1, 0],
  ![1, -1, -1, -1],
  ![0, 0, 1, 1],
  ![1, -1, -2, -1],
  ![0, 0, 0, 1]
]

/-! ## Exact Voronoi Star-Graph Data for `d = 5` (`M = 3` perfect forms) -/

def P5_0 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((1 : ℚ) / 2), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ)]]
def L5_0 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((1 : ℚ) / 2), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def Linv5_0 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![(0 : ℚ), (1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def D5_0 : Fin 5 → ℚ := ![(1 : ℚ), (1 : ℚ), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2)]
def P5_1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), (0 : ℚ)], ![((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), (0 : ℚ)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), (1 : ℚ), ((-1 : ℚ) / 2), (0 : ℚ)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), (2 : ℚ), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ)]]
def L5_1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-1 : ℚ) / 3), ((-1 : ℚ) / 3), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((-5 : ℚ) / 4), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), ((-4 : ℚ) / 5)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def Linv5_1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((1 : ℚ) / 2), ((-1 : ℚ) / 3), ((-3 : ℚ) / 4), ((-3 : ℚ) / 5)], ![(0 : ℚ), (1 : ℚ), ((1 : ℚ) / 3), ((3 : ℚ) / 4), ((3 : ℚ) / 5)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((5 : ℚ) / 4), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), ((4 : ℚ) / 5)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def D5_1 : Fin 5 → ℚ := ![(1 : ℚ), ((3 : ℚ) / 4), ((2 : ℚ) / 3), ((5 : ℚ) / 8), ((3 : ℚ) / 5)]
def P5_2 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 4), ((3 : ℚ) / 4), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 4), (1 : ℚ), ((-3 : ℚ) / 4), (0 : ℚ), (0 : ℚ)], ![((3 : ℚ) / 4), ((-3 : ℚ) / 4), ((3 : ℚ) / 2), ((-3 : ℚ) / 4), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), ((-3 : ℚ) / 4), ((3 : ℚ) / 2), ((-3 : ℚ) / 4)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), ((-3 : ℚ) / 4), ((3 : ℚ) / 2)]]
def L5_2 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 4), ((3 : ℚ) / 4), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((-3 : ℚ) / 5), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((-5 : ℚ) / 4), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), ((-4 : ℚ) / 3)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def Linv5_2 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((1 : ℚ) / 4), ((-3 : ℚ) / 5), ((-3 : ℚ) / 4), (-1 : ℚ)], ![(0 : ℚ), (1 : ℚ), ((3 : ℚ) / 5), ((3 : ℚ) / 4), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ), ((5 : ℚ) / 4), ((5 : ℚ) / 3)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), ((4 : ℚ) / 3)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
def D5_2 : Fin 5 → ℚ := ![(1 : ℚ), ((15 : ℚ) / 16), ((3 : ℚ) / 5), ((9 : ℚ) / 16), ((1 : ℚ) / 2)]
def P5 : Fin 3 → Matrix (Fin 5) (Fin 5) ℚ := ![P5_0, P5_1, P5_2]
def L5 : Fin 3 → Matrix (Fin 5) (Fin 5) ℚ := ![L5_0, L5_1, L5_2]
def Linv5 : Fin 3 → Matrix (Fin 5) (Fin 5) ℚ := ![Linv5_0, Linv5_1, Linv5_2]
def D5 : Fin 3 → Fin 5 → ℚ := ![D5_0, D5_1, D5_2]
def B5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![1, 1, 0, 0, 0], ![1, -1, 1, 0, 0], ![0, 0, -1, 1, 0], ![0, 0, 0, -1, 1], ![0, 0, 0, 0, -1]]
def Binv5 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2)], ![((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]]
def Fe5_F1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(1 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![((-1 : ℚ) / 2), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def U5_F1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![-1, -1, 0, 0, -1], ![1, 2, 0, 0, 0], ![2, 2, 0, 1, 0], ![2, 1, 1, 0, 0], ![1, 1, 0, 0, 0]]
def Uinv5_F1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![0, -1, 0, 0, 2], ![0, 1, 0, 0, -1], ![0, 1, 0, 1, -3], ![0, 0, 1, 0, -2], ![-1, 0, 0, 0, -1]]
def rho5_F1 : ℚ := ((1 : ℚ) / 2)
def tgt5_F1 : Fin 3 := ⟨0, by decide⟩
def Fe5_F2a : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ)]]
def U5_F2a : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
def Uinv5_F2a : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
def rho5_F2a : ℚ := ((1 : ℚ) / 8)
def tgt5_F2a : Fin 3 := ⟨2, by decide⟩
def Fe5_F2b : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ)]]
def U5_F2b : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![-1, 0, -1, 0, 1], ![1, 0, 0, 1, -1], ![1, 1, 0, 1, -2], ![1, 0, 0, 2, -2], ![0, 0, 0, 1, -2]]
def Uinv5_F2b : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![0, 2, 0, -1, 0], ![0, -2, 1, 1, -1], ![-1, -3, 0, 2, -1], ![0, -2, 0, 2, -1], ![0, -1, 0, 1, -1]]
def rho5_F2b : ℚ := ((1 : ℚ) / 4)
def tgt5_F2b : Fin 3 := ⟨0, by decide⟩
def Fe5_F2c : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of ![![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ)], ![(0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ)]]
def U5_F2c : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
def Uinv5_F2c : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
def rho5_F2c : ℚ := ((1 : ℚ) / 4)
def tgt5_F2c : Fin 3 := ⟨1, by decide⟩
def sv5_1 : Fin 15 → Fin 5 → ℤ := ![
  ![0, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0],
  ![0, 1, 0, 0, 0],
  ![0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1],
  ![1, -1, -2, -1, -1],
  ![1, -1, -2, -1, 0],
  ![1, -1, -1, -1, -1],
  ![1, -1, -1, -1, 0],
  ![1, 0, -1, -1, -1],
  ![1, 0, -1, -1, 0],
  ![1, 0, -1, 0, 0],
  ![1, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0]
]
def sScale5_1 : ℤ := 2
def sFZ5_1 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, -1, 2]],
  Matrix.of ![![0, 0, 1, -1, 0], ![0, 0, -1, 1, 0], ![1, -1, 2, -1, 0], ![-1, 1, -1, 0, 0], ![0, 0, 0, 0, 0]],
  Matrix.of ![![0, -1, 0, 1, 0], ![-1, 2, -1, -1, 0], ![0, -1, 0, 1, 0], ![1, -1, 1, 0, 0], ![0, 0, 0, 0, 0]],
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 1, 0, -1, 0], ![0, -1, -1, 2, 0], ![0, 0, 0, 0, 0]],
  Matrix.of ![![0, 0, 0, 1, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 2, -1], ![-1, 0, 0, -1, 0]],
  Matrix.of ![![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![1, 0, 0, 1, 0]],
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1], ![0, 0, 1, -1, 0]],
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, -1], ![0, 0, 1, -2, 1], ![0, 0, -1, 1, 0]],
  Matrix.of ![![0, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![-1, 1, -1, 0, 0]],
  Matrix.of ![![0, 0, 0, -1, 1], ![0, 0, 0, 1, -1], ![0, 0, 0, -1, 1], ![-1, 1, -1, 0, 0], ![1, -1, 1, 0, 0]],
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, -1, 0, 1, 0]],
  Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, -1, 1], ![0, 0, 0, 0, 0], ![0, -1, 0, 2, -1], ![0, 1, 0, -1, 0]],
  Matrix.of ![![0, 0, -1, 1, 0], ![0, 0, 0, 0, 0], ![-1, 0, 0, -1, 0], ![1, 0, -1, 2, 0], ![0, 0, 0, 0, 0]],
  Matrix.of ![![2, -1, 1, 1, 0], ![-1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![1, -1, 1, 0, 0], ![0, 0, 0, 0, 0]],
  Matrix.of ![![0, 1, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![-1, 1, 0, -2, 0], ![0, 0, 0, 0, 0]]
]
def sF5_1 : Fin 15 → Matrix (Fin 5) (Fin 5) ℚ := fun j => ((1 : ℚ) / 2) • matZ2Q (sFZ5_1 j)
def sU5_1 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![-1, 0, -1, 0, 1], ![1, 0, 0, 1, -1], ![1, 1, 0, 1, -2], ![1, 0, 0, 2, -2], ![0, 0, 0, 1, -2]],
  Matrix.of ![![0, -1, 1, 0, -1], ![0, 1, -1, 0, 0], ![0, 2, -2, 1, 0], ![0, 1, -2, 2, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![-1, 1, -1, 0, -1], ![1, -1, 1, 0, 0], ![2, -2, 2, 1, 0], ![2, -2, 1, 2, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![1, 0, 1, -1, 0], ![2, 0, 2, -1, 0], ![2, -1, 1, 1, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![0, 0, -1, 2, -1], ![0, 0, 1, -2, 0], ![1, 0, 2, -2, 0], ![1, 0, 1, -1, 0], ![0, 1, 0, -1, 0]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![0, 0, 1, -2, 0], ![1, 0, 2, -2, 0], ![1, 0, 1, -1, 0], ![0, 1, 0, -1, 0]],
  Matrix.of ![![-1, 1, -1, 0, -1], ![1, -1, 0, 1, 0], ![2, -2, 1, 2, 0], ![1, -2, 1, 1, 0], ![1, -1, 1, 0, 0]],
  Matrix.of ![![-1, 1, 0, -1, -1], ![1, -1, 0, 1, 0], ![2, -2, 1, 2, 0], ![1, -2, 1, 1, 0], ![1, -1, 1, 0, 0]],
  Matrix.of ![![0, 0, 0, 0, -1], ![0, 0, 0, 1, 0], ![1, -1, 1, 1, 0], ![1, -1, 0, 2, 0], ![0, -1, 0, 1, 0]],
  Matrix.of ![![-1, 1, -1, 0, -1], ![0, 0, 0, 1, 0], ![1, -1, 1, 1, 0], ![1, -1, 0, 2, 0], ![0, -1, 0, 1, 0]],
  Matrix.of ![![-1, 1, -1, 0, -1], ![1, -1, 1, 1, 0], ![2, -1, 2, 0, 0], ![2, -1, 1, 1, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![1, -1, 1, 1, 0], ![2, -1, 2, 0, 0], ![2, -1, 1, 1, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![0, 0, -1, 2, -1], ![0, 0, 1, -2, 0], ![0, 0, 2, -3, 0], ![1, 0, 1, -1, 0], ![0, 1, 0, -1, 0]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![1, 0, 1, -1, 0], ![2, 0, 2, -1, 0], ![2, 0, 1, 0, 0], ![0, 1, 0, -1, 0]],
  Matrix.of ![![-1, 0, 0, 0, -1], ![1, 0, 0, 0, 0], ![2, 0, 0, 1, 0], ![2, 0, 1, 0, 0], ![1, 1, 0, 0, 0]]
]
def sUinv5_1 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![0, 2, 0, -1, 0], ![0, -2, 1, 1, -1], ![-1, -3, 0, 2, -1], ![0, -2, 0, 2, -1], ![0, -1, 0, 1, -1]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -2, 2, -1, 0], ![0, -3, 2, -1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -1, 1, -1, 1], ![0, -2, 2, -1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -1, 1, -1, 1], ![0, -3, 2, 0, -1], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 0, -1, 2, 0], ![0, -1, 1, -1, 1], ![0, -1, 2, -2, 0], ![0, -1, 1, -1, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 0, -1, 2, 0], ![0, -1, 1, -1, 1], ![0, -1, 2, -2, 0], ![0, -1, 1, -1, 0], ![-1, 0, 0, -1, 0]],
  Matrix.of ![![0, 1, 0, -1, 1], ![0, -1, 1, -1, 0], ![0, -2, 1, 0, 0], ![0, -1, 1, 0, -1], ![-1, 0, 0, 0, -1]],
  Matrix.of ![![0, 1, 0, -1, 1], ![0, -1, 1, -1, 0], ![0, -2, 1, 0, 0], ![0, -1, 1, 0, -1], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, -1, 0, 1, -1], ![0, 1, 0, 0, -1], ![0, 1, 1, -1, 0], ![0, 1, 0, 0, 0], ![-1, 0, 0, 0, 0]],
  Matrix.of ![![0, -1, 0, 1, -1], ![0, 1, 0, 0, -1], ![0, 1, 1, -1, 0], ![0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0]],
  Matrix.of ![![0, -1, 0, 1, 0], ![0, 0, 1, -2, 2], ![0, 1, 1, -2, 1], ![0, 1, 0, -1, 1], ![-1, 0, 0, -1, 1]],
  Matrix.of ![![0, -1, 0, 1, 0], ![0, 0, 1, -2, 2], ![0, 1, 1, -2, 1], ![0, 1, 0, -1, 1], ![-1, 1, -1, 0, 0]],
  Matrix.of ![![0, 1, -1, 1, 0], ![0, -2, 1, 0, 1], ![0, -3, 2, 0, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 1, -1, 1, 0], ![0, -2, 1, 0, 1], ![0, -2, 2, -1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 1, 0, 0, 0], ![0, -1, 0, 0, 1], ![0, -2, 0, 1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]]
]
def sv5_2 : Fin 15 → Fin 5 → ℤ := ![
  ![0, 1, 0, 0, 0],
  ![0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1],
  ![1, -1, -2, -2, -1],
  ![1, -1, -2, -1, -1],
  ![1, -1, -2, -1, 0],
  ![1, -1, -1, -1, -1],
  ![1, -1, -1, -1, 0],
  ![1, -1, -1, 0, 0],
  ![1, 0, -1, -1, -1],
  ![1, 0, -1, -1, 0],
  ![1, 0, -1, 0, 0],
  ![1, 0, 0, 0, 0],
  ![2, -2, -3, -2, -1]
]
def sScale5_2 : ℤ := 4
def sFZ5_2 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![0, -1, 1, 0, 0], ![-1, 4, -3, 0, 0], ![1, -3, 2, 1, 0], ![0, 0, 1, -2, 1], ![0, 0, 0, 1, -2]],
  Matrix.of ![![0, 1, 1, -2, 0], ![1, 0, 1, 0, 0], ![1, 1, 2, -3, 0], ![-2, 0, -3, 2, 1], ![0, 0, 0, 1, -2]],
  Matrix.of ![![0, 1, -1, 2, -2], ![1, 0, 1, 0, 0], ![-1, 1, -2, 1, 0], ![2, 0, 1, 2, -3], ![-2, 0, 0, -3, 2]],
  Matrix.of ![![0, 1, -1, 0, 2], ![1, 0, 1, 0, 0], ![-1, 1, -2, 1, 0], ![0, 0, 1, -2, 1], ![2, 0, 0, 1, 2]],
  Matrix.of ![![0, -1, 1, 0, 0], ![-1, 0, -1, 0, 0], ![1, -1, 2, -1, 0], ![0, 0, -1, 2, 1], ![0, 0, 0, 1, -2]],
  Matrix.of ![![0, -1, 1, 0, 0], ![-1, 0, -1, 0, 0], ![1, -1, 2, -1, 2], ![0, 0, -1, 2, -3], ![0, 0, 2, -3, 2]],
  Matrix.of ![![0, -1, 1, 0, 0], ![-1, 0, -1, 0, 0], ![1, -1, 2, 1, -2], ![0, 0, 1, -2, 1], ![0, 0, -2, 1, 2]],
  Matrix.of ![![0, -1, 1, 0, -2], ![-1, 0, -1, 0, 2], ![1, -1, 2, -1, -2], ![0, 0, -1, 2, -1], ![-2, 2, -2, -1, 2]],
  Matrix.of ![![0, -1, 1, -2, 2], ![-1, 0, -1, 2, -2], ![1, -1, 2, -3, 2], ![-2, 2, -3, 2, -1], ![2, -2, 2, -1, 2]],
  Matrix.of ![![0, -1, -1, 2, 0], ![-1, 0, 1, -2, 0], ![-1, 1, -2, 1, 0], ![2, -2, 1, 2, -1], ![0, 0, 0, -1, 2]],
  Matrix.of ![![0, 1, -1, 0, 0], ![1, 0, 1, 0, -2], ![-1, 1, -2, 1, 0], ![0, 0, 1, -2, 1], ![0, -2, 0, 1, 2]],
  Matrix.of ![![0, 1, -1, 0, 0], ![1, 0, 1, -2, 2], ![-1, 1, -2, 1, 0], ![0, -2, 1, 2, -3], ![0, 2, 0, -3, 2]],
  Matrix.of ![![0, 1, -1, 0, 0], ![1, 0, -1, 2, 0], ![-1, -1, 2, -3, 0], ![0, 2, -3, 2, 1], ![0, 0, 0, 1, -2]],
  Matrix.of ![![4, -1, 3, 0, 0], ![-1, 0, -1, 0, 0], ![3, -1, 2, 1, 0], ![0, 0, 1, -2, 1], ![0, 0, 0, 1, -2]],
  Matrix.of ![![0, 1, -1, 0, 0], ![1, 0, 1, 0, 0], ![-1, 1, -2, 1, 0], ![0, 0, 1, -2, 1], ![0, 0, 0, 1, -2]]
]
def sF5_2 : Fin 15 → Matrix (Fin 5) (Fin 5) ℚ := fun j => ((1 : ℚ) / 4) • matZ2Q (sFZ5_2 j)
def sU5_2 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![-1, 1, -1, 0, -1], ![1, -2, 2, 0, 0], ![2, -2, 2, 1, 0], ![2, -1, 2, 0, 0], ![1, -1, 1, 0, 0]],
  Matrix.of ![![0, 0, 1, -1, -1], ![-1, 0, -2, 2, 0], ![0, 0, -2, 3, 0], ![0, 1, -2, 2, 0], ![0, 0, -1, 1, 0]],
  Matrix.of ![![0, 0, 0, 1, -2], ![-1, 0, 0, -2, 2], ![0, 0, 1, -3, 3], ![0, 1, 0, -2, 2], ![0, 0, 0, -1, 1]],
  Matrix.of ![![0, 0, 0, -1, 2], ![-1, 0, 0, 0, -2], ![0, 0, 1, 0, -3], ![0, 1, 0, 0, -2], ![0, 0, 0, 0, -1]],
  Matrix.of ![![0, -1, 1, 0, -1], ![0, 1, -1, 0, 0], ![0, 2, -2, 1, 0], ![0, 1, -2, 2, 0], ![1, 0, 0, 1, 0]],
  Matrix.of ![![0, -1, 1, 0, -1], ![0, 1, -1, 0, 0], ![0, 2, -1, -1, 1], ![0, 1, 0, -2, 2], ![1, 0, 1, -1, 1]],
  Matrix.of ![![0, -1, 1, -1, 1], ![0, 1, -1, 0, 0], ![0, 2, -1, 0, -1], ![0, 1, 0, 0, -2], ![1, 0, 1, 0, -1]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![1, 0, 1, -1, 0], ![1, 1, 1, -2, 1], ![1, 0, 2, -2, 0], ![0, 0, 1, -2, 1]],
  Matrix.of ![![-1, 0, -1, 0, 1], ![1, 0, 1, -1, 0], ![1, 1, 1, -1, -1], ![1, 0, 2, -2, 0], ![0, 0, 1, -1, -1]],
  Matrix.of ![![-1, 0, -1, 0, 1], ![1, 0, 0, 1, -1], ![1, 1, 0, 1, -2], ![1, 0, 0, 2, -2], ![0, 0, 0, 1, -2]],
  Matrix.of ![![-1, 0, 0, -1, 0], ![1, 1, 0, 0, 0], ![2, 0, 1, 0, 1], ![1, 0, 0, 0, 2], ![0, 0, 0, 0, 1]],
  Matrix.of ![![-1, 0, 0, -1, 0], ![1, 1, 0, 0, 0], ![2, 0, 1, 1, -1], ![1, 0, 0, 2, -2], ![0, 0, 0, 1, -1]],
  Matrix.of ![![-1, 0, -1, 1, -1], ![1, 1, 0, 0, 0], ![2, 0, 2, -1, 0], ![1, 0, 2, -2, 0], ![0, 0, 1, -1, 0]],
  Matrix.of ![![0, -1, 1, 0, -1], ![1, 1, 0, 0, 0], ![0, 2, -2, 1, 0], ![-1, 2, -2, 0, 0], ![-1, 1, -1, 0, 0]],
  Matrix.of ![![-1, 0, 0, 0, -1], ![1, 0, 0, 0, 0], ![2, 0, 0, 1, 0], ![2, 0, 1, 0, 0], ![1, 1, 0, 0, 0]]
]
def sUinv5_2 : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ := ![
  Matrix.of ![![0, -1, 0, 0, 2], ![0, 0, 0, 1, -2], ![0, 1, 0, 1, -3], ![0, 0, 1, 0, -2], ![-1, 0, 0, 0, -1]],
  Matrix.of ![![0, -1, 0, 0, 2], ![0, 0, 0, 1, -2], ![0, 0, 1, 0, -3], ![0, 0, 1, 0, -2], ![-1, 0, 0, 0, -1]],
  Matrix.of ![![0, -1, 0, 0, 2], ![0, 0, 0, 1, -2], ![0, 0, 1, 0, -3], ![-1, 0, 0, 0, -2], ![-1, 0, 0, 0, -1]],
  Matrix.of ![![0, -1, 0, 0, 2], ![0, 0, 0, 1, -2], ![0, 0, 1, 0, -3], ![-1, 0, 0, 0, -2], ![0, 0, 0, 0, -1]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -2, 2, -1, 0], ![0, -3, 2, -1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -2, 2, -1, 0], ![0, -3, 2, -1, 0], ![-1, -2, 1, -1, 0], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 2, -1, 0, 1], ![0, -2, 2, -1, 0], ![0, -3, 2, -1, 0], ![-1, -2, 1, -1, 0], ![0, -1, 1, -1, 0]],
  Matrix.of ![![0, 2, 0, -1, 0], ![0, -2, 1, 1, -1], ![-1, -3, 0, 2, -1], ![-1, -2, 0, 1, -1], ![-1, -1, 0, 0, 0]],
  Matrix.of ![![0, 2, 0, -1, 0], ![0, -2, 1, 1, -1], ![-1, -3, 0, 2, -1], ![-1, -2, 0, 1, -1], ![0, -1, 0, 1, -1]],
  Matrix.of ![![0, 2, 0, -1, 0], ![0, -2, 1, 1, -1], ![-1, -3, 0, 2, -1], ![0, -2, 0, 2, -1], ![0, -1, 0, 1, -1]],
  Matrix.of ![![0, 0, 0, 1, -2], ![0, 1, 0, -1, 2], ![0, 0, 1, -2, 3], ![-1, 0, 0, -1, 2], ![0, 0, 0, 0, 1]],
  Matrix.of ![![0, 0, 0, 1, -2], ![0, 1, 0, -1, 2], ![0, 0, 1, -2, 3], ![-1, 0, 0, -1, 2], ![-1, 0, 0, -1, 1]],
  Matrix.of ![![0, 0, 0, 1, -2], ![0, 1, 0, -1, 2], ![0, 0, 1, -2, 3], ![0, 0, 1, -2, 2], ![-1, 0, 0, -1, 1]],
  Matrix.of ![![0, 0, 0, 1, -2], ![0, 1, 0, -1, 2], ![0, 1, 0, -2, 3], ![0, 0, 1, -2, 2], ![-1, 0, 0, -1, 1]],
  Matrix.of ![![0, 1, 0, 0, 0], ![0, -1, 0, 0, 1], ![0, -2, 0, 1, 0], ![0, -2, 1, 0, 0], ![-1, -1, 0, 0, 0]]
]
def rootE5 : Fin 20 → Fin 5 → ℤ := ![
  ![1, 1, 0, 0, 0],
  ![1, -1, 0, 0, 0],
  ![1, 0, 1, 0, 0],
  ![1, 0, -1, 0, 0],
  ![1, 0, 0, 1, 0],
  ![1, 0, 0, -1, 0],
  ![1, 0, 0, 0, 1],
  ![1, 0, 0, 0, -1],
  ![0, 1, 1, 0, 0],
  ![0, 1, -1, 0, 0],
  ![0, 1, 0, 1, 0],
  ![0, 1, 0, -1, 0],
  ![0, 1, 0, 0, 1],
  ![0, 1, 0, 0, -1],
  ![0, 0, 1, 1, 0],
  ![0, 0, 1, -1, 0],
  ![0, 0, 1, 0, 1],
  ![0, 0, 1, 0, -1],
  ![0, 0, 0, 1, 1],
  ![0, 0, 0, 1, -1]
]
def rootB5 : Fin 20 → Fin 5 → ℤ := ![
  ![1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0],
  ![1, 0, -1, 0, 0],
  ![0, 1, 1, 0, 0],
  ![1, 0, -1, -1, 0],
  ![0, 1, 1, 1, 0],
  ![1, 0, -1, -1, -1],
  ![0, 1, 1, 1, 1],
  ![1, -1, -1, 0, 0],
  ![0, 0, 1, 0, 0],
  ![1, -1, -1, -1, 0],
  ![0, 0, 1, 1, 0],
  ![1, -1, -1, -1, -1],
  ![0, 0, 1, 1, 1],
  ![1, -1, -2, -1, 0],
  ![0, 0, 0, 1, 0],
  ![1, -1, -2, -1, -1],
  ![0, 0, 0, 1, 1],
  ![1, -1, -2, -2, -1],
  ![0, 0, 0, 0, 1]
]

/-! ## Section 2: `d = 4` Exact Proof (`γ_4^4 ≤ 4`, `D_4` + `A_4`) -/

private theorem check_utdu_4 :
    (∀ k : Fin 2, P4 k = (L4 k)ᵀ * Matrix.diagonal (D4 k) * L4 k) ∧
    (∀ k : Fin 2, Linv4 k * L4 k = 1) ∧
    (∀ k : Fin 2, (L4 k).IsUpperTriangular ∧ ∀ i, L4 k i i = 1) ∧
    (∀ k : Fin 2, ∀ i : Fin 4, 0 < D4 k i) ∧
    (∀ k : Fin 2, (1 : ℚ) / 4 ≤ ∏ i : Fin 4, D4 k i) := by decide +kernel

private theorem check_B4 :
    Binv4 * matZ2Q B4 = 1 ∧ matZ2Q B4 * Binv4 = 1 ∧
    P4 0 = (matZ2Q B4)ᵀ * Matrix.diagonal (fun _ : Fin 4 => (1 : ℚ) / 2) * matZ2Q B4 := by decide +kernel

private theorem check_D4_facets :
    (U4_F1 * Uinv4_F1 = 1 ∧ Uinv4_F1 * U4_F1 = 1 ∧
     P4 0 + rho4_F1 • ((matZ2Q B4)ᵀ * Fe4_F1 * matZ2Q B4) = (matZ2Q U4_F1)ᵀ * P4 tgt4_F1 * matZ2Q U4_F1) ∧
    (U4_F2a * Uinv4_F2a = 1 ∧ Uinv4_F2a * U4_F2a = 1 ∧
     P4 0 + rho4_F2a • ((matZ2Q B4)ᵀ * Fe4_F2a * matZ2Q B4) = (matZ2Q U4_F2a)ᵀ * P4 tgt4_F2a * matZ2Q U4_F2a) ∧
    (U4_F2b * Uinv4_F2b = 1 ∧ Uinv4_F2b * U4_F2b = 1 ∧
     P4 0 + rho4_F2b • ((matZ2Q B4)ᵀ * Fe4_F2b * matZ2Q B4) = (matZ2Q U4_F2b)ᵀ * P4 tgt4_F2b * matZ2Q U4_F2b) := by decide +kernel

private theorem check_D4_roots :
    (∀ r : Fin 12, rootB4 r ≠ 0) ∧
    (∀ r : Fin 12, B4.mulVec (rootB4 r) = rootE4 r) ∧
    (∀ r : Fin 12, ∑ a : Fin 4, ∑ b : Fin 4, (rootB4 r a : ℚ) * P4 0 a b * (rootB4 r b : ℚ) = 1) := by decide +kernel

private theorem check_A4_simp :
    (∀ j : Fin 10, sv4_1 j ≠ 0) ∧
    (∀ j : Fin 10, ∑ a : Fin 4, ∑ b : Fin 4, (sv4_1 j a : ℚ) * P4 1 a b * (sv4_1 j b : ℚ) = 1) ∧
    (∀ j : Fin 10, sU4_1 j * sUinv4_1 j = 1 ∧ sUinv4_1 j * sU4_1 j = 1 ∧
      P4 1 + (1 : ℚ) • sF4_1 j = (matZ2Q (sU4_1 j))ᵀ * P4 0 * matZ2Q (sU4_1 j)) ∧
    (∀ a b r s : Fin 4, ∑ j : Fin 10, sFZ4_1 j a b * sv4_1 j r * sv4_1 j s =
      1 * ((if a = r ∧ b = s then (1 : ℤ) else 0) + (if a = s ∧ b = r then 1 else 0))) := by decide +kernel

/-- Integer inverse of `B4` on even-sum vectors in `ℤ^4`. -/
private def BinvZ4 (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(x 0 + x 1 + x 2 + x 3) / 2,
    x 0 - (x 0 + x 1 + x 2 + x 3) / 2,
    -(x 2 + x 3),
    -x 3]

private theorem B4_mulVec_BinvZ4 (x : Fin 4 → ℤ) (heven : (x 0 + x 1 + x 2 + x 3) % 2 = 0) :
    B4.mulVec (BinvZ4 x) = x := by
  ext i; fin_cases i <;> (simp [B4, BinvZ4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try omega)

private theorem D4_aut_of_sp (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ V Vinv : Matrix (Fin 4) (Fin 4) ℤ,
      V * Vinv = 1 ∧ Vinv * V = 1 ∧
      B4 * V = spMat σ ε * B4 ∧
      (matZ2Q V)ᵀ * P4 0 * matZ2Q V = P4 0 := by
  have hcol_even : ∀ (τ : Equiv.Perm (Fin 4)) (δ : Fin 4 → ℤ), (∀ i, δ i = 1 ∨ δ i = -1) →
      ∀ j : Fin 4, ((spMat τ δ * B4) 0 j + (spMat τ δ * B4) 1 j + (spMat τ δ * B4) 2 j + (spMat τ δ * B4) 3 j) % 2 = 0 := by
    intro τ δ hδ j
    have hsum_eq : ∀ i : Fin 4, (spMat τ δ * B4) i j = δ i * B4 (τ i) j := fun i => by
      rw [Matrix.mul_apply]; simp only [spMat]
      have : ∀ k : Fin 4, (if k = τ i then δ i else 0) * B4 k j = if k = τ i then δ i * B4 k j else 0 := fun k => by split_ifs <;> ring
      simp_rw [this]; simp
    simp_rw [hsum_eq]
    have hmod_δ : ∀ i : Fin 4, (δ i * B4 (τ i) j) % 2 = (B4 (τ i) j) % 2 := fun i => by
      rcases hδ i with h | h <;> simp [h] <;> omega
    have htot : (∑ i : Fin 4, δ i * B4 (τ i) j) % 2 = (∑ i : Fin 4, B4 (τ i) j) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_int_mod (f := fun i => B4 (τ i) j)]
      congr 1; refine Finset.sum_congr rfl fun i _ => hmod_δ i
    have hperm : ∑ i : Fin 4, B4 (τ i) j = ∑ i : Fin 4, B4 i j := Equiv.sum_comp τ (fun i => B4 i j)
    have hB_even : (∑ i : Fin 4, B4 i j) % 2 = 0 := by fin_cases j <;> decide
    rw [Fin.sum_univ_four] at htot
    rw [htot, hperm, hB_even]
  let mkV : Equiv.Perm (Fin 4) → (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℤ :=
    fun τ δ => Matrix.of fun i j => BinvZ4 (fun r => (spMat τ δ * B4) r j) i
  let V := mkV σ ε
  let σ' := σ.symm
  let ε' : Fin 4 → ℤ := fun i => ε (σ.symm i)
  have hε' : ∀ i, ε' i = 1 ∨ ε' i = -1 := fun i => hε (σ.symm i)
  let Vinv := mkV σ' ε'
  have hBV : B4 * V = spMat σ ε * B4 := by
    ext i j
    have h := congrFun (B4_mulVec_BinvZ4 (fun r => (spMat σ ε * B4) r j) (hcol_even σ ε hε j)) i
    rw [Matrix.mul_apply]; simpa [Matrix.mulVec, dotProduct, V, mkV] using h
  have hBVinv : B4 * Vinv = spMat σ' ε' * B4 := by
    ext i j
    have h := congrFun (B4_mulVec_BinvZ4 (fun r => (spMat σ' ε' * B4) r j) (hcol_even σ' ε' hε' j)) i
    rw [Matrix.mul_apply]; simpa [Matrix.mulVec, dotProduct, Vinv, mkV] using h
  have hS'_eq : spMat σ' ε' = (spMat σ ε)ᵀ := by
    ext a b; simp only [spMat, Matrix.transpose_apply, σ', ε']
    by_cases h : b = σ.symm a
    · subst h; simp
    · have h2 : a ≠ σ b := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
      simp [h, h2]
  have hVVinv : V * Vinv = 1 := by
    apply matZ2Q_inj
    have h1 : matZ2Q B4 * matZ2Q (V * Vinv) = matZ2Q B4 := by
      rw [← matZ2Q_mul, ← Matrix.mul_assoc, hBV, Matrix.mul_assoc, hBVinv, ← Matrix.mul_assoc, hS'_eq,
        spMat_mul_transpose σ ε hε, Matrix.one_mul]
    calc matZ2Q (V * Vinv) = Binv4 * (matZ2Q B4 * matZ2Q (V * Vinv)) := by rw [← Matrix.mul_assoc, check_B4.1, Matrix.one_mul]
      _ = Binv4 * matZ2Q B4 := by rw [h1]
      _ = matZ2Q 1 := by rw [check_B4.1, matZ2Q_one]
  have hVinvV : Vinv * V = 1 := by
    apply matZ2Q_inj
    have h1 : matZ2Q B4 * matZ2Q (Vinv * V) = matZ2Q B4 := by
      rw [← matZ2Q_mul, ← Matrix.mul_assoc, hBVinv, Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, hS'_eq,
        spMat_transpose_mul σ ε hε, Matrix.one_mul]
    calc matZ2Q (Vinv * V) = Binv4 * (matZ2Q B4 * matZ2Q (Vinv * V)) := by rw [← Matrix.mul_assoc, check_B4.1, Matrix.one_mul]
      _ = Binv4 * matZ2Q B4 := by rw [h1]
      _ = matZ2Q 1 := by rw [check_B4.1, matZ2Q_one]
  have hPV : (matZ2Q V)ᵀ * P4 0 * matZ2Q V = P4 0 := by
    rw [check_B4.2.2]
    have hBVQ : matZ2Q B4 * matZ2Q V = matZ2Q (spMat σ ε) * matZ2Q B4 := by
      rw [← matZ2Q_mul, hBV, matZ2Q_mul]
    have hSTS : (matZ2Q (spMat σ ε))ᵀ * matZ2Q (spMat σ ε) = 1 := by
      rw [← matZ2Q_transpose, ← matZ2Q_mul, spMat_transpose_mul σ ε hε, matZ2Q_one]
    have hdiag_comm : Matrix.diagonal (fun _ : Fin 4 => (1 : ℚ) / 2) = ((1 : ℚ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag_comm]
    calc (matZ2Q V)ᵀ * ((matZ2Q B4)ᵀ * (((1 : ℚ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ)) * matZ2Q B4) * matZ2Q V
        = ((1 : ℚ) / 2) • ((matZ2Q B4 * matZ2Q V)ᵀ * (matZ2Q B4 * matZ2Q V)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((1 : ℚ) / 2) • ((matZ2Q B4)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * matZ2Q (spMat σ ε)) * matZ2Q B4) := by
            rw [hBVQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (matZ2Q B4)ᵀ * (((1 : ℚ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ)) * matZ2Q B4 := by
            rw [hSTS]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  exact ⟨V, Vinv, hVVinv, hVinvV, hBV, hPV⟩

/-- Apply any `D_4` facet `Fe` conjugated by signed permutation `(σ, ε)` at a minimizer `(0, U0)`! -/
private theorem D4_sp_facet_nonneg
    {X : Matrix (Fin 4) (Fin 4) ℝ} {U0 U0inv Uf Ufinv : Matrix (Fin 4) (Fin 4) ℤ}
    {Fe : Matrix (Fin 4) (Fin 4) ℚ} {rho : ℚ} {tgt : Fin 2}
    (hrho : 0 < rho)
    (hUf_r : Uf * Ufinv = 1) (hUf_l : Ufinv * Uf = 1)
    (hflip : P4 0 + rho • ((matZ2Q B4)ᵀ * Fe * matZ2Q B4) = (matZ2Q Uf)ᵀ * P4 tgt * matZ2Q Uf)
    (hU0_r : U0 * U0inv = 1) (hU0_l : U0inv * U0 = 1)
    (hmin : ∀ (k : Fin 2) (U Uinv : Matrix (Fin 4) (Fin 4) ℤ), U * Uinv = 1 → Uinv * U = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * matQ2R (P4 0) * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R U)ᵀ * matQ2R (P4 k) * matZ2R U * X))
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    0 ≤ Matrix.trace (matQ2R Fe * (matZ2R (spMat σ ε) * (matZ2R B4 * (matZ2R U0 * X * (matZ2R U0)ᵀ) * (matZ2R B4)ᵀ) * (matZ2R (spMat σ ε))ᵀ)) := by
  obtain ⟨V, Vinv, hVr, hVl, hBV, hPV⟩ := D4_aut_of_sp σ ε hε
  have hflip2 : P4 0 + rho • ((matZ2Q B4)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B4) =
      (matZ2Q (Uf * V))ᵀ * P4 tgt * matZ2Q (Uf * V) := by
    have hconj := congrArg (fun M => (matZ2Q V)ᵀ * M * matZ2Q V) hflip
    rw [Matrix.mul_add, Matrix.add_mul, hPV, Matrix.mul_smul, Matrix.smul_mul] at hconj
    have hBVQ : matZ2Q B4 * matZ2Q V = matZ2Q (spMat σ ε) * matZ2Q B4 := by rw [← matZ2Q_mul, hBV, matZ2Q_mul]
    have hmid : (matZ2Q V)ᵀ * ((matZ2Q B4)ᵀ * Fe * matZ2Q B4) * matZ2Q V =
        (matZ2Q B4)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B4 := by
      calc (matZ2Q V)ᵀ * ((matZ2Q B4)ᵀ * Fe * matZ2Q B4) * matZ2Q V
          = (matZ2Q B4 * matZ2Q V)ᵀ * Fe * (matZ2Q B4 * matZ2Q V) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (matZ2Q B4)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B4 := by
            rw [hBVQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmid] at hconj
    rw [matZ2Q_mul, Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using hconj
  have hUV_r : (Uf * V) * (Vinv * Ufinv) = 1 := by
    calc (Uf * V) * (Vinv * Ufinv) = Uf * (V * Vinv) * Ufinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVr, Matrix.mul_one, hUf_r]
  have hUV_l : (Vinv * Ufinv) * (Uf * V) = 1 := by
    calc (Vinv * Ufinv) * (Uf * V) = Vinv * (Ufinv * Uf) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUf_l, Matrix.mul_one, hVl]
  have htr := trace_facet_nonneg_of_min hrho hUV_r hUV_l hU0_r hU0_l hmin hflip2
  have htr_eq : Matrix.trace (matQ2R ((matZ2Q B4)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B4) * (matZ2R U0 * X * (matZ2R U0)ᵀ)) =
      Matrix.trace (matQ2R Fe * (matZ2R (spMat σ ε) * (matZ2R B4 * (matZ2R U0 * X * (matZ2R U0)ᵀ) * (matZ2R B4)ᵀ) * (matZ2R (spMat σ ε))ᵀ)) := by
    rw [matQ2R_mul, matQ2R_mul, matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_transpose, matQ2R_matZ2Q, matQ2R_matZ2Q]
    let Y := matZ2R U0 * X * (matZ2R U0)ᵀ
    let A := matZ2R (spMat σ ε) * matZ2R B4
    have hlhs : (matZ2R B4)ᵀ * ((matZ2R (spMat σ ε))ᵀ * matQ2R Fe * matZ2R (spMat σ ε)) * matZ2R B4 * Y =
        Aᵀ * (matQ2R Fe * A * Y) := by dsimp only [A, Y]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hlhs, Matrix.trace_mul_comm]
    apply congrArg Matrix.trace
    dsimp only [A, Y]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rwa [htr_eq] at htr

private theorem exactHermite_4_scaled (R_s Q_s : Matrix (Fin 4) (Fin 4) ℝ) (hRQ : R_s * Q_s = 1)
    (hmin_vec : ∀ v : Fin 4 → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin 4, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2) :
    ((1 : ℝ) / 4) ≤ R_s.det ^ 2 := by
  let P4R : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun k => matQ2R (P4 k)
  let L4R : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun k => matQ2R (L4 k)
  let Linv4R : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun k => matQ2R (Linv4 k)
  let D4R : Fin 2 → Fin 4 → ℝ := fun k i => (D4 k i : ℝ)
  have hD_pos : ∀ k i, 0 < D4R k i := fun k i => by dsimp only [D4R]; exact_mod_cast check_utdu_4.2.2.2.1 k i
  have hP_eq : ∀ k, P4R k = (L4R k)ᵀ * Matrix.diagonal (D4R k) * L4R k := fun k => by
    dsimp only [P4R, L4R, D4R]
    have h := congrArg matQ2R (check_utdu_4.1 k)
    rw [matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_diagonal] at h
    exact h
  have hLinv : ∀ k, Linv4R k * L4R k = 1 := fun k => by
    dsimp only [Linv4R, L4R]; rw [← matQ2R_mul, check_utdu_4.2.1 k, matQ2R_one]
  obtain ⟨k0, U0, U0inv, hU0_r, hU0_l, hmin⟩ :=
    exists_voronoi_min (by decide : 0 < 2) P4R L4R Linv4R D4R R_s Q_s hRQ hD_pos hP_eq hLinv
  have hU0_rR : matZ2R U0 * matZ2R U0inv = 1 := by rw [← matZ2R_mul, hU0_r, matZ2R_one]
  have hU0_det : (matZ2R U0).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hU0_r; rw [Matrix.det_mul, Matrix.det_one] at h1
    have hpm := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    have hcast : (matZ2R U0).det = (U0.det : ℝ) := ((Int.castRingHom ℝ).map_det U0).symm
    rw [hcast]; rcases hpm with h | h <;> simp [h]
  have hH_min : ∀ v : Fin 4 → ℤ, v ≠ 0 →
      (1 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) := by
    intro v hv_ne
    let w : Fin 4 → ℤ := U0inv.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 => by
      have h1 : U0.mulVec w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hU0_r, Matrix.one_mulVec]
      rw [hw0, Matrix.mulVec_zero] at h1; exact hv_ne h1.symm
    have hquad : ∑ i : Fin 4, ∑ j : Fin 4, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) =
        ∑ r : Fin 4, (R_s.mulVec (fun j => (w j : ℝ)) r) ^ 2 := by
      have hwR : (fun j => (w j : ℝ)) = (matZ2R U0inv).mulVec (fun j => (v j : ℝ)) := by
        ext j; simp [w, Matrix.mulVec, dotProduct, matZ2R]
      rw [hwR]
      let z := R_s.mulVec ((matZ2R U0inv).mulVec (fun j => (v j : ℝ)))
      have hz : ∀ r, z r = ∑ i : Fin 4, (R_s * matZ2R U0inv) r i * (v i : ℝ) := fun r => by
        dsimp only [z]; rw [Matrix.mulVec_mulVec]; rfl
      calc ∑ i : Fin 4, ∑ j : Fin 4, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ)
          = ∑ i : Fin 4, ∑ j : Fin 4, (v i : ℝ) * (∑ r : Fin 4, (R_s * matZ2R U0inv) r i * (R_s * matZ2R U0inv) r j) * (v j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have he : ((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j =
                  ((R_s * matZ2R U0inv)ᵀ * (R_s * matZ2R U0inv)) i j := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              rw [he, Matrix.mul_apply]; rfl
        _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4, (v i : ℝ) * ((R_s * matZ2R U0inv) r i * (R_s * matZ2R U0inv) r j) * (v j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ r : Fin 4, (∑ i : Fin 4, (R_s * matZ2R U0inv) r i * (v i : ℝ)) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ r : Fin 4, (z r) ^ 2 := by simp_rw [← hz]
    rw [hquad]; exact hmin_vec w hw_ne
  have hprod_ge : ((1 : ℝ) / 4) ≤ ∏ i : Fin 4, D4R k0 i := by
    have hq := check_utdu_4.2.2.2.2 k0
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    simpa [D4R] using hr
  have hL_ut : (L4R k0).IsUpperTriangular := fun i j hij => by
    have := check_utdu_4.2.2.1 k0 |>.1 hij; simp [L4R, matQ2R, this]
  have hL_diag : ∀ i, L4R k0 i i = 1 := fun i => by simp [L4R, matQ2R, (check_utdu_4.2.2.1 k0).2 i]
  let X : Matrix (Fin 4) (Fin 4) ℝ := Q_s * Q_sᵀ
  let Y : Matrix (Fin 4) (Fin 4) ℝ := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hY_symm : Yᵀ = Y := by
    dsimp only [Y, X]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  fin_cases k0
  · -- Case `k0 = 0`: `D_4`!
    obtain ⟨Ye, hYe_def⟩ : ∃ Ye : Matrix (Fin 4) (Fin 4) ℝ, Ye = matZ2R B4 * Y * (matZ2R B4)ᵀ := ⟨_, rfl⟩
    have hYe_symm : ∀ a b : Fin 4, Ye a b = Ye b a :=
      symm_of_transpose_eq (hYe_def.symm ▸ conj_transpose_eq (matZ2R B4) Y hY_symm)
    let s : Fin 4 → ℝ := fun i => Ye i i - ∑ j ∈ Finset.univ.erase i, |Ye i j|
    -- Step 1: `s i ≥ 0` from `F1`!
    have hs_nn : ∀ i : Fin 4, 0 ≤ s i := by
      intro i
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let ε : Fin 4 → ℤ := fun k => if k = 0 then 1 else if 0 ≤ Ye i (σ k) then 1 else -1
      have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k => by dsimp only [ε]; split_ifs <;> simp
      have htr := D4_sp_facet_nonneg (by norm_num [rho4_F1] : 0 < rho4_F1) check_D4_facets.1.1 check_D4_facets.1.2.1
        check_D4_facets.1.2.2 hU0_r hU0_l hmin σ ε hε
      rw [← hYe_def] at htr
      let Z := matZ2R (spMat σ ε) * Ye * (matZ2R (spMat σ ε))ᵀ
      have hZ : ∀ a b, Z a b = (ε a : ℝ) * (ε b : ℝ) * Ye (σ a) (σ b) := spMat_conj_apply σ ε Ye
      have htr_val : Matrix.trace (matQ2R Fe4_F1 * Z) = s i := by
        have h1 : Matrix.trace (matQ2R Fe4_F1 * Z) = Z 0 0 - Z 0 1 - Z 0 2 - Z 0 3 := by
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply, Fin.sum_univ_four, matQ2R, Fe4_F1, Matrix.map_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hZ10 : Z 1 0 = Z 0 1 := by rw [hZ, hZ, hYe_symm]; ring
          have hZ20 : Z 2 0 = Z 0 2 := by rw [hZ, hZ, hYe_symm]; ring
          have hZ30 : Z 3 0 = Z 0 3 := by rw [hZ, hZ, hYe_symm]; ring
          norm_num; linarith only [hZ10, hZ20, hZ30]
        rw [h1]
        have hZ00 : Z 0 0 = Ye i i := by rw [hZ]; simp [σ, ε]
        have hZ0k : ∀ k : Fin 4, k ≠ 0 → Z 0 k = |Ye i (σ k)| := fun k hk => by
          rw [hZ]; simp only [σ, ε, ↓reduceIte, hk, Equiv.swap_apply_left, Int.cast_one, one_mul]
          split_ifs with hle
          · simp [abs_of_nonneg hle]
          · push Not at hle; simp [abs_of_neg hle]
        rw [hZ00, hZ0k 1 (by decide), hZ0k 2 (by decide), hZ0k 3 (by decide)]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, |Ye i j| = |Ye i (σ 1)| + |Ye i (σ 2)| + |Ye i (σ 3)| := by
          have htot : ∑ j : Fin 4, |Ye i j| = |Ye i (σ 0)| + |Ye i (σ 1)| + |Ye i (σ 2)| + |Ye i (σ 3)| := by
            rw [← Equiv.sum_comp σ (fun j => |Ye i j|), Fin.sum_univ_four]
          have her := Finset.add_sum_erase Finset.univ (fun j => |Ye i j|) (Finset.mem_univ i)
          have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
          rw [hσ0] at htot; linarith only [htot, her]
        dsimp only [s]; linarith only [hsum_er]
      rw [← htr_val]; exact htr
    -- Step 2: `2 * s i ≤ ∑ k, s k` from `F2a` & `F2b`!
    have hs_tri : ∀ i : Fin 4, 2 * s i ≤ ∑ k : Fin 4, s k := by
      intro i
      let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let δ : Fin 4 → ℤ := fun k =>
        if k = 0 then 1 else if k = 1 then 1 else if 0 ≤ Ye (τ 1) (τ k) then 1 else -1
      have hδ : ∀ k, δ k = 1 ∨ δ k = -1 := fun k => by dsimp only [δ]; split_ifs <;> simp
      let W := matZ2R (spMat τ δ) * Ye * (matZ2R (spMat τ δ))ᵀ
      have hW : ∀ a b, W a b = (δ a : ℝ) * (δ b : ℝ) * Ye (τ a) (τ b) := spMat_conj_apply τ δ Ye
      have hW_abs : ∀ a b, |W a b| = |Ye (τ a) (τ b)| := fun a b => by
        rw [hW, abs_mul, abs_mul]
        have h1 : |(δ a : ℝ)| = 1 := by rcases hδ a with h | h <;> simp [h]
        have h2 : |(δ b : ℝ)| = 1 := by rcases hδ b with h | h <;> simp [h]
        rw [h1, h2, one_mul, one_mul]
      have hW_diag : ∀ a, W a a = Ye (τ a) (τ a) := fun a => by
        rw [hW]; rcases hδ a with h | h <;> simp [h]
      have hW12 : W 1 2 = |Ye (τ 1) (τ 2)| := by
        rw [hW]; dsimp only [δ]; simp only [show ¬((1:Fin 4)=0) by decide, show ¬((2:Fin 4)=0) by decide,
          show ¬((2:Fin 4)=1) by decide, ↓reduceIte, Int.cast_one, one_mul]
        split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
      have hW13 : W 1 3 = |Ye (τ 1) (τ 3)| := by
        rw [hW]; dsimp only [δ]; simp only [show ¬((1:Fin 4)=0) by decide, show ¬((3:Fin 4)=0) by decide,
          show ¬((3:Fin 4)=1) by decide, ↓reduceIte, Int.cast_one, one_mul]
        split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
      have hgoal_eq : (∑ k : Fin 4, s k) - 2 * s i =
          -W 0 0 + W 1 1 + W 2 2 + W 3 3 - 2 * |W 1 2| - 2 * |W 1 3| - 2 * |W 2 3| := by
        have hsum_s : ∑ k : Fin 4, s k = ∑ k : Fin 4, s (τ k) := (Equiv.sum_comp τ s).symm
        have hsi : s i = s (τ 0) := by simp [τ]
        have hsk : ∀ a : Fin 4, s (τ a) = Ye (τ a) (τ a) - ∑ b ∈ Finset.univ.erase a, |Ye (τ a) (τ b)| := fun a => by
          dsimp only [s]; apply congrArg (Ye (τ a) (τ a) - ·)
          have h1 := Finset.add_sum_erase Finset.univ (fun b => |Ye (τ a) (τ b)|) (Finset.mem_univ a)
          have h2 := Finset.add_sum_erase Finset.univ (fun j => |Ye (τ a) j|) (Finset.mem_univ (τ a))
          have h3 : ∑ b : Fin 4, |Ye (τ a) (τ b)| = ∑ j : Fin 4, |Ye (τ a) j| := Equiv.sum_comp τ (fun j => |Ye (τ a) j|)
          linarith only [h1, h2, h3]
        rw [hsum_s, hsi, Fin.sum_univ_four]
        simp_rw [hsk]
        have he0 : ∑ b ∈ Finset.univ.erase (0 : Fin 4), |Ye (τ 0) (τ b)| = |Ye (τ 0) (τ 1)| + |Ye (τ 0) (τ 2)| + |Ye (τ 0) (τ 3)| := by
          rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]; simp [add_assoc]
        have he1 : ∑ b ∈ Finset.univ.erase (1 : Fin 4), |Ye (τ 1) (τ b)| = |Ye (τ 1) (τ 0)| + |Ye (τ 1) (τ 2)| + |Ye (τ 1) (τ 3)| := by
          rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]; simp [add_assoc]
        have he2 : ∑ b ∈ Finset.univ.erase (2 : Fin 4), |Ye (τ 2) (τ b)| = |Ye (τ 2) (τ 0)| + |Ye (τ 2) (τ 1)| + |Ye (τ 2) (τ 3)| := by
          rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]; simp [add_assoc]
        have he3 : ∑ b ∈ Finset.univ.erase (3 : Fin 4), |Ye (τ 3) (τ b)| = |Ye (τ 3) (τ 0)| + |Ye (τ 3) (τ 1)| + |Ye (τ 3) (τ 2)| := by
          rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]; simp [add_assoc]
        rw [he0, he1, he2, he3, hW_diag, hW_diag, hW_diag, hW_diag, hW_abs, hW_abs, hW_abs]
        have hs10 : |Ye (τ 1) (τ 0)| = |Ye (τ 0) (τ 1)| := by rw [hYe_symm]
        have hs20 : |Ye (τ 2) (τ 0)| = |Ye (τ 0) (τ 2)| := by rw [hYe_symm]
        have hs30 : |Ye (τ 3) (τ 0)| = |Ye (τ 0) (τ 3)| := by rw [hYe_symm]
        have hs21 : |Ye (τ 2) (τ 1)| = |Ye (τ 1) (τ 2)| := by rw [hYe_symm]
        have hs31 : |Ye (τ 3) (τ 1)| = |Ye (τ 1) (τ 3)| := by rw [hYe_symm]
        have hs32 : |Ye (τ 3) (τ 2)| = |Ye (τ 2) (τ 3)| := by rw [hYe_symm]
        linarith only [hs10, hs20, hs30, hs21, hs31, hs32]
      have hW_sym : ∀ a b, W a b = W b a := fun a b => by rw [hW, hW, hYe_symm]; ring
      by_cases h23 : 0 ≤ W 2 3
      · -- `W 2 3 ≥ 0`: use `Fe4_F2a` with `(τ, δ)` directly!
        have htr := D4_sp_facet_nonneg (by norm_num [rho4_F2a] : 0 < rho4_F2a) check_D4_facets.2.1.1 check_D4_facets.2.1.2.1
          check_D4_facets.2.1.2.2 hU0_r hU0_l hmin τ δ hδ
        rw [← hYe_def] at htr
        have hval : Matrix.trace (matQ2R Fe4_F2a * W) =
            -W 0 0 + W 1 1 + W 2 2 + W 3 3 - 2 * W 1 2 - 2 * W 1 3 - 2 * W 2 3 := by
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply, Fin.sum_univ_four, matQ2R, Fe4_F2a, Matrix.map_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num; linarith only [hW_sym 1 2, hW_sym 1 3, hW_sym 2 3]
        have habs12 : |W 1 2| = W 1 2 := by rw [hW_abs, hW12]
        have habs13 : |W 1 3| = W 1 3 := by rw [hW_abs, hW13]
        have habs23 : |W 2 3| = W 2 3 := abs_of_nonneg h23
        linarith only [htr, hval, hgoal_eq, habs12, habs13, habs23]
      · -- `W 2 3 < 0`: use `Fe4_F2b` with `(τ, flip2 δ)` where `flip2` negates index `2`!
        push Not at h23
        let δ2 : Fin 4 → ℤ := fun k => if k = 2 then -δ k else δ k
        have hδ2 : ∀ k, δ2 k = 1 ∨ δ2 k = -1 := fun k => by dsimp only [δ2]; split_ifs <;> rcases hδ k with h | h <;> simp [h]
        have htr := D4_sp_facet_nonneg (by norm_num [rho4_F2b] : 0 < rho4_F2b) check_D4_facets.2.2.1 check_D4_facets.2.2.2.1
          check_D4_facets.2.2.2.2 hU0_r hU0_l hmin τ δ2 hδ2
        rw [← hYe_def] at htr
        let Z := matZ2R (spMat τ δ2) * Ye * (matZ2R (spMat τ δ2))ᵀ
        have hZ : ∀ a b, Z a b = (δ2 a : ℝ) * (δ2 b : ℝ) * Ye (τ a) (τ b) := spMat_conj_apply τ δ2 Ye
        have hZ_sym : ∀ a b, Z a b = Z b a := fun a b => by rw [hZ, hZ, hYe_symm]; ring
        have hval : Matrix.trace (matQ2R Fe4_F2b * Z) =
            -Z 0 0 + Z 1 1 + Z 2 2 + Z 3 3 + 2 * Z 1 2 - 2 * Z 1 3 - 2 * Z 2 3 := by
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply, Fin.sum_univ_four, matQ2R, Fe4_F2b, Matrix.map_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num; linarith only [hZ_sym 1 2, hZ_sym 1 3, hZ_sym 2 3]
        have hZ00 : Z 0 0 = W 0 0 := by rw [hZ, hW]; simp [δ2]
        have hZ11 : Z 1 1 = W 1 1 := by rw [hZ, hW]; simp [δ2]
        have hZ22 : Z 2 2 = W 2 2 := by rw [hZ, hW]; simp [δ2]
        have hZ33 : Z 3 3 = W 3 3 := by rw [hZ, hW]; simp [δ2]
        have hZ12 : Z 1 2 = -W 1 2 := by rw [hZ, hW]; simp [δ2]
        have hZ13 : Z 1 3 = W 1 3 := by rw [hZ, hW]; simp [δ2]
        have hZ23 : Z 2 3 = -W 2 3 := by rw [hZ, hW]; simp [δ2]
        have habs12 : |W 1 2| = W 1 2 := by rw [hW_abs, hW12]
        have habs13 : |W 1 3| = W 1 3 := by rw [hW_abs, hW13]
        have habs23 : |W 2 3| = -W 2 3 := abs_of_neg h23
        linarith only [htr, hval, hgoal_eq, hZ00, hZ11, hZ22, hZ33, hZ12, hZ13, hZ23, habs12, habs13, habs23]
    -- Step 3: Closed-form `K_4` edge weights -> `D_4` 12-root conic decomposition of `Y`!
    obtain ⟨w, hw_d, hw_s, hw_nn, hw_sum⟩ := k4_edge_weights s hs_nn hs_tri
    let lam : Fin 12 → ℝ :=
      ![(w 0 1 + |Ye 0 1| + Ye 0 1) / 2, (w 0 1 + |Ye 0 1| - Ye 0 1) / 2,
        (w 0 2 + |Ye 0 2| + Ye 0 2) / 2, (w 0 2 + |Ye 0 2| - Ye 0 2) / 2,
        (w 0 3 + |Ye 0 3| + Ye 0 3) / 2, (w 0 3 + |Ye 0 3| - Ye 0 3) / 2,
        (w 1 2 + |Ye 1 2| + Ye 1 2) / 2, (w 1 2 + |Ye 1 2| - Ye 1 2) / 2,
        (w 1 3 + |Ye 1 3| + Ye 1 3) / 2, (w 1 3 + |Ye 1 3| - Ye 1 3) / 2,
        (w 2 3 + |Ye 2 3| + Ye 2 3) / 2, (w 2 3 + |Ye 2 3| - Ye 2 3) / 2]
    have hlam_nn : ∀ r : Fin 12, 0 ≤ lam r := fun r => by
      fin_cases r
      · exact (half_sum_add_abs_nonneg (hw_nn 0 1)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 1)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 0 2)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 2)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 0 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 3)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 1 2)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 1 2)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 1 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 1 3)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 2 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 2 3)).2
    have hYe_decomp : Ye = Matrix.of (fun a b => ∑ r : Fin 12, lam r * (rootE4 r a : ℝ) * (rootE4 r b : ℝ)) := by
      have hs0 := hw_sum 0; have hs1 := hw_sum 1; have hs2 := hw_sum 2; have hs3 := hw_sum 3
      rw [Fin.sum_univ_four] at hs0 hs1 hs2 hs3
      dsimp only [s] at hs0 hs1 hs2 hs3
      rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide] at hs0
      rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide] at hs1
      rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide] at hs2
      rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide] at hs3
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (1:Fin 4)≠2 by decide, show (1:Fin 4)≠3 by decide, show (2:Fin 4)≠3 by decide,
        show (0:Fin 4)≠2 by decide, show (0:Fin 4)≠3 by decide, show (0:Fin 4)≠1 by decide,
        or_self, not_false_eq_true] at hs0 hs1 hs2 hs3
      rw [hw_d 0] at hs0
      rw [hw_d 1, hw_s 1 0, hYe_symm 1 0] at hs1
      rw [hw_d 2, hw_s 2 0, hw_s 2 1, hYe_symm 2 0, hYe_symm 2 1] at hs2
      rw [hw_d 3, hw_s 3 0, hw_s 3 1, hw_s 3 2, hYe_symm 3 0, hYe_symm 3 1, hYe_symm 3 2] at hs3
      ext a b
      change Ye a b = ∑ r : Fin 12, lam r * (rootE4 r a : ℝ) * (rootE4 r b : ℝ)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      match a, b with
      | 0, 0 => simp [lam, rootE4]; linarith only [hs0]
      | 1, 1 => simp [lam, rootE4]; linarith only [hs1]
      | 2, 2 => simp [lam, rootE4]; linarith only [hs2]
      | 3, 3 => simp [lam, rootE4]; linarith only [hs3]
      | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => simp [lam, rootE4]; ring
      | 1, 0 | 2, 0 | 3, 0 | 2, 1 | 3, 1 | 3, 2 => simp [lam, rootE4]; rw [hYe_symm]; ring
    have hY_decomp : Y = Matrix.of (fun a b => ∑ r : Fin 12, lam r * (rootB4 r a : ℝ) * (rootB4 r b : ℝ)) := by
      have hBinvB : matQ2R Binv4 * matZ2R B4 = 1 := by
        rw [← matQ2R_matZ2Q, ← matQ2R_mul, check_B4.1, matQ2R_one]
      have hY_from_Ye : Y = matQ2R Binv4 * Ye * (matQ2R Binv4)ᵀ := by
        rw [hYe_def]
        calc Y = (matQ2R Binv4 * matZ2R B4) * Y * (matQ2R Binv4 * matZ2R B4)ᵀ := by rw [hBinvB, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
          _ = matQ2R Binv4 * (matZ2R B4 * Y * (matZ2R B4)ᵀ) * (matQ2R Binv4)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hBinv_root : ∀ r : Fin 12, ∀ a : Fin 4, ∑ k : Fin 4, matQ2R Binv4 a k * (rootE4 r k : ℝ) = (rootB4 r a : ℝ) := fun r a => by
        have hBeq : (fun k => (rootE4 r k : ℝ)) = (matZ2R B4).mulVec (fun j => (rootB4 r j : ℝ)) := by
          ext k; rw [← check_D4_roots.2.1 r]; simp [Matrix.mulVec, dotProduct, matZ2R]
        have hmul := congrFun (by rw [hBeq, Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec] :
          (matQ2R Binv4).mulVec (fun k => (rootE4 r k : ℝ)) = fun j => (rootB4 r j : ℝ)) a
        simpa [Matrix.mulVec, dotProduct] using hmul
      rw [hY_from_Ye, hYe_decomp]
      ext a b
      change (matQ2R Binv4 * Matrix.of (fun a b => ∑ r : Fin 12, lam r * (rootE4 r a : ℝ) * (rootE4 r b : ℝ)) * (matQ2R Binv4)ᵀ) a b =
        ∑ r : Fin 12, lam r * (rootB4 r a : ℝ) * (rootB4 r b : ℝ)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc ∑ k : Fin 4, (∑ l : Fin 4, matQ2R Binv4 a l * (∑ r : Fin 12, lam r * (rootE4 r l : ℝ) * (rootE4 r k : ℝ))) * matQ2R Binv4 b k
          = ∑ k : Fin 4, ∑ l : Fin 4, ∑ r : Fin 12, matQ2R Binv4 a l * (lam r * (rootE4 r l : ℝ) * (rootE4 r k : ℝ)) * matQ2R Binv4 b k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ k : Fin 4, ∑ r : Fin 12, ∑ l : Fin 4, matQ2R Binv4 a l * (lam r * (rootE4 r l : ℝ) * (rootE4 r k : ℝ)) * matQ2R Binv4 b k := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ r : Fin 12, ∑ k : Fin 4, ∑ l : Fin 4, matQ2R Binv4 a l * (lam r * (rootE4 r l : ℝ) * (rootE4 r k : ℝ)) * matQ2R Binv4 b k := Finset.sum_comm
        _ = ∑ r : Fin 12, lam r * (∑ l : Fin 4, matQ2R Binv4 a l * (rootE4 r l : ℝ)) * (∑ k : Fin 4, matQ2R Binv4 b k * (rootE4 r k : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              symm; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ r : Fin 12, lam r * (rootB4 r a : ℝ) * (rootB4 r b : ℝ) := by
              refine Finset.sum_congr rfl fun r _ => by rw [hBinv_root r a, hBinv_root r b]
    have hvs_P : ∀ r : Fin 12, ∑ a : Fin 4, ∑ b : Fin 4, (rootB4 r a : ℝ) * P4R 0 a b * (rootB4 r b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_D4_roots.2.2 r)
      simpa [P4R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) hL_ut hL_diag (hD_pos 0) (hP_eq 0) hRQ hU0_rR hU0_det hH_min rootB4 lam check_D4_roots.1 hlam_nn hvs_P hY_decomp)
  · -- Case `k0 = 1`: `A_4` (simplicial)!
    let lam : Fin 10 → ℝ := fun j => Matrix.trace (matQ2R (sF4_1 j) * Y)
    have hlam_nn : ∀ j : Fin 10, 0 ≤ lam j := fun j =>
      trace_facet_nonneg_of_min (by decide : (0 : ℚ) < 1) (check_A4_simp.2.2.1 j).1 (check_A4_simp.2.2.1 j).2.1
        hU0_r hU0_l hmin (check_A4_simp.2.2.1 j).2.2
    have hY_decomp : Y = Matrix.of (fun r s => ∑ j : Fin 10, lam j * (sv4_1 j r : ℝ) * (sv4_1 j s : ℝ)) :=
      symm_eq_simp_decomp_Z (scale := 2) (halfScale := 1) (by norm_num) (by decide) sv4_1 sFZ4_1 check_A4_simp.2.2.2 Y hY_symm
    have hvs_P : ∀ j : Fin 10, ∑ a : Fin 4, ∑ b : Fin 4, (sv4_1 j a : ℝ) * P4R 1 a b * (sv4_1 j b : ℝ) = 1 := fun j => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_A4_simp.2.1 j)
      simpa [P4R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) hL_ut hL_diag (hD_pos 1) (hP_eq 1) hRQ hU0_rR hU0_det hH_min sv4_1 lam check_A4_simp.1 hlam_nn hvs_P hY_decomp)

/-- **Exact Hermite constant in dimension 4 (`γ_4^4 ≤ 4`, i.e. `γ_4² ≤ √2`, attained by `D_4`)!** -/
theorem exactHermite_4 (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR_ut : R.IsUpperTriangular) (hR_pos : ∀ i : Fin 4, 0 < R i i) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 4, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((4 : ℝ) ^ ((1 : ℝ) / 4)) * (∏ i : Fin 4, R i i ^ 2) ^ ((1 : ℝ) / 4) := by
  have h := upperTriangular_of_scaled_det_ge (by decide : 0 < 4) (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    exactHermite_4_scaled R hR_ut hR_pos
  have hc : ((1 : ℝ) / 4) ^ (-(1 : ℝ) / ((4 : Nat) : ℝ)) = (4 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; norm_num
  rw [hc] at h; simpa only [Nat.cast_ofNat] using h

/-! ## Section 3: `d = 5` Exact Proof (`γ_5^5 ≤ 8`, `D_5` + `A_5` + `A_5^3`, Korkine–Zolotarev 1877!) -/

private theorem check_utdu_5 :
    (∀ k : Fin 3, P5 k = (L5 k)ᵀ * Matrix.diagonal (D5 k) * L5 k) ∧
    (∀ k : Fin 3, Linv5 k * L5 k = 1) ∧
    (∀ k : Fin 3, (L5 k).IsUpperTriangular ∧ ∀ i, L5 k i i = 1) ∧
    (∀ k : Fin 3, ∀ i : Fin 5, 0 < D5 k i) ∧
    (∀ k : Fin 3, (1 : ℚ) / 8 ≤ ∏ i : Fin 5, D5 k i) := by decide +kernel

private theorem check_B5 :
    Binv5 * matZ2Q B5 = 1 ∧ matZ2Q B5 * Binv5 = 1 ∧
    P5 0 = (matZ2Q B5)ᵀ * Matrix.diagonal (fun _ : Fin 5 => (1 : ℚ) / 2) * matZ2Q B5 := by decide +kernel

private theorem check_D5_facets :
    (U5_F1 * Uinv5_F1 = 1 ∧ Uinv5_F1 * U5_F1 = 1 ∧
     P5 0 + rho5_F1 • ((matZ2Q B5)ᵀ * Fe5_F1 * matZ2Q B5) = (matZ2Q U5_F1)ᵀ * P5 tgt5_F1 * matZ2Q U5_F1) ∧
    (U5_F2a * Uinv5_F2a = 1 ∧ Uinv5_F2a * U5_F2a = 1 ∧
     P5 0 + rho5_F2a • ((matZ2Q B5)ᵀ * Fe5_F2a * matZ2Q B5) = (matZ2Q U5_F2a)ᵀ * P5 tgt5_F2a * matZ2Q U5_F2a) ∧
    (U5_F2b * Uinv5_F2b = 1 ∧ Uinv5_F2b * U5_F2b = 1 ∧
     P5 0 + rho5_F2b • ((matZ2Q B5)ᵀ * Fe5_F2b * matZ2Q B5) = (matZ2Q U5_F2b)ᵀ * P5 tgt5_F2b * matZ2Q U5_F2b) ∧
    (U5_F2c * Uinv5_F2c = 1 ∧ Uinv5_F2c * U5_F2c = 1 ∧
     P5 0 + rho5_F2c • ((matZ2Q B5)ᵀ * Fe5_F2c * matZ2Q B5) = (matZ2Q U5_F2c)ᵀ * P5 tgt5_F2c * matZ2Q U5_F2c) := by decide +kernel

private theorem check_D5_roots :
    (∀ r : Fin 20, rootB5 r ≠ 0) ∧
    (∀ r : Fin 20, B5.mulVec (rootB5 r) = rootE5 r) ∧
    (∀ r : Fin 20, ∑ a : Fin 5, ∑ b : Fin 5, (rootB5 r a : ℚ) * P5 0 a b * (rootB5 r b : ℚ) = 1) := by decide +kernel

private theorem check_A5_simp :
    (∀ j : Fin 15, sv5_1 j ≠ 0) ∧
    (∀ j : Fin 15, ∑ a : Fin 5, ∑ b : Fin 5, (sv5_1 j a : ℚ) * P5 1 a b * (sv5_1 j b : ℚ) = 1) ∧
    (∀ j : Fin 15, sU5_1 j * sUinv5_1 j = 1 ∧ sUinv5_1 j * sU5_1 j = 1 ∧
      P5 1 + (1 : ℚ) • sF5_1 j = (matZ2Q (sU5_1 j))ᵀ * P5 0 * matZ2Q (sU5_1 j)) ∧
    (∀ a b r s : Fin 5, ∑ j : Fin 15, sFZ5_1 j a b * sv5_1 j r * sv5_1 j s =
      1 * ((if a = r ∧ b = s then (1 : ℤ) else 0) + (if a = s ∧ b = r then 1 else 0))) := by decide +kernel

private theorem check_A53_simp :
    (∀ j : Fin 15, sv5_2 j ≠ 0) ∧
    (∀ j : Fin 15, ∑ a : Fin 5, ∑ b : Fin 5, (sv5_2 j a : ℚ) * P5 2 a b * (sv5_2 j b : ℚ) = 1) ∧
    (∀ j : Fin 15, sU5_2 j * sUinv5_2 j = 1 ∧ sUinv5_2 j * sU5_2 j = 1 ∧
      P5 2 + (1 : ℚ) • sF5_2 j = (matZ2Q (sU5_2 j))ᵀ * P5 0 * matZ2Q (sU5_2 j)) ∧
    (∀ a b r s : Fin 5, ∑ j : Fin 15, sFZ5_2 j a b * sv5_2 j r * sv5_2 j s =
      2 * ((if a = r ∧ b = s then (1 : ℤ) else 0) + (if a = s ∧ b = r then 1 else 0))) := by decide +kernel

/-- Integer inverse of `B5` on even-sum vectors in `ℤ^5`. -/
private def BinvZ5 (x : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![(x 0 + x 1 + x 2 + x 3 + x 4) / 2,
    x 0 - (x 0 + x 1 + x 2 + x 3 + x 4) / 2,
    -(x 2 + x 3 + x 4),
    -(x 3 + x 4),
    -x 4]

private theorem B5_mulVec_BinvZ5 (x : Fin 5 → ℤ) (heven : (x 0 + x 1 + x 2 + x 3 + x 4) % 2 = 0) :
    B5.mulVec (BinvZ5 x) = x := by
  ext i; fin_cases i <;> (simp [B5, BinvZ5, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; try omega)

private theorem D5_aut_of_sp (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ V Vinv : Matrix (Fin 5) (Fin 5) ℤ,
      V * Vinv = 1 ∧ Vinv * V = 1 ∧
      B5 * V = spMat σ ε * B5 ∧
      (matZ2Q V)ᵀ * P5 0 * matZ2Q V = P5 0 := by
  have hcol_even : ∀ (τ : Equiv.Perm (Fin 5)) (δ : Fin 5 → ℤ), (∀ i, δ i = 1 ∨ δ i = -1) →
      ∀ j : Fin 5, ((spMat τ δ * B5) 0 j + (spMat τ δ * B5) 1 j + (spMat τ δ * B5) 2 j + (spMat τ δ * B5) 3 j + (spMat τ δ * B5) 4 j) % 2 = 0 := by
    intro τ δ hδ j
    have hsum_eq : ∀ i : Fin 5, (spMat τ δ * B5) i j = δ i * B5 (τ i) j := fun i => by
      rw [Matrix.mul_apply]; simp only [spMat]
      have : ∀ k : Fin 5, (if k = τ i then δ i else 0) * B5 k j = if k = τ i then δ i * B5 k j else 0 := fun k => by split_ifs <;> ring
      simp_rw [this]; simp
    simp_rw [hsum_eq]
    have hmod_δ : ∀ i : Fin 5, (δ i * B5 (τ i) j) % 2 = (B5 (τ i) j) % 2 := fun i => by
      rcases hδ i with h | h <;> simp [h] <;> omega
    have htot : (∑ i : Fin 5, δ i * B5 (τ i) j) % 2 = (∑ i : Fin 5, B5 (τ i) j) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_int_mod (f := fun i => B5 (τ i) j)]
      congr 1; refine Finset.sum_congr rfl fun i _ => hmod_δ i
    have hperm : ∑ i : Fin 5, B5 (τ i) j = ∑ i : Fin 5, B5 i j := Equiv.sum_comp τ (fun i => B5 i j)
    have hB_even : (∑ i : Fin 5, B5 i j) % 2 = 0 := by fin_cases j <;> decide
    rw [Fin.sum_univ_five] at htot
    rw [htot, hperm, hB_even]
  let mkV : Equiv.Perm (Fin 5) → (Fin 5 → ℤ) → Matrix (Fin 5) (Fin 5) ℤ :=
    fun τ δ => Matrix.of fun i j => BinvZ5 (fun r => (spMat τ δ * B5) r j) i
  let V := mkV σ ε
  let σ' := σ.symm
  let ε' : Fin 5 → ℤ := fun i => ε (σ.symm i)
  have hε' : ∀ i, ε' i = 1 ∨ ε' i = -1 := fun i => hε (σ.symm i)
  let Vinv := mkV σ' ε'
  have hBV : B5 * V = spMat σ ε * B5 := by
    ext i j
    have h := congrFun (B5_mulVec_BinvZ5 (fun r => (spMat σ ε * B5) r j) (hcol_even σ ε hε j)) i
    rw [Matrix.mul_apply]; simpa [Matrix.mulVec, dotProduct, V, mkV] using h
  have hBVinv : B5 * Vinv = spMat σ' ε' * B5 := by
    ext i j
    have h := congrFun (B5_mulVec_BinvZ5 (fun r => (spMat σ' ε' * B5) r j) (hcol_even σ' ε' hε' j)) i
    rw [Matrix.mul_apply]; simpa [Matrix.mulVec, dotProduct, Vinv, mkV] using h
  have hS'_eq : spMat σ' ε' = (spMat σ ε)ᵀ := by
    ext a b; simp only [spMat, Matrix.transpose_apply, σ', ε']
    by_cases h : b = σ.symm a
    · subst h; simp
    · have h2 : a ≠ σ b := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
      simp [h, h2]
  have hVVinv : V * Vinv = 1 := by
    apply matZ2Q_inj
    have h1 : matZ2Q B5 * matZ2Q (V * Vinv) = matZ2Q B5 := by
      rw [← matZ2Q_mul, ← Matrix.mul_assoc, hBV, Matrix.mul_assoc, hBVinv, ← Matrix.mul_assoc, hS'_eq,
        spMat_mul_transpose σ ε hε, Matrix.one_mul]
    calc matZ2Q (V * Vinv) = Binv5 * (matZ2Q B5 * matZ2Q (V * Vinv)) := by rw [← Matrix.mul_assoc, check_B5.1, Matrix.one_mul]
      _ = Binv5 * matZ2Q B5 := by rw [h1]
      _ = matZ2Q 1 := by rw [check_B5.1, matZ2Q_one]
  have hVinvV : Vinv * V = 1 := by
    apply matZ2Q_inj
    have h1 : matZ2Q B5 * matZ2Q (Vinv * V) = matZ2Q B5 := by
      rw [← matZ2Q_mul, ← Matrix.mul_assoc, hBVinv, Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, hS'_eq,
        spMat_transpose_mul σ ε hε, Matrix.one_mul]
    calc matZ2Q (Vinv * V) = Binv5 * (matZ2Q B5 * matZ2Q (Vinv * V)) := by rw [← Matrix.mul_assoc, check_B5.1, Matrix.one_mul]
      _ = Binv5 * matZ2Q B5 := by rw [h1]
      _ = matZ2Q 1 := by rw [check_B5.1, matZ2Q_one]
  have hPV : (matZ2Q V)ᵀ * P5 0 * matZ2Q V = P5 0 := by
    rw [check_B5.2.2]
    have hBVQ : matZ2Q B5 * matZ2Q V = matZ2Q (spMat σ ε) * matZ2Q B5 := by
      rw [← matZ2Q_mul, hBV, matZ2Q_mul]
    have hSTS : (matZ2Q (spMat σ ε))ᵀ * matZ2Q (spMat σ ε) = 1 := by
      rw [← matZ2Q_transpose, ← matZ2Q_mul, spMat_transpose_mul σ ε hε, matZ2Q_one]
    have hdiag_comm : Matrix.diagonal (fun _ : Fin 5 => (1 : ℚ) / 2) = ((1 : ℚ) / 2) • (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag_comm]
    calc (matZ2Q V)ᵀ * ((matZ2Q B5)ᵀ * (((1 : ℚ) / 2) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) * matZ2Q B5) * matZ2Q V
        = ((1 : ℚ) / 2) • ((matZ2Q B5 * matZ2Q V)ᵀ * (matZ2Q B5 * matZ2Q V)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((1 : ℚ) / 2) • ((matZ2Q B5)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * matZ2Q (spMat σ ε)) * matZ2Q B5) := by
            rw [hBVQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (matZ2Q B5)ᵀ * (((1 : ℚ) / 2) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) * matZ2Q B5 := by
            rw [hSTS]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  exact ⟨V, Vinv, hVVinv, hVinvV, hBV, hPV⟩

/-- Apply any `D_5` facet `Fe` conjugated by signed permutation `(σ, ε)` at a minimizer `(0, U0)`! -/
private theorem D5_sp_facet_nonneg
    {X : Matrix (Fin 5) (Fin 5) ℝ} {U0 U0inv Uf Ufinv : Matrix (Fin 5) (Fin 5) ℤ}
    {Fe : Matrix (Fin 5) (Fin 5) ℚ} {rho : ℚ} {tgt : Fin 3}
    (hrho : 0 < rho)
    (hUf_r : Uf * Ufinv = 1) (hUf_l : Ufinv * Uf = 1)
    (hflip : P5 0 + rho • ((matZ2Q B5)ᵀ * Fe * matZ2Q B5) = (matZ2Q Uf)ᵀ * P5 tgt * matZ2Q Uf)
    (hU0_r : U0 * U0inv = 1) (hU0_l : U0inv * U0 = 1)
    (hmin : ∀ (k : Fin 3) (U Uinv : Matrix (Fin 5) (Fin 5) ℤ), U * Uinv = 1 → Uinv * U = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * matQ2R (P5 0) * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R U)ᵀ * matQ2R (P5 k) * matZ2R U * X))
    (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    0 ≤ Matrix.trace (matQ2R Fe * (matZ2R (spMat σ ε) * (matZ2R B5 * (matZ2R U0 * X * (matZ2R U0)ᵀ) * (matZ2R B5)ᵀ) * (matZ2R (spMat σ ε))ᵀ)) := by
  obtain ⟨V, Vinv, hVr, hVl, hBV, hPV⟩ := D5_aut_of_sp σ ε hε
  have hflip2 : P5 0 + rho • ((matZ2Q B5)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B5) =
      (matZ2Q (Uf * V))ᵀ * P5 tgt * matZ2Q (Uf * V) := by
    have hconj := congrArg (fun M => (matZ2Q V)ᵀ * M * matZ2Q V) hflip
    rw [Matrix.mul_add, Matrix.add_mul, hPV, Matrix.mul_smul, Matrix.smul_mul] at hconj
    have hBVQ : matZ2Q B5 * matZ2Q V = matZ2Q (spMat σ ε) * matZ2Q B5 := by rw [← matZ2Q_mul, hBV, matZ2Q_mul]
    have hmid : (matZ2Q V)ᵀ * ((matZ2Q B5)ᵀ * Fe * matZ2Q B5) * matZ2Q V =
        (matZ2Q B5)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B5 := by
      calc (matZ2Q V)ᵀ * ((matZ2Q B5)ᵀ * Fe * matZ2Q B5) * matZ2Q V
          = (matZ2Q B5 * matZ2Q V)ᵀ * Fe * (matZ2Q B5 * matZ2Q V) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (matZ2Q B5)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B5 := by
            rw [hBVQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmid] at hconj
    rw [matZ2Q_mul, Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using hconj
  have hUV_r : (Uf * V) * (Vinv * Ufinv) = 1 := by
    calc (Uf * V) * (Vinv * Ufinv) = Uf * (V * Vinv) * Ufinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVr, Matrix.mul_one, hUf_r]
  have hUV_l : (Vinv * Ufinv) * (Uf * V) = 1 := by
    calc (Vinv * Ufinv) * (Uf * V) = Vinv * (Ufinv * Uf) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUf_l, Matrix.mul_one, hVl]
  have htr := trace_facet_nonneg_of_min hrho hUV_r hUV_l hU0_r hU0_l hmin hflip2
  have htr_eq : Matrix.trace (matQ2R ((matZ2Q B5)ᵀ * ((matZ2Q (spMat σ ε))ᵀ * Fe * matZ2Q (spMat σ ε)) * matZ2Q B5) * (matZ2R U0 * X * (matZ2R U0)ᵀ)) =
      Matrix.trace (matQ2R Fe * (matZ2R (spMat σ ε) * (matZ2R B5 * (matZ2R U0 * X * (matZ2R U0)ᵀ) * (matZ2R B5)ᵀ) * (matZ2R (spMat σ ε))ᵀ)) := by
    rw [matQ2R_mul, matQ2R_mul, matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_transpose, matQ2R_matZ2Q, matQ2R_matZ2Q]
    let Y := matZ2R U0 * X * (matZ2R U0)ᵀ
    let A := matZ2R (spMat σ ε) * matZ2R B5
    have hlhs : (matZ2R B5)ᵀ * ((matZ2R (spMat σ ε))ᵀ * matQ2R Fe * matZ2R (spMat σ ε)) * matZ2R B5 * Y =
        Aᵀ * (matQ2R Fe * A * Y) := by dsimp only [A, Y]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hlhs, Matrix.trace_mul_comm]
    apply congrArg Matrix.trace
    dsimp only [A, Y]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rwa [htr_eq] at htr

/-- The 8-case signed-`K_4` switching table covering ALL `2^3 = 8` normalized sign patterns on `{2, 3, 4}`
using the three `D_5` `F2` facet orbits `Fe5_F2a`, `Fe5_F2b`, `Fe5_F2c`! -/
private def d5SwitchWhich (b23 b24 b34 : Bool) : Fin 3 :=
  match b23, b24, b34 with
  | false, false, false => 0  -- F2a
  | true, true, true => 2     -- F2c
  | _, _, _ => 1              -- F2b

private def d5SwitchFe : Fin 3 → Matrix (Fin 5) (Fin 5) ℚ :=
  ![Fe5_F2a, Fe5_F2b, Fe5_F2c]

private def d5SwitchPerm (b23 b24 b34 : Bool) : Fin 5 → Fin 5 :=
  match b23, b24, b34 with
  | false, false, false => ![0, 1, 2, 3, 4]
  | false, false, true  => ![0, 3, 4, 1, 2]
  | false, true,  false => ![0, 3, 1, 4, 2]
  | false, true,  true  => ![0, 1, 3, 4, 2]
  | true,  false, false => ![0, 3, 1, 2, 4]
  | true,  false, true  => ![0, 1, 3, 2, 4]
  | true,  true,  false => ![0, 1, 2, 3, 4]
  | true,  true,  true  => ![0, 1, 2, 3, 4]

private def d5SwitchPermInv (b23 b24 b34 : Bool) : Fin 5 → Fin 5 :=
  match b23, b24, b34 with
  | false, false, false => ![0, 1, 2, 3, 4]
  | false, false, true  => ![0, 3, 4, 1, 2]
  | false, true,  false => ![0, 2, 4, 1, 3]
  | false, true,  true  => ![0, 1, 4, 2, 3]
  | true,  false, false => ![0, 2, 3, 1, 4]
  | true,  false, true  => ![0, 1, 3, 2, 4]
  | true,  true,  false => ![0, 1, 2, 3, 4]
  | true,  true,  true  => ![0, 1, 2, 3, 4]

private def d5SwitchEps (b23 b24 b34 : Bool) : Fin 5 → ℤ :=
  match b23, b24, b34 with
  | false, false, false => ![1, 1, 1, 1, 1]
  | false, false, true  => ![1, 1, 1, 1, 1]
  | false, true,  false => ![1, 1, 1, 1, 1]
  | false, true,  true  => ![1, 1, 1, 1, -1]
  | true,  false, false => ![1, 1, 1, 1, 1]
  | true,  false, true  => ![1, 1, 1, -1, 1]
  | true,  true,  false => ![1, 1, -1, 1, 1]
  | true,  true,  true  => ![1, 1, -1, 1, 1]

private def d5TargetMat (b23 b24 b34 : Bool) : Matrix (Fin 5) (Fin 5) ℚ :=
  let s23 : ℚ := if b23 then 1 else -1
  let s24 : ℚ := if b24 then 1 else -1
  let s34 : ℚ := if b34 then 1 else -1
  Matrix.of ![
    ![-1, 0, 0, 0, 0],
    ![ 0, 1, -1, -1, -1],
    ![ 0, -1, 1, s23, s24],
    ![ 0, -1, s23, 1, s34],
    ![ 0, -1, s24, s34, 1]
  ]

private theorem check_d5Switch :
    (∀ b23 b24 b34 : Bool, ∀ i : Fin 5, d5SwitchPermInv b23 b24 b34 (d5SwitchPerm b23 b24 b34 i) = i ∧
      d5SwitchPerm b23 b24 b34 (d5SwitchPermInv b23 b24 b34 i) = i) ∧
    (∀ b23 b24 b34 : Bool, ∀ i : Fin 5, d5SwitchEps b23 b24 b34 i = 1 ∨ d5SwitchEps b23 b24 b34 i = -1) ∧
    (∀ b23 b24 b34 : Bool, ∀ a b : Fin 5,
      (d5SwitchEps b23 b24 b34 a : ℚ) * (d5SwitchEps b23 b24 b34 b : ℚ) *
        d5SwitchFe (d5SwitchWhich b23 b24 b34) (d5SwitchPerm b23 b24 b34 a) (d5SwitchPerm b23 b24 b34 b) =
      d5TargetMat b23 b24 b34 a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b23 b24 b34; cases b23 <;> cases b24 <;> cases b34 <;> decide +kernel
  · intro b23 b24 b34; cases b23 <;> cases b24 <;> cases b34 <;> decide +kernel
  · intro b23 b24 b34 a b
    cases b23 <;> cases b24 <;> cases b34 <;> fin_cases a <;> fin_cases b <;>
      simp [d5SwitchEps, d5SwitchFe, d5SwitchWhich, d5SwitchPerm, d5TargetMat, Fe5_F2a, Fe5_F2b, Fe5_F2c]

private theorem exactHermite_5_scaled (R_s Q_s : Matrix (Fin 5) (Fin 5) ℝ) (hRQ : R_s * Q_s = 1)
    (hmin_vec : ∀ v : Fin 5 → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin 5, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2) :
    ((1 : ℝ) / 8) ≤ R_s.det ^ 2 := by
  let P5R : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := fun k => matQ2R (P5 k)
  let L5R : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := fun k => matQ2R (L5 k)
  let Linv5R : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := fun k => matQ2R (Linv5 k)
  let D5R : Fin 3 → Fin 5 → ℝ := fun k i => (D5 k i : ℝ)
  have hD_pos : ∀ k i, 0 < D5R k i := fun k i => by dsimp only [D5R]; exact_mod_cast check_utdu_5.2.2.2.1 k i
  have hP_eq : ∀ k, P5R k = (L5R k)ᵀ * Matrix.diagonal (D5R k) * L5R k := fun k => by
    dsimp only [P5R, L5R, D5R]
    have h := congrArg matQ2R (check_utdu_5.1 k)
    rw [matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_diagonal] at h
    exact h
  have hLinv : ∀ k, Linv5R k * L5R k = 1 := fun k => by
    dsimp only [Linv5R, L5R]; rw [← matQ2R_mul, check_utdu_5.2.1 k, matQ2R_one]
  obtain ⟨k0, U0, U0inv, hU0_r, hU0_l, hmin⟩ :=
    exists_voronoi_min (by decide : 0 < 3) P5R L5R Linv5R D5R R_s Q_s hRQ hD_pos hP_eq hLinv
  have hU0_rR : matZ2R U0 * matZ2R U0inv = 1 := by rw [← matZ2R_mul, hU0_r, matZ2R_one]
  have hU0_det : (matZ2R U0).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hU0_r; rw [Matrix.det_mul, Matrix.det_one] at h1
    have hpm := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    have hcast : (matZ2R U0).det = (U0.det : ℝ) := ((Int.castRingHom ℝ).map_det U0).symm
    rw [hcast]; rcases hpm with h | h <;> simp [h]
  have hH_min : ∀ v : Fin 5 → ℤ, v ≠ 0 →
      (1 : ℝ) ≤ ∑ i : Fin 5, ∑ j : Fin 5, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) := by
    intro v hv_ne
    let w : Fin 5 → ℤ := U0inv.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 => by
      have h1 : U0.mulVec w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hU0_r, Matrix.one_mulVec]
      rw [hw0, Matrix.mulVec_zero] at h1; exact hv_ne h1.symm
    have hquad : ∑ i : Fin 5, ∑ j : Fin 5, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) =
        ∑ r : Fin 5, (R_s.mulVec (fun j => (w j : ℝ)) r) ^ 2 := by
      have hwR : (fun j => (w j : ℝ)) = (matZ2R U0inv).mulVec (fun j => (v j : ℝ)) := by
        ext j; simp [w, Matrix.mulVec, dotProduct, matZ2R]
      rw [hwR]
      let z := R_s.mulVec ((matZ2R U0inv).mulVec (fun j => (v j : ℝ)))
      have hz : ∀ r, z r = ∑ i : Fin 5, (R_s * matZ2R U0inv) r i * (v i : ℝ) := fun r => by
        dsimp only [z]; rw [Matrix.mulVec_mulVec]; rfl
      calc ∑ i : Fin 5, ∑ j : Fin 5, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ)
          = ∑ i : Fin 5, ∑ j : Fin 5, (v i : ℝ) * (∑ r : Fin 5, (R_s * matZ2R U0inv) r i * (R_s * matZ2R U0inv) r j) * (v j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have he : ((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j =
                  ((R_s * matZ2R U0inv)ᵀ * (R_s * matZ2R U0inv)) i j := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              rw [he, Matrix.mul_apply]; rfl
        _ = ∑ i : Fin 5, ∑ r : Fin 5, ∑ j : Fin 5, (v i : ℝ) * ((R_s * matZ2R U0inv) r i * (R_s * matZ2R U0inv) r j) * (v j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ r : Fin 5, (∑ i : Fin 5, (R_s * matZ2R U0inv) r i * (v i : ℝ)) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ r : Fin 5, (z r) ^ 2 := by simp_rw [← hz]
    rw [hquad]; exact hmin_vec w hw_ne
  have hprod_ge : ((1 : ℝ) / 8) ≤ ∏ i : Fin 5, D5R k0 i := by
    have hq := check_utdu_5.2.2.2.2 k0
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    simpa [D5R] using hr
  have hL_ut : (L5R k0).IsUpperTriangular := fun i j hij => by
    have := check_utdu_5.2.2.1 k0 |>.1 hij; simp [L5R, matQ2R, this]
  have hL_diag : ∀ i, L5R k0 i i = 1 := fun i => by simp [L5R, matQ2R, (check_utdu_5.2.2.1 k0).2 i]
  let X : Matrix (Fin 5) (Fin 5) ℝ := Q_s * Q_sᵀ
  let Y : Matrix (Fin 5) (Fin 5) ℝ := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hY_symm : Yᵀ = Y := by
    dsimp only [Y, X]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  fin_cases k0
  · -- Case `k0 = 0`: `D_5`!
    obtain ⟨Ye, hYe_def⟩ : ∃ Ye : Matrix (Fin 5) (Fin 5) ℝ, Ye = matZ2R B5 * Y * (matZ2R B5)ᵀ := ⟨_, rfl⟩
    have hYe_symm : ∀ a b : Fin 5, Ye a b = Ye b a :=
      symm_of_transpose_eq (hYe_def.symm ▸ conj_transpose_eq (matZ2R B5) Y hY_symm)
    let s : Fin 5 → ℝ := fun i => Ye i i - ∑ j ∈ Finset.univ.erase i, |Ye i j|
    -- Step 1: `s i ≥ 0` from `Fe5_F1`!
    have hs_nn : ∀ i : Fin 5, 0 ≤ s i := by
      intro i
      let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      let ε : Fin 5 → ℤ := fun k => if k = 0 then 1 else if 0 ≤ Ye i (σ k) then 1 else -1
      have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k => by dsimp only [ε]; split_ifs <;> simp
      have htr := D5_sp_facet_nonneg (by norm_num [rho5_F1] : 0 < rho5_F1) check_D5_facets.1.1 check_D5_facets.1.2.1
        check_D5_facets.1.2.2 hU0_r hU0_l hmin σ ε hε
      rw [← hYe_def] at htr
      let Z := matZ2R (spMat σ ε) * Ye * (matZ2R (spMat σ ε))ᵀ
      have hZ : ∀ a b, Z a b = (ε a : ℝ) * (ε b : ℝ) * Ye (σ a) (σ b) := spMat_conj_apply σ ε Ye
      have htr_val : Matrix.trace (matQ2R Fe5_F1 * Z) = s i := by
        have h1 : Matrix.trace (matQ2R Fe5_F1 * Z) = Z 0 0 - Z 0 1 - Z 0 2 - Z 0 3 - Z 0 4 := by
          unfold Matrix.trace Matrix.diag
          simp only [Matrix.mul_apply, Fin.sum_univ_five, matQ2R, Fe5_F1, Matrix.map_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hZ10 : Z 1 0 = Z 0 1 := by rw [hZ, hZ, hYe_symm]; ring
          have hZ20 : Z 2 0 = Z 0 2 := by rw [hZ, hZ, hYe_symm]; ring
          have hZ30 : Z 3 0 = Z 0 3 := by rw [hZ, hZ, hYe_symm]; ring
          have hZ40 : Z 4 0 = Z 0 4 := by rw [hZ, hZ, hYe_symm]; ring
          norm_num; linarith only [hZ10, hZ20, hZ30, hZ40]
        rw [h1]
        have hZ00 : Z 0 0 = Ye i i := by rw [hZ]; simp [σ, ε]
        have hZ0k : ∀ k : Fin 5, k ≠ 0 → Z 0 k = |Ye i (σ k)| := fun k hk => by
          rw [hZ]; simp only [σ, ε, ↓reduceIte, hk, Equiv.swap_apply_left, Int.cast_one, one_mul]
          split_ifs with hle
          · simp [abs_of_nonneg hle]
          · push Not at hle; simp [abs_of_neg hle]
        rw [hZ00, hZ0k 1 (by decide), hZ0k 2 (by decide), hZ0k 3 (by decide), hZ0k 4 (by decide)]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, |Ye i j| = |Ye i (σ 1)| + |Ye i (σ 2)| + |Ye i (σ 3)| + |Ye i (σ 4)| := by
          have htot : ∑ j : Fin 5, |Ye i j| = |Ye i (σ 0)| + |Ye i (σ 1)| + |Ye i (σ 2)| + |Ye i (σ 3)| + |Ye i (σ 4)| := by
            rw [← Equiv.sum_comp σ (fun j => |Ye i j|), Fin.sum_univ_five]
          have her := Finset.add_sum_erase Finset.univ (fun j => |Ye i j|) (Finset.mem_univ i)
          have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
          rw [hσ0] at htot; linarith only [htot, her]
        dsimp only [s]; linarith only [hsum_er]
      rw [← htr_val]; exact htr
    -- Step 2: `2 * s i ≤ ∑ k, s k` from `Fe5_F2a`, `Fe5_F2b`, `Fe5_F2c` via our 8-case switching table!
    have hs_tri : ∀ i : Fin 5, 2 * s i ≤ ∑ k : Fin 5, s k := by
      intro i
      let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      let δ : Fin 5 → ℤ := fun k =>
        if k = 0 then 1 else if k = 1 then 1 else if 0 ≤ Ye (τ 1) (τ k) then 1 else -1
      have hδ : ∀ k, δ k = 1 ∨ δ k = -1 := fun k => by dsimp only [δ]; split_ifs <;> simp
      let W := matZ2R (spMat τ δ) * Ye * (matZ2R (spMat τ δ))ᵀ
      have hW : ∀ a b, W a b = (δ a : ℝ) * (δ b : ℝ) * Ye (τ a) (τ b) := spMat_conj_apply τ δ Ye
      have hW_sym : ∀ a b, W a b = W b a := fun a b => by rw [hW, hW, hYe_symm]; ring
      have hW_abs : ∀ a b, |W a b| = |Ye (τ a) (τ b)| := fun a b => by
        rw [hW, abs_mul, abs_mul]
        have h1 : |(δ a : ℝ)| = 1 := by rcases hδ a with h | h <;> simp [h]
        have h2 : |(δ b : ℝ)| = 1 := by rcases hδ b with h | h <;> simp [h]
        rw [h1, h2, one_mul, one_mul]
      have hW_diag : ∀ a, W a a = Ye (τ a) (τ a) := fun a => by
        rw [hW]; rcases hδ a with h | h <;> simp [h]
      have hW1k : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → W 1 k = |Ye (τ 1) (τ k)| := fun k hk0 hk1 => by
        rw [hW]; dsimp only [δ]; simp only [show ¬((1:Fin 5)=0) by decide, hk0, hk1, ↓reduceIte, Int.cast_one, one_mul]
        split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
      let b23 : Bool := decide (W 2 3 < 0)
      let b24 : Bool := decide (W 2 4 < 0)
      let b34 : Bool := decide (W 3 4 < 0)
      let perm : Equiv.Perm (Fin 5) :=
        ⟨d5SwitchPerm b23 b24 b34, d5SwitchPermInv b23 b24 b34,
         fun x => (check_d5Switch.1 b23 b24 b34 x).1,
         fun x => (check_d5Switch.1 b23 b24 b34 x).2⟩
      let eps := d5SwitchEps b23 b24 b34
      have heps : ∀ k, eps k = 1 ∨ eps k = -1 := check_d5Switch.2.1 b23 b24 b34
      let σc : Equiv.Perm (Fin 5) := perm.symm.trans τ
      let εc : Fin 5 → ℤ := fun u => eps (perm.symm u) * δ (perm.symm u)
      have hεc : ∀ u, εc u = 1 ∨ εc u = -1 := fun u => by
        dsimp only [εc]; rcases heps (perm.symm u) with h1 | h1 <;> rcases hδ (perm.symm u) with h2 | h2 <;> simp [h1, h2]
      let which := d5SwitchWhich b23 b24 b34
      have htr_which : 0 ≤ Matrix.trace (matQ2R (d5SwitchFe which) * (matZ2R (spMat σc εc) * Ye * (matZ2R (spMat σc εc))ᵀ)) := by
        rw [hYe_def]
        have hgen : ∀ w : Fin 3, 0 ≤ Matrix.trace (matQ2R (d5SwitchFe w) * (matZ2R (spMat σc εc) * (matZ2R B5 * Y * (matZ2R B5)ᵀ) * (matZ2R (spMat σc εc))ᵀ)) := fun w => by
          fin_cases w
          · exact D5_sp_facet_nonneg (by norm_num [rho5_F2a] : 0 < rho5_F2a) check_D5_facets.2.1.1 check_D5_facets.2.1.2.1
              check_D5_facets.2.1.2.2 hU0_r hU0_l hmin σc εc hεc
          · exact D5_sp_facet_nonneg (by norm_num [rho5_F2b] : 0 < rho5_F2b) check_D5_facets.2.2.1.1 check_D5_facets.2.2.1.2.1
              check_D5_facets.2.2.1.2.2 hU0_r hU0_l hmin σc εc hεc
          · exact D5_sp_facet_nonneg (by norm_num [rho5_F2c] : 0 < rho5_F2c) check_D5_facets.2.2.2.1 check_D5_facets.2.2.2.2.1
              check_D5_facets.2.2.2.2.2 hU0_r hU0_l hmin σc εc hεc
        exact hgen which
      have htr_target : Matrix.trace (matQ2R (d5SwitchFe which) * (matZ2R (spMat σc εc) * Ye * (matZ2R (spMat σc εc))ᵀ)) =
          Matrix.trace (matQ2R (d5TargetMat b23 b24 b34) * W) := by
        have hlhs_t : Matrix.trace (matQ2R (d5SwitchFe which) * (matZ2R (spMat σc εc) * Ye * (matZ2R (spMat σc εc))ᵀ)) =
            ∑ u : Fin 5, ∑ v : Fin 5, (d5SwitchFe which u v : ℝ) * ((εc v : ℝ) * (εc u : ℝ) * Ye (σc v) (σc u)) := by
          unfold Matrix.trace Matrix.diag
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun v _ => by rw [spMat_conj_apply]; rfl
        have hrhs_t : Matrix.trace (matQ2R (d5TargetMat b23 b24 b34) * W) =
            ∑ a : Fin 5, ∑ b : Fin 5, (d5TargetMat b23 b24 b34 a b : ℝ) * W b a := by
          unfold Matrix.trace Matrix.diag
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply]; rfl
        rw [hlhs_t, hrhs_t]
        rw [← Equiv.sum_comp perm (fun u => ∑ v : Fin 5, (d5SwitchFe which u v : ℝ) * ((εc v : ℝ) * (εc u : ℝ) * Ye (σc v) (σc u)))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp perm (fun v => (d5SwitchFe which (perm a) v : ℝ) * ((εc v : ℝ) * (εc (perm a) : ℝ) * Ye (σc v) (σc (perm a))))]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hperm_symm : ∀ x, perm.symm (perm x) = x := perm.symm_apply_apply
        have hσc_p : ∀ x, σc (perm x) = τ x := fun x => by dsimp only [σc]; simp
        have hεc_p : ∀ x, (εc (perm x) : ℝ) = (eps x : ℝ) * (δ x : ℝ) := fun x => by
          dsimp only [εc]; rw [hperm_symm]; push_cast; rfl
        rw [hσc_p a, hσc_p b, hεc_p a, hεc_p b, hW b a]
        have hsw := congrArg (Rat.cast : ℚ → ℝ) (check_d5Switch.2.2 b23 b24 b34 a b)
        simp only [Rat.cast_mul, Rat.cast_intCast] at hsw
        change ((d5SwitchFe which) (perm a) (perm b) : ℝ) * (((eps b : ℝ) * (δ b : ℝ)) * ((eps a : ℝ) * (δ a : ℝ)) * Ye (τ b) (τ a)) =
            (d5TargetMat b23 b24 b34 a b : ℝ) * ((δ b : ℝ) * (δ a : ℝ) * Ye (τ b) (τ a))
        calc ((d5SwitchFe which) (perm a) (perm b) : ℝ) * (((eps b : ℝ) * (δ b : ℝ)) * ((eps a : ℝ) * (δ a : ℝ)) * Ye (τ b) (τ a))
            = ((eps a : ℝ) * (eps b : ℝ) * ((d5SwitchFe which) (perm a) (perm b) : ℝ)) * ((δ b : ℝ) * (δ a : ℝ) * Ye (τ b) (τ a)) := by ring
          _ = (d5TargetMat b23 b24 b34 a b : ℝ) * ((δ b : ℝ) * (δ a : ℝ) * Ye (τ b) (τ a)) := by
                dsimp only [eps, which, perm, Equiv.coe_fn_mk]; rw [hsw]
      have htr_expand : Matrix.trace (matQ2R (d5TargetMat b23 b24 b34) * W) =
          -W 0 0 + W 1 1 + W 2 2 + W 3 3 + W 4 4 - 2 * |W 1 2| - 2 * |W 1 3| - 2 * |W 1 4|
          - 2 * |W 2 3| - 2 * |W 2 4| - 2 * |W 3 4| := by
        have h1 : ∀ c23 c24 c34 : Bool, Matrix.trace (matQ2R (d5TargetMat c23 c24 c34) * W) =
            -W 0 0 + W 1 1 + W 2 2 + W 3 3 + W 4 4 - 2 * W 1 2 - 2 * W 1 3 - 2 * W 1 4
            + 2 * (if c23 then (1 : ℝ) else -1) * W 2 3
            + 2 * (if c24 then (1 : ℝ) else -1) * W 2 4
            + 2 * (if c34 then (1 : ℝ) else -1) * W 3 4 := fun c23 c24 c34 => by
          cases c23 <;> cases c24 <;> cases c34 <;>
            (unfold Matrix.trace Matrix.diag; simp [Matrix.mul_apply, Fin.sum_univ_five, matQ2R, d5TargetMat];
             linarith only [hW_sym 1 2, hW_sym 1 3, hW_sym 1 4, hW_sym 2 3, hW_sym 2 4, hW_sym 3 4])
        rw [h1 b23 b24 b34]
        have habs12 : |W 1 2| = W 1 2 := by rw [hW_abs, hW1k 2 (by decide) (by decide)]
        have habs13 : |W 1 3| = W 1 3 := by rw [hW_abs, hW1k 3 (by decide) (by decide)]
        have habs14 : |W 1 4| = W 1 4 := by rw [hW_abs, hW1k 4 (by decide) (by decide)]
        have hsgn : ∀ x : ℝ, (if decide (x < 0) then (1 : ℝ) else -1) * x = -|x| := fun x => by
          by_cases hx : x < 0
          · simp [hx, abs_of_neg hx]
          · simp [hx, abs_of_nonneg (le_of_not_gt hx)]
        have h23 := hsgn (W 2 3); have h24 := hsgn (W 2 4); have h34 := hsgn (W 3 4)
        dsimp only [b23, b24, b34]
        linarith only [habs12, habs13, habs14, h23, h24, h34]
      have hgoal_eq : (∑ k : Fin 5, s k) - 2 * s i =
          -W 0 0 + W 1 1 + W 2 2 + W 3 3 + W 4 4 - 2 * |W 1 2| - 2 * |W 1 3| - 2 * |W 1 4|
          - 2 * |W 2 3| - 2 * |W 2 4| - 2 * |W 3 4| := by
        have hsum_s : ∑ k : Fin 5, s k = ∑ k : Fin 5, s (τ k) := (Equiv.sum_comp τ s).symm
        have hsi : s i = s (τ 0) := by simp [τ]
        have hsk : ∀ a : Fin 5, s (τ a) = Ye (τ a) (τ a) - ∑ b ∈ Finset.univ.erase a, |Ye (τ a) (τ b)| := fun a => by
          dsimp only [s]; apply congrArg (Ye (τ a) (τ a) - ·)
          have h1 := Finset.add_sum_erase Finset.univ (fun b => |Ye (τ a) (τ b)|) (Finset.mem_univ a)
          have h2 := Finset.add_sum_erase Finset.univ (fun j => |Ye (τ a) j|) (Finset.mem_univ (τ a))
          have h3 : ∑ b : Fin 5, |Ye (τ a) (τ b)| = ∑ j : Fin 5, |Ye (τ a) j| := Equiv.sum_comp τ (fun j => |Ye (τ a) j|)
          linarith only [h1, h2, h3]
        rw [hsum_s, hsi, Fin.sum_univ_five]
        simp_rw [hsk]
        have he0 : ∑ b ∈ Finset.univ.erase (0 : Fin 5), |Ye (τ 0) (τ b)| = |Ye (τ 0) (τ 1)| + |Ye (τ 0) (τ 2)| + |Ye (τ 0) (τ 3)| + |Ye (τ 0) (τ 4)| := by
          rw [show (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} by decide]; simp [add_assoc]
        have he1 : ∑ b ∈ Finset.univ.erase (1 : Fin 5), |Ye (τ 1) (τ b)| = |Ye (τ 1) (τ 0)| + |Ye (τ 1) (τ 2)| + |Ye (τ 1) (τ 3)| + |Ye (τ 1) (τ 4)| := by
          rw [show (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} by decide]; simp [add_assoc]
        have he2 : ∑ b ∈ Finset.univ.erase (2 : Fin 5), |Ye (τ 2) (τ b)| = |Ye (τ 2) (τ 0)| + |Ye (τ 2) (τ 1)| + |Ye (τ 2) (τ 3)| + |Ye (τ 2) (τ 4)| := by
          rw [show (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} by decide]; simp [add_assoc]
        have he3 : ∑ b ∈ Finset.univ.erase (3 : Fin 5), |Ye (τ 3) (τ b)| = |Ye (τ 3) (τ 0)| + |Ye (τ 3) (τ 1)| + |Ye (τ 3) (τ 2)| + |Ye (τ 3) (τ 4)| := by
          rw [show (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} by decide]; simp [add_assoc]
        have he4 : ∑ b ∈ Finset.univ.erase (4 : Fin 5), |Ye (τ 4) (τ b)| = |Ye (τ 4) (τ 0)| + |Ye (τ 4) (τ 1)| + |Ye (τ 4) (τ 2)| + |Ye (τ 4) (τ 3)| := by
          rw [show (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} by decide]; simp [add_assoc]
        rw [he0, he1, he2, he3, he4, hW_diag, hW_diag, hW_diag, hW_diag, hW_diag,
          hW_abs, hW_abs, hW_abs, hW_abs, hW_abs, hW_abs]
        have hs10 : |Ye (τ 1) (τ 0)| = |Ye (τ 0) (τ 1)| := by rw [hYe_symm]
        have hs20 : |Ye (τ 2) (τ 0)| = |Ye (τ 0) (τ 2)| := by rw [hYe_symm]
        have hs30 : |Ye (τ 3) (τ 0)| = |Ye (τ 0) (τ 3)| := by rw [hYe_symm]
        have hs40 : |Ye (τ 4) (τ 0)| = |Ye (τ 0) (τ 4)| := by rw [hYe_symm]
        have hs21 : |Ye (τ 2) (τ 1)| = |Ye (τ 1) (τ 2)| := by rw [hYe_symm]
        have hs31 : |Ye (τ 3) (τ 1)| = |Ye (τ 1) (τ 3)| := by rw [hYe_symm]
        have hs41 : |Ye (τ 4) (τ 1)| = |Ye (τ 1) (τ 4)| := by rw [hYe_symm]
        have hs32 : |Ye (τ 3) (τ 2)| = |Ye (τ 2) (τ 3)| := by rw [hYe_symm]
        have hs42 : |Ye (τ 4) (τ 2)| = |Ye (τ 2) (τ 4)| := by rw [hYe_symm]
        have hs43 : |Ye (τ 4) (τ 3)| = |Ye (τ 3) (τ 4)| := by rw [hYe_symm]
        linarith only [hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43]
      linarith only [htr_which, htr_target, htr_expand, hgoal_eq]
    -- Step 3: Closed-form `K_5` edge weights -> `D_5` 20-root conic decomposition of `Y`!
    obtain ⟨w, hw_d, hw_s, hw_nn, hw_sum⟩ := k5_edge_weights s hs_nn hs_tri
    let lam : Fin 20 → ℝ :=
      ![(w 0 1 + |Ye 0 1| + Ye 0 1) / 2, (w 0 1 + |Ye 0 1| - Ye 0 1) / 2,
        (w 0 2 + |Ye 0 2| + Ye 0 2) / 2, (w 0 2 + |Ye 0 2| - Ye 0 2) / 2,
        (w 0 3 + |Ye 0 3| + Ye 0 3) / 2, (w 0 3 + |Ye 0 3| - Ye 0 3) / 2,
        (w 0 4 + |Ye 0 4| + Ye 0 4) / 2, (w 0 4 + |Ye 0 4| - Ye 0 4) / 2,
        (w 1 2 + |Ye 1 2| + Ye 1 2) / 2, (w 1 2 + |Ye 1 2| - Ye 1 2) / 2,
        (w 1 3 + |Ye 1 3| + Ye 1 3) / 2, (w 1 3 + |Ye 1 3| - Ye 1 3) / 2,
        (w 1 4 + |Ye 1 4| + Ye 1 4) / 2, (w 1 4 + |Ye 1 4| - Ye 1 4) / 2,
        (w 2 3 + |Ye 2 3| + Ye 2 3) / 2, (w 2 3 + |Ye 2 3| - Ye 2 3) / 2,
        (w 2 4 + |Ye 2 4| + Ye 2 4) / 2, (w 2 4 + |Ye 2 4| - Ye 2 4) / 2,
        (w 3 4 + |Ye 3 4| + Ye 3 4) / 2, (w 3 4 + |Ye 3 4| - Ye 3 4) / 2]
    have hlam_nn : ∀ r : Fin 20, 0 ≤ lam r := fun r => by
      fin_cases r
      · exact (half_sum_add_abs_nonneg (hw_nn 0 1)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 1)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 0 2)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 2)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 0 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 3)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 0 4)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 0 4)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 1 2)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 1 2)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 1 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 1 3)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 1 4)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 1 4)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 2 3)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 2 3)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 2 4)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 2 4)).2
      · exact (half_sum_add_abs_nonneg (hw_nn 3 4)).1
      · exact (half_sum_add_abs_nonneg (hw_nn 3 4)).2
    have hYe_decomp : Ye = Matrix.of (fun a b => ∑ r : Fin 20, lam r * (rootE5 r a : ℝ) * (rootE5 r b : ℝ)) := by
      have hs0 := hw_sum 0; have hs1 := hw_sum 1; have hs2 := hw_sum 2; have hs3 := hw_sum 3; have hs4 := hw_sum 4
      rw [Fin.sum_univ_five] at hs0 hs1 hs2 hs3 hs4
      dsimp only [s] at hs0 hs1 hs2 hs3 hs4
      rw [show (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} by decide] at hs0
      rw [show (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} by decide] at hs1
      rw [show (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} by decide] at hs2
      rw [show (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} by decide] at hs3
      rw [show (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} by decide] at hs4
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (1:Fin 5)≠2 by decide, show (1:Fin 5)≠3 by decide, show (1:Fin 5)≠4 by decide,
        show (2:Fin 5)≠3 by decide, show (2:Fin 5)≠4 by decide, show (3:Fin 5)≠4 by decide,
        show (0:Fin 5)≠1 by decide, show (0:Fin 5)≠2 by decide, show (0:Fin 5)≠3 by decide,
        show (0:Fin 5)≠4 by decide, or_self, not_false_eq_true] at hs0 hs1 hs2 hs3 hs4
      rw [hw_d 0] at hs0
      rw [hw_d 1, hw_s 1 0, hYe_symm 1 0] at hs1
      rw [hw_d 2, hw_s 2 0, hw_s 2 1, hYe_symm 2 0, hYe_symm 2 1] at hs2
      rw [hw_d 3, hw_s 3 0, hw_s 3 1, hw_s 3 2, hYe_symm 3 0, hYe_symm 3 1, hYe_symm 3 2] at hs3
      rw [hw_d 4, hw_s 4 0, hw_s 4 1, hw_s 4 2, hw_s 4 3, hYe_symm 4 0, hYe_symm 4 1, hYe_symm 4 2, hYe_symm 4 3] at hs4
      ext a b
      change Ye a b = ∑ r : Fin 20, lam r * (rootE5 r a : ℝ) * (rootE5 r b : ℝ)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      match a, b with
      | 0, 0 => simp [lam, rootE5]; linarith only [hs0]
      | 1, 1 => simp [lam, rootE5]; linarith only [hs1]
      | 2, 2 => simp [lam, rootE5]; linarith only [hs2]
      | 3, 3 => simp [lam, rootE5]; linarith only [hs3]
      | 4, 4 => simp [lam, rootE5]; linarith only [hs4]
      | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 4 => simp [lam, rootE5]; ring
      | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 2, 1 | 3, 1 | 4, 1 | 3, 2 | 4, 2 | 4, 3 => simp [lam, rootE5]; rw [hYe_symm]; ring
    have hY_decomp : Y = Matrix.of (fun a b => ∑ r : Fin 20, lam r * (rootB5 r a : ℝ) * (rootB5 r b : ℝ)) := by
      have hBinvB : matQ2R Binv5 * matZ2R B5 = 1 := by
        rw [← matQ2R_matZ2Q, ← matQ2R_mul, check_B5.1, matQ2R_one]
      have hY_from_Ye : Y = matQ2R Binv5 * Ye * (matQ2R Binv5)ᵀ := by
        rw [hYe_def]
        calc Y = (matQ2R Binv5 * matZ2R B5) * Y * (matQ2R Binv5 * matZ2R B5)ᵀ := by rw [hBinvB, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
          _ = matQ2R Binv5 * (matZ2R B5 * Y * (matZ2R B5)ᵀ) * (matQ2R Binv5)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hBinv_root : ∀ r : Fin 20, ∀ a : Fin 5, ∑ k : Fin 5, matQ2R Binv5 a k * (rootE5 r k : ℝ) = (rootB5 r a : ℝ) := fun r a => by
        have hBeq : (fun k => (rootE5 r k : ℝ)) = (matZ2R B5).mulVec (fun j => (rootB5 r j : ℝ)) := by
          ext k; rw [← check_D5_roots.2.1 r]; simp [Matrix.mulVec, dotProduct, matZ2R]
        have hmul := congrFun (by rw [hBeq, Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec] :
          (matQ2R Binv5).mulVec (fun k => (rootE5 r k : ℝ)) = fun j => (rootB5 r j : ℝ)) a
        simpa [Matrix.mulVec, dotProduct] using hmul
      rw [hY_from_Ye, hYe_decomp]
      ext a b
      change (matQ2R Binv5 * Matrix.of (fun a b => ∑ r : Fin 20, lam r * (rootE5 r a : ℝ) * (rootE5 r b : ℝ)) * (matQ2R Binv5)ᵀ) a b =
        ∑ r : Fin 20, lam r * (rootB5 r a : ℝ) * (rootB5 r b : ℝ)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc ∑ k : Fin 5, (∑ l : Fin 5, matQ2R Binv5 a l * (∑ r : Fin 20, lam r * (rootE5 r l : ℝ) * (rootE5 r k : ℝ))) * matQ2R Binv5 b k
          = ∑ k : Fin 5, ∑ l : Fin 5, ∑ r : Fin 20, matQ2R Binv5 a l * (lam r * (rootE5 r l : ℝ) * (rootE5 r k : ℝ)) * matQ2R Binv5 b k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ k : Fin 5, ∑ r : Fin 20, ∑ l : Fin 5, matQ2R Binv5 a l * (lam r * (rootE5 r l : ℝ) * (rootE5 r k : ℝ)) * matQ2R Binv5 b k := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ r : Fin 20, ∑ k : Fin 5, ∑ l : Fin 5, matQ2R Binv5 a l * (lam r * (rootE5 r l : ℝ) * (rootE5 r k : ℝ)) * matQ2R Binv5 b k := Finset.sum_comm
        _ = ∑ r : Fin 20, lam r * (∑ l : Fin 5, matQ2R Binv5 a l * (rootE5 r l : ℝ)) * (∑ k : Fin 5, matQ2R Binv5 b k * (rootE5 r k : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              symm; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ r : Fin 20, lam r * (rootB5 r a : ℝ) * (rootB5 r b : ℝ) := by
              refine Finset.sum_congr rfl fun r _ => by rw [hBinv_root r a, hBinv_root r b]
    have hvs_P : ∀ r : Fin 20, ∑ a : Fin 5, ∑ b : Fin 5, (rootB5 r a : ℝ) * P5R 0 a b * (rootB5 r b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_D5_roots.2.2 r)
      simpa [P5R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) hL_ut hL_diag (hD_pos 0) (hP_eq 0) hRQ hU0_rR hU0_det hH_min rootB5 lam check_D5_roots.1 hlam_nn hvs_P hY_decomp)
  · -- Case `k0 = 1`: `A_5` (simplicial)!
    let lam : Fin 15 → ℝ := fun j => Matrix.trace (matQ2R (sF5_1 j) * Y)
    have hlam_nn : ∀ j : Fin 15, 0 ≤ lam j := fun j =>
      trace_facet_nonneg_of_min (by decide : (0 : ℚ) < 1) (check_A5_simp.2.2.1 j).1 (check_A5_simp.2.2.1 j).2.1
        hU0_r hU0_l hmin (check_A5_simp.2.2.1 j).2.2
    have hY_decomp : Y = Matrix.of (fun r s => ∑ j : Fin 15, lam j * (sv5_1 j r : ℝ) * (sv5_1 j s : ℝ)) :=
      symm_eq_simp_decomp_Z (scale := 2) (halfScale := 1) (by norm_num) (by decide) sv5_1 sFZ5_1 check_A5_simp.2.2.2 Y hY_symm
    have hvs_P : ∀ j : Fin 15, ∑ a : Fin 5, ∑ b : Fin 5, (sv5_1 j a : ℝ) * P5R 1 a b * (sv5_1 j b : ℝ) = 1 := fun j => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_A5_simp.2.1 j)
      simpa [P5R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) hL_ut hL_diag (hD_pos 1) (hP_eq 1) hRQ hU0_rR hU0_det hH_min sv5_1 lam check_A5_simp.1 hlam_nn hvs_P hY_decomp)
  · -- Case `k0 = 2`: `A_5^3` (simplicial)!
    let lam : Fin 15 → ℝ := fun j => Matrix.trace (matQ2R (sF5_2 j) * Y)
    have hlam_nn : ∀ j : Fin 15, 0 ≤ lam j := fun j =>
      trace_facet_nonneg_of_min (by decide : (0 : ℚ) < 1) (check_A53_simp.2.2.1 j).1 (check_A53_simp.2.2.1 j).2.1
        hU0_r hU0_l hmin (check_A53_simp.2.2.1 j).2.2
    have hY_decomp : Y = Matrix.of (fun r s => ∑ j : Fin 15, lam j * (sv5_2 j r : ℝ) * (sv5_2 j s : ℝ)) :=
      symm_eq_simp_decomp_Z (scale := 4) (halfScale := 2) (by norm_num) (by decide) sv5_2 sFZ5_2 check_A53_simp.2.2.2 Y hY_symm
    have hvs_P : ∀ j : Fin 15, ∑ a : Fin 5, ∑ b : Fin 5, (sv5_2 j a : ℝ) * P5R 2 a b * (sv5_2 j b : ℝ) = 1 := fun j => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_A53_simp.2.1 j)
      simpa [P5R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) hL_ut hL_diag (hD_pos 2) (hP_eq 2) hRQ hU0_rR hU0_det hH_min sv5_2 lam check_A53_simp.1 hlam_nn hvs_P hY_decomp)

/-- **Exact Hermite constant in dimension 5 (`γ_5^5 ≤ 8`, i.e. `γ_5² ≤ 8^(1/5)`, Korkine–Zolotarev 1877!)** -/
theorem exactHermite_5 (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR_ut : R.IsUpperTriangular) (hR_pos : ∀ i : Fin 5, 0 < R i i) :
    ∃ v : Fin 5 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 5, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((8 : ℝ) ^ ((1 : ℝ) / 5)) * (∏ i : Fin 5, R i i ^ 2) ^ ((1 : ℝ) / 5) := by
  have h := upperTriangular_of_scaled_det_ge (by decide : 0 < 5) (by norm_num : (0 : ℝ) < (1 : ℝ) / 8)
    exactHermite_5_scaled R hR_ut hR_pos
  have hc : ((1 : ℝ) / 8) ^ (-(1 : ℝ) / ((5 : Nat) : ℝ)) = (8 : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; norm_num
  rw [hc] at h; simpa only [Nat.cast_ofNat] using h

end HermiteSVP.Bkz.VoronoiExact45
