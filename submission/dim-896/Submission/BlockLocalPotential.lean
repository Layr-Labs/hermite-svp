import Submission.FPCholeskyMath
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Block-Local Potential & Gram-Schmidt Drift Bounds (`BlockLocalPotential`)

Proves the exact pure-`ℚ` block-local potential theorem powering `F[0]`-Local LLL:
Whenever `R0` and `R` are full-rank integer bases with `PrefixSpanEqB R0 R base` and
`PrefixSpanEqB R0 R stop` (`base ≤ stop ≤ k`), and `R0` is `alpha`-LLL reduced on `[base, stop)`:
1. `bD_eq_of_prefixSpanEqB`: `bD (gramMat R) r = bD (gramMat R0) r` whenever `PrefixSpanEqB R0 R r`.
2. `bD_block_local_lower`: for EVERY `m ∈ [base, stop]`,
     `(bD (gramMat R0) m : ℚ) ≤ alpha ^ ((m - base) * (stop - m)) * (bD (gramMat R) m : ℚ)`.
   Proof uses zero external dependencies (pure `ℚ`):
   - Matrix Determinant Lemma (`det(1 + u ⊗ v) = 1 + v · u`) via 2×2 block Schur complement,
   - Pure-`ℚ` PSD rank-1 monotonicity (`det(B + c • (v ⊗ v)) ≥ det(B)`),
   - Rightmost-pivot `S₁ ⊆ [base, stop)` maximizing `∑_{b ∈ S₁} b` with `det(C_{S₁}) ≠ 0`,
     forcing `det((C * U₁₁)_{S₁}) = det(C_{S₁}) ∈ ℤ \ {0}` via multilinear column expansion.
3. `gsSqQ_block_local_drift`: for EVERY `j ∈ [base, stop)` (if `R` is `alpha`-LLL on `[base, stop)`),
   both upper and lower bounds on `gsSqQ R j` in terms of `R0`'s block GSO bounds (drift `≤ alpha ^ (stop - base)`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical Matrix
open HermiteSVP.FP

/-- Integer `ℤ`-span of the first `r` rows of `B`. -/
def memPrefixSpanB {k : Nat} (B : Fin k → Fin k → Int) (r : Nat) (hr : r ≤ k) (v : Fin k → Int) : Prop :=
  ∃ c : Fin r → Int, ∀ col : Fin k, v col = ∑ t : Fin r, c t * B ⟨t.val, by omega⟩ col

/-- Exact equality of the integer `ℤ`-spans of the first `r` rows of `B0` and `B`. -/
def PrefixSpanEqB {k : Nat} (B0 B : Fin k → Fin k → Int) (r : Nat) (hr : r ≤ k) : Prop :=
  ∀ v : Fin k → Int, memPrefixSpanB B0 r hr v ↔ memPrefixSpanB B r hr v

theorem PrefixSpanEqB.refl {k : Nat} (B : Fin k → Fin k → Int) (r : Nat) (hr : r ≤ k) :
    PrefixSpanEqB B B r hr := fun _ => Iff.rfl

theorem PrefixSpanEqB.symm {k : Nat} {B0 B : Fin k → Fin k → Int} {r : Nat} {hr : r ≤ k}
    (h : PrefixSpanEqB B0 B r hr) : PrefixSpanEqB B B0 r hr := fun v => (h v).symm

theorem PrefixSpanEqB.trans {k : Nat} {B0 B1 B2 : Fin k → Fin k → Int} {r : Nat} {hr : r ≤ k}
    (h1 : PrefixSpanEqB B0 B1 r hr) (h2 : PrefixSpanEqB B1 B2 r hr) : PrefixSpanEqB B0 B2 r hr :=
  fun v => (h1 v).trans (h2 v)

-- =====================================================================
-- 1. Matrix Determinant Lemma & Pure-`ℚ` PSD Rank-1 Monotonicity
-- =====================================================================

/-- Pure-algebraic Matrix Determinant Lemma `det(1 + u ⊗ v) = 1 + ∑ i, u i * v i` over `ℚ`,
proved in 12 lines via 2×2 block Schur complement (`det_fromBlocks_zero₁₂` / `det_fromBlocks_zero₂₁`). -/
theorem det_one_add_vecMulVec_q {m : Nat} (u v : Fin m → ℚ) :
    (1 + Matrix.vecMulVec u v).det = 1 + ∑ i : Fin m, u i * v i := by
  let uC : Matrix (Fin m) (Fin 1) ℚ := Matrix.of (fun i _ => u i)
  let vR : Matrix (Fin 1) (Fin m) ℚ := Matrix.of (fun _ j => v j)
  let M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℚ := Matrix.fromBlocks 1 (-vR) uC 1
  let L1 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℚ := Matrix.fromBlocks 1 0 (-uC) 1
  let L2 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℚ := Matrix.fromBlocks 1 vR 0 1
  have hL1 : L1.det = 1 := by
    dsimp [L1]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  have hL2 : L2.det = 1 := by
    dsimp [L2]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have h1 : L1 * M = Matrix.fromBlocks 1 (-vR) 0 (1 + Matrix.vecMulVec u v) := by
    dsimp [L1, M]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> simp [uC, vR, Matrix.vecMulVec, Matrix.mul_apply, add_comm]
  have h2 : L2 * M = Matrix.fromBlocks (1 + vR * uC) 0 uC 1 := by
    dsimp [L2, M]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> simp [uC, vR, Matrix.mul_apply]
  have hdet1 : (L1 * M).det = (1 + Matrix.vecMulVec u v).det := by
    rw [h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet2 : (L2 * M).det = (1 + vR * uC).det := by
    rw [h2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have h11 : (1 + vR * uC).det = 1 + ∑ i : Fin m, u i * v i := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, vR, uC, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have heq : (L1 * M).det = (L2 * M).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL1, hL2]
  rw [← hdet1, heq, hdet2, h11]

/-- Pure-`ℚ` symmetric positive-definite predicate (`∀ x ≠ 0, x^T B x > 0`). -/
def IsSymPDQ {m : Nat} (B : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  Bᵀ = B ∧ ∀ x : Fin m → ℚ, x ≠ 0 → 0 < ∑ i : Fin m, ∑ j : Fin m, x i * B i j * x j

theorem IsSymPDQ.det_ne_zero {m : Nat} {B : Matrix (Fin m) (Fin m) ℚ} (hB : IsSymPDQ B) :
    B.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx_ne, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hpos := hB.2 x hx_ne
  have hzero : ∑ i : Fin m, ∑ j : Fin m, x i * B i j * x j = 0 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, x i * B i j * x j = x i * (B.mulVec x i) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, hBx, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  linarith

theorem IsSymPDQ.quad_nonneg {m : Nat} {B : Matrix (Fin m) (Fin m) ℚ} (hB : IsSymPDQ B) (x : Fin m → ℚ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * B i j * x j := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hB.2 x hx).le

theorem IsSymPDQ.add_rank1 {m : Nat} {B : Matrix (Fin m) (Fin m) ℚ} (hB : IsSymPDQ B)
    (c : ℚ) (hc : 0 ≤ c) (v : Fin m → ℚ) :
    IsSymPDQ (B + c • Matrix.vecMulVec v v) := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show B j i = B i j by simpa using congrFun (congrFun hB.1 i) j]; ring
  · have hpos := hB.2 x hx
    have hsq : ∑ i : Fin m, ∑ j : Fin m, x i * (c • Matrix.vecMulVec v v) i j * x j =
        c * (∑ i : Fin m, x i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, x i * (B + c • Matrix.vecMulVec v v) i j * x j =
        (∑ i : Fin m, ∑ j : Fin m, x i * B i j * x j) +
        (∑ i : Fin m, ∑ j : Fin m, x i * (c • Matrix.vecMulVec v v) i j * x j) := by
      simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hsq]
    have hnn : 0 ≤ c * (∑ i : Fin m, x i * v i) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith

/-- Rank-1 PSD determinant monotonicity over `ℚ`: `det(B + c • (v ⊗ v)) ≥ det(B)` whenever `B` is symmetric PD, `det B > 0`, and `c ≥ 0`. -/
theorem IsSymPDQ.det_le_add_rank1 {m : Nat} {B : Matrix (Fin m) (Fin m) ℚ}
    (hB : IsSymPDQ B) (hdet_pos : 0 < B.det) (c : ℚ) (hc : 0 ≤ c) (v : Fin m → ℚ) :
    B.det ≤ (B + c • Matrix.vecMulVec v v).det := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  let Binv : Matrix (Fin m) (Fin m) ℚ := B⁻¹
  have hBBinv : B * Binv = 1 := Matrix.mul_nonsing_inv B hunit
  have hBinvB : Binv * B = 1 := Matrix.nonsing_inv_mul B hunit
  let w : Fin m → ℚ := Binv.mulVec v
  have hBw : B.mulVec w = v := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec]
  have hfac : B + c • Matrix.vecMulVec v v = B * (1 + Matrix.vecMulVec (c • w) v) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, smul_eq_mul, Pi.smul_apply]
    have hi : ∑ k : Fin m, B i k * w k = v i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hBw i
    calc c * (v i * v j) = c * ((∑ k : Fin m, B i k * w k) * v j) := by rw [hi]
      _ = ∑ k : Fin m, B i k * (c * w k * v j) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec_q]
  have hquad_eq : ∑ i : Fin m, (c • w) i * v i = c * (∑ i : Fin m, ∑ j : Fin m, w i * B i j * w j) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : v i = ∑ j : Fin m, B i j * w j := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hBw i).symm
    rw [hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad_eq]
  have hnn : 0 ≤ c * (∑ i : Fin m, ∑ j : Fin m, w i * B i j * w j) :=
    mul_nonneg hc (hB.quad_nonneg w)
  nlinarith

/-- Symmetric PD property and positive determinant for `A * diag(d) * Aᵀ` when `det A ≠ 0` and `d > 0`. -/
theorem symPDQ_of_mul_diag_transpose {m : Nat} (A : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ)
    (hA : A.det ≠ 0) (hd : ∀ j : Fin m, 0 < d j) :
    IsSymPDQ (A * Matrix.diagonal d * Aᵀ) ∧ 0 < (A * Matrix.diagonal d * Aᵀ).det := by
  have hdet : (A * Matrix.diagonal d * Aᵀ).det = A.det ^ 2 * ∏ j : Fin m, d j := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]; ring
  have hdet_pos : 0 < (A * Matrix.diagonal d * Aᵀ).det := by
    rw [hdet]; exact mul_pos (sq_pos_of_ne_zero hA) (Finset.prod_pos fun j _ => hd j)
  refine ⟨⟨?_, fun x hx => ?_⟩, hdet_pos⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · let y : Fin m → ℚ := Aᵀ.mulVec x
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hdetT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hy0
      exact hx h1
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, y j0 ≠ 0 := Function.ne_iff.mp hy_ne
    have hq_eq : ∑ i : Fin m, ∑ j : Fin m, x i * (A * Matrix.diagonal d * Aᵀ) i j * x j =
        ∑ t : Fin m, d t * (y t) ^ 2 := by
      have hmat : ∀ i j : Fin m, (A * Matrix.diagonal d * Aᵀ) i j = ∑ t : Fin m, A i t * d t * A j t := fun i j => by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hmat, Finset.mul_sum, Finset.sum_mul]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin m, x i * (A i t * d t * A j t) * x j
          = ∑ i : Fin m, ∑ t : Fin m, ∑ j : Fin m, x i * (A i t * d t * A j t) * x j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ t : Fin m, ∑ i : Fin m, ∑ j : Fin m, x i * (A i t * d t * A j t) * x j := Finset.sum_comm
        _ = ∑ t : Fin m, d t * (y t) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hyt : y t = ∑ i : Fin m, A i t * x i := by
              simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            rw [hyt, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    rw [hq_eq]
    have hterm_pos : 0 < d j0 * (y j0) ^ 2 := mul_pos (hd j0) (sq_pos_of_ne_zero hj0)
    have hsum_ge : d j0 * (y j0) ^ 2 ≤ ∑ t : Fin m, d t * (y t) ^ 2 :=
      Finset.single_le_sum (fun t _ => mul_nonneg (hd t).le (sq_nonneg _)) (Finset.mem_univ j0)
    linarith

/-- Induction over remaining columns `S^c`: for ANY `m × n` matrix `A`, positive weights `d : Fin n → ℚ`,
and subset `S ⊆ Fin n` of size `m` with `det(A_S) ≠ 0`,
`(det A_S)^2 * ∏_{t ∈ S} d t ≤ det(A * diag(d) * Aᵀ)`. -/
theorem det_mul_diag_transpose_ge_submatrix {m n : Nat}
    (A : Matrix (Fin m) (Fin n) ℚ) (d : Fin n → ℚ) (hd : ∀ t : Fin n, 0 < d t)
    (S : Finset (Fin n)) (hcard : S.card = m)
    (e : Fin m ≃ S)
    (hdetS : (Matrix.of (fun i j : Fin m => A i (e j).val)).det ≠ 0) :
    (Matrix.of (fun i j : Fin m => A i (e j).val)).det ^ 2 * ∏ t ∈ S, d t ≤
      (A * Matrix.diagonal d * Aᵀ).det := by
  let AS : Matrix (Fin m) (Fin m) ℚ := Matrix.of (fun i j => A i (e j).val)
  let dS : Fin m → ℚ := fun j => d (e j).val
  let B0 : Matrix (Fin m) (Fin m) ℚ := AS * Matrix.diagonal dS * ASᵀ
  have hB0 := symPDQ_of_mul_diag_transpose AS dS hdetS (fun j => hd (e j).val)
  have hB0_det : B0.det = AS.det ^ 2 * ∏ t ∈ S, d t := by
    dsimp [B0]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hprod : ∏ j : Fin m, dS j = ∏ t ∈ S, d t := by
      dsimp [dS]
      refine Finset.prod_bij (fun j _ => (e j).val) (fun j _ => (e j).property)
        (fun j1 _ j2 _ h => e.injective (Subtype.ext h))
        (fun t ht => ⟨e.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [hprod]; ring
  -- Express `A * diag(d) * Aᵀ = B0 + ∑ t ∈ Sᶜ, d t • (col_t A ⊗ col_t A)`
  let rank1Sum : Finset (Fin n) → Matrix (Fin m) (Fin m) ℚ := fun T =>
    ∑ t ∈ T, d t • Matrix.vecMulVec (fun i => A i t) (fun i => A i t)
  have hstep : ∀ T : Finset (Fin n), IsSymPDQ (B0 + rank1Sum T) ∧ B0.det ≤ (B0 + rank1Sum T).det := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [rank1Sum, Finset.sum_empty, add_zero]
      exact ⟨hB0.1, le_rfl⟩
    | @insert a T ha ih =>
      have hsum : B0 + rank1Sum (insert a T) =
          (B0 + rank1Sum T) + d a • Matrix.vecMulVec (fun i => A i a) (fun i => A i a) := by
        dsimp [rank1Sum]; rw [Finset.sum_insert ha]; abel
      rw [hsum]
      have hpos : 0 < (B0 + rank1Sum T).det := lt_of_lt_of_le hB0.2 ih.2
      exact ⟨ih.1.add_rank1 (d a) (hd a).le _, ih.2.trans (ih.1.det_le_add_rank1 hpos (d a) (hd a).le _)⟩
  have hdecomp : A * Matrix.diagonal d * Aᵀ = B0 + rank1Sum Sᶜ := by
    ext i j
    have hA_ij : (A * Matrix.diagonal d * Aᵀ) i j = ∑ t : Fin n, A i t * d t * A j t := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hB0_ij : B0 i j = ∑ t ∈ S, A i t * d t * A j t := by
      dsimp [B0]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      trans ∑ k : Fin m, AS i k * dS k * AS j k
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · dsimp [AS, dS]
        refine Finset.sum_bij (fun k _ => (e k).val) (fun k _ => (e k).property)
          (fun k1 _ k2 _ h => e.injective (Subtype.ext h))
          (fun t ht => ⟨e.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have hR_ij : (rank1Sum Sᶜ) i j = ∑ t ∈ Sᶜ, A i t * d t * A j t := by
      dsimp [rank1Sum]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring
    rw [hA_ij, Matrix.add_apply, hB0_ij, hR_ij, Finset.sum_add_sum_compl]
  rw [hdecomp, ← hB0_det]
  exact (hstep Sᶜ).2

-- =====================================================================
-- 2. Rightmost-Pivot Determinant Preservation under Lower-Triangular `U`
-- =====================================================================

/-- If `S ⊆ Fin s0` (`|S| = r`) maximizes `∑_{b ∈ S} b.val` among all `r`-subsets with `det(C_S) ≠ 0`,
and `U : Matrix (Fin s0) (Fin s0) ℚ` is lower-triangular with `1`s on the diagonal (`U a b = 0` for `a < b`,
`U b b = 1`), then `det((C * U)_S) = det(C_S)`. -/
theorem det_mul_lowerTri_max_pivot {r s0 : Nat}
    (C : Matrix (Fin r) (Fin s0) ℚ) (U : Matrix (Fin s0) (Fin s0) ℚ)
    (hU_tri : ∀ a b : Fin s0, a.val < b.val → U a b = 0)
    (hU_diag : ∀ b : Fin s0, U b b = 1)
    (S : Finset (Fin s0)) (hcard : S.card = r) (e : Fin r ≃ S)
    (hmax : ∀ (S' : Finset (Fin s0)) (hcard' : S'.card = r) (e' : Fin r ≃ S'),
      (∑ b ∈ S, b.val) < (∑ b ∈ S', b.val) →
      (Matrix.of (fun i j : Fin r => C i (e' j).val)).det = 0) :
    (Matrix.of (fun i j : Fin r => (C * U) i (e j).val)).det =
      (Matrix.of (fun i j : Fin r => C i (e j).val)).det := by
  let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of (fun i j => (C * U) i (e j).val)
  let CS : Matrix (Fin r) (Fin r) ℚ := Matrix.of (fun i j => C i (e j).val)
  -- Express `Mᵀ` rows as linear combinations of columns of `C`, then expand `detRowAlternating`
  have hMT : Mᵀ = Matrix.of (fun j : Fin r => ∑ a : Fin s0, U a (e j).val • (fun i : Fin r => C i a)) := by
    ext j i
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hdet_eq : M.det = ∑ f : Fin r → Fin s0, (∏ j : Fin r, U (f j) (e j).val) *
      (Matrix.of (fun i j : Fin r => C i (f j))).det := by
    rw [← Matrix.det_transpose, hMT]
    have h1 := MultilinearMap.map_sum_finset (Matrix.detRowAlternating (R := ℚ) (n := Fin r)).toMultilinearMap
      (A := fun _ : Fin r => (Finset.univ : Finset (Fin s0)))
      (g := fun j a => U a (e j).val • (fun i : Fin r => C i a))
    have h2 : (Matrix.of (fun j : Fin r => ∑ a : Fin s0, U a (e j).val • (fun i : Fin r => C i a))).det =
        (Matrix.detRowAlternating (R := ℚ) (n := Fin r)).toMultilinearMap
          (fun j : Fin r => ∑ a ∈ (Finset.univ : Finset (Fin s0)), U a (e j).val • (fun i : Fin r => C i a)) := rfl
    rw [h2, h1]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [smul_eq_mul]
    congr 1
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet_eq]
  let f0 : Fin r → Fin s0 := fun j => (e j).val
  rw [Finset.sum_eq_single f0]
  · have hprod1 : ∏ j : Fin r, U (f0 j) (e j).val = 1 :=
      Finset.prod_eq_one fun j _ => hU_diag (e j).val
    rw [hprod1, one_mul]
  · intro f _ hne
    by_cases hlt : ∃ j : Fin r, (f j).val < (e j).val.val
    · obtain ⟨j, hj⟩ := hlt
      have hprod0 : ∏ j' : Fin r, U (f j') (e j').val = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hU_tri (f j) (e j).val hj)
      rw [hprod0, zero_mul]
    · push_neg at hlt
      by_cases hinj : Function.Injective f
      · have hgt : ∃ j : Fin r, (e j).val.val < (f j).val := by
          by_contra hall
          push_neg at hall
          apply hne
          ext j
          have h1 := hlt j; have h2 := hall j
          change (f j).val = (e j).val.val; omega
        obtain ⟨j0, hj0⟩ := hgt
        let S' : Finset (Fin s0) := Finset.univ.image f
        have hcard' : S'.card = r := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        let e' : Fin r ≃ S' := Equiv.ofBijective (fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ⟨fun j1 j2 h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
        have hsum_S : ∑ b ∈ S, b.val = ∑ j : Fin r, (e j).val.val := by
          symm
          refine Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).property)
            (fun j1 _ j2 _ h => e.injective (Subtype.ext h))
            (fun b hb => ⟨e.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        have hsum_S' : ∑ b ∈ S', b.val = ∑ j : Fin r, (f j).val := by
          dsimp [S']; rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        have hsum_lt : ∑ b ∈ S, b.val < ∑ b ∈ S', b.val := by
          rw [hsum_S, hsum_S']
          exact Finset.sum_lt_sum (fun j _ => hlt j) ⟨j0, Finset.mem_univ j0, hj0⟩
        have hzero : (Matrix.of (fun i j : Fin r => C i (f j))).det = 0 :=
          hmax S' hcard' e' hsum_lt
        rw [hzero, mul_zero]
      · -- `f` not injective -> two identical columns -> `det = 0`
        unfold Function.Injective at hinj; push_neg at hinj
        obtain ⟨j1, j2, hfeq, hne12⟩ := hinj
        have hzero : (Matrix.of (fun i j : Fin r => C i (f j))).det = 0 :=
          Matrix.det_zero_of_column_eq hne12 (fun i => by simp [hfeq])
        rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ f0) h

/-- Any `r × s0` matrix `C` over `ℚ` with linearly independent rows (`∀ x ≠ 0, xᵀ C ≠ 0`)
has an `r`-subset `S ⊆ Fin s0` with `det(C_S) ≠ 0`, and hence a subset maximizing `∑_{b ∈ S} b.val`. -/
theorem exists_max_pivot_submatrix {r s0 : Nat} (C : Matrix (Fin r) (Fin s0) ℚ)
    (hrow_indep : ∀ x : Fin r → ℚ, (∀ j : Fin s0, ∑ i : Fin r, x i * C i j = 0) → x = 0) :
    ∃ (S : Finset (Fin s0)) (hcard : S.card = r) (e : Fin r ≃ S),
      (Matrix.of (fun i j : Fin r => C i (e j).val)).det ≠ 0 ∧
      ∀ (S' : Finset (Fin s0)) (hcard' : S'.card = r) (e' : Fin r ≃ S'),
        (∑ b ∈ S, b.val) < (∑ b ∈ S', b.val) →
        (Matrix.of (fun i j : Fin r => C i (e' j).val)).det = 0 := by
  -- Show columns of `C` span `Fin r → ℚ`, hence contain a basis of size `r`
  have hspan : Submodule.span ℚ (Set.range (fun j : Fin s0 => fun i : Fin r => C i j)) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf_ne, hf_map⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let x : Fin r → ℚ := fun i => f (Pi.single i 1)
    have hx_ne : x ≠ 0 := by
      intro hx0; apply hf_ne; apply LinearMap.ext; intro v
      have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]; simp [map_smul, show ∀ i, f (Pi.single i 1) = 0 from fun i => congrFun hx0 i]
    have hx_orth : ∀ j : Fin s0, ∑ i : Fin r, x i * C i j = 0 := fun j => by
      have hmem : (fun i : Fin r => C i j) ∈ Submodule.span ℚ (Set.range (fun j' : Fin s0 => fun i : Fin r => C i j')) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hfj : f (fun i : Fin r => C i j) = 0 := (Submodule.mem_bot ℚ).mp (hf_map ▸ Submodule.mem_map_of_mem hmem)
      have hcol : (fun i : Fin r => C i j) = ∑ i : Fin r, C i j • Pi.single i (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hcol, map_sum] at hfj
      simp only [map_smul, smul_eq_mul] at hfj
      simpa only [x, mul_comm] using hfj
    exact hx_ne (hrow_indep x hx_orth)
  -- Extract a basis subset `t ⊆ Finset.univ` of columns of `C`
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Set.range (fun j : Fin s0 => fun i : Fin r => C i j))
  -- Map `t` back to `Fin s0` via choice of column index
  have hchoose : ∀ v ∈ t, ∃ j : Fin s0, (fun i : Fin r => C i j) = v := fun v hv => ht_sub hv
  have ht_fin : t.Finite := Set.Finite.subset (Set.finite_range _) ht_sub
  let _ : Fintype t := ht_fin.fintype
  let B := Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, ht_span, hspan])
  have hcard_t : Fintype.card t = r := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let pick : t → Fin s0 := fun v => Classical.choose (hchoose v.1 v.2)
  have hpick_spec : ∀ v : t, (fun i : Fin r => C i (pick v)) = v.1 := fun v => Classical.choose_spec (hchoose v.1 v.2)
  have hpick_inj : Function.Injective pick := fun v1 v2 h => by
    apply Subtype.ext; rw [← hpick_spec v1, ← hpick_spec v2, h]
  let S0 : Finset (Fin s0) := Finset.univ.image pick
  have hS0_card : S0.card = r := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, hcard_t]
  let e0 : Fin r ≃ S0 := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS0_card]))
  have hdet0 : (Matrix.of (fun i j : Fin r => C i (e0 j).val)).det ≠ 0 := by
    intro h0
    -- Columns of `C_{S0}` are linearly independent since they equal `t`
    have hcols_ind : LinearIndependent ℚ (fun j : Fin r => fun i : Fin r => C i (e0 j).val) := by
      let g : Fin r ≃ t := e0.trans (Equiv.ofBijective (fun v : t => (⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_univ v)⟩ : S0))
        ⟨fun v1 v2 h => hpick_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, rfl⟩⟩).symm
      have heq : (fun j : Fin r => fun i : Fin r => C i (e0 j).val) = (fun v : t => v.1) ∘ g := by
        ext j i; simp only [Function.comp_apply, g, Equiv.trans_apply]
        have hspec := hpick_spec (g j)
        have hval : pick (g j) = (e0 j).val := by
          have := Equiv.apply_symm_apply (Equiv.ofBijective (fun v : t => (⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_univ v)⟩ : S0))
            ⟨fun v1 v2 h => hpick_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, rfl⟩⟩) (e0 j)
          exact congrArg Subtype.val this
        rw [← hval]; exact congrFun hspec i
      rw [heq]; exact ht_li.comp g g.injective
    -- Wait: `hMx` says `xᵀ M = 0`, we want `M * y = 0` (right kernel = linear dependence of columns)!
    obtain ⟨y, hy_ne, hMy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hcomb : ∑ j : Fin r, y j • (fun i : Fin r => C i (e0 j).val) = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hi := congrFun hMy i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simpa only [mul_comm] using hi
    have hy0 := Fintype.linearIndependent_iff.mp hcols_ind y hcomb
    exact hy_ne (funext hy0)
  -- Now maximize `∑ b ∈ S, b.val` over the nonempty finite set of valid `r`-subsets
  let good : Finset (Finset (Fin s0)) := (Finset.univ.powersetCard r).filter fun S =>
    ∃ (e : Fin r ≃ S), (Matrix.of (fun i j : Fin r => C i (e j).val)).det ≠ 0
  have hS0_mem : S0 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS0_card⟩, ⟨e0, hdet0⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image good (fun S => ∑ b ∈ S, b.val) ⟨S0, hS0_mem⟩
  obtain ⟨hSpow, e, hdetS⟩ := Finset.mem_filter.mp hS_mem
  have hScard : S.card = r := (Finset.mem_powersetCard.mp hSpow).2
  refine ⟨S, hScard, e, hdetS, fun S' hcard' e' hsum_lt => ?_⟩
  by_contra hne0
  have hS'_mem : S' ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard'⟩, ⟨e', hne0⟩⟩
  have hle := hS_max S' hS'_mem
  omega

-- =====================================================================
-- 3. `bD` Invariance under `PrefixSpanEqB` & Block-Local Lower Bound
-- =====================================================================

/-- Exact `bD` equality under `PrefixSpanEqB`: if `Span_ℤ(R0[0..r)) = Span_ℤ(R[0..r))` then `bD (gramMat R) r = bD (gramMat R0) r`. -/
theorem bD_eq_of_prefixSpanEqB {k : Nat} {R0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of R0).det ≠ 0) {r : Nat} (hr : r ≤ k) (hpref : PrefixSpanEqB R0 R r hr) :
    bD (gramMat R) r = bD (gramMat R0) r := by
  -- Extract `U, V : Matrix (Fin r) (Fin r) ℤ` with `P_R = U * P_R0` and `P_R0 = V * P_R`
  have hR_in : ∀ i : Fin r, memPrefixSpanB R0 r hr (R ⟨i.val, by omega⟩) := fun i =>
    (hpref _).mpr ⟨Pi.single i 1, fun col => by simp [Pi.single_apply]⟩
  have hR0_in : ∀ i : Fin r, memPrefixSpanB R r hr (R0 ⟨i.val, by omega⟩) := fun i =>
    (hpref _).mp ⟨Pi.single i 1, fun col => by simp [Pi.single_apply]⟩
  let U : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i t => Classical.choose (hR_in i) t)
  let V : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i t => Classical.choose (hR0_in i) t)
  let PR : Matrix (Fin r) (Fin k) ℤ := Matrix.of (fun i c => R ⟨i.val, by omega⟩ c)
  let PR0 : Matrix (Fin r) (Fin k) ℤ := Matrix.of (fun i c => R0 ⟨i.val, by omega⟩ c)
  have hU_eq : PR = U * PR0 := by
    ext i c; simp only [PR, PR0, U, Matrix.mul_apply, Matrix.of_apply]
    exact Classical.choose_spec (hR_in i) c
  have hV_eq : PR0 = V * PR := by
    ext i c; simp only [PR, PR0, V, Matrix.mul_apply, Matrix.of_apply]
    exact Classical.choose_spec (hR0_in i) c
  have hG : PR * PRᵀ = U * (PR0 * PR0ᵀ) * Uᵀ := by
    simp only [hU_eq, Matrix.transpose_mul, Matrix.mul_assoc]
  have hG0 : PR0 * PR0ᵀ = V * (PR * PRᵀ) * Vᵀ := by
    simp only [hV_eq, Matrix.transpose_mul, Matrix.mul_assoc]
  have hbDR : bD (gramMat R) r = (PR * PRᵀ).det := by
    unfold bD gramMat; rw [dif_pos hr]
    refine congrArg Matrix.det ?_; ext i j; simp [PR, Matrix.mul_apply]
  have hbDR0 : bD (gramMat R0) r = (PR0 * PR0ᵀ).det := by
    unfold bD gramMat; rw [dif_pos hr]
    refine congrArg Matrix.det ?_; ext i j; simp [PR0, Matrix.mul_apply]
  have hpos0 : 0 < bD (gramMat R0) r := bD_gram_pos R0 hdet0 hr
  have hdet1 : bD (gramMat R) r = U.det ^ 2 * bD (gramMat R0) r := by
    rw [hbDR, hbDR0, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hdet2 : bD (gramMat R0) r = V.det ^ 2 * bD (gramMat R) r := by
    rw [hbDR, hbDR0, hG0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hprod : (U.det * V.det) ^ 2 = 1 := by
    have h1 : (U.det * V.det) ^ 2 * bD (gramMat R0) r = 1 * bD (gramMat R0) r := by
      calc (U.det * V.det) ^ 2 * bD (gramMat R0) r
          = V.det ^ 2 * (U.det ^ 2 * bD (gramMat R0) r) := by ring
        _ = V.det ^ 2 * bD (gramMat R) r := by rw [← hdet1]
        _ = bD (gramMat R0) r := hdet2.symm
        _ = 1 * bD (gramMat R0) r := (one_mul _).symm
    exact mul_right_cancel₀ hpos0.ne' h1
  have hU1 : U.det ^ 2 = 1 := by
    have hsq : U.det ^ 2 * V.det ^ 2 = 1 := by rw [← mul_pow]; exact hprod
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hsq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · linarith [sq_nonneg U.det]
  rw [hdet1, hU1, one_mul]

/-- **Main Block-Local Potential Theorem**:
Whenever `PrefixSpanEqB R0 R base` and `PrefixSpanEqB R0 R stop` (`base ≤ m ≤ stop ≤ k`)
and `R0` is `alpha`-LLL reduced on `[base, stop)` (`1 ≤ alpha`),
`(bD (gramMat R0) m : ℚ) ≤ alpha ^ ((m - base) * (stop - m)) * (bD (gramMat R) m : ℚ)`! -/
theorem bD_block_local_lower {k : Nat} {R0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet : (Matrix.of R).det ≠ 0)
    {base stop m : Nat} (hbm : base ≤ m) (hms : m ≤ stop) (hsk : stop ≤ k)
    (hpref_base : PrefixSpanEqB R0 R base (by omega))
    (hpref_stop : PrefixSpanEqB R0 R stop hsk)
    {alpha : ℚ} (ha1 : 1 ≤ alpha)
    (hlll0 : ∀ j, base ≤ j → (hj : j + 1 < stop) →
      gsSqQ R0 j (by omega) ≤ alpha * gsSqQ R0 (j + 1) (by omega)) :
    (bD (gramMat R0) m : ℚ) ≤ alpha ^ ((m - base) * (stop - m)) * (bD (gramMat R) m : ℚ) := by
  by_cases hmb : m = base
  · subst hmb; simp [bD_eq_of_prefixSpanEqB hdet0 (by omega) hpref_base]
  by_cases hmst : m = stop
  · subst hmst; simp [bD_eq_of_prefixSpanEqB hdet0 hsk hpref_stop]
  -- Core case: `base < m < stop`, let `r = m - base > 0`, `s0 = stop - base > r`
  let r : Nat := m - base
  let s0 : Nat := stop - base
  have hr_def : r = m - base := rfl
  have hs0_def : s0 = stop - base := rfl
  have hr_pos : 0 < r := by omega
  have hr_lt : r < s0 := by omega
  have hm_eq : base + r = m := by omega
  have hstop_eq : base + s0 = stop := by omega
  -- 1. Build integer transition matrix `T : Matrix (Fin m) (Fin stop) ℤ` with `P_R = T * P_R0`,
  --    where `T[0..base, 0..base] = Ttop` (unimodular, `Ttop.det^2 = 1`), `T[0..base, base..stop) = 0`,
  --    and `T[base..m, base..stop) = C` (`r × s0` integer matrix).
  have hR_base_in : ∀ i : Fin base, memPrefixSpanB R0 base (by omega) (R ⟨i.val, by omega⟩) := fun i =>
    (hpref_base _).mpr ⟨Pi.single i 1, fun col => by simp [Pi.single_apply]⟩
  have hR0_base_in : ∀ i : Fin base, memPrefixSpanB R base (by omega) (R0 ⟨i.val, by omega⟩) := fun i =>
    (hpref_base _).mp ⟨Pi.single i 1, fun col => by simp [Pi.single_apply]⟩
  have hR_mid_in : ∀ i : Fin r, memPrefixSpanB R0 stop hsk (R ⟨base + i.val, by omega⟩) := fun i =>
    (hpref_stop _).mpr ⟨Pi.single ⟨base + i.val, by omega⟩ 1, fun col => by simp [Pi.single_apply]⟩
  let Ttop : Matrix (Fin base) (Fin base) ℤ := Matrix.of (fun i t => Classical.choose (hR_base_in i) t)
  let Vtop : Matrix (Fin base) (Fin base) ℤ := Matrix.of (fun i t => Classical.choose (hR0_base_in i) t)
  let Cint : Matrix (Fin r) (Fin s0) ℤ := Matrix.of (fun i j => Classical.choose (hR_mid_in i) ⟨base + j.val, by omega⟩)
  let Dint : Matrix (Fin r) (Fin base) ℤ := Matrix.of (fun i j => Classical.choose (hR_mid_in i) ⟨j.val, by omega⟩)
  -- Show `Ttop.det ^ 2 = 1` (using `bD_eq_of_prefixSpanEqB` / same argument)
  have hTtop_det : Ttop.det ^ 2 = 1 := by
    let PRb : Matrix (Fin base) (Fin k) ℤ := Matrix.of (fun i c => R ⟨i.val, by omega⟩ c)
    let PR0b : Matrix (Fin base) (Fin k) ℤ := Matrix.of (fun i c => R0 ⟨i.val, by omega⟩ c)
    have hU : PRb = Ttop * PR0b := by
      ext i c; simp only [PRb, PR0b, Ttop, Matrix.mul_apply, Matrix.of_apply]; exact Classical.choose_spec (hR_base_in i) c
    have hV : PR0b = Vtop * PRb := by
      ext i c; simp only [PRb, PR0b, Vtop, Matrix.mul_apply, Matrix.of_apply]; exact Classical.choose_spec (hR0_base_in i) c
    have hG1 : PRb * PRbᵀ = Ttop * (PR0b * PR0bᵀ) * Ttopᵀ := by simp only [hU, Matrix.transpose_mul, Matrix.mul_assoc]
    have hG2 : PR0b * PR0bᵀ = Vtop * (PRb * PRbᵀ) * Vtopᵀ := by simp only [hV, Matrix.transpose_mul, Matrix.mul_assoc]
    have hpos0 : 0 < (PR0b * PR0bᵀ).det := by
      have h := bD_gram_pos R0 hdet0 (by omega : base ≤ k)
      have heq : bD (gramMat R0) base = (PR0b * PR0bᵀ).det := by
        unfold bD gramMat; rw [dif_pos (by omega : base ≤ k)]
        refine congrArg Matrix.det ?_; ext i j; simp [PR0b, Matrix.mul_apply]
      rwa [← heq]
    have hd1 : (PRb * PRbᵀ).det = Ttop.det ^ 2 * (PR0b * PR0bᵀ).det := by
      rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hd2 : (PR0b * PR0bᵀ).det = Vtop.det ^ 2 * (PRb * PRbᵀ).det := by
      rw [hG2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hmul : (Ttop.det * Vtop.det) ^ 2 = 1 := by
      apply mul_right_cancel₀ hpos0.ne'
      calc (Ttop.det * Vtop.det) ^ 2 * (PR0b * PR0bᵀ).det
          = Vtop.det ^ 2 * (Ttop.det ^ 2 * (PR0b * PR0bᵀ).det) := by ring
        _ = Vtop.det ^ 2 * (PRb * PRbᵀ).det := by rw [← hd1]
        _ = (PR0b * PR0bᵀ).det := hd2.symm
        _ = 1 * (PR0b * PR0bᵀ).det := (one_mul _).symm
    have hsq : Ttop.det ^ 2 * Vtop.det ^ 2 = 1 := by rw [← mul_pow]; exact hmul
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hsq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · linarith [sq_nonneg Ttop.det]
  -- 2. Construct `T : Matrix (Fin m) (Fin stop) ℚ`, lower-triangular `U : Matrix (Fin stop) (Fin stop) ℚ`,
  --    and positive diagonal `d : Fin stop → ℚ` (`d t = gsSqQ R0 t`) so `gramMat_m(R) = (T * U) * diag(d) * (T * U)ᵀ`!
  let T : Matrix (Fin m) (Fin stop) ℚ := Matrix.of fun i j =>
    if hi : i.val < base then
      if hj : j.val < base then (Ttop ⟨i.val, hi⟩ ⟨j.val, hj⟩ : ℚ) else 0
    else
      if hj : j.val < base then (Dint ⟨i.val - base, by omega⟩ ⟨j.val, hj⟩ : ℚ)
      else (Cint ⟨i.val - base, by omega⟩ ⟨j.val - base, by omega⟩ : ℚ)
  let U : Matrix (Fin stop) (Fin stop) ℚ := Matrix.of fun a b =>
    if hlt : b.val < a.val then gsMuQ R0 a.val b.val (by omega) (by omega)
    else if a.val = b.val then 1 else 0
  let d : Fin stop → ℚ := fun t => gsSqQ R0 t.val (by omega)
  have hd_pos : ∀ t : Fin stop, 0 < d t := fun t => (bStar_props R0 hdet0 t.val (by omega)).2.1
  let A : Matrix (Fin m) (Fin stop) ℚ := T * U
  -- Verify `(bD (gramMat R) m : ℚ) = (A * diag(d) * Aᵀ).det`
  have hgram_eq : (Matrix.of (fun i j : Fin m => (gramMat R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ : ℚ))) =
      A * Matrix.diagonal d * Aᵀ := by
    let Q : Matrix (Fin stop) (Fin k) ℚ := Matrix.of fun t c => bStar R0 t.val (by omega) c
    let PRq : Matrix (Fin m) (Fin k) ℚ := Matrix.of fun i c => (R ⟨i.val, by omega⟩ c : ℚ)
    let PR0q : Matrix (Fin stop) (Fin k) ℚ := Matrix.of fun t c => (R0 ⟨t.val, by omega⟩ c : ℚ)
    have hPR_T : PRq = T * PR0q := by
      ext i c
      simp only [PRq, PR0q, T, Matrix.mul_apply, Matrix.of_apply]
      by_cases hi : i.val < base
      · have hspec := Classical.choose_spec (hR_base_in ⟨i.val, hi⟩) c
        have hcast : (R ⟨i.val, by omega⟩ c : ℚ) = ∑ t : Fin base, (Ttop ⟨i.val, hi⟩ t : ℚ) * (R0 ⟨t.val, by omega⟩ c : ℚ) := by
          exact_mod_cast hspec
        rw [hcast]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin stop => j.val < base)) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin base))
            (fun _ _ => Finset.mem_univ _) (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
            (fun j hj => by have hjb := (Finset.mem_filter.mp hj).2; simp [hi, hjb])
        · intro j _ hnot; have hge : ¬(j.val < base) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hi, hge]
      · have hspec := Classical.choose_spec (hR_mid_in ⟨i.val - base, by omega⟩) c
        have hidx : base + (i.val - base) = i.val := by omega
        have hcast : (R ⟨i.val, by omega⟩ c : ℚ) =
            ∑ j : Fin stop, (Classical.choose (hR_mid_in ⟨i.val - base, by omega⟩) j : ℚ) * (R0 ⟨j.val, by omega⟩ c : ℚ) := by
          have hs := hspec; simp only [hidx] at hs; exact_mod_cast hs
        rw [hcast]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < base
        · simp [hi, hj, Dint]
        · have hj2 : base + (j.val - base) = j.val := by omega
          simp [hi, hj, Cint, hj2]
    have hPR0_UQ : PR0q = U * Q := by
      ext a c
      simp only [PR0q, U, Q, Matrix.mul_apply, Matrix.of_apply]
      have hrow := row_eq_bStar_sum R0 (by omega : a.val < k) c
      rw [hrow]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun b : Fin stop => b.val ≤ a.val)) (Finset.subset_univ _)]
      · have hsplit : Finset.univ.filter (fun b : Fin stop => b.val ≤ a.val) =
            insert a (Finset.univ.filter (fun b : Fin stop => b.val < a.val)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul]
        congr 1
        refine Finset.sum_bij (fun b hb => (⟨b.val, (Finset.mem_filter.mp hb).2⟩ : Fin a.val))
          (fun _ _ => Finset.mem_univ _) (fun b1 _ b2 _ h => Fin.ext (Fin.mk.inj h))
          (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
          (fun b hb => by have hlt := (Finset.mem_filter.mp hb).2; simp [hlt])
      · intro b _ hnot
        have hgt : ¬(b.val ≤ a.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h1 : ¬(b.val < a.val) := by omega
        have h2 : a.val ≠ b.val := by omega
        simp [h1, h2]
    have hQQ : Q * Qᵀ = Matrix.diagonal d := by
      ext a b
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, d]
      change gsDot (bStar R0 a.val (by omega)) (bStar R0 b.val (by omega)) = _
      by_cases hab : a = b
      · subst hab; simp [gsSqQ]
      · rw [if_neg hab]
        by_cases hlt : a.val < b.val
        · rw [gsDot_comm]; exact (bStar_props R0 hdet0 b.val (by omega)).1 a.val hlt
        · exact (bStar_props R0 hdet0 a.val (by omega)).1 b.val (by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega)
    have hG_PR : Matrix.of (fun i j : Fin m => (gramMat R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ : ℚ)) = PRq * PRqᵀ := by
      ext i j; simp only [gramMat, PRq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
    rw [hG_PR, hPR_T, hPR0_UQ]
    have hAQ : T * (U * Q) = A * Q := (Matrix.mul_assoc T U Q).symm
    rw [hAQ, Matrix.transpose_mul, Matrix.mul_assoc A Q (Qᵀ * Aᵀ), ← Matrix.mul_assoc Q Qᵀ Aᵀ, hQQ, ← Matrix.mul_assoc A (Matrix.diagonal d) Aᵀ]
  have hbDR_det : (bD (gramMat R) m : ℚ) = (A * Matrix.diagonal d * Aᵀ).det := by
    have h1 : (bD (gramMat R) m : ℚ) = (Matrix.of (fun i j : Fin m => (gramMat R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ : ℚ))).det := by
      unfold bD; rw [dif_pos (by omega : m ≤ k)]
      exact RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b : Fin m => gramMat R ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
    rw [h1, hgram_eq]
  -- 3. Show `C : Matrix (Fin r) (Fin s0) ℚ` has linearly independent rows
  let C : Matrix (Fin r) (Fin s0) ℚ := Matrix.of fun i j => (Cint i j : ℚ)
  let U11 : Matrix (Fin s0) (Fin s0) ℚ := Matrix.of fun a b => U ⟨base + a.val, by omega⟩ ⟨base + b.val, by omega⟩
  have hC_indep : ∀ x : Fin r → ℚ, (∀ j : Fin s0, ∑ i : Fin r, x i * C i j = 0) → x = 0 := by
    intro x hx
    -- If `xᵀ C = 0`, lift to `y : Fin m → ℚ` such that `yᵀ T = 0` (using `Ttop` invertible!), contradicting `bD(R, m) > 0`!
    let TtopQ : Matrix (Fin base) (Fin base) ℚ := Matrix.of fun i j => (Ttop i j : ℚ)
    have hTtopQ_det : TtopQ.det ≠ 0 := by
      have h1 : TtopQ.det = (Ttop.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) Ttop).symm
      rw [h1]; intro h0; have : Ttop.det = 0 := Int.cast_eq_zero.mp h0; rw [this] at hTtop_det; norm_num at hTtop_det
    let rhs : Fin base → ℚ := fun j => -(∑ i : Fin r, x i * (Dint i j : ℚ))
    let z : Fin base → ℚ := (TtopQᵀ)⁻¹.mulVec rhs
    have hz_eq : TtopQᵀ.mulVec z = rhs := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])), Matrix.one_mulVec]
    let y : Fin m → ℚ := fun i => if hi : i.val < base then z ⟨i.val, hi⟩ else x ⟨i.val - base, by omega⟩
    have hyT : ∀ j : Fin stop, ∑ i : Fin m, y i * T i j = 0 := fun j => by
      have hsplit : ∑ i : Fin m, y i * T i j =
          (∑ i : Fin base, z i * T ⟨i.val, by omega⟩ j) +
          (∑ i : Fin r, x i * T ⟨base + i.val, by omega⟩ j) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < base)]
        congr 1
        · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin base))
            (fun _ _ => Finset.mem_univ _) (fun i1 _ i2 _ h => Fin.ext (Fin.mk.inj h))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
            (fun i hi => by have hlt := (Finset.mem_filter.mp hi).2; simp [y, hlt])
        · refine Finset.sum_bij (fun i hi => (⟨i.val - base, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin r))
            (fun _ _ => Finset.mem_univ _) (fun i1 h1 i2 h2 h => by
              have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
              exact Fin.ext (by have := Fin.mk.inj h; omega))
            (fun t _ => ⟨⟨base + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩)
            (fun i hi => by
              have hge := (Finset.mem_filter.mp hi).2
              have hsub : base + (i.val - base) = i.val := by omega
              simp [y, hge, hsub])
      rw [hsplit]
      by_cases hj : j.val < base
      · have h1 : ∑ i : Fin base, z i * T ⟨i.val, by omega⟩ j = ∑ i : Fin base, z i * TtopQ i ⟨j.val, hj⟩ :=
          Finset.sum_congr rfl fun i _ => by simp [T, TtopQ, i.isLt, hj]
        have h2 : ∑ i : Fin base, z i * TtopQ i ⟨j.val, hj⟩ = rhs ⟨j.val, hj⟩ := by
          have := congrFun hz_eq ⟨j.val, hj⟩
          simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
        have h3 : ∑ i : Fin r, x i * T ⟨base + i.val, by omega⟩ j = ∑ i : Fin r, x i * (Dint i ⟨j.val, hj⟩ : ℚ) :=
          Finset.sum_congr rfl fun i _ => by simp [T, hj]
        rw [h1, h2, h3]; dsimp [rhs]; ring
      · have h1 : ∑ i : Fin base, z i * T ⟨i.val, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [T, i.isLt, hj]
        have h2 : ∑ i : Fin r, x i * T ⟨base + i.val, by omega⟩ j = ∑ i : Fin r, x i * C i ⟨j.val - base, by omega⟩ :=
          Finset.sum_congr rfl fun i _ => by
            have hT : T ⟨base + i.val, by omega⟩ j = C i ⟨j.val - base, by omega⟩ := by
              dsimp [T, C]; rw [dif_neg (by omega), dif_neg hj]; congr 2; ext; simp
            rw [hT]
        rw [h1, zero_add, h2]; exact hx ⟨j.val - base, by omega⟩
    have hyA : Aᵀ.mulVec y = 0 := by
      ext j; simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Pi.zero_apply]
      trans ∑ t : Fin stop, (∑ i : Fin m, y i * T i t) * U t j
      · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_eq_zero fun t _ => by rw [hyT t, zero_mul]
    have hyG : (A * Matrix.diagonal d * Aᵀ).mulVec y = 0 := by
      rw [← Matrix.mulVec_mulVec, hyA, Matrix.mulVec_zero]
    have hdet_pos : (A * Matrix.diagonal d * Aᵀ).det ≠ 0 := by
      rw [← hbDR_det]; exact_mod_cast (bD_gram_pos R hdet (by omega : m ≤ k)).ne'
    have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_pos hyG
    ext i
    have hi := congrFun hy0 ⟨base + i.val, by omega⟩
    simpa [y] using hi
  -- 4. Pick rightmost-pivot `r`-subset `S1 ⊆ Fin s0` maximizing `∑_{b ∈ S1} b.val` with `det(C_{S1}) ≠ 0`
  obtain ⟨S1, hS1_card, e1, hdetC1, hmax1⟩ := exists_max_pivot_submatrix C hC_indep
  -- Show `(C * U11)_{S1}.det = C_{S1}.det`
  have hU11_tri : ∀ a b : Fin s0, a.val < b.val → U11 a b = 0 := fun a b hab => by
    dsimp [U11, U]; rw [if_neg (by omega), if_neg (by omega)]
  have hU11_diag : ∀ b : Fin s0, U11 b b = 1 := fun b => by
    dsimp [U11, U]; rw [if_neg (by omega), if_pos rfl]
  have hCU11_det : (Matrix.of (fun i j : Fin r => (C * U11) i (e1 j).val)).det =
      (Matrix.of (fun i j : Fin r => C i (e1 j).val)).det :=
    det_mul_lowerTri_max_pivot C U11 hU11_tri hU11_diag S1 hS1_card e1 hmax1
  -- Since `C` is integer-valued and `det(C_{S1}) ≠ 0`, `det(C_{S1})^2 ≥ 1`!
  have hdetC1_sq : (1 : ℚ) ≤ (Matrix.of (fun i j : Fin r => C i (e1 j).val)).det ^ 2 := by
    let CS1_int : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => Cint i (e1 j).val
    have hcast : (Matrix.of (fun i j : Fin r => C i (e1 j).val)).det = (CS1_int.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) CS1_int).symm
    rw [hcast] at hdetC1 ⊢
    have hneI : CS1_int.det ≠ 0 := fun h0 => hdetC1 (by simp [h0])
    have hge1 : (1 : ℤ) ≤ CS1_int.det ^ 2 := by have := sq_pos_of_ne_zero hneI; omega
    exact_mod_cast hge1
  -- 5. Lift `S1 ⊆ Fin s0` to `S = {0..base-1} ∪ (base + S1) ⊆ Fin stop` of size `m`,
  --    verify `A_S` is block lower-triangular with `det(A_S)^2 = (det C_{S1})^2 ≥ 1`!
  let S_lo : Finset (Fin stop) := Finset.univ.filter fun t : Fin stop => t.val < base
  let S_hi : Finset (Fin stop) := S1.image fun b : Fin s0 => (⟨base + b.val, by omega⟩ : Fin stop)
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun t ht1 ht2 => by
    have h1 := (Finset.mem_filter.mp ht1).2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht2; dsimp at h1; omega
  let S : Finset (Fin stop) := S_lo ∪ S_hi
  have hSlo_card : S_lo.card = base := by
    have h : S_lo = Finset.univ.image (fun j : Fin base => (⟨j.val, by omega⟩ : Fin stop)) := by
      ext t; simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ht; exact ⟨⟨t.val, ht⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [h, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Fin.mk.inj hab)), Finset.card_fin]
  have hShi_card : S_hi.card = r := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by have := Fin.mk.inj hab; omega)), hS1_card]
  have hS_card : S.card = m := by rw [Finset.card_union_of_disjoint hdisj, hSlo_card, hShi_card]; omega
  let eS_fun : Fin m → S := fun j =>
    if hj : j.val < base then ⟨⟨j.val, by omega⟩, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    else ⟨⟨base + (e1 ⟨j.val - base, by omega⟩).val.val, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (e1 ⟨j.val - base, by omega⟩).property)⟩
  have heS_inj : Function.Injective eS_fun := fun j1 j2 h => by
    have hval := congrArg (fun x : S => x.val.val) h
    dsimp [eS_fun] at hval
    split_ifs at hval with h1 h2 h2
    · exact Fin.ext hval
    · dsimp only at hval; omega
    · dsimp only at hval; omega
    · dsimp only at hval
      have hsub : (e1 ⟨j1.val - base, by omega⟩).val = (e1 ⟨j2.val - base, by omega⟩).val := Fin.ext (by omega)
      have hfin := e1.injective (Subtype.ext hsub)
      exact Fin.ext (by have := Fin.mk.inj hfin; omega)
  let eS : Fin m ≃ S := Equiv.ofBijective eS_fun ⟨heS_inj, (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS_card]))).mp heS_inj⟩
  -- Compute `(Matrix.of (fun i j => A i (eS j).val)).det` via block-lower-triangular equivalence `Fin m ≃ Fin base ⊕ Fin r`!
  let splitEquiv : Fin base ⊕ Fin r ≃ Fin m :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨base + i.val, by omega⟩)
      invFun := fun i => if hi : i.val < base then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - base, by omega⟩
      left_inv := fun s => by cases s with | inl i => simp [i.isLt] | inr i => simp
      right_inv := fun i => by by_cases hi : i.val < base <;> simp [hi]; exact Fin.ext (by dsimp; omega) }
  let AS : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => A i (eS j).val
  let TtopQ : Matrix (Fin base) (Fin base) ℚ := Matrix.of fun i j => (Ttop i j : ℚ)
  let U00 : Matrix (Fin base) (Fin base) ℚ := Matrix.of fun a b => U ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hAS_block : AS.submatrix splitEquiv splitEquiv =
      Matrix.fromBlocks (TtopQ * U00) 0
        (Matrix.of fun i j => A ⟨base + i.val, by omega⟩ ⟨j.val, by omega⟩)
        (Matrix.of fun i j => (C * U11) i (e1 j).val) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change A ⟨i.val, by omega⟩ (eS_fun ⟨j.val, by omega⟩).val = (TtopQ * U00) i j
        simp only [eS_fun, j.isLt, ↓reduceDIte, A, TtopQ, U00, Matrix.mul_apply, Matrix.of_apply]
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin stop => t.val < base)) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin base))
            (fun _ _ => Finset.mem_univ _) (fun t1 _ t2 _ h => Fin.ext (Fin.mk.inj h))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
            (fun t ht => by have hlt := (Finset.mem_filter.mp ht).2; simp [T, i.isLt, hlt])
        · intro t _ hnot; have hge : ¬(t.val < base) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [T, i.isLt, hge]
      | inr j =>
        change A ⟨i.val, by omega⟩ (eS_fun ⟨base + j.val, by omega⟩).val = 0
        simp only [eS_fun, show ¬(base + j.val < base) by omega, ↓reduceDIte, A, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t.val < base
        · have hU0 : U t ⟨base + (e1 ⟨base + j.val - base, by omega⟩).val.val, by omega⟩ = 0 := by
            dsimp [U]; rw [if_neg (by omega), if_neg (by omega)]
          rw [hU0, mul_zero]
        · simp [T, i.isLt, ht]
    | inr i =>
      cases j with
      | inl j =>
        change A ⟨base + i.val, by omega⟩ (eS_fun ⟨j.val, by omega⟩).val = A ⟨base + i.val, by omega⟩ ⟨j.val, by omega⟩
        simp only [eS_fun, j.isLt, ↓reduceDIte]
      | inr j =>
        have hsub : base + j.val - base = j.val := by omega
        change A ⟨base + i.val, by omega⟩ (eS_fun ⟨base + j.val, by omega⟩).val = (C * U11) i (e1 j).val
        simp only [eS_fun, show ¬(base + j.val < base) by omega, ↓reduceDIte, hsub, A, Matrix.mul_apply]
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin stop => ¬(t.val < base))) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun t ht => (⟨t.val - base, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin s0))
            (fun _ _ => Finset.mem_univ _) (fun t1 h1 t2 h2 h => by
              have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
              exact Fin.ext (by have := Fin.mk.inj h; omega))
            (fun u _ => ⟨⟨base + u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩)
            (fun t ht => by
              have hge := (Finset.mem_filter.mp ht).2
              have hts : base + (t.val - base) = t.val := by omega
              simp [T, C, U11, hge, hts])
        · intro t _ hnot
          have hlt : t.val < base := by by_contra hc; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          have hU0 : U t ⟨base + (e1 j).val.val, by omega⟩ = 0 := by
            dsimp [U]; rw [if_neg (by omega), if_neg (by omega)]
          rw [hU0, mul_zero]
  have hU00_det : U00.det = 1 := by
    have htri : U00.IsLowerTriangular := fun a b hab => by
      dsimp [U00, U]; rw [ite_eq_right (by have : a.val < b.val := hab; omega), ite_eq_right (by have : a.val < b.val := hab; omega)]
    rw [Matrix.det_of_isLowerTriangular U00 htri]
    exact Finset.prod_eq_one fun a _ => by dsimp [U00, U]; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hTtopQ_det2 : TtopQ.det ^ 2 = 1 := by
    have h1 : TtopQ.det = (Ttop.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) Ttop).symm
    rw [h1]; exact_mod_cast hTtop_det
  have hAS_det_sq : (1 : ℚ) ≤ AS.det ^ 2 := by
    have hsub_det : AS.det = (AS.submatrix splitEquiv splitEquiv).det := (Matrix.det_reindex_self splitEquiv.symm AS).symm
    rw [hsub_det, hAS_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, hU00_det, mul_one, hCU11_det, mul_pow, hTtopQ_det2, one_mul]
    exact hdetC1_sq
  have hAS_ne : AS.det ≠ 0 := fun h0 => by rw [h0] at hAS_det_sq; norm_num at hAS_det_sq
  -- 6. Apply pure-`ℚ` PSD rank-1 monotonicity: `∏ t ∈ S, d t ≤ (bD (gramMat R) m : ℚ)`!
  have hpsd := det_mul_diag_transpose_ge_submatrix A d hd_pos S hS_card eS hAS_ne
  have hprodS_le : ∏ t ∈ S, d t ≤ (bD (gramMat R) m : ℚ) := by
    rw [hbDR_det]
    have hprod_nn : 0 ≤ ∏ t ∈ S, d t := Finset.prod_nonneg fun t _ => (hd_pos t).le
    calc ∏ t ∈ S, d t = 1 * ∏ t ∈ S, d t := (one_mul _).symm
      _ ≤ AS.det ^ 2 * ∏ t ∈ S, d t := mul_le_mul_of_nonneg_right hAS_det_sq hprod_nn
      _ ≤ (A * Matrix.diagonal d * Aᵀ).det := hpsd
  -- 7. Compare `bD(R0, m) = (∏_{t < base} d t) * (∏_{i < r} d(base + i))` vs
  --    `∏_{t ∈ S} d t = (∏_{t < base} d t) * (∏_{b ∈ S1} d(base + b))` via order-isomorphism `Fin r ≃o S1`!
  let ord1 : Fin r ≃o S1 := S1.orderIsoOfFin hS1_card
  have hord_ge : ∀ i : Fin r, i.val ≤ (ord1 i).val.val := by
    intro ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 := ih (by omega)
      have hlt : (ord1 ⟨n, by omega⟩).val.val < (ord1 ⟨n + 1, hn⟩).val.val :=
        ord1.strictMono (show (⟨n, by omega⟩ : Fin r) < ⟨n + 1, hn⟩ by simp [Fin.lt_def])
      dsimp only at h1 ⊢; omega
  have hord_le : ∀ i : Fin r, (ord1 i).val.val ≤ i.val + (s0 - r) := by
    intro i
    -- Backward induction from `r - 1` down to `i` (strictly increasing in `Fin s0`)
    have hback : ∀ t : Nat, (ht : t < r) → (ord1 ⟨r - 1 - t, by omega⟩).val.val + t ≤ s0 - 1 := by
      intro t
      induction t with
      | zero => intro _; have := (ord1 ⟨r - 1, by omega⟩).val.isLt; omega
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have hlt : (ord1 ⟨r - 1 - (t + 1), by omega⟩).val.val < (ord1 ⟨r - 1 - t, by omega⟩).val.val :=
          ord1.strictMono (show (⟨r - 1 - (t + 1), by omega⟩ : Fin r) < ⟨r - 1 - t, by omega⟩ by simp [Fin.lt_def]; omega)
        omega
    have h := hback (r - 1 - i.val) (by omega)
    have hidx : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at h; omega
  have hlll_chain : ∀ a b : Nat, base ≤ a → (hab : a ≤ b) → (hb : b < stop) →
      gsSqQ R0 a (by omega) ≤ alpha ^ (b - a) * gsSqQ R0 b (by omega) := by
    intro a b ha hab hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hlll0 (a + n) (by omega) (by omega)
      have ha_nn : 0 ≤ alpha ^ n := pow_nonneg (by linarith) n
      have hidx : gsSqQ R0 (a + n + 1) (by omega) = gsSqQ R0 (a + (n + 1)) (by omega) := by congr 1
      calc gsSqQ R0 a (by omega)
          ≤ alpha ^ n * gsSqQ R0 (a + n) (by omega) := h1
        _ ≤ alpha ^ n * (alpha * gsSqQ R0 (a + n + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (n + 1) * gsSqQ R0 (a + (n + 1)) (by omega) := by rw [hidx, pow_succ]; ring
  have hprod_S : ∏ t ∈ S, d t = (∏ t : Fin base, d ⟨t.val, by omega⟩) *
      (∏ i : Fin r, d ⟨base + (ord1 i).val.val, by omega⟩) := by
    rw [Finset.prod_union hdisj]
    congr 1
    · symm
      refine Finset.prod_bij (fun j _ => (⟨j.val, by omega⟩ : Fin stop))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
        (fun t ht => ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm
      refine Finset.prod_bij (fun i _ => (⟨base + (ord1 i).val.val, by omega⟩ : Fin stop))
        (fun i _ => Finset.mem_image_of_mem _ (ord1 i).property)
        (fun i1 _ i2 _ h => ord1.injective (Subtype.ext (Fin.ext (by have := Fin.mk.inj h; omega))))
        (fun t ht => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
          exact ⟨ord1.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hprod_R0 : (bD (gramMat R0) m : ℚ) = (∏ t : Fin base, d ⟨t.val, by omega⟩) *
      (∏ i : Fin r, d ⟨base + i.val, by omega⟩) := by
    rw [bD_eq_prod_gsSqQ R0 hdet0 (by omega : m ≤ k)]
    have hrange : ∏ l : Fin m, gsSqQ R0 l.val (by omega) =
        ∏ j ∈ Finset.range m, if hj : j < k then gsSqQ R0 j hj else 1 := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun l _ => (dif_pos (by omega)).symm
    rw [hrange, ← Finset.prod_range_mul_prod_Ico (fun j => if hj : j < k then gsSqQ R0 j hj else 1) hbm]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun t _ => by dsimp [d]; rw [dif_pos (by omega)]
    · symm
      refine Finset.prod_bij (fun i _ => base + i.val) (fun i _ => Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun i1 _ i2 _ h => Fin.ext (by omega))
        (fun j hj => ⟨⟨j - base, by have := Finset.mem_Ico.mp hj; omega⟩, Finset.mem_univ _, by have := Finset.mem_Ico.mp hj; dsimp; omega⟩)
        (fun i _ => by dsimp [d]; rw [dif_pos (by omega)])
  have hmid_le : ∏ i : Fin r, d ⟨base + i.val, by omega⟩ ≤
      alpha ^ (r * (s0 - r)) * ∏ i : Fin r, d ⟨base + (ord1 i).val.val, by omega⟩ := by
    have hpow : alpha ^ (r * (s0 - r)) = ∏ _i : Fin r, alpha ^ (s0 - r) := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    have hprod_ring : ∀ (F : Finset (Fin r)) (f g : Fin r → ℚ),
        (∀ i ∈ F, 0 ≤ f i) → (∀ i ∈ F, f i ≤ g i) → ∏ i ∈ F, f i ≤ ∏ i ∈ F, g i := by
      intro F f g
      induction F using Finset.induction with
      | empty => intros; simp
      | @insert a F ha ih =>
        intro h0 hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a (Finset.mem_insert_self a F))
          (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          ((h0 a (Finset.mem_insert_self a F)).trans (hle a (Finset.mem_insert_self a F)))
    exact hprod_ring Finset.univ _ _ (fun i _ => (hd_pos _).le) fun i _ => by
      dsimp only [d]
      have hch := hlll_chain (base + i.val) (base + (ord1 i).val.val) (by omega)
        (by have := hord_ge i; omega) (by omega)
      have hexp_le : alpha ^ (base + (ord1 i).val.val - (base + i.val)) ≤ alpha ^ (s0 - r) :=
        pow_le_pow_right₀ ha1 (by have := hord_le i; omega)
      exact hch.trans (mul_le_mul_of_nonneg_right hexp_le (bStar_props R0 hdet0 _ (by omega)).2.1.le)
  have hbase_nn : 0 ≤ ∏ t : Fin base, d ⟨t.val, by omega⟩ := Finset.prod_nonneg fun t _ => (hd_pos _).le
  have hsr_eq : r * (s0 - r) = (m - base) * (stop - m) := by dsimp [r, s0]; congr 1; omega
  rw [← hsr_eq, hprod_R0]
  calc (∏ t : Fin base, d ⟨t.val, by omega⟩) * (∏ i : Fin r, d ⟨base + i.val, by omega⟩)
      ≤ (∏ t : Fin base, d ⟨t.val, by omega⟩) *
          (alpha ^ (r * (s0 - r)) * ∏ i : Fin r, d ⟨base + (ord1 i).val.val, by omega⟩) :=
        mul_le_mul_of_nonneg_left hmid_le hbase_nn
    _ = alpha ^ (r * (s0 - r)) * ∏ t ∈ S, d t := by rw [hprod_S]; ring
    _ ≤ alpha ^ (r * (s0 - r)) * (bD (gramMat R) m : ℚ) :=
        mul_le_mul_of_nonneg_left hprodS_le (pow_nonneg (by linarith) _)

-- =====================================================================
-- 4. Block-Local `gsSqQ` Upper & Lower Drift Bounds (<= `alpha^(stop - base)`)
-- =====================================================================

/-- If `PrefixSpanEqB R0 R base`, `PrefixSpanEqB R0 R stop`, and BOTH `R0` and `R` are `alpha`-LLL
on `[base, stop)`, then for every `j ∈ [base, stop)`, `gsSqQ R j` stays within `alpha ^ (2 * (stop - base))`
of `[gsSqQ R0 base, gsSqQ R0 (stop - 1)]`. -/
theorem gsSqQ_block_local_bounds {k : Nat} {R0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet : (Matrix.of R).det ≠ 0)
    {base stop : Nat} (hbs : base < stop) (hsk : stop ≤ k)
    (hpref_base : PrefixSpanEqB R0 R base (by omega))
    (hpref_stop : PrefixSpanEqB R0 R stop hsk)
    {alpha : ℚ} (ha1 : 1 ≤ alpha)
    (hlll0 : ∀ j, base ≤ j → (hj : j + 1 < stop) →
      gsSqQ R0 j (by omega) ≤ alpha * gsSqQ R0 (j + 1) (by omega))
    (hlllR : ∀ j, base ≤ j → (hj : j + 1 < stop) →
      gsSqQ R j (by omega) ≤ alpha * gsSqQ R (j + 1) (by omega)) :
    (∀ j, base ≤ j → (hj : j < stop) →
      gsSqQ R0 base (by omega) ≤ alpha ^ (2 * (stop - base)) * gsSqQ R j (by omega)) ∧
    (∀ j, base ≤ j → (hj : j < stop) →
      gsSqQ R j (by omega) ≤ alpha ^ (2 * (stop - base)) * gsSqQ R0 (stop - 1) (by omega)) := by
  have hchain : ∀ (B : Fin k → Fin k → Int), (Matrix.of B).det ≠ 0 →
      (∀ j, base ≤ j → (hj : j + 1 < stop) → gsSqQ B j (by omega) ≤ alpha * gsSqQ B (j + 1) (by omega)) →
      ∀ a b, base ≤ a → (hab : a ≤ b) → (hb : b < stop) →
        gsSqQ B a (by omega) ≤ alpha ^ (b - a) * gsSqQ B b (by omega) := by
    intro B _ hlll a b ha hab hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hlll (a + n) (by omega) (by omega)
      have heq_idx : gsSqQ B (a + n + 1) (by omega) = gsSqQ B (a + (n + 1)) (by omega) := by congr 1
      calc gsSqQ B a (by omega) ≤ alpha ^ n * gsSqQ B (a + n) (by omega) := h1
        _ ≤ alpha ^ n * (alpha * gsSqQ B (a + n + 1) (by omega)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) n)
        _ = alpha ^ (n + 1) * gsSqQ B (a + (n + 1)) (by omega) := by rw [heq_idx, pow_succ]; ring
  have hbD_base : bD (gramMat R) base = bD (gramMat R0) base :=
    bD_eq_of_prefixSpanEqB hdet0 (by omega) hpref_base
  have hbD_stop : bD (gramMat R) stop = bD (gramMat R0) stop :=
    bD_eq_of_prefixSpanEqB hdet0 hsk hpref_stop
  have hbD_base_pos : (0 : ℚ) < (bD (gramMat R0) base : ℚ) := by
    exact_mod_cast bD_gram_pos R0 hdet0 (by omega : base ≤ k)
  have hbD_stop_pos : (0 : ℚ) < (bD (gramMat R0) stop : ℚ) := by
    exact_mod_cast bD_gram_pos R0 hdet0 hsk
  constructor
  · -- Lower bound on `gsSqQ R j`: apply `bD_block_local_lower` at `m = base + 1`!
    intro j hbj hj
    have hlow1 := bD_block_local_lower hdet0 hdet (m := base + 1) (by omega) (by omega) hsk hpref_base hpref_stop ha1 hlll0
    have hR0_b1 : (bD (gramMat R0) (base + 1) : ℚ) = (bD (gramMat R0) base : ℚ) * gsSqQ R0 base (by omega) := by
      have h := gsSqQ_eq_bD_div R0 hdet0 (by omega : base < k)
      rw [h]; field_simp [hbD_base_pos.ne']
    have hR_b1 : (bD (gramMat R) (base + 1) : ℚ) = (bD (gramMat R0) base : ℚ) * gsSqQ R base (by omega) := by
      have h := gsSqQ_eq_bD_div R hdet (by omega : base < k)
      rw [h, hbD_base]; field_simp [hbD_base_pos.ne']
    rw [hR0_b1, hR_b1] at hlow1
    have hgs0 : gsSqQ R0 base (by omega) ≤ alpha ^ (stop - (base + 1)) * gsSqQ R base (by omega) := by
      have h1 : (base + 1 - base) * (stop - (base + 1)) = stop - (base + 1) := by
        rw [show base + 1 - base = 1 by omega, one_mul]
      rw [h1] at hlow1
      have hlow1' : (bD (gramMat R0) base : ℚ) * gsSqQ R0 base (by omega) ≤
          (bD (gramMat R0) base : ℚ) * (alpha ^ (stop - (base + 1)) * gsSqQ R base (by omega)) := by
        linarith only [hlow1]
      exact le_of_mul_le_mul_left hlow1' hbD_base_pos
    have hch := hchain R hdet hlllR base j le_rfl hbj hj
    have hstep : gsSqQ R0 base (by omega) ≤ alpha ^ (stop - (base + 1) + (j - base)) * gsSqQ R j (by omega) := by
      calc gsSqQ R0 base (by omega) ≤ alpha ^ (stop - (base + 1)) * gsSqQ R base (by omega) := hgs0
        _ ≤ alpha ^ (stop - (base + 1)) * (alpha ^ (j - base) * gsSqQ R j (by omega)) :=
          mul_le_mul_of_nonneg_left hch (pow_nonneg (by linarith) _)
        _ = alpha ^ (stop - (base + 1) + (j - base)) * gsSqQ R j (by omega) := by rw [pow_add]; ring
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha1 (by omega)) (bStar_props R hdet j (by omega)).2.1.le)
  · -- Upper bound on `gsSqQ R j`: apply `bD_block_local_lower` at `m = stop - 1`!
    intro j hbj hj
    have hR_sm1_pos : (0 : ℚ) < (bD (gramMat R) (stop - 1) : ℚ) := by
      exact_mod_cast bD_gram_pos R hdet (by omega : stop - 1 ≤ k)
    have hR0_sm1_pos : (0 : ℚ) < (bD (gramMat R0) (stop - 1) : ℚ) := by
      exact_mod_cast bD_gram_pos R0 hdet0 (by omega : stop - 1 ≤ k)
    have hR_st : (bD (gramMat R0) stop : ℚ) = (bD (gramMat R) (stop - 1) : ℚ) * gsSqQ R (stop - 1) (by omega) := by
      have h := gsSqQ_eq_bD_div R hdet (by omega : stop - 1 < k)
      rw [show stop - 1 + 1 = stop by omega, hbD_stop] at h
      rw [h]; field_simp [hR_sm1_pos.ne']
    have hR0_st : (bD (gramMat R0) stop : ℚ) = (bD (gramMat R0) (stop - 1) : ℚ) * gsSqQ R0 (stop - 1) (by omega) := by
      have h := gsSqQ_eq_bD_div R0 hdet0 (by omega : stop - 1 < k)
      rw [show stop - 1 + 1 = stop by omega] at h
      rw [h]; field_simp [hR0_sm1_pos.ne']
    have hgs_top : gsSqQ R (stop - 1) (by omega) ≤ alpha ^ (stop - 1 - base) * gsSqQ R0 (stop - 1) (by omega) := by
      have hexp : (stop - 1 - base) * (stop - (stop - 1)) = stop - 1 - base := by
        rw [show stop - (stop - 1) = 1 by omega, mul_one]
      have h1 : (bD (gramMat R) (stop - 1) : ℚ) * gsSqQ R (stop - 1) (by omega) =
          (bD (gramMat R0) (stop - 1) : ℚ) * gsSqQ R0 (stop - 1) (by omega) := by rw [← hR_st, hR0_st]
      have hlow_unswap := bD_block_local_lower hdet0 hdet (m := stop - 1) (by omega) (by omega) hsk
        hpref_base hpref_stop ha1 hlll0
      rw [hexp] at hlow_unswap
      have hgs_pos : 0 < gsSqQ R (stop - 1) (by omega) := (bStar_props R hdet (stop - 1) (by omega)).2.1
      have hgs0_pos : 0 < gsSqQ R0 (stop - 1) (by omega) := (bStar_props R0 hdet0 (stop - 1) (by omega)).2.1
      have hmul : (bD (gramMat R) (stop - 1) : ℚ) * gsSqQ R (stop - 1) (by omega) ≤
          (bD (gramMat R) (stop - 1) : ℚ) * (alpha ^ (stop - 1 - base) * gsSqQ R0 (stop - 1) (by omega)) := by
        calc (bD (gramMat R) (stop - 1) : ℚ) * gsSqQ R (stop - 1) (by omega)
            = (bD (gramMat R0) (stop - 1) : ℚ) * gsSqQ R0 (stop - 1) (by omega) := h1
          _ ≤ (alpha ^ (stop - 1 - base) * (bD (gramMat R) (stop - 1) : ℚ)) * gsSqQ R0 (stop - 1) (by omega) :=
              mul_le_mul_of_nonneg_right hlow_unswap hgs0_pos.le
          _ = (bD (gramMat R) (stop - 1) : ℚ) * (alpha ^ (stop - 1 - base) * gsSqQ R0 (stop - 1) (by omega)) := by ring
      exact le_of_mul_le_mul_left hmul hR_sm1_pos
    have hch := hchain R hdet hlllR j (stop - 1) hbj (by omega) (by omega)
    have hstep : gsSqQ R j (by omega) ≤ alpha ^ ((stop - 1 - j) + (stop - 1 - base)) * gsSqQ R0 (stop - 1) (by omega) := by
      calc gsSqQ R j (by omega) ≤ alpha ^ (stop - 1 - j) * gsSqQ R (stop - 1) (by omega) := hch
        _ ≤ alpha ^ (stop - 1 - j) * (alpha ^ (stop - 1 - base) * gsSqQ R0 (stop - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hgs_top (pow_nonneg (by linarith) _)
        _ = alpha ^ ((stop - 1 - j) + (stop - 1 - base)) * gsSqQ R0 (stop - 1) (by omega) := by rw [pow_add]; ring
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha1 (by omega)) (bStar_props R0 hdet0 (stop - 1) (by omega)).2.1.le)

/-- Sharp lower bound specifically at index `base` inside a block-local reduction `[base, stop)`:
`gsSqQ R0 base ≤ alpha ^ (stop - (base + 1)) * gsSqQ R base`.
Notice this needs NO LLL hypothesis on `R` at all — only LLL on the initial snapshot `R0`
plus `PrefixSpanEqB` at `base` and `stop`! For `stop - base ≤ 144`, this yields `C_gap = alpha^143`. -/
theorem gsSqQ_base_local_lower {k base stop : Nat}
    {R0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet : (Matrix.of R).det ≠ 0)
    (hbs : base < stop) (hsk : stop ≤ k)
    (hpref_base : PrefixSpanEqB R0 R base (by omega))
    (hpref_stop : PrefixSpanEqB R0 R stop hsk)
    {alpha : ℚ} (ha1 : 1 ≤ alpha)
    (hlll0 : ∀ j, base ≤ j → (hj : j + 1 < stop) →
      gsSqQ R0 j (by omega) ≤ alpha * gsSqQ R0 (j + 1) (by omega)) :
    gsSqQ R0 base (by omega) ≤ alpha ^ (stop - (base + 1)) * gsSqQ R base (by omega) := by
  have hbD_base : bD (gramMat R) base = bD (gramMat R0) base :=
    bD_eq_of_prefixSpanEqB hdet0 (by omega) hpref_base
  have hbD_base_pos : (0 : ℚ) < (bD (gramMat R0) base : ℚ) := by
    exact_mod_cast bD_gram_pos R0 hdet0 (by omega : base ≤ k)
  have hlow1 := bD_block_local_lower hdet0 hdet (m := base + 1) (by omega) (by omega) hsk
    hpref_base hpref_stop ha1 hlll0
  have hR0_b1 : (bD (gramMat R0) (base + 1) : ℚ) = (bD (gramMat R0) base : ℚ) * gsSqQ R0 base (by omega) := by
    have h := gsSqQ_eq_bD_div R0 hdet0 (by omega : base < k)
    rw [h]; field_simp [hbD_base_pos.ne']
  have hR_b1 : (bD (gramMat R) (base + 1) : ℚ) = (bD (gramMat R0) base : ℚ) * gsSqQ R base (by omega) := by
    have h := gsSqQ_eq_bD_div R hdet (by omega : base < k)
    rw [h, hbD_base]; field_simp [hbD_base_pos.ne']
  rw [hR0_b1, hR_b1] at hlow1
  have h1 : (base + 1 - base) * (stop - (base + 1)) = stop - (base + 1) := by
    rw [show base + 1 - base = 1 by omega, one_mul]
  rw [h1] at hlow1
  have hlow1' : (bD (gramMat R0) base : ℚ) * gsSqQ R0 base (by omega) ≤
      (bD (gramMat R0) base : ℚ) * (alpha ^ (stop - (base + 1)) * gsSqQ R base (by omega)) := by
    linarith only [hlow1]
  exact le_of_mul_le_mul_left hlow1' hbD_base_pos

/-- Block-local LLL swap potential `∏_{m ∈ (lo, hi)} bD(B, m)`. Equals `lllPhi (gramMat B)` when `lo = 0, hi = k`. -/
def lllPhiLocal {k : Nat} (B : Fin k → Fin k → Int) (lo hi : Nat) : Int :=
  ∏ m ∈ Finset.Ico (lo + 1) hi, bD (gramMat B) m

theorem lllPhiLocal_eq_lllPhi {k : Nat} (B : Fin k → Fin k → Int) :
    lllPhiLocal B 0 k = lllPhi (gramMat B) := rfl

theorem lllPhiLocal_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (lo hi : Nat) (hhi : hi ≤ k) : 0 < lllPhiLocal B lo hi := by
  unfold lllPhiLocal
  exact Finset.prod_pos fun m hm => bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)

/-- Product lower bound on `lllPhiLocal`: for ANY basis `R` sharing `PrefixSpanEqB` with an `alpha`-LLL
snapshot `R0` at `lo` and `hi`, `lllPhiLocal R0 lo hi ≤ alpha ^ (∑_{m ∈ (lo,hi)} (m-lo)*(hi-m)) * lllPhiLocal R lo hi`. -/
theorem lllPhiLocal_block_lower {k lo hi : Nat} {R0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet : (Matrix.of R).det ≠ 0)
    (hlh : lo ≤ hi) (hhi : hi ≤ k) (hpref_lo : PrefixSpanEqB R0 R lo (by omega))
    (hpref_hi : PrefixSpanEqB R0 R hi hhi)
    {alpha : ℚ} (ha1 : 1 ≤ alpha)
    (hlll0 : ∀ j, lo ≤ j → (hj : j + 1 < hi) →
      gsSqQ R0 j (by omega) ≤ alpha * gsSqQ R0 (j + 1) (by omega)) :
    (lllPhiLocal R0 lo hi : ℚ) ≤
      alpha ^ (∑ m ∈ Finset.Ico (lo + 1) hi, (m - lo) * (hi - m)) * (lllPhiLocal R lo hi : ℚ) := by
  unfold lllPhiLocal
  rw [Int.cast_prod, Int.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun m hm => by
    have hmk : m ≤ k := by have := (Finset.mem_Ico.mp hm).2; omega
    have hpos : (0 : Int) < bD (gramMat R0) m := bD_gram_pos R0 hdet0 hmk
    exact_mod_cast hpos.le) ?_
  intro m hm
  have hm1 := (Finset.mem_Ico.mp hm).1
  have hm2 := (Finset.mem_Ico.mp hm).2
  exact bD_block_local_lower hdet0 hdet (by omega) (by omega) hhi hpref_lo hpref_hi ha1 hlll0

end HermiteSVP.Gen
