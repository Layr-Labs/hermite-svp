module

public import Submission.Compressor.Dual.MathSuffix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mode B: On-the-Fly Size-Reduced Reversed Dual & Fixed-Point Perturbation Transfers

Covers:
1. Reversal permutation matrix `revMat` and reversed dual `reversedDual A = P * A⁻¹ᵀ * P`
   (upper-triangular with diagonal `r_{k-1}⁻¹, ..., r_0⁻¹` and `det = det(A)⁻¹`).
2. Constructive on-the-fly column-by-column size-reduced reversed dual
   `D' = reversedDual A * castBasis U` via the zero-blowup recurrence `B_rev * D' = U`,
   proving `U` is unit upper-triangular (`det U = 1`, `|U i j| ≤ (k + 3)/4` under size reduction),
   `D'` is upper-triangular with diagonal `r_{k-1}⁻¹, ..., r_0⁻¹`, `|D' i j| ≤ D' i i / 2`,
   and `D'.det = A.det⁻¹`.
3. End-to-end Mode B Dual-to-Primal HSVP transfer (`z ↦ y = P *ᵥ (U *ᵥ z)`), including
   optional Dual Diagonal Capping and general orthogonal/LLL factorization lifting.
4. Fixed-point perturbation transfers:
   - Left-residual (`L_hat * L = 1 + R` + diagonal error `δ`),
   - Right-residual on-the-fly (`M_rev * N_hat = castBasis U + R` + diagonal error `δ`),
   - Composition with compensated triangular rounding `Z' = (1 + F_round) * (s • D'_hat)`.
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Dual

@[expose] public section

-- =====================================================================
-- 1. Reversal Permutation Matrix `revMat` & Reversed Dual `reversedDual`
-- =====================================================================

/-- Order-reversing permutation matrix `P_{ij} = 1` iff `i = Fin.rev j`. -/
def revMat (k : ℕ) : Square k :=
  Matrix.of fun i j => if i = Fin.rev j then 1 else 0

/-- Reverse the entries of a vector `x : Fin k → α`. -/
def revVec {α : Type*} {k : ℕ} (x : Fin k → α) : Fin k → α :=
  fun i => x (Fin.rev i)

/-- Reversed dual matrix `P * (A⁻¹)ᵀ * P`. -/
noncomputable def reversedDual {k : ℕ} (A : Square k) : Square k :=
  revMat k * (A⁻¹)ᵀ * revMat k

/-- Reversed transpose matrix `P * Aᵀ * P` (inverse of `reversedDual A`). -/
def reversedTranspose {k : ℕ} (A : Square k) : Square k :=
  revMat k * Aᵀ * revMat k

theorem revMat_apply {k : ℕ} (i j : Fin k) :
    revMat k i j = if i = Fin.rev j then 1 else 0 := rfl

theorem revMat_transpose (k : ℕ) : (revMat k)ᵀ = revMat k := by
  ext i j
  simp only [Matrix.transpose_apply, revMat_apply]
  have hiff : j = Fin.rev i ↔ i = Fin.rev j := by
    constructor <;> (intro h; subst h; simp)
  simp only [hiff]

theorem revMat_mul_self (k : ℕ) : revMat k * revMat k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · have hiff : Fin.rev i = Fin.rev j ↔ i = j := Fin.rev_inj
    simp [hiff]
  · intro l _ hl
    have hne : i ≠ Fin.rev l := by
      intro h; apply hl; rw [h, Fin.rev_rev]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem revMat_transpose_mul_self (k : ℕ) : (revMat k)ᵀ * revMat k = 1 := by
  rw [revMat_transpose, revMat_mul_self]

theorem revMat_det_sq (k : ℕ) : (revMat k).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (revMat_mul_self k)
  rw [Matrix.det_mul, Matrix.det_one] at h
  simpa only [sq] using h

theorem revMat_det_ne_zero (k : ℕ) : (revMat k).det ≠ 0 := by
  intro h
  have hsq := revMat_det_sq k
  rw [h, zero_pow (by norm_num)] at hsq
  norm_num at hsq

theorem revMat_conj_apply {k : ℕ} (M : Square k) (i j : Fin k) :
    (revMat k * M * revMat k) i j = M (Fin.rev i) (Fin.rev j) := by
  simp only [Matrix.mul_apply, revMat_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · simp
    · intro l _ hl
      have hne : i ≠ Fin.rev l := by intro h; apply hl; rw [h, Fin.rev_rev]
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem action_revMat_intCoords {k : ℕ} (x : IntVec k) :
    action (revMat k) (intCoords x) = intCoords (revVec x) := by
  ext i
  simp only [action_apply, revMat_apply, intCoords, revVec]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro j _ hj
    have hne : i ≠ Fin.rev j := by intro h; apply hj; rw [h, Fin.rev_rev]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_action_revMat {k : ℕ} (x : Space k) :
    ‖action (revMat k) x‖ = ‖x‖ :=
  orthogonal_norm (revMat k) (revMat_transpose_mul_self k) x

theorem norm_action_revMat_conj {k : ℕ} (M : Square k) :
    ‖action (revMat k * M * revMat k)‖ = ‖action M‖ := by
  have hle : ∀ X : Square k, ‖action (revMat k * X * revMat k)‖ ≤ ‖action X‖ := fun X => by
    refine (action _).opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [action_mul_apply, action_mul_apply, norm_action_revMat]
    calc ‖action X (action (revMat k) x)‖
        ≤ ‖action X‖ * ‖action (revMat k) x‖ := (action X).le_opNorm _
      _ = ‖action X‖ * ‖x‖ := by rw [norm_action_revMat]
  refine le_antisymm (hle M) ?_
  have hback : revMat k * (revMat k * M * revMat k) * revMat k = M := by
    calc revMat k * (revMat k * M * revMat k) * revMat k
        = (revMat k * revMat k) * M * (revMat k * revMat k) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [revMat_mul_self, Matrix.one_mul, Matrix.mul_one]
  simpa only [hback] using hle (revMat k * M * revMat k)

theorem revVec_ne_zero {α : Type*} [Zero α] {k : ℕ} {x : Fin k → α} (hx : x ≠ 0) :
    revVec x ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi := congrFun h (Fin.rev i)
  simpa [revVec, Fin.rev_rev] using hi

theorem reversedTranspose_apply {k : ℕ} (A : Square k) (i j : Fin k) :
    reversedTranspose A i j = A (Fin.rev j) (Fin.rev i) := by
  unfold reversedTranspose
  rw [revMat_conj_apply, Matrix.transpose_apply]

theorem reversedDual_apply {k : ℕ} (A : Square k) (i j : Fin k) :
    reversedDual A i j = A⁻¹ (Fin.rev j) (Fin.rev i) := by
  unfold reversedDual
  rw [revMat_conj_apply, Matrix.transpose_apply]

theorem reversedTranspose_isUpperTriangular {k : ℕ} (A : Square k) (htri : A.IsUpperTriangular) :
    (reversedTranspose A).IsUpperTriangular := by
  intro i j hij
  rw [reversedTranspose_apply]
  exact htri (Fin.rev_lt_rev.mpr hij)

theorem reversedTranspose_diag {k : ℕ} (A : Square k) (i : Fin k) :
    reversedTranspose A i i = A (Fin.rev i) (Fin.rev i) :=
  reversedTranspose_apply A i i

theorem reversedDual_isUpperTriangular {k : ℕ} (A : Square k)
    (htri : A.IsUpperTriangular) (hdiag : ∀ i, A i i ≠ 0) :
    (reversedDual A).IsUpperTriangular := by
  intro i j hij
  rw [reversedDual_apply]
  exact (inv_isUpperTriangular_and_diag A htri hdiag).1 (Fin.rev_lt_rev.mpr hij)

theorem reversedDual_diag {k : ℕ} (A : Square k)
    (htri : A.IsUpperTriangular) (hdiag : ∀ i, A i i ≠ 0) (i : Fin k) :
    reversedDual A i i = (A (Fin.rev i) (Fin.rev i))⁻¹ := by
  rw [reversedDual_apply]
  exact (inv_isUpperTriangular_and_diag A htri hdiag).2 (Fin.rev i)

/-- Explicit diagonal indices of `reversedDual (suffixBlock A s₀ hs₀)` are `r_{t-1}⁻¹, ..., r_{s₀}⁻¹`. -/
theorem reversedDual_suffixBlock_diag {t : ℕ} (A : Square t)
    (htri : A.IsUpperTriangular) (hdiag : ∀ i, A i i ≠ 0)
    {s₀ : ℕ} (hs₀ : s₀ ≤ t) (i : Fin (t - s₀)) :
    reversedDual (suffixBlock A s₀ hs₀) i i =
      (A ⟨t - 1 - i.val, by omega⟩ ⟨t - 1 - i.val, by omega⟩)⁻¹ := by
  rw [reversedDual_diag _ (suffixBlock_isUpperTriangular A htri s₀ hs₀)
    (fun j => hdiag (suffixIdx s₀ hs₀ j)) i, suffixBlock_diag]
  have hidx : suffixIdx s₀ hs₀ (Fin.rev i) = ⟨t - 1 - i.val, by omega⟩ := by
    apply Fin.ext
    change s₀ + (t - s₀ - (i.val + 1)) = t - 1 - i.val
    have := i.isLt
    omega
  rw [hidx]

theorem reversedDual_det {k : ℕ} (A : Square k) :
    (reversedDual A).det = A.det⁻¹ := by
  unfold reversedDual
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  have hsq := revMat_det_sq k
  calc (revMat k).det * A.det⁻¹ * (revMat k).det
      = (revMat k).det ^ 2 * A.det⁻¹ := by ring
    _ = A.det⁻¹ := by rw [hsq, one_mul]

theorem reversedTranspose_mul_reversedDual {k : ℕ} (A : Square k) (hA : A.det ≠ 0) :
    reversedTranspose A * reversedDual A = 1 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  unfold reversedTranspose reversedDual
  calc (revMat k * Aᵀ * revMat k) * (revMat k * (A⁻¹)ᵀ * revMat k)
      = revMat k * Aᵀ * (revMat k * revMat k) * (A⁻¹)ᵀ * revMat k := by
          simp only [Matrix.mul_assoc]
    _ = revMat k * (Aᵀ * (A⁻¹)ᵀ) * revMat k := by
          rw [revMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = revMat k * 1 * revMat k := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hunit, Matrix.transpose_one]
    _ = 1 := by rw [Matrix.mul_one, revMat_mul_self]

theorem reversedDual_mul_reversedTranspose {k : ℕ} (A : Square k) (hA : A.det ≠ 0) :
    reversedDual A * reversedTranspose A = 1 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  unfold reversedTranspose reversedDual
  calc (revMat k * (A⁻¹)ᵀ * revMat k) * (revMat k * Aᵀ * revMat k)
      = revMat k * (A⁻¹)ᵀ * (revMat k * revMat k) * Aᵀ * revMat k := by
          simp only [Matrix.mul_assoc]
    _ = revMat k * ((A⁻¹)ᵀ * Aᵀ) * revMat k := by
          rw [revMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = revMat k * 1 * revMat k := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hunit, Matrix.transpose_one]
    _ = 1 := by rw [Matrix.mul_one, revMat_mul_self]

/-- Exact duality between Dual Diagonal Capping on `A` and Primal Diagonal Flooring on `reversedDual A`. -/
theorem reversedDual_dualCapMatrix {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    (A : Square k) (hA : A.det ≠ 0) :
    reversedDual (dualCapMatrix d A) =
      Matrix.diagonal (revVec fun i => (d i)⁻¹) * reversedDual A := by
  unfold reversedDual
  rw [dualCapMatrix_invTranspose_eq hd A hA]
  have hconj : revMat k * Matrix.diagonal (fun i => (d i)⁻¹) * revMat k =
      Matrix.diagonal (revVec fun i => (d i)⁻¹) := by
    ext i j
    rw [revMat_conj_apply]
    by_cases h : i = j
    · subst h; simp [revVec]
    · have hne : Fin.rev i ≠ Fin.rev j := fun heq => h (Fin.rev_inj.mp heq)
      simp [h, hne]
  calc revMat k * (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ) * revMat k
      = (revMat k * Matrix.diagonal (fun i => (d i)⁻¹) * revMat k) *
          (revMat k * (A⁻¹)ᵀ * revMat k) := by
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc (revMat k) (revMat k), revMat_mul_self, Matrix.one_mul]
    _ = Matrix.diagonal (revVec fun i => (d i)⁻¹) * (revMat k * (A⁻¹)ᵀ * revMat k) := by
          rw [hconj]

-- =====================================================================
-- 2. On-the-Fly Column-by-Column Size-Reduced Reversed Dual (`D' = D_rev * U`)
-- =====================================================================

/-- Constructive on-the-fly column-by-column size-reduction recurrence solving `B_rev * D' = U`
upward within each column `j` (`i = j, j-1, ..., 0`), returning `(D' i j, U i j)` without ever
materializing unreduced dual entries. -/
noncomputable def onTheFlyDualPair {k : ℕ} (A : Square k) (i j : Fin k) : ℝ × ℤ :=
  let B := reversedTranspose A
  if _hij : i = j then
    ((B j j)⁻¹, 1)
  else if _hlt : i < j then
    let t := ∑ l ∈ (Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).attach,
      B i l.1 * (onTheFlyDualPair A l.1 j).1
    let u : ℤ := round t
    (((u : ℝ) - t) / B i i, u)
  else
    (0, 0)
termination_by j.val - i.val
decreasing_by
  have hl := (Finset.mem_filter.mp l.2).2
  have : i.val < l.1.val := hl.1
  have : l.1.val ≤ j.val := hl.2
  omega

/-- On-the-fly size-reduced reversed dual basis `D' = (P * A⁻¹ᵀ * P) * U`. -/
noncomputable def onTheFlySizeReducedDual {k : ℕ} (A : Square k) : Square k :=
  Matrix.of fun i j => (onTheFlyDualPair A i j).1

/-- Unit upper-triangular integer unimodular matrix `U ∈ SL_k(ℤ)` built on the fly. -/
noncomputable def onTheFlySizeReducedU {k : ℕ} (A : Square k) : IntMat k :=
  Matrix.of fun i j => (onTheFlyDualPair A i j).2

theorem onTheFlyDualPair_diag {k : ℕ} (A : Square k) (j : Fin k) :
    onTheFlyDualPair A j j = ((reversedTranspose A j j)⁻¹, 1) := by
  rw [onTheFlyDualPair, dite_eq_left rfl]

theorem onTheFlyDualPair_of_gt {k : ℕ} (A : Square k) {i j : Fin k} (hji : j < i) :
    onTheFlyDualPair A i j = (0, 0) := by
  rw [onTheFlyDualPair, dite_eq_right (ne_of_gt hji), dite_eq_right (not_lt.mpr hji.le)]

theorem onTheFlyDualPair_of_lt {k : ℕ} (A : Square k) {i j : Fin k} (hij : i < j) :
    let B := reversedTranspose A
    let t := ∑ l ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j),
      B i l * onTheFlySizeReducedDual A l j
    onTheFlyDualPair A i j = (((round t : ℤ) - t) / B i i, round t) := by
  intro B t
  rw [onTheFlyDualPair, dite_eq_right (ne_of_lt hij), dite_eq_left hij]
  have hsum : (∑ l ∈ (Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).attach,
      reversedTranspose A i l.1 * (onTheFlyDualPair A l.1 j).1) = t := by
    dsimp only [t, B, onTheFlySizeReducedDual]
    exact Finset.sum_attach (Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j))
      (fun l => reversedTranspose A i l * (onTheFlyDualPair A l j).1)
  rw [hsum]

theorem onTheFlySizeReducedU_isUpperTriangular {k : ℕ} (A : Square k) :
    (onTheFlySizeReducedU A).IsUpperTriangular := by
  intro i j hij
  change (onTheFlyDualPair A i j).2 = 0
  rw [onTheFlyDualPair_of_gt A (show j < i from hij)]

theorem onTheFlySizeReducedU_diag {k : ℕ} (A : Square k) (i : Fin k) :
    onTheFlySizeReducedU A i i = 1 := by
  change (onTheFlyDualPair A i i).2 = 1
  rw [onTheFlyDualPair_diag]

theorem onTheFlySizeReducedU_det {k : ℕ} (A : Square k) :
    (onTheFlySizeReducedU A).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (onTheFlySizeReducedU_isUpperTriangular A)]
  simp [onTheFlySizeReducedU_diag]

theorem onTheFlySizeReducedDual_isUpperTriangular {k : ℕ} (A : Square k) :
    (onTheFlySizeReducedDual A).IsUpperTriangular := by
  intro i j hij
  change (onTheFlyDualPair A i j).1 = 0
  rw [onTheFlyDualPair_of_gt A (show j < i from hij)]

theorem onTheFlySizeReducedDual_diag {k : ℕ} (A : Square k) (i : Fin k) :
    onTheFlySizeReducedDual A i i = (A (Fin.rev i) (Fin.rev i))⁻¹ := by
  change (onTheFlyDualPair A i i).1 = _
  rw [onTheFlyDualPair_diag, reversedTranspose_diag]

/-- Every off-diagonal entry of `onTheFlySizeReducedDual A` is size-reduced:
`|D' i j| ≤ D' i i / 2` for `i < j`. -/
theorem onTheFlySizeReducedDual_size_reduced {k : ℕ} (A : Square k)
    (hpos : ∀ i, 0 < A i i) (i j : Fin k) (hij : i < j) :
    |onTheFlySizeReducedDual A i j| ≤ onTheFlySizeReducedDual A i i / 2 := by
  change |(onTheFlyDualPair A i j).1| ≤ _
  rw [onTheFlyDualPair_of_lt A hij, onTheFlySizeReducedDual_diag, reversedTranspose_diag]
  have hBpos : 0 < A (Fin.rev i) (Fin.rev i) := hpos (Fin.rev i)
  set t := ∑ l ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j),
    reversedTranspose A i l * onTheFlySizeReducedDual A l j
  have hround : |((round t : ℤ) : ℝ) - t| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using abs_sub_round t
  rw [abs_div, abs_of_pos hBpos]
  calc |((round t : ℤ) : ℝ) - t| / A (Fin.rev i) (Fin.rev i)
      ≤ (1 / 2) / A (Fin.rev i) (Fin.rev i) := div_le_div_of_nonneg_right hround hBpos.le
    _ = (A (Fin.rev i) (Fin.rev i))⁻¹ / 2 := by ring

/-- Exact matrix identity `reversedTranspose A * D' = castBasis U`. -/
theorem reversedTranspose_mul_onTheFlyDual {k : ℕ} (A : Square k)
    (htri : A.IsUpperTriangular) (hdiag : ∀ i, A i i ≠ 0) :
    reversedTranspose A * onTheFlySizeReducedDual A = castBasis (onTheFlySizeReducedU A) := by
  have hBtri := reversedTranspose_isUpperTriangular A htri
  have hDtri := onTheFlySizeReducedDual_isUpperTriangular A
  ext i j
  simp only [Matrix.mul_apply, castBasis, Matrix.map_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- Case i < j
    have hsplit : ∑ l : Fin k, reversedTranspose A i l * onTheFlySizeReducedDual A l j =
        reversedTranspose A i i * onTheFlySizeReducedDual A i j +
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j),
          reversedTranspose A i l * onTheFlySizeReducedDual A l j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, false_and, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ i := (Finset.mem_erase.mp hl).1
      by_cases hmid : i < l ∧ l ≤ j
      · simp [hmid]
      · simp only [hmid, ↓reduceIte]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hBtri hlt, zero_mul]
        · have hjlt : j < l := by
            by_contra hle; exact hmid ⟨hgt, not_lt.mp hle⟩
          rw [hDtri hjlt, mul_zero]
    rw [hsplit]
    change reversedTranspose A i i * (onTheFlyDualPair A i j).1 +
      ∑ l ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j),
        reversedTranspose A i l * onTheFlySizeReducedDual A l j = ((onTheFlyDualPair A i j).2 : ℝ)
    rw [onTheFlyDualPair_of_lt A hij]
    have hBnz : reversedTranspose A i i ≠ 0 := by rw [reversedTranspose_diag]; exact hdiag (Fin.rev i)
    dsimp only
    rw [mul_div_cancel₀ _ hBnz]
    ring
  · -- Case i = j
    rw [Finset.sum_eq_single i]
    · rw [onTheFlySizeReducedDual_diag, onTheFlySizeReducedU_diag, reversedTranspose_diag,
        Int.cast_one, mul_inv_cancel₀ (hdiag (Fin.rev i))]
    · intro l _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hBtri hlt, zero_mul]
      · rw [hDtri hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · -- Case j < i
    have hU0 : onTheFlySizeReducedU A i j = 0 := onTheFlySizeReducedU_isUpperTriangular A hji
    rw [hU0, Int.cast_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : l < i
    · rw [hBtri hli, zero_mul]
    · have hjlt : j < l := lt_of_lt_of_le hji (not_lt.mp hli)
      rw [hDtri hjlt, mul_zero]

/-- Exact factorization `D' = reversedDual A * castBasis U` and `det D' = (det A)⁻¹`. -/
theorem onTheFlySizeReducedDual_eq {k : ℕ} (A : Square k)
    (htri : A.IsUpperTriangular) (hdiag : ∀ i, A i i ≠ 0) :
    onTheFlySizeReducedDual A = reversedDual A * castBasis (onTheFlySizeReducedU A) ∧
    (onTheFlySizeReducedDual A).det = A.det⁻¹ := by
  have hA : A.det ≠ 0 := htri.det_ne_zero_iff.mpr hdiag
  have heq : onTheFlySizeReducedDual A = reversedDual A * castBasis (onTheFlySizeReducedU A) := by
    calc onTheFlySizeReducedDual A
        = 1 * onTheFlySizeReducedDual A := (Matrix.one_mul _).symm
      _ = (reversedDual A * reversedTranspose A) * onTheFlySizeReducedDual A := by
            rw [reversedDual_mul_reversedTranspose A hA]
      _ = reversedDual A * (reversedTranspose A * onTheFlySizeReducedDual A) := Matrix.mul_assoc _ _ _
      _ = reversedDual A * castBasis (onTheFlySizeReducedU A) := by
            rw [reversedTranspose_mul_onTheFlyDual A htri hdiag]
  refine ⟨heq, ?_⟩
  rw [heq, Matrix.det_mul, reversedDual_det, castBasis_det, onTheFlySizeReducedU_det,
    Int.cast_one, mul_one]

/-- **Zero-Blowup Bound on On-the-Fly Unimodular Entries `U`:**
When `A` is size-reduced (`|A r c| ≤ A r r / 2` for `r < c`), every entry of the on-the-fly
unimodular multiplier `U` satisfies `|(U i j : ℝ)| ≤ (k + 3) / 4` (linear in `k`, ZERO `(3/2)^k`!). -/
theorem onTheFlySizeReducedU_entry_bound {k : ℕ} (A : Square k)
    (hpos : ∀ i, 0 < A i i) (hsize : ∀ r c, r < c → |A r c| ≤ A r r / 2)
    (i j : Fin k) (hij : i < j) :
    |(onTheFlySizeReducedU A i j : ℝ)| ≤ ((k : ℝ) + 3) / 4 := by
  change |((onTheFlyDualPair A i j).2 : ℝ)| ≤ _
  rw [onTheFlyDualPair_of_lt A hij]
  dsimp only
  set t := ∑ l ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j),
    reversedTranspose A i l * onTheFlySizeReducedDual A l j
  have ht_le : |t| ≤ ((k : ℝ) + 1) / 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_mem : j ∈ Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hterm_j : |reversedTranspose A i j * onTheFlySizeReducedDual A j j| ≤ 1 / 2 := by
      rw [abs_mul, reversedTranspose_apply, onTheFlySizeReducedDual_diag,
        abs_inv, abs_of_pos (hpos (Fin.rev j))]
      have hsz := hsize (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
      have hmul := mul_le_mul_of_nonneg_right hsz (inv_pos.mpr (hpos (Fin.rev j))).le
      have hsimp : A (Fin.rev j) (Fin.rev j) / 2 * (A (Fin.rev j) (Fin.rev j))⁻¹ = 1 / 2 := by
        field_simp [(hpos (Fin.rev j)).ne']
      linarith
    have hterm_mid : ∀ l ∈ (Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j,
        |reversedTranspose A i l * onTheFlySizeReducedDual A l j| ≤ 1 / 4 := fun l hl => by
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      obtain ⟨hil, hlj⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      have hlt_lj : l < j := lt_of_le_of_ne hlj hne
      rw [abs_mul, reversedTranspose_apply]
      have hB : |A (Fin.rev l) (Fin.rev i)| ≤ A (Fin.rev l) (Fin.rev l) / 2 :=
        hsize (Fin.rev l) (Fin.rev i) (Fin.rev_lt_rev.mpr hil)
      have hD : |onTheFlySizeReducedDual A l j| ≤ (A (Fin.rev l) (Fin.rev l))⁻¹ / 2 := by
        simpa [onTheFlySizeReducedDual_diag] using
          onTheFlySizeReducedDual_size_reduced A hpos l j hlt_lj
      have hprod := mul_le_mul hB hD (abs_nonneg _) (by positivity [hpos (Fin.rev l)])
      have hsimp : A (Fin.rev l) (Fin.rev l) / 2 * ((A (Fin.rev l) (Fin.rev l))⁻¹ / 2) = 1 / 4 := by
        field_simp [(hpos (Fin.rev l)).ne']
        ring
      linarith
    have hsum_mid : ∑ l ∈ (Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j,
        |reversedTranspose A i l * onTheFlySizeReducedDual A l j| ≤ ((k : ℝ) - 1) / 4 := by
      refine (Finset.sum_le_sum hterm_mid).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j).card ≤ k - 1 := by
        have hsub : ((Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j) ⊆
            Finset.univ.erase j := fun l hl =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, Finset.mem_univ l⟩
        exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
      have hk1 : 1 ≤ k := by have := j.isLt; omega
      have hcardR : (((Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j).card : ℝ) ≤
          (k : ℝ) - 1 := by
        have : (((Finset.univ.filter (fun l : Fin k => i < l ∧ l ≤ j)).erase j).card : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        rwa [Nat.cast_sub hk1, Nat.cast_one] at this
      linarith
    linarith
  have hround : |((round t : ℤ) : ℝ) - t| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using abs_sub_round t
  have htri : |((round t : ℤ) : ℝ)| ≤ |t| + 1 / 2 := by
    have h := abs_sub_abs_le_abs_sub ((round t : ℤ) : ℝ) t
    linarith
  linarith

-- =====================================================================
-- 3. Mode B End-to-End Dual-to-Primal HSVP Transfer
-- =====================================================================

/-- Exact norm preservation when lifting `z : IntVec k` on `D' = reversedDual A * castBasis U`
to `y = revVec (U *ᵥ z)` on `(A⁻¹)ᵀ`. -/
theorem modeB_lift_norm_eq {k : ℕ} (A : Square k) (U : IntMat k) (z : IntVec k) :
    let D' := reversedDual A * castBasis U
    let y := revVec (U *ᵥ z)
    ‖action (A⁻¹)ᵀ (intCoords y)‖ = ‖action D' (intCoords z)‖ := by
  intro D' y
  have hact : action D' (intCoords z) = action (revMat k) (action (A⁻¹)ᵀ (intCoords y)) := by
    dsimp only [D', reversedDual, y]
    rw [action_mul_apply, action_mul_apply, action_mul_apply,
      action_castBasis_intCoords, action_revMat_intCoords]
  rw [hact, norm_action_revMat]

/-- **End-to-End Mode B (Dual-to-Primal) HSVP Transfer Theorem:**
For upper-triangular `A : Square t` with positive diagonal, suffix `s₀ < t` satisfying the dual
covolume bound, ANY unimodular `U : IntMat (t - s₀)` with `|U.det| = 1` (in particular
`onTheFlySizeReducedU A_suf`), `D' = reversedDual A_suf * castBasis U`, and compensated-rounded
`Z' = (1 + F) * (s • D')` (`‖action F‖ ≤ η < 1`):
ANY primal HSVP solution `z ≠ 0` satisfying `‖Z' z‖ ≤ γ * det(Z')^(1/k)` lifts to
`y = revVec (U *ᵥ z) ≠ 0` and `w = A⁻¹ᵀ (0, y) ∈ L(A)^* \ {0}` with
`‖w‖ ≤ ((1 + η)/(1 - η)) * γ * det(L(A)^*)^(1/t)`. -/
theorem modeB_dual_to_primal_hsvp_transfer {t : ℕ} (ht : 0 < t) (A : Square t)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (U : IntMat (t - s₀)) (hU : |U.det| = 1)
    (Z' F : Square (t - s₀)) {s η γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ' : Z' = (1 + F) * (s • (reversedDual (suffixBlock A s₀ hs₀.le) * castBasis U)))
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (z : IntVec (t - s₀)) (hz : z ≠ 0)
    (hshort : ‖action Z' (intCoords z)‖ ≤ γ * rootDet |Z'.det| (t - s₀)) :
    let y := revVec (U *ᵥ z)
    let w := action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y))
    y ≠ 0 ∧
    w ∈ dualLattice (realColumnLattice A) ∧
    w ≠ 0 ∧
    ‖w‖ ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| t := by
  intro y w
  have hk : t - s₀ ≠ 0 := by omega
  let A_suf := suffixBlock A s₀ hs₀.le
  let D' := reversedDual A_suf * castBasis U
  have hAsuf_det : A_suf.det ≠ 0 :=
    (suffixBlock_isUpperTriangular A htri s₀ hs₀.le).det_ne_zero_iff.mpr fun j =>
      (hpos (suffixIdx s₀ hs₀.le j)).ne'
  have hUdetR : |(castBasis U).det| = 1 := by rw [castBasis_det]; exact_mod_cast hU
  have hUdet_nz : (castBasis U).det ≠ 0 := fun h => by rw [h, abs_zero] at hUdetR; norm_num at hUdetR
  have hD'_abs_det : |D'.det| = |(A_suf⁻¹)ᵀ.det| := by
    dsimp only [D']
    rw [Matrix.det_mul, abs_mul, hUdetR, mul_one, reversedDual_det,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hD'_det_nz : D'.det ≠ 0 := by
    intro h
    rw [h, abs_zero, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      abs_inv, eq_comm, inv_eq_zero, abs_eq_zero] at hD'_abs_det
    exact hAsuf_det hD'_abs_det
  have hy_nz : y ≠ 0 := by
    apply revVec_ne_zero
    intro hUz
    have hact0 : action (castBasis U) (intCoords z) = 0 := by
      rw [action_castBasis_intCoords, hUz, intCoords_zero]
    have hz0 : intCoords z = 0 :=
      action_injective_of_det_ne_zero (castBasis U) hUdet_nz (hact0.trans (map_zero _).symm)
    exact hz (intCoords_injective (hz0.trans intCoords_zero.symm))
  obtain ⟨_, hw_mem, hw_norm, hw_nz⟩ := embed_suffix_dual_vector A htri hpos s₀ hs₀.le y
  obtain ⟨_, hprimal⟩ := primal_transfer_of_relative_error hk D' Z' F hs hγ hD'_det_nz hZ' hF hη
    (intCoords z) hshort
  have hdet_suf : rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) = dualSuffixScale (fun i => A i i) s₀ := by
    have hdp : 0 < suffixProd (fun i => A i i) s₀ := suffixProd_pos _ hpos s₀
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      suffixBlock_det A htri s₀ hs₀.le, abs_inv, abs_of_pos hdp,
      dualSuffixScale_eq_inv _ hpos s₀, suffixScale, rootDet_inv hdp.le]
  have hdet_full : rootDet |(A⁻¹)ᵀ.det| t = dualSuffixScale (fun i => A i i) 0 := by
    have hdp : 0 < suffixProd (fun i => A i i) 0 := suffixProd_pos _ hpos 0
    have hAdet : A.det = suffixProd (fun i => A i i) 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, suffixProd_eq_fin_prod (fun i => A i i) (Nat.zero_le t)]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [suffixIdx])
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hAdet, abs_inv, abs_of_pos hdp, dualSuffixScale_eq_inv _ hpos 0, suffixScale,
      Nat.sub_zero, rootDet_inv hdp.le]
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  refine ⟨hy_nz, hw_mem, hw_nz hy_nz, ?_⟩
  rw [hw_norm, modeB_lift_norm_eq A_suf U z]
  calc ‖action D' (intCoords z)‖
      ≤ ((1 + η) / (1 - η)) * γ * rootDet |D'.det| (t - s₀) := hprimal
    _ = ((1 + η) / (1 - η)) * γ * rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) := by rw [hD'_abs_det]
    _ ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| t := by
        rw [hdet_suf, hdet_full]
        exact mul_le_mul_of_nonneg_left hcovol (by positivity)

-- =====================================================================
-- 4. Fixed-Point Perturbation Transfers (`L_hat * L = 1 + R` & On-the-Fly)
-- =====================================================================

/-- Operator norm of a diagonal matrix is bounded by any uniform bound on its diagonal entries. -/
theorem opNorm_diagonal_le {k : ℕ} (δ : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ i, |δ i| ≤ ε) : ‖action (Matrix.diagonal δ)‖ ≤ ε := by
  refine (action _).opNorm_le_bound hε fun x => ?_
  apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcoord : action (Matrix.diagonal δ) x i = δ i * x i := by
    simp [action_apply, Matrix.diagonal_apply]
  rw [hcoord, mul_pow]
  have hsq : (δ i) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs (δ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Left-Residual Dual Perturbation Transfer (`L_hat * L = 1 + R` + diagonal error `δ`):**
Given `A = diag(r) * Lᵀ` (`r_i > 0`, `det L ≠ 0`), approximate inverse `L_hat` satisfying
`L_hat * L = 1 + R`, and approximate reciprocal diagonal `r_inv_hat i = (1 + δ i) * (r i)⁻¹`,
the approximate dual basis `D_hat = diag(r_inv_hat) * L_hat` satisfies:
`D_hat = (1 + E_tot) * (A⁻¹)ᵀ`
where `E_tot = diag(δ) + (1 + diag(δ)) * (diag(r⁻¹) * R * diag(r))`,
and conjugating by `P` + right-multiplying by ANY `U` preserves `E_tot` with identical operator norm! -/
theorem left_residual_dual_perturbation {k : ℕ} (A L L_hat R : Square k)
    (r δ r_inv_hat : Fin k → ℝ)
    (hr : ∀ i, r i ≠ 0) (hL : L.det ≠ 0)
    (hA : A = Matrix.diagonal r * Lᵀ)
    (hres : L_hat * L = 1 + R)
    (hr_hat : ∀ i, r_inv_hat i = (1 + δ i) * (r i)⁻¹) :
    let E_tot := Matrix.diagonal δ +
      (1 + Matrix.diagonal δ) * (Matrix.diagonal (fun i => (r i)⁻¹) * R * Matrix.diagonal r)
    let D_hat := Matrix.diagonal r_inv_hat * L_hat
    D_hat = (1 + E_tot) * (A⁻¹)ᵀ ∧
    (∀ i j, E_tot i j = (if i = j then δ i else 0) + (1 + δ i) * (r j / r i) * R i j) ∧
    (∀ U : IntMat k,
      (revMat k * D_hat * revMat k) * castBasis U =
        (1 + revMat k * E_tot * revMat k) * (reversedDual A * castBasis U) ∧
      ‖action (revMat k * E_tot * revMat k)‖ = ‖action E_tot‖) := by
  intro E_tot D_hat
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have hDr_det : (Matrix.diagonal r).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hAdet : A.det ≠ 0 := by
    rw [hA, Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hDr_det hL
  have hunitAt : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hAdet)
  have hDinv_mul : Matrix.diagonal r * Matrix.diagonal (fun i => (r i)⁻¹) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hr i)]
    · simp [h]
  have hAinvT : (A⁻¹)ᵀ = Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹ := by
    have hmul : Aᵀ * (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹) = 1 := by
      calc Aᵀ * (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹)
          = (L * Matrix.diagonal r) * (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹) := by
              rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        _ = L * (Matrix.diagonal r * Matrix.diagonal (fun i => (r i)⁻¹)) * L⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = L * L⁻¹ := by rw [hDinv_mul, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv L hunitL
    rw [Matrix.transpose_nonsing_inv]
    calc Aᵀ⁻¹ = Aᵀ⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Aᵀ⁻¹ * (Aᵀ * (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹)) := by rw [hmul]
      _ = (Aᵀ⁻¹ * Aᵀ) * (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹) := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hunitAt, Matrix.one_mul]
  have hdiag_hat : (1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r i)⁻¹) =
      Matrix.diagonal r_inv_hat := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.mul_diagonal, hr_hat i]
    · simp [Matrix.mul_diagonal, h]
  have hDhat_eq : D_hat = (1 + E_tot) * (A⁻¹)ᵀ := by
    have h1 : 1 + E_tot = (1 + Matrix.diagonal δ) *
        (1 + Matrix.diagonal (fun i => (r i)⁻¹) * R * Matrix.diagonal r) := by
      dsimp only [E_tot]
      rw [mul_add, mul_one, ← add_assoc]
    rw [h1, hAinvT]
    have hmid : (Matrix.diagonal (fun i => (r i)⁻¹) +
          Matrix.diagonal (fun i => (r i)⁻¹) * R) * L⁻¹ =
        (1 + Matrix.diagonal (fun i => (r i)⁻¹) * R * Matrix.diagonal r) *
          (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹) := by
      rw [add_mul, add_mul, Matrix.one_mul]
      congr 1
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc (Matrix.diagonal r), hDinv_mul, Matrix.one_mul]
    calc D_hat
        = Matrix.diagonal r_inv_hat * L_hat := rfl
      _ = Matrix.diagonal r_inv_hat * ((L_hat * L) * L⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hunitL, Matrix.mul_one]
      _ = ((1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r i)⁻¹)) * ((1 + R) * L⁻¹) := by
            rw [hres, hdiag_hat]
      _ = (1 + Matrix.diagonal δ) *
            ((Matrix.diagonal (fun i => (r i)⁻¹) +
              Matrix.diagonal (fun i => (r i)⁻¹) * R) * L⁻¹) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (fun i => (r i)⁻¹)),
              mul_add, Matrix.mul_one]
      _ = (1 + Matrix.diagonal δ) *
            ((1 + Matrix.diagonal (fun i => (r i)⁻¹) * R * Matrix.diagonal r) *
              (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹)) := by rw [hmid]
      _ = (1 + Matrix.diagonal δ) *
            (1 + Matrix.diagonal (fun i => (r i)⁻¹) * R * Matrix.diagonal r) *
            (Matrix.diagonal (fun i => (r i)⁻¹) * L⁻¹) := (Matrix.mul_assoc _ _ _).symm
  refine ⟨hDhat_eq, ?_, ?_⟩
  · intro i j
    dsimp only [E_tot]
    have hmul_entry : ((1 + Matrix.diagonal δ) *
        (Matrix.diagonal (fun l => (r l)⁻¹) * R * Matrix.diagonal r)) i j =
        (1 + δ i) * (r j / r i) * R i j := by
      have hX : (Matrix.diagonal (fun l => (r l)⁻¹) * R * Matrix.diagonal r) i j =
          (r i)⁻¹ * R i j * r j := by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      have h1d : (1 + Matrix.diagonal δ) = Matrix.diagonal (fun l => 1 + δ l) := by
        ext a b
        by_cases h : a = b
        · subst h; simp
        · simp [h]
      rw [h1d, Matrix.diagonal_mul, hX]
      ring
    rw [Matrix.add_apply, Matrix.diagonal_apply, hmul_entry]
  · intro U
    refine ⟨?_, norm_action_revMat_conj E_tot⟩
    calc (revMat k * D_hat * revMat k) * castBasis U
        = (revMat k * ((1 + E_tot) * (A⁻¹)ᵀ) * revMat k) * castBasis U := by rw [hDhat_eq]
      _ = ((revMat k * (1 + E_tot) * revMat k) * (revMat k * (A⁻¹)ᵀ * revMat k)) * castBasis U := by
            congr 1
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc (revMat k) (revMat k), revMat_mul_self, Matrix.one_mul]
      _ = (1 + revMat k * E_tot * revMat k) * (reversedDual A * castBasis U) := by
            have h1 : revMat k * (1 + E_tot) * revMat k = 1 + revMat k * E_tot * revMat k := by
              rw [mul_add, add_mul, Matrix.mul_one, revMat_mul_self]
            rw [h1, Matrix.mul_assoc]
            rfl

/-- **Right-Residual On-the-Fly Perturbation Transfer (`M_rev * N_hat = castBasis U + R` + diagonal error `δ`):**
When `reversedTranspose A = M_rev * diag(r_rev)`, exact normalized dual factor `N` satisfies
`M_rev * N = castBasis U` (`D' = reversedDual A * castBasis U = diag(r_rev⁻¹) * N`),
approximate factor `N_hat` satisfies `M_rev * N_hat = castBasis U + R`, and approximate
reciprocal diagonal satisfies `r_inv_hat i = (1 + δ i) * (r_rev i)⁻¹`:
`D'_hat := diag(r_inv_hat) * N_hat = (1 + E_otf) * D'`
where `E_otf = diag(δ) + (1 + diag(δ)) * (diag(r_rev⁻¹) * (M_rev⁻¹ * R * N⁻¹) * diag(r_rev))`. -/
theorem right_residual_onTheFly_perturbation {k : ℕ} (A M_rev N N_hat R : Square k) (U : IntMat k)
    (r_rev δ r_inv_hat : Fin k → ℝ)
    (hr : ∀ i, r_rev i ≠ 0) (hM : M_rev.det ≠ 0) (hN : N.det ≠ 0)
    (hB : reversedTranspose A = M_rev * Matrix.diagonal r_rev)
    (hMN : M_rev * N = castBasis U)
    (hres : M_rev * N_hat = castBasis U + R)
    (hr_hat : ∀ i, r_inv_hat i = (1 + δ i) * (r_rev i)⁻¹) :
    let D' := reversedDual A * castBasis U
    let E_otf := Matrix.diagonal δ +
      (1 + Matrix.diagonal δ) *
        (Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹) * Matrix.diagonal r_rev)
    let D'_hat := Matrix.diagonal r_inv_hat * N_hat
    D' = Matrix.diagonal (fun i => (r_rev i)⁻¹) * N ∧
    D'_hat = (1 + E_otf) * D' := by
  intro D' E_otf D'_hat
  have hunitM : IsUnit M_rev.det := isUnit_iff_ne_zero.mpr hM
  have hunitN : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
  have hDr_det : (Matrix.diagonal r_rev).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hBdet : (reversedTranspose A).det ≠ 0 := by
    rw [hB, Matrix.det_mul]; exact mul_ne_zero hM hDr_det
  have hAdet : A.det ≠ 0 := by
    intro h0
    apply hBdet
    unfold reversedTranspose
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul]
  have hDinv_mul : Matrix.diagonal r_rev * Matrix.diagonal (fun i => (r_rev i)⁻¹) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hr i)]
    · simp [h]
  have hD'_eq : D' = Matrix.diagonal (fun i => (r_rev i)⁻¹) * N := by
    have hmul : reversedTranspose A * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N) = castBasis U := by
      calc reversedTranspose A * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N)
          = (M_rev * Matrix.diagonal r_rev) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N) := by rw [hB]
        _ = M_rev * (Matrix.diagonal r_rev * Matrix.diagonal (fun i => (r_rev i)⁻¹)) * N := by
              simp only [Matrix.mul_assoc]
        _ = M_rev * N := by rw [hDinv_mul, Matrix.mul_one]
        _ = castBasis U := hMN
    calc D' = reversedDual A * castBasis U := rfl
      _ = reversedDual A * (reversedTranspose A * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N)) := by
            rw [hmul]
      _ = (reversedDual A * reversedTranspose A) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (r_rev i)⁻¹) * N := by
            rw [reversedDual_mul_reversedTranspose A hAdet, Matrix.one_mul]
  have hNhat_eq : N_hat = (1 + M_rev⁻¹ * R * N⁻¹) * N := by
    have h1 : N_hat = N + M_rev⁻¹ * R := by
      calc N_hat = (M_rev⁻¹ * M_rev) * N_hat := by rw [Matrix.nonsing_inv_mul M_rev hunitM, Matrix.one_mul]
        _ = M_rev⁻¹ * (M_rev * N_hat) := Matrix.mul_assoc _ _ _
        _ = M_rev⁻¹ * (M_rev * N + R) := by rw [hres, hMN]
        _ = (M_rev⁻¹ * M_rev) * N + M_rev⁻¹ * R := by rw [mul_add, Matrix.mul_assoc]
        _ = N + M_rev⁻¹ * R := by rw [Matrix.nonsing_inv_mul M_rev hunitM, Matrix.one_mul]
    rw [h1, add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul N hunitN, Matrix.mul_one]
  have hdiag_hat : (1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r_rev i)⁻¹) =
      Matrix.diagonal r_inv_hat := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.mul_diagonal, hr_hat i]
    · simp [Matrix.mul_diagonal, h]
  refine ⟨hD'_eq, ?_⟩
  have h1 : 1 + E_otf = (1 + Matrix.diagonal δ) *
      (1 + Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹) * Matrix.diagonal r_rev) := by
    dsimp only [E_otf]
    rw [mul_add, mul_one, ← add_assoc]
  rw [h1, hD'_eq]
  have hmid : (Matrix.diagonal (fun i => (r_rev i)⁻¹) +
        Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹)) * N =
      (1 + Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹) * Matrix.diagonal r_rev) *
        (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N) := by
    rw [add_mul, add_mul, Matrix.one_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    congr 4
    rw [← Matrix.mul_assoc (Matrix.diagonal r_rev), hDinv_mul, Matrix.one_mul]
  calc D'_hat
      = Matrix.diagonal r_inv_hat * N_hat := rfl
    _ = ((1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r_rev i)⁻¹)) *
          ((1 + M_rev⁻¹ * R * N⁻¹) * N) := by rw [hdiag_hat, hNhat_eq]
    _ = (1 + Matrix.diagonal δ) *
          ((Matrix.diagonal (fun i => (r_rev i)⁻¹) +
            Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹)) * N) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (fun i => (r_rev i)⁻¹)),
            mul_add, Matrix.mul_one]
    _ = (1 + Matrix.diagonal δ) *
          ((1 + Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹) * Matrix.diagonal r_rev) *
            (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N)) := by rw [hmid]
    _ = (1 + Matrix.diagonal δ) *
          (1 + Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * N⁻¹) * Matrix.diagonal r_rev) *
          (Matrix.diagonal (fun i => (r_rev i)⁻¹) * N) := (Matrix.mul_assoc _ _ _).symm

/-- **End-to-End Mode B + Dual Diagonal Capping + Fixed-Point Composition + QR/LLL Factorization Bridge:**
Combines:
- Orthogonal/unimodular factorization `B * castBasis U_lll = Q * A` (`Qᵀ * Q = 1`, `|U_lll.det| = 1`),
- Suffix `s₀ < t` with dual covolume bound,
- Dual diagonal capping `A_cap = diag(d) * A_suf` (`0 < d_i ≤ 1`),
- Unimodular `U` (`|U.det| = 1`, e.g. `onTheFlySizeReducedU A_cap`),
- Fixed-point perturbation `D'_hat = (1 + E_fp) * (reversedDual A_cap * castBasis U)` (`‖E_fp‖ ≤ η_fp`),
- Compensated rounding `Z' = (1 + F_round) * (s • D'_hat)` (`‖F_round‖ ≤ η_round`),
with `η_tot = η_round + η_fp + η_round * η_fp < 1`, lifting ANY primal HSVP solution `z ≠ 0`
for `Z'` to `w_B ∈ dualLattice (realColumnLattice B) \ {0}`! -/
theorem modeB_full_dual_hsvp_transfer {t : ℕ} (ht : 0 < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (U : IntMat (t - s₀)) (hU : |U.det| = 1)
    (D'_hat Z' E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hDhat : D'_hat = (1 + E_fp) * (reversedDual (dualCapMatrix d (suffixBlock A s₀ hs₀.le)) * castBasis U))
    (hZ' : Z' = (1 + F_round) * (s • D'_hat))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (z : IntVec (t - s₀)) (hz : z ≠ 0)
    (hshort : ‖action Z' (intCoords z)‖ ≤ γ * rootDet |Z'.det| (t - s₀)) :
    let η_tot := η_round + η_fp + η_round * η_fp
    let y := revVec (U *ᵥ z)
    let w_B := action Q (action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y)))
    y ≠ 0 ∧
    w_B ∈ dualLattice (realColumnLattice B) ∧
    w_B ≠ 0 ∧
    ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
      rootDet |(B⁻¹)ᵀ.det| t := by
  intro η_tot y w_B
  have hk : t - s₀ ≠ 0 := by omega
  let A_suf := suffixBlock A s₀ hs₀.le
  let A_cap := dualCapMatrix d A_suf
  let D'_cap := reversedDual A_cap * castBasis U
  have hA_det : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
  have hAsuf_det : A_suf.det ≠ 0 :=
    (suffixBlock_isUpperTriangular A htri s₀ hs₀.le).det_ne_zero_iff.mpr fun j =>
      (hpos (suffixIdx s₀ hs₀.le j)).ne'
  have hAcap_det : A_cap.det ≠ 0 := by
    rw [dualCapMatrix_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hd_pos i).ne') hAsuf_det
  have hUdetR : |(castBasis U).det| = 1 := by rw [castBasis_det]; exact_mod_cast hU
  have hUdet_nz : (castBasis U).det ≠ 0 := fun h => by rw [h, abs_zero] at hUdetR; norm_num at hUdetR
  have hDcap_abs_det : |D'_cap.det| = |(A_cap⁻¹)ᵀ.det| := by
    dsimp only [D'_cap]
    rw [Matrix.det_mul, abs_mul, hUdetR, mul_one, reversedDual_det,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hDcap_det_nz : D'_cap.det ≠ 0 := by
    intro h
    rw [h, abs_zero, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      abs_inv, eq_comm, inv_eq_zero, abs_eq_zero] at hDcap_abs_det
    exact hAcap_det hDcap_abs_det
  obtain ⟨hcomp_eq, hcomp_norm⟩ := perturbation_compose F_round E_fp hFround hEfp
  have hZ'_comp : Z' = (1 + (F_round + E_fp + F_round * E_fp)) * (s • D'_cap) := by
    rw [hZ', hDhat, ← Matrix.mul_smul, ← Matrix.mul_assoc, hcomp_eq]
  have hy_nz : y ≠ 0 := by
    apply revVec_ne_zero
    intro hUz
    have hact0 : action (castBasis U) (intCoords z) = 0 := by
      rw [action_castBasis_intCoords, hUz, intCoords_zero]
    have hz0 : intCoords z = 0 :=
      action_injective_of_det_ne_zero (castBasis U) hUdet_nz (hact0.trans (map_zero _).symm)
    exact hz (intCoords_injective (hz0.trans intCoords_zero.symm))
  obtain ⟨_, hwA_mem, hwA_norm, hwA_nz⟩ := embed_suffix_dual_vector A htri hpos s₀ hs₀.le y
  obtain ⟨hwB_mem, hwB_norm, hdet_BA⟩ :=
    orthogonal_dualLattice_lift B Q A U_lll hQ hUlll hfac hwA_mem
  obtain ⟨_, hprimal⟩ := primal_transfer_of_relative_error hk D'_cap Z'
    (F_round + E_fp + F_round * E_fp) hs hγ hDcap_det_nz hZ'_comp hcomp_norm hη_tot
    (intCoords z) hshort
  have hsound := dualCap_norm_soundness hd_pos hd_le A_suf hAsuf_det (intCoords y)
  have hdet_suf : rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) = dualSuffixScale (fun i => A i i) s₀ := by
    have hdp : 0 < suffixProd (fun i => A i i) s₀ := suffixProd_pos _ hpos s₀
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      suffixBlock_det A htri s₀ hs₀.le, abs_inv, abs_of_pos hdp,
      dualSuffixScale_eq_inv _ hpos s₀, suffixScale, rootDet_inv hdp.le]
  have hdet_full : rootDet |(A⁻¹)ᵀ.det| t = dualSuffixScale (fun i => A i i) 0 := by
    have hdp : 0 < suffixProd (fun i => A i i) 0 := suffixProd_pos _ hpos 0
    have hAdet : A.det = suffixProd (fun i => A i i) 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, suffixProd_eq_fin_prod (fun i => A i i) (Nat.zero_le t)]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [suffixIdx])
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hAdet, abs_inv, abs_of_pos hdp, dualSuffixScale_eq_inv _ hpos 0, suffixScale,
      Nat.sub_zero, rootDet_inv hdp.le]
  have hη_tot_nn : 0 ≤ η_tot := (norm_nonneg _).trans hcomp_norm
  have hprod_nn : 0 ≤ ∏ i, (d i)⁻¹ := Finset.prod_nonneg fun i _ => (inv_pos.mpr (hd_pos i)).le
  refine ⟨hy_nz, hwB_mem, ?_, ?_⟩
  · intro hwB0
    have hwA0 : action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y)) = 0 := by
      apply norm_eq_zero.mp
      rw [← hwB_norm]
      change ‖w_B‖ = 0
      rw [hwB0, norm_zero]
    exact hwA_nz hy_nz hwA0
  · rw [hwB_norm, hwA_norm, hdet_BA]
    calc ‖action (A_suf⁻¹)ᵀ (intCoords y)‖
        ≤ ‖action (A_cap⁻¹)ᵀ (intCoords y)‖ := hsound
      _ = ‖action D'_cap (intCoords z)‖ := modeB_lift_norm_eq A_cap U z
      _ ≤ ((1 + η_tot) / (1 - η_tot)) * γ * rootDet |D'_cap.det| (t - s₀) := hprimal
      _ = ((1 + η_tot) / (1 - η_tot)) * γ * rootDet |(A_cap⁻¹)ᵀ.det| (t - s₀) := by rw [hDcap_abs_det]
      _ = ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
            rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) := by rw [dualCap_rootDet_eq hd_pos A_suf]; ring
      _ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
            rootDet |(A⁻¹)ᵀ.det| t := by
          rw [hdet_suf, hdet_full]
          exact mul_le_mul_of_nonneg_left hcovol (by
            have h1 : 0 ≤ rootDet (∏ i, (d i)⁻¹) (t - s₀) := rootDet_nonneg _ _ hprod_nn
            positivity)

end

end Compressor.Dual
