module

public import Compressor.Dual.MathModeB

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mode B Dual-HKZ Block-Unimodular Lift (`Compressor.Adapters.BlockLiftMath`)

Pure-Mathlib algebraic and geometric foundations for lifting a full unimodularly reduced basis
`Z'_red = Z' * V` (`V ∈ GL_k(ℤ)`) returned by running Primal-HKZ (or any black-box basis reducer)
on Mode B's compressed upper-triangular basis `Z' = (1 + F) * (s • D')`, where
`D' = reversedDual A * castBasis U` (`U ∈ SL_k(ℤ)` unit upper-triangular):

1. **Integer Unimodular Algebra (`revMatInt`, `dualBlockWdual`, `dualBlockWrow`):**
   - `dualBlockWdual U V := revMatInt k * U * V` (column `j` is `revVec (U *ᵥ V[:, j])`),
   - `dualBlockWrow U V := revMatInt k * V⁻¹ * U⁻¹ * revMatInt k = dualBlockWrowOfVinv U V⁻¹`,
   - Uniqueness of upper-triangular back-substitution `Z' * V = Z'_red` (`backsub_unique_matrix`),
   - Division-free forward-substitution recurrence `X * U = V_inv` (`unitUpper_right_inv_recurrence`).
2. **Row-Basis & Sub-Block `[a, a+k)` Lattice Preservation (`blockEmbed`, `realRowLattice`):**
   - Exact row-lattice preservation `realRowLattice (B') = realRowLattice B`,
   - Exact determinant (`|det B'| = |det B|`) and rectangular Gram determinant preservation,
   - Exact dual basis identity `((B'_rowᵀ)⁻¹)ᵀ * revMat k = Q * revMat k * (D' * castBasis V)`
     (and non-reversed row-order corollary `((B''_rowᵀ)⁻¹)ᵀ = Q * revMat k * (D' * castBasis V)`).
3. **Full Dual Gram–Schmidt Profile, Projected Dual Covolume & Dual-HKZ Transfer:**
   - Variational QR projection sandwich (`qr_perturbation_projected_norm_bounds`),
   - Per-index dual & primal GS norm transfer, projected dual covolume transfer for every subset,
     full Dual-HKZ shortest projected vector transfer, and projected dual HSVP transfer
     (`dualBlockLift_full_gs_profile_transfer`, `modeB_blockLift_composed_profile_transfer`).
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Adapters

open Compressor.Dual

@[expose] public section

-- =====================================================================
-- 1. Integer Unimodular Matrices & Reversal Permutation (`revMatInt`)
-- =====================================================================

/-- An integer matrix is unimodular iff `|det M| = 1`. -/
abbrev IsUnimodular {k : ℕ} (M : IntMat k) : Prop := |M.det| = 1

theorem isUnimodular_isUnit_det {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) : IsUnit M.det := by
  have h1 : M.det = 1 ∨ M.det = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hM
  rcases h1 with h | h <;> rw [h]
  · exact isUnit_one
  · exact isUnit_one.neg

theorem isUnimodular_one (k : ℕ) : IsUnimodular (1 : IntMat k) := by
  unfold IsUnimodular; rw [Matrix.det_one, abs_one]

theorem isUnimodular_mul {k : ℕ} {A B : IntMat k}
    (hA : IsUnimodular A) (hB : IsUnimodular B) : IsUnimodular (A * B) := by
  unfold IsUnimodular at hA hB ⊢; rw [Matrix.det_mul, abs_mul, hA, hB, mul_one]

theorem isUnimodular_transpose {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) :
    IsUnimodular Mᵀ := by
  unfold IsUnimodular at hM ⊢; rw [Matrix.det_transpose]; exact hM

theorem isUnimodular_inv {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) :
    IsUnimodular M⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnimodular_isUnit_det hM)
  have hdet := congrArg (fun X : IntMat k => |X.det|) hmul
  rw [Matrix.det_mul, Matrix.det_one, abs_mul, abs_one, hM, one_mul] at hdet
  exact hdet

theorem castBasis_transpose {k : ℕ} (M : IntMat k) :
    castBasis Mᵀ = (castBasis M)ᵀ := by
  ext i j; rfl

theorem castBasis_det_abs_one {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) :
    |(castBasis M).det| = 1 := by
  rw [castBasis_det]; exact_mod_cast hM

theorem castBasis_det_ne_zero {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) :
    (castBasis M).det ≠ 0 := by
  intro h
  have h1 := castBasis_det_abs_one hM
  rw [h, abs_zero] at h1
  norm_num at h1

theorem castBasis_inv_of_unimodular {k : ℕ} {M : IntMat k} (hM : IsUnimodular M) :
    castBasis M⁻¹ = (castBasis M)⁻¹ := by
  have hunitR : IsUnit (castBasis M).det := isUnit_iff_ne_zero.mpr (castBasis_det_ne_zero hM)
  have hmul : castBasis M * castBasis M⁻¹ = 1 := by
    rw [← castBasis_mul, Matrix.mul_nonsing_inv M (isUnimodular_isUnit_det hM), castBasis_one]
  calc castBasis M⁻¹
      = 1 * castBasis M⁻¹ := (Matrix.one_mul _).symm
    _ = ((castBasis M)⁻¹ * castBasis M) * castBasis M⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunitR]
    _ = (castBasis M)⁻¹ * (castBasis M * castBasis M⁻¹) := Matrix.mul_assoc _ _ _
    _ = (castBasis M)⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Integer order-reversing permutation matrix `P_{ij} = 1` iff `i = Fin.rev j`. -/
def revMatInt (k : ℕ) : IntMat k :=
  Matrix.of fun i j => if i = Fin.rev j then 1 else 0

theorem revMatInt_apply {k : ℕ} (i j : Fin k) :
    revMatInt k i j = if i = Fin.rev j then 1 else 0 := rfl

theorem castBasis_revMatInt (k : ℕ) : castBasis (revMatInt k) = revMat k := by
  ext i j
  simp only [castBasis, Matrix.map_apply, revMatInt_apply, revMat_apply]
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero]

theorem revMatInt_transpose (k : ℕ) : (revMatInt k)ᵀ = revMatInt k := by
  ext i j
  simp only [Matrix.transpose_apply, revMatInt_apply]
  have hiff : j = Fin.rev i ↔ i = Fin.rev j := by
    constructor <;> (intro h; subst h; exact (Fin.rev_rev _).symm)
  simp only [hiff]

theorem revMatInt_mul_self (k : ℕ) : revMatInt k * revMatInt k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMatInt_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · have hiff : Fin.rev i = Fin.rev j ↔ i = j := Fin.rev_inj
    simp only [Fin.rev_rev, ↓reduceIte, one_mul, hiff]
  · intro l _ hl
    have hne : i ≠ Fin.rev l := by intro h; apply hl; rw [h, Fin.rev_rev]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem revMatInt_unimodular (k : ℕ) : IsUnimodular (revMatInt k) := by
  have h := congrArg (fun X : IntMat k => |X.det|) (revMatInt_mul_self k)
  rw [Matrix.det_mul, Matrix.det_one, abs_mul, abs_one] at h
  have hnn : (0 : ℤ) ≤ |(revMatInt k).det| := abs_nonneg _
  nlinarith

theorem revMatInt_inv (k : ℕ) : (revMatInt k)⁻¹ = revMatInt k := by
  have hunit : IsUnit (revMatInt k).det := isUnimodular_isUnit_det (revMatInt_unimodular k)
  calc (revMatInt k)⁻¹
      = (revMatInt k)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (revMatInt k)⁻¹ * (revMatInt k * revMatInt k) := by rw [revMatInt_mul_self]
    _ = ((revMatInt k)⁻¹ * revMatInt k) * revMatInt k := (Matrix.mul_assoc _ _ _).symm
    _ = revMatInt k := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

theorem revMatInt_mulVec {k : ℕ} (x : IntVec k) : revMatInt k *ᵥ x = revVec x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, revMatInt_apply, revVec]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp only [Fin.rev_rev, ↓reduceIte, one_mul]
  · intro j _ hj
    have hne : i ≠ Fin.rev j := by intro h; apply hj; rw [h, Fin.rev_rev]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem revMatInt_conj_apply {k : ℕ} (M : IntMat k) (i j : Fin k) :
    (revMatInt k * M * revMatInt k) i j = M (Fin.rev i) (Fin.rev j) := by
  simp only [Matrix.mul_apply, revMatInt_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · simp only [Fin.rev_rev, ↓reduceIte, one_mul]
    · intro l _ hl
      have hne : i ≠ Fin.rev l := by intro h; apply hl; rw [h, Fin.rev_rev]
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- =====================================================================
-- 2. Mode B Block-Lift Algebra (`W_dual`, `W_row`, Backsub & Forward-Sub)
-- =====================================================================

/-- Mode B dual-lattice column transform `W_dual = P * U * V ∈ GL_k(ℤ)`:
column `j` of `W_dual` is `revVec (U *ᵥ V[:, j])`, mapping the compressed basis columns
`Z'_red[:, j] = (Z' * V)[:, j]` directly to reversed-dual coordinates. -/
def dualBlockWdual {k : ℕ} (U V : IntMat k) : IntMat k :=
  revMatInt k * U * V

/-- Mode B Dual-HKZ row-basis left transform `W_row = P * V⁻¹ * U⁻¹ * P ∈ GL_k(ℤ)`:
applying `B'_row = W_row * B_row` transforms the reversed dual basis `((B'_rowᵀ)⁻¹)ᵀ * P`
to `Q * P * (D' * V)`, preserving Dual-HKZ ordering (`‖(b'_{k-1})^*‖` maximized). -/
noncomputable def dualBlockWrow {k : ℕ} (U V : IntMat k) : IntMat k :=
  revMatInt k * V⁻¹ * U⁻¹ * revMatInt k

/-- Direct `from_Vinv` row-basis left transform `W_row = P * V_inv * U⁻¹ * P` when the
inner Primal-HKZ solver tracks `V_inv = V⁻¹` directly. -/
noncomputable def dualBlockWrowOfVinv {k : ℕ} (U V_inv : IntMat k) : IntMat k :=
  revMatInt k * V_inv * U⁻¹ * revMatInt k

theorem dualBlockWrow_eq_ofVinv {k : ℕ} (U V : IntMat k) :
    dualBlockWrow U V = dualBlockWrowOfVinv U V⁻¹ := rfl

theorem dualBlockWdual_unimodular {k : ℕ} {U V : IntMat k}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (dualBlockWdual U V) :=
  isUnimodular_mul (isUnimodular_mul (revMatInt_unimodular k) hU) hV

theorem dualBlockWrowOfVinv_unimodular {k : ℕ} {U V_inv : IntMat k}
    (hU : IsUnimodular U) (hVinv : IsUnimodular V_inv) :
    IsUnimodular (dualBlockWrowOfVinv U V_inv) :=
  isUnimodular_mul (isUnimodular_mul (isUnimodular_mul (revMatInt_unimodular k) hVinv)
    (isUnimodular_inv hU)) (revMatInt_unimodular k)

theorem dualBlockWrow_unimodular {k : ℕ} {U V : IntMat k}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (dualBlockWrow U V) :=
  dualBlockWrowOfVinv_unimodular hU (isUnimodular_inv hV)

theorem dualBlockWrow_mul_Wdual {k : ℕ} {U V : IntMat k}
    (hU : IsUnimodular U) (hV : IsUnimodular V) :
    dualBlockWrow U V * dualBlockWdual U V = revMatInt k := by
  have hUinv : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnimodular_isUnit_det hU)
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnimodular_isUnit_det hV)
  unfold dualBlockWrow dualBlockWdual
  calc (revMatInt k * V⁻¹ * U⁻¹ * revMatInt k) * (revMatInt k * U * V)
      = revMatInt k * V⁻¹ * U⁻¹ * (revMatInt k * revMatInt k) * U * V := by
          simp only [Matrix.mul_assoc]
    _ = revMatInt k * V⁻¹ * (U⁻¹ * U) * V := by
          rw [revMatInt_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = revMatInt k * (V⁻¹ * V) := by
          rw [hUinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = revMatInt k := by rw [hVinv, Matrix.mul_one]

theorem dualBlockWrow_inv {k : ℕ} {U V : IntMat k}
    (hU : IsUnimodular U) (hV : IsUnimodular V) :
    (dualBlockWrow U V)⁻¹ = dualBlockWdual U V * revMatInt k := by
  have hunit : IsUnit (dualBlockWrow U V).det :=
    isUnimodular_isUnit_det (dualBlockWrow_unimodular hU hV)
  have hmul : dualBlockWrow U V * (dualBlockWdual U V * revMatInt k) = 1 := by
    rw [← Matrix.mul_assoc, dualBlockWrow_mul_Wdual hU hV, revMatInt_mul_self]
  calc (dualBlockWrow U V)⁻¹
      = (dualBlockWrow U V)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (dualBlockWrow U V)⁻¹ * (dualBlockWrow U V * (dualBlockWdual U V * revMatInt k)) := by
          rw [hmul]
    _ = ((dualBlockWrow U V)⁻¹ * dualBlockWrow U V) * (dualBlockWdual U V * revMatInt k) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = dualBlockWdual U V * revMatInt k := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Column `j` of `dualBlockWdual U V` is identically `revVec (U *ᵥ V[:, j])`, matching
`dualLiftModeBCode` applied column-by-column. -/
theorem dualBlockWdual_col_eq {k : ℕ} (U V : IntMat k) (j : Fin k) :
    (fun i => dualBlockWdual U V i j) = revVec (U *ᵥ fun i => V i j) := by
  funext i
  have hcol : (fun r => (revMatInt k * (U * V)) r j) = revMatInt k *ᵥ (U *ᵥ fun r => V r j) := by
    funext r
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have heq := congrFun hcol i
  rw [revMatInt_mulVec] at heq
  simpa only [dualBlockWdual, Matrix.mul_assoc] using heq

/-- **Column-by-Column Back-Substitution Uniqueness (`Z' * V = Z'_red`):**
If `Z' : IntMat k` is upper-triangular with strictly positive diagonal and `Z' * V = Z'_red`,
then any integer matrix `V'` whose columns solve `Z' *ᵥ V'[:, j] = Z'_red[:, j]` equals `V`. -/
theorem backsub_unique_matrix {k : ℕ} (Z' V V' Z'_red : IntMat k)
    (hZtri : Z'.IsUpperTriangular) (hZpos : ∀ i : Fin k, 0 < Z' i i)
    (hZV : Z' * V = Z'_red)
    (hcol : ∀ j : Fin k, Z' *ᵥ (fun i => V' i j) = fun i => Z'_red i j) :
    V' = V := by
  have hZdet : (castBasis Z').det ≠ 0 := by
    have htriR : (castBasis Z').IsUpperTriangular := fun i j hij => by
      simp only [castBasis, Matrix.map_apply, hZtri hij, Int.cast_zero]
    exact htriR.det_ne_zero_iff.mpr fun i => by
      simp only [castBasis, Matrix.diag_apply, Matrix.map_apply]
      exact_mod_cast (hZpos i).ne'
  have hmul_eq : Z' * V' = Z' * V := by
    rw [hZV]
    ext i j
    have hj := congrFun (hcol j) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj
  have hcast : castBasis Z' * castBasis V' = castBasis Z' * castBasis V := by
    rw [← castBasis_mul, ← castBasis_mul, hmul_eq]
  have hunit : IsUnit (castBasis Z').det := isUnit_iff_ne_zero.mpr hZdet
  have hVcast : castBasis V' = castBasis V := by
    calc castBasis V'
        = ((castBasis Z')⁻¹ * castBasis Z') * castBasis V' := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      _ = (castBasis Z')⁻¹ * (castBasis Z' * castBasis V') := Matrix.mul_assoc _ _ _
      _ = (castBasis Z')⁻¹ * (castBasis Z' * castBasis V) := by rw [hcast]
      _ = ((castBasis Z')⁻¹ * castBasis Z') * castBasis V := (Matrix.mul_assoc _ _ _).symm
      _ = castBasis V := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  ext i j
  have hij := congrArg (fun M : Square k => M i j) hVcast
  simp only [castBasis, Matrix.map_apply] at hij
  exact_mod_cast hij

/-- **Division-Free Forward-Substitution Characterization of `W_row = P * V_inv * U⁻¹ * P`:**
For any unit upper-triangular `U : IntMat k`, if `X : IntMat k` satisfies the row-independent
forward recurrence `X r j = V_inv r j - ∑_{i < j} X r i * U i j`, then `X * U = V_inv`,
`X = V_inv * U⁻¹`, and `revMatInt k * X * revMatInt k = dualBlockWrowOfVinv U V_inv`. -/
theorem unitUpper_right_inv_recurrence {k : ℕ} (U V_inv X : IntMat k)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i : Fin k, U i i = 1)
    (hrec : ∀ r j : Fin k,
      X r j = V_inv r j - ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), X r i * U i j) :
    X * U = V_inv ∧
    X = V_inv * U⁻¹ ∧
    revMatInt k * X * revMatInt k = dualBlockWrowOfVinv U V_inv := by
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUtri]
    simp only [hUdiag, Finset.prod_const_one]
  have hUunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
  have hXU : X * U = V_inv := by
    ext r j
    simp only [Matrix.mul_apply]
    have hsplit : ∑ i : Fin k, X r i * U i j =
        X r j * U j j + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), X r i * U i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
      · simp only [not_lt.mpr hgt.le, ↓reduceIte, hUtri hgt, mul_zero]
    rw [hsplit, hUdiag j, mul_one, hrec r j]
    ring
  have hXeq : X = V_inv * U⁻¹ := by
    calc X = X * 1 := (Matrix.mul_one X).symm
      _ = X * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hUunit]
      _ = (X * U) * U⁻¹ := (Matrix.mul_assoc X U U⁻¹).symm
      _ = V_inv * U⁻¹ := by rw [hXU]
  refine ⟨hXU, hXeq, ?_⟩
  rw [hXeq]; unfold dualBlockWrowOfVinv; simp only [Matrix.mul_assoc]

-- =====================================================================
-- 3. Row-Basis Lattice, Sub-Block `[a, a+k)` Embedding & Dual Basis Identity
-- =====================================================================

/-- Embed a block index `r : Fin k` into `Fin n` as `a + r` (given `a + k ≤ n`). -/
def blockIdx {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) (r : Fin k) : Fin n :=
  ⟨a + r.val, by omega⟩

/-- Block-diagonal unimodular embedding `diag(I_a, W, I_{n-a-k})` of `W : IntMat k`
into `IntMat n` on rows/columns `[a, a+k)`. -/
def blockEmbed {n k : ℕ} (a : ℕ) (_hak : a + k ≤ n) (W : IntMat k) : IntMat n :=
  Matrix.of fun i j =>
    if hi : a ≤ i.val ∧ i.val < a + k then
      if hj : a ≤ j.val ∧ j.val < a + k then
        W ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩
      else 0
    else if i = j then 1 else 0

theorem blockEmbed_apply {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) (W : IntMat k) (i j : Fin n) :
    blockEmbed a hak W i j =
      if hi : a ≤ i.val ∧ i.val < a + k then
        if hj : a ≤ j.val ∧ j.val < a + k then
          W ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩
        else 0
      else if i = j then 1 else 0 := rfl

theorem blockEmbed_one {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) :
    blockEmbed a hak (1 : IntMat k) = 1 := by
  ext i j
  rw [blockEmbed_apply]
  by_cases hi : a ≤ i.val ∧ i.val < a + k
  · rw [dite_eq_left hi]
    by_cases hj : a ≤ j.val ∧ j.val < a + k
    · rw [dite_eq_left hj, Matrix.one_apply, Matrix.one_apply]
      have hiff : (⟨i.val - a, by omega⟩ : Fin k) = ⟨j.val - a, by omega⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by have : i.val - a = j.val - a := congrArg Fin.val h; omega)
        · intro h; subst h; rfl
      simp only [hiff]
    · rw [dite_eq_right hj, Matrix.one_apply]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
  · rw [dite_eq_right hi, Matrix.one_apply]

theorem blockEmbed_mul {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) (W₁ W₂ : IntMat k) :
    blockEmbed a hak W₁ * blockEmbed a hak W₂ = blockEmbed a hak (W₁ * W₂) := by
  ext i j
  simp only [Matrix.mul_apply, blockEmbed_apply]
  by_cases hi : a ≤ i.val ∧ i.val < a + k
  · rw [dite_eq_left hi]
    by_cases hj : a ≤ j.val ∧ j.val < a + k
    · rw [dite_eq_left hj]
      have hfilt : ∑ l : Fin n,
            (if hi' : a ≤ i.val ∧ i.val < a + k then
              if hl : a ≤ l.val ∧ l.val < a + k then W₁ ⟨i.val - a, by omega⟩ ⟨l.val - a, by omega⟩ else 0
            else if i = l then 1 else 0) *
            (if hl : a ≤ l.val ∧ l.val < a + k then
              if hj' : a ≤ j.val ∧ j.val < a + k then W₂ ⟨l.val - a, by omega⟩ ⟨j.val - a, by omega⟩ else 0
            else if l = j then 1 else 0) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin n => a ≤ l.val ∧ l.val < a + k),
            (if hl : a ≤ l.val ∧ l.val < a + k then
              W₁ ⟨i.val - a, by omega⟩ ⟨l.val - a, by omega⟩ *
              W₂ ⟨l.val - a, by omega⟩ ⟨j.val - a, by omega⟩
            else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dite_eq_left hi]
        by_cases hl : a ≤ l.val ∧ l.val < a + k
        · rw [dite_eq_left hl, dite_eq_left hl, dite_eq_left hj, ite_eq_left hl, dite_eq_left hl]
        · rw [dite_eq_right hl, zero_mul, ite_eq_right hl]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun r _ => blockIdx a hak r) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [blockIdx]; omega⟩
      · intro r₁ _ r₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp only [blockIdx] at this; omega)
      · intro l hl
        have hlv := (Finset.mem_filter.mp hl).2
        refine ⟨⟨l.val - a, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change a + (l.val - a) = l.val; omega
      · intro r _
        have hcond : a ≤ (blockIdx a hak r).val ∧ (blockIdx a hak r).val < a + k := by
          dsimp only [blockIdx]; omega
        rw [dite_eq_left hcond]
        have hr : (⟨(blockIdx a hak r).val - a, by dsimp only [blockIdx]; omega⟩ : Fin k) = r :=
          Fin.ext (by change a + r.val - a = r.val; omega)
        simp only [hr]
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [dite_eq_left hi]
      by_cases hl : a ≤ l.val ∧ l.val < a + k
      · rw [dite_eq_left hl, dite_eq_left hl, dite_eq_right hj, mul_zero]
      · rw [dite_eq_right hl, zero_mul]
  · rw [dite_eq_right hi, Finset.sum_eq_single i]
    · rw [dite_eq_right hi, dite_eq_right hi, ite_eq_left rfl, one_mul]
    · intro l _ hli
      rw [dite_eq_right hi, ite_eq_right (Ne.symm hli), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem blockEmbed_unimodular {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) {W : IntMat k}
    (hW : IsUnimodular W) : IsUnimodular (blockEmbed a hak W) := by
  have hmul : blockEmbed a hak W * blockEmbed a hak W⁻¹ = 1 := by
    rw [blockEmbed_mul, Matrix.mul_nonsing_inv W (isUnimodular_isUnit_det hW), blockEmbed_one]
  have hdet := congrArg (fun X : IntMat n => |X.det|) hmul
  rw [Matrix.det_mul, Matrix.det_one, abs_mul, abs_one] at hdet
  have h1 : (0 : ℤ) ≤ |(blockEmbed a hak W).det| := abs_nonneg _
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · omega

/-- Integer row lattice `L_row(B) = ℤ^n B` generated by the rows of `B : Matrix (Fin n) (Fin d) ℝ`. -/
def realRowLattice {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) : Submodule ℤ (Space d) :=
  Submodule.span ℤ (Set.range fun i : Fin n => WithLp.toLp 2 (B i))

theorem realRowLattice_eq_realColumnLattice_transpose {n : ℕ} (B : Square n) :
    realRowLattice B = realColumnLattice Bᵀ := by
  rfl

/-- Exact entrywise formula for applying `castBasis (blockEmbed a hak W)` on the left of
any `n × d` row-basis `B`: rows outside `[a, a+k)` are untouched, and row `a + r` becomes
`∑ j : Fin k, W r j * B (a + j) c` (matching `dualBlockApplyWrowCode` bit-for-bit!). -/
theorem blockEmbed_mul_rowBasis_apply {n d k : ℕ} (a : ℕ) (hak : a + k ≤ n)
    (W : IntMat k) (B : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (c : Fin d) :
    (castBasis (blockEmbed a hak W) * B) i c =
      if hi : a ≤ i.val ∧ i.val < a + k then
        ∑ j : Fin k, (W ⟨i.val - a, by omega⟩ j : ℝ) * B (blockIdx a hak j) c
      else B i c := by
  simp only [Matrix.mul_apply, castBasis, Matrix.map_apply, blockEmbed_apply]
  by_cases hi : a ≤ i.val ∧ i.val < a + k
  · rw [dite_eq_left hi]
    have hfilt : ∑ l : Fin n,
          ((if hi' : a ≤ i.val ∧ i.val < a + k then
            if hl : a ≤ l.val ∧ l.val < a + k then W ⟨i.val - a, by omega⟩ ⟨l.val - a, by omega⟩ else 0
          else if i = l then 1 else 0 : ℤ) : ℝ) * B l c =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => a ≤ l.val ∧ l.val < a + k),
          (if hl : a ≤ l.val ∧ l.val < a + k then
            (W ⟨i.val - a, by omega⟩ ⟨l.val - a, by omega⟩ : ℝ) * B l c
          else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [dite_eq_left hi]
      by_cases hl : a ≤ l.val ∧ l.val < a + k
      · rw [dite_eq_left hl, ite_eq_left hl, dite_eq_left hl]
      · rw [dite_eq_right hl, Int.cast_zero, zero_mul, ite_eq_right hl]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun j _ => blockIdx a hak j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [blockIdx]; omega⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp only [blockIdx] at this; omega)
    · intro l hl
      have hlv := (Finset.mem_filter.mp hl).2
      refine ⟨⟨l.val - a, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change a + (l.val - a) = l.val; omega
    · intro j _
      have hcond : a ≤ (blockIdx a hak j).val ∧ (blockIdx a hak j).val < a + k := by
        dsimp only [blockIdx]; omega
      rw [dite_eq_left hcond]
      have hj : (⟨(blockIdx a hak j).val - a, by dsimp only [blockIdx]; omega⟩ : Fin k) = j :=
        Fin.ext (by change a + j.val - a = j.val; omega)
      simp only [hj]
  · rw [dite_eq_right hi, Finset.sum_eq_single i]
    · rw [dite_eq_right hi, ite_eq_left rfl, Int.cast_one, one_mul]
    · intro l _ hli
      rw [dite_eq_right hi, ite_eq_right (Ne.symm hli), Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Left-multiplication of ANY `n × d` row-basis `B` by any unimodular `M : IntMat n`
preserves `realRowLattice B` and the Gram determinant `det(B * Bᵀ)`. -/
theorem rowLattice_unimodular_left_eq {n d : ℕ} {M : IntMat n} (hM : IsUnimodular M)
    (B : Matrix (Fin n) (Fin d) ℝ) :
    realRowLattice (castBasis M * B) = realRowLattice B ∧
    ((castBasis M * B) * (castBasis M * B)ᵀ).det = (B * Bᵀ).det := by
  have hle : ∀ (X : IntMat n) (Y : Matrix (Fin n) (Fin d) ℝ),
      realRowLattice (castBasis X * Y) ≤ realRowLattice Y := fun X Y => by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hrow : WithLp.toLp 2 ((castBasis X * Y) i) =
        ∑ j : Fin n, (X i j) • WithLp.toLp 2 (Y j) := by
      ext c
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Matrix.mul_apply, castBasis, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (X i j : ℝ) * Y j c = ((X i j) • Y j) c
      rw [Pi.smul_apply, zsmul_eq_mul]
    dsimp only
    rw [hrow]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hback : castBasis M⁻¹ * (castBasis M * B) = B := by
    rw [← Matrix.mul_assoc, ← castBasis_mul,
      Matrix.nonsing_inv_mul M (isUnimodular_isUnit_det hM), castBasis_one, Matrix.one_mul]
  refine ⟨le_antisymm (hle M B) (by simpa only [hback] using hle M⁻¹ (castBasis M * B)), ?_⟩
  have hMdet_sq : (castBasis M).det ^ 2 = 1 := by
    rw [← sq_abs, castBasis_det_abs_one hM, one_pow]
  calc ((castBasis M * B) * (castBasis M * B)ᵀ).det
      = (castBasis M * (B * Bᵀ) * (castBasis M)ᵀ).det := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (castBasis M).det * (B * Bᵀ).det * (castBasis M)ᵀ.det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = (castBasis M).det ^ 2 * (B * Bᵀ).det := by
          rw [Matrix.det_transpose]; ring
    _ = (B * Bᵀ).det := by rw [hMdet_sq, one_mul]

/-- Exact lattice & covolume preservation for applying any unimodular `W : IntMat k`
to sub-block `[a, a+k)` of an `n × d` row-basis `B`. -/
theorem rowLattice_blockEmbed_eq {n d k : ℕ} (a : ℕ) (hak : a + k ≤ n) {W : IntMat k}
    (hW : IsUnimodular W) (B : Matrix (Fin n) (Fin d) ℝ) :
    realRowLattice (castBasis (blockEmbed a hak W) * B) = realRowLattice B ∧
    ((castBasis (blockEmbed a hak W) * B) * (castBasis (blockEmbed a hak W) * B)ᵀ).det =
      (B * Bᵀ).det :=
  rowLattice_unimodular_left_eq (blockEmbed_unimodular a hak hW) B

theorem det_blockEmbed_mul_abs {n k : ℕ} (a : ℕ) (hak : a + k ≤ n) {W : IntMat k}
    (hW : IsUnimodular W) (B : Square n) :
    |(castBasis (blockEmbed a hak W) * B).det| = |B.det| := by
  rw [Matrix.det_mul, abs_mul, castBasis_det_abs_one (blockEmbed_unimodular a hak hW), one_mul]

/-- **Fundamental Mode B Block-Lift Dual Identity (Dual-HKZ Row Order):**
Given a `k × k` row-basis `B_row` whose column-basis `B_col = B_rowᵀ` satisfies `B_col = Q * A`
(`Qᵀ * Q = 1`, `A.det ≠ 0`), Mode B unimodular `U` (`|U.det| = 1`), and Primal-HKZ unimodular
`V` (`|V.det| = 1`), setting `B'_row = castBasis (dualBlockWrow U V) * B_row` (`B'_col = B'_rowᵀ`):
1. `realRowLattice B'_row = realRowLattice B_row` and `|B'_row.det| = |B_row.det|`,
2. `dualLattice (realColumnLattice B'_col) = dualLattice (realColumnLattice B_col)`,
3. The **reversed dual** of `B'_col` equals `Q * P * (D' * V)` identically:
   `((B'_col)⁻¹)ᵀ * revMat k = Q * revMat k * ((reversedDual A * castBasis U) * castBasis V)`,
   and equivalently `((B'_col)⁻¹)ᵀ * revMat k = Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V)`! -/
theorem dualBlockLift_reversedDual_eq {k : ℕ} (B_row Q A : Square k) (U V : IntMat k)
    (hQ : Qᵀ * Q = 1) (hA : A.det ≠ 0) (hfac : B_rowᵀ = Q * A)
    (hU : IsUnimodular U) (hV : IsUnimodular V) :
    let W_row := dualBlockWrow U V
    let B'_row := castBasis W_row * B_row
    let B'_col := B'_rowᵀ
    let D' := reversedDual A * castBasis U
    realRowLattice B'_row = realRowLattice B_row ∧
    |B'_row.det| = |B_row.det| ∧
    dualLattice (realColumnLattice B'_col) = dualLattice (realColumnLattice B_rowᵀ) ∧
    ((B'_col)⁻¹)ᵀ * revMat k = Q * revMat k * (D' * castBasis V) ∧
    ((B'_col)⁻¹)ᵀ * revMat k = Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V) := by
  intro W_row B'_row B'_col D'
  have hW : IsUnimodular W_row := dualBlockWrow_unimodular hU hV
  have hlat := (rowLattice_unimodular_left_eq hW B_row).1
  have hdet_row : |B'_row.det| = |B_row.det| := by
    dsimp only [B'_row]
    rw [Matrix.det_mul, abs_mul, castBasis_det_abs_one hW, one_mul]
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    norm_num at h1
  have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hB'col_eq : B'_col = Q * A * (castBasis W_row)ᵀ := by
    dsimp only [B'_col, B'_row]
    rw [Matrix.transpose_mul, hfac]
  have hB'col_det : B'_col.det ≠ 0 := by
    rw [hB'col_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hQdet hA) (castBasis_det_ne_zero hW)
  have hunitB't : IsUnit B'_colᵀ.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hB'col_det)
  have hB'invT : ((B'_col)⁻¹)ᵀ = Q * (A⁻¹)ᵀ * castBasis W_row⁻¹ := by
    have hmul : B'_colᵀ * (Q * (A⁻¹)ᵀ * castBasis W_row⁻¹) = 1 := by
      have hWmul : castBasis W_row * castBasis W_row⁻¹ = 1 := by
        rw [← castBasis_mul, Matrix.mul_nonsing_inv W_row (isUnimodular_isUnit_det hW), castBasis_one]
      calc B'_colᵀ * (Q * (A⁻¹)ᵀ * castBasis W_row⁻¹)
          = (castBasis W_row * Aᵀ * Qᵀ) * (Q * (A⁻¹)ᵀ * castBasis W_row⁻¹) := by
              rw [hB'col_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
        _ = castBasis W_row * Aᵀ * (Qᵀ * Q) * (A⁻¹)ᵀ * castBasis W_row⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = castBasis W_row * (Aᵀ * (A⁻¹)ᵀ) * castBasis W_row⁻¹ := by
              rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = castBasis W_row * castBasis W_row⁻¹ := by
              rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hunitA, Matrix.transpose_one, Matrix.mul_one]
        _ = 1 := hWmul
    rw [Matrix.transpose_nonsing_inv]
    calc B'_colᵀ⁻¹ = B'_colᵀ⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = B'_colᵀ⁻¹ * (B'_colᵀ * (Q * (A⁻¹)ᵀ * castBasis W_row⁻¹)) := by rw [hmul]
      _ = (B'_colᵀ⁻¹ * B'_colᵀ) * (Q * (A⁻¹)ᵀ * castBasis W_row⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = Q * (A⁻¹)ᵀ * castBasis W_row⁻¹ := by rw [Matrix.nonsing_inv_mul _ hunitB't, Matrix.one_mul]
  have hdual_eq : ((B'_col)⁻¹)ᵀ * revMat k = Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V) := by
    rw [hB'invT, dualBlockWrow_inv hU hV, castBasis_mul, castBasis_revMatInt]
    calc Q * (A⁻¹)ᵀ * (castBasis (dualBlockWdual U V) * revMat k) * revMat k
        = Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V) * (revMat k * revMat k) := by
            simp only [Matrix.mul_assoc]
      _ = Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V) := by rw [revMat_mul_self, Matrix.mul_one]
  have hrev_eq : Q * (A⁻¹)ᵀ * castBasis (dualBlockWdual U V) = Q * revMat k * (D' * castBasis V) := by
    dsimp only [D', dualBlockWdual, reversedDual]
    rw [castBasis_mul, castBasis_mul, castBasis_revMatInt]
    simp only [Matrix.mul_assoc]
    congr 1
    calc (A⁻¹)ᵀ * (revMat k * (castBasis U * castBasis V))
        = (revMat k * revMat k) * (A⁻¹)ᵀ * (revMat k * (castBasis U * castBasis V)) := by
            rw [revMat_mul_self, Matrix.one_mul]
      _ = revMat k * (revMat k * ((A⁻¹)ᵀ * (revMat k * (castBasis U * castBasis V)))) := by
            simp only [Matrix.mul_assoc]
  refine ⟨hlat, hdet_row, ?_, hdual_eq.trans hrev_eq, hdual_eq⟩
  have hcol_lat : realColumnLattice B'_col = realColumnLattice B_rowᵀ := by
    simpa only [realRowLattice_eq_realColumnLattice_transpose] using hlat
  rw [hcol_lat]

/-- Non-reversed row-order variant: `B''_row = castBasis (V⁻¹ * U⁻¹ * P) * B_row` gives
`((B''_rowᵀ)⁻¹)ᵀ = Q * revMat k * (D' * castBasis V)` directly (matching column `j` without
trailing `revMat k`). -/
theorem dualBlockLift_norev_dual_eq {k : ℕ} (B_row Q A : Square k) (U V : IntMat k)
    (hQ : Qᵀ * Q = 1) (hA : A.det ≠ 0) (hfac : B_rowᵀ = Q * A)
    (hU : IsUnimodular U) (hV : IsUnimodular V) :
    let B''_row := castBasis (V⁻¹ * U⁻¹ * revMatInt k) * B_row
    let D' := reversedDual A * castBasis U
    realRowLattice B''_row = realRowLattice B_row ∧
    |B''_row.det| = |B_row.det| ∧
    ((B''_rowᵀ)⁻¹)ᵀ = Q * revMat k * (D' * castBasis V) := by
  intro B''_row D'
  obtain ⟨hlat, hdet, _, hrev, _⟩ := dualBlockLift_reversedDual_eq B_row Q A U V hQ hA hfac hU hV
  have hB''_eq : B''_row = revMat k * (castBasis (dualBlockWrow U V) * B_row) := by
    dsimp only [B''_row, dualBlockWrow]
    rw [← castBasis_revMatInt, ← Matrix.mul_assoc, ← castBasis_mul]
    congr 2
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (revMatInt k) (revMatInt k), revMatInt_mul_self, Matrix.one_mul]
  have hrev_inv : (revMat k)⁻¹ = revMat k := by
    have hunit : IsUnit (revMat k).det := isUnit_iff_ne_zero.mpr (revMat_det_ne_zero k)
    calc (revMat k)⁻¹ = (revMat k)⁻¹ * (revMat k * revMat k) := by rw [revMat_mul_self, Matrix.mul_one]
      _ = ((revMat k)⁻¹ * revMat k) * revMat k := (Matrix.mul_assoc _ _ _).symm
      _ = revMat k := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hB'_row_det : (castBasis (dualBlockWrow U V) * B_row).det ≠ 0 := by
    intro h0
    have h1 : |B_row.det| = 0 := by rw [← hdet, h0, abs_zero]
    have hQdet : |Q.det| = 1 := by
      have h := congrArg Matrix.det hQ
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]; simpa only [pow_two, mul_one] using h
    have hBdet : |B_row.det| = |A.det| := by
      rw [← Matrix.det_transpose, hfac, Matrix.det_mul, abs_mul, hQdet, one_mul]
    rw [hBdet, abs_eq_zero] at h1
    exact hA h1
  have hB''_invT : ((B''_rowᵀ)⁻¹)ᵀ = (((castBasis (dualBlockWrow U V) * B_row)ᵀ)⁻¹)ᵀ * revMat k := by
    set B'_row := castBasis (dualBlockWrow U V) * B_row
    have hunitB' : IsUnit B'_row.det := isUnit_iff_ne_zero.mpr hB'_row_det
    have hB''_det : B''_row.det ≠ 0 := by
      rw [hB''_eq, Matrix.det_mul]; exact mul_ne_zero (revMat_det_ne_zero k) hB'_row_det
    have hunitB'' : IsUnit B''_row.det := isUnit_iff_ne_zero.mpr hB''_det
    have hmul : B''_row * (B'_row⁻¹ * revMat k) = 1 := by
      calc B''_row * (B'_row⁻¹ * revMat k)
          = revMat k * (B'_row * B'_row⁻¹) * revMat k := by
              rw [hB''_eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv B'_row hunitB', Matrix.mul_one, revMat_mul_self]
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    calc B''_row⁻¹ = B''_row⁻¹ * (B''_row * (B'_row⁻¹ * revMat k)) := by rw [hmul, Matrix.mul_one]
      _ = (B''_row⁻¹ * B''_row) * (B'_row⁻¹ * revMat k) := (Matrix.mul_assoc _ _ _).symm
      _ = B'_row⁻¹ * revMat k := by rw [Matrix.nonsing_inv_mul B''_row hunitB'', Matrix.one_mul]
  have hW2 : IsUnimodular (V⁻¹ * U⁻¹ * revMatInt k) :=
    isUnimodular_mul (isUnimodular_mul (isUnimodular_inv hV) (isUnimodular_inv hU)) (revMatInt_unimodular k)
  refine ⟨(rowLattice_unimodular_left_eq hW2 B_row).1, ?_, hB''_invT.trans hrev⟩
  dsimp only [B''_row]; rw [Matrix.det_mul, abs_mul, castBasis_det_abs_one hW2, one_mul]

-- =====================================================================
-- 4. Full Dual Gram–Schmidt Profile, Projected Covolume & Dual-HKZ Transfer
-- =====================================================================

/-- Tail projection onto coordinates `i ≥ j` (orthogonal projection onto `span(q_0, ..., q_{j-1})⊥`). -/
def tailProj {k : ℕ} (j : ℕ) (v : Space k) : Space k :=
  WithLp.toLp 2 fun i : Fin k => if j ≤ i.val then v i else 0

/-- Head projection onto coordinates `i < j`. -/
def headProj {k : ℕ} (j : ℕ) (v : Space k) : Space k :=
  WithLp.toLp 2 fun i : Fin k => if i.val < j then v i else 0

theorem tailProj_norm_le {k : ℕ} (j : ℕ) (v : Space k) :
    ‖tailProj j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  change (if j ≤ i.val then v i else 0) ^ 2 ≤ (v i) ^ 2
  split_ifs
  · exact le_rfl
  · rw [zero_pow (by norm_num)]; exact sq_nonneg _

theorem tailProj_add_headProj {k : ℕ} (j : ℕ) (v : Space k) :
    headProj j v + tailProj j v = v := by
  ext i
  change (if i.val < j then v i else 0) + (if j ≤ i.val then v i else 0) = v i
  by_cases h : i.val < j
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]

/-- Action of an upper-triangular matrix preserves zero-tail support (`i ≥ j`). -/
theorem action_upperTriangular_tail_zero {k : ℕ} (R : Square k) (hRtri : R.IsUpperTriangular)
    {j : ℕ} {α : Space k} (hα : ∀ i : Fin k, j ≤ i.val → α i = 0)
    (i : Fin k) (hi : j ≤ i.val) : action R α i = 0 := by
  rw [action_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hli : l < i
  · rw [hRtri hli, zero_mul]
  · have hjl : j ≤ l.val := le_trans hi (not_lt.mp hli)
    rw [hα l hjl, mul_zero]

/-- **Variational QR Characterization of Projected Norms (`tailProj`):**
For any `M = Q * R` (`Qᵀ * Q = 1`, `R` upper-triangular with positive diagonal), any `j ≤ k`,
and any `c : Space k`:
1. Lower bound: `‖tailProj j (action R c)‖ ≤ ‖action M (c - α)‖` for ALL `α` supported on `< j`.
2. Attainment: there exists `α*` supported on `< j` with `‖action M (c - α*)‖ = ‖tailProj j (action R c)‖`. -/
theorem tailProj_qr_variational {k : ℕ} (M Q R : Square k)
    (hQ : Qᵀ * Q = 1) (hRtri : R.IsUpperTriangular) (hRpos : ∀ i : Fin k, 0 < R i i)
    (hQR : M = Q * R) (j : ℕ) (c : Space k) :
    (∀ α : Space k, (∀ i : Fin k, j ≤ i.val → α i = 0) →
      ‖tailProj j (action R c)‖ ≤ ‖action M (c - α)‖) ∧
    (∃ α : Space k, (∀ i : Fin k, j ≤ i.val → α i = 0) ∧
      ‖action M (c - α)‖ = ‖tailProj j (action R c)‖) := by
  have hRdiag : ∀ i : Fin k, R i i ≠ 0 := fun i => (hRpos i).ne'
  have hRdet : R.det ≠ 0 := hRtri.det_ne_zero_iff.mpr hRdiag
  have hRinv_tri : R⁻¹.IsUpperTriangular := (inv_isUpperTriangular_and_diag R hRtri hRdiag).1
  constructor
  · intro α hα
    have htail_eq : tailProj j (action R (c - α)) = tailProj j (action R c) := by
      ext i
      change (if j ≤ i.val then action R (c - α) i else 0) = if j ≤ i.val then action R c i else 0
      by_cases hi : j ≤ i.val
      · rw [ite_eq_left hi, ite_eq_left hi, map_sub]
        change action R c i - action R α i = action R c i
        rw [action_upperTriangular_tail_zero R hRtri hα i hi, sub_zero]
      · rw [ite_eq_right hi, ite_eq_right hi]
    calc ‖tailProj j (action R c)‖
        = ‖tailProj j (action R (c - α))‖ := by rw [htail_eq]
      _ ≤ ‖action R (c - α)‖ := tailProj_norm_le j _
      _ = ‖action Q (action R (c - α))‖ := (orthogonal_norm Q hQ _).symm
      _ = ‖action M (c - α)‖ := by rw [← action_mul_apply, hQR]
  · let u₀ := headProj j (action R c)
    let α := action R⁻¹ u₀
    refine ⟨α, fun i hi => ?_, ?_⟩
    · refine action_upperTriangular_tail_zero R⁻¹ hRinv_tri (fun l hl => ?_) i hi
      change (if l.val < j then action R c l else 0) = 0
      rw [ite_eq_right (not_lt.mpr hl)]
    · have hRα : action R α = u₀ := by
        dsimp only [α]
        rw [← action_mul_apply, Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet), action_one]
      have hsub : action R (c - α) = tailProj j (action R c) := by
        rw [map_sub, hRα]
        have hsum := tailProj_add_headProj j (action R c)
        dsimp only [u₀]
        exact sub_eq_of_eq_add' hsum.symm
      rw [hQR, action_mul_apply, orthogonal_norm Q hQ, hsub]

/-- For basis vector `e_j`, `‖tailProj j (action R e_j)‖ = R j j` when `R` is upper-triangular
with positive diagonal. -/
theorem tailProj_basis_norm {k : ℕ} (R : Square k) (hRtri : R.IsUpperTriangular)
    (hRpos : ∀ i : Fin k, 0 < R i i) (j : Fin k) :
    ‖tailProj j.val (action R (WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ))))‖ = R j j := by
  have heq : tailProj j.val (action R (WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ)))) =
      WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (R j j)) := by
    ext i
    change (if j.val ≤ i.val then ∑ l : Fin k, R i l * Pi.single (M := fun _ => ℝ) j (1 : ℝ) l else 0) =
      Pi.single (M := fun _ => ℝ) j (R j j) i
    have hsum : ∑ l : Fin k, R i l * Pi.single (M := fun _ => ℝ) j (1 : ℝ) l = R i j := by
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, mul_one]
      · intro l _ hlj; simp only [Pi.single_eq_of_ne hlj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hlt : ¬j.val ≤ i.val := not_le.mpr hij
      rw [ite_eq_right hlt, Pi.single_eq_of_ne (ne_of_lt hij)]
    · rw [ite_eq_left le_rfl, Pi.single_eq_same]
    · rw [ite_eq_left (Nat.le_of_lt hji), hRtri hji, Pi.single_eq_of_ne (ne_of_gt hji)]
  rw [heq]
  apply (sq_eq_sq₀ (norm_nonneg _) (hRpos j).le).mp
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
  · change (Pi.single (M := fun _ => ℝ) j (R j j) j) ^ 2 = (R j j) ^ 2
    simp only [Pi.single_eq_same]
  · intro i _ hij
    change (Pi.single (M := fun _ => ℝ) j (R j j) i) ^ 2 = 0
    simp only [Pi.single_eq_of_ne hij, zero_pow (by norm_num : 2 ≠ 0)]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **QR Perturbation Sandwich (All Projected Distances, All GS Norms, All Subset Covolumes):**
If `M = Q_M * R_M`, `Z = (1 + F) * (s • M) = Q_Z * R_Z` (`Q_M, Q_Z` orthogonal; `R_M, R_Z`
upper-triangular with positive diagonal; `s > 0`; `‖action F‖ ≤ η < 1`), then:
1. Every projected distance `‖tailProj j (action R c)‖` transfers within `[1 - η, 1 + η] * s`,
2. Every Gram–Schmidt norm `R_Z j j` lies in `[1 - η, 1 + η] * s * R_M j j`,
3. Every nonempty subset geometric mean `rootDet (∏ i ∈ S, R i i) S.card` transfers within `[1 - η, 1 + η] * s`. -/
theorem qr_perturbation_projected_norm_bounds {k : ℕ}
    (M Q_M R_M Z Q_Z R_Z F : Square k) {s η : ℝ}
    (hs : 0 < s) (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hQM : Q_Mᵀ * Q_M = 1) (hRMtri : R_M.IsUpperTriangular) (hRMpos : ∀ i, 0 < R_M i i)
    (hQRM : M = Q_M * R_M)
    (hQZ : Q_Zᵀ * Q_Z = 1) (hRZtri : R_Z.IsUpperTriangular) (hRZpos : ∀ i, 0 < R_Z i i)
    (hQRZ : Z = Q_Z * R_Z)
    (hZ : Z = (1 + F) * (s • M)) :
    (∀ (j : ℕ) (c : Space k),
      (1 - η) * s * ‖tailProj j (action R_M c)‖ ≤ ‖tailProj j (action R_Z c)‖ ∧
      ‖tailProj j (action R_Z c)‖ ≤ (1 + η) * s * ‖tailProj j (action R_M c)‖) ∧
    (∀ j : Fin k,
      (1 - η) * s * R_M j j ≤ R_Z j j ∧ R_Z j j ≤ (1 + η) * s * R_M j j) ∧
    (∀ S : Finset (Fin k), S.Nonempty →
      (1 - η) * s * rootDet (∏ i ∈ S, R_M i i) S.card ≤ rootDet (∏ i ∈ S, R_Z i i) S.card ∧
      rootDet (∏ i ∈ S, R_Z i i) S.card ≤ (1 + η) * s * rootDet (∏ i ∈ S, R_M i i) S.card) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hproj : ∀ (j : ℕ) (c : Space k),
      (1 - η) * s * ‖tailProj j (action R_M c)‖ ≤ ‖tailProj j (action R_Z c)‖ ∧
      ‖tailProj j (action R_Z c)‖ ≤ (1 + η) * s * ‖tailProj j (action R_M c)‖ := fun j c => by
    obtain ⟨hM_lo, αM, hαM_supp, hαM_eq⟩ := tailProj_qr_variational M Q_M R_M hQM hRMtri hRMpos hQRM j c
    obtain ⟨hZ_lo, αZ, hαZ_supp, hαZ_eq⟩ := tailProj_qr_variational Z Q_Z R_Z hQZ hRZtri hRZpos hQRZ j c
    constructor
    · have hb := (perturbation_bounds F hF (action (s • M) (c - αZ))).1
      rw [← action_mul_apply, ← hZ, hαZ_eq, action_smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs] at hb
      have h1 := mul_le_mul_of_nonneg_left (hM_lo αZ hαZ_supp) (show 0 ≤ (1 - η) * s by positivity)
      linarith
    · have hb := (perturbation_bounds F hF (action (s • M) (c - αM))).2
      rw [← action_mul_apply, ← hZ, action_smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, hαM_eq] at hb
      exact (hZ_lo αM hαM_supp).trans (by linarith)
  have hdiag : ∀ j : Fin k,
      (1 - η) * s * R_M j j ≤ R_Z j j ∧ R_Z j j ≤ (1 + η) * s * R_M j j := fun j => by
    have h := hproj j.val (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
    rw [tailProj_basis_norm R_M hRMtri hRMpos j, tailProj_basis_norm R_Z hRZtri hRZpos j] at h
    exact h
  refine ⟨hproj, hdiag, fun S hS => ?_⟩
  have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  have hMprod_nn : 0 ≤ ∏ i ∈ S, R_M i i := Finset.prod_nonneg fun i _ => (hRMpos i).le
  have hZprod_nn : 0 ≤ ∏ i ∈ S, R_Z i i := Finset.prod_nonneg fun i _ => (hRZpos i).le
  constructor
  · have hprod : ((1 - η) * s) ^ S.card * (∏ i ∈ S, R_M i i) ≤ ∏ i ∈ S, R_Z i i := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity [hRMpos i]) fun i _ => (hdiag i).1
    have hmono := rootDet_mono (by positivity) hprod (n := S.card)
    rw [rootDet_mul _ _ _ (by positivity) hMprod_nn, rootDet_pow (by positivity) hcard] at hmono
    exact hmono
  · have hprod : ∏ i ∈ S, R_Z i i ≤ ((1 + η) * s) ^ S.card * (∏ i ∈ S, R_M i i) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => (hRZpos i).le) fun i _ => (hdiag i).2
    have hmono := rootDet_mono hZprod_nn hprod (n := S.card)
    rw [rootDet_mul _ _ _ (by positivity) hMprod_nn, rootDet_pow (by positivity) hcard] at hmono
    exact hmono

/-- Helper: QR factorization of the reversed dual `((B'_rowᵀ)⁻¹)ᵀ * revMat k` and of
`M = (reversedDual A * castBasis U) * castBasis V` from `B'_rowᵀ = Q' * R'`. -/
private theorem dualBlockLift_reversedDual_qr {k : ℕ}
    (B'_row Q Q' R' M : Square k)
    (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1)
    (hR'tri : R'.IsUpperTriangular) (hR'pos : ∀ i, 0 < R' i i)
    (hQR' : B'_rowᵀ = Q' * R')
    (hD'rev_eq : ((B'_rowᵀ)⁻¹)ᵀ * revMat k = Q * revMat k * M) :
    let QP := Q * revMat k
    let Q_M := QPᵀ * (Q' * revMat k)
    QPᵀ * QP = 1 ∧ Q_Mᵀ * Q_M = 1 ∧ M = Q_M * reversedDual R' := by
  intro QP Q_M
  have hR'diag : ∀ i, R' i i ≠ 0 := fun i => (hR'pos i).ne'
  have hR'det : R'.det ≠ 0 := hR'tri.det_ne_zero_iff.mpr hR'diag
  have hQ'det : Q'.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hQ'
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    norm_num at h1
  let Q'P : Square k := Q' * revMat k
  have hQP_orth : QPᵀ * QP = 1 := by
    dsimp only [QP]
    calc (Q * revMat k)ᵀ * (Q * revMat k)
        = (revMat k)ᵀ * (Qᵀ * Q) * revMat k := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, revMat_transpose, revMat_mul_self]
  have hQ'P_orth : Q'Pᵀ * Q'P = 1 := by
    dsimp only [Q'P]
    calc (Q' * revMat k)ᵀ * (Q' * revMat k)
        = (revMat k)ᵀ * (Q'ᵀ * Q') * revMat k := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ', Matrix.mul_one, revMat_transpose, revMat_mul_self]
  have hQP_right : QP * QPᵀ = 1 := by
    have hunit : IsUnit QP.det := isUnit_iff_ne_zero.mpr (by
      intro h0; have h1 := congrArg Matrix.det hQP_orth
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1; norm_num at h1)
    have hinv : QP⁻¹ = QPᵀ := by
      calc QP⁻¹ = 1 * QP⁻¹ := (Matrix.one_mul _).symm
        _ = (QPᵀ * QP) * QP⁻¹ := by rw [hQP_orth]
        _ = QPᵀ * (QP * QP⁻¹) := Matrix.mul_assoc _ _ _
        _ = QPᵀ := by rw [Matrix.mul_nonsing_inv QP hunit, Matrix.mul_one]
    rw [← hinv, Matrix.mul_nonsing_inv QP hunit]
  have hQM_orth : Q_Mᵀ * Q_M = 1 := by
    change (QPᵀ * Q'P)ᵀ * (QPᵀ * Q'P) = 1
    calc (QPᵀ * Q'P)ᵀ * (QPᵀ * Q'P)
        = Q'Pᵀ * (QP * QPᵀ) * Q'P := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP_right, Matrix.mul_one, hQ'P_orth]
  have hB'invT : ((B'_rowᵀ)⁻¹)ᵀ = Q' * (R'⁻¹)ᵀ := by
    have hunitB't : IsUnit B'_rowᵀᵀ.det := isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose, hQR', Matrix.det_mul]; exact mul_ne_zero hQ'det hR'det)
    have hmul : B'_rowᵀᵀ * (Q' * (R'⁻¹)ᵀ) = 1 := by
      calc B'_rowᵀᵀ * (Q' * (R'⁻¹)ᵀ)
          = (R'ᵀ * Q'ᵀ) * (Q' * (R'⁻¹)ᵀ) := by rw [hQR', Matrix.transpose_mul]
        _ = R'ᵀ * (Q'ᵀ * Q') * (R'⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = R'ᵀ * (R'⁻¹)ᵀ := by rw [hQ', Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul R' (isUnit_iff_ne_zero.mpr hR'det), Matrix.transpose_one]
    rw [Matrix.transpose_nonsing_inv]
    calc B'_rowᵀᵀ⁻¹ = B'_rowᵀᵀ⁻¹ * (B'_rowᵀᵀ * (Q' * (R'⁻¹)ᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = (B'_rowᵀᵀ⁻¹ * B'_rowᵀᵀ) * (Q' * (R'⁻¹)ᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = Q' * (R'⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hunitB't, Matrix.one_mul]
  have hD'rev_qr : ((B'_rowᵀ)⁻¹)ᵀ * revMat k = Q'P * reversedDual R' := by
    dsimp only [Q'P, reversedDual]
    rw [hB'invT]
    calc Q' * (R'⁻¹)ᵀ * revMat k
        = Q' * (revMat k * revMat k) * (R'⁻¹)ᵀ * revMat k := by rw [revMat_mul_self, Matrix.mul_one]
      _ = Q' * revMat k * (revMat k * (R'⁻¹)ᵀ * revMat k) := by simp only [Matrix.mul_assoc]
  have h1 : QP * M = Q'P * reversedDual R' := hD'rev_eq.symm.trans hD'rev_qr
  refine ⟨hQP_orth, hQM_orth, ?_⟩
  calc M = (QPᵀ * QP) * M := by rw [hQP_orth, Matrix.one_mul]
    _ = QPᵀ * (QP * M) := Matrix.mul_assoc _ _ _
    _ = QPᵀ * (Q'P * reversedDual R') := by rw [h1]
    _ = Q_M * reversedDual R' := (Matrix.mul_assoc _ _ _).symm

/-- **Master Mode B Dual-HKZ Block-Lift Profile Transfer Theorem:**
Given:
- Original row-basis `B_row` with column-basis QR `B_rowᵀ = Q * A` (`Qᵀ * Q = 1`, `A` upper-tri positive diag),
- Mode B compressed basis `Z' = (1 + F) * (s • D')` (`D' = reversedDual A * castBasis U`, `|U.det| = 1`,
  `s > 0`, `‖action F‖ ≤ η < 1`),
- Reduced column-basis `Z'_red = Z' * castBasis V` (`|V.det| = 1`) with QR `Z'_red = Q_Z * R_Z`,
- Transformed row-basis `B'_row = castBasis (dualBlockWrow U V) * B_row` with column-basis QR
  `B'_rowᵀ = Q' * R'` (`Q'ᵀ * Q' = 1`, `R'` upper-triangular with positive diagonal),

proves simultaneously:
1. Exact lattice & determinant preservation: `realRowLattice B'_row = realRowLattice B_row`, `|B'_row.det| = |B_row.det|`.
2. Column norm transfer: every reversed-dual column norm matches `‖column Z'_red j‖ / s` within `[1/(1+η), 1/(1-η)]`.
3. Every reversed-dual GS norm `(R' (Fin.rev j) (Fin.rev j))⁻¹` AND primal GS norm `R' (Fin.rev j) (Fin.rev j)`
   matches `R_Z j j` and `s / R_Z j j` within `(1 ± η)`.
4. Every projected dual covolume `rootDet (∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹) S.card`
   matches `rootDet (∏ i ∈ S, R_Z i i) S.card / s` within `[1/(1+η), 1/(1-η)]`.
5. **Dual-HKZ shortest projected vector transfer:** if `Z'_red` is `α`-Primal-HKZ reduced at index `j`,
   then `B'_row`'s reversed dual is `((1+η)/(1-η)) * α`-HKZ reduced at index `j`.
6. **Projected dual HSVP transfer:** any projected HSVP factor `γ_j` of `Z'_red` at index `j`
   transfers to `((1+η)/(1-η)) * γ_j` on `B'_row`'s reversed dual! -/
theorem dualBlockLift_full_gs_profile_transfer {k : ℕ}
    (B_row Q A Z' F Z'_red Q_Z R_Z Q' R' : Square k) (U V : IntMat k)
    {s η : ℝ} (hs : 0 < s) (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hQ : Qᵀ * Q = 1) (hAtri : A.IsUpperTriangular) (hApos : ∀ i, 0 < A i i)
    (hfac : B_rowᵀ = Q * A)
    (hU : IsUnimodular U) (hV : IsUnimodular V)
    (hZ' : Z' = (1 + F) * (s • (reversedDual A * castBasis U)))
    (hZred : Z'_red = Z' * castBasis V)
    (hQZ : Q_Zᵀ * Q_Z = 1) (hRZtri : R_Z.IsUpperTriangular) (hRZpos : ∀ i, 0 < R_Z i i)
    (hQRZ : Z'_red = Q_Z * R_Z)
    (hQ' : Q'ᵀ * Q' = 1) (hR'tri : R'.IsUpperTriangular) (hR'pos : ∀ i, 0 < R' i i)
    (hQR' : (castBasis (dualBlockWrow U V) * B_row)ᵀ = Q' * R') :
    let B'_row := castBasis (dualBlockWrow U V) * B_row
    let D'_rev := ((B'_rowᵀ)⁻¹)ᵀ * revMat k
    let R_D := reversedDual R'
    realRowLattice B'_row = realRowLattice B_row ∧
    |B'_row.det| = |B_row.det| ∧
    (∀ j : Fin k,
      (1 - η) * s * ‖column D'_rev j‖ ≤ ‖column Z'_red j‖ ∧
      ‖column Z'_red j‖ ≤ (1 + η) * s * ‖column D'_rev j‖) ∧
    (∀ j : Fin k,
      (1 - η) * s * (R' (Fin.rev j) (Fin.rev j))⁻¹ ≤ R_Z j j ∧
      R_Z j j ≤ (1 + η) * s * (R' (Fin.rev j) (Fin.rev j))⁻¹ ∧
      (1 - η) * (s / R_Z j j) ≤ R' (Fin.rev j) (Fin.rev j) ∧
      R' (Fin.rev j) (Fin.rev j) ≤ (1 + η) * (s / R_Z j j)) ∧
    (∀ S : Finset (Fin k), S.Nonempty →
      (1 - η) * s * rootDet (∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹) S.card ≤
        rootDet (∏ i ∈ S, R_Z i i) S.card ∧
      rootDet (∏ i ∈ S, R_Z i i) S.card ≤
        (1 + η) * s * rootDet (∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹) S.card) ∧
    (∀ (j : Fin k) (α : ℝ), 0 < α →
      (∀ x : IntVec k, (∃ l : Fin k, j ≤ l ∧ x l ≠ 0) →
        α⁻¹ * R_Z j j ≤ ‖tailProj j.val (action R_Z (intCoords x))‖) →
      ∀ x : IntVec k, (∃ l : Fin k, j ≤ l ∧ x l ≠ 0) →
        ((1 - η) / (1 + η)) * α⁻¹ * R_D j j ≤ ‖tailProj j.val (action R_D (intCoords x))‖) ∧
    (∀ (j : Fin k) (γ : ℝ), 0 ≤ γ →
      let Suf := Finset.univ.filter (fun l : Fin k => j ≤ l)
      R_Z j j ≤ γ * rootDet (∏ l ∈ Suf, R_Z l l) Suf.card →
      R_D j j ≤ ((1 + η) / (1 - η)) * γ * rootDet (∏ l ∈ Suf, R_D l l) Suf.card) := by
  intro B'_row D'_rev R_D
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hAdet : A.det ≠ 0 := hAtri.det_ne_zero_iff.mpr fun i => (hApos i).ne'
  have hR'diag : ∀ i, R' i i ≠ 0 := fun i => (hR'pos i).ne'
  obtain ⟨hlat, hdet, _, hD'rev_eq, _⟩ :=
    dualBlockLift_reversedDual_eq B_row Q A U V hQ hAdet hfac hU hV
  let M : Square k := (reversedDual A * castBasis U) * castBasis V
  let QP : Square k := Q * revMat k
  let Q_M : Square k := QPᵀ * (Q' * revMat k)
  obtain ⟨hQP_orth, hQM_orth, hM_qr⟩ :=
    dualBlockLift_reversedDual_qr B'_row Q Q' R' M hQ hQ' hR'tri hR'pos hQR' hD'rev_eq
  have hRD_tri : R_D.IsUpperTriangular := reversedDual_isUpperTriangular R' hR'tri hR'diag
  have hRD_diag : ∀ j : Fin k, R_D j j = (R' (Fin.rev j) (Fin.rev j))⁻¹ := fun j =>
    reversedDual_diag R' hR'tri hR'diag j
  have hRD_pos : ∀ j : Fin k, 0 < R_D j j := fun j => by
    rw [hRD_diag j]; exact inv_pos.mpr (hR'pos (Fin.rev j))
  have hZred_pert : Z'_red = (1 + F) * (s • M) := by
    rw [hZred, hZ', Matrix.mul_assoc, Matrix.smul_mul]
  obtain ⟨hproj, hdiag, hsub⟩ := qr_perturbation_projected_norm_bounds M Q_M R_D Z'_red Q_Z R_Z F
    hs hF hη hQM_orth hRD_tri hRD_pos hM_qr hQZ hRZtri hRZpos hQRZ hZred_pert
  refine ⟨hlat, hdet, ?_, ?_, ?_, ?_, ?_⟩
  · -- Column norm transfer
    intro j
    have hcolZ : column Z'_red j = action (1 + F) (s • column M j) := by
      have h1 : column Z'_red j = action Z'_red (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
        ext i; simp only [column, Matrix.col_apply, action_apply]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same, mul_one]
        · intro l _ hlj; simp only [Pi.single_eq_of_ne hlj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : column M j = action M (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
        ext i; simp only [column, Matrix.col_apply, action_apply]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same, mul_one]
        · intro l _ hlj; simp only [Pi.single_eq_of_ne hlj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, h2, hZred_pert, action_mul_apply, action_smul_apply]
    have hcolD : ‖column D'_rev j‖ = ‖column M j‖ := by
      have h1 : column D'_rev j = action QP (column M j) := by
        ext i
        have hcolM : column M j = action M (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
          ext r; simp only [column, Matrix.col_apply, action_apply]
          rw [Finset.sum_eq_single j]
          · simp only [Pi.single_eq_same, mul_one]
          · intro l _ hlj; simp only [Pi.single_eq_of_ne hlj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hcolM, ← action_mul_apply]
        have heq : QP * M = D'_rev := hD'rev_eq.symm
        rw [heq, action_apply, Finset.sum_eq_single j]
        · simp only [column, Matrix.col_apply, Pi.single_eq_same, mul_one]
        · intro l _ hlj; simp only [Pi.single_eq_of_ne hlj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, orthogonal_norm QP hQP_orth]
    have hb := perturbation_bounds F hF (s • column M j)
    rw [← hcolZ, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← hcolD] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · -- Per-index dual & primal GS norms
    intro j
    obtain ⟨hlo, hhi⟩ := hdiag j
    rw [hRD_diag j] at hlo hhi
    have hR'j : 0 < R' (Fin.rev j) (Fin.rev j) := hR'pos (Fin.rev j)
    have hRZj : 0 < R_Z j j := hRZpos j
    refine ⟨hlo, hhi, ?_, ?_⟩
    · rw [mul_div_assoc', div_le_iff₀ hRZj]
      have := mul_le_mul_of_nonneg_right hlo hR'j.le
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hR'j.ne', mul_one] at this
      linarith
    · rw [mul_div_assoc', le_div_iff₀ hRZj]
      have := mul_le_mul_of_nonneg_right hhi hR'j.le
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hR'j.ne', mul_one] at this
      linarith
  · -- Projected dual covolumes on every nonempty subset S
    intro S hS
    have h := hsub S hS
    have hprod_eq : ∏ i ∈ S, R_D i i = ∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹ :=
      Finset.prod_congr rfl fun i _ => hRD_diag i
    rwa [hprod_eq] at h
  · -- Dual-HKZ shortest projected vector transfer
    intro j α hα hhkz x hx
    have hxZ := hhkz x hx
    have hZ_lo := (hdiag j).1
    have hproj_hi := (hproj j.val (intCoords x)).2
    have h1 : (1 - η) * s * (α⁻¹ * R_D j j) ≤ (1 + η) * s * ‖tailProj j.val (action R_D (intCoords x))‖ := by
      calc (1 - η) * s * (α⁻¹ * R_D j j)
          = α⁻¹ * ((1 - η) * s * R_D j j) := by ring
        _ ≤ α⁻¹ * R_Z j j := mul_le_mul_of_nonneg_left hZ_lo (inv_pos.mpr hα).le
        _ ≤ ‖tailProj j.val (action R_Z (intCoords x))‖ := hxZ
        _ ≤ (1 + η) * s * ‖tailProj j.val (action R_D (intCoords x))‖ := hproj_hi
    apply le_of_mul_le_mul_left _ (show 0 < (1 + η) * s by positivity)
    calc (1 + η) * s * (((1 - η) / (1 + η)) * α⁻¹ * R_D j j)
        = (1 - η) * s * (α⁻¹ * R_D j j) := by field_simp [(show 1 + η ≠ 0 by linarith)]
      _ ≤ (1 + η) * s * ‖tailProj j.val (action R_D (intCoords x))‖ := h1
  · -- Projected dual HSVP factor transfer
    intro j γ hγ Suf hshort
    have hSuf_ne : Suf.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
    have hcov_hi := (hsub Suf hSuf_ne).2
    have hdiag_lo := (hdiag j).1
    apply le_of_mul_le_mul_left _ (show 0 < (1 - η) * s by positivity)
    calc (1 - η) * s * R_D j j
        ≤ R_Z j j := hdiag_lo
      _ ≤ γ * rootDet (∏ l ∈ Suf, R_Z l l) Suf.card := hshort
      _ ≤ γ * ((1 + η) * s * rootDet (∏ l ∈ Suf, R_D l l) Suf.card) :=
          mul_le_mul_of_nonneg_left hcov_hi hγ
      _ = (1 - η) * s * (((1 + η) / (1 - η)) * γ * rootDet (∏ l ∈ Suf, R_D l l) Suf.card) := by
          field_simp [(show 1 - η ≠ 0 by linarith)]

/-- **Composed Mode B Fixed-Point + Rounding Block-Lift Profile Transfer:**
Composes Mode B fixed-point perturbation `D'_hat = (1 + E_fp) * (reversedDual A * castBasis U)`
(`‖action E_fp‖ ≤ η_fp`) with compensated rounding `Z' = (1 + F_round) * (s • D'_hat)`
(`‖action F_round‖ ≤ η_round`, `η_tot = η_round + η_fp + η_round * η_fp < 1`) and feeds
directly into `dualBlockLift_full_gs_profile_transfer`. -/
theorem modeB_blockLift_composed_profile_transfer {k : ℕ}
    (B_row Q A D'_hat Z' E_fp F_round Z'_red Q_Z R_Z Q' R' : Square k) (U V : IntMat k)
    {s η_fp η_round : ℝ} (hs : 0 < s)
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hQ : Qᵀ * Q = 1) (hAtri : A.IsUpperTriangular) (hApos : ∀ i, 0 < A i i)
    (hfac : B_rowᵀ = Q * A)
    (hU : IsUnimodular U) (hV : IsUnimodular V)
    (hDhat : D'_hat = (1 + E_fp) * (reversedDual A * castBasis U))
    (hZ' : Z' = (1 + F_round) * (s • D'_hat))
    (hZred : Z'_red = Z' * castBasis V)
    (hQZ : Q_Zᵀ * Q_Z = 1) (hRZtri : R_Z.IsUpperTriangular) (hRZpos : ∀ i, 0 < R_Z i i)
    (hQRZ : Z'_red = Q_Z * R_Z)
    (hQ' : Q'ᵀ * Q' = 1) (hR'tri : R'.IsUpperTriangular) (hR'pos : ∀ i, 0 < R' i i)
    (hQR' : (castBasis (dualBlockWrow U V) * B_row)ᵀ = Q' * R') :
    let η_tot := η_round + η_fp + η_round * η_fp
    let B'_row := castBasis (dualBlockWrow U V) * B_row
    let D'_rev := ((B'_rowᵀ)⁻¹)ᵀ * revMat k
    realRowLattice B'_row = realRowLattice B_row ∧
    |B'_row.det| = |B_row.det| ∧
    (∀ j : Fin k,
      (1 - η_tot) * s * ‖column D'_rev j‖ ≤ ‖column Z'_red j‖ ∧
      ‖column Z'_red j‖ ≤ (1 + η_tot) * s * ‖column D'_rev j‖) ∧
    (∀ j : Fin k,
      (1 - η_tot) * (s / R_Z j j) ≤ R' (Fin.rev j) (Fin.rev j) ∧
      R' (Fin.rev j) (Fin.rev j) ≤ (1 + η_tot) * (s / R_Z j j)) := by
  intro η_tot B'_row D'_rev
  obtain ⟨hcomp_eq, hcomp_norm⟩ := perturbation_compose F_round E_fp hFround hEfp
  have hZ'_comp : Z' = (1 + (F_round + E_fp + F_round * E_fp)) * (s • (reversedDual A * castBasis U)) := by
    rw [hZ', hDhat, ← Matrix.mul_smul, ← Matrix.mul_assoc, hcomp_eq]
  obtain ⟨hlat, hdet, hcol, hgs, _, _, _⟩ :=
    dualBlockLift_full_gs_profile_transfer B_row Q A Z' (F_round + E_fp + F_round * E_fp)
      Z'_red Q_Z R_Z Q' R' U V hs hcomp_norm hη_tot hQ hAtri hApos hfac hU hV
      hZ'_comp hZred hQZ hRZtri hRZpos hQRZ hQ' hR'tri hR'pos hQR'
  exact ⟨hlat, hdet, hcol, fun j => ⟨(hgs j).2.2.1, (hgs j).2.2.2⟩⟩

/-- **Interior / Prefix Sub-Block `[a, a+k)` Projection Theorem (`Dual-HKZ[0, m)` & DBKZ):**
For any upper-triangular `A_full : Square n` and any block `[a, a+k)` (`a + k ≤ n`),
applying `blockEmbed a hak W` on the left of `B_full_row` (`B_full_rowᵀ = Q_full * A_full`)
multiplies `A_full` on the right by `(castBasis (blockEmbed a hak W))ᵀ`, leaving:
1. the projected `k × k` diagonal block equal to `A_blk * (castBasis W)ᵀ` (identically matching
   `dualBlockLift_reversedDual_eq` and `dualBlockLift_full_gs_profile_transfer` on `A_blk`!),
2. the prefix `[0, a)` and suffix `[a+k, n)` diagonal blocks completely unchanged,
3. all strictly-below-block entries `(i ≥ a + k, j < a + k)` and `(i ≥ a, j < a)` equal to `0`! -/
theorem dualBlockLift_subblock_projected_eq {n k : ℕ} (a : ℕ) (hak : a + k ≤ n)
    (A_full : Square n) (hAtri : A_full.IsUpperTriangular) (W : IntMat k) :
    let A' : Square n := A_full * (castBasis (blockEmbed a hak W))ᵀ
    let A_blk : Square k := A_full.submatrix (blockIdx a hak) (blockIdx a hak)
    A'.submatrix (blockIdx a hak) (blockIdx a hak) = A_blk * (castBasis W)ᵀ ∧
    (∀ i j : Fin n, i.val < a → j.val < a → A' i j = A_full i j) ∧
    (∀ i j : Fin n, a + k ≤ i.val → a + k ≤ j.val → A' i j = A_full i j) ∧
    (∀ i j : Fin n, a ≤ i.val → j.val < a → A' i j = 0) ∧
    (∀ i j : Fin n, a + k ≤ i.val → j.val < a + k → A' i j = 0) := by
  intro A' A_blk
  have hentry : ∀ i j : Fin n,
      A' i j = ∑ l : Fin n, A_full i l * (castBasis (blockEmbed a hak W) j l) := fun i j => by
    dsimp only [A']
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext r c
    rw [Matrix.submatrix_apply, hentry, Matrix.mul_apply]
    have hc_in : a ≤ (blockIdx a hak c).val ∧ (blockIdx a hak c).val < a + k := by
      dsimp only [blockIdx]; omega
    have hfilt : ∑ l : Fin n, A_full (blockIdx a hak r) l *
          castBasis (blockEmbed a hak W) (blockIdx a hak c) l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => a ≤ l.val ∧ l.val < a + k),
          (if hl : a ≤ l.val ∧ l.val < a + k then
            A_full (blockIdx a hak r) l * (W ⟨(blockIdx a hak c).val - a, by omega⟩ ⟨l.val - a, by omega⟩ : ℝ)
          else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [castBasis, Matrix.map_apply, blockEmbed_apply, dite_eq_left hc_in]
      by_cases hl : a ≤ l.val ∧ l.val < a + k
      · rw [dite_eq_left hl, ite_eq_left hl, dite_eq_left hl]
      · rw [dite_eq_right hl, Int.cast_zero, mul_zero, ite_eq_right hl]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun j _ => blockIdx a hak j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [blockIdx]; omega⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp only [blockIdx] at this; omega)
    · intro l hl
      have hlv := (Finset.mem_filter.mp hl).2
      refine ⟨⟨l.val - a, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change a + (l.val - a) = l.val; omega
    · intro j _
      have hcond : a ≤ (blockIdx a hak j).val ∧ (blockIdx a hak j).val < a + k := by
        dsimp only [blockIdx]; omega
      rw [dite_eq_left hcond]
      have hc' : (⟨(blockIdx a hak c).val - a, by omega⟩ : Fin k) = c :=
        Fin.ext (by change a + c.val - a = c.val; omega)
      have hj' : (⟨(blockIdx a hak j).val - a, by omega⟩ : Fin k) = j :=
        Fin.ext (by change a + j.val - a = j.val; omega)
      simp only [hc', hj', A_blk, Matrix.submatrix_apply, Matrix.transpose_apply, castBasis, Matrix.map_apply]
  · intro i j _ hj
    rw [hentry, Finset.sum_eq_single j]
    · simp only [castBasis, Matrix.map_apply, blockEmbed_apply,
        dite_eq_right (show ¬(a ≤ j.val ∧ j.val < a + k) by omega), ↓reduceIte, Int.cast_one, mul_one]
    · intro l _ hlj
      simp only [castBasis, Matrix.map_apply, blockEmbed_apply,
        dite_eq_right (show ¬(a ≤ j.val ∧ j.val < a + k) by omega), ite_eq_right (Ne.symm hlj), Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i j _ hj
    rw [hentry, Finset.sum_eq_single j]
    · simp only [castBasis, Matrix.map_apply, blockEmbed_apply,
        dite_eq_right (show ¬(a ≤ j.val ∧ j.val < a + k) by omega), ↓reduceIte, Int.cast_one, mul_one]
    · intro l _ hlj
      simp only [castBasis, Matrix.map_apply, blockEmbed_apply,
        dite_eq_right (show ¬(a ≤ j.val ∧ j.val < a + k) by omega), ite_eq_right (Ne.symm hlj), Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i j hi hj
    rw [hentry, Finset.sum_eq_single j]
    · rw [hAtri (show j < i by change j.val < i.val; omega), zero_mul]
    · intro l _ hlj
      simp only [castBasis, Matrix.map_apply, blockEmbed_apply,
        dite_eq_right (show ¬(a ≤ j.val ∧ j.val < a + k) by omega), ite_eq_right (Ne.symm hlj), Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i j hi hj
    rw [hentry]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < a + k
    · rw [hAtri (show l < i by change l.val < i.val; omega), zero_mul]
    · simp only [castBasis, Matrix.map_apply, blockEmbed_apply]
      by_cases hja : a ≤ j.val ∧ j.val < a + k
      · rw [dite_eq_left hja, dite_eq_right (show ¬(a ≤ l.val ∧ l.val < a + k) by omega), Int.cast_zero, mul_zero]
      · rw [dite_eq_right hja, ite_eq_right (show j ≠ l by intro heq; subst heq; omega), Int.cast_zero, mul_zero]

end

end Compressor.Adapters
