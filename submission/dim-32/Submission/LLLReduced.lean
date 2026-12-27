import Submission.PrefixSublattice

/-!
# Rectangular Rational Gram–Schmidt, `IsLLLReduced`, and Prefix Determinant Bound

Extends the square row-basis LLL prefix bound in `Submission.PrefixSublattice` to
**arbitrary rectangular integer matrices** `B : Matrix (Fin n) (Fin k) ℤ` using the
column-basis convention of `HermiteSVP.Compose` (`sublatticeDet B = √(det (Bᵀ B))`).

## Contents

1. **Rational Gram–Schmidt on columns** (`colQ`, `dotQ`, `gsVec`, `gsNormSq`, `gsMu`):
   - `gsVec_orth`: `j < i → i < k → dotQ (gsVec B i) (gsVec B j) = 0`.
   - `colQ_eq_gsVec_add_sum`: `colQ B i = gsVec B i + ∑_{j < i} gsMu B i j • gsVec B j`.
   - `gram_det_eq_prod_gsNormSq`: `((Bᵀ * B).det : ℚ) = ∏ j, gsNormSq B j`.
   - `gsNormSq_pos`: `FullRank B → ∀ j, 0 < gsNormSq B j`.
2. **`IsLLLReduced δ B`** (column convention, `δ : ℚ`).
3. **Ratio and prefix determinant bounds** (for `1/4 < δ`):
   - `gsNormSq_ratio`: `l ≤ j → gsNormSq B l ≤ (1 / (δ - 1/4))^(j - l) * gsNormSq B j`.
   - `fullRank_prefixColsRect`: `FullRank B → FullRank (prefixColsRect B k1 hk)`.
   - `isLLLReduced_prefix_det`:
     `sublatticeDet (prefixColsRect B k1 hk) ≤ (1/(δ - 1/4))^(k1*(k - k1)/4) * sublatticeDet B^(k1/k)`.
   - `isLLLReduced_prefix_sublatticeSpec`: `SublatticeSpec` corollary.
4. **Bridge from square `LLLRedRow`** (`Submission.PrefixSublattice`):
   - `bStar_eq_gsVec`, `gsNormSq_transpose_eq`, `gsMu_transpose_eq`.
   - `isLLLReduced_of_LLLRedRow`: bridges `LLLRedRow dn dd B_row` to
     `IsLLLReduced ((dn : ℚ) / dd) (Matrix.of B_row).transpose`.
     Note: `LLLRedRow.hred` only assumes *adjacent* size reduction
     (`|μ_{i, i-1}| ≤ 1/2`), whereas `IsLLLReduced.sizeReduced` requires all `j < i`.
     Therefore `isLLLReduced_of_LLLRedRow` takes the explicit full size-reduction
     hypothesis `hredAll : ∀ i j, j < i → i < k → 2 * |minorB G j i j| ≤ bD G (j + 1)`.
-/

set_option autoImplicit false

namespace HermiteSVP.Compose

open Matrix
open scoped BigOperators Matrix

/-! ## 1. Rational Gram–Schmidt on the columns of `B : Matrix (Fin n) (Fin k) ℤ` -/

/-- The `j`-th column of `B` cast to `ℚ`. -/
def colQ {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (j : Fin k) : Fin n → ℚ :=
  fun r => (B r j : ℚ)

/-- Standard dot product on `Fin n → ℚ`. -/
def dotQ {n : ℕ} (u v : Fin n → ℚ) : ℚ :=
  ∑ r : Fin n, u r * v r

theorem dotQ_comm {n : ℕ} (u v : Fin n → ℚ) : dotQ u v = dotQ v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dotQ_sub_left {n : ℕ} (u v w : Fin n → ℚ) :
    dotQ (fun r => u r - v r) w = dotQ u w - dotQ v w := by
  simp only [dotQ, sub_mul, Finset.sum_sub_distrib]

theorem dotQ_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℚ) (w : Fin n → ℚ) :
    dotQ (fun r => ∑ i ∈ s, f i r) w = ∑ i ∈ s, dotQ (f i) w := by
  simp only [dotQ, Finset.sum_mul]
  exact Finset.sum_comm

theorem dotQ_smul_left {n : ℕ} (c : ℚ) (u v : Fin n → ℚ) :
    dotQ (fun r => c * u r) v = c * dotQ u v := by
  simp only [dotQ, mul_assoc, Finset.mul_sum]

theorem dotQ_self_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ dotQ u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dotQ_self_eq_zero_iff {n : ℕ} (u : Fin n → ℚ) : dotQ u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext r
    have h0 : u r * u r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (u c)).mp h
        r (Finset.mem_univ r)
    exact mul_self_eq_zero.mp h0
  · intro h
    subst h
    simp [dotQ]

/-- Rational Gram–Schmidt orthogonalized column vector at index `j : ℕ`
(defined as `0` for `j ≥ k`). -/
noncomputable def gsVec {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : ℕ → Fin n → ℚ
  | j =>
    if hj : j < k then
      fun r =>
        colQ B ⟨j, hj⟩ r -
          ∑ l : Fin j,
            (if dotQ (gsVec B l.val) (gsVec B l.val) = 0 then 0
             else dotQ (colQ B ⟨j, hj⟩) (gsVec B l.val) /
               dotQ (gsVec B l.val) (gsVec B l.val)) * gsVec B l.val r
    else 0
termination_by j => j

/-- Squared Euclidean norm of the `j`-th Gram–Schmidt vector. -/
noncomputable def gsNormSq {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (j : Fin k) : ℚ :=
  dotQ (gsVec B j.val) (gsVec B j.val)

/-- Gram–Schmidt coefficient `μ_{i, j} = ⟨b_i, b*_j⟩ / ⟨b*_j, b*_j⟩` (`0` if `‖b*_j‖² = 0`). -/
noncomputable def gsMu {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (i j : Fin k) : ℚ :=
  if gsNormSq B j = 0 then 0
  else dotQ (colQ B i) (gsVec B j.val) / gsNormSq B j

theorem gsNormSq_nonneg {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (j : Fin k) :
    0 ≤ gsNormSq B j :=
  dotQ_self_nonneg _

theorem gsVec_eq_sub {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (i : Fin k) :
    gsVec B i.val = fun r =>
      colQ B i r -
        ∑ l : Fin i.val, gsMu B i ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ * gsVec B l.val r := by
  rw [gsVec, dif_pos i.isLt]
  rfl

/-- Orthogonality of the Gram–Schmidt vectors (no full-rank hypothesis needed). -/
theorem gsVec_orth {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    ∀ (i j : ℕ), j < i → i < k → dotQ (gsVec B i) (gsVec B j) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hji hik
    rw [gsVec_eq_sub B ⟨i, hik⟩, dotQ_sub_left, dotQ_sum_left]
    have hsum : ∑ l : Fin i,
        dotQ (fun r => gsMu B ⟨i, hik⟩ ⟨l.val, Nat.lt_trans l.isLt hik⟩ * gsVec B l.val r)
          (gsVec B j) =
        dotQ (colQ B ⟨i, hik⟩) (gsVec B j) := by
      rw [Finset.sum_eq_single ⟨j, hji⟩]
      · rw [dotQ_smul_left]
        unfold gsMu gsNormSq
        by_cases hz : dotQ (gsVec B j) (gsVec B j) = 0
        · rw [if_pos hz, zero_mul]
          have hbj : gsVec B j = 0 := (dotQ_self_eq_zero_iff _).mp hz
          rw [hbj]
          simp [dotQ]
        · rw [if_neg hz]
          exact div_mul_cancel₀ _ hz
      · intro l _ hne
        rw [dotQ_smul_left]
        have hlv : l.val ≠ j := fun h => hne (Fin.ext h)
        by_cases hlt : l.val < j
        · rw [dotQ_comm, ih j hji l.val hlt (Nat.lt_trans hji hik), mul_zero]
        · have hgt : j < l.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hlv.symm
          rw [ih l.val l.isLt j hgt (Nat.lt_trans l.isLt hik), mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hsum, sub_self]

/-- Column expansion in the Gram–Schmidt basis. -/
theorem colQ_eq_gsVec_add_sum {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (i : Fin k) (r : Fin n) :
    colQ B i r =
      gsVec B i.val r +
        ∑ l : Fin i.val, gsMu B i ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ * gsVec B l.val r := by
  have h := congrFun (gsVec_eq_sub B i) r
  linarith

/-- Upper unitriangular Gram–Schmidt coefficient matrix `U` with `B_ℚ = Q * U`. -/
noncomputable def gsTriU {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun l i =>
    if l = i then 1
    else if l < i then gsMu B i l
    else 0

/-- Matrix whose columns are the Gram–Schmidt vectors `gsVec B l`. -/
noncomputable def gsMatQ {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : Matrix (Fin n) (Fin k) ℚ :=
  Matrix.of fun r l => gsVec B l.val r

theorem gsTriU_isUpperTriangular {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    (gsTriU B).IsUpperTriangular := by
  intro i j hij
  have hij' : j < i := hij
  have h1 : i ≠ j := ne_of_gt hij'
  have h2 : ¬ i < j := not_lt.mpr hij'.le
  simp [gsTriU, h1, h2]

theorem gsTriU_det {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : (gsTriU B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (gsTriU_isUpperTriangular B)]
  exact Finset.prod_eq_one fun i _ => by simp [gsTriU]

theorem map_eq_gsMatQ_mul_gsTriU {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    (B.map fun x : ℤ => (x : ℚ)) = gsMatQ B * gsTriU B := by
  ext r i
  simp only [Matrix.map_apply, Matrix.mul_apply, gsMatQ, gsTriU, Matrix.of_apply]
  have hterm : ∀ l : Fin k,
      gsVec B l.val r * (if l = i then 1 else if l < i then gsMu B i l else 0) =
        (if l = i then gsVec B l.val r else 0) +
          (if l < i then gsMu B i l * gsVec B l.val r else 0) := by
    intro l
    by_cases h1 : l = i
    · subst h1
      simp
    · by_cases h2 : l < i
      · simp only [if_neg h1, if_pos h2]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  have hpref : ∑ l : Fin k, (if l < i then gsMu B i l * gsVec B l.val r else 0) =
      ∑ l : Fin i.val, gsMu B i ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ * gsVec B l.val r := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun l : Fin i.val => (⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ : Fin k))
      ?_ ?_ ?_ ?_
    · intro l _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
      exact ⟨⟨x.val, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro l _
      rfl
  rw [hpref]
  exact colQ_eq_gsVec_add_sum B i r

theorem gsMatQ_gram_eq_diagonal {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    (gsMatQ B)ᵀ * gsMatQ B = Matrix.diagonal (gsNormSq B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gsMatQ, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    rfl
  · rw [if_neg h]
    show dotQ (gsVec B i.val) (gsVec B j.val) = 0
    have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · rw [dotQ_comm]
      exact gsVec_orth B j.val i.val hlt j.isLt
    · exact gsVec_orth B i.val j.val hgt i.isLt

/-- **Gram determinant identity** (holds for every rectangular integer matrix `B`):
`((Bᵀ * B).det : ℚ) = ∏ j, gsNormSq B j`. -/
theorem gram_det_eq_prod_gsNormSq {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    (((Bᵀ * B).det : ℤ) : ℚ) = ∏ j : Fin k, gsNormSq B j := by
  let Bq : Matrix (Fin n) (Fin k) ℚ := B.map fun x : ℤ => (x : ℚ)
  have hcast : (((Bᵀ * B).det : ℤ) : ℚ) = (Bqᵀ * Bq).det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp only [Bq, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Int.cast_sum, Int.cast_mul]
  rw [hcast, show Bq = gsMatQ B * gsTriU B from map_eq_gsMatQ_mul_gsTriU B,
    Matrix.transpose_mul]
  have hassoc : (gsTriU B)ᵀ * (gsMatQ B)ᵀ * (gsMatQ B * gsTriU B) =
      (gsTriU B)ᵀ * ((gsMatQ B)ᵀ * gsMatQ B) * gsTriU B := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gsTriU_det,
    one_mul, mul_one, gsMatQ_gram_eq_diagonal, Matrix.det_diagonal]

/-- Full-rank columns have strictly positive squared Gram–Schmidt norms. -/
theorem gsNormSq_pos {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hfr : FullRank B) (j : Fin k) :
    0 < gsNormSq B j := by
  have hnn : 0 ≤ gsNormSq B j := gsNormSq_nonneg B j
  have hne : gsNormSq B j ≠ 0 := by
    intro hz
    have hprod0 : ∏ l : Fin k, gsNormSq B l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [← gram_det_eq_prod_gsNormSq B] at hprod0
    have hpos : (0 : ℚ) < (((Bᵀ * B).det : ℤ) : ℚ) := by
      exact_mod_cast hfr
    linarith
  exact lt_of_le_of_ne hnn hne.symm

/-! ## 2. Rectangular `IsLLLReduced` predicate -/

/-- `δ`-LLL reducedness on the **columns** of a rectangular integer matrix `B : Matrix (Fin n) (Fin k) ℤ`. -/
structure IsLLLReduced (δ : ℚ) {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : Prop where
  fullRank : FullRank B
  sizeReduced : ∀ (i j : Fin k), j < i → |gsMu B i j| ≤ 1 / 2
  lovasz : ∀ (i : ℕ) (hi : i + 1 < k),
    δ * gsNormSq B ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
      gsNormSq B ⟨i + 1, hi⟩ +
        (gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩) ^ 2 *
          gsNormSq B ⟨i, Nat.lt_of_succ_lt hi⟩

/-! ## 3. Ratio bound and prefix determinant bound -/

theorem gsNormSq_step {δ : ℚ} {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ)
    (hδ : (1 : ℚ) / 4 < δ) (hL : IsLLLReduced δ B) {i : ℕ} (hi : i + 1 < k) :
    gsNormSq B ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
      (1 / (δ - 1 / 4)) * gsNormSq B ⟨i + 1, hi⟩ := by
  have hik : i < k := Nat.lt_of_succ_lt hi
  have hdiff : (0 : ℚ) < δ - 1 / 4 := by linarith
  have hmu : |gsMu B ⟨i + 1, hi⟩ ⟨i, hik⟩| ≤ 1 / 2 :=
    hL.sizeReduced ⟨i + 1, hi⟩ ⟨i, hik⟩ (by show i < i + 1; omega)
  have hmu_sq : (gsMu B ⟨i + 1, hi⟩ ⟨i, hik⟩) ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hmu 2
    rw [sq_abs] at h1
    linarith
  have hnn : 0 ≤ gsNormSq B ⟨i, hik⟩ := gsNormSq_nonneg B ⟨i, hik⟩
  have hlov := hL.lovasz i hi
  have hmain : (δ - 1 / 4) * gsNormSq B ⟨i, hik⟩ ≤ gsNormSq B ⟨i + 1, hi⟩ := by
    nlinarith
  rw [one_div_mul_eq_div, le_div_iff₀ hdiff]
  linarith

/-- Adjacent-chain ratio bound for `IsLLLReduced δ B` (`1/4 < δ`). -/
theorem gsNormSq_ratio {δ : ℚ} {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ)
    (hδ : (1 : ℚ) / 4 < δ) (hL : IsLLLReduced δ B) {l j : Fin k} (hlj : l ≤ j) :
    gsNormSq B l ≤ (1 / (δ - 1 / 4)) ^ (j.val - l.val) * gsNormSq B j := by
  have hα : (0 : ℚ) ≤ 1 / (δ - 1 / 4) := by
    apply div_nonneg (by norm_num)
    linarith
  have haux : ∀ (b : ℕ) (hb : b < k), l.val ≤ b →
      gsNormSq B l ≤ (1 / (δ - 1 / 4)) ^ (b - l.val) * gsNormSq B ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero =>
      intro hb hl0
      have hlz : l = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hl0)
      subst hlz
      simp
    | succ b ih =>
      intro hb hlb
      by_cases he : l.val = b + 1
      · have hle : l = ⟨b + 1, hb⟩ := Fin.ext he
        subst hle
        simp
      · have h1 := ih (Nat.lt_of_succ_lt hb) (by omega)
        have h2 := gsNormSq_step B hδ hL hb
        have hpow : b + 1 - l.val = (b - l.val) + 1 := by omega
        rw [hpow, pow_succ]
        calc gsNormSq B l
            ≤ (1 / (δ - 1 / 4)) ^ (b - l.val) * gsNormSq B ⟨b, Nat.lt_of_succ_lt hb⟩ := h1
          _ ≤ (1 / (δ - 1 / 4)) ^ (b - l.val) *
                ((1 / (δ - 1 / 4)) * gsNormSq B ⟨b + 1, hb⟩) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hα _)
          _ = (1 / (δ - 1 / 4)) ^ (b - l.val) * (1 / (δ - 1 / 4)) * gsNormSq B ⟨b + 1, hb⟩ := by
              ring
  exact haux j.val j.isLt hlj

/-- The first `k1` columns of a rectangular matrix `B : Matrix (Fin n) (Fin k) ℤ`. -/
def prefixColsRect {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (k1 : ℕ) (hk : k1 ≤ k) :
    Matrix (Fin n) (Fin k1) ℤ :=
  Matrix.of fun r i => B r (Fin.castLE hk i)

theorem gsVec_prefixColsRect {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hk : k1 ≤ k) :
    ∀ (j : ℕ), j < k1 → gsVec (prefixColsRect B k1 hk) j = gsVec B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hjk : j < k := Nat.lt_of_lt_of_le hj hk
    rw [gsVec, dif_pos hj, gsVec, dif_pos hjk]
    funext r
    have hc : colQ (prefixColsRect B k1 hk) ⟨j, hj⟩ = colQ B ⟨j, hjk⟩ := rfl
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ih l.val l.isLt (Nat.lt_trans l.isLt hj)]

theorem gsNormSq_prefixColsRect {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hk : k1 ≤ k)
    (i : Fin k1) : gsNormSq (prefixColsRect B k1 hk) i = gsNormSq B (Fin.castLE hk i) := by
  unfold gsNormSq
  rw [gsVec_prefixColsRect B hk i.val i.isLt]
  rfl

theorem gram_det_prefixColsRect {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hk : k1 ≤ k) :
    ((((prefixColsRect B k1 hk)ᵀ * prefixColsRect B k1 hk).det : ℤ) : ℚ) =
      ∏ i : Fin k1, gsNormSq B (Fin.castLE hk i) := by
  rw [gram_det_eq_prod_gsNormSq]
  exact Finset.prod_congr rfl fun i _ => gsNormSq_prefixColsRect B hk i

theorem fullRank_prefixColsRect {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ)
    (hfr : FullRank B) (hk : k1 ≤ k) : FullRank (prefixColsRect B k1 hk) := by
  unfold FullRank
  have hposQ : (0 : ℚ) < ((((prefixColsRect B k1 hk)ᵀ * prefixColsRect B k1 hk).det : ℤ) : ℚ) := by
    rw [gram_det_prefixColsRect]
    exact Finset.prod_pos fun i _ => gsNormSq_pos B hfr (Fin.castLE hk i)
  exact_mod_cast hposQ

theorem prefixColsRect_sublatticeOf {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hk : k1 ≤ k) :
    SublatticeOf (prefixColsRect B k1 hk) B := by
  refine ⟨Matrix.of fun r c => if r = Fin.castLE hk c then 1 else 0, ?_⟩
  ext r c
  simp only [prefixColsRect, Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `gsNormSq` extended to `ℕ` indices (value `1` outside range). -/
noncomputable def gR {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (i : ℕ) : ℚ :=
  if h : i < k then gsNormSq B ⟨i, h⟩ else 1

theorem gR_of_lt {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) {i : ℕ} (h : i < k) :
    gR B i = gsNormSq B ⟨i, h⟩ := by
  unfold gR
  exact dif_pos h

theorem gR_nonneg {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (i : ℕ) : 0 ≤ gR B i := by
  by_cases h : i < k
  · rw [gR_of_lt B h]
    exact gsNormSq_nonneg B ⟨i, h⟩
  · unfold gR
    rw [dif_neg h]
    exact zero_le_one

theorem prod_gR_prefix {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hk : k1 ≤ k) :
    ∏ i ∈ Finset.range k1, gR B i =
      ((((prefixColsRect B k1 hk)ᵀ * prefixColsRect B k1 hk).det : ℤ) : ℚ) := by
  rw [← Fin.prod_univ_eq_prod_range, gram_det_prefixColsRect]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact gR_of_lt B (Nat.lt_of_lt_of_le i.isLt hk)

theorem prod_gR_full {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) :
    ∏ i ∈ Finset.range k, gR B i = (((Bᵀ * B).det : ℤ) : ℚ) := by
  rw [← Fin.prod_univ_eq_prod_range, gram_det_eq_prod_gsNormSq]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact gR_of_lt B i.isLt

/-- **Prefix determinant bound for rectangular LLL-reduced column bases.** -/
theorem isLLLReduced_prefix_det {δ : ℚ} {n k k1 : ℕ} (B : Matrix (Fin n) (Fin k) ℤ)
    (hδ : (1 : ℚ) / 4 < δ) (hL : IsLLLReduced δ B) (hk1 : 1 ≤ k1) (hk : k1 ≤ k) :
    sublatticeDet (prefixColsRect B k1 hk) ≤
      ((1 / (δ - 1 / 4) : ℚ) : ℝ) ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) *
        sublatticeDet B ^ ((k1 : ℝ) / k) := by
  have hαQ : (0 : ℚ) ≤ 1 / (δ - 1 / 4) := by
    apply div_nonneg (by norm_num)
    linarith
  have hrat : ∀ i j : ℕ, i ≤ j → j < k →
      gR B i ≤ (1 / (δ - 1 / 4)) ^ (j - i) * gR B j := by
    intro i j hij hjk
    have hik : i < k := Nat.lt_of_le_of_lt hij hjk
    rw [gR_of_lt B hik, gR_of_lt B hjk]
    exact gsNormSq_ratio B hδ hL (l := ⟨i, hik⟩) (j := ⟨j, hjk⟩) hij
  obtain ⟨E, hE, hQ⟩ := prefix_ratio (1 / (δ - 1 / 4)) hαQ (gR B) (gR_nonneg B) k hrat k1
    (k - k1) (by omega)
  have ek : k1 + (k - k1) = k := by omega
  rw [ek, prod_gR_prefix B hk, prod_gR_full B] at hQ
  have hR : (((((prefixColsRect B k1 hk)ᵀ * prefixColsRect B k1 hk).det : ℤ) : ℝ)) ^ k ≤
      ((1 / (δ - 1 / 4) : ℚ) : ℝ) ^ E * ((((Bᵀ * B).det : ℤ) : ℝ)) ^ k1 := by
    have h2 := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast] using h2
  have hfr_pref := fullRank_prefixColsRect B hL.fullRank hk
  have hd_sq : sublatticeDet (prefixColsRect B k1 hk) ^ 2 =
      ((((prefixColsRect B k1 hk)ᵀ * prefixColsRect B k1 hk).det : ℤ) : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hfr_pref.le)
  have hD_sq : sublatticeDet B ^ 2 = (((Bᵀ * B).det : ℤ) : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hL.fullRank.le)
  rw [ek] at hE
  refine root_le_of_pow_le_sqrt (sublatticeDet_nonneg _) (sublatticeDet_nonneg _)
    (Rat.cast_nonneg.mpr hαQ) (by omega) (by omega) hk hE ?_
  rw [hd_sq, hD_sq]
  exact hR

/-- `SublatticeSpec`-friendly corollary of `isLLLReduced_prefix_det`. -/
theorem isLLLReduced_prefix_sublatticeSpec {δ : ℚ} {n k k1 bout : ℕ}
    (B : Matrix (Fin n) (Fin k) ℤ) (hδ : (1 : ℚ) / 4 < δ) (hL : IsLLLReduced δ B)
    (hk1 : 1 ≤ k1) (hk : k1 ≤ k) (hfit : EntriesFitRect bout (prefixColsRect B k1 hk)) :
    SublatticeSpec
      (((1 / (δ - 1 / 4) : ℚ) : ℝ) ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4))
      bout B (prefixColsRect B k1 hk) :=
  ⟨prefixColsRect_sublatticeOf B hk,
   fullRank_prefixColsRect B hL.fullRank hk,
   isLLLReduced_prefix_det B hδ hL hk1 hk,
   hfit⟩

/-! ## 4. Bridge from square row-basis `LLLRedRow` to `IsLLLReduced` on the transpose -/

open HermiteSVP.Gen

/-- Rows of `B_row` are columns of `(Matrix.of B_row).transpose`, so `Gen.bStar` matches `gsVec`. -/
theorem bStar_eq_gsVec {k : ℕ} (B_row : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B_row).det ≠ 0) :
    ∀ (j : ℕ) (hj : j < k),
      bStar B_row j hj = gsVec (Matrix.of B_row).transpose j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [bStar, gsVec, dif_pos hj]
    funext r
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : l.val < k := Nat.lt_trans l.isLt hj
    have hih : bStar B_row l.val hl = gsVec (Matrix.of B_row).transpose l.val :=
      ih l.val l.isLt hl
    have hpos : 0 < gsDot (bStar B_row l.val hl) (bStar B_row l.val hl) :=
      (bStar_props B_row hdet l.val hl).2.1
    have hne : dotQ (gsVec (Matrix.of B_row).transpose l.val)
        (gsVec (Matrix.of B_row).transpose l.val) ≠ 0 := by
      rw [← hih]
      exact hpos.ne'
    rw [if_neg hne, ← hih]
    rfl

theorem gsNormSq_transpose_eq {k : ℕ} (B_row : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B_row).det ≠ 0) (j : Fin k) :
    gsNormSq (Matrix.of B_row).transpose j = gsSqQ B_row j.val j.isLt := by
  unfold gsNormSq gsSqQ
  rw [← bStar_eq_gsVec B_row hdet j.val j.isLt]
  rfl

theorem gsMu_transpose_eq {k : ℕ} (B_row : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B_row).det ≠ 0) (i j : Fin k) :
    gsMu (Matrix.of B_row).transpose i j = gsMuQ B_row i.val j.val i.isLt j.isLt := by
  unfold gsMu gsMuQ
  rw [gsNormSq_transpose_eq B_row hdet j]
  have hpos : 0 < gsSqQ B_row j.val j.isLt := (bStar_props B_row hdet j.val j.isLt).2.1
  rw [if_neg hpos.ne', ← bStar_eq_gsVec B_row hdet j.val j.isLt]
  rfl

/-- Bridge from square row-basis `LLLRedRow` to rectangular column-basis `IsLLLReduced`.
`LLLRedRow.hred` only assumes adjacent size reduction (`j = i - 1`), so `hredAll` supplies
the remaining pairs `j < i` required by `IsLLLReduced.sizeReduced`. -/
theorem isLLLReduced_of_LLLRedRow {k dn dd : ℕ} (B_row : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B_row).det ≠ 0) (hL : LLLRedRow dn dd B_row)
    (hredAll : ∀ (i j : ℕ), j < i → i < k →
      2 * |minorB (gramMat B_row) j i j| ≤ bD (gramMat B_row) (j + 1)) :
    IsLLLReduced ((dn : ℚ) / (dd : ℚ)) (Matrix.of B_row).transpose where
  fullRank := by
    rw [fullRank_iff_det_ne_zero, Matrix.det_transpose]
    exact hdet
  sizeReduced := by
    intro i j hji
    rw [gsMu_transpose_eq B_row hdet i j]
    have hbd_pos : (0 : ℚ) < (bD (gramMat B_row) (j.val + 1) : ℚ) := by
      exact_mod_cast bD_gram_pos B_row hdet (Nat.succ_le_of_lt j.isLt)
    have hmin := minorB_eq_bD_mul_gsMuQ B_row hdet j.isLt i.isLt (Nat.le_of_lt hji)
    have hredQ : (2 : ℚ) * |(minorB (gramMat B_row) j.val i.val j.val : ℚ)| ≤
        (bD (gramMat B_row) (j.val + 1) : ℚ) := by
      exact_mod_cast hredAll i.val j.val hji i.isLt
    rw [hmin, abs_mul, abs_of_pos hbd_pos] at hredQ
    have h2 : (2 : ℚ) * |gsMuQ B_row i.val j.val i.isLt j.isLt| ≤ 1 := by
      nlinarith
    linarith
  lovasz := by
    intro i hi
    have hik : i < k := Nat.lt_of_succ_lt hi
    rw [gsNormSq_transpose_eq B_row hdet ⟨i, hik⟩,
      gsNormSq_transpose_eq B_row hdet ⟨i + 1, hi⟩,
      gsMu_transpose_eq B_row hdet ⟨i + 1, hi⟩ ⟨i, hik⟩]
    let G := gramMat B_row
    have hd_i : (0 : ℚ) < (bD G i : ℚ) := by
      exact_mod_cast bD_gram_pos B_row hdet (Nat.le_of_lt hik)
    have hd_ip1 : (0 : ℚ) < (bD G (i + 1) : ℚ) := by
      exact_mod_cast bD_gram_pos B_row hdet (Nat.le_of_lt hi)
    have hdenQ : (0 : ℚ) < (dd : ℚ) := by exact_mod_cast hL.hden
    have hlov_i := hL.hlov (i + 1) (by omega) hi
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub] at hlov_i
    have hlovQ : (dn : ℚ) * (bD G (i + 1) : ℚ) ^ 2 -
        (dd : ℚ) * (minorB G i (i + 1) i : ℚ) ^ 2 ≤
        (dd : ℚ) * ((bD G (i + 2) : ℚ) * (bD G i : ℚ)) := by
      exact_mod_cast hlov_i
    have hmin := minorB_eq_bD_mul_gsMuQ B_row hdet hik hi (Nat.le_succ i)
    rw [gsSqQ_eq_bD_div B_row hdet hik, gsSqQ_eq_bD_div B_row hdet hi]
    have hmu_sq : (gsMuQ B_row (i + 1) i hi hik) ^ 2 * ((bD G (i + 1) : ℚ) / (bD G i : ℚ)) =
        (minorB G i (i + 1) i : ℚ) ^ 2 / ((bD G (i + 1) : ℚ) * (bD G i : ℚ)) := by
      rw [hmin]
      have hne_i : (bD G i : ℚ) ≠ 0 := hd_i.ne'
      have hne_ip1 : (bD G (i + 1) : ℚ) ≠ 0 := hd_ip1.ne'
      field_simp [hne_i, hne_ip1]
      ring
    rw [hmu_sq]
    have hkey : ((dn : ℚ) / (dd : ℚ)) * ((bD G (i + 1) : ℚ) / (bD G i : ℚ)) ≤
        ((bD G (i + 2) : ℚ) / (bD G (i + 1) : ℚ)) +
          (minorB G i (i + 1) i : ℚ) ^ 2 / ((bD G (i + 1) : ℚ) * (bD G i : ℚ)) := by
      have hpos : (0 : ℚ) < (dd : ℚ) * ((bD G (i + 1) : ℚ) * (bD G i : ℚ)) :=
        mul_pos hdenQ (mul_pos hd_ip1 hd_i)
      have hlhs : ((dn : ℚ) / (dd : ℚ)) * ((bD G (i + 1) : ℚ) / (bD G i : ℚ)) =
          ((dn : ℚ) * (bD G (i + 1) : ℚ) ^ 2) / ((dd : ℚ) * ((bD G (i + 1) : ℚ) * (bD G i : ℚ))) := by
        field_simp
      have hrhs : ((bD G (i + 2) : ℚ) / (bD G (i + 1) : ℚ)) +
          (minorB G i (i + 1) i : ℚ) ^ 2 / ((bD G (i + 1) : ℚ) * (bD G i : ℚ)) =
          ((dd : ℚ) * ((bD G (i + 2) : ℚ) * (bD G i : ℚ)) +
            (dd : ℚ) * (minorB G i (i + 1) i : ℚ) ^ 2) /
          ((dd : ℚ) * ((bD G (i + 1) : ℚ) * (bD G i : ℚ))) := by
        field_simp
      rw [hlhs, hrhs]
      apply div_le_div_of_nonneg_right _ hpos.le
      linarith
    exact hkey

end HermiteSVP.Compose
