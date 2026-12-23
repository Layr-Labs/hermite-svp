import Submission.LLLMathGen2
import Submission.LLLReduced
import Submission.IntervalCompose

/-!
# Dual Bareiss tables: exact unitriangular inverse of the Gram–Schmidt coefficients

Row-basis convention of `Submission.LLLMathGen2` (`gramMat`, `bD`, `minorB`, `gsMuQ`, `gsSqQ`).

## Contents (this file, Part A — Sections 1 and 4 of the DP-tree plan)

1. `gsU B` (unit upper triangular, `gsU B j r = μ_{r j}` for `j < r`), `gsV B := (gsU B)⁻¹`,
   `gsU_mul_gsV : gsU B * gsV B = 1`, and the Nat-indexed column recursion
   `gsVn_rec : gsVn j i = - ∑_{r ∈ (j, i]} μ_{r j} * gsVn r i` (so `gsV` entries on a window
   `[a, c)` only depend on `μ` on that window).
2. Exact integrality (Cramer) `bD G i * gsVn j i ∈ ℤ`, and the Bareiss-style integer table
   `dualMinorN B j i` (exact division recursion) with `dualMinorN j i = bD G i * gsVn j i`.
3. Size bound under size reduction `|μ| ≤ 1/2`:
   `|gsVn j i| ≤ (1/2) (3/2)^(i-j-1)` and `|dualMinorN j i| ≤ (1/2) (3/2)^(i-j-1) * bD G i`
   (hence `< 146 * bD G i` for `i - j ≤ 15`).
4. Reversed-dual Lovász ratio (`dual_ratio`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.DualBareiss

open HermiteSVP.Gen

section Core

variable {k : ℕ}

/-- `ℕ`-indexed Gram–Schmidt coefficient (`0` out of range). -/
noncomputable def muN (B : Fin k → Fin k → ℤ) (i j : ℕ) : ℚ :=
  if h : i < k ∧ j < k then gsMuQ B i j h.1 h.2 else 0

/-- `ℕ`-indexed Gram–Schmidt vector entry (`0` out of range). -/
noncomputable def bsN (B : Fin k → Fin k → ℤ) (l : ℕ) (r : Fin k) : ℚ :=
  if h : l < k then bStar B l h r else 0

/-- Unit upper triangular matrix with `U j r = μ_{r j}` for `j < r`. -/
noncomputable def gsU (B : Fin k → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun j r =>
    if j.val < r.val then muN B r.val j.val else if j.val = r.val then 1 else 0

/-- Exact inverse of `gsU B`. -/
noncomputable def gsV (B : Fin k → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ := (gsU B)⁻¹

/-- `ℕ`-indexed entries of `gsV B` (`0` out of range). -/
noncomputable def gsVn (B : Fin k → Fin k → ℤ) (j i : ℕ) : ℚ :=
  if h : j < k ∧ i < k then gsV B ⟨j, h.1⟩ ⟨i, h.2⟩ else 0

theorem gsU_upper (B : Fin k → Fin k → ℤ) : (gsU B).IsUpperTriangular := by
  intro i j hij
  have hij' : j.val < i.val := hij
  simp [gsU, show ¬ i < j by exact not_lt.mpr hij'.le, show ¬ i.val = j.val by omega]

theorem gsU_det (B : Fin k → Fin k → ℤ) : (gsU B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (gsU_upper B)]
  exact Finset.prod_eq_one fun i _ => by simp [gsU]

theorem gsU_isUnit (B : Fin k → Fin k → ℤ) : IsUnit (gsU B).det := by
  rw [gsU_det]; exact isUnit_one

theorem gsU_mul_gsV (B : Fin k → Fin k → ℤ) : gsU B * gsV B = 1 :=
  Matrix.mul_nonsing_inv (gsU B) (gsU_isUnit B)

theorem gsV_mul_gsU (B : Fin k → Fin k → ℤ) : gsV B * gsU B = 1 :=
  Matrix.nonsing_inv_mul (gsU B) (gsU_isUnit B)

theorem gsV_upper (B : Fin k → Fin k → ℤ) : (gsV B).IsUpperTriangular := by
  haveI : Invertible (gsU B) := Matrix.invertibleOfIsUnitDet _ (gsU_isUnit B)
  exact Matrix.blockTriangular_inv_of_blockTriangular (M := gsU B) (b := id) (gsU_upper B)

theorem gsVn_eq_zero_of_gt (B : Fin k → Fin k → ℤ) {i j : ℕ} (hij : i < j) :
    gsVn B j i = 0 := by
  unfold gsVn
  by_cases h : j < k ∧ i < k
  · rw [dif_pos h]
    exact gsV_upper B (show (⟨i, h.2⟩ : Fin k) < ⟨j, h.1⟩ from hij)
  · rw [dif_neg h]

/-- Column identity `(U V)_{j i} = δ_{j i}` in `ℕ`-indexed form, for `j ≤ i < k`. -/
theorem sum_U_V (B : Fin k → Fin k → ℤ) {j i : ℕ} (hj : j < k) (hi : i < k) (hji : j ≤ i) :
    gsVn B j i + ∑ r ∈ Finset.Ico (j + 1) (i + 1), muN B r j * gsVn B r i =
      if j = i then 1 else 0 := by
  have h := congrFun (congrFun (gsU_mul_gsV B) ⟨j, hj⟩) ⟨i, hi⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℚ, F = fun n =>
      (if j < n then muN B n j else if j = n then 1 else 0) * gsVn B n i := ⟨_, rfl⟩
  have h1 : ∑ r : Fin k, gsU B ⟨j, hj⟩ r * gsV B r ⟨i, hi⟩ = ∑ n ∈ Finset.range k, F n := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hv : gsVn B r.val i = gsV B r ⟨i, hi⟩ := by
      rw [gsVn, dif_pos ⟨r.isLt, hi⟩]
    simp only [hF, gsU, Matrix.of_apply, hv]
  have h2 : ∑ n ∈ Finset.Ico j (i + 1), F n = ∑ n ∈ Finset.range k, F n := by
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro n hn hn'
      have hnk : n < k := Finset.mem_range.mp hn
      have hcase : n < j ∨ i < n := by
        simp only [Finset.mem_Ico] at hn'
        omega
      rcases hcase with hc | hc
      · simp [hF, show ¬ j < n by omega, show ¬ j = n by omega]
      · simp [hF, gsVn_eq_zero_of_gt B hc]
  have hFj : F j = gsVn B j i := by simp [hF]
  have hFs : ∑ r ∈ Finset.Ico (j + 1) (i + 1), F r =
      ∑ r ∈ Finset.Ico (j + 1) (i + 1), muN B r j * gsVn B r i := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_Ico.mp hr).1
    simp [hF, show j < r by omega]
  have hrhs : (if (⟨j, hj⟩ : Fin k) = ⟨i, hi⟩ then (1 : ℚ) else 0) = if j = i then 1 else 0 := by
    simp
  rw [h1, ← h2, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < i + 1), hFj, hFs, hrhs] at h
  exact h

theorem gsVn_self (B : Fin k → Fin k → ℤ) {i : ℕ} (hi : i < k) : gsVn B i i = 1 := by
  have h := sum_U_V B hi hi le_rfl
  simpa using h

/-- Column recursion for the inverse: for `j < i < k`,
`gsVn j i = - ∑_{r ∈ (j, i]} μ_{r j} * gsVn r i`. -/
theorem gsVn_rec (B : Fin k → Fin k → ℤ) {j i : ℕ} (hji : j < i) (hi : i < k) :
    gsVn B j i = -∑ r ∈ Finset.Ico (j + 1) (i + 1), muN B r j * gsVn B r i := by
  have h := sum_U_V B (lt_trans hji hi) hi hji.le
  have hne : ¬ (j = i) := by omega
  simp only [hne, ↓reduceIte] at h
  linarith

end Core

/-! ### Geometric sums and the size bound under `|μ| ≤ 1/2` -/

section Bound

variable {k : ℕ}

theorem geom_aux (i : ℕ) : ∀ (n j : ℕ), i = j + 1 + n →
    ∑ r ∈ Finset.Ico (j + 1) i, (1 / 2 : ℚ) * (3 / 2) ^ (i - r - 1) = (3 / 2) ^ n - 1 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    subst hj
    simp
  | succ n ih =>
    intro j hj
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j + 1 < i)]
    have h1 : i - (j + 1) - 1 = n := by omega
    have h2 := ih (j + 1) (by omega)
    rw [h1, h2, pow_succ]
    ring

/-- Size bound: if `|μ_{r j}| ≤ 1/2` for all `j < r < c`, then for `j < i < c`,
`|gsVn j i| ≤ (1/2) (3/2)^(i-j-1)`. -/
theorem gsVn_bound (B : Fin k → Fin k → ℤ) {c : ℕ} (hc : c ≤ k)
    (hμ : ∀ r j : ℕ, r < c → j < r → |muN B r j| ≤ 1 / 2) :
    ∀ n j i : ℕ, i = j + 1 + n → i < c → |gsVn B j i| ≤ (1 / 2 : ℚ) * (3 / 2) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j i hi hic
    have hik : i < k := lt_of_lt_of_le hic hc
    have hrec := gsVn_rec B (j := j) (i := i) (by omega) hik
    rw [Finset.sum_Ico_succ_top (by omega : j + 1 ≤ i)] at hrec
    rw [hrec, abs_neg]
    have hterm : ∀ r ∈ Finset.Ico (j + 1) i,
        |muN B r j * gsVn B r i| ≤ (1 / 2 : ℚ) * ((1 / 2) * (3 / 2) ^ (i - r - 1)) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
      rw [abs_mul]
      have hm : |muN B r j| ≤ 1 / 2 := hμ r j (by omega) (by omega)
      have hv : |gsVn B r i| ≤ (1 / 2 : ℚ) * (3 / 2) ^ (i - r - 1) :=
        ih (i - r - 1) (by omega) r i (by omega) hic
      exact mul_le_mul hm hv (abs_nonneg _) (by norm_num)
    have htop : |muN B i j * gsVn B i i| ≤ 1 / 2 := by
      rw [gsVn_self B hik, mul_one]
      exact hμ i j hic (by omega)
    have hsum : |∑ r ∈ Finset.Ico (j + 1) i, muN B r j * gsVn B r i| ≤
        ∑ r ∈ Finset.Ico (j + 1) i, (1 / 2 : ℚ) * ((1 / 2) * (3 / 2) ^ (i - r - 1)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    have hgeom := geom_aux i n j hi
    have hfac : ∑ r ∈ Finset.Ico (j + 1) i, (1 / 2 : ℚ) * ((1 / 2) * (3 / 2) ^ (i - r - 1)) =
        (1 / 2 : ℚ) * ((3 / 2) ^ n - 1) := by
      rw [← hgeom, Finset.mul_sum]
    have htri := abs_add_le (∑ r ∈ Finset.Ico (j + 1) i, muN B r j * gsVn B r i)
      (muN B i j * gsVn B i i)
    rw [hfac] at hsum
    linarith

/-- Numeric corollary: if the window is shorter than `16`, `|gsVn j i| < 146`. -/
theorem gsVn_bound_146 (B : Fin k → Fin k → ℤ) {c : ℕ} (hc : c ≤ k)
    (hμ : ∀ r j : ℕ, r < c → j < r → |muN B r j| ≤ 1 / 2) {j i : ℕ}
    (hji : j < i) (hic : i < c) (hd : i - j ≤ 15) : |gsVn B j i| ≤ 146 := by
  have h := gsVn_bound B hc hμ (i - j - 1) j i (by omega) hic
  have hpow : (3 / 2 : ℚ) ^ (i - j - 1) ≤ (3 / 2) ^ 14 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : (1 / 2 : ℚ) * (3 / 2) ^ 14 ≤ 146 := by norm_num
  calc |gsVn B j i| ≤ (1 / 2 : ℚ) * (3 / 2) ^ (i - j - 1) := h
    _ ≤ (1 / 2 : ℚ) * (3 / 2) ^ 14 := by linarith
    _ ≤ 146 := hnum

end Bound

/-! ### Integrality (Cramer) and the exact-division integer table -/

section Integral

variable {k : ℕ}

/-- `ℕ`-indexed Gram entries over `ℚ` (`0` out of range). -/
noncomputable def gN (B : Fin k → Fin k → ℤ) (l n : ℕ) : ℚ :=
  if h : l < k ∧ n < k then ((gramMat B ⟨l, h.1⟩ ⟨n, h.2⟩ : ℤ) : ℚ) else 0

/-- Leading `i × i` Gram block. -/
def gramLead (B : Fin k → Fin k → ℤ) {i : ℕ} (hi : i < k) : Matrix (Fin i) (Fin i) ℤ :=
  Matrix.of fun a b => gramMat B ⟨a.val, lt_trans a.isLt hi⟩ ⟨b.val, lt_trans b.isLt hi⟩

theorem bD_eq_det_gramLead (B : Fin k → Fin k → ℤ) {i : ℕ} (hi : i < k) :
    bD (gramMat B) i = (gramLead B hi).det := by
  unfold bD gramLead
  rw [dif_pos hi.le]

/-- `B = Uᵀ B*` row by row. -/
theorem bq_eq (B : Fin k → Fin k → ℤ) (a r : Fin k) :
    (B a r : ℚ) = ∑ l : Fin k, gsU B l a * bStar B l.val l.isLt r := by
  have hrow : (B a r : ℚ) = bStar B a.val a.isLt r +
      ∑ l : Fin a.val, gsMuQ B a.val l.val a.isLt (lt_trans l.isLt a.isLt) *
        bStar B l.val (lt_trans l.isLt a.isLt) r := row_eq_bStar_sum B a.isLt r
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℚ, F = fun n =>
      (if n < a.val then muN B a.val n else if n = a.val then 1 else 0) * bsN B n r :=
    ⟨_, rfl⟩
  have h1 : ∑ l : Fin k, gsU B l a * bStar B l.val l.isLt r = ∑ n ∈ Finset.range k, F n := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hb : bsN B l.val r = bStar B l.val l.isLt r := by
      rw [bsN, dif_pos l.isLt]
    simp only [hF, gsU, Matrix.of_apply, hb]
  have h2 : ∑ n ∈ Finset.range k, F n = ∑ n ∈ Finset.range (a.val + 1), F n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_range] at hn ⊢
      omega
    · intro n hn hn'
      simp only [Finset.mem_range] at hn hn'
      simp [hF, show ¬ n < a.val by omega, show ¬ n = a.val by omega]
  have hFa : F a.val = bStar B a.val a.isLt r := by
    simp [hF, bsN, a.isLt]
  have h4 : ∑ n ∈ Finset.range a.val, F n =
      ∑ l : Fin a.val, gsMuQ B a.val l.val a.isLt (lt_trans l.isLt a.isLt) *
        bStar B l.val (lt_trans l.isLt a.isLt) r := by
    rw [← Fin.sum_univ_eq_sum_range F a.val]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl := l.isLt
    have hlk : l.val < k := lt_trans hl a.isLt
    simp [hF, muN, bsN, hl, hlk, a.isLt]
  rw [hrow, h1, h2, Finset.sum_range_succ, hFa, h4]
  ring

/-- `B* = Vᵀ B`: `b*_i = ∑_j V_{j i} b_j`. -/
theorem bStar_eq_V_sum (B : Fin k → Fin k → ℤ) {i : ℕ} (hi : i < k) (r : Fin k) :
    bStar B i hi r = ∑ j : Fin k, gsV B j ⟨i, hi⟩ * (B j r : ℚ) := by
  have hA : (Matrix.of fun a r => (B a r : ℚ)) =
      (gsU B)ᵀ * Matrix.of fun l r => bStar B l.val l.isLt r := by
    ext a r
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact bq_eq B a r
  have hB : (Matrix.of fun l r => bStar B l.val l.isLt r) =
      (gsV B)ᵀ * Matrix.of fun a r => (B a r : ℚ) := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.transpose_mul, gsU_mul_gsV, Matrix.transpose_one,
      Matrix.one_mul]
  have h := congrFun (congrFun hB ⟨i, hi⟩) r
  simpa [Matrix.mul_apply] using h

/-- `b_l ⟂ b*_i` for `l < i`. -/
theorem row_dot_bStar (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) (l : Fin k) (hl : l.val < i) :
    ∑ r : Fin k, (B l r : ℚ) * bStar B i hi r = 0 := by
  have hexp : ∀ r : Fin k, (B l r : ℚ) * bStar B i hi r =
      ∑ m : Fin k, gsU B m l * (bStar B m.val m.isLt r * bStar B i hi r) := by
    intro r
    rw [bq_eq B l r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.mul_sum]
  rcases le_or_gt m.val l.val with hm | hm
  · have horth := (bStar_props B hdet i hi).1 m.val (by omega)
    have hz : ∑ r : Fin k, bStar B m.val m.isLt r * bStar B i hi r = 0 := by
      have e : ∑ r : Fin k, bStar B m.val m.isLt r * bStar B i hi r =
          gsDot (bStar B i hi) (bStar B m.val m.isLt) := by
        unfold gsDot
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [e]
      exact horth
    rw [hz, mul_zero]
  · have hz : gsU B m l = 0 := by
      simp [gsU, show ¬ m < l by exact not_lt.mpr (Nat.le_of_lt hm), show ¬ m.val = l.val by omega]
    rw [hz, zero_mul]

/-- `∑_j V_{j i} G_{l j} = 0` for `l < i`. -/
theorem dual_orth (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) (l : Fin k) (hl : l.val < i) :
    ∑ j : Fin k, gsV B j ⟨i, hi⟩ * ((gramMat B l j : ℤ) : ℚ) = 0 := by
  calc ∑ j : Fin k, gsV B j ⟨i, hi⟩ * ((gramMat B l j : ℤ) : ℚ)
      = ∑ r : Fin k, (B l r : ℚ) * ∑ j : Fin k, gsV B j ⟨i, hi⟩ * (B j r : ℚ) := by
        simp only [gramMat, Matrix.of_apply]
        push_cast
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r : Fin k, (B l r : ℚ) * bStar B i hi r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [bStar_eq_V_sum B hi r]
    _ = 0 := row_dot_bStar B hdet hi l hl

/-- The Cramer system in `ℕ`-indexed form: for `l < i < k`,
`∑_{n < i} G_{l n} V_{n i} = - G_{l i}`. -/
theorem dual_system (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) {l : ℕ} (hl : l < i) :
    ∑ n ∈ Finset.range i, gN B l n * gsVn B n i = - gN B l i := by
  have hlk : l < k := lt_trans hl hi
  have h2 := dual_orth B hdet hi ⟨l, hlk⟩ hl
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℚ, F = fun n => gsVn B n i * gN B l n := ⟨_, rfl⟩
  have h3 : ∑ j : Fin k, gsV B j ⟨i, hi⟩ * ((gramMat B ⟨l, hlk⟩ j : ℤ) : ℚ) =
      ∑ n ∈ Finset.range k, F n := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : gsVn B j.val i = gsV B j ⟨i, hi⟩ := by
      rw [gsVn, dif_pos ⟨j.isLt, hi⟩]
    have e2 : gN B l j.val = ((gramMat B ⟨l, hlk⟩ j : ℤ) : ℚ) := by
      rw [gN, dif_pos ⟨hlk, j.isLt⟩]
    simp only [hF]
    rw [e1, e2]
  have h4 : ∑ n ∈ Finset.range k, F n = ∑ n ∈ Finset.range (i + 1), F n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_range] at hn ⊢
      omega
    · intro n hn hn'
      simp only [Finset.mem_range] at hn hn'
      simp [hF, gsVn_eq_zero_of_gt B (show i < n by omega)]
  have hFi : F i = gN B l i := by simp [hF, gsVn_self B hi]
  have h5 : ∑ n ∈ Finset.range i, F n = ∑ n ∈ Finset.range i, gN B l n * gsVn B n i :=
    Finset.sum_congr rfl fun n _ => by simp only [hF]; ring
  rw [h3, h4, Finset.sum_range_succ, hFi, h5] at h2
  linarith

/-- Cramer: `bD G i * V_{j i} ∈ ℤ` for `j < i < k`. -/
theorem bD_mul_gsVn_int_lt (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {j i : ℕ} (hji : j < i) (hi : i < k) :
    ∃ z : ℤ, (bD (gramMat B) i : ℚ) * gsVn B j i = z := by
  obtain ⟨Gi, hGi⟩ : ∃ G : Matrix (Fin i) (Fin i) ℤ, G = gramLead B hi := ⟨_, rfl⟩
  have hGe : ∀ l m : Fin i, Gi l m =
      gramMat B ⟨l.val, lt_trans l.isLt hi⟩ ⟨m.val, lt_trans m.isLt hi⟩ := by
    intro l m
    subst hGi
    rfl
  have hbd : (bD (gramMat B) i : ℚ) = (Gi.det : ℚ) := by
    rw [bD_eq_det_gramLead B hi, hGi]
  have hAG : ∀ a m : Fin i, ∑ l : Fin i, ((Gi.adjugate) a l : ℚ) * (Gi l m : ℚ) =
      if a = m then (Gi.det : ℚ) else 0 := by
    intro a m
    have h := congrFun (congrFun (Matrix.adjugate_mul Gi) a) m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
    by_cases ham : a = m
    · rw [if_pos ham, smul_eq_mul, mul_one] at h
      rw [if_pos ham]
      exact_mod_cast h
    · rw [if_neg ham, smul_zero] at h
      rw [if_neg ham]
      exact_mod_cast h
  have hsys : ∀ l : Fin i, ∑ m : Fin i, (Gi l m : ℚ) * gsVn B m.val i = - gN B l.val i := by
    intro l
    have h := dual_system B hdet hi l.isLt
    rw [← h, ← Fin.sum_univ_eq_sum_range (fun n => gN B l.val n * gsVn B n i) i]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : gN B l.val m.val = (Gi l m : ℚ) := by
      rw [gN, dif_pos ⟨lt_trans l.isLt hi, lt_trans m.isLt hi⟩, hGe l m]
    rw [e]
  have hx : ∀ a : Fin i, (bD (gramMat B) i : ℚ) * gsVn B a.val i =
      ∑ l : Fin i, ((Gi.adjugate) a l : ℚ) * (- gN B l.val i) := by
    intro a
    have e1 : ∑ l : Fin i, ((Gi.adjugate) a l : ℚ) * (- gN B l.val i) =
        ∑ l : Fin i, ((Gi.adjugate) a l : ℚ) * ∑ m : Fin i, (Gi l m : ℚ) * gsVn B m.val i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsys l]
    rw [e1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ m : Fin i, ∑ l : Fin i, ((Gi.adjugate) a l : ℚ) * ((Gi l m : ℚ) * gsVn B m.val i) =
        (if a = m then (Gi.det : ℚ) else 0) * gsVn B m.val i := by
      intro m
      rw [← hAG a m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [e2]
    rw [hbd]
    simp [ite_mul]
  refine ⟨∑ l : Fin i, Gi.adjugate ⟨j, hji⟩ l *
    (- gramMat B ⟨l.val, lt_trans l.isLt hi⟩ ⟨i, hi⟩), ?_⟩
  have hxj : (bD (gramMat B) i : ℚ) * gsVn B j i =
      ∑ l : Fin i, ((Gi.adjugate) ⟨j, hji⟩ l : ℚ) * (- gN B l.val i) := hx ⟨j, hji⟩
  rw [hxj]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gN, dif_pos ⟨lt_trans l.isLt hi, hi⟩]

theorem bD_mul_gsVn_int (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {j i : ℕ} (hi : i < k) :
    ∃ z : ℤ, (bD (gramMat B) i : ℚ) * gsVn B j i = z := by
  rcases lt_trichotomy j i with h | h | h
  · exact bD_mul_gsVn_int_lt B hdet h hi
  · refine ⟨bD (gramMat B) i, ?_⟩
    rw [h, gsVn_self B hi, mul_one]
  · exact ⟨0, by rw [gsVn_eq_zero_of_gt B h]; simp⟩

/-- Bareiss-style integer table for the dual (fuelled, exact division by `bD G (j + 1)`):
`N_{i,i} = d_i`, `N_{j,i} = (- ∑_{r ∈ (j, i]} minorB G j r j * N_{r,i}) / d_{j+1}`. -/
def dualMinorF (B : Fin k → Fin k → ℤ) (i : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = i then bD (gramMat B) i else 0
  | d + 1, j =>
    if j < i then
      (-∑ r ∈ Finset.Ico (j + 1) (i + 1), minorB (gramMat B) j r j * dualMinorF B i d r) /
        bD (gramMat B) (j + 1)
    else if j = i then bD (gramMat B) i else 0

/-- Integer dual table `dualMinorN B j i` (`= d_i * V_{j i}`). -/
def dualMinorN (B : Fin k → Fin k → ℤ) (j i : ℕ) : ℤ := dualMinorF B i (i + 1) j

theorem dualMinorF_cast (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) :
    ∀ d j : ℕ, i - j ≤ d →
      ((dualMinorF B i d j : ℤ) : ℚ) = (bD (gramMat B) i : ℚ) * gsVn B j i := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hij : i ≤ j := by omega
    rcases eq_or_lt_of_le hij with h | h
    · subst h
      simp [dualMinorF, gsVn_self B hi]
    · simp [dualMinorF, show j ≠ i by omega, gsVn_eq_zero_of_gt B h]
  | succ d ih =>
    intro j hj
    by_cases hlt : j < i
    · have hk1 : bD (gramMat B) (j + 1) ≠ 0 := (bD_gram_pos B hdet (by omega)).ne'
      obtain ⟨z, hz⟩ := bD_mul_gsVn_int_lt B hdet hlt hi
      have hS : (-∑ r ∈ Finset.Ico (j + 1) (i + 1),
          minorB (gramMat B) j r j * dualMinorF B i d r) = bD (gramMat B) (j + 1) * z := by
        have e : ∀ r ∈ Finset.Ico (j + 1) (i + 1),
            ((minorB (gramMat B) j r j : ℤ) : ℚ) * ((dualMinorF B i d r : ℤ) : ℚ) =
              (bD (gramMat B) (j + 1) : ℚ) * (bD (gramMat B) i : ℚ) *
                (muN B r j * gsVn B r i) := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
          have hrk : r < k := by omega
          rw [ih r (by omega),
            minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hrk (by omega : j ≤ r)]
          have hm : muN B r j = gsMuQ B r j hrk (by omega) := by
            rw [muN, dif_pos ⟨hrk, by omega⟩]
          rw [hm]
          ring
        have hq : (((-∑ r ∈ Finset.Ico (j + 1) (i + 1),
            minorB (gramMat B) j r j * dualMinorF B i d r : ℤ)) : ℚ) =
            (((bD (gramMat B) (j + 1) * z : ℤ)) : ℚ) := by
          push_cast
          rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hz, gsVn_rec B hlt hi]
          ring
        exact_mod_cast hq
      have hdiv : (-∑ r ∈ Finset.Ico (j + 1) (i + 1),
          minorB (gramMat B) j r j * dualMinorF B i d r) / bD (gramMat B) (j + 1) = z := by
        rw [hS]
        exact Int.mul_ediv_cancel_left z hk1
      simp only [dualMinorF, hlt, ↓reduceIte]
      rw [hdiv, ← hz]
    · have hij : i ≤ j := not_lt.mp hlt
      rcases eq_or_lt_of_le hij with h | h
      · subst h
        simp [dualMinorF, gsVn_self B hi]
      · simp [dualMinorF, show ¬ j < i by omega, show j ≠ i by omega,
          gsVn_eq_zero_of_gt B h]

/-- **Integrality & exact division:** `dualMinorN j i = bD G i * V_{j i}`. -/
theorem dualMinorN_cast (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {j i : ℕ}
    (hi : i < k) :
    ((dualMinorN B j i : ℤ) : ℚ) = (bD (gramMat B) i : ℚ) * gsVn B j i :=
  dualMinorF_cast B hdet hi (i + 1) j (by omega)

theorem dualMinorN_self (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) : dualMinorN B i i = bD (gramMat B) i := by
  have h := dualMinorN_cast B hdet (j := i) hi
  rw [gsVn_self B hi, mul_one] at h
  exact_mod_cast h

/-- **Size bound under LLL size reduction:** `|dualMinorN j i| ≤ (1/2)(3/2)^(i-j-1) * bD G i`. -/
theorem dualMinorN_abs_le (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {c : ℕ} (hc : c ≤ k) (hμ : ∀ r j : ℕ, r < c → j < r → |muN B r j| ≤ 1 / 2)
    {j i : ℕ} (hji : j < i) (hic : i < c) :
    |((dualMinorN B j i : ℤ) : ℚ)| ≤ (1 / 2 : ℚ) * (3 / 2) ^ (i - j - 1) *
      (bD (gramMat B) i : ℚ) := by
  have hik : i < k := lt_of_lt_of_le hic hc
  have hpos : (0 : ℚ) < (bD (gramMat B) i : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega : i ≤ k)
  rw [dualMinorN_cast B hdet hik, abs_mul, abs_of_pos hpos]
  calc (bD (gramMat B) i : ℚ) * |gsVn B j i|
      ≤ (bD (gramMat B) i : ℚ) * ((1 / 2 : ℚ) * (3 / 2) ^ (i - j - 1)) :=
        mul_le_mul_of_nonneg_left (gsVn_bound B hc hμ (i - j - 1) j i (by omega) hic) hpos.le
    _ = (1 / 2 : ℚ) * (3 / 2) ^ (i - j - 1) * (bD (gramMat B) i : ℚ) := by ring

/-- For `i - j ≤ 15`: `|dualMinorN j i| ≤ 146 * bD G i`. -/
theorem dualMinorN_abs_le_146 (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {c : ℕ} (hc : c ≤ k) (hμ : ∀ r j : ℕ, r < c → j < r → |muN B r j| ≤ 1 / 2)
    {j i : ℕ} (hji : j < i) (hic : i < c) (hd : i - j ≤ 15) :
    |((dualMinorN B j i : ℤ) : ℚ)| ≤ 146 * (bD (gramMat B) i : ℚ) := by
  have hik : i < k := lt_of_lt_of_le hic hc
  have hpos : (0 : ℚ) < (bD (gramMat B) i : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega : i ≤ k)
  rw [dualMinorN_cast B hdet hik, abs_mul, abs_of_pos hpos]
  calc (bD (gramMat B) i : ℚ) * |gsVn B j i| ≤ (bD (gramMat B) i : ℚ) * 146 :=
        mul_le_mul_of_nonneg_left (gsVn_bound_146 B hc hμ hji hic hd) hpos.le
    _ = 146 * (bD (gramMat B) i : ℚ) := mul_comm _ _

end Integral

/-! ### Reversed-dual Lovász ratio (Section 4) -/

section Ratio

/-- Generic reversal lemma: if `g i ≤ ρ^(j-i) * g j` for `a ≤ i < j < c` (all `g > 0` on the
window), then the reversed inverses `dg s = (g (c - 1 - s))⁻¹` satisfy
`dg s ≤ ρ^(t-s) * dg t` for `s < t < c - a`. -/
theorem dual_ratio (g : ℕ → ℚ) (ρ : ℚ) {a c : ℕ}
    (hpos : ∀ i, a ≤ i → i < c → 0 < g i)
    (h : ∀ i j, a ≤ i → i < j → j < c → g i ≤ ρ ^ (j - i) * g j) :
    ∀ s t, s < t → t < c - a → (g (c - 1 - s))⁻¹ ≤ ρ ^ (t - s) * (g (c - 1 - t))⁻¹ := by
  intro s t hst htc
  have hp : 0 < g (c - 1 - t) := hpos _ (by omega) (by omega)
  have hq : 0 < g (c - 1 - s) := hpos _ (by omega) (by omega)
  have hmain := h (c - 1 - t) (c - 1 - s) (by omega) (by omega) (by omega)
  have hexp : c - 1 - s - (c - 1 - t) = t - s := by omega
  rw [hexp] at hmain
  have hstep : g (c - 1 - t) * (g (c - 1 - s))⁻¹ ≤ ρ ^ (t - s) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hq]
    exact hmain
  calc (g (c - 1 - s))⁻¹
      = (g (c - 1 - t))⁻¹ * (g (c - 1 - t) * (g (c - 1 - s))⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ ≤ (g (c - 1 - t))⁻¹ * ρ ^ (t - s) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hp.le)
    _ = ρ ^ (t - s) * (g (c - 1 - t))⁻¹ := mul_comm _ _

variable {k : ℕ}

/-- `ℕ`-indexed squared Gram–Schmidt norms. -/
noncomputable def gsSqN (B : Fin k → Fin k → ℤ) (i : ℕ) : ℚ :=
  if h : i < k then gsSqQ B i h else 0

/-- Reversed dual norms `dualGsSqQ B a c s := (gsSqQ B (c - 1 - s))⁻¹`. -/
noncomputable def dualGsSqQ (B : Fin k → Fin k → ℤ) (c s : ℕ) : ℚ :=
  (gsSqN B (c - 1 - s))⁻¹

theorem gsSqN_pos (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) : 0 < gsSqN B i := by
  rw [gsSqN, dif_pos hi]
  exact (bStar_props B hdet i hi).2.1

/-- Primal Lovász ratio on `[a, c)` gives the reversed-dual ratio. -/
theorem dualGsSqQ_ratio (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) (ρ : ℚ)
    {a c : ℕ} (hc : c ≤ k)
    (h : ∀ i j, a ≤ i → i < j → j < c → gsSqN B i ≤ ρ ^ (j - i) * gsSqN B j) :
    ∀ s t, s < t → t < c - a → dualGsSqQ B c s ≤ ρ ^ (t - s) * dualGsSqQ B c t :=
  dual_ratio (gsSqN B) ρ (a := a) (c := c)
    (fun i _ hic => gsSqN_pos B hdet (lt_of_lt_of_le hic hc)) h

end Ratio

end HermiteSVP.DualBareiss
