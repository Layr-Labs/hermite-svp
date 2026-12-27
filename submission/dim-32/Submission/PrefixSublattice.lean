import Submission.LLLMathGen2
import Submission.Blichfeldt1914
import Submission.SublatticeCompose
import Mathlib.Tactic

/-!
# LLL-prefix sublattice: determinant bound, Blichfeldt short vector, Hermite bridge

Everything is for a **square integer row basis** `B : Fin k → Fin k → Int` (rows are the
lattice basis, the convention of `Gen.gramMat`, `Gen.bD`, `Gen.bStar`, `Gen.gsSqQ`) with
`(Matrix.of B).det ≠ 0`, `(δ_num / δ_den)`-LLL reduced in the exact Bareiss-minor form used by
`Gen.lll_lovasz_chain` (`LLLRedRow dn dd B`); `99/100` is `LLLRedRow 99 100 B`
(`LLLRedRow.of_99`).  `α = alphaQ dn dd = 4 dd / (4 dn - dd)` (`= 50/37` for `99/100`),
i.e. `α = 1 / (δ - 1/4)`.

## Main statements

1. `lll_prefix_det_bound_Q`   : `∃ E, 2E = k1 (k-k1) k ∧ (d²)^k ≤ α^E * D^k1` in `ℚ`, where
   `d² = bD G k1` (squared covolume of the first `k1` rows) and `D = bD G k = det(B)²`.
2. `lll_prefix_det_bound_real` : `(d²)^(1/k1) ≤ α^((k-k1)/2) * |det B|^(2/k)`.
   `lll_prefix_covol_le`     : `d ≤ α^(k1 (k-k1) / 4) * |det B|^(k1/k)` (`d = √(bD G k1)`).
3. `prefix_short_vector_of_hermite` (any Hermite-type constant `C` for dimension `k1`) and
   `prefix_short_vector_blichfeldt` (`C = hermiteC k1 = (2/π) Γ(k1/2+2)^(2/k1)`):
   a nonzero `x : Fin k1 → ℤ` with `‖Σ_{i<k1} x_i b_i‖² ≤ C * (bD G k1)^(1/k1)`.
4. `hermite_short_vector_of_prefix_lll` : combined, ends in `HermiteShortVector a b basis v`
   (column basis `basis`, `SameRowLat (fun i j => basis j i) B`) provided
   `hermiteC k1 * α^((k-k1)/2) ≤ (a/b)^2`.
5. `prefix_sublatticeSpec` : `SublatticeSpec γ bout basis (prefixCols B k1 hk)` with
   `γ = α^(k1 (k-k1)/4)` (plugs into `HermiteSVP.Compose.SublatticeAlgo`).

NOT done: a *rectangular* `IsLLLReduced δ` on `Matrix (Fin n) (Fin k) ℤ` (needs Gram–Schmidt
theory for non-square bases; the existing `Gen.*` GS library is square-only).  Everything here
is stated for the square row-basis Bareiss form, which is what `RiscvMain` has available.
-/

namespace HermiteSVP.Compose

open HermiteSVP.Gen
open scoped BigOperators Matrix

/-! ## 0. Generic helpers -/

/-- Sum over `Fin k` of a function vanishing at indices `≥ k1` = sum over the prefix `Fin k1`. -/
theorem sum_fin_prefix {k k1 : ℕ} (hk : k1 ≤ k) (F : Fin k → ℚ)
    (hz : ∀ j : Fin k, k1 ≤ j.val → F j = 0) :
    ∑ j : Fin k, F j = ∑ i : Fin k1, F (Fin.castLE hk i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_add]
  have h2 : ∑ i : Fin m, F (Fin.natAdd k1 i) = 0 :=
    Finset.sum_eq_zero fun i _ => hz _ (by show k1 ≤ k1 + i.val; omega)
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- `x ^ (2/n) = (x^2) ^ (1/n)` for `x ≥ 0`. -/
theorem rpow_two_div {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((2 : ℝ) / (n : ℝ)) = (x ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem rpow_pow_eq' {x : ℝ} (hx : 0 ≤ x) (r s : ℝ) (n : ℕ) (h : r * (n : ℝ) = s) :
    (x ^ r) ^ n = x ^ s := by
  rw [← Real.rpow_mul_natCast hx, h]

theorem rpow_pow_eq_nat {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (n m : ℕ) (h : r * (n : ℝ) = (m : ℝ)) :
    (x ^ r) ^ n = x ^ m := by
  rw [rpow_pow_eq' hx r (m : ℝ) n h, Real.rpow_natCast]

/-! ## 1. Pure rational/real sequence lemmas -/

/-- If `g i ≤ α^(j-i) g j` for `i < j`, then the product over the first `c ≤ j` terms is at most
`α^T g j ^ c` where `2T + c² = 2jc + c`. -/
theorem pair_prod (α : ℚ) (hα : 0 ≤ α) (g : ℕ → ℚ) (hg0 : ∀ i, 0 ≤ g i) (j : ℕ)
    (hg : ∀ i, i < j → g i ≤ α ^ (j - i) * g j) :
    ∀ c : ℕ, c ≤ j → ∃ T : ℕ, 2 * T + c * c = 2 * j * c + c ∧
      ∏ i ∈ Finset.range c, g i ≤ α ^ T * g j ^ c := by
  intro c
  induction c with
  | zero => intro _; exact ⟨0, by simp, by simp⟩
  | succ c ih =>
    intro hc
    obtain ⟨T, hT, hP⟩ := ih (by omega)
    refine ⟨T + (j - c), ?_, ?_⟩
    · obtain ⟨d, hd⟩ : ∃ d, j = c + d := ⟨j - c, by omega⟩
      have hjc : j - c = d := by omega
      rw [hjc]
      subst hd
      nlinarith [hT]
    · calc ∏ i ∈ Finset.range (c + 1), g i = (∏ i ∈ Finset.range c, g i) * g c :=
            Finset.prod_range_succ _ _
        _ ≤ (α ^ T * g j ^ c) * (α ^ (j - c) * g j) :=
            mul_le_mul hP (hg c (by omega)) (hg0 c)
              (mul_nonneg (pow_nonneg hα _) (pow_nonneg (hg0 j) _))
        _ = α ^ (T + (j - c)) * g j ^ (c + 1) := by ring

/-- Prefix/total product comparison: for `k1 + m ≤ N`,
`(∏_{i<k1} g i)^(k1+m) ≤ α^E (∏_{i<k1+m} g i)^k1` with `2E = k1 m (k1+m)`. -/
theorem prefix_ratio (α : ℚ) (hα : 0 ≤ α) (g : ℕ → ℚ) (hg0 : ∀ i, 0 ≤ g i) (N : ℕ)
    (hg : ∀ i j : ℕ, i ≤ j → j < N → g i ≤ α ^ (j - i) * g j) (k1 : ℕ) :
    ∀ m : ℕ, k1 + m ≤ N → ∃ E : ℕ, 2 * E = k1 * m * (k1 + m) ∧
      (∏ i ∈ Finset.range k1, g i) ^ (k1 + m) ≤
        α ^ E * (∏ i ∈ Finset.range (k1 + m), g i) ^ k1 := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨E, hE, hI⟩ := ih (by omega)
    obtain ⟨T, hT, hP⟩ := pair_prod α hα g hg0 (k1 + m)
      (fun i hi => hg i (k1 + m) hi.le (by omega)) k1 (by omega)
    refine ⟨E + T, ?_, ?_⟩
    · nlinarith [hE, hT]
    · have e : k1 + (m + 1) = k1 + m + 1 := by omega
      rw [e]
      calc (∏ i ∈ Finset.range k1, g i) ^ (k1 + m + 1)
          = (∏ i ∈ Finset.range k1, g i) ^ (k1 + m) * (∏ i ∈ Finset.range k1, g i) :=
            pow_succ _ _
        _ ≤ (α ^ E * (∏ i ∈ Finset.range (k1 + m), g i) ^ k1) * (α ^ T * g (k1 + m) ^ k1) :=
            mul_le_mul hI hP (Finset.prod_nonneg fun i _ => hg0 i)
              (mul_nonneg (pow_nonneg hα _)
                (pow_nonneg (Finset.prod_nonneg fun i _ => hg0 i) _))
        _ = α ^ (E + T) * ((∏ i ∈ Finset.range (k1 + m), g i) * g (k1 + m)) ^ k1 := by ring
        _ = α ^ (E + T) * (∏ i ∈ Finset.range (k1 + m + 1), g i) ^ k1 := by
            rw [Finset.prod_range_succ]

/-! ## 2. LLL hypotheses and the prefix determinant bound -/

/-- `(dn/dn)`-LLL reducedness in the exact Bareiss-minor form of `Gen.lll_lovasz_chain`
(size reduction `hred`, Lovász condition `hlov`, `1/4 < dn/dd`). -/
structure LLLRedRow {k : ℕ} (dn dd : ℕ) (B : Fin k → Fin k → Int) : Prop where
  hden : 0 < dd
  hdel : dd < 4 * dn
  hred : ∀ i : ℕ, 1 ≤ i → i < k →
    2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i
  hlov : ∀ i : ℕ, 1 ≤ i → i < k →
    (dn : Int) * bD (gramMat B) i ^ 2 - (dd : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
      (dd : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))

/-- `α = 4 dd / (4 dn - dd) = 1 / (δ - 1/4)`, `δ = dn/dd`. -/
def alphaQ (dn dd : ℕ) : ℚ := (4 * dd : ℚ) / (4 * dn - dd : ℚ)

theorem alphaQ_nonneg {dn dd : ℕ} (hdel : dd < 4 * dn) : 0 ≤ alphaQ dn dd := by
  unfold alphaQ
  apply div_nonneg (by positivity)
  have : (dd : ℚ) < 4 * dn := by exact_mod_cast hdel
  linarith

theorem alphaQ_99 : alphaQ 99 100 = (50 : ℚ) / 37 := by
  unfold alphaQ
  norm_num

/-- The `99/100` instance, from the hypotheses of `Gen.gsSqQ_ratio_99` (stated for all `a < k`). -/
theorem LLLRedRow.of_99 {k : ℕ} {B : Fin k → Fin k → Int}
    (hred : ∀ a : ℕ, 1 ≤ a → a < k →
      2 * |minorB (gramMat B) (a - 1) a (a - 1)| ≤ bD (gramMat B) a)
    (hlov : ∀ a : ℕ, 1 ≤ a → a < k →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1))) :
    LLLRedRow 99 100 B :=
  ⟨by decide, by decide, hred, hlov⟩

/-- `gsSqQ` extended to all `ℕ` indices (value `1` outside range). -/
noncomputable def gF {k : ℕ} (B : Fin k → Fin k → Int) (i : ℕ) : ℚ :=
  if h : i < k then gsSqQ B i h else 1

theorem gF_of_lt {k : ℕ} (B : Fin k → Fin k → Int) {i : ℕ} (h : i < k) :
    gF B i = gsSqQ B i h := by
  unfold gF
  exact dif_pos h

theorem gF_nonneg {k : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) (i : ℕ) :
    0 ≤ gF B i := by
  by_cases h : i < k
  · rw [gF_of_lt B h]
    exact (bStar_props B hdet i h).2.1.le
  · have : gF B i = 1 := by
      unfold gF
      exact dif_neg h
    rw [this]
    exact zero_le_one

theorem prod_gF {k : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) {m : ℕ}
    (hm : m ≤ k) : ∏ i ∈ Finset.range m, gF B i = (bD (gramMat B) m : ℚ) := by
  have h := Fin.prod_univ_eq_prod_range (gF B) m
  rw [← h, bD_eq_prod_gsSqQ B hdet hm]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hl : l.val < k := by omega
  exact gF_of_lt B hl

theorem gF_ratio {k : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {dn dd : ℕ} (h : LLLRedRow dn dd B) :
    ∀ i j : ℕ, i ≤ j → j < k → gF B i ≤ alphaQ dn dd ^ (j - i) * gF B j := by
  intro i j hij hjk
  have hik : i < k := by omega
  rw [gF_of_lt B hik, gF_of_lt B hjk]
  exact lll_lovasz_chain B hdet h.hden h.hdel h.hred h.hlov hij hjk

/-- **(1) Prefix determinant bound over `ℚ`.**  For an LLL-reduced row basis and `k1 ≤ k`:
`(bD G k1)^k ≤ α^E * (bD G k)^k1` with `2E = k1 (k - k1) k`. -/
theorem lll_prefix_det_bound_Q {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {dn dd : ℕ} (h : LLLRedRow dn dd B) {k1 : ℕ} (hk : k1 ≤ k) :
    ∃ E : ℕ, 2 * E = k1 * (k - k1) * k ∧
      (bD (gramMat B) k1 : ℚ) ^ k ≤ alphaQ dn dd ^ E * (bD (gramMat B) k : ℚ) ^ k1 := by
  have hα : 0 ≤ alphaQ dn dd := alphaQ_nonneg h.hdel
  obtain ⟨E, hE, hI⟩ := prefix_ratio (alphaQ dn dd) hα (gF B) (gF_nonneg B hdet) k
    (gF_ratio B hdet h) k1 (k - k1) (by omega)
  have e : k1 + (k - k1) = k := by omega
  rw [e] at hE hI
  rw [prod_gF B hdet hk, prod_gF B hdet le_rfl] at hI
  exact ⟨E, hE, hI⟩

theorem gramMat_eq_mul {k : ℕ} (B : Fin k → Fin k → Int) :
    gramMat B = Matrix.of B * (Matrix.of B)ᵀ := by
  ext i j
  simp only [gramMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem bD_full_eq {k : ℕ} (B : Fin k → Fin k → Int) :
    bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
  rw [bD_self, gramMat_eq_mul, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Real-valued version of `lll_prefix_det_bound_Q`. -/
theorem lll_prefix_det_bound_R {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {dn dd : ℕ} (h : LLLRedRow dn dd B) {k1 : ℕ} (hk : k1 ≤ k) :
    ∃ E : ℕ, 2 * E = k1 * (k - k1) * k ∧
      ((bD (gramMat B) k1 : ℤ) : ℝ) ^ k ≤
        ((alphaQ dn dd : ℚ) : ℝ) ^ E * ((bD (gramMat B) k : ℤ) : ℝ) ^ k1 := by
  obtain ⟨E, hE, hQ⟩ := lll_prefix_det_bound_Q B hdet h hk
  refine ⟨E, hE, ?_⟩
  first
    | exact_mod_cast hQ
    | (have h2 := (Rat.cast_le (K := ℝ)).mpr hQ
       push_cast at h2
       exact h2)

/-- Root extraction: `X^k ≤ a^E Y^k1` with `2E = k1 (k-k1) k` gives
`X^(1/k1) ≤ a^((k-k1)/2) Y^(1/k)`. -/
theorem root_le_of_pow_le {X Y a : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    {k k1 E : ℕ} (hk : 0 < k) (hk1 : 0 < k1) (hkk : k1 ≤ k)
    (hE : 2 * E = k1 * (k - k1) * k) (h : X ^ k ≤ a ^ E * Y ^ k1) :
    X ^ ((1 : ℝ) / k1) ≤ a ^ (((k : ℝ) - k1) / 2) * Y ^ ((1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1' : (k1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1.ne'
  have hEr : (2 : ℝ) * E = k1 * ((k : ℝ) - k1) * k := by
    have h0 := congrArg (Nat.cast : ℕ → ℝ) hE
    push_cast [Nat.cast_sub hkk] at h0
    linarith
  have e1 : (1 : ℝ) / k1 * ((k * k1 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_mul, one_div, mul_comm (k : ℝ) (k1 : ℝ), ← mul_assoc,
      inv_mul_cancel₀ hk1', one_mul]
  have e2 : ((k : ℝ) - k1) / 2 * ((k * k1 : ℕ) : ℝ) = (E : ℝ) := by
    rw [Nat.cast_mul]
    first
      | linarith [hEr]
      | nlinarith [hEr]
  have e3 : (1 : ℝ) / k * ((k * k1 : ℕ) : ℝ) = (k1 : ℝ) := by
    rw [Nat.cast_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]
  have hLpow : (X ^ ((1 : ℝ) / k1)) ^ (k * k1) = X ^ k := rpow_pow_eq_nat hX _ _ _ e1
  have hRpow : (a ^ (((k : ℝ) - k1) / 2) * Y ^ ((1 : ℝ) / k)) ^ (k * k1) = a ^ E * Y ^ k1 := by
    rw [mul_pow, rpow_pow_eq_nat ha _ _ _ e2, rpow_pow_eq_nat hY _ _ _ e3]
  have hn : k * k1 ≠ 0 := mul_ne_zero hk.ne' hk1.ne'
  have hL0 : 0 ≤ X ^ ((1 : ℝ) / k1) := Real.rpow_nonneg hX _
  have hR0 : 0 ≤ a ^ (((k : ℝ) - k1) / 2) * Y ^ ((1 : ℝ) / k) :=
    mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hY _)
  refine (pow_le_pow_iff_left₀ hL0 hR0 hn).1 ?_
  rw [hLpow, hRpow]
  exact h

/-- Root extraction for the covolume `d`: `(d²)^k ≤ a^E (D²)^k1` gives
`d ≤ a^(k1 (k-k1)/4) D^(k1/k)`. -/
theorem root_le_of_pow_le_sqrt {d D a : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (ha : 0 ≤ a)
    {k k1 E : ℕ} (hk : 0 < k) (hk1 : 0 < k1) (hkk : k1 ≤ k)
    (hE : 2 * E = k1 * (k - k1) * k) (h : (d ^ 2) ^ k ≤ a ^ E * (D ^ 2) ^ k1) :
    d ≤ a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) * D ^ ((k1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hEr : (2 : ℝ) * E = k1 * ((k : ℝ) - k1) * k := by
    have h0 := congrArg (Nat.cast : ℕ → ℝ) hE
    push_cast [Nat.cast_sub hkk] at h0
    linarith
  have e1 : ((k1 : ℝ) * ((k : ℝ) - k1) / 4) * (k : ℝ) = (E : ℝ) / 2 := by
    first
      | linarith [hEr]
      | nlinarith [hEr]
  have e2 : (k1 : ℝ) / k * (k : ℝ) = (k1 : ℝ) := by
    field_simp
  have hT0 : 0 ≤ a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) * D ^ ((k1 : ℝ) / k) :=
    mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hD _)
  have hTk : (a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) * D ^ ((k1 : ℝ) / k)) ^ k =
      a ^ ((E : ℝ) / 2) * D ^ k1 := by
    have h1 : (a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4)) ^ k = a ^ ((E : ℝ) / 2) :=
      rpow_pow_eq' ha _ _ k e1
    have h2 : (D ^ ((k1 : ℝ) / k)) ^ k = D ^ k1 := rpow_pow_eq_nat hD _ k k1 e2
    rw [mul_pow, h1, h2]
  have e4 : (E : ℝ) / 2 * ((2 : ℕ) : ℝ) = (E : ℝ) := by
    push_cast
    ring
  have hsq2 : ((a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) * D ^ ((k1 : ℝ) / k)) ^ k) ^ 2 =
      a ^ E * (D ^ 2) ^ k1 := by
    rw [hTk, mul_pow, rpow_pow_eq_nat ha ((E : ℝ) / 2) 2 E e4]
    ring
  have hsq : (d ^ k) ^ 2 ≤
      ((a ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) * D ^ ((k1 : ℝ) / k)) ^ k) ^ 2 := by
    rw [hsq2]
    calc (d ^ k) ^ 2 = (d ^ 2) ^ k := by ring
      _ ≤ a ^ E * (D ^ 2) ^ k1 := h
  have h1 := (pow_le_pow_iff_left₀ (pow_nonneg hd k) (pow_nonneg hT0 k) two_ne_zero).1 hsq
  exact (pow_le_pow_iff_left₀ hd hT0 hk.ne').1 h1

theorem bD_prefix_pos_real {k : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m : ℕ} (hm : m ≤ k) : (0 : ℝ) < ((bD (gramMat B) m : ℤ) : ℝ) := by
  exact_mod_cast bD_gram_pos B hdet hm

/-- **(2) Real prefix bound.**
`(bD G k1)^(1/k1) ≤ α^((k-k1)/2) * |det B|^(2/k)`. -/
theorem lll_prefix_det_bound_real {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {dn dd : ℕ} (h : LLLRedRow dn dd B) {k1 : ℕ}
    (hk1 : 1 ≤ k1) (hk : k1 ≤ k) :
    ((bD (gramMat B) k1 : ℤ) : ℝ) ^ ((1 : ℝ) / k1) ≤
      ((alphaQ dn dd : ℚ) : ℝ) ^ (((k : ℝ) - k1) / 2) *
        |((Matrix.of B).det : ℝ)| ^ ((2 : ℝ) / k) := by
  obtain ⟨E, hE, hR⟩ := lll_prefix_det_bound_R B hdet h hk
  have hX : (0 : ℝ) ≤ ((bD (gramMat B) k1 : ℤ) : ℝ) := (bD_prefix_pos_real B hdet hk).le
  have hY : (0 : ℝ) ≤ ((bD (gramMat B) k : ℤ) : ℝ) := (bD_prefix_pos_real B hdet le_rfl).le
  have ha : (0 : ℝ) ≤ ((alphaQ dn dd : ℚ) : ℝ) := Rat.cast_nonneg.mpr (alphaQ_nonneg h.hdel)
  have key := root_le_of_pow_le hX hY ha (by omega) (by omega) hk hE hR
  have hYd : ((bD (gramMat B) k : ℤ) : ℝ) = ((Matrix.of B).det : ℝ) ^ 2 := by
    rw [bD_full_eq, Int.cast_pow]
  have hY2 : ((bD (gramMat B) k : ℤ) : ℝ) ^ ((1 : ℝ) / k) =
      |((Matrix.of B).det : ℝ)| ^ ((2 : ℝ) / k) := by
    rw [hYd, ← sq_abs]
    exact (rpow_two_div (abs_nonneg _) k).symm
  rw [hY2] at key
  exact key

/-- **(2') Covolume form.**  With `d = √(bD G k1)` the covolume of the first `k1` rows:
`d ≤ α^(k1 (k-k1)/4) * |det B|^(k1/k)`. -/
theorem lll_prefix_covol_le {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {dn dd : ℕ} (h : LLLRedRow dn dd B) {k1 : ℕ}
    (hk1 : 1 ≤ k1) (hk : k1 ≤ k) :
    Real.sqrt ((bD (gramMat B) k1 : ℤ) : ℝ) ≤
      ((alphaQ dn dd : ℚ) : ℝ) ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4) *
        |((Matrix.of B).det : ℝ)| ^ ((k1 : ℝ) / k) := by
  obtain ⟨E, hE, hR⟩ := lll_prefix_det_bound_R B hdet h hk
  have hX : (0 : ℝ) ≤ ((bD (gramMat B) k1 : ℤ) : ℝ) := (bD_prefix_pos_real B hdet hk).le
  have ha : (0 : ℝ) ≤ ((alphaQ dn dd : ℚ) : ℝ) := Rat.cast_nonneg.mpr (alphaQ_nonneg h.hdel)
  have hYd : ((bD (gramMat B) k : ℤ) : ℝ) = ((Matrix.of B).det : ℝ) ^ 2 := by
    rw [bD_full_eq, Int.cast_pow]
  have h1 : (Real.sqrt ((bD (gramMat B) k1 : ℤ) : ℝ)) ^ 2 = ((bD (gramMat B) k1 : ℤ) : ℝ) :=
    Real.sq_sqrt hX
  have h2 : |((Matrix.of B).det : ℝ)| ^ 2 = ((bD (gramMat B) k : ℤ) : ℝ) := by
    rw [sq_abs, hYd]
  refine root_le_of_pow_le_sqrt (Real.sqrt_nonneg _) (abs_nonneg _) ha (by omega) (by omega)
    hk hE ?_
  rw [h1, h2]
  exact hR

/-! ## 3. Gram–Schmidt upper-triangular matrix of the prefix and Blichfeldt -/

/-- Squared Gram–Schmidt norms of the first `k1` rows. -/
noncomputable def gq {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) (i : Fin k1) : ℚ :=
  gsSqQ B i.val (lt_of_lt_of_le i.isLt hk)

/-- Gram–Schmidt coefficients `μ_{j,i}` of the first `k1` rows. -/
noncomputable def mq {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) (j i : Fin k1) : ℚ :=
  gsMuQ B j.val i.val (lt_of_lt_of_le j.isLt hk) (lt_of_lt_of_le i.isLt hk)

/-- Coefficient `x_i + Σ_{j>i} x_j μ_{j,i}` along `b*_i`. -/
noncomputable def Tc {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) (x : Fin k1 → ℤ)
    (i : Fin k1) : ℚ :=
  (x i : ℚ) + ∑ j : Fin k1, if i < j then (x j : ℚ) * mq B hk j i else 0

/-- Extension by zero of a coefficient vector on the first `k1` rows to all `k` rows. -/
def extZ {k k1 : ℕ} (x : Fin k1 → ℤ) : Fin k → ℤ :=
  fun t => if h : t.val < k1 then x ⟨t.val, h⟩ else 0

theorem extZ_ge {k k1 : ℕ} (x : Fin k1 → ℤ) {t : Fin k} (h : k1 ≤ t.val) : extZ x t = 0 := by
  have h' : ¬ t.val < k1 := by omega
  unfold extZ
  exact dif_neg h'

theorem extZ_castLE {k k1 : ℕ} (x : Fin k1 → ℤ) (hk : k1 ≤ k) (i : Fin k1) :
    extZ x (Fin.castLE hk i) = x i := by
  unfold extZ
  exact dif_pos i.isLt

theorem extZ_ne_zero {k k1 : ℕ} {x : Fin k1 → ℤ} (hk : k1 ≤ k) (hx : x ≠ 0) :
    (extZ x : Fin k → ℤ) ≠ 0 := by
  intro h
  apply hx
  funext i
  have h1 := congrFun h (Fin.castLE hk i)
  rw [extZ_castLE] at h1
  exact h1

theorem gq_pos {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) (i : Fin k1) : 0 < gq B hk i :=
  (bStar_props B hdet i.val (lt_of_lt_of_le i.isLt hk)).2.1

/-- Inner `Ioi` sum of `qform_eq_sum_gs`, restricted to the prefix. -/
theorem inner_sum_eq {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) (x : Fin k1 → ℤ)
    (i : Fin k1) :
    ∑ t ∈ Finset.Ioi (Fin.castLE hk i), ((extZ x t : ℤ) : ℚ) *
        gsMuQ B t.val i.val t.isLt (lt_of_lt_of_le i.isLt hk) =
      ∑ j : Fin k1, if i < j then (x j : ℚ) * mq B hk j i else 0 := by
  have hI : Finset.Ioi (Fin.castLE hk i) =
      Finset.univ.filter (fun t : Fin k => Fin.castLE hk i < t) := by
    ext t
    simp
  rw [hI, Finset.sum_filter]
  refine (sum_fin_prefix hk _ ?_).trans ?_
  · intro t ht
    rw [extZ_ge x ht]
    simp
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hlt : Fin.castLE hk i < Fin.castLE hk s ↔ i < s := by
      first
        | exact Iff.rfl
        | simp [Fin.lt_def]
    have hx : extZ x (Fin.castLE hk s) = x s := extZ_castLE x hk s
    by_cases h : i < s
    · rw [if_pos (hlt.2 h), if_pos h, hx]
      rfl
    · rw [if_neg (fun h' => h (hlt.1 h')), if_neg h]

/-- Prefix quadratic form in Gram–Schmidt coordinates:
`qform G (extZ x) = Σ_{i<k1} ‖b*_i‖² (x_i + Σ_{j>i, j<k1} x_j μ_{j,i})²`. -/
theorem qform_ext_eq {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) (x : Fin k1 → ℤ) :
    (qform (gramMat B) (extZ x) : ℚ) = ∑ i : Fin k1, gq B hk i * (Tc B hk x i) ^ 2 := by
  rw [qform_eq_sum_gs B hdet (extZ x)]
  refine (sum_fin_prefix hk _ ?_).trans ?_
  · intro j hj
    have hx0 : extZ x j = 0 := extZ_ge x hj
    have hsum : ∑ t ∈ Finset.Ioi j, ((extZ x t : ℤ) : ℚ) *
        gsMuQ B t.val j.val t.isLt j.isLt = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have htj : j < t := Finset.mem_Ioi.mp ht
      have hjt : k1 ≤ t.val := by
        have : j.val < t.val := htj
        omega
      rw [extZ_ge x hjt]
      simp
    rw [hx0, hsum]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : extZ x (Fin.castLE hk i) = x i := extZ_castLE x hk i
    have h2 := inner_sum_eq B hk x i
    show gsSqQ B i.val (lt_of_lt_of_le i.isLt hk) *
        (((extZ x (Fin.castLE hk i) : ℤ) : ℚ) +
          ∑ t ∈ Finset.Ioi (Fin.castLE hk i), ((extZ x t : ℤ) : ℚ) *
            gsMuQ B t.val i.val t.isLt (lt_of_lt_of_le i.isLt hk)) ^ 2 =
      gq B hk i * Tc B hk x i ^ 2
    rw [h1, h2]
    rfl

/-- The real upper-triangular matrix `A` with `Aᵀ A = Gram_{k1}`
(column `j` = coordinates of `b_j` in the orthonormal GS frame). -/
noncomputable def Amat {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) :
    Matrix (Fin k1) (Fin k1) ℝ :=
  Matrix.of fun i j =>
    if i = j then Real.sqrt ((gq B hk i : ℚ) : ℝ)
    else if i < j then Real.sqrt ((gq B hk i : ℚ) : ℝ) * ((mq B hk j i : ℚ) : ℝ)
    else 0

theorem Amat_mulVec {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) (x : Fin k1 → ℤ)
    (i : Fin k1) :
    (Amat B hk).mulVec (fun j => (x j : ℝ)) i =
      Real.sqrt ((gq B hk i : ℚ) : ℝ) * ((Tc B hk x i : ℚ) : ℝ) := by
  have hT : ((Tc B hk x i : ℚ) : ℝ) = (x i : ℝ) +
      ∑ j : Fin k1, (if i < j then (x j : ℝ) * ((mq B hk j i : ℚ) : ℝ) else 0) := by
    unfold Tc
    rw [Rat.cast_add, Rat.cast_intCast, Rat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [if_pos h, if_pos h, Rat.cast_mul, Rat.cast_intCast]
    · rw [if_neg h, if_neg h, Rat.cast_zero]
  have hA : ∀ j : Fin k1, (Amat B hk) i j * (x j : ℝ) =
      (if i = j then Real.sqrt ((gq B hk i : ℚ) : ℝ) * (x j : ℝ) else 0) +
      (if i < j then
        Real.sqrt ((gq B hk i : ℚ) : ℝ) * ((x j : ℝ) * ((mq B hk j i : ℚ) : ℝ)) else 0) := by
    intro j
    by_cases h1 : i = j
    · subst h1
      simp [Amat]
    · by_cases h2 : i < j
      · simp only [Amat, Matrix.of_apply, if_neg h1, if_pos h2]
        ring
      · simp only [Amat, Matrix.of_apply, if_neg h1, if_neg h2]
        ring
  have hmv : (Amat B hk).mulVec (fun j => (x j : ℝ)) i =
      ∑ j : Fin k1, (Amat B hk) i j * (x j : ℝ) := rfl
  rw [hT, hmv, Finset.sum_congr rfl (fun j _ => hA j), Finset.sum_add_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ i), mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_ite, mul_zero]

theorem Amat_det {k k1 : ℕ} (B : Fin k → Fin k → Int) (hk : k1 ≤ k) :
    (Amat B hk).det = ∏ i : Fin k1, Real.sqrt ((gq B hk i : ℚ) : ℝ) := by
  have hup : (Amat B hk).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    have h1 : i ≠ j := ne_of_gt hij'
    have h2 : ¬ i < j := not_lt.mpr hij'.le
    simp [Amat, h1, h2]
  rw [Matrix.det_of_isUpperTriangular hup]
  exact Finset.prod_congr rfl fun i _ => by simp [Amat]

theorem Amat_det_pos {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) : 0 < (Amat B hk).det := by
  rw [Amat_det]
  exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (Rat.cast_pos.mpr (gq_pos B hdet hk i))

theorem Amat_det_sq {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) : (Amat B hk).det ^ 2 = ((bD (gramMat B) k1 : ℤ) : ℝ) := by
  have hprodQ : ∏ i : Fin k1, gq B hk i = (bD (gramMat B) k1 : ℚ) :=
    (bD_eq_prod_gsSqQ B hdet hk).symm
  have hb : ((bD (gramMat B) k1 : ℤ) : ℝ) = ∏ i : Fin k1, ((gq B hk i : ℚ) : ℝ) := by
    have h3 : (((∏ i : Fin k1, gq B hk i : ℚ)) : ℝ) = (((bD (gramMat B) k1 : ℤ) : ℚ) : ℝ) := by
      rw [hprodQ]
    rw [Rat.cast_prod, Rat.cast_intCast] at h3
    exact h3.symm
  rw [Amat_det, sq, ← Finset.prod_mul_distrib, hb]
  exact Finset.prod_congr rfl fun i _ =>
    Real.mul_self_sqrt (Rat.cast_nonneg.mpr (gq_pos B hdet hk i).le)

theorem Amat_absdet_rpow {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) :
    |(Amat B hk).det| ^ ((2 : ℝ) / k1) = ((bD (gramMat B) k1 : ℤ) : ℝ) ^ ((1 : ℝ) / k1) := by
  have hpos := Amat_det_pos B hdet hk
  rw [abs_of_pos hpos, rpow_two_div hpos.le, Amat_det_sq B hdet hk]

/-- `qform G (extZ x)` equals `‖A x‖²`. -/
theorem qform_ext_eq_Asum {k k1 : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : k1 ≤ k) (x : Fin k1 → ℤ) :
    ((qform (gramMat B) (extZ x) : ℤ) : ℝ) =
      ∑ i : Fin k1, ((Amat B hk).mulVec (fun j => (x j : ℝ)) i) ^ 2 := by
  have h1 : ((qform (gramMat B) (extZ x) : ℤ) : ℝ) =
      (((qform (gramMat B) (extZ x) : ℤ) : ℚ) : ℝ) := (Rat.cast_intCast _).symm
  rw [h1, qform_ext_eq B hdet hk x, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Amat_mulVec, mul_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr (gq_pos B hdet hk i).le),
    Rat.cast_mul, Rat.cast_pow]

/-- Copy of `RiscvMain.qform_gramMat_eq_sqNorm` (that one is `private`). -/
theorem qform_eq_sqNorm {k : ℕ} (B : Fin k → Fin k → Int) (bx : Fin k → Int) :
    qform (gramMat B) bx = squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) := by
  unfold qform squaredNorm gramMat
  simp only [Matrix.of_apply]
  have hL : (∑ i : Fin k, ∑ j : Fin k, bx i * (∑ r : Fin k, B i r * B j r) * bx j) =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, bx i * (B i r * B j r) * bx j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- **(3) Short prefix vector from any Hermite-type bound for dimension `k1`.**
`hH` is the hypothesis "every full-rank real `k1×k1` matrix has a nonzero integer combination
of columns with squared norm `≤ C * |det|^(2/k1)`" (Blichfeldt gives it, see below; plug in
Cohn–Elkies-type constants the same way). -/
theorem prefix_short_vector_of_hermite {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {k1 : ℕ} (hk : k1 ≤ k) (C : ℝ)
    (hH : ∀ A : Matrix (Fin k1) (Fin k1) ℝ, A.det ≠ 0 → ∃ c : Fin k1 → ℤ, c ≠ 0 ∧
      ∑ i : Fin k1, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 ≤ C * |A.det| ^ ((2 : ℝ) / k1)) :
    ∃ x : Fin k1 → ℤ, x ≠ 0 ∧
      ((squaredNorm (fun r : Fin k => ∑ t : Fin k, extZ x t * B t r) : ℤ) : ℝ) ≤
        C * ((bD (gramMat B) k1 : ℤ) : ℝ) ^ ((1 : ℝ) / k1) := by
  obtain ⟨c, hc0, hcle⟩ := hH (Amat B hk) (Amat_det_pos B hdet hk).ne'
  refine ⟨c, hc0, ?_⟩
  rw [← qform_eq_sqNorm B (extZ c), qform_ext_eq_Asum B hdet hk c,
    ← Amat_absdet_rpow B hdet hk]
  exact hcle

/-- Blichfeldt's Hermite-type constant `(2/π) Γ(k1/2 + 2)^(2/k1)` (for `‖·‖²`). -/
noncomputable def hermiteC (k1 : ℕ) : ℝ :=
  (2 / Real.pi) * (Real.Gamma ((k1 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k1)

theorem hermiteC_nonneg (k1 : ℕ) : 0 ≤ hermiteC k1 := by
  unfold hermiteC
  have hG : 0 < Real.Gamma ((k1 : ℝ) / 2 + 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (Real.rpow_nonneg hG.le _)

/-- **(3, Blichfeldt)** nonzero `x` with `‖Σ_{i<k1} x_i b_i‖² ≤ hermiteC k1 * (bD G k1)^(1/k1)`.
Needs only `det B ≠ 0`, no reducedness. -/
theorem prefix_short_vector_blichfeldt {k : ℕ} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {k1 : ℕ} (hk1 : 1 ≤ k1) (hk : k1 ≤ k) :
    ∃ x : Fin k1 → ℤ, x ≠ 0 ∧
      ((squaredNorm (fun r : Fin k => ∑ t : Fin k, extZ x t * B t r) : ℤ) : ℝ) ≤
        hermiteC k1 * ((bD (gramMat B) k1 : ℤ) : ℝ) ^ ((1 : ℝ) / k1) := by
  refine prefix_short_vector_of_hermite B hdet hk (hermiteC k1) ?_
  intro A hA
  obtain ⟨c, hc, hle⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 A hA
  exact ⟨c, hc, hle⟩

/-! ## 4. Determinant of a row basis vs a column basis (`SameRowLat`) -/

/-- Copy of `RiscvMain.inLattice_of_sameRowLat` (that one is `private`). -/
theorem inLattice_of_sameRowLat' {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} {bx : Fin k → Int}
    (hlat : SameRowLat (fun i j => basis j i) B) :
    InLattice basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.1 j
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  choose C hC using hrow
  refine ⟨fun t => ∑ j : Fin k, bx j * C j t, fun r => ?_⟩
  calc ∑ j : Fin k, bx j * B j r
      = ∑ j : Fin k, bx j * ∑ t : Fin k, basis r t * C j t :=
        Finset.sum_congr rfl fun j _ => by rw [hC j r]
    _ = ∑ j : Fin k, ∑ t : Fin k, basis r t * (bx j * C j t) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin k, ∑ j : Fin k, basis r t * (bx j * C j t) := Finset.sum_comm
    _ = ∑ t : Fin k, basis r t * ∑ j : Fin k, bx j * C j t :=
        Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm

/-- `B` and `basisᵀ` generate the same lattice ⟹ same `|det|` (and `det B ≠ 0`). -/
theorem det_of_sameRowLat {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} (hdetb : basis.det ≠ 0)
    (hlat : SameRowLat (fun i j => basis j i) B) :
    (Matrix.of B).det ≠ 0 ∧ |(Matrix.of B).det| = |basis.det| := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.1 j
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  have hcol : ∀ i : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, basis r i = ∑ t : Fin k, c t * B t r :=
    fun i => hlat.2 i
  choose C hC using hrow
  choose D hD using hcol
  have h1 : (Matrix.of B)ᵀ = basis * (Matrix.of C)ᵀ := by
    ext r j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
    exact hC j r
  have h2 : basisᵀ = Matrix.of D * Matrix.of B := by
    ext i r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
    exact hD i r
  have e1 : (Matrix.of B).det = basis.det * (Matrix.of C).det := by
    rw [← Matrix.det_transpose (Matrix.of B), h1, Matrix.det_mul, Matrix.det_transpose]
  have e2 : basis.det = (Matrix.of D).det * (Matrix.of B).det := by
    rw [← Matrix.det_transpose basis, h2, Matrix.det_mul]
  have hB0 : (Matrix.of B).det ≠ 0 := by
    intro h0
    apply hdetb
    rw [e2, h0, mul_zero]
  refine ⟨hB0, ?_⟩
  have hprod : ((Matrix.of D).det * (Matrix.of C).det) * (Matrix.of B).det =
      1 * (Matrix.of B).det := by
    calc ((Matrix.of D).det * (Matrix.of C).det) * (Matrix.of B).det
        = ((Matrix.of D).det * (Matrix.of B).det) * (Matrix.of C).det := by ring
      _ = basis.det * (Matrix.of C).det := by rw [← e2]
      _ = (Matrix.of B).det := e1.symm
      _ = 1 * (Matrix.of B).det := (one_mul _).symm
  have hCD : (Matrix.of D).det * (Matrix.of C).det = 1 := mul_right_cancel₀ hB0 hprod
  have hCD' : (Matrix.of C).det * (Matrix.of D).det = 1 := by rw [mul_comm]; exact hCD
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hCD' with h | h
  · rw [e1, abs_mul, h]
    simp
  · rw [e1, abs_mul, h]
    simp

/-! ## 5. Final statements -/

/-- **(4) Prefix of an LLL-reduced basis gives a `HermiteShortVector`, for any Hermite-type
constant `C` for dimension `k1` (Cohn–Elkies plugs in here).**
`basis` is the challenge's column basis; `B` an LLL-reduced row basis of the same lattice. -/
theorem hermite_short_vector_of_prefix_lll_of_hermite {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} {dn dd : ℕ}
    (hdetb : basis.det ≠ 0) (hlat : SameRowLat (fun i j => basis j i) B)
    (hL : LLLRedRow dn dd B) {k1 : ℕ} (hk1 : 1 ≤ k1) (hk : k1 ≤ k) {a b : ℕ}
    (C : ℝ) (hC0 : 0 ≤ C)
    (hH : ∀ A : Matrix (Fin k1) (Fin k1) ℝ, A.det ≠ 0 → ∃ c : Fin k1 → ℤ, c ≠ 0 ∧
      ∑ i : Fin k1, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 ≤ C * |A.det| ^ ((2 : ℝ) / k1))
    (hab : C * ((alphaQ dn dd : ℚ) : ℝ) ^ (((k : ℝ) - k1) / 2) ≤
      ((a : ℝ) / (b : ℝ)) ^ 2) :
    ∃ v, HermiteShortVector a b basis v := by
  obtain ⟨hdetB, habs⟩ := det_of_sameRowLat hdetb hlat
  obtain ⟨x, hx0, hxle⟩ := prefix_short_vector_of_hermite B hdetB hk C hH
  have hbound := lll_prefix_det_bound_real B hdetB hL hk1 hk
  have habsR : (|basis.det| : ℝ) = |((Matrix.of B).det : ℝ)| := by
    exact_mod_cast habs.symm
  have hDt0 : (0 : ℝ) ≤ |((Matrix.of B).det : ℝ)| := abs_nonneg _
  have hD0 : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  refine ⟨fun r => ∑ t : Fin k, extZ x t * B t r, ?_,
    inLattice_of_sameRowLat' (bx := extZ x) hlat, ?_⟩
  · intro h0
    have hpos := qform_gram_pos B hdetB (extZ x) (extZ_ne_zero hk hx0)
    rw [qform_eq_sqNorm, h0] at hpos
    simp [squaredNorm] at hpos
  · unfold HermiteLengthBound
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsqr : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 = (|basis.det| : ℝ) ^ ((2 : ℝ) / k) :=
      rpow_pow_eq' hD0 _ _ 2 (by push_cast; ring)
    calc ((squaredNorm (fun r : Fin k => ∑ t : Fin k, extZ x t * B t r) : ℤ) : ℝ)
        ≤ C * ((bD (gramMat B) k1 : ℤ) : ℝ) ^ ((1 : ℝ) / k1) := hxle
      _ ≤ C * (((alphaQ dn dd : ℚ) : ℝ) ^ (((k : ℝ) - k1) / 2) *
            |((Matrix.of B).det : ℝ)| ^ ((2 : ℝ) / k)) :=
          mul_le_mul_of_nonneg_left hbound hC0
      _ = (C * ((alphaQ dn dd : ℚ) : ℝ) ^ (((k : ℝ) - k1) / 2)) *
            |((Matrix.of B).det : ℝ)| ^ ((2 : ℝ) / k) := by ring
      _ ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * |((Matrix.of B).det : ℝ)| ^ ((2 : ℝ) / k) :=
          mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hDt0 _)
      _ = ((a : ℝ) / (b : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
          rw [mul_pow, hsqr, habsR]

/-- Blichfeldt instance of `hermite_short_vector_of_prefix_lll_of_hermite`. -/
theorem hermite_short_vector_of_prefix_lll {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} {dn dd : ℕ}
    (hdetb : basis.det ≠ 0) (hlat : SameRowLat (fun i j => basis j i) B)
    (hL : LLLRedRow dn dd B) {k1 : ℕ} (hk1 : 1 ≤ k1) (hk : k1 ≤ k) {a b : ℕ}
    (hab : hermiteC k1 * ((alphaQ dn dd : ℚ) : ℝ) ^ (((k : ℝ) - k1) / 2) ≤
      ((a : ℝ) / (b : ℝ)) ^ 2) :
    ∃ v, HermiteShortVector a b basis v :=
  hermite_short_vector_of_prefix_lll_of_hermite hdetb hlat hL hk1 hk (hermiteC k1)
    (hermiteC_nonneg k1)
    (fun A hA => HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 A hA) hab

/-! ## 6. Bridge to `SublatticeCompose` (column convention) -/

/-- The first `k1` rows of `B` as the columns of an `k × k1` column basis. -/
def prefixCols {k : ℕ} (B : Fin k → Fin k → Int) (k1 : ℕ) (hk : k1 ≤ k) :
    Matrix (Fin k) (Fin k1) ℤ :=
  Matrix.of fun r i => B (Fin.castLE hk i) r

theorem prefixCols_gram {k : ℕ} (B : Fin k → Fin k → Int) {k1 : ℕ} (hk : k1 ≤ k) :
    (prefixCols B k1 hk)ᵀ * prefixCols B k1 hk =
      Matrix.of fun a b : Fin k1 => gramMat B (Fin.castLE hk a) (Fin.castLE hk b) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixCols, Matrix.of_apply, gramMat]

theorem prefixCols_gram_det {k : ℕ} (B : Fin k → Fin k → Int) {k1 : ℕ} (hk : k1 ≤ k) :
    ((prefixCols B k1 hk)ᵀ * prefixCols B k1 hk).det = bD (gramMat B) k1 := by
  rw [prefixCols_gram]
  unfold bD
  rw [dif_pos hk]
  try rfl

theorem fullRank_prefixCols {k : ℕ} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {k1 : ℕ} (hk : k1 ≤ k) : FullRank (prefixCols B k1 hk) := by
  unfold FullRank
  rw [prefixCols_gram_det]
  exact bD_gram_pos B hdet hk

theorem sublatticeDet_prefixCols {k : ℕ} (B : Fin k → Fin k → Int) {k1 : ℕ} (hk : k1 ≤ k) :
    sublatticeDet (prefixCols B k1 hk) = Real.sqrt ((bD (gramMat B) k1 : ℤ) : ℝ) := by
  unfold sublatticeDet
  rw [prefixCols_gram_det]

theorem prefixCols_sublatticeOf {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} (hlat : SameRowLat (fun i j => basis j i) B)
    {k1 : ℕ} (hk : k1 ≤ k) : SublatticeOf (prefixCols B k1 hk) basis := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.1 j
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  choose C hC using hrow
  refine ⟨Matrix.of fun j i => C (Fin.castLE hk i) j, ?_⟩
  ext r i
  simp only [prefixCols, Matrix.of_apply, Matrix.mul_apply]
  exact hC (Fin.castLE hk i) r

/-- **(5)** The LLL prefix is a `SublatticeSpec` of the column basis with loss
`γ = α^(k1 (k-k1)/4)` (entry-size fact `hfit` supplied by the caller). -/
theorem prefix_sublatticeSpec {k : ℕ} {basis : Matrix (Fin k) (Fin k) Int}
    {B : Fin k → Fin k → Int} {dn dd : ℕ}
    (hdetb : basis.det ≠ 0) (hlat : SameRowLat (fun i j => basis j i) B)
    (hL : LLLRedRow dn dd B) {k1 : ℕ} (hk1 : 1 ≤ k1) (hk : k1 ≤ k) {bout : ℕ}
    (hfit : EntriesFitRect bout (prefixCols B k1 hk)) :
    SublatticeSpec (((alphaQ dn dd : ℚ) : ℝ) ^ (((k1 : ℝ) * ((k : ℝ) - k1)) / 4)) bout basis
      (prefixCols B k1 hk) := by
  obtain ⟨hdetB, habs⟩ := det_of_sameRowLat hdetb hlat
  refine ⟨prefixCols_sublatticeOf hlat hk, fullRank_prefixCols B hdetB hk, ?_, hfit⟩
  rw [sublatticeDet_prefixCols, sublatticeDet_square]
  have habsR : |(basis.det : ℝ)| = |((Matrix.of B).det : ℝ)| := by
    exact_mod_cast habs.symm
  rw [habsR]
  exact lll_prefix_covol_le B hdetB hL hk1 hk

end HermiteSVP.Compose
