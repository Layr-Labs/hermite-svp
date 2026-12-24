import Submission.DualBareiss
import Submission.IntervalCompose

/-!
# Exact dual projected-block norm (`π_a(L_{[a,c)})^*`) from the Bareiss dual table

Row-basis convention of `Submission.LLLMathGen2` (`B : Fin k → Fin k → ℤ`, `hdet : det B ≠ 0`),
with the column bridge `B_col = (Matrix.of B).transpose` used by `IntervalCompose.windowDet`.

For an integer coefficient vector `y : ℕ → ℤ` (only `y t`, `t ∈ [a, c)` is used):

* `dualW B a y j = ∑_{s ∈ [a, j]} V_{s j} y_s`          (Gram–Schmidt coordinates `w_j`),
* `dualNum B a y i = ∑_{s ∈ [a, i]} dualMinorN s i * y_s = bD G i * dualW i`,
* `dualSqNormQ B a c y = ∑_{i ∈ [a, c)} dualNum i ^ 2 / (bD G i * bD G (i+1))`,
* `dualVec B a c y = ∑_{j ∈ [a, c)} (w_j / ‖b*_j‖²) b*_j`.

Results:
1. `dualVec_pair`: `⟨dualVec y, π_a b_s⟩ = y_s` for `s ∈ [a, c)` (so `dualVec y` is the vector of
   `π_a(L_{[a,c)})^*` with coordinates `y` in the dual basis; it lies in `span (b*_a … b*_{c-1})`).
2. `dualSqNormQ_eq_norm`: `dualSqNormQ y = ‖dualVec y‖²` (exact).
3. `dualSqNormQ_pos`: `y ≠ 0 → 0 < dualSqNormQ y`.
4. `prod_gsSqN_eq_windowDet_sq`: `∏_{j ∈ [a,c)} ‖b*_j‖² = windowDet B_col a c ^ 2`.
5. `dual_hermite_exists`: Hermite existence, parameterised by the abstract bound
   `HermiteWindow a c R` (Hermite-constant bound `R²` in Cholesky coordinates), giving
   `∃ y ≠ 0, dualSqNormQ y ≤ R² (windowDet ^ 2)⁻¹ ^ (1/(c-a))`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.DualBlockNorm

open HermiteSVP.Gen HermiteSVP.DualBareiss

section Core

variable {k : ℕ}

/-- `U` entry in `ℕ`-indexed form: `uN j s = μ_{s j}` (`j < s`), `1` (`j = s`), `0` otherwise. -/
noncomputable def uN (B : Fin k → Fin k → ℤ) (j s : ℕ) : ℚ :=
  if j < s then muN B s j else if j = s then 1 else 0

/-- Gram–Schmidt coordinates of the dual vector: `w_j = ∑_{s ∈ [a, j]} V_{s j} y_s`. -/
noncomputable def dualW (B : Fin k → Fin k → ℤ) (a : ℕ) (y : ℕ → ℤ) (j : ℕ) : ℚ :=
  ∑ s ∈ Finset.Ico a (j + 1), gsVn B s j * (y s : ℚ)

/-- Integer Bareiss numerator `d_i * w_i = ∑_{s ∈ [a, i]} dualMinorN s i * y_s`. -/
noncomputable def dualNum (B : Fin k → Fin k → ℤ) (a : ℕ) (y : ℕ → ℤ) (i : ℕ) : ℚ :=
  ∑ s ∈ Finset.Ico a (i + 1), (dualMinorN B s i : ℚ) * (y s : ℚ)

/-- Exact dual projected-block squared norm via the Bareiss table. -/
noncomputable def dualSqNormQ (B : Fin k → Fin k → ℤ) (a c : ℕ) (y : ℕ → ℤ) : ℚ :=
  ∑ i ∈ Finset.Ico a c,
    dualNum B a y i ^ 2 / ((bD (gramMat B) i : ℚ) * (bD (gramMat B) (i + 1) : ℚ))

/-- The dual vector `∑_{j ∈ [a,c)} (w_j / ‖b*_j‖²) b*_j`. -/
noncomputable def dualVec (B : Fin k → Fin k → ℤ) (a c : ℕ) (y : ℕ → ℤ) : Fin k → ℚ :=
  fun r => ∑ j ∈ Finset.Ico a c, (dualW B a y j / gsSqN B j) * bsN B j r

/-- The projection `π_a b_s = ∑_{l ∈ [a, s]} U_{l s} b*_l`. -/
noncomputable def projRow (B : Fin k → Fin k → ℤ) (a s : ℕ) : Fin k → ℚ :=
  fun r => ∑ l ∈ Finset.Ico a (s + 1), uN B l s * bsN B l r

theorem bsN_eq (B : Fin k → Fin k → ℤ) {j : ℕ} (hj : j < k) (r : Fin k) :
    bsN B j r = bStar B j hj r := by
  rw [bsN, dif_pos hj]

theorem dualNum_eq (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) (a : ℕ) (y : ℕ → ℤ) :
    dualNum B a y i = (bD (gramMat B) i : ℚ) * dualW B a y i := by
  unfold dualNum dualW
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [dualMinorN_cast B hdet hi]; ring

theorem dualTerm_eq (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {i : ℕ}
    (hi : i < k) (a : ℕ) (y : ℕ → ℤ) :
    dualNum B a y i ^ 2 / ((bD (gramMat B) i : ℚ) * (bD (gramMat B) (i + 1) : ℚ)) =
      dualW B a y i ^ 2 / gsSqN B i := by
  have h1 : (bD (gramMat B) i : ℚ) ≠ 0 := by
    exact_mod_cast (bD_gram_pos B hdet (by omega : i ≤ k)).ne'
  have h2 : (bD (gramMat B) (i + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (bD_gram_pos B hdet (by omega : i + 1 ≤ k)).ne'
  rw [dualNum_eq B hdet hi, gsSqN, dif_pos hi, gsSqQ_eq_bD_div B hdet hi]
  field_simp
  try ring

theorem dualSqNormQ_eq_sum_w (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hc : c ≤ k) (y : ℕ → ℤ) :
    dualSqNormQ B a c y = ∑ j ∈ Finset.Ico a c, dualW B a y j ^ 2 / gsSqN B j := by
  unfold dualSqNormQ
  refine Finset.sum_congr rfl fun j hj => ?_
  exact dualTerm_eq B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc) a y

/-- Orthogonality of the `ℕ`-indexed Gram–Schmidt vectors. -/
theorem bsN_dot (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {j l : ℕ}
    (hj : j < k) (hl : l < k) :
    ∑ r : Fin k, bsN B j r * bsN B l r = if j = l then gsSqN B j else 0 := by
  by_cases hjl : j = l
  · rw [if_pos hjl, ← hjl]
    calc ∑ r : Fin k, bsN B j r * bsN B j r
        = gsDot (bStar B j hj) (bStar B j hj) := by
          unfold gsDot
          exact Finset.sum_congr rfl fun r _ => by rw [bsN_eq B hj r]
      _ = gsSqN B j := by simp only [gsSqN, dif_pos hj, gsSqQ]
  · rw [if_neg hjl]
    rcases lt_or_gt_of_ne hjl with h | h
    · have h0 := (bStar_props B hdet l hl).1 j h
      calc ∑ r : Fin k, bsN B j r * bsN B l r = gsDot (bStar B l hl) (bStar B j hj) := by
            unfold gsDot
            exact Finset.sum_congr rfl fun r _ => by
              rw [bsN_eq B hj r, bsN_eq B hl r, mul_comm]
        _ = 0 := h0
    · have h0 := (bStar_props B hdet j hj).1 l h
      calc ∑ r : Fin k, bsN B j r * bsN B l r = gsDot (bStar B j hj) (bStar B l hl) := by
            unfold gsDot
            exact Finset.sum_congr rfl fun r _ => by
              rw [bsN_eq B hj r, bsN_eq B hl r]
        _ = 0 := h0

/-- Bilinear expansion of the dot product of two `b*`-combinations. -/
theorem lin_dot (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    (S T : Finset ℕ) (hS : ∀ j ∈ S, j < k) (hT : ∀ l ∈ T, l < k) (p q : ℕ → ℚ) :
    ∑ r : Fin k, (∑ j ∈ S, p j * bsN B j r) * (∑ l ∈ T, q l * bsN B l r) =
      ∑ j ∈ S, ∑ l ∈ T, p j * q l * (if j = l then gsSqN B j else 0) := by
  have e1 : ∀ r : Fin k, (∑ j ∈ S, p j * bsN B j r) * (∑ l ∈ T, q l * bsN B l r) =
      ∑ j ∈ S, ∑ l ∈ T, p j * q l * (bsN B j r * bsN B l r) := by
    intro r
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  calc ∑ r : Fin k, (∑ j ∈ S, p j * bsN B j r) * (∑ l ∈ T, q l * bsN B l r)
      = ∑ r : Fin k, ∑ j ∈ S, ∑ l ∈ T, p j * q l * (bsN B j r * bsN B l r) :=
        Finset.sum_congr rfl fun r _ => e1 r
    _ = ∑ j ∈ S, ∑ r : Fin k, ∑ l ∈ T, p j * q l * (bsN B j r * bsN B l r) :=
        Finset.sum_comm
    _ = ∑ j ∈ S, ∑ l ∈ T, ∑ r : Fin k, p j * q l * (bsN B j r * bsN B l r) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ S, ∑ l ∈ T, p j * q l * (if j = l then gsSqN B j else 0) := by
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.mul_sum, bsN_dot B hdet (hS j hj) (hT l hl)]

theorem eval_diag (S T : Finset ℕ) (f : ℕ → ℕ → ℚ) (g : ℕ → ℚ) :
    ∑ j ∈ S, ∑ l ∈ T, f j l * (if j = l then g j else 0) = ∑ j ∈ S ∩ T, f j j * g j := by
  rw [← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq]

/-- Column identity `(V U)_{t s} = δ_{t s}` in `ℕ`-indexed form. -/
theorem sum_V_U (B : Fin k → Fin k → ℤ) {t s : ℕ} (ht : t < k) (hs : s < k) (hts : t ≤ s) :
    ∑ j ∈ Finset.Ico t (s + 1), gsVn B t j * uN B j s = if t = s then 1 else 0 := by
  have h := congrFun (congrFun (gsV_mul_gsU B) ⟨t, ht⟩) ⟨s, hs⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℚ, F = fun n => gsVn B t n * uN B n s := ⟨_, rfl⟩
  have h1 : ∑ r : Fin k, gsV B ⟨t, ht⟩ r * gsU B r ⟨s, hs⟩ = ∑ n ∈ Finset.range k, F n := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hv : gsVn B t r.val = gsV B ⟨t, ht⟩ r := by
      rw [gsVn, dif_pos ⟨ht, r.isLt⟩]
    simp only [hF, gsU, uN, Matrix.of_apply, hv]
  have h2 : ∑ n ∈ Finset.Ico t (s + 1), F n = ∑ n ∈ Finset.range k, F n := by
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro n hn hn'
      have hcase : n < t ∨ s < n := by
        simp only [Finset.mem_Ico] at hn'
        omega
      rcases hcase with hc | hc
      · simp [hF, gsVn_eq_zero_of_gt B hc]
      · simp [hF, uN, show ¬ n < s by omega, show ¬ n = s by omega]
  have hrhs : (if (⟨t, ht⟩ : Fin k) = ⟨s, hs⟩ then (1 : ℚ) else 0) = if t = s then 1 else 0 := by
    simp
  rw [h1, ← h2, hrhs, hF] at h
  exact h

/-- Inversion of the coordinates: `y_s = ∑_{j ∈ [a, s]} w_j * U_{j s}` for `a ≤ s < k`. -/
theorem y_eq_sum_w (B : Fin k → Fin k → ℤ) {a s : ℕ} (hs : s < k) (has : a ≤ s)
    (y : ℕ → ℤ) :
    (y s : ℚ) = ∑ j ∈ Finset.Ico a (s + 1), dualW B a y j * uN B j s := by
  have hcomm : ∑ j ∈ Finset.Ico a (s + 1), ∑ t ∈ Finset.Ico a (j + 1),
      gsVn B t j * (y t : ℚ) * uN B j s =
      ∑ t ∈ Finset.Ico a (s + 1), ∑ j ∈ Finset.Ico t (s + 1),
        gsVn B t j * (y t : ℚ) * uN B j s := by
    refine Finset.sum_comm' ?_
    intro j t
    simp only [Finset.mem_Ico]
    omega
  calc (y s : ℚ)
      = ∑ t ∈ Finset.Ico a (s + 1), (y t : ℚ) * (if t = s then 1 else 0) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ htne
          simp [htne]
        · intro hns
          exfalso
          exact hns (Finset.mem_Ico.mpr ⟨has, Nat.lt_succ_self s⟩)
    _ = ∑ t ∈ Finset.Ico a (s + 1), ∑ j ∈ Finset.Ico t (s + 1),
          gsVn B t j * (y t : ℚ) * uN B j s := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
        have hu := sum_V_U B (lt_of_le_of_lt htle hs) hs htle
        calc (y t : ℚ) * (if t = s then 1 else 0)
            = (y t : ℚ) * ∑ j ∈ Finset.Ico t (s + 1), gsVn B t j * uN B j s := by rw [hu]
          _ = ∑ j ∈ Finset.Ico t (s + 1), gsVn B t j * (y t : ℚ) * uN B j s := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ Finset.Ico a (s + 1), ∑ t ∈ Finset.Ico a (j + 1),
          gsVn B t j * (y t : ℚ) * uN B j s := hcomm.symm
    _ = ∑ j ∈ Finset.Ico a (s + 1), dualW B a y j * uN B j s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold dualW
        rw [Finset.sum_mul]

/-- **Pairing:** `⟨dualVec y, π_a b_s⟩ = y_s` for `s ∈ [a, c)`. -/
theorem dualVec_pair (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {a c : ℕ}
    (hc : c ≤ k) (y : ℕ → ℤ) {s : ℕ} (hs1 : a ≤ s) (hs2 : s < c) :
    ∑ r : Fin k, dualVec B a c y r * projRow B a s r = (y s : ℚ) := by
  have hSk : ∀ j ∈ Finset.Ico a c, j < k := fun j hj =>
    lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
  have hTk : ∀ l ∈ Finset.Ico a (s + 1), l < k := fun l hl =>
    lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 (by omega)
  have h := lin_dot B hdet (Finset.Ico a c) (Finset.Ico a (s + 1)) hSk hTk
    (fun j => dualW B a y j / gsSqN B j) (fun l => uN B l s)
  rw [eval_diag] at h
  have hinter : Finset.Ico a c ∩ Finset.Ico a (s + 1) = Finset.Ico a (s + 1) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Ico]
    omega
  rw [hinter] at h
  simp only [dualVec, projRow]
  rw [h, y_eq_sum_w B (lt_of_lt_of_le hs2 hc) hs1 y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := hTk j hj
  have hne : gsSqN B j ≠ 0 := (gsSqN_pos B hdet hjk).ne'
  field_simp

/-- **Exact norm identity:** `dualSqNormQ y = ‖dualVec y‖²` (squared Euclidean norm). -/
theorem dualSqNormQ_eq_norm (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hc : c ≤ k) (y : ℕ → ℤ) :
    dualSqNormQ B a c y = ∑ r : Fin k, dualVec B a c y r * dualVec B a c y r := by
  have hSk : ∀ j ∈ Finset.Ico a c, j < k := fun j hj =>
    lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
  have h := lin_dot B hdet (Finset.Ico a c) (Finset.Ico a c) hSk hSk
    (fun j => dualW B a y j / gsSqN B j) (fun l => dualW B a y l / gsSqN B l)
  rw [eval_diag, Finset.inter_self] at h
  simp only [dualVec]
  rw [h, dualSqNormQ_eq_sum_w B hdet hc y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : gsSqN B j ≠ 0 := (gsSqN_pos B hdet (hSk j hj)).ne'
  field_simp

/-- **Positivity:** a nonzero coefficient vector on `[a, c)` has positive dual norm. -/
theorem dualSqNormQ_pos (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hc : c ≤ k) (y : ℕ → ℤ) (hy : ∃ t ∈ Finset.Ico a c, y t ≠ 0) :
    0 < dualSqNormQ B a c y := by
  obtain ⟨t, ht, hyt⟩ := hy
  have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
  rw [dualSqNormQ_eq_sum_w B hdet hc y]
  have hnn : ∀ j ∈ Finset.Ico a c, 0 ≤ dualW B a y j ^ 2 / gsSqN B j := fun j hj =>
    div_nonneg (sq_nonneg _)
      (gsSqN_pos B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc)).le
  by_contra hneg
  have hle : ∑ j ∈ Finset.Ico a c, dualW B a y j ^ 2 / gsSqN B j ≤ 0 := not_lt.mp hneg
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hle (Finset.sum_nonneg hnn))
  have hw : ∀ j ∈ Finset.Ico a c, dualW B a y j = 0 := by
    intro j hj
    have hz := hall j hj
    have hpos := gsSqN_pos B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc)
    have : dualW B a y j ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hz with h | h
      · exact h
      · exact absurd h hpos.ne'
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hyz : (y t : ℚ) = 0 := by
    rw [y_eq_sum_w B htk (Finset.mem_Ico.mp ht).1 y]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjc : j ∈ Finset.Ico a c := by
      simp only [Finset.mem_Ico] at hj ht ⊢
      omega
    rw [hw j hjc, zero_mul]
  exact hyt (by exact_mod_cast hyz)

end Core

/-! ### Bridge to `windowDet` and Hermite existence -/

section Bridge

variable {k : ℕ}

open HermiteSVP.Compose

theorem prod_gsSqN_eq_windowDet_sq (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hac : a ≤ c) (hc : c ≤ k) :
    (((∏ j ∈ Finset.Ico a c, gsSqN B j : ℚ)) : ℝ) =
      (windowDet (Matrix.of B).transpose a c (hac.trans hc) hc) ^ 2 := by
  have hfr : FullRank (Matrix.of B).transpose := by
    unfold FullRank
    rw [Matrix.transpose_transpose, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr hdet
  rw [windowDet_sq_eq_prod_gsNormSq _ hfr hac hc]
  push_cast
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjk : j < k := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
  rw [dif_pos hjk, gsNormSq_transpose_eq B hdet ⟨j, hjk⟩]
  simp [gsSqN, hjk]

/-- Hermite-constant bound `R²` in dimension `c - a`, in Cholesky coordinates:
every positive-definite rational form `∑_j ω_j (∑_{s ≤ j} T_{s j} y_s)²` with unit diagonal `T`
has a nonzero integer vector of value `≤ R² (∏ ω_j)^{1/(c-a)}`. -/
def HermiteWindow (a c : ℕ) (R : ℝ) : Prop :=
  ∀ (ω : ℕ → ℚ) (T : ℕ → ℕ → ℚ), (∀ j ∈ Finset.Ico a c, 0 < ω j) →
    (∀ j ∈ Finset.Ico a c, T j j = 1) →
    ∃ y : ℕ → ℤ, (∃ t ∈ Finset.Ico a c, y t ≠ 0) ∧
      (∑ j ∈ Finset.Ico a c,
          (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2) ≤
        R ^ 2 * (∏ j ∈ Finset.Ico a c, (ω j : ℝ)) ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ))

/-- **Hermite existence for the dual window.** -/
theorem dual_hermite_exists (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} {R : ℝ} (hc : c ≤ k) (hH : HermiteWindow a c R) :
    ∃ y : ℕ → ℤ, (∃ t ∈ Finset.Ico a c, y t ≠ 0) ∧
      (dualSqNormQ B a c y : ℝ) ≤
        R ^ 2 * (∏ j ∈ Finset.Ico a c, ((gsSqN B j : ℚ) : ℝ)⁻¹) ^
          ((1 : ℝ) / ((c - a : ℕ) : ℝ)) := by
  have hpos : ∀ j ∈ Finset.Ico a c, 0 < (fun j => (gsSqN B j)⁻¹) j := fun j hj =>
    inv_pos.mpr (gsSqN_pos B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc))
  have hdiag : ∀ j ∈ Finset.Ico a c, (fun s j => gsVn B s j) j j = 1 := fun j hj =>
    gsVn_self B (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc)
  obtain ⟨y, hy, hle⟩ := hH (fun j => (gsSqN B j)⁻¹) (fun s j => gsVn B s j) hpos hdiag
  refine ⟨y, hy, ?_⟩
  have hcast : (dualSqNormQ B a c y : ℝ) =
      ∑ j ∈ Finset.Ico a c, ((gsSqN B j : ℚ) : ℝ)⁻¹ *
        (∑ s ∈ Finset.Ico a (j + 1), ((gsVn B s j : ℚ) : ℝ) * (y s : ℝ)) ^ 2 := by
    rw [dualSqNormQ_eq_sum_w B hdet hc y]
    simp only [dualW]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_inv_mul]
  rw [hcast]
  push_cast at hle
  exact hle

/-- Final form: `dualSqNormQ y ≤ R² · windowDet^(-2/(c-a))` for some nonzero `y`. -/
theorem dual_hermite_windowDet (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} {R : ℝ} (hac : a ≤ c) (hc : c ≤ k) (hH : HermiteWindow a c R) :
    ∃ y : ℕ → ℤ, (∃ t ∈ Finset.Ico a c, y t ≠ 0) ∧
      (dualSqNormQ B a c y : ℝ) ≤
        R ^ 2 * (windowDet (Matrix.of B).transpose a c (hac.trans hc) hc) ^
          (-(2 * ((1 : ℝ) / ((c - a : ℕ) : ℝ)))) := by
  obtain ⟨y, hy, hle⟩ := dual_hermite_exists B hdet hc hH
  refine ⟨y, hy, ?_⟩
  set D : ℝ := windowDet (Matrix.of B).transpose a c (hac.trans hc) hc with hD
  have hD0 : 0 ≤ D := windowDet_nonneg _ a c (hac.trans hc) hc
  have hprod : (∏ j ∈ Finset.Ico a c, ((gsSqN B j : ℚ) : ℝ)⁻¹) = (D ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← prod_gsSqN_eq_windowDet_sq B hdet hac hc]
    push_cast
    try rfl
  rw [hprod] at hle
  have hcalc : ((D ^ 2)⁻¹) ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) =
      D ^ (-(2 * ((1 : ℝ) / ((c - a : ℕ) : ℝ)))) := by
    have h2 : D ^ 2 = D ^ (2 : ℝ) := (Real.rpow_two D).symm
    rw [Real.inv_rpow (sq_nonneg D), h2, ← Real.rpow_mul hD0, Real.rpow_neg hD0]
  rw [hcalc] at hle
  exact hle

end Bridge

end HermiteSVP.DualBlockNorm
