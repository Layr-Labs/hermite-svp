import Submission.BlockLLLDefs
import Submission.AepsBounds
import Submission.EuclidGS
import Submission.AepsScheduleBounds

/-!
# AEPS Operation Closure Lemmas (`DualTableAsm` Preconditions + Post-Euclid `SrRowDirectCert`)

Pure-math bridge module connecting `AepsScheduleBounds`, `EuclidGS`, `DualTableAsm`, and `BlockLLL`
(zero edits to `LLLBounds.lean` or `EuclidAsm.lean`):

1. `blllBdBounds_of_tight`: lifts the tight `1723 / 1770 / 1817` `bD` bounds (`AepsBasisInv` /
   `dual_euclid_gsSqQ_23_33_le`) to `BlockLLL.BlllBdBounds`.
2. `dual_table_bounds_of_blllBdBounds`: proves BOTH `hM_bnd` (`|minorB| < 2^1916`) and `hN_bnd`
   (`|dualMinorN| < 2^1916`) for `DualTableAsm.run_dual_table_N` (`L = 30`, `k ≤ 33`, `c - a ≤ 16`)
   from `BlllBdBounds B`, `rowSqQ ≤ 2^108`, and size-reduction on `[0, c)`.
3. `primal_x_l1_le_10316` & `primal_insert_srRowDirectCert`: proves `∑_{t ∈ [a, c)} |x t| ≤ 10316`
   from `primalSqNormQ B0 a c x ≤ gsSqQ B0 a` on an LLL-reduced window `[a, c)` (`c - a ≤ 16`),
   and directly discharges `BlockLLL.SrRowDirectCert B' a _` for any `a ≤ 23` and `g * B' a = ∑ x_t B0_t`.
4. `dual_colL1_to_mu_le` & `srRowDirectCert_of_window_colL1`: lifts unimodular column-L1 bounds
   (`∑ t, |U t i| ≤ 33` for `DualEuclidInsert(23, 33)`, or `≤ 2000` in general) directly to
   `|gsMuQ (rowTr B0 U) i l|` and `BlockLLL.SrRowDirectCert`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsOpClosure

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.Compose HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds

section DualTablePreconds

variable {k : ℕ}

/-- Lift the tight `1723 / 1770 / 1817` `bD` bounds to `BlockLLL.BlllBdBounds` (`1736 / 1792 / 1848`). -/
theorem blllBdBounds_of_tight (B : Fin k → Fin k → ℤ)
    (h31 : ∀ m, m ≤ k → m ≤ 31 → (bD (gramMat B) m : ℚ) ≤ (2 : ℚ) ^ 1723)
    (h32 : 32 ≤ k → (bD (gramMat B) 32 : ℚ) ≤ (2 : ℚ) ^ 1770)
    (h33 : 33 ≤ k → (bD (gramMat B) 33 : ℚ) ≤ (2 : ℚ) ^ 1817) :
    BlllBdBounds B := by
  refine ⟨fun t ht ht31 => ?_, fun hk32 => ?_, fun hk33 => ?_⟩
  · exact (h31 t ht ht31).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  · exact (h32 hk32).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  · exact (h33 hk33).trans (pow_le_pow_right₀ (by norm_num) (by decide))

/-- Helper: integer size-reduction `2 * |minorB G l r l| ≤ bD G (l + 1)` implies `|muN B r l| ≤ 1 / 2`. -/
theorem abs_muN_le_half_of_minorB (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {c : ℕ} (hc : c ≤ k)
    (hred : ∀ r (hr : r < c), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) :
    ∀ r j : ℕ, r < c → j < r → |muN B r j| ≤ (1 : ℚ) / 2 := by
  intro r j hrc hjr
  have hrk : r < k := lt_of_lt_of_le hrc hc
  have hjk : j < k := lt_trans hjr hrk
  rw [muN, dif_pos ⟨hrk, hjk⟩]
  have hD_pos : (0 : ℚ) < (bD (gramMat B) (j + 1) : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega)
  have hm := minorB_eq_bD_mul_gsMuQ B hdet hjk hrk hjr.le
  have hredQ : (2 : ℚ) * |(minorB (gramMat B) j r j : ℚ)| ≤ (bD (gramMat B) (j + 1) : ℚ) := by
    exact_mod_cast hred r hrc j hjr
  rw [hm, abs_mul, abs_of_pos hD_pos] at hredQ
  nlinarith

end DualTablePreconds

section PrimalL1AndCert

variable {k : ℕ}

/-- Exact inversion of `primalCoord`: for `t ∈ [a, c)` (`c ≤ k`),
`(x t : ℚ) = ∑ m ∈ Ico t c, gsVn B0 t m * primalCoord B0 c x m`. -/
theorem x_eq_sum_gsVn_primalCoord (B0 : Fin k → Fin k → ℤ)
    {c t : ℕ} (htc : t < c) (hck : c ≤ k) (x : ℕ → ℤ) :
    (x t : ℚ) = ∑ m ∈ Finset.Ico t c, gsVn B0 t m * primalCoord B0 c x m := by
  have htk : t < k := lt_of_lt_of_le htc hck
  have hVU : ∀ s (hs : s < k), t ≤ s →
      ∑ m ∈ Finset.Ico t (s + 1), gsVn B0 t m * uN B0 m s = if t = s then 1 else 0 := by
    intro s hs hts
    have h := congrFun (congrFun (gsV_mul_gsU B0) ⟨t, htk⟩) ⟨s, hs⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    let F : ℕ → ℚ := fun m => gsVn B0 t m * uN B0 m s
    have h1 : ∑ m : Fin k, gsV B0 ⟨t, htk⟩ m * gsU B0 m ⟨s, hs⟩ = ∑ m ∈ Finset.range k, F m := by
      rw [← Fin.sum_univ_eq_sum_range F k]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hv : gsVn B0 t m.val = gsV B0 ⟨t, htk⟩ m := by rw [gsVn, dif_pos ⟨htk, m.isLt⟩]
      have hu : uN B0 m.val s = gsU B0 m ⟨s, hs⟩ := rfl
      simp only [F, hv, hu]
    have h2 : ∑ m ∈ Finset.Ico t (s + 1), F m = ∑ m ∈ Finset.range k, F m := by
      apply Finset.sum_subset
      · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
      · intro m hm hm'
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_Ico] at hm'
        by_cases hlt : m < t
        · simp [F, gsVn_eq_zero_of_gt B0 hlt]
        · have hgt : s < m := by omega
          simp [F, uN, show ¬ m < s by omega, show ¬ m = s by omega]
    have hrhs : (if (⟨t, htk⟩ : Fin k) = ⟨s, hs⟩ then (1 : ℚ) else 0) = if t = s then 1 else 0 := by simp
    rw [h1, ← h2, hrhs] at h
    exact h
  symm
  calc ∑ m ∈ Finset.Ico t c, gsVn B0 t m * primalCoord B0 c x m
      = ∑ m ∈ Finset.Ico t c, ∑ s ∈ Finset.Ico m c, gsVn B0 t m * (uN B0 m s * (x s : ℚ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [primalCoord, Finset.mul_sum]
    _ = ∑ s ∈ Finset.Ico t c, ∑ m ∈ Finset.Ico t (s + 1), gsVn B0 t m * (uN B0 m s * (x s : ℚ)) := by
        refine Finset.sum_comm' fun m s => ?_
        simp only [Finset.mem_Ico]; omega
    _ = ∑ s ∈ Finset.Ico t c, (∑ m ∈ Finset.Ico t (s + 1), gsVn B0 t m * uN B0 m s) * (x s : ℚ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ s ∈ Finset.Ico t c, (if t = s then (1 : ℚ) else 0) * (x s : ℚ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
        have hsk : s < k := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hck
        rw [hVU s hsk hts]
    _ = (x t : ℚ) := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hst; simp [hst.symm]
        · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨le_rfl, htc⟩)

/-- Column-L1 bound on `gsVn B0` under size-reduction `|muN| ≤ 1 / 2`:
`∑ t ∈ Ico a (m + 1), |gsVn B0 t m| ≤ (3 / 2) ^ (m - a)`. -/
theorem sum_abs_gsVn_le_pow (B0 : Fin k → Fin k → ℤ)
    {a c m : ℕ} (hck : c ≤ k) (ham : a ≤ m) (hmc : m < c)
    (hμ : ∀ r j : ℕ, r < c → j < r → |muN B0 r j| ≤ (1 : ℚ) / 2) :
    ∑ t ∈ Finset.Ico a (m + 1), |gsVn B0 t m| ≤ ((3 : ℚ) / 2) ^ (m - a) := by
  have hmk : m < k := lt_of_lt_of_le hmc hck
  rw [Finset.sum_Ico_succ_top ham, gsVn_self B0 hmk, abs_one]
  by_cases heq : a = m
  · subst heq; simp
  · have hlt : a < m := by omega
    have hsum_le : ∑ t ∈ Finset.Ico a m, |gsVn B0 t m| ≤
        ∑ t ∈ Finset.Ico a m, (1 / 2 : ℚ) * ((3 : ℚ) / 2) ^ (m - t - 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have htm : t < m := (Finset.mem_Ico.mp ht).2
      exact gsVn_bound B0 hck hμ (m - t - 1) t m (by omega) hmc
    have hgeom : ∑ t ∈ Finset.Ico a m, (1 / 2 : ℚ) * ((3 : ℚ) / 2) ^ (m - t - 1) =
        ((3 : ℚ) / 2) ^ (m - a) - 1 := by
      by_cases h1 : a + 1 = m
      · rw [← h1, Nat.Ico_succ_singleton, Finset.sum_singleton]
        have : a + 1 - a - 1 = 0 := by omega
        have : a + 1 - a = 1 := by omega
        simp [‹a + 1 - a - 1 = 0›, ‹a + 1 - a = 1›]; norm_num
      · have hsplit := Finset.sum_eq_sum_Ico_succ_bot hlt
          (f := fun t => (1 / 2 : ℚ) * ((3 : ℚ) / 2) ^ (m - t - 1))
        rw [hsplit, geom_aux m (m - a - 1) a (by omega)]
        have hma : m - a = (m - a - 1) + 1 := by omega
        conv_rhs => rw [hma, pow_succ]
        ring
    linarith

/-- Concrete L1 bound on the primal SVP coefficient vector `x`:
if `B0` is size-reduced and `99/100`-Lovász-reduced on `[a, c)` (`c - a ≤ 16`) and
`primalSqNormQ B0 a c x ≤ gsSqQ B0 a`, then `∑ t ∈ Ico a c, |(x t : ℚ)| ≤ 10316`. -/
theorem primal_x_l1_le_10316 (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hck : c ≤ k) (hd16 : c - a ≤ 16)
    (hμ : ∀ r j : ℕ, r < c → j < r → |muN B0 r j| ≤ (1 : ℚ) / 2)
    (hlov : ∀ m (ham : a ≤ m) (hmc : m < c),
      gsSqQ B0 a (by omega) ≤ ((50 : ℚ) / 37) ^ (m - a) * gsSqQ B0 m (by omega))
    (x : ℕ → ℤ)
    (hpr : primalSqNormQ B0 a c x ≤ gsSqQ B0 a (by omega)) :
    ∑ t ∈ Finset.Ico a c, |(x t : ℚ)| ≤ 10316 := by
  have hcoord : ∀ m ∈ Finset.Ico a c, |primalCoord B0 c x m| ≤ ((7 : ℚ) / 6) ^ (m - a) := by
    intro m hm
    have ham : a ≤ m := (Finset.mem_Ico.mp hm).1
    have hmc : m < c := (Finset.mem_Ico.mp hm).2
    have hmk : m < k := lt_of_lt_of_le hmc hck
    have hterm : gsSqN B0 m * primalCoord B0 c x m ^ 2 ≤ primalSqNormQ B0 a c x :=
      Finset.single_le_sum (fun j hj =>
        mul_nonneg (gsSqN_pos B0 hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hck)).le (sq_nonneg _)) hm
    rw [← gsSqQ_eq_gsSqN B0 hmk] at hterm
    have hgs_pos : 0 < gsSqQ B0 m hmk := (bStar_props B0 hdet0 m hmk).2.1
    have hsq_50 : primalCoord B0 c x m ^ 2 ≤ ((50 : ℚ) / 37) ^ (m - a) := by
      have h1 : gsSqQ B0 m hmk * primalCoord B0 c x m ^ 2 ≤
          ((50 : ℚ) / 37) ^ (m - a) * gsSqQ B0 m hmk :=
        hterm.trans (hpr.trans (hlov m ham hmc))
      nlinarith
    have hsq_49 : ((50 : ℚ) / 37) ^ (m - a) ≤ (((7 : ℚ) / 6) ^ (m - a)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (50 : ℚ) / 37 ≤ ((7 : ℚ) / 6) ^ 2) _
    have hsq_le : |primalCoord B0 c x m| ^ 2 ≤ (((7 : ℚ) / 6) ^ (m - a)) ^ 2 := by
      rw [sq_abs]; exact hsq_50.trans hsq_49
    by_contra hgt; push_neg at hgt
    have hlt := pow_lt_pow_left₀ hgt (pow_nonneg (by norm_num) _) (by decide : 2 ≠ 0)
    linarith
  have hL1 : ∑ t ∈ Finset.Ico a c, |(x t : ℚ)| ≤
      ∑ m ∈ Finset.Ico a c, ((7 : ℚ) / 4) ^ (m - a) := by
    calc ∑ t ∈ Finset.Ico a c, |(x t : ℚ)|
        ≤ ∑ t ∈ Finset.Ico a c, ∑ m ∈ Finset.Ico t c, |gsVn B0 t m| * |primalCoord B0 c x m| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htc : t < c := (Finset.mem_Ico.mp ht).2
          rw [x_eq_sum_gsVn_primalCoord B0 htc hck x]
          calc |∑ m ∈ Finset.Ico t c, gsVn B0 t m * primalCoord B0 c x m|
              ≤ ∑ m ∈ Finset.Ico t c, |gsVn B0 t m * primalCoord B0 c x m| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ m ∈ Finset.Ico t c, |gsVn B0 t m| * |primalCoord B0 c x m| :=
                Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ = ∑ m ∈ Finset.Ico a c, ∑ t ∈ Finset.Ico a (m + 1), |gsVn B0 t m| * |primalCoord B0 c x m| := by
          refine Finset.sum_comm' fun t m => ?_
          simp only [Finset.mem_Ico]; omega
      _ = ∑ m ∈ Finset.Ico a c, (∑ t ∈ Finset.Ico a (m + 1), |gsVn B0 t m|) * |primalCoord B0 c x m| := by
          refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ m ∈ Finset.Ico a c, ((3 : ℚ) / 2) ^ (m - a) * ((7 : ℚ) / 6) ^ (m - a) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have ham : a ≤ m := (Finset.mem_Ico.mp hm).1
          have hmc : m < c := (Finset.mem_Ico.mp hm).2
          exact mul_le_mul (sum_abs_gsVn_le_pow B0 hck ham hmc hμ) (hcoord m hm)
            (abs_nonneg _) (pow_nonneg (by norm_num) _)
      _ = ∑ m ∈ Finset.Ico a c, ((7 : ℚ) / 4) ^ (m - a) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_pow]; norm_num
  have hshift : ∑ m ∈ Finset.Ico a c, ((7 : ℚ) / 4) ^ (m - a) =
      ∑ j ∈ Finset.range (c - a), ((7 : ℚ) / 4) ^ j := by
    refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_Ico] at hm1 hm2; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hsub : ∑ j ∈ Finset.range (c - a), ((7 : ℚ) / 4) ^ j ≤
      ∑ j ∈ Finset.range 16, ((7 : ℚ) / 4) ^ j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j _ _; positivity
  have h16 : ∑ j ∈ Finset.range 16, ((7 : ℚ) / 4) ^ j ≤ 10316 := by
    have hr : Finset.range 16 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hr]; norm_num
  exact hL1.trans (hshift.le.trans (hsub.trans h16))

/-- **Post-PrimalEuclidInsert `SrRowDirectCert`:**
if `B'` agrees with `B0` on rows `< a` and `g * B' a = ∑_{t ∈ [a, c)} x t * B0 t` (`g ≠ 0`),
with `a ≤ 23`, `c - a ≤ 16`, `B0` size-reduced and `99/100`-Lovász-reduced on `[a, c)`, and
`primalSqNormQ B0 a c x ≤ gsSqQ B0 a`, then `SrRowDirectCert B' a _` holds directly! -/
theorem primal_insert_srRowDirectCert (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hck : c ≤ k) (ha23 : a ≤ 23) (hd16 : c - a ≤ 16)
    (hpre : ∀ r (hr : r < a), B' ⟨r, by omega⟩ = B0 ⟨r, by omega⟩)
    (hmu0 : ∀ t (ht : t < k), ∀ l (hl : l < t), |gsMuQ B0 t l ht (by omega)| ≤ (1 : ℚ) / 2)
    (hlov : ∀ m (ham : a ≤ m) (hmc : m < c),
      gsSqQ B0 a (by omega) ≤ ((50 : ℚ) / 37) ^ (m - a) * gsSqQ B0 m (by omega))
    (x : ℕ → ℤ) {g : ℤ} (hg : g ≠ 0)
    (hcombo : ∀ col : Fin k, (g : ℤ) * B' ⟨a, by omega⟩ col =
      ∑ t ∈ Finset.Ico a c, if h : t < k then x t * B0 ⟨t, h⟩ col else 0)
    (hpr : primalSqNormQ B0 a c x ≤ gsSqQ B0 a (by omega)) :
    SrRowDirectCert B' a (by omega) := by
  have hak : a < k := by omega
  have hbStar_pre : ∀ l (hl : l < a), bStar B' l (by omega) = bStar B0 l (by omega) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hla
      funext col
      rw [bStar, bStar]
      have hrow : ∀ cc : Fin k, (B' ⟨l, by omega⟩ cc : ℚ) = (B0 ⟨l, by omega⟩ cc : ℚ) :=
        fun cc => by rw [hpre l hla]
      have hih : ∀ j : Fin l, bStar B' j.val (by omega) = bStar B0 j.val (by omega) :=
        fun j => ih j.val j.isLt (lt_trans j.isLt hla)
      simp only [hrow, hih]
  have hμ_c : ∀ r j : ℕ, r < c → j < r → |muN B0 r j| ≤ (1 : ℚ) / 2 := by
    intro r j hrc hjr
    rw [muN, dif_pos ⟨lt_of_lt_of_le hrc hck, lt_trans hjr (lt_of_lt_of_le hrc hck)⟩]
    exact hmu0 r (lt_of_lt_of_le hrc hck) j hjr
  have hx_l1 := primal_x_l1_le_10316 B0 hdet0 hac hck hd16 hμ_c hlov x hpr
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hg_ge1 : (1 : ℚ) ≤ |(g : ℚ)| := by
    have h1 : (1 : ℤ) ≤ |g| := Int.one_le_abs hg
    exact_mod_cast h1
  have hmu_bound : ∀ l (hl : l < a), |gsMuQ B' a l hak (by omega)| ≤ 5158 := by
    intro l hl
    have hlk : l < k := by omega
    have hb_l := hbStar_pre l hl
    have hmu_eq : gsMuQ B' a l hak hlk =
        (∑ t ∈ Finset.Ico a c,
          if h : t < k then (x t : ℚ) * gsMuQ B0 t l h (by omega) else 0) / (g : ℚ) := by
      unfold gsMuQ
      rw [hb_l]
      have hdot : (g : ℚ) * gsDot (fun col => (B' ⟨a, hak⟩ col : ℚ)) (bStar B0 l hlk) =
          ∑ t ∈ Finset.Ico a c,
            if h : t < k then (x t : ℚ) * gsDot (fun col => (B0 ⟨t, h⟩ col : ℚ)) (bStar B0 l hlk) else 0 := by
        unfold gsDot
        rw [Finset.mul_sum]
        calc ∑ col : Fin k, (g : ℚ) * ((B' ⟨a, hak⟩ col : ℚ) * bStar B0 l hlk col)
            = ∑ col : Fin k, (∑ t ∈ Finset.Ico a c,
                if h : t < k then (x t : ℚ) * ((B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              have hcQ : (g : ℚ) * (B' ⟨a, hak⟩ col : ℚ) =
                  ∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0 := by
                have hc := congrArg (Int.cast (R := ℚ)) (hcombo col)
                rw [Int.cast_mul, Int.cast_sum] at hc
                rw [hc]
                refine Finset.sum_congr rfl fun t _ => by split_ifs <;> push_cast <;> rfl
              rw [← mul_assoc, hcQ, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => ?_
              split_ifs <;> ring
          _ = ∑ t ∈ Finset.Ico a c,
                if h : t < k then (x t : ℚ) * (∑ col : Fin k, (B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              split_ifs
              · rw [Finset.mul_sum]
              · simp
      have hdot_div : gsDot (fun col => (B' ⟨a, hak⟩ col : ℚ)) (bStar B0 l hlk) =
          (∑ t ∈ Finset.Ico a c,
            if h : t < k then (x t : ℚ) * gsDot (fun col => (B0 ⟨t, h⟩ col : ℚ)) (bStar B0 l hlk) else 0) / (g : ℚ) :=
        eq_div_of_mul_eq hgQ (by rw [mul_comm]; exact hdot)
      rw [hdot_div, div_right_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · ring
      · simp
    rw [hmu_eq, abs_div]
    have hnum : |∑ t ∈ Finset.Ico a c,
        if h : t < k then (x t : ℚ) * gsMuQ B0 t l h (by omega) else 0| ≤
        ((1 : ℚ) / 2) * ∑ t ∈ Finset.Ico a c, |(x t : ℚ)| := by
      calc _ ≤ ∑ t ∈ Finset.Ico a c,
              |if h : t < k then (x t : ℚ) * gsMuQ B0 t l h (by omega) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Ico a c, ((1 : ℚ) / 2) * |(x t : ℚ)| := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck
            have hlt_t : l < t := by have := (Finset.mem_Ico.mp ht).1; omega
            rw [dif_pos htk, abs_mul]
            have hm := hmu0 t htk l hlt_t
            nlinarith [abs_nonneg (x t : ℚ)]
        _ = ((1 : ℚ) / 2) * ∑ t ∈ Finset.Ico a c, |(x t : ℚ)| := (Finset.mul_sum _ _ _).symm
    have hdiv_le : |∑ t ∈ Finset.Ico a c,
        if h : t < k then (x t : ℚ) * gsMuQ B0 t l h (by omega) else 0| / |(g : ℚ)| ≤
        |∑ t ∈ Finset.Ico a c,
          if h : t < k then (x t : ℚ) * gsMuQ B0 t l h (by omega) else 0| :=
      div_le_self (abs_nonneg _) hg_ge1
    linarith
  refine ⟨5158, by norm_num, hmu_bound, ?_, ?_⟩
  · have hp : ((3 : ℚ) / 2) ^ a ≤ ((3 : ℚ) / 2) ^ 23 := pow_le_pow_right₀ (by norm_num) ha23
    calc ((3 : ℚ) / 2) ^ a * (5158 + 1 / 2)
        ≤ ((3 : ℚ) / 2) ^ 23 * (5158 + 1 / 2) := by nlinarith
      _ < (2 : ℚ) ^ 60 := by norm_num
  · have hp : ((3 : ℚ) / 2) ^ a ≤ ((3 : ℚ) / 2) ^ 23 := pow_le_pow_right₀ (by norm_num) ha23
    have haQ : (a : ℚ) ≤ 23 := by exact_mod_cast ha23
    have hq : ((3 : ℚ) / 2) ^ a * (5158 + 1 / 2) ≤ ((3 : ℚ) / 2) ^ 23 * (5158 + 1 / 2) := by nlinarith
    have hsq : (((3 : ℚ) / 2) ^ a * (5158 + 1 / 2)) ^ 2 ≤
        (((3 : ℚ) / 2) ^ 23 * (5158 + 1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hmul : (a : ℚ) * (((3 : ℚ) / 2) ^ a * (5158 + 1 / 2)) ^ 2 ≤
        23 * (((3 : ℚ) / 2) ^ 23 * (5158 + 1 / 2)) ^ 2 :=
      mul_le_mul haQ hsq (sq_nonneg _) (by norm_num)
    calc (2 : ℚ) ^ 59 * (1 + (a : ℚ) * (((3 : ℚ) / 2) ^ a * (5158 + 1 / 2)) ^ 2)
        ≤ (2 : ℚ) ^ 59 * (1 + 23 * (((3 : ℚ) / 2) ^ 23 * (5158 + 1 / 2)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 : ℚ) ^ 122 := by norm_num

end PrimalL1AndCert

section DualColL1AndCert

variable {k : ℕ}

/-- Column-L1 norm of a matrix column `col`. -/
def colL1 (U : Matrix (Fin k) (Fin k) ℤ) (col : Fin k) : ℚ :=
  ∑ t : Fin k, |(U t col : ℚ)|

/-- One step of the left-to-right dual Euclid column-L1 recurrence:
if column `j` of `U` has L1 norm `≤ C` and column `j + 1` of `U` is `e_{j+1}` (L1 norm `1`),
and `U' = U * U1` combines them via `col' j = α • col j + β • e_{j+1}` (`|α|, |β| ≤ M_u`)
and `col' (j+1) = u • col j + v • e_{j+1}` (`|u|, |v| ≤ 1`), then
`colL1 U' j ≤ M_u * (C + 1)` and `colL1 U' (j+1) ≤ C + 1`. -/
theorem colL1_dual_adj2_step (U U1 : Matrix (Fin k) (Fin k) ℤ)
    {j : ℕ} (hj1 : j + 1 < k) {M_u C : ℚ} (hMu : 0 ≤ M_u)
    (hCj : colL1 U ⟨j, by omega⟩ ≤ C)
    (hCj1 : colL1 U ⟨j + 1, hj1⟩ ≤ 1)
    (hU1_j : ∀ t : Fin k, t ≠ ⟨j, by omega⟩ → t ≠ ⟨j + 1, hj1⟩ → U1 t ⟨j, by omega⟩ = 0)
    (hU1_j1 : ∀ t : Fin k, t ≠ ⟨j, by omega⟩ → t ≠ ⟨j + 1, hj1⟩ → U1 t ⟨j + 1, hj1⟩ = 0)
    (hα : |(U1 ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ)| ≤ M_u)
    (hβ : |(U1 ⟨j + 1, hj1⟩ ⟨j, by omega⟩ : ℚ)| ≤ M_u)
    (hu : |(U1 ⟨j, by omega⟩ ⟨j + 1, hj1⟩ : ℚ)| ≤ 1)
    (hv : |(U1 ⟨j + 1, hj1⟩ ⟨j + 1, hj1⟩ : ℚ)| ≤ 1) :
    colL1 (U * U1) ⟨j, by omega⟩ ≤ M_u * (C + 1) ∧
    colL1 (U * U1) ⟨j + 1, hj1⟩ ≤ C + 1 := by
  have hne : (⟨j, by omega⟩ : Fin k) ≠ ⟨j + 1, hj1⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hcol_bound : ∀ (c0 : Fin k) (A B : ℚ), 0 ≤ A → 0 ≤ B →
      (∀ t : Fin k, t ≠ ⟨j, by omega⟩ → t ≠ ⟨j + 1, hj1⟩ → U1 t c0 = 0) →
      |(U1 ⟨j, by omega⟩ c0 : ℚ)| ≤ A → |(U1 ⟨j + 1, hj1⟩ c0 : ℚ)| ≤ B →
      colL1 (U * U1) c0 ≤ A * C + B := by
    intro c0 A B hA hB hzero h1 h2
    unfold colL1
    have hmul_entry : ∀ r : Fin k, ((U * U1) r c0 : ℚ) =
        (U r ⟨j, by omega⟩ : ℚ) * (U1 ⟨j, by omega⟩ c0 : ℚ) +
        (U r ⟨j + 1, hj1⟩ : ℚ) * (U1 ⟨j + 1, hj1⟩ c0 : ℚ) := by
      intro r
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_eq_add ⟨j, by omega⟩ ⟨j + 1, hj1⟩ hne]
      · intro t _ ⟨ht1, ht2⟩; rw [hzero t ht1 ht2, Int.cast_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ r : Fin k, |((U * U1) r c0 : ℚ)|
        ≤ ∑ r : Fin k, (A * |(U r ⟨j, by omega⟩ : ℚ)| + B * |(U r ⟨j + 1, hj1⟩ : ℚ)|) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hmul_entry r]
          calc |(U r ⟨j, by omega⟩ : ℚ) * (U1 ⟨j, by omega⟩ c0 : ℚ) +
                (U r ⟨j + 1, hj1⟩ : ℚ) * (U1 ⟨j + 1, hj1⟩ c0 : ℚ)|
              ≤ |(U r ⟨j, by omega⟩ : ℚ) * (U1 ⟨j, by omega⟩ c0 : ℚ)| +
                |(U r ⟨j + 1, hj1⟩ : ℚ) * (U1 ⟨j + 1, hj1⟩ c0 : ℚ)| := abs_add_le _ _
            _ = |(U r ⟨j, by omega⟩ : ℚ)| * |(U1 ⟨j, by omega⟩ c0 : ℚ)| +
                |(U r ⟨j + 1, hj1⟩ : ℚ)| * |(U1 ⟨j + 1, hj1⟩ c0 : ℚ)| := by rw [abs_mul, abs_mul]
            _ ≤ A * |(U r ⟨j, by omega⟩ : ℚ)| + B * |(U r ⟨j + 1, hj1⟩ : ℚ)| := by
                have p1 : |(U r ⟨j, by omega⟩ : ℚ)| * |(U1 ⟨j, by omega⟩ c0 : ℚ)| ≤
                    A * |(U r ⟨j, by omega⟩ : ℚ)| := by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                have p2 : |(U r ⟨j + 1, hj1⟩ : ℚ)| * |(U1 ⟨j + 1, hj1⟩ c0 : ℚ)| ≤
                    B * |(U r ⟨j + 1, hj1⟩ : ℚ)| := by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
                linarith
      _ = A * colL1 U ⟨j, by omega⟩ + B * colL1 U ⟨j + 1, hj1⟩ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ A * C + B := by
          have p1 : A * colL1 U ⟨j, by omega⟩ ≤ A * C := mul_le_mul_of_nonneg_left hCj hA
          have p2 : B * colL1 U ⟨j + 1, hj1⟩ ≤ B * 1 := mul_le_mul_of_nonneg_left hCj1 hB
          linarith
  constructor
  · have h := hcol_bound ⟨j, by omega⟩ M_u M_u hMu hMu hU1_j hα hβ
    linarith
  · have h := hcol_bound ⟨j + 1, hj1⟩ 1 1 zero_le_one zero_le_one hU1_j1 hu hv
    linarith

/-- Column-L1 bound → direct `|gsMuQ|` bound for `l < a` under any `IsWindowUnimodular k a c U`. -/
theorem dual_colL1_to_mu_le (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hck : c ≤ k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a c U)
    {i : ℕ} (hai : a ≤ i) (hik : i < k)
    {M_col : ℚ} (hcol : colL1 U ⟨i, hik⟩ ≤ M_col)
    (hmu0 : ∀ t (ht : t < k), ∀ l (hl : l < a) (hlt : l < t), |gsMuQ B0 t l ht (by omega)| ≤ (1 : ℚ) / 2) :
    ∀ l (hl : l < a), |gsMuQ (rowTr B0 U) i l hik (by omega)| ≤ M_col := by
  intro l hl
  have h1 := gsMuQ_rowTr_lt_le B0 hdet0 hck hU hl hai hik (fun t ht hlt => hmu0 t ht l hl hlt)
  exact h1.trans hcol

/-- Direct `SrRowDirectCert` witness for any row `i ≤ 32` (`a ≤ i < k`) of `B' = rowTr B0 U`
(`IsWindowUnimodular k a c U`) with `colL1 U i ≤ 1000` (e.g. `≤ 33` after `DualEuclidInsert(23, 33)`)
and `|gsMuQ B' i l| ≤ 1000` for `a ≤ l < i` (vacuous when `i = a`). -/
theorem srRowDirectCert_of_window_colL1 (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hck : c ≤ k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a c U)
    {i : ℕ} (hai : a ≤ i) (hi32 : i ≤ 32) (hik : i < k)
    (hcol : colL1 U ⟨i, hik⟩ ≤ 1000)
    (hmu0 : ∀ t (ht : t < k), ∀ l (hl : l < a) (hlt : l < t), |gsMuQ B0 t l ht (by omega)| ≤ (1 : ℚ) / 2)
    (hmu_win : ∀ l (hl1 : a ≤ l) (hl2 : l < i), |gsMuQ (rowTr B0 U) i l hik (by omega)| ≤ 1000) :
    SrRowDirectCert (rowTr B0 U) i hik := by
  refine srRowDirectCert_of_mu_le_1000 (rowTr B0 U) hi32 hik fun l hl => ?_
  by_cases hla : l < a
  · exact dual_colL1_to_mu_le B0 hdet0 hck hU hai hik hcol hmu0 l hla
  · exact hmu_win l (by omega) hl

end DualColL1AndCert

end HermiteSVP.AepsOpClosure
