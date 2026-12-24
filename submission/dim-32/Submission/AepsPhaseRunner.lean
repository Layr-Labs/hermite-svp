import Submission.EuclidAsm
import Submission.AepsPhasedClosure

/-!
# Phased Schedule Runner & `PrimalEuclidColBnd` / `DualEuclidColBnd` → `SrRowCert` Bridges

1. `bStar_eq_of_prefix_eq` & `gsDot_sq_le`: prefix invariance of `bStar` and Cauchy–Schwarz for `gsDot`.
2. `PrimalEuclidColBnd.row_gt_eq` / `row_lt_eq`: outside-window row preservation.
3. `primal_row_decomp_srRowDirectCert`: discharges `SrRowDirectCert B i hik` for any untouched
   `PrimalEuclidInsert(p, c)` row `p < i < c` (`c ≤ 31 ∧ c - p ≤ 14 ∨ c ≤ 30 ∧ c - p ≤ 15`)
   directly from the subtractive-Euclid decomposition `B i = v • B_orig (i-1) + u • v_i`.
4. `dual_row_colL1_srRowDirectCert`: discharges `SrRowDirectCert B i hik` (`23 ≤ i < 32`)
   for any untouched `DualEuclidInsert(23, 33)` row with `colL1 ≤ 30`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsPhaseRunner

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.EuclidAsm
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.AepsWindowCerts HermiteSVP.AepsPhasedClosure HermiteSVP.Compose

section Helpers

variable {k : ℕ}

/-- Prefix agreement on rows `< p` implies identical `bStar` vectors on `< p`. -/
theorem bStar_eq_of_prefix_eq (B0 B : Fin k → Fin k → ℤ) {p : ℕ} (hpk : p ≤ k)
    (hpre : ∀ r (hr : r < p), B ⟨r, by omega⟩ = B0 ⟨r, by omega⟩) :
    ∀ l (hl : l < p), bStar B l (by omega) = bStar B0 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hlp
    funext col
    rw [bStar, bStar]
    have hrow : ∀ cc : Fin k, (B ⟨l, by omega⟩ cc : ℚ) = (B0 ⟨l, by omega⟩ cc : ℚ) :=
      fun cc => by rw [hpre l hlp]
    have hih : ∀ j : Fin l, bStar B j.val (by omega) = bStar B0 j.val (by omega) :=
      fun j => ih j.val j.isLt (lt_trans j.isLt hlp)
    simp only [hrow, hih]

/-- Cauchy–Schwarz inequality for `gsDot`. -/
theorem gsDot_sq_le (u v : Fin k → ℚ) :
    gsDot u v ^ 2 ≤ gsDot u u * gsDot v v := by
  simpa [gsDot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Orthogonality of `bStar B l` (`p ≤ l`) against every `bStar B0 s` (`s < p`) when `B` agrees
with `B0` on rows `< p`. -/
theorem gsDot_bStar_prefix_zero (B0 B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {p l s : ℕ} (hpk : p ≤ k) (hsp : s < p) (hpl : p ≤ l) (hlk : l < k)
    (hpre : ∀ r (hr : r < p), B ⟨r, by omega⟩ = B0 ⟨r, by omega⟩) :
    gsDot (bStar B0 s (by omega)) (bStar B l hlk) = 0 := by
  rw [← bStar_eq_of_prefix_eq B0 B hpk hpre s hsp]
  rw [gsDot_comm]
  exact (bStar_props B hdet l hlk).1 s (by omega)

/-- Expansion of row `t` of `B0` in its own Gram–Schmidt basis `bStar B0 0 .. bStar B0 t`. -/
theorem row_eq_bStar_sum_Ico (B0 : Fin k → Fin k → ℤ) {t : ℕ} (htk : t < k) (col : Fin k) :
    (B0 ⟨t, htk⟩ col : ℚ) =
      bStar B0 t htk col +
        ∑ s : Fin t, gsMuQ B0 t s.val htk (by omega) * bStar B0 s.val (by omega) col := by
  rw [bStar]
  simp only [gsMuQ, gsSqQ]
  ring

private theorem abs_intCast_eq_natAbs (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem rowTr_one_eq (B : Fin k → Fin k → ℤ) : rowTr B 1 = B := by
  funext r col
  simp only [rowTr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem gsDot_row_bStar_self (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (htk : t < k) :
    gsDot (fun col => (B ⟨t, htk⟩ col : ℚ)) (bStar B t htk) = gsSqQ B t htk := by
  unfold gsSqQ gsDot
  simp_rw [row_eq_bStar_sum_Ico B htk, add_mul, Finset.sum_add_distrib]
  have hz : ∑ col : Fin k, (∑ s : Fin t, gsMuQ B t s.val htk (by omega) * bStar B s.val (by omega) col) * bStar B t htk col = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have ho : gsDot (bStar B s.val (by omega)) (bStar B t htk) = 0 := by
      rw [gsDot_comm]; exact (bStar_props B hdet t htk).1 s.val s.isLt
    unfold gsDot at ho; rw [ho, mul_zero]
  rw [hz, add_zero]

private theorem gsDot_row_bStar_lt (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t s : ℕ} (htk : t < k) (hsk : s < k) (hts : t < s) :
    gsDot (fun col => (B ⟨t, htk⟩ col : ℚ)) (bStar B s hsk) = 0 := by
  unfold gsDot
  simp_rw [row_eq_bStar_sum_Ico B htk, add_mul, Finset.sum_add_distrib]
  have hz1 : ∑ col : Fin k, bStar B t htk col * bStar B s hsk col = 0 := by
    have ho : gsDot (bStar B t htk) (bStar B s hsk) = 0 := by
      rw [gsDot_comm]; exact (bStar_props B hdet s hsk).1 t hts
    exact ho
  have hz2 : ∑ col : Fin k, (∑ r : Fin t, gsMuQ B t r.val htk (by omega) * bStar B r.val (by omega) col) * bStar B s hsk col = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have ho : gsDot (bStar B r.val (by omega)) (bStar B s hsk) = 0 := by
      rw [gsDot_comm]; exact (bStar_props B hdet s hsk).1 r.val (lt_trans r.isLt hts)
    unfold gsDot at ho; rw [ho, mul_zero]
  rw [hz1, hz2, add_zero]

/-- Rows strictly above `j` are fixed by `PrimalEuclidColBnd k p j`. -/
theorem PrimalEuclidColBnd.row_gt_eq {p j : ℕ} {B B' : Fin k → Fin k → ℤ} {x : ℕ → ℤ}
    (hc : PrimalEuclidColBnd k p j B B' x) {r : ℕ} (hr : r < k) (hjr : j < r) :
    B' ⟨r, hr⟩ = B ⟨r, hr⟩ := by
  induction hc with
  | base _ _ => rfl
  | @step j haj hjk B B' x x' U1 hU1 g1 hinv hgcd hw0 hu0 hnz hzero_j hx'_eq hx'_oth hrest ih =>
    have h1 : B' ⟨r, hr⟩ = rowTr B U1 ⟨r, hr⟩ := ih (by omega)
    rw [h1]
    funext col
    simp only [rowTr]
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · have hout : ¬(j - 1 ≤ r ∧ r < j + 1) := by omega
      rw [hU1.id_outside ⟨r, hr⟩ hout ⟨r, hr⟩, if_pos rfl, one_mul]
    · intro t _ hne
      have hout : ¬(j - 1 ≤ r ∧ r < j + 1) := by omega
      rw [hU1.id_outside ⟨r, hr⟩ hout t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Rows strictly below `p` are fixed by `PrimalEuclidColBnd k p j`. -/
theorem PrimalEuclidColBnd.row_lt_eq {p j : ℕ} {B B' : Fin k → Fin k → ℤ} {x : ℕ → ℤ}
    (hc : PrimalEuclidColBnd k p j B B' x) {r : ℕ} (hr : r < k) (hrp : r < p) :
    B' ⟨r, hr⟩ = B ⟨r, hr⟩ := by
  induction hc with
  | base _ _ => rfl
  | @step j haj hjk B B' x x' U1 hU1 g1 hinv hgcd hw0 hu0 hnz hzero_j hx'_eq hx'_oth hrest ih =>
    have h1 : B' ⟨r, hr⟩ = rowTr B U1 ⟨r, hr⟩ := ih
    rw [h1]
    funext col
    simp only [rowTr]
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · have hout : ¬(j - 1 ≤ r ∧ r < j + 1) := by omega
      rw [hU1.id_outside ⟨r, hr⟩ hout ⟨r, hr⟩, if_pos rfl, one_mul]
    · intro t _ hne
      have hout : ¬(j - 1 ≤ r ∧ r < j + 1) := by omega
      rw [hU1.id_outside ⟨r, hr⟩ hout t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Row `r` of `rowTr B (swapMat a b)` is `B (Equiv.swap a b r)`. -/
theorem rowTr_swapMat (B : Fin k → Fin k → ℤ) (a b r : Fin k) :
    rowTr B (swapMat a b) r = B (Equiv.swap a b r) := by
  funext col
  simp only [rowTr, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b r)]
  · simp
  · intro t _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Row `j` of `rowTr B U1` when column `j` of `U1` is supported on `{j - 1, j}`. -/
theorem rowTr_adj2_hi (B : Fin k → Fin k → ℤ) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    {U1 : Matrix (Fin k) (Fin k) ℤ}
    (hzero_j : ∀ t : Fin k, t ≠ ⟨j - 1, by omega⟩ → t ≠ ⟨j, hjk⟩ → U1 t ⟨j, hjk⟩ = 0) :
    ∀ col : Fin k, rowTr B U1 ⟨j, hjk⟩ col =
      U1 ⟨j - 1, by omega⟩ ⟨j, hjk⟩ * B ⟨j - 1, by omega⟩ col +
      U1 ⟨j, hjk⟩ ⟨j, hjk⟩ * B ⟨j, hjk⟩ col := by
  intro col
  have hne : (⟨j - 1, by omega⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp only [rowTr]
  rw [Finset.sum_eq_add ⟨j - 1, by omega⟩ ⟨j, hjk⟩ hne]
  · intro t _ ⟨ht1, ht2⟩; rw [hzero_j t ht1 ht2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end Helpers

/-! ## 2. `PrimalEuclidInsert` Row Decomposition → `SrRowDirectCert` -/

section PrimalRowCert

variable {k : ℕ}

set_option maxHeartbeats 600000 in
/-- Given an untouched `PrimalEuclidInsert(p, c)` row `B i = v • B_orig (i - 1) + u • v_i`
with `g_prev • v_i = ∑_{t ∈ [i, c)} x t • B_orig t`, `g_cur * |v| ≤ |x (i - 1)|`,
`g_cur * |u| ≤ g_prev`, `t_max ∈ [i, c)` the largest nonzero index of `x`,
`B[0..p) = B_orig[0..p)`, and `gsSqQ B l ≥ (37/50)^(l - p) * gsSqQ B_orig t_max` for `p ≤ l < i`,
proves `SrRowDirectCert B i hik` whenever `(c ≤ 31 ∧ c - p ≤ 14) ∨ (c ≤ 30 ∧ c - p ≤ 15)`. -/
theorem primal_row_decomp_srRowDirectCertM (B_orig B : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B_orig).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    {p i c t_max : ℕ} (hpi : p < i) (hic : i < c) (hck : c ≤ k)
    (hitm : i ≤ t_max) (htmc : t_max < c)
    (hc32 : c ≤ 32) (hd16 : c - p ≤ 16)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 53)
    (hpre : ∀ r (hr : r < p), B ⟨r, by omega⟩ = B_orig ⟨r, by omega⟩)
    (hμ : ∀ r s : ℕ, r < c → s < r → |muN B_orig r s| ≤ (1 : ℚ) / 2)
    (hlov : ∀ s (hps : p ≤ s) (hsc : s < c), ∀ r (hpr : p ≤ r) (hrs : r < s),
      gsSqQ B_orig r (by omega) ≤ ((50 : ℚ) / 37) ^ (s - r) * gsSqQ B_orig s (by omega))
    (x : ℕ → ℤ) (hxtm_nz : x t_max ≠ 0)
    (hpr : primalSqNormQ B_orig p c x ≤ gsSqQ B_orig p (by omega))
    (v u g_cur g_prev : ℤ) (v_i : Fin k → ℤ)
    (hgcur_pos : 0 < g_cur.natAbs) (hgprev_pos : 0 < g_prev.natAbs)
    (hv_bnd : g_cur.natAbs * v.natAbs ≤ (x (i - 1)).natAbs)
    (hu_bnd : g_cur.natAbs * u.natAbs ≤ g_prev.natAbs)
    (hrow_i : ∀ col : Fin k, B ⟨i, by omega⟩ col = v * B_orig ⟨i - 1, by omega⟩ col + u * v_i col)
    (hvi : ∀ col : Fin k, g_prev * v_i col =
      ∑ t ∈ Finset.Ico i c, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0)
    (hgs_lo : ∀ l (hpl : p ≤ l) (hli : l < i),
      ((37 : ℚ) / 50) ^ (l - p) * gsSqQ B_orig t_max (by omega) ≤ gsSqQ B l (by omega)) :
    SrRowDirectCertM B i (by omega) := by
  have hik : i < k := by omega
  have hpk : p ≤ k := by omega
  let colL1 : ℚ := ∑ t ∈ Finset.Ico (i - 1) c, |(x t : ℚ)|
  have hcol_nn : 0 ≤ colL1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcol_ge1 : (1 : ℚ) ≤ colL1 := by
    have htm_mem : t_max ∈ Finset.Ico (i - 1) c := Finset.mem_Ico.mpr ⟨by omega, htmc⟩
    have h1 : (1 : ℤ) ≤ |x t_max| := Int.one_le_abs hxtm_nz
    have h1Q : (1 : ℚ) ≤ |(x t_max : ℚ)| := by exact_mod_cast h1
    exact h1Q.trans (Finset.single_le_sum (f := fun t => |(x t : ℚ)|) (fun _ _ => abs_nonneg _) htm_mem)
  have hcol_le : colL1 ≤ ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i) := by
    have h := primal_x_tail_sum_le B_orig hdet0 (p := p) (j := i - 1) (c := c) (by omega) (by omega) hck hμ
      (fun m hpm hmc => by
        by_cases hm : m = p
        · subst hm; simp
        · exact hlov m hpm hmc p le_rfl (by omega)) x hpr
    rwa [show c - 1 - (i - 1) = c - i by omega] at h
  have hgp_ne : (g_prev : ℚ) ≠ 0 := by
    intro h; have : g_prev = 0 := by exact_mod_cast h
    subst this; simp at hgprev_pos
  have hv_le : |(v : ℚ)| ≤ |(x (i - 1) : ℚ)| := by
    have h1 : v.natAbs ≤ (x (i - 1)).natAbs := by
      have : 1 * v.natAbs ≤ g_cur.natAbs * v.natAbs := Nat.mul_le_mul_right _ hgcur_pos
      omega
    have h1Q : (v.natAbs : ℚ) ≤ ((x (i - 1)).natAbs : ℚ) := by exact_mod_cast h1
    simpa only [abs_intCast_eq_natAbs] using h1Q
  have hu_le : |(u : ℚ) / (g_prev : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr hgp_ne)]
    have h1 : u.natAbs ≤ g_prev.natAbs := by
      have : 1 * u.natAbs ≤ g_cur.natAbs * u.natAbs := Nat.mul_le_mul_right _ hgcur_pos
      omega
    have h1Q : (u.natAbs : ℚ) ≤ (g_prev.natAbs : ℚ) := by exact_mod_cast h1
    simpa only [abs_intCast_eq_natAbs] using h1Q
  -- Express `B i` as rational linear combination of `B_orig[i-1..c)`:
  have hBi_eq : ∀ col : Fin k, (B ⟨i, hik⟩ col : ℚ) =
      (v : ℚ) * (B_orig ⟨i - 1, by omega⟩ col : ℚ) +
      ((u : ℚ) / (g_prev : ℚ)) * ∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0 := by
    intro col
    have h1 : (B ⟨i, hik⟩ col : ℚ) = (v : ℚ) * (B_orig ⟨i - 1, by omega⟩ col : ℚ) + (u : ℚ) * (v_i col : ℚ) := by
      exact_mod_cast hrow_i col
    have h2 : (g_prev : ℚ) * (v_i col : ℚ) =
        ∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0 := by
      have hc := congrArg (Int.cast (R := ℚ)) (hvi col)
      rw [Int.cast_mul, Int.cast_sum] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> push_cast <;> rfl
    have h3 : (v_i col : ℚ) =
        (∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0) / (g_prev : ℚ) :=
      eq_div_of_mul_eq hgp_ne (by rw [mul_comm]; exact h2)
    rw [h1, h3]; ring
  -- Helper: inner product of `B i` with any `bStar B_orig s` (`s < c`):
  have hdot_Bi : ∀ s (hs : s < c),
      gsDot (fun col => (B ⟨i, hik⟩ col : ℚ)) (bStar B_orig s (by omega)) =
        (v : ℚ) * gsDot (fun col => (B_orig ⟨i - 1, by omega⟩ col : ℚ)) (bStar B_orig s (by omega)) +
        ((u : ℚ) / (g_prev : ℚ)) *
          ∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig s (by omega)) else 0 := by
    intro s hs
    unfold gsDot
    simp_rw [hBi_eq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · simp_rw [mul_assoc, ← Finset.mul_sum]
    · simp
  -- Coordinate `α s = ⟨B i, bStar B_orig s⟩ / gsSqQ B_orig s` for `s < c`:
  let α : ℕ → ℚ := fun s =>
    if hs : s < k then gsDot (fun col => (B ⟨i, hik⟩ col : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs else 0
  have hα_lt : ∀ s (hs : s < i - 1), |α s| ≤ (1 / 2 : ℚ) * colL1 := by
    intro s hs
    have hsk : s < k := by omega
    have hsc : s < c := by omega
    simp only [α, dif_pos hsk]
    rw [hdot_Bi s hsc, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
    have hmu_im1 : |gsDot (fun col => (B_orig ⟨i - 1, by omega⟩ col : ℚ)) (bStar B_orig s hsk) / gsSqQ B_orig s hsk| ≤ 1 / 2 := by
      have hm := hμ (i - 1) s (by omega) hs
      rw [muN, dif_pos ⟨by omega, hsk⟩] at hm
      exact hm
    have hsum_le : |∑ t ∈ Finset.Ico i c,
        (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig s hsk) else 0) / gsSqQ B_orig s hsk| ≤
        (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
      calc _ ≤ ∑ t ∈ Finset.Ico i c,
              |(if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig s hsk) else 0) / gsSqQ B_orig s hsk| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Ico i c, (1 / 2 : ℚ) * |(x t : ℚ)| := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hti : i ≤ t := (Finset.mem_Ico.mp ht).1
            have htc : t < c := (Finset.mem_Ico.mp ht).2
            have htk : t < k := lt_of_lt_of_le htc hck
            rw [dif_pos htk, mul_div_assoc, abs_mul]
            have hm := hμ t s htc (by omega)
            rw [muN, dif_pos ⟨htk, by omega⟩] at hm
            have : |(x t : ℚ)| * |gsDot (fun col => (B_orig ⟨t, htk⟩ col : ℚ)) (bStar B_orig s hsk) / gsSqQ B_orig s hsk| ≤
                |(x t : ℚ)| * (1 / 2 : ℚ) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
            linarith
        _ = (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := (Finset.mul_sum _ _ _).symm
    have hsplit_col : colL1 = |(x (i - 1) : ℚ)| + ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
      dsimp only [colL1]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i - 1 < c)]
      simp only [show i - 1 + 1 = i by omega]
    have hterm1 : |(v : ℚ) * (gsDot (fun col => (B_orig ⟨i - 1, by omega⟩ col : ℚ)) (bStar B_orig s hsk) / gsSqQ B_orig s hsk)| ≤
        (1 / 2 : ℚ) * |(x (i - 1) : ℚ)| := by
      rw [abs_mul]
      have := mul_le_mul hv_le hmu_im1 (abs_nonneg _) (abs_nonneg _)
      linarith
    have hterm2 : |((u : ℚ) / (g_prev : ℚ)) * ∑ t ∈ Finset.Ico i c,
        (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig s hsk) else 0) / gsSqQ B_orig s hsk| ≤
        (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
      rw [abs_mul]
      have := mul_le_mul hu_le hsum_le (abs_nonneg _) zero_le_one
      linarith
    have htri := abs_add_le
      ((v : ℚ) * (gsDot (fun col => (B_orig ⟨i - 1, by omega⟩ col : ℚ)) (bStar B_orig s hsk) / gsSqQ B_orig s hsk))
      (((u : ℚ) / (g_prev : ℚ)) * ∑ t ∈ Finset.Ico i c,
        (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig s hsk) else 0) / gsSqQ B_orig s hsk)
    linarith
  -- Apply `primal_euclid_row_srRowDirectCertM`!
  refine primal_euclid_row_srRowDirectCertM B hpi hic hik hc32 hd16 hgs hcol_nn hcol_le ?_
  intro l hli
  by_cases hlp : l < p
  · -- Case `l < p`: `bStar B l = bStar B_orig l`, so `|gsMuQ B i l| = |α l| ≤ (1/2) * colL1`!
    have hmu_eq : gsMuQ B i l hik (by omega) = α l := by
      simp only [gsMuQ, gsSqQ, α, dif_pos (by omega : l < k), bStar_eq_of_prefix_eq B_orig B hpk hpre l hlp]
    rw [hmu_eq]
    have h1 := hα_lt l (by omega)
    have hpow : (1 : ℚ) ≤ ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p)) := one_le_pow₀ (by norm_num)
    nlinarith
  · -- Case `p ≤ l < i`: project `B i` orthogonal to `B_orig[0..p)` and use Cauchy–Schwarz!
    have hpl : p ≤ l := by omega
    -- Check `α (i - 1)` bound: `|α (i - 1)| ≤ colL1`
    have hα_im1 : |α (i - 1)| ≤ colL1 := by
      have him1k : i - 1 < k := by omega
      simp only [α, dif_pos him1k]
      rw [hdot_Bi (i - 1) (by omega), add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
      have hself : gsDot (fun col => (B_orig ⟨i - 1, him1k⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) / gsSqQ B_orig (i - 1) him1k = 1 := by
        have hpos := (bStar_props B_orig hdet0 (i - 1) him1k).2.1
        rw [gsDot_row_bStar_self B_orig hdet0 him1k]; exact div_self hpos.ne'
      have hsum_le : |∑ t ∈ Finset.Ico i c,
          (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) else 0) / gsSqQ B_orig (i - 1) him1k| ≤
          (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
        calc _ ≤ ∑ t ∈ Finset.Ico i c,
                |(if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) else 0) / gsSqQ B_orig (i - 1) him1k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.Ico i c, (1 / 2 : ℚ) * |(x t : ℚ)| := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hti : i ≤ t := (Finset.mem_Ico.mp ht).1
              have htc : t < c := (Finset.mem_Ico.mp ht).2
              have htk : t < k := lt_of_lt_of_le htc hck
              rw [dif_pos htk, mul_div_assoc, abs_mul]
              have hm := hμ t (i - 1) htc (by omega)
              rw [muN, dif_pos ⟨htk, him1k⟩, gsMuQ] at hm
              change |gsDot (fun col => (B_orig ⟨t, htk⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) /
                  gsSqQ B_orig (i - 1) him1k| ≤ 1 / 2 at hm
              have := mul_le_mul_of_nonneg_left hm (abs_nonneg (x t : ℚ))
              linarith
          _ = (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := (Finset.mul_sum _ _ _).symm
      have hsplit_col : colL1 = |(x (i - 1) : ℚ)| + ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
        dsimp only [colL1]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i - 1 < c)]
        simp only [show i - 1 + 1 = i by omega]
      rw [hself, mul_one]
      have htri := abs_add_le (v : ℚ)
        (((u : ℚ) / (g_prev : ℚ)) * ∑ t ∈ Finset.Ico i c,
          (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) else 0) / gsSqQ B_orig (i - 1) him1k)
      have hterm2 : |((u : ℚ) / (g_prev : ℚ)) * ∑ t ∈ Finset.Ico i c,
          (if h : t < k then (x t : ℚ) * gsDot (fun col => (B_orig ⟨t, h⟩ col : ℚ)) (bStar B_orig (i - 1) him1k) else 0) / gsSqQ B_orig (i - 1) him1k| ≤
          (1 / 2 : ℚ) * ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := by
        rw [abs_mul]; have := mul_le_mul hu_le hsum_le (abs_nonneg _) zero_le_one; linarith
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico i c, |(x t : ℚ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    -- Check `α s` for `i ≤ s < c`: `α s = (u / g_prev) * primalCoord B_orig c x s`
    have hα_ge : ∀ s (his : i ≤ s) (hsc : s < c),
        α s = ((u : ℚ) / (g_prev : ℚ)) * primalCoord B_orig c x s := by
      intro s his hsc
      have hsk : s < k := by omega
      simp only [α, dif_pos hsk]
      rw [hdot_Bi s hsc]
      have hzero_im1 : gsDot (fun col => (B_orig ⟨i - 1, by omega⟩ col : ℚ)) (bStar B_orig s hsk) = 0 :=
        gsDot_row_bStar_lt B_orig hdet0 (by omega) hsk (by omega)
      rw [hzero_im1, mul_zero, zero_add, mul_div_assoc, Finset.sum_div]
      congr 1
      unfold primalCoord
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left his)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hst : s ≤ t := (Finset.mem_Ico.mp ht).1
        have htc : t < c := (Finset.mem_Ico.mp ht).2
        have htk : t < k := lt_of_lt_of_le htc hck
        rw [dif_pos htk, mul_div_assoc]
        by_cases heq : s = t
        · subst heq
          have hpos := (bStar_props B_orig hdet0 s hsk).2.1
          rw [gsDot_row_bStar_self B_orig hdet0 hsk, div_self hpos.ne', uN, if_neg (lt_irrefl _), if_pos rfl]
          ring
        · have hslt : s < t := by omega
          rw [uN, if_pos hslt, muN, dif_pos ⟨htk, hsk⟩]
          simp only [gsMuQ, gsSqQ]; ring
      · intro t ht hnot
        have hts : t < s := by
          simp only [Finset.mem_Ico] at ht hnot; omega
        have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck
        rw [dif_pos htk, gsDot_row_bStar_lt B_orig hdet0 htk hsk hts, mul_zero, zero_div]
    -- Define `w := π_p(B i) = ∑ s ∈ Ico p c, α s • bStar B_orig s`
    let w : Fin k → ℚ := fun col =>
      ∑ s ∈ Finset.Ico p c, if h : s < k then α s * bStar B_orig s h col else 0
    -- Verify `gsDot (B i) (bStar B l) = gsDot w (bStar B l)` (since `B i = ∑_{s < c} α s • bStar B_orig s`
    -- and `bStar B l` is orthogonal to `bStar B_orig s` for `s < p`!)
    have hBi_expand : ∀ col : Fin k, (B ⟨i, hik⟩ col : ℚ) =
        ∑ s ∈ Finset.range c, if h : s < k then α s * bStar B_orig s h col else 0 := by
      intro col
      -- Both sides are linear combinations of `B_orig[0..c)` with the same inner products against `bStar B_orig 0..c-1`!
      -- Directly expand `B_orig t` using `row_eq_bStar_sum_Ico`!
      have hexp_row : ∀ t (htc : t < c), (B_orig ⟨t, by omega⟩ col : ℚ) =
          ∑ s ∈ Finset.range c, if hs : s < k then
            (gsDot (fun cc => (B_orig ⟨t, by omega⟩ cc : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs) * bStar B_orig s hs col
          else 0 := by
        intro t htc
        have htk : t < k := by omega
        rw [row_eq_bStar_sum_Ico B_orig htk col]
        have hsub : Finset.range (t + 1) ⊆ Finset.range c := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_range_succ, dif_pos htk,
              gsDot_row_bStar_self B_orig hdet0 htk, div_self (bStar_props B_orig hdet0 t htk).2.1.ne', one_mul,
              add_comm]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [dif_pos (by omega : s.val < k)]; rfl
        · intro s hs hnot
          have hts : t < s := by simp only [Finset.mem_range] at hs hnot; omega
          split_ifs with hsk
          · rw [gsDot_row_bStar_lt B_orig hdet0 htk hsk hts, zero_div, zero_mul]
          · rfl
      rw [hBi_eq col, hexp_row (i - 1) (by omega)]
      -- Pull `∑ s ∈ range c` to the outside
      have hsum_pull : ∑ t ∈ Finset.Ico i c,
          (if h : t < k then (x t : ℚ) * ∑ s ∈ Finset.range c, if hs : s < k then
              (gsDot (fun cc => (B_orig ⟨t, h⟩ cc : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs) * bStar B_orig s hs col
            else 0 else 0) =
          ∑ s ∈ Finset.range c, if hs : s < k then
            ((∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * gsDot (fun cc => (B_orig ⟨t, h⟩ cc : ℚ)) (bStar B_orig s hs) else 0) / gsSqQ B_orig s hs) * bStar B_orig s hs col
          else 0 := by
        calc _ = ∑ t ∈ Finset.Ico i c, ∑ s ∈ Finset.range c,
                  if h : t < k then if hs : s < k then
                    ((x t : ℚ) * gsDot (fun cc => (B_orig ⟨t, h⟩ cc : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs) * bStar B_orig s hs col
                  else 0 else 0 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck
              rw [dif_pos htk, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs <;> ring
          _ = ∑ s ∈ Finset.range c, ∑ t ∈ Finset.Ico i c,
                  if h : t < k then if hs : s < k then
                    ((x t : ℚ) * gsDot (fun cc => (B_orig ⟨t, h⟩ cc : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs) * bStar B_orig s hs col
                  else 0 else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs with hs
              · rw [Finset.sum_div, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                split_ifs <;> ring
              · simp
      -- Rewrite LHS using `hsum_pull`
      have hlhs : (v : ℚ) * (∑ s ∈ Finset.range c, if hs : s < k then
            (gsDot (fun cc => (B_orig ⟨i - 1, by omega⟩ cc : ℚ)) (bStar B_orig s hs) / gsSqQ B_orig s hs) * bStar B_orig s hs col else 0) +
          ((u : ℚ) / (g_prev : ℚ)) * (∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0) =
          ∑ s ∈ Finset.range c, if hs : s < k then α s * bStar B_orig s hs col else 0 := by
        have hinner : (∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0) =
            ∑ s ∈ Finset.range c, if hs : s < k then
              ((∑ t ∈ Finset.Ico i c, if h : t < k then (x t : ℚ) * gsDot (fun cc => (B_orig ⟨t, h⟩ cc : ℚ)) (bStar B_orig s hs) else 0) / gsSqQ B_orig s hs) * bStar B_orig s hs col
            else 0 := by
          rw [← hsum_pull]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htc : t < c := (Finset.mem_Ico.mp ht).2
          have htk : t < k := lt_of_lt_of_le htc hck
          rw [dif_pos htk, dif_pos htk, hexp_row t htc]
        rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs_mem => ?_
        have hsc : s < c := Finset.mem_range.mp hs_mem
        split_ifs with hs
        · simp only [α, dif_pos hs, hdot_Bi s hsc]; ring
        · ring
      -- Note: the `rw [hBi_eq col, hexp_row (i - 1) (by omega)]` above already rewrote `B_orig ⟨i-1⟩`
      -- so we close directly via `hlhs`!
      exact hlhs
    have hdot_w : gsDot (fun col => (B ⟨i, hik⟩ col : ℚ)) (bStar B l (by omega)) =
        gsDot w (bStar B l (by omega)) := by
      have hsplit : ∀ col : Fin k, (B ⟨i, hik⟩ col : ℚ) =
          (∑ s ∈ Finset.range p, if h : s < k then α s * bStar B_orig s h col else 0) + w col := by
        intro col
        rw [hBi_expand col]
        dsimp only [w]
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ c)]
      unfold gsDot
      simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
      have hpre_zero : ∑ col : Fin k,
          (∑ s ∈ Finset.range p, if h : s < k then α s * bStar B_orig s h col else 0) * bStar B l (by omega) col = 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hsp : s < p := Finset.mem_range.mp hs
        have hsk : s < k := by omega
        simp_rw [dif_pos hsk, mul_assoc, ← Finset.mul_sum]
        have hz : gsDot (bStar B_orig s hsk) (bStar B l (by omega)) = 0 :=
          gsDot_bStar_prefix_zero B_orig B hdet hpk hsp hpl (by omega) hpre
        unfold gsDot at hz
        rw [hz, mul_zero]
      rw [hpre_zero, zero_add]
    -- Compute `gsDot w w = ∑ s ∈ Ico p c, α s ^ 2 * gsSqQ B_orig s` by orthogonality of `bStar B_orig`!
    have hww : gsDot w w = ∑ s ∈ Finset.Ico p c, if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0 := by
      unfold gsDot
      simp_rw [show ∀ col, w col * w col =
        ∑ s ∈ Finset.Ico p c, (if h : s < k then α s * bStar B_orig s h col else 0) * w col
        from fun col => by dsimp only [w]; rw [Finset.sum_mul]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsc : s < c := (Finset.mem_Ico.mp hs).2
      have hsk : s < k := lt_of_lt_of_le hsc hck
      simp_rw [dif_pos hsk, show ∀ col, α s * bStar B_orig s hsk col * w col =
        ∑ t ∈ Finset.Ico p c, if ht : t < k then (α s * α t) * (bStar B_orig s hsk col * bStar B_orig t ht col) else 0
        from fun col => by dsimp only [w]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring]
      rw [Finset.sum_comm, Finset.sum_eq_single s]
      · simp_rw [dif_pos hsk, ← Finset.mul_sum]
        simp only [gsSqQ, gsDot, sq]
      · intro t ht hne
        have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck
        simp_rw [dif_pos htk, ← Finset.mul_sum]
        have horth : gsDot (bStar B_orig s hsk) (bStar B_orig t htk) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (bStar_props B_orig hdet0 s hsk).1 t hlt
          · rw [gsDot_comm]; exact (bStar_props B_orig hdet0 t htk).1 s hgt
        unfold gsDot at horth; rw [horth, mul_zero]
      · intro h; exact absurd hs h
    -- Bound `gsDot w w ≤ 3 * colL1^2 * (50/37)^(c - 1 - p) * gsSqQ B_orig t_max`:
    have hgs_tm_pos : 0 < gsSqQ B_orig t_max (by omega) := (bStar_props B_orig hdet0 t_max (by omega)).2.1
    have hgs_le_tm : ∀ s (hps : p ≤ s) (hsc : s ≤ t_max),
        gsSqQ B_orig s (by omega) ≤ ((50 : ℚ) / 37) ^ (t_max - s) * gsSqQ B_orig t_max (by omega) := by
      intro s hps hsc
      by_cases heq : s = t_max
      · subst heq; simp
      · exact hlov t_max (by omega) htmc s hps (by omega)
    have hww_le : gsDot w w ≤ 3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by
      rw [hww, ← Finset.sum_Ico_consecutive _ (by omega : p ≤ i - 1) (by omega : i - 1 ≤ c),
          ← Finset.sum_Ico_consecutive _ (by omega : i - 1 ≤ i) (by omega : i ≤ c)]
      -- Part 1: `s ∈ [p, i - 1)`
      have hp1 : (∑ s ∈ Finset.Ico p (i - 1), if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0) ≤
          ((50 : ℚ) / 52) * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by
        calc _ ≤ ∑ s ∈ Finset.Ico p (i - 1),
                  ((1 / 4 : ℚ) * colL1 ^ 2) * (((50 : ℚ) / 37) ^ (t_max - s) * gsSqQ B_orig t_max (by omega)) := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hps : p ≤ s := (Finset.mem_Ico.mp hs).1
              have hsi : s < i - 1 := (Finset.mem_Ico.mp hs).2
              have hsk : s < k := by omega
              rw [dif_pos hsk]
              have hα2 : α s ^ 2 ≤ (1 / 4 : ℚ) * colL1 ^ 2 := by
                have h := pow_le_pow_left₀ (abs_nonneg _) (hα_lt s hsi) 2
                rw [sq_abs] at h; linarith
              exact mul_le_mul hα2 (hgs_le_tm s hps (by omega)) (bStar_props B_orig hdet0 s hsk).2.1.le (by positivity)
          _ = ((1 / 4 : ℚ) * colL1 ^ 2 * gsSqQ B_orig t_max (by omega)) *
                ∑ s ∈ Finset.Ico p (i - 1), ((50 : ℚ) / 37) ^ (t_max - s) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          _ ≤ ((1 / 4 : ℚ) * colL1 ^ 2 * gsSqQ B_orig t_max (by omega)) *
                (((50 : ℚ) / 13) * ((50 : ℚ) / 37) ^ (c - 1 - p)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsub : ∑ s ∈ Finset.Ico p (i - 1), ((50 : ℚ) / 37) ^ (t_max - s) ≤
                  ∑ r ∈ Finset.range (t_max - p + 1), ((50 : ℚ) / 37) ^ r := by
                have hbij : ∑ s ∈ Finset.Ico p (i - 1), ((50 : ℚ) / 37) ^ (t_max - s) =
                    ∑ r ∈ Finset.Ico (t_max - (i - 1) + 1) (t_max - p + 1), ((50 : ℚ) / 37) ^ r := by
                  refine Finset.sum_bij (fun s _ => t_max - s) ?_ ?_ ?_ ?_
                  · intro s hs; simp only [Finset.mem_Ico] at hs ⊢; omega
                  · intro s1 hs1 s2 hs2 heq; simp only [Finset.mem_Ico] at hs1 hs2; omega
                  · intro r hr; simp only [Finset.mem_Ico] at hr
                    exact ⟨t_max - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro _ _; rfl
                rw [hbij]
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
                · intro _ _ _; positivity
              have hgeom : ∑ r ∈ Finset.range (t_max - p + 1), ((50 : ℚ) / 37) ^ r ≤
                  ((50 : ℚ) / 13) * ((50 : ℚ) / 37) ^ (t_max - p) := by
                have hmul := geom_sum_mul ((50 : ℚ) / 37) (t_max - p + 1)
                rw [pow_succ] at hmul; linarith
              have hpow : ((50 : ℚ) / 37) ^ (t_max - p) ≤ ((50 : ℚ) / 37) ^ (c - 1 - p) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc _ ≤ ((50 : ℚ) / 13) * ((50 : ℚ) / 37) ^ (t_max - p) := hsub.trans hgeom
                _ ≤ ((50 : ℚ) / 13) * ((50 : ℚ) / 37) ^ (c - 1 - p) :=
                    mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = ((50 : ℚ) / 52) * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by ring
      -- Part 2: `s = i - 1`
      have hp2 : (∑ s ∈ Finset.Ico (i - 1) i, if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0) ≤
          colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by
        rw [show Finset.Ico (i - 1) i = {i - 1} by ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
            Finset.sum_singleton, dif_pos (by omega : i - 1 < k)]
        have hα2 : α (i - 1) ^ 2 ≤ colL1 ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hα_im1 2; rwa [sq_abs] at this
        have hgs_im1 := (hgs_le_tm (i - 1) (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : t_max - (i - 1) ≤ c - 1 - p)) hgs_tm_pos.le)
        have := mul_le_mul hα2 hgs_im1 (bStar_props B_orig hdet0 (i - 1) (by omega)).2.1.le (sq_nonneg _)
        linarith
      -- Part 3: `s ∈ [i, c)`
      have hp3 : (∑ s ∈ Finset.Ico i c, if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0) ≤
          colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by
        have hsum_eq : (∑ s ∈ Finset.Ico i c, if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0) =
            ((u : ℚ) / (g_prev : ℚ)) ^ 2 * ∑ s ∈ Finset.Ico i c, gsSqN B_orig s * primalCoord B_orig c x s ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have his : i ≤ s := (Finset.mem_Ico.mp hs).1
          have hsc : s < c := (Finset.mem_Ico.mp hs).2
          have hsk : s < k := lt_of_lt_of_le hsc hck
          rw [dif_pos hsk, hα_ge s his hsc, ← gsSqQ_eq_gsSqN B_orig hsk]; ring
        have hsub_pr : ∑ s ∈ Finset.Ico i c, gsSqN B_orig s * primalCoord B_orig c x s ^ 2 ≤
            primalSqNormQ B_orig p c x := by
          unfold primalSqNormQ
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
          intro s hs _
          exact mul_nonneg (gsSqN_pos B_orig hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hck)).le (sq_nonneg _)
        have hu2 : ((u : ℚ) / (g_prev : ℚ)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hu_le 2; simpa [sq_abs] using this
        have hpr_nn : 0 ≤ primalSqNormQ B_orig p c x := primalSqNormQ_nonneg B_orig hdet0 hck x
        have h1 : (∑ s ∈ Finset.Ico i c, if h : s < k then α s ^ 2 * gsSqQ B_orig s h else 0) ≤
            gsSqQ B_orig p (by omega) := by
          rw [hsum_eq]
          calc _ ≤ 1 * primalSqNormQ B_orig p c x :=
                mul_le_mul hu2 hsub_pr (Finset.sum_nonneg fun s hs =>
                  mul_nonneg (gsSqN_pos B_orig hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hck)).le (sq_nonneg _)) zero_le_one
            _ ≤ gsSqQ B_orig p (by omega) := by rw [one_mul]; exact hpr
        have h2 := h1.trans ((hgs_le_tm p le_rfl (by omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : t_max - p ≤ c - 1 - p)) hgs_tm_pos.le))
        have hcol2 : (1 : ℚ) ≤ colL1 ^ 2 := by nlinarith
        have h3 : ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) ≤
            colL1 ^ 2 * (((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega)) := by
          simpa using mul_le_mul_of_nonneg_right hcol2
            (by positivity : 0 ≤ ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega))
        calc _ ≤ ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := h2
          _ ≤ colL1 ^ 2 * (((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega)) := h3
          _ = _ := by ring
      have hnonneg : 0 ≤ colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) := by positivity
      linarith
    -- Now Cauchy–Schwarz: `gsMuQ B i l ^ 2 * gsSqQ B l ≤ gsDot w w`!
    have hgs_l_pos : 0 < gsSqQ B l (by omega) := (bStar_props B hdet l (by omega)).2.1
    have hcs : gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤ gsDot w w := by
      have h := gsDot_sq_le w (bStar B l (by omega))
      unfold gsMuQ
      rw [hdot_w, div_pow]
      have hsq_pos : 0 < gsSqQ B l (by omega) ^ 2 := sq_pos_of_pos hgs_l_pos
      have heq : gsDot w (bStar B l (by omega)) ^ 2 / gsSqQ B l (by omega) ^ 2 * gsSqQ B l (by omega) =
          gsDot w (bStar B l (by omega)) ^ 2 / gsSqQ B l (by omega) := by
        field_simp [hgs_l_pos.ne']
      change gsDot w (bStar B l (by omega)) ^ 2 / gsSqQ B l (by omega) ^ 2 * gsSqQ B l (by omega) ≤ gsDot w w
      rw [heq, div_le_iff₀ hgs_l_pos]
      simpa only [gsSqQ] using h
    have hlo_l := hgs_lo l hpl hli
    have hpow_l : ((37 : ℚ) / 50) ^ (i - 1 - p) ≤ ((37 : ℚ) / 50) ^ (l - p) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hgs_l_ge : ((37 : ℚ) / 50) ^ (i - 1 - p) * gsSqQ B_orig t_max (by omega) ≤ gsSqQ B l (by omega) :=
      (mul_le_mul_of_nonneg_right hpow_l hgs_tm_pos.le).trans hlo_l
    have hmu_sq : gsMuQ B i l hik (by omega) ^ 2 ≤
        (2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := by
      have h1 : gsMuQ B i l hik (by omega) ^ 2 * (((37 : ℚ) / 50) ^ (i - 1 - p) * gsSqQ B_orig t_max (by omega)) ≤
          3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) :=
        (mul_le_mul_of_nonneg_left hgs_l_ge (sq_nonneg _)).trans (hcs.trans hww_le)
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 50 / 37) (i - 1 - p))
      have hcancel : ((37 : ℚ) / 50) ^ (i - 1 - p) * ((50 : ℚ) / 37) ^ (i - 1 - p) = 1 := by
        rw [← mul_pow]; norm_num
      have h2 : gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B_orig t_max (by omega) ≤
          3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) * gsSqQ B_orig t_max (by omega) := by
        have hpow_add : ((50 : ℚ) / 37) ^ (c - 1 - p) * ((50 : ℚ) / 37) ^ (i - 1 - p) =
            ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) := by
          rw [← pow_add, show (c - 1 - p) + (i - 1 - p) = c - p - 2 + (i - p) by omega]
        calc _ = gsMuQ B i l hik (by omega) ^ 2 * (((37 : ℚ) / 50) ^ (i - 1 - p) * gsSqQ B_orig t_max (by omega)) *
                  ((50 : ℚ) / 37) ^ (i - 1 - p) := by
                have : ((37 : ℚ) / 50) ^ (i - 1 - p) * ((50 : ℚ) / 37) ^ (i - 1 - p) = 1 := hcancel
                calc _ = gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B_orig t_max (by omega) *
                          (((37 : ℚ) / 50) ^ (i - 1 - p) * ((50 : ℚ) / 37) ^ (i - 1 - p)) := by rw [this, mul_one]
                  _ = _ := by ring
          _ ≤ 3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - 1 - p) * gsSqQ B_orig t_max (by omega) *
                  ((50 : ℚ) / 37) ^ (i - 1 - p) := hmul
          _ = 3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) * gsSqQ B_orig t_max (by omega) := by
                rw [← hpow_add]; ring
      have h3 : gsMuQ B i l hik (by omega) ^ 2 ≤ 3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) :=
        le_of_mul_le_mul_right h2 hgs_tm_pos
      have h4 : ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) ≤ (((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (50 : ℚ) / 37 ≤ ((7 : ℚ) / 6) ^ 2) _
      have h5 : 3 * colL1 ^ 2 * ((50 : ℚ) / 37) ^ (c - p - 2 + (i - p)) ≤
          4 * colL1 ^ 2 * (((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := by
        have hmul4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 * colL1 ^ 2)
        have hnn4 : 0 ≤ colL1 ^ 2 * (((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := by positivity
        linarith
      calc gsMuQ B i l hik (by omega) ^ 2
          ≤ 4 * colL1 ^ 2 * (((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := h3.trans h5
        _ = (2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) ^ 2 := by ring
    by_contra hgt; push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (by positivity) (by decide : 2 ≠ 0)
    rw [sq_abs] at hlt
    linarith

end PrimalRowCert

/-! ## 3. `PrimalEuclidColBnd` & `DualEuclidColBnd` Chain Extraction -/

section ChainExtraction

variable {k : ℕ}

/-- Auxiliary induction for `primal_colBnd_row_decomp` tracking the running combination at index `j`. -/
private theorem primal_colBnd_row_decomp_aux {p c : ℕ} (hck : c ≤ k)
    (B_orig : Fin k → Fin k → ℤ) (x_orig : ℕ → ℤ)
    {j : ℕ} (hjc : j < c) {B B' : Fin k → Fin k → ℤ} {x : ℕ → ℤ}
    (hc : PrimalEuclidColBnd k p j B B' x)
    (hpre_B : ∀ r (hr : r < k), p ≤ r → r < j → B ⟨r, hr⟩ = B_orig ⟨r, hr⟩)
    (hpre_x : ∀ t, p ≤ t → t < j → x t = x_orig t)
    (hrun : ∀ col : Fin k, x j * B ⟨j, by omega⟩ col =
      ∑ t ∈ Finset.Ico j c, if h : t < k then x_orig t * B_orig ⟨t, h⟩ col else 0)
    (hrun0 : x j = 0 → B ⟨j, by omega⟩ = B_orig ⟨j, by omega⟩) :
    ∀ i (hpi : p < i) (hij : i ≤ j),
      B' ⟨i, by omega⟩ = B_orig ⟨i, by omega⟩ ∨
      B' ⟨i, by omega⟩ = B_orig ⟨i - 1, by omega⟩ ∨
      ∃ (v u g_cur g_prev : ℤ) (v_i : Fin k → ℤ),
        0 < g_cur.natAbs ∧ 0 < g_prev.natAbs ∧
        g_cur.natAbs * v.natAbs ≤ (x_orig (i - 1)).natAbs ∧
        g_cur.natAbs * u.natAbs ≤ g_prev.natAbs ∧
        (∀ col : Fin k, B' ⟨i, by omega⟩ col = v * B_orig ⟨i - 1, by omega⟩ col + u * v_i col) ∧
        (∀ col : Fin k, g_prev * v_i col =
          ∑ t ∈ Finset.Ico i c, if h : t < k then x_orig t * B_orig ⟨t, h⟩ col else 0) := by
  induction hc with
  | base B x =>
    intro i hpi hij; omega
  | @step j haj hjk B B' x x' U1 hU1 g1 hinv hgcd hw0 hu0 hnz hzero_j hx'_eq hx'_oth hrest ih =>
    have hpre_B' : ∀ r (hr : r < k), p ≤ r → r < j - 1 → rowTr B U1 ⟨r, hr⟩ = B_orig ⟨r, hr⟩ := by
      intro r hr hpr hrj
      have hfix : rowTr B U1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
        funext col; simp only [rowTr]
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) ⟨r, hr⟩, if_pos rfl, one_mul]
        · intro t _ hne; rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hfix.trans (hpre_B r hr hpr (by omega))
    have hpre_x' : ∀ t, p ≤ t → t < j - 1 → x' t = x_orig t := fun t h1 h2 =>
      (hx'_oth t h1 h2).trans (hpre_x t h1 (by omega))
    have hrun' : ∀ col : Fin k, x' (j - 1) * rowTr B U1 ⟨j - 1, by omega⟩ col =
        ∑ t ∈ Finset.Ico (j - 1) c, if h : t < k then x_orig t * B_orig ⟨t, h⟩ col else 0 := by
      intro col
      rw [hx'_eq, hinv col, hpre_x (j - 1) (by omega) (by omega), hpre_B (j - 1) (by omega) (by omega) (by omega),
          hrun col, Finset.sum_eq_sum_Ico_succ_bot (by omega : j - 1 < c)]
      simp only [dif_pos (by omega : j - 1 < k), show j - 1 + 1 = j by omega]
    have hrun0' : x' (j - 1) = 0 → rowTr B U1 ⟨j - 1, by omega⟩ = B_orig ⟨j - 1, by omega⟩ := by
      intro hg0
      rw [hx'_eq] at hg0
      have hgcd0 : Nat.gcd (x (j - 1)).natAbs (x j).natAbs = 0 := by
        rw [← hgcd, hg0]; rfl
      have hxj0 : x j = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hgcd0)
      rw [hw0 hxj0, rowTr_one_eq]
      exact hpre_B (j - 1) (by omega) (by omega) (by omega)
    intro i hpi hij
    by_cases hlt : i ≤ j - 1
    · exact ih (by omega) hpre_B' hpre_x' hrun' hrun0' i hpi hlt
    · have hij_eq : i = j := by omega
      subst i
      have hB'_j : B' ⟨j, hjk⟩ = rowTr B U1 ⟨j, hjk⟩ :=
        PrimalEuclidColBnd.row_gt_eq hrest hjk (by omega)
      rw [hB'_j]
      by_cases hxj : x j = 0
      · left; rw [hw0 hxj, rowTr_one_eq]; exact hrun0 hxj
      · by_cases hxjm1 : x (j - 1) = 0
        · right; left
          rw [hu0 hxjm1 hxj, rowTr_swapMat]
          have hsw : Equiv.swap (⟨j - 1, by omega⟩ : Fin k) ⟨j, hjk⟩ ⟨j, hjk⟩ = ⟨j - 1, by omega⟩ :=
            Equiv.swap_apply_right _ _
          rw [hsw]
          exact hpre_B (j - 1) (by omega) (by omega) (by omega)
        · right; right
          have hg1_pos : 0 < g1.natAbs := by
            rw [hgcd]
            exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hxj)
          have hxj_pos : 0 < (x j).natAbs := Int.natAbs_pos.mpr hxj
          have hbnd := hnz hxjm1 hxj
          have hxm1_eq := hpre_x (j - 1) (by omega) (by omega)
          have hBm1_eq := hpre_B (j - 1) (by omega) (by omega) (by omega)
          refine ⟨U1 ⟨j - 1, by omega⟩ ⟨j, hjk⟩, U1 ⟨j, hjk⟩ ⟨j, hjk⟩, g1, x j, B ⟨j, hjk⟩,
            hg1_pos, hxj_pos, ?_, hbnd.2, ?_, hrun⟩
          · rw [← hxm1_eq]; exact hbnd.1
          · intro col
            rw [rowTr_adj2_hi B (by omega) hjk hzero_j col, hBm1_eq]

/-- **Main `PrimalEuclidColBnd` row decomposition:** for every `p < i < c`, either row `i` of `B'`
equals `B_orig i`, equals `B_orig (i - 1)`, or has the exact subtractive-Euclid decomposition
`(v, u, g_cur, g_prev, v_i)` feeding `primal_row_decomp_srRowDirectCert`! -/
theorem primal_colBnd_row_decomp {p c : ℕ} (hpc : p < c) (hck : c ≤ k)
    (B_orig B' : Fin k → Fin k → ℤ) (x : ℕ → ℤ)
    (hc : PrimalEuclidColBnd k p (c - 1) B_orig B' x) :
    ∀ i (hpi : p < i) (hic : i < c),
      B' ⟨i, by omega⟩ = B_orig ⟨i, by omega⟩ ∨
      B' ⟨i, by omega⟩ = B_orig ⟨i - 1, by omega⟩ ∨
      ∃ (v u g_cur g_prev : ℤ) (v_i : Fin k → ℤ),
        0 < g_cur.natAbs ∧ 0 < g_prev.natAbs ∧
        g_cur.natAbs * v.natAbs ≤ (x (i - 1)).natAbs ∧
        g_cur.natAbs * u.natAbs ≤ g_prev.natAbs ∧
        (∀ col : Fin k, B' ⟨i, by omega⟩ col = v * B_orig ⟨i - 1, by omega⟩ col + u * v_i col) ∧
        (∀ col : Fin k, g_prev * v_i col =
          ∑ t ∈ Finset.Ico i c, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0) := by
  intro i hpi hic
  refine primal_colBnd_row_decomp_aux hck B_orig x (j := c - 1) (by omega) hc
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun col => ?_) (fun _ => rfl) i hpi (by omega)
  have hico : Finset.Ico (c - 1) c = {c - 1} := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hico, Finset.sum_singleton, dif_pos (by omega)]

/-- Auxiliary induction for `dual_colBnd_exists_U_colL1_le_30`. -/
private theorem dual_colBnd_exists_U_aux {a c : ℕ} (hac : a < c) (hck : c ≤ k)
    {j : ℕ} (haj : a ≤ j) (hjc : j < c)
    {B_orig B B' : Fin k → Fin k → ℤ} {y : ℕ → ℤ}
    (hc : DualEuclidColBnd k a c j B B' y)
    (U_acc : Matrix (Fin k) (Fin k) ℤ)
    (hU_acc : IsWindowUnimodular k a c U_acc)
    (hB_eq : B = rowTr B_orig U_acc)
    (hcol_prev : ∀ i (hai : a ≤ i) (hij : i < j), colL1 U_acc ⟨i, by omega⟩ ≤ 3 * ((i - a + 2 : ℕ) : ℚ))
    (hcol_j : colL1 U_acc ⟨j, by omega⟩ ≤ ((j - a + 1 : ℕ) : ℚ))
    (hcol_gt : ∀ t (hjt : j < t) (htc : t < c), colL1 U_acc ⟨t, by omega⟩ ≤ 1)
    (hy_le3 : ∀ t, j ≤ t → t < c → (y t).natAbs ≤ 3) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ,
      IsWindowUnimodular k a c U ∧
      B' = rowTr B_orig U ∧
      ∀ i (hai : a ≤ i) (hic : i < c - 1), colL1 U ⟨i, by omega⟩ ≤ 3 * ((i - a + 2 : ℕ) : ℚ) := by
  induction hc generalizing U_acc with
  | base B y =>
    exact ⟨U_acc, hU_acc, hB_eq, fun i hai hic => hcol_prev i hai hic⟩
  | @step j haj hj1c hck B B' y y' U1 hU1 g1 hgcd hcj hcj1 hzero_j hzero_j1 hy'_eq hy'_oth hrest ih =>
    have hU1_ac : IsWindowUnimodular k a c U1 := isWindowUnimodular_mono hU1 haj (by omega)
    have hU'_wu : IsWindowUnimodular k a c (U_acc * U1) := hU_acc.mul hU1_ac
    have hB'_eq : rowTr B U1 = rowTr B_orig (U_acc * U1) := by
      rw [hB_eq, rowTr_mul]
    have hyj3 : (y j).natAbs ≤ 3 := hy_le3 j le_rfl (by omega)
    have hyj13 : (y (j + 1)).natAbs ≤ 3 := hy_le3 (j + 1) (by omega) hj1c
    have hα : |(U1 ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ)| ≤ 3 := by
      have h1 : (U1 ⟨j, by omega⟩ ⟨j, by omega⟩).natAbs ≤ 3 := hcj.1.trans (by omega)
      have h1Q : ((U1 ⟨j, by omega⟩ ⟨j, by omega⟩).natAbs : ℚ) ≤ 3 := by exact_mod_cast h1
      simpa only [abs_intCast_eq_natAbs] using h1Q
    have hβ : |(U1 ⟨j + 1, by omega⟩ ⟨j, by omega⟩ : ℚ)| ≤ 3 := by
      have h1 : (U1 ⟨j + 1, by omega⟩ ⟨j, by omega⟩).natAbs ≤ 3 := hcj.2.trans (by omega)
      have h1Q : ((U1 ⟨j + 1, by omega⟩ ⟨j, by omega⟩).natAbs : ℚ) ≤ 3 := by exact_mod_cast h1
      simpa only [abs_intCast_eq_natAbs] using h1Q
    have hu : |(U1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ : ℚ)| ≤ 1 := by
      have h1 : (U1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩).natAbs ≤ 1 := by omega
      have h1Q : ((U1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩).natAbs : ℚ) ≤ 1 := by exact_mod_cast h1
      simpa only [abs_intCast_eq_natAbs] using h1Q
    have hv : |(U1 ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩ : ℚ)| ≤ 1 := by
      have h1 : (U1 ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩).natAbs ≤ 1 := by omega
      have h1Q : ((U1 ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩).natAbs : ℚ) ≤ 1 := by exact_mod_cast h1
      simpa only [abs_intCast_eq_natAbs] using h1Q
    have hstep_col := colL1_dual_adj2_step U_acc U1 (j := j) (by omega) (M_u := 3) (C := ((j - a + 1 : ℕ) : ℚ))
      (by norm_num) hcol_j (hcol_gt (j + 1) (by omega) hj1c) hzero_j hzero_j1 hα hβ hu hv
    have hcol_unchanged : ∀ c0 : Fin k, ¬(j ≤ c0.val ∧ c0.val < j + 2) → colL1 (U_acc * U1) c0 = colL1 U_acc c0 := by
      intro c0 hout
      unfold colL1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; congr 1
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single c0]
      · rw [hU1.id_outside c0 hout c0, if_pos rfl, mul_one]
      · intro t _ hne; rw [hU1.id_outside c0 hout t, if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy'_le3 : ∀ t, j + 1 ≤ t → t < c → (y' t).natAbs ≤ 3 := by
      intro t ht1 ht2
      by_cases heq : t = j + 1
      · subst heq; rw [hy'_eq, hgcd]
        by_cases h0 : (y j).natAbs = 0
        · rw [h0, Nat.gcd_zero_left]; exact hyj13
        · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0)).trans hyj3
      · rw [hy'_oth t (by omega) ht2]; exact hy_le3 t (by omega) ht2
    refine ih (by omega) (by omega) (U_acc * U1) hU'_wu hB'_eq ?_ ?_ ?_ hy'_le3
    · intro i hai hij1
      by_cases hij : i < j
      · rw [hcol_unchanged ⟨i, by omega⟩ (by dsimp only; omega)]
        exact hcol_prev i hai hij
      · have hieq : i = j := by omega
        subst i
        have h1 : (3 : ℚ) * (((j - a + 1 : ℕ) : ℚ) + 1) = 3 * ((j - a + 2 : ℕ) : ℚ) := by push_cast; ring
        rw [← h1]; exact hstep_col.1
    · have h1 : ((j - a + 1 : ℕ) : ℚ) + 1 = ((j + 1 - a + 1 : ℕ) : ℚ) := by
        have : j + 1 - a + 1 = (j - a + 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [← h1]; exact hstep_col.2
    · intro t ht1 ht2
      rw [hcol_unchanged ⟨t, by omega⟩ (by dsimp only; omega)]
      exact hcol_gt t (by omega) ht2

/-- **Main `DualEuclidColBnd` column-L1 bound for `DualEuclidInsert(23, 33)`:**
given `DualEuclidColBnd 33 23 33 23 B0 B' y` with `|y t| ≤ 3` on `[23, 33)`, there exists
`IsWindowUnimodular 33 23 33 U` with `B' = rowTr B0 U` and `colL1 U i ≤ 30` for all `23 ≤ i < 32`. -/
theorem dual_colBnd_exists_U_colL1_le_30 (B0 B' : Fin 33 → Fin 33 → ℤ) (y : ℕ → ℤ)
    (hc : DualEuclidColBnd 33 23 33 23 B0 B' y)
    (hy_le3 : ∀ t, 23 ≤ t → t < 33 → (y t).natAbs ≤ 3) :
    ∃ U : Matrix (Fin 33) (Fin 33) ℤ,
      IsWindowUnimodular 33 23 33 U ∧
      B' = rowTr B0 U ∧
      ∀ i (h23 : 23 ≤ i) (hi32 : i < 32), colL1 U ⟨i, by omega⟩ ≤ 30 := by
  have hcol_one : ∀ c0 : Fin 33, colL1 (1 : Matrix (Fin 33) (Fin 33) ℤ) c0 = 1 := by
    intro c0; unfold colL1
    rw [Finset.sum_eq_single c0]
    · simp [Matrix.one_apply]
    · intro r _ hne; simp [Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨U, hU, hB, hcol⟩ := dual_colBnd_exists_U_aux (a := 23) (c := 33) (by decide) (le_refl 33)
    (le_refl 23) (by decide) hc 1 (IsWindowUnimodular.one 33 23 33) (rowTr_one_eq B0).symm
    (fun _ h1 h2 => by omega) (by rw [hcol_one]; norm_num) (fun t _ _ => by rw [hcol_one]) hy_le3
  refine ⟨U, hU, hB, fun i h23 hi32 => ?_⟩
  have h1 := hcol i h23 hi32
  have h2 : ((i - 23 + 2 : ℕ) : ℚ) ≤ 10 := by exact_mod_cast (by omega : i - 23 + 2 ≤ 10)
  linarith

end ChainExtraction

end HermiteSVP.AepsPhaseRunner
