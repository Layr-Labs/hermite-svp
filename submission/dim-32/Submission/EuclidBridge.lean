import Submission.EuclidInsert

/-!
# Euclid bridge: primal / dual insertion bounds on `windowDet`

Row basis `B : Fin k → Fin k → ℤ` (rows generate the lattice, `det ≠ 0`) with column bridge
`Bc = (Matrix.of B)ᵀ` (as in `IntervalCompose`). For a window-unimodular `U`,
`Bc * U` is the column matrix of the row basis `rowTr B U i = ∑_t U t i • row t`.

* `primal_euclid_det_bound`: for a nonzero `x` supported on `[a, c)` there is a window-unimodular
  `U` with `windowDet (Bc * U) a (a+1) ≤ √(primalSqNormQ B a c x)` (the squared norm of
  `π_a (∑ x_t b_t)`).
* `dual_euclid_det_bound`: for a nonzero `y` supported on `[a, c)` there is a window-unimodular
  `U` with `windowDet (Bc * U) a (c-1) ≤ √(dualSqNormQ B a c y) * windowDet Bc a c`.
  (Proof: Cauchy–Schwarz against the dual vector `dualVec y / g`, whose pairing with the new rows
  is `δ_{i, c-1}`; no uniqueness of dual bases is needed.)
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.EuclidBridge

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm HermiteSVP.EuclidInsert
open HermiteSVP.Compose

section Transform

variable {k : ℕ}

/-- Row basis obtained from `B` by the column operation `U` on `Bc`: `row' i = ∑_t U t i • row t`. -/
def rowTr (B : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) ℤ) : Fin k → Fin k → ℤ :=
  fun i r => ∑ t, U t i * B t r

theorem ofRowTr (B : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) ℤ) :
    Matrix.of (rowTr B U) = Uᵀ * Matrix.of B := by
  ext i r
  simp [rowTr, Matrix.mul_apply]

theorem colRowTr (B : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.of (rowTr B U))ᵀ = (Matrix.of B)ᵀ * U := by
  rw [ofRowTr, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem det_rowTr_ne (B : Fin k → Fin k → ℤ) {a c : ℕ} {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsWindowUnimodular k a c U) (hdet : (Matrix.of B).det ≠ 0) :
    (Matrix.of (rowTr B U)).det ≠ 0 := by
  rw [ofRowTr, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hU.det_ne_zero hdet

theorem rowTr_lt (B : Fin k → Fin k → ℤ) {a c : ℕ} {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsWindowUnimodular k a c U) (i : Fin k) (hi : i.val < a) (r : Fin k) :
    rowTr B U i r = B i r := by
  unfold rowTr
  have hne : ¬ (a ≤ i.val ∧ i.val < c) := fun h => by omega
  simp [hU.id_outside i hne]

theorem bStar_rowTr_lt (B : Fin k → Fin k → ℤ) {a c : ℕ} {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsWindowUnimodular k a c U) :
    ∀ (j : ℕ) (hj : j < k), j < a → bStar (rowTr B U) j hj = bStar B j hj := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hja
    funext r
    rw [bStar, bStar]
    have hrow : ∀ cc : Fin k, ((rowTr B U ⟨j, hj⟩ cc : ℤ) : ℚ) = (B ⟨j, hj⟩ cc : ℚ) :=
      fun cc => by rw [rowTr_lt B hU ⟨j, hj⟩ hja cc]
    have hih : ∀ l : Fin j, bStar (rowTr B U) l.val (lt_trans l.isLt hj) =
        bStar B l.val (lt_trans l.isLt hj) :=
      fun l => ih l.val l.isLt _ (lt_trans l.isLt hja)
    simp only [hrow, hih]

theorem windowDet_rowTr_sq (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {a c : ℕ}
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a c U) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ k) :
    windowDet ((Matrix.of B)ᵀ * U) p q (hpq.trans hq) hq ^ 2 =
      (((∏ j ∈ Finset.Ico p q, gsSqN (rowTr B U) j : ℚ)) : ℝ) := by
  have h := prod_gsSqN_eq_windowDet_sq (rowTr B U) (det_rowTr_ne B hU hdet) hpq hq
  rw [colRowTr] at h
  exact h.symm

theorem mulVec_single_apply (U : Matrix (Fin k) (Fin k) ℤ) (p t : Fin k) :
    (U *ᵥ Pi.single p (1 : ℤ)) t = U t p := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Row expansion in Gram–Schmidt vectors: `row_s = ∑_{l ≤ s} U_{l s} b*_l`. -/
theorem row_expand (B : Fin k → Fin k → ℤ) {s : ℕ} (hs : s < k) (r : Fin k) :
    (B ⟨s, hs⟩ r : ℚ) = ∑ l ∈ Finset.range (s + 1), uN B l s * bsN B l r := by
  have h := bq_eq B ⟨s, hs⟩ r
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℚ, F = fun n => uN B n s * bsN B n r := ⟨_, rfl⟩
  have h1 : ∑ l : Fin k, gsU B l ⟨s, hs⟩ * bStar B l.val l.isLt r =
      ∑ n ∈ Finset.range k, F n := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hb : bsN B l.val r = bStar B l.val l.isLt r := bsN_eq B l.isLt r
    simp only [hF, gsU, uN, Matrix.of_apply, hb]
  have h2 : ∑ n ∈ Finset.range k, F n = ∑ n ∈ Finset.range (s + 1), F n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_range] at hn ⊢
      omega
    · intro n hn hn'
      simp only [Finset.mem_range] at hn hn'
      simp [hF, uN, show ¬ n < s by omega, show ¬ n = s by omega]
  rw [h, h1, h2, hF]

end Transform

/-! ### Dual bridge -/

section Dual

variable {k : ℕ}

theorem dualVec_dot_row (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {a c : ℕ}
    (hc : c ≤ k) (y : ℕ → ℤ) {s : ℕ} (hs : s < c) :
    ∑ r : Fin k, dualVec B a c y r * (B ⟨s, lt_of_lt_of_le hs hc⟩ r : ℚ) =
      if a ≤ s then (y s : ℚ) else 0 := by
  have hSk : ∀ j ∈ Finset.Ico a c, j < k := fun j hj =>
    lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
  have hTk : ∀ l ∈ Finset.range (s + 1), l < k := fun l hl => by
    have := Finset.mem_range.mp hl
    omega
  have h := lin_dot B hdet (Finset.Ico a c) (Finset.range (s + 1)) hSk hTk
    (fun j => dualW B a y j / gsSqN B j) (fun l => uN B l s)
  rw [eval_diag] at h
  have e1 : ∑ r : Fin k, dualVec B a c y r * (B ⟨s, lt_of_lt_of_le hs hc⟩ r : ℚ) =
      ∑ r : Fin k, (∑ j ∈ Finset.Ico a c, (dualW B a y j / gsSqN B j) * bsN B j r) *
        (∑ l ∈ Finset.range (s + 1), uN B l s * bsN B l r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [row_expand B (lt_of_lt_of_le hs hc) r]
    rfl
  rw [e1, h]
  by_cases has : a ≤ s
  · rw [if_pos has]
    have hinter : Finset.Ico a c ∩ Finset.range (s + 1) = Finset.Ico a (s + 1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_range]
      omega
    rw [hinter, y_eq_sum_w B (lt_of_lt_of_le hs hc) has y]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := by
      have := (Finset.mem_Ico.mp hj).2
      omega
    have hne : gsSqN B j ≠ 0 := (gsSqN_pos B hdet hjk).ne'
    field_simp
    try ring
  · rw [if_neg has]
    refine Finset.sum_eq_zero fun j hj => ?_
    exfalso
    have h2 := Finset.mem_inter.mp hj
    simp only [Finset.mem_Ico, Finset.mem_range] at h2
    omega

theorem sum_swap_mul (f u : Fin k → ℚ) (W : Fin k → Fin k → ℚ) (g : ℚ) :
    ∑ r, (f r / g) * ∑ t, u t * W t r = ∑ t, u t * ((∑ r, f r * W t r) / g) := by
  calc ∑ r, (f r / g) * ∑ t, u t * W t r
      = ∑ r, ∑ t, u t * (f r * W t r / g) :=
        Finset.sum_congr rfl fun r _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t, ∑ r, u t * (f r * W t r / g) := Finset.sum_comm
    _ = ∑ t, u t * ((∑ r, f r * W t r) / g) :=
        Finset.sum_congr rfl fun t _ => by
          rw [← Finset.mul_sum, ← Finset.sum_div]

/-- **Dual Euclid insertion bound.** -/
theorem dual_euclid_det_bound (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hc : c ≤ k) (y : ℕ → ℤ)
    (hsupp : ∀ t : ℕ, ¬(a ≤ t ∧ t < c) → y t = 0) (hy : ∃ t ∈ Finset.Ico a c, y t ≠ 0) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, IsWindowUnimodular k a c U ∧
      windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) ≤
        Real.sqrt (dualSqNormQ B a c y : ℝ) * windowDet (Matrix.of B)ᵀ a c (by omega) hc := by
  obtain ⟨yf, hyf⟩ : ∃ yf : Fin k → ℤ, yf = fun r => y r.val := ⟨_, rfl⟩
  have hyf' : ∀ r : Fin k, yf r = y r.val := fun r => by rw [hyf]
  have hsuppf : ∀ r : Fin k, ¬(a ≤ r.val ∧ r.val < c) → yf r = 0 := fun r hr => by
    rw [hyf']
    exact hsupp r.val hr
  have hyf0 : yf ≠ 0 := by
    obtain ⟨t, ht, hyt⟩ := hy
    intro h
    have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
    have h1 := congrFun h ⟨t, htk⟩
    rw [hyf'] at h1
    exact hyt h1
  have hqk : c - 1 < k := by omega
  have hq : a ≤ (⟨c - 1, hqk⟩ : Fin k).val ∧ (⟨c - 1, hqk⟩ : Fin k).val < c :=
    ⟨show a ≤ c - 1 by omega, show c - 1 < c by omega⟩
  obtain ⟨U, g, hU, hg, hUy⟩ := euclid_dual ⟨c - 1, hqk⟩ hq yf hsuppf hyf0
  refine ⟨U, hU, ?_⟩
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hsum : ∀ i : Fin k, ∑ t : Fin k, U t i * yf t =
      if i = (⟨c - 1, hqk⟩ : Fin k) then g else 0 := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hUy i
  have hdet' := det_rowTr_ne B hU hdet
  -- Claim 1: pairing of `v = dualVec / g` with the new rows
  have hclaim : ∀ i : Fin k, i.val < c →
      ∑ r : Fin k, (dualVec B a c y r / g) * ((rowTr B U i r : ℤ) : ℚ) =
        if i.val = c - 1 then 1 else 0 := by
    intro i hic
    by_cases hia : i.val < a
    · have h0 := dualVec_dot_row B hdet hc y (a := a) (s := i.val) hic
      rw [if_neg (not_le.mpr hia)] at h0
      have h0' : ∑ r : Fin k, dualVec B a c y r * (B i r : ℚ) = 0 := h0
      have h1 : ∑ r : Fin k, (dualVec B a c y r / g) * ((rowTr B U i r : ℤ) : ℚ) =
          (∑ r : Fin k, dualVec B a c y r * (B i r : ℚ)) / g := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [rowTr_lt B hU i hia r]
        ring
      rw [h1, h0', zero_div, if_neg (by omega)]
    · have hia' : a ≤ i.val := not_lt.mp hia
      have hrow : ∀ r : Fin k, ((rowTr B U i r : ℤ) : ℚ) =
          ∑ t : Fin k, (U t i : ℚ) * (B t r : ℚ) := by
        intro r
        simp only [rowTr, Int.cast_sum, Int.cast_mul]
      calc ∑ r : Fin k, (dualVec B a c y r / g) * ((rowTr B U i r : ℤ) : ℚ)
          = ∑ r : Fin k, (dualVec B a c y r / g) *
              ∑ t : Fin k, (U t i : ℚ) * (B t r : ℚ) :=
            Finset.sum_congr rfl fun r _ => by rw [hrow r]
        _ = ∑ t : Fin k, (U t i : ℚ) *
              ((∑ r : Fin k, dualVec B a c y r * (B t r : ℚ)) / g) :=
            sum_swap_mul (dualVec B a c y) (fun t => (U t i : ℚ)) (fun t r => (B t r : ℚ)) g
        _ = ∑ t : Fin k, ((U t i * yf t : ℤ) : ℚ) / g := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases htc : t.val < c
            · have hD := dualVec_dot_row B hdet hc y (a := a) (s := t.val) htc
              have hD' : ∑ r : Fin k, dualVec B a c y r * (B t r : ℚ) = (yf t : ℚ) := by
                by_cases hat : a ≤ t.val
                · rw [if_pos hat] at hD
                  rw [hyf']
                  exact hD
                · rw [if_neg hat] at hD
                  have h2 : yf t = 0 := hsuppf t (fun h => hat h.1)
                  rw [h2]
                  exact hD
              rw [hD']
              push_cast
              ring
            · have hU0 : U t i = 0 := hU.zero_below i hia' hic t (not_lt.mp htc)
              rw [hU0]
              simp
        _ = if i.val = c - 1 then 1 else 0 := by
            rw [← Finset.sum_div, ← Int.cast_sum, hsum i]
            by_cases hiq : i.val = c - 1
            · have hi2 : i = (⟨c - 1, hqk⟩ : Fin k) := Fin.ext hiq
              rw [if_pos hi2, if_pos hiq]
              push_cast
              exact div_self hg'
            · have hi2 : ¬ i = (⟨c - 1, hqk⟩ : Fin k) := fun h => hiq (by rw [h])
              rw [if_neg hi2, if_neg hiq]
              simp
  -- Claim 2: `⟨v, b'*_{c-1}⟩ = 1`
  obtain ⟨cc, hcc1, hcc0, hcc⟩ := (bStar_props (rowTr B U) hdet' (c - 1) hqk).2.2
  have hdot1 : ∑ r : Fin k, (dualVec B a c y r / g) * bStar (rowTr B U) (c - 1) hqk r = 1 := by
    have e1 : ∀ r : Fin k, (dualVec B a c y r / g) * bStar (rowTr B U) (c - 1) hqk r =
        ∑ i : Fin k, cc i * ((dualVec B a c y r / g) * ((rowTr B U i r : ℤ) : ℚ)) := by
      intro r
      rw [hcc r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ i : Fin k, ∑ r : Fin k,
        cc i * ((dualVec B a c y r / g) * ((rowTr B U i r : ℤ) : ℚ)) =
          cc i * (if i.val = c - 1 then 1 else 0) := by
      intro i
      by_cases hic : i.val < c
      · rw [← Finset.mul_sum, hclaim i hic]
      · have h0 := hcc0 i (by omega)
        simp [h0]
    rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => e2 i]
    rw [Finset.sum_eq_single (⟨c - 1, hqk⟩ : Fin k)]
    · simp [hcc1]
    · intro i _ hi
      have hne : i.val ≠ c - 1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- Claim 3: Cauchy–Schwarz
  have hCS : (∑ r : Fin k, (dualVec B a c y r / g) * bStar (rowTr B U) (c - 1) hqk r) ^ 2 ≤
      (∑ r : Fin k, (dualVec B a c y r / g) ^ 2) *
        (∑ r : Fin k, (bStar (rowTr B U) (c - 1) hqk r) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hdot1] at hCS
  have hN : ∑ r : Fin k, (dualVec B a c y r / g) ^ 2 = dualSqNormQ B a c y / (g : ℚ) ^ 2 := by
    rw [dualSqNormQ_eq_norm B hdet hc y, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hG : ∑ r : Fin k, (bStar (rowTr B U) (c - 1) hqk r) ^ 2 = gsSqN (rowTr B U) (c - 1) := by
    rw [gsSqN, dif_pos hqk]
    unfold gsSqQ gsDot
    exact Finset.sum_congr rfl fun r _ => sq _
  rw [hN, hG] at hCS
  have hdsn : 0 < dualSqNormQ B a c y := dualSqNormQ_pos B hdet hc y hy
  have hGpos : 0 < gsSqN (rowTr B U) (c - 1) := gsSqN_pos (rowTr B U) hdet' hqk
  have hg2 : (1 : ℤ) ≤ g ^ 2 := by
    have h1 := Int.one_le_abs hg
    have h2 := sq_abs g
    nlinarith
  have hg2' : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by exact_mod_cast hg2
  have hmain : 1 ≤ dualSqNormQ B a c y * gsSqN (rowTr B U) (c - 1) := by
    calc (1 : ℚ) = 1 ^ 2 := by norm_num
      _ ≤ dualSqNormQ B a c y / (g : ℚ) ^ 2 * gsSqN (rowTr B U) (c - 1) := hCS
      _ ≤ dualSqNormQ B a c y * gsSqN (rowTr B U) (c - 1) :=
        mul_le_mul_of_nonneg_right (div_le_self hdsn.le hg2') hGpos.le
  -- Determinant bookkeeping
  have hprodQ : ∏ j ∈ Finset.Ico a c, gsSqN (rowTr B U) j =
      (∏ j ∈ Finset.Ico a (c - 1), gsSqN (rowTr B U) j) * gsSqN (rowTr B U) (c - 1) := by
    have h := Finset.prod_Ico_succ_top (show a ≤ c - 1 by omega)
      (fun j => gsSqN (rowTr B U) j)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h
    exact h
  have hD'sq := windowDet_rowTr_sq B hdet hU (show a ≤ c - 1 by omega) (show c - 1 ≤ k by omega)
  have hD''sq := windowDet_rowTr_sq B hdet hU (show a ≤ c by omega) hc
  have hrel : windowDet ((Matrix.of B)ᵀ * U) a c (by omega) hc ^ 2 =
      windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) ^ 2 *
        ((gsSqN (rowTr B U) (c - 1) : ℚ) : ℝ) := by
    rw [hD''sq, hD'sq, hprodQ]
    push_cast
    try ring
  have hDeq : windowDet ((Matrix.of B)ᵀ * U) a c (by omega) hc =
      windowDet (Matrix.of B)ᵀ a c (by omega) hc :=
    UnimodularOnWindow.windowDet_eq ⟨U, hU, rfl⟩ (by omega) hc
  have hmainR : (1 : ℝ) ≤ (dualSqNormQ B a c y : ℝ) * ((gsSqN (rowTr B U) (c - 1) : ℚ) : ℝ) := by
    exact_mod_cast hmain
  have hD'0 : 0 ≤ windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) :=
    windowDet_nonneg _ _ _ _ _
  have hDc0 : 0 ≤ windowDet (Matrix.of B)ᵀ a c (by omega) hc := windowDet_nonneg _ _ _ _ _
  have hdsn0 : (0 : ℝ) ≤ (dualSqNormQ B a c y : ℝ) := by exact_mod_cast hdsn.le
  have hsq : windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) ^ 2 ≤
      (dualSqNormQ B a c y : ℝ) * windowDet (Matrix.of B)ᵀ a c (by omega) hc ^ 2 := by
    set Dp := windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) with hDp
    calc Dp ^ 2 = Dp ^ 2 * 1 := (mul_one _).symm
      _ ≤ Dp ^ 2 * ((dualSqNormQ B a c y : ℝ) * ((gsSqN (rowTr B U) (c - 1) : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmainR (sq_nonneg _)
      _ = (dualSqNormQ B a c y : ℝ) * (Dp ^ 2 * ((gsSqN (rowTr B U) (c - 1) : ℚ) : ℝ)) := by ring
      _ = (dualSqNormQ B a c y : ℝ) *
            windowDet ((Matrix.of B)ᵀ * U) a c (by omega) hc ^ 2 := by rw [hrel]
      _ = (dualSqNormQ B a c y : ℝ) * windowDet (Matrix.of B)ᵀ a c (by omega) hc ^ 2 := by
        rw [hDeq]
  calc windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega)
      = Real.sqrt (windowDet ((Matrix.of B)ᵀ * U) a (c - 1) (by omega) (by omega) ^ 2) :=
        (Real.sqrt_sq hD'0).symm
    _ ≤ Real.sqrt ((dualSqNormQ B a c y : ℝ) * windowDet (Matrix.of B)ᵀ a c (by omega) hc ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (dualSqNormQ B a c y : ℝ) *
          Real.sqrt (windowDet (Matrix.of B)ᵀ a c (by omega) hc ^ 2) := Real.sqrt_mul hdsn0 _
    _ = Real.sqrt (dualSqNormQ B a c y : ℝ) * windowDet (Matrix.of B)ᵀ a c (by omega) hc := by
        rw [Real.sqrt_sq hDc0]

end Dual

/-! ### Primal bridge -/

section Primal

variable {k : ℕ}

/-- `⟨x, ·⟩`-coordinate of `π_a (∑_t x_t b_t)` on `b*_j`: `∑_{t ∈ [j, c)} U_{j t} x_t`. -/
noncomputable def primalCoord (B : Fin k → Fin k → ℤ) (c : ℕ) (x : ℕ → ℤ) (j : ℕ) : ℚ :=
  ∑ t ∈ Finset.Ico j c, uN B j t * (x t : ℚ)

/-- Squared norm of `π_a (∑_t x_t b_t)`. -/
noncomputable def primalSqNormQ (B : Fin k → Fin k → ℤ) (a c : ℕ) (x : ℕ → ℤ) : ℚ :=
  ∑ j ∈ Finset.Ico a c, gsSqN B j * primalCoord B c x j ^ 2

theorem primalSqNormQ_nonneg (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0) {a c : ℕ}
    (hc : c ≤ k) (x : ℕ → ℤ) : 0 ≤ primalSqNormQ B a c x :=
  Finset.sum_nonneg fun j hj =>
    mul_nonneg (gsSqN_pos B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc)).le (sq_nonneg _)

/-- **Primal Euclid insertion bound.** -/
theorem primal_euclid_det_bound (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hc : c ≤ k) (x : ℕ → ℤ)
    (hsupp : ∀ t : ℕ, ¬(a ≤ t ∧ t < c) → x t = 0) (hx : ∃ t ∈ Finset.Ico a c, x t ≠ 0) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, IsWindowUnimodular k a c U ∧
      windowDet ((Matrix.of B)ᵀ * U) a (a + 1) (by omega) (by omega) ≤
        Real.sqrt (primalSqNormQ B a c x : ℝ) := by
  have hak : a < k := lt_of_lt_of_le hac hc
  obtain ⟨xf, hxf⟩ : ∃ xf : Fin k → ℤ, xf = fun r => x r.val := ⟨_, rfl⟩
  have hxf' : ∀ r : Fin k, xf r = x r.val := fun r => by rw [hxf]
  have hsuppf : ∀ r : Fin k, ¬(a ≤ r.val ∧ r.val < c) → xf r = 0 := fun r hr => by
    rw [hxf']
    exact hsupp r.val hr
  have hxf0 : xf ≠ 0 := by
    obtain ⟨t, ht, hxt⟩ := hx
    intro h
    have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
    have h1 := congrFun h ⟨t, htk⟩
    rw [hxf'] at h1
    exact hxt h1
  have hp : a ≤ (⟨a, hak⟩ : Fin k).val ∧ (⟨a, hak⟩ : Fin k).val < c :=
    ⟨show a ≤ a from le_refl a, show a < c from hac⟩
  obtain ⟨U, g, hU, hg, hUx⟩ := euclid_primal ⟨a, hak⟩ hp xf hsuppf hxf0
  refine ⟨U, hU, ?_⟩
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hcol : ∀ t : Fin k, (x t.val : ℚ) = g * (U t ⟨a, hak⟩ : ℚ) := by
    intro t
    have h := congrFun hUx t
    rw [hxf'] at h
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_apply] at h
    exact_mod_cast h
  have hdet' := det_rowTr_ne B hU hdet
  -- `F r t = (x_t / g) * ∑_{m ≤ t} U_{m t} b*_m(r)`
  obtain ⟨F, hF⟩ : ∃ F : Fin k → ℕ → ℚ, F = fun r t =>
      ((x t : ℚ) / g) * ∑ m ∈ Finset.range (t + 1), uN B m t * bsN B m r := ⟨_, rfl⟩
  have hS1 : ∀ r : Fin k, ((rowTr B U ⟨a, hak⟩ r : ℤ) : ℚ) = ∑ t ∈ Finset.range k, F r t := by
    intro r
    have hrowp : ((rowTr B U ⟨a, hak⟩ r : ℤ) : ℚ) =
        ∑ t : Fin k, (U t ⟨a, hak⟩ : ℚ) * (B t r : ℚ) := by
      simp only [rowTr, Int.cast_sum, Int.cast_mul]
    rw [hrowp, ← Fin.sum_univ_eq_sum_range (F r) k]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hUt : (U t ⟨a, hak⟩ : ℚ) = (x t.val : ℚ) / g :=
      eq_div_of_mul_eq hg' (by rw [mul_comm]; exact (hcol t).symm)
    have e' : (B t r : ℚ) = ∑ m ∈ Finset.range (t.val + 1), uN B m t.val * bsN B m r :=
      row_expand B t.isLt r
    rw [hUt, e', hF]
  -- coefficients
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, β = fun m =>
      ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) * uN B m t := ⟨_, rfl⟩
  have hβ' : ∀ m : ℕ, β m = ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) * uN B m t := fun m => by
    rw [hβ]
  obtain ⟨zz, hzz⟩ : ∃ zz : Fin k → ℚ, zz = fun r =>
      ∑ m ∈ Finset.Ico a c, (primalCoord B c x m / g) * bsN B m r := ⟨_, rfl⟩
  have hS : ∀ r : Fin k, ∑ t ∈ Finset.range k, F r t =
      ∑ m ∈ Finset.range a, β m * bsN B m r + zz r := by
    intro r
    have h2 : ∑ t ∈ Finset.range k, F r t = ∑ t ∈ Finset.Ico a c, F r t := by
      symm
      apply Finset.sum_subset
      · intro t ht
        simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
        omega
      · intro t _ ht'
        have hx0 : x t = 0 := hsupp t (by simpa [Finset.mem_Ico] using ht')
        simp [hF, hx0]
    have h3 : ∀ t ∈ Finset.Ico a c, F r t =
        ((x t : ℚ) / g) * (∑ m ∈ Finset.range a, uN B m t * bsN B m r) +
          ((x t : ℚ) / g) * ∑ m ∈ Finset.Ico a (t + 1), uN B m t * bsN B m r := by
      intro t ht
      have hat : a ≤ t + 1 := by
        have := (Finset.mem_Ico.mp ht).1
        omega
      simp only [hF]
      rw [← mul_add, Finset.sum_range_add_sum_Ico _ hat]
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_add_distrib]
    have h4 : ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) *
        (∑ m ∈ Finset.range a, uN B m t * bsN B m r) =
          ∑ m ∈ Finset.range a, β m * bsN B m r := by
      calc ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) * (∑ m ∈ Finset.range a, uN B m t * bsN B m r)
          = ∑ t ∈ Finset.Ico a c, ∑ m ∈ Finset.range a,
              ((x t : ℚ) / g) * (uN B m t * bsN B m r) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ m ∈ Finset.range a, ∑ t ∈ Finset.Ico a c,
              ((x t : ℚ) / g) * (uN B m t * bsN B m r) := Finset.sum_comm
        _ = ∑ m ∈ Finset.range a, β m * bsN B m r := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hβ' m, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
    have h5 : ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) *
        ∑ m ∈ Finset.Ico a (t + 1), uN B m t * bsN B m r = zz r := by
      calc ∑ t ∈ Finset.Ico a c, ((x t : ℚ) / g) *
            ∑ m ∈ Finset.Ico a (t + 1), uN B m t * bsN B m r
          = ∑ t ∈ Finset.Ico a c, ∑ m ∈ Finset.Ico a (t + 1),
              ((x t : ℚ) / g) * (uN B m t * bsN B m r) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ m ∈ Finset.Ico a c, ∑ t ∈ Finset.Ico m c,
              ((x t : ℚ) / g) * (uN B m t * bsN B m r) := by
            refine Finset.sum_comm' ?_
            intro t m
            simp only [Finset.mem_Ico]
            omega
        _ = zz r := by
            rw [hzz]
            refine Finset.sum_congr rfl fun m _ => ?_
            unfold primalCoord
            rw [Finset.sum_div, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
    rw [h4, h5]
  -- Gram–Schmidt decomposition of the new `b*_a`
  have hS7 : ∀ r : Fin k, bStar (rowTr B U) a hak r =
      ((rowTr B U ⟨a, hak⟩ r : ℤ) : ℚ) -
        ∑ m ∈ Finset.range a, muN (rowTr B U) a m * bsN B m r := by
    intro r
    have h := row_eq_bStar_sum (rowTr B U) hak r
    have hsum : ∑ l : Fin a, gsMuQ (rowTr B U) a l.val hak (lt_trans l.isLt hak) *
        bStar (rowTr B U) l.val (lt_trans l.isLt hak) r =
          ∑ m ∈ Finset.range a, muN (rowTr B U) a m * bsN B m r := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => muN (rowTr B U) a m * bsN B m r) a]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hlk : l.val < k := lt_trans l.isLt hak
      rw [bStar_rowTr_lt B hU l.val hlk l.isLt]
      have e1 : muN (rowTr B U) a l.val = gsMuQ (rowTr B U) a l.val hak hlk := by
        rw [muN, dif_pos ⟨hak, hlk⟩]
      have e2 : bsN B l.val r = bStar B l.val hlk r := bsN_eq B hlk r
      rw [e1, e2]
    linarith
  have hz : ∀ r : Fin k, zz r = bStar (rowTr B U) a hak r +
      ∑ m ∈ Finset.range a, (muN (rowTr B U) a m - β m) * bsN B m r := by
    intro r
    have e1 := hS7 r
    have e2 := hS1 r
    have e3 := hS r
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  -- orthogonality of `b'*_a` against `b*_m`, `m < a`
  have horth : ∀ m : ℕ, m < a →
      ∑ r : Fin k, bStar (rowTr B U) a hak r * bsN B m r = 0 := by
    intro m hm
    have hmk : m < k := lt_trans hm hak
    have h0 := (bStar_props (rowTr B U) hdet' a hak).1 m hm
    unfold gsDot at h0
    rw [bStar_rowTr_lt B hU m hmk hm] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun r _ => by rw [bsN_eq B hmk r]
  have hcross : ∑ r : Fin k, bStar (rowTr B U) a hak r *
      (∑ m ∈ Finset.range a, (muN (rowTr B U) a m - β m) * bsN B m r) = 0 := by
    calc ∑ r : Fin k, bStar (rowTr B U) a hak r *
          (∑ m ∈ Finset.range a, (muN (rowTr B U) a m - β m) * bsN B m r)
        = ∑ r : Fin k, ∑ m ∈ Finset.range a,
            (muN (rowTr B U) a m - β m) * (bStar (rowTr B U) a hak r * bsN B m r) :=
          Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m ∈ Finset.range a, ∑ r : Fin k,
            (muN (rowTr B U) a m - β m) * (bStar (rowTr B U) a hak r * bsN B m r) :=
          Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun m hm => by
          rw [← Finset.mul_sum, horth m (Finset.mem_range.mp hm), mul_zero]
  -- `Σ zz² ≥ ‖b'*_a‖²`
  have hge : gsSqN (rowTr B U) a ≤ ∑ r : Fin k, zz r * zz r := by
    obtain ⟨w, hw⟩ : ∃ w : Fin k → ℚ, w = fun r =>
        ∑ m ∈ Finset.range a, (muN (rowTr B U) a m - β m) * bsN B m r := ⟨_, rfl⟩
    have hzw : ∀ r : Fin k, zz r * zz r = bStar (rowTr B U) a hak r * bStar (rowTr B U) a hak r +
        2 * (bStar (rowTr B U) a hak r * w r) + w r * w r := by
      intro r
      rw [hz r, hw]
      ring
    have hcw : ∑ r : Fin k, bStar (rowTr B U) a hak r * w r = 0 := by
      rw [hw]
      exact hcross
    have hwsq : 0 ≤ ∑ r : Fin k, w r * w r := Finset.sum_nonneg fun r _ => mul_self_nonneg _
    have hbb : gsSqN (rowTr B U) a =
        ∑ r : Fin k, bStar (rowTr B U) a hak r * bStar (rowTr B U) a hak r := by
      rw [gsSqN, dif_pos hak]
      rfl
    rw [Finset.sum_congr rfl fun r _ => hzw r, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcw, ← hbb]
    linarith
  -- `Σ zz² = primalSqNormQ / g²`
  have hzz2 : ∑ r : Fin k, zz r * zz r = primalSqNormQ B a c x / (g : ℚ) ^ 2 := by
    have hSk : ∀ j ∈ Finset.Ico a c, j < k := fun j hj =>
      lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
    have h := lin_dot B hdet (Finset.Ico a c) (Finset.Ico a c) hSk hSk
      (fun m => primalCoord B c x m / g) (fun m => primalCoord B c x m / g)
    rw [eval_diag, Finset.inter_self] at h
    have e : ∀ r : Fin k, zz r * zz r =
        (∑ j ∈ Finset.Ico a c, (primalCoord B c x j / g) * bsN B j r) *
          (∑ l ∈ Finset.Ico a c, (primalCoord B c x l / g) * bsN B l r) := by
      intro r
      rw [hzz]
    rw [Finset.sum_congr rfl fun r _ => e r, h]
    unfold primalSqNormQ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    try ring
  -- Real-number assembly
  have hg2 : (1 : ℤ) ≤ g ^ 2 := by
    have h1 := Int.one_le_abs hg
    have h2 := sq_abs g
    nlinarith
  have hg2' : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by exact_mod_cast hg2
  have hnn := primalSqNormQ_nonneg (a := a) B hdet hc x
  have hQ : gsSqN (rowTr B U) a ≤ primalSqNormQ B a c x :=
    calc gsSqN (rowTr B U) a ≤ ∑ r : Fin k, zz r * zz r := hge
      _ = primalSqNormQ B a c x / (g : ℚ) ^ 2 := hzz2
      _ ≤ primalSqNormQ B a c x := div_le_self hnn hg2'
  have hsq := windowDet_rowTr_sq B hdet hU (show a ≤ a + 1 by omega) (show a + 1 ≤ k by omega)
  rw [Nat.Ico_succ_singleton, Finset.prod_singleton] at hsq
  have hD0 : 0 ≤ windowDet ((Matrix.of B)ᵀ * U) a (a + 1) (by omega) (by omega) :=
    windowDet_nonneg _ _ _ _ _
  have hQR : ((gsSqN (rowTr B U) a : ℚ) : ℝ) ≤ (primalSqNormQ B a c x : ℝ) := by
    exact_mod_cast hQ
  calc windowDet ((Matrix.of B)ᵀ * U) a (a + 1) (by omega) (by omega)
      = Real.sqrt (windowDet ((Matrix.of B)ᵀ * U) a (a + 1) (by omega) (by omega) ^ 2) :=
        (Real.sqrt_sq hD0).symm
    _ = Real.sqrt ((gsSqN (rowTr B U) a : ℚ) : ℝ) := by rw [hsq]
    _ ≤ Real.sqrt (primalSqNormQ B a c x : ℝ) := Real.sqrt_le_sqrt hQR

end Primal

end HermiteSVP.EuclidBridge
