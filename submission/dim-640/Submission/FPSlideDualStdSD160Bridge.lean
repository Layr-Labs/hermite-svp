import Submission.GenFPSlideRunCore
import Submission.FPSlideDualCut160

/-!
# `StdSD-160` (`s ≤ 160`, `b1 ≤ 144`) Clean-FP → `PolyProfile` / `ChernoffProfileProvider` Bridge

Provides:
- `SlideDualProfile160Base` (unscaled `StdSD` log-GSO polytope using `lnGbCENat160` for `s ≤ 160`)
- `SlideDualProfile160Base.to144` (coercion to `SlideDualProfile144Base` when `s ≤ 144`)
- `log_primal_of_cleanFP160`, `log_dual_of_cleanFP160`
- `slideDualProfile160Base_of_cleanFP`, `slideDualProfile160Base_of_cleanFP_dualSlide`
- `chernoffProvider160_of_profile160Base` (connecting `SlideDualProfile160Base` + `PolyProfile ... lnGb160Match lnClamp160Match false`
  directly to `ChernoffProfileProvider`!)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut144
open HermiteSVP.Gen.FenchelADR HermiteSVP.Gen.FPSlideDualCut160

private theorem log_10000_div_9529_le : Real.log ((10000 : ℝ) / 9529) ≤ (809523 : ℝ) / 16777216 := by
  have h1 : (10000 : ℝ) / 9529 ≤ (expLowerRat 6 (809523 / 16777216) : ℝ) := by
    have hq : (10000 / 9529 : Rat) ≤ expLowerRat 6 (809523 / 16777216) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    have hqR := (Rat.cast_le (K := ℝ)).mpr hq
    simpa [Rat.cast_div, Rat.cast_ofNat] using hqR
  have h2 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 809523 / 16777216) 6
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact h1.trans (by simpa [Rat.cast_div, Rat.cast_ofNat] using h2)

private theorem log_287_div_200_le : Real.log ((287 : ℝ) / 200) ≤ (6059441 : ℝ) / 16777216 := by
  have h1 : (287 : ℝ) / 200 ≤ (expLowerRat 8 (6059441 / 16777216) : ℝ) := by
    have hq : (287 / 200 : Rat) ≤ expLowerRat 8 (6059441 / 16777216) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    have hqR := (Rat.cast_le (K := ℝ)).mpr hq
    simpa [Rat.cast_div, Rat.cast_ofNat] using hqR
  have h2 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 6059441 / 16777216) 8
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact h1.trans (by simpa [Rat.cast_div, Rat.cast_ofNat] using h2)

private theorem lnGbCENat160_le_144_all :
    (List.range 145).all (fun d => if 2 ≤ d then decide (lnGbCENat160 d ≤ lnGbCENat144 d) else true) = true := by
  decide

theorem lnGbCENat160_le_144 {d : Nat} (hd2 : 2 ≤ d) (hd144 : d ≤ 144) :
    lnGbCENat160 d ≤ lnGbCENat144 d := by
  have h := List.all_eq_true.mp lnGbCENat160_le_144_all d (List.mem_range.mpr (by omega))
  simp only [hd2, ↓reduceIte, decide_eq_true_eq] at h
  exact h

/-- Unscaled log-GSO polytope for `StdSD-160` (`d 0 = 0`, `β₁ ≤ 144`, `s ≤ 160`, `lnGbCENat160`). -/
structure SlideDualProfile160Base (s β₁ pbCap lllNat slackNat : Nat) (d : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ144 : β₁ ≤ 144
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hs160 : s ≤ 160
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hp0 : ∀ m, 2 ≤ m → m ≤ β₁ →
    -(∑ j ∈ Finset.Ico 1 m, d j) ≤ ((m * (lnGbCENat160 m + slackNat) : Nat) : ℝ) / 16777216
  hpb : ∀ m, β₁ < m → m ≤ min pbCap s →
    let Lb := m - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ m, d j) ≤
      ((Lb * (lnGbCENat160 Lb + slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ ap i, ((1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat160 L + slackNat) : Nat) : ℝ) / 16777216

theorem SlideDualProfile160Base.to144 {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (h : SlideDualProfile160Base s β₁ pbCap lllNat slackNat d) (hs144 : s ≤ 144) :
    SlideDualProfile144Base s β₁ pbCap lllNat slackNat d where
  hβ := h.hβ
  hβ144 := h.hβ144
  hpb_lo := h.hpb_lo
  hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hs144 := hs144
  hd0 := h.hd0
  hlll := h.hlll
  htrim := h.htrim
  hp0 := fun m hm2 hmβ => (h.hp0 m hm2 hmβ).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left m (Nat.add_le_add_right (lnGbCENat160_le_144 hm2 (by have := h.hβ144; omega)) slackNat)) (by positivity))
  hpb := fun m hm1 hm2 => (h.hpb m hm1 hm2).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left (m - (β₁ - 1)) (Nat.add_le_add_right (lnGbCENat160_le_144 (by have := h.hβ; omega) (by have := h.hβ; omega)) slackNat)) (by positivity))
  hdual := fun ap i hc => (h.hdual ap i hc).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left (i + 1 - ap) (Nat.add_le_add_right (lnGbCENat160_le_144 (by rcases hc with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega) (by have := h.hβ144; rcases hc with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)) slackNat)) (by positivity))

/-- Log-space primal Cohn–Elkies constraint directly from `PrimalCleanFP 9529 10000` for `L ≤ 160`. -/
theorem log_primal_of_cleanFP160 {k base i stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hstop_le : base + stop ≤ k) (hi : i < stop)
    (hL2 : 2 ≤ stop - i) (hL160 : stop - i ≤ 160)
    (hclean : PrimalCleanFP 9529 10000 R (base + i) (base + stop))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u < stop, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat160 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = stop - i := rfl
  let σ : Fin L → ℝ := fun u => Real.sqrt (gsSqR R (base + i + u.val))
  have hσ_pos : ∀ u : Fin L, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega))
  have hσ_sq : ∀ u : Fin L, σ u ^ 2 = gsSqR R (base + i + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (base + i + t.val) (base + i + u.val) (by omega) (by omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular160 (by omega : 1 ≤ L) hL160 M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < L then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < base + stop - (base + i), z t ≠ 0 := by
    by_contra h0; push_neg at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) L,
          if ht : t < L then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (base + i + t) (base + i + u.val) (by omega) (by omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ R (base + i + u.val) (by omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = gsSqR R (base + i + u.val) := fun u => by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one, hσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    refine Finset.prod_bij (fun u _ => i + u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _; congr 1; omega
  have hclR : (9529 : ℝ) * gsSqR R (base + i) ≤ (10000 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    have hcl := hclean (by omega) hstop_le z hnz
    have hsub : base + stop - (base + i) = L := by omega
    rw [fpProjQForm_congr_q (h₂ := by omega) hsub] at hcl
    rw [gsSqR_eq R (by omega)]
    exact_mod_cast hcl
  rw [hlhs_eq, hprod_diag] at hv_le
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u < stop, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico i stop, g j = (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hbase_le : gsSqR R (base + i) ^ L ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : gsSqR R (base + i) ≤
        ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) *
          (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have ha : gsSqR R (base + i) ≤ (10000 / 9529 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by linarith
      calc _ ≤ (10000 / 9529 : ℝ) * ((gammaBarRatCE160 L : ℝ) *
            (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (gsSqR_pos R hdet (by omega)).le h1 L
    have hrpow : ((∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  have hineq_g : (g i) ^ L ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, g j := by
    dsimp only [g]; rw [div_pow, hprod_g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  have hsplit_p : ∏ j ∈ Finset.Ico i stop, g j = g i * ∏ j ∈ Finset.Ico (i + 1) stop, g j := by
    have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hpow_s : (g i) ^ L = g i * (g i) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rw [hsplit_p, hpow_s] at hineq_g
  have hcancel : (g i) ^ (L - 1) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, g j :=
    le_of_mul_le_mul_left (by linarith) (hg_pos i hi)
  have hgb : 0 < (gammaBarRatCE160 L : ℝ) := gammaBarRatCE160_pos_real (by omega) hL160
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2
  have hlog := Real.log_le_log (pow_pos (hg_pos i hi) (L - 1)) hcancel
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' hprod_g_pos.ne',
      Real.log_pow, Real.log_mul (by norm_num) hgb.ne',
      Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2).ne')] at hlog
  have hdi : Real.log (g i) = d i := (hd i hi).symm
  have hdj : ∑ j ∈ Finset.Ico (i + 1) stop, Real.log (g j) = ∑ j ∈ Finset.Ico (i + 1) stop, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat160_spec hL2 hL160
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat160 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat160 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- Log-space dual Cohn–Elkies constraint directly from `DualCleanFP 9529 10000` for `L ≤ 160`. -/
theorem log_dual_of_cleanFP160 {k base start i : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hi_le : base + i + 1 ≤ k) (hsi : start < i)
    (hL2 : 2 ≤ i + 1 - start) (hL160 : i + 1 - start ≤ 160)
    (hclean : DualCleanFP 9529 10000 R (base + start) (base + i + 1))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u ≤ i, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat160 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = i + 1 - start := rfl
  let Lmat : Nat → Nat → ℝ := fun r t =>
    if h : r < L ∧ t < L then (gsMuQ R (base + start + r) (base + start + t) (by omega) (by omega) : ℝ) else 0
  let invσ : Fin L → ℝ := fun u => 1 / Real.sqrt (gsSqR R (base + start + (L - 1 - u.val)))
  have hinvσ_pos : ∀ u : Fin L, 0 < invσ u := fun u =>
    div_pos one_pos (Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega)))
  have hinvσ_sq : ∀ u : Fin L, invσ u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
    dsimp only [invσ]; rw [div_pow, one_pow, Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le]
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then invσ u * unitTriInv Lmat (L - 1 - u.val) (L - 1 - t.val) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one]; exact hinvσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular160 (by omega : 1 ≤ L) hL160 M hupper hdiag
  let uInt : Nat → ℤ := fun r => if hr : r < L then v ⟨L - 1 - r, by omega⟩ else 0
  have hnz : ∃ r < base + i + 1 - (base + start), uInt r ≠ 0 := by
    by_contra h0; push_neg at h0; apply hv_ne; funext t
    have h1 := h0 (L - 1 - t.val) (by omega)
    simp only [uInt, show L - 1 - t.val < L by omega, dite_true,
      show L - 1 - (L - 1 - t.val) = t.val by omega] at h1
    exact h1
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
        (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet]
    refine Finset.sum_bij (fun u _ => L - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by omega)
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro r hr; have hrL := Finset.mem_range.mp hr
      exact ⟨⟨L - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _
      have hinner : ∑ t ∈ Finset.Ici u, M u t * (v t : ℝ) =
          invσ u * fwdSub Lmat (fun r => if r < L then (uInt r : ℝ) else 0) (L - 1 - u.val) := by
        rw [fwdSub_eq_sum_unitTriInv, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => L - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have hle := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          exact Finset.mem_range.mpr (by omega)
        · intro t1 _ t2 _ h; exact Fin.ext (by omega)
        · intro j hj; have hjle := Finset.mem_range.mp hj
          exact ⟨⟨L - 1 - j, by omega⟩, Finset.mem_Ici.mpr (Fin.le_def.mpr (by dsimp only; omega)), by dsimp only; omega⟩
        · intro t ht
          have hle : u ≤ t := Finset.mem_Ici.mp ht
          simp only [M, hle, ↓reduceIte, uInt, show L - 1 - t.val < L by omega, dite_true,
            show L - 1 - (L - 1 - t.val) = t.val by omega]
          ring
      rw [hinner, mul_pow, hinvσ_sq u, gsSqR_eq R (by omega), gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      ring
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = 1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
      simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one, hinvσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    have hbij : ∏ u : Fin L, (1 / gsSqR R (base + start + (L - 1 - u.val))) =
        ∏ j ∈ Finset.Ico start (i + 1), (1 / gsSqR R (base + j)) := by
      refine Finset.prod_bij (fun u _ => start + (L - 1 - u.val)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u1 _ u2 _ h; exact Fin.ext (by omega)
      · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        exact ⟨⟨L - 1 - (j - start), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro u _; congr 2; omega
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hlhs_eq, hprod_diag] at hv_le
  have hclR : (9529 : ℝ) ≤ (10000 : ℝ) * gsSqR R (base + i) *
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    have hcl := hclean (by omega) hi_le uInt hnz
    have hsubL : base + i + 1 - (base + start) = L := by omega
    have h1 : (gsSqQ R (base + i + 1 - 1) (by omega) : ℝ) = gsSqR R (base + i) := by
      rw [gsSqR_eq R (by omega)]; exact congrArg Rat.cast (gsSqQ_congr (by omega))
    have h2 : ∑ c : Fin k, dualVecOfU R (base + start) (base + i + 1 - (base + start)) (by omega)
          (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
          (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hu_eq : (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) =
          (fun r => if r < L then (uInt r : ℝ) else 0) := by funext r; simp only [hsubL]
      rw [hu_eq, dualVecOfU_congr_q (h₂ := by omega) hsubL]
    rw [h1, h2] at hcl; exact hcl
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgsi_pos : 0 < gsSqR R (base + i) := gsSqR_pos R hdet (by omega)
  have hbase_le : ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * gsSqR R (base + i) ^ L := by
    have h1 : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
        ((gammaBarRatCE160 L : ℝ) * (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) := by
      have ha : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
          ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
        linarith
      exact ha.trans (mul_le_mul_of_nonneg_left hv_le hgsi_pos.le)
    have hrpow : ((1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hprod_pos).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have h2 : (1 : ℝ) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) * gsSqR R (base + i) *
        (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10000 / 9529)
      linarith
    have hpow := pow_le_pow_left₀ zero_le_one h2 L
    rw [one_pow, mul_pow, mul_pow, hrpow, mul_one_div, le_div_iff₀ hprod_pos] at hpow
    linarith
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u ≤ i, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico start (i + 1), g j =
      (∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hineq_g : ∏ j ∈ Finset.Ico start (i + 1), g j ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * (g i) ^ L := by
    dsimp only [g]; rw [hprod_g, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  rw [Finset.prod_Ico_succ_top hsi.le] at hineq_g
  have hpow_s : (g i) ^ L = (g i) ^ (L - 1) * g i := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  rw [hpow_s] at hineq_g
  have hcancel : ∏ j ∈ Finset.Ico start i, g j ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE160 L : ℝ)) ^ L * (g i) ^ (L - 1) :=
    le_of_mul_le_mul_right (by linarith) (hg_pos i le_rfl)
  have hgb : 0 < (gammaBarRatCE160 L : ℝ) := gammaBarRatCE160_pos_real (by omega) hL160
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico start i, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2.le
  have hlog := Real.log_le_log hprod_g_pos hcancel
  rw [Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2.le).ne'),
      Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' (pow_pos (hg_pos i le_rfl) (L - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hgb.ne'] at hlog
  have hdi : Real.log (g i) = d i := (hd i le_rfl).symm
  have hdj : ∑ j ∈ Finset.Ico start i, Real.log (g j) = ∑ j ∈ Finset.Ico start i, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2.le).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat160_spec hL2 hL160
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat160 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat160 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- **Direct Primal `SlideDualProfile160Base` Bridge (`β₁ ≤ 144`, `s ≤ 160`)**. -/
theorem slideDualProfile160Base_of_cleanFP {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ144 : β₁ ≤ 144) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hs160 : s ≤ 160) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hP0 : PrimalCleanFP 9529 10000 R base (base + β₁))
    (hPb : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + min pbCap s))
    (hDual : ∀ i, 2 ≤ i → i < s → DualCleanFP 9529 10000 R (base + if i ≤ β₁ then 1 else β₁) (base + i + 1))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let gsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + u) / gsSqR R base else 1
    SlideDualProfile160Base s β₁ pbCap 6059441 809523 (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => by
    dsimp only [gsRatio]; rw [ite_eq_left hu]; exact div_pos (gsSqR_pos R hdet (by omega)) hc0
  refine ⟨hβ, hβ144, hpb_lo, hpb_hi, hs_lo, hs_hi, hs160, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
  · intro j hj
    have h1 := hgs_pos j (by omega); have h2 := hgs_pos (j + 1) (by omega)
    have hlovR : gsSqR R (base + j) ≤ (287 / 200 : ℝ) * gsSqR R (base + (j + 1)) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov j hj); simpa using this
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (287 : ℝ) / 200 := by
      rw [div_le_iff₀ h2]; dsimp only [gsRatio]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have h3 := div_le_div_of_nonneg_right hlovR hc0.le
      rw [mul_div_assoc] at h3; exact h3
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_287_div_200_le
  · have hlast := hgs_pos (s - 1) (by omega)
    dsimp only [gsRatio] at hlast ⊢; rw [ite_eq_left (by omega)] at hlast ⊢
    exact Real.log_nonpos hlast.le ((div_le_one hc0).mpr hTrim)
  · intro m hm2 hmβ
    have hP0m : PrimalCleanFP 9529 10000 R base (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hP0
    have h := log_primal_of_cleanFP160 hdet (base := base) (i := 0) (stop := m)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [Nat.add_zero] using hP0m) hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    have hd0 : Real.log (gsRatio 0) = 0 := by
      dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
    simpa only [Nat.sub_zero, hd0, mul_zero, zero_sub] using h
  · intro m hm1 hm2
    have hPbm : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hPb
    have h := log_primal_of_cleanFP160 hdet (base := base) (i := β₁ - 1) (stop := m)
      (by omega) (by omega) (by omega) (by omega) hPbm hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · intro ap i hcond
    have hi2 : 2 ≤ i := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if i ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(i ≤ β₁) := by omega
        simp [hgt, h1]
    have hDsub : DualCleanFP 9529 10000 R (base + ap) (base + i + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) (by omega)
        (hDual i hi2 his)
    have hL2 : 2 ≤ i + 1 - ap := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hL160 : i + 1 - ap ≤ 160 := by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
    exact log_dual_of_cleanFP160 hdet (base := base) (start := ap) (i := i)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) hL2 hL160 hDsub hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])

/-- **Mirror `DualSlide` `SlideDualProfile160Base` Bridge (`β₁ ≤ 144`, `s ≤ 160`)**. -/
theorem slideDualProfile160Base_of_cleanFP_dualSlide {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ144 : β₁ ≤ 144) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hs160 : s ≤ 160) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hD0 : DualCleanFP 9529 10000 R (base + (s - β₁)) (base + s))
    (hDb : DualCleanFP 9529 10000 R (base + (s - min pbCap s)) (base + (s - β₁) + 1))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - if u ≤ β₁ then 1 else β₁)))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let dualGsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + (s - 1)) / gsSqR R (base + (s - 1 - u)) else 1
    SlideDualProfile160Base s β₁ pbCap 6059441 809523 (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsSqR R (base + (s - 1)) := gsSqR_pos R hdet (by omega)
  let dFwd : Nat → ℝ := fun r => if r < s then Real.log (gsSqR R (base + r) / gsSqR R (base + (s - 1))) else 0
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsSqR R (base + (s - 1 - u)) := gsSqR_pos R hdet (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [ite_eq_left hu, ite_eq_left (by omega), Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  refine ⟨hβ, hβ144, hpb_lo, hpb_hi, hs_lo, hs_hi, hs160, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  · intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hp_pos : 0 < gsSqR R (base + p) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hp1_pos : 0 < gsSqR R (base + (p + 1)) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hlovR : gsSqR R (base + p) ≤ (287 / 200 : ℝ) * gsSqR R (base + (p + 1)) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov p (by dsimp [p]; omega)); simpa using this
    dsimp only [dFwd]; rw [ite_eq_left (by dsimp [p]; omega), ite_eq_left (by dsimp [p]; omega),
      Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsSqR R (base + p) / gsSqR R (base + (p + 1)) ≤ 287 / 200 := by
      rw [div_le_iff₀ hp1_pos]; exact hlovR
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_287_div_200_le]
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega), Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · intro m hm2 hmβ
    have hD0m : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - 1) + 1) := by
      have hsub := dualCleanFP_raise_left (a' := base + (s - m)) hdet (by omega) (by omega) hstop hD0
      simpa only [show base + (s - 1) + 1 = base + s by omega] using hsub
    have hlogD := log_dual_of_cleanFP160 hdet (base := base) (start := s - m) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0m hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - 1 + 1 - (s - m) = m := by omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by
      dsimp only [dFwd]; rw [ite_eq_left (by omega), div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 m, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - m) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · intro m hm1 hm2
    dsimp only []
    let Lb := m - (β₁ - 1)
    have hDbm : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - β₁) + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by omega) (by omega) hDb
    have hlogD := log_dual_of_cleanFP160 hdet (base := base) (start := s - m) (i := s - β₁)
      (by omega) (by omega) (by omega) (by omega) hDbm hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - β₁ + 1 - (s - m) = Lb := by dsimp [Lb]; omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - m) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat160 Lb + 809523) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]; linarith
  · intro ap u hcond
    dsimp only []
    have hu2 : 2 ≤ u := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hus : u < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if u ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(u ≤ β₁) := by omega
        simp [hgt, h1]
    let L := u + 1 - ap
    have hPsub : PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - ap)) :=
      primalCleanFP_shrink_right (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
        (by omega) (by split_ifs <;> omega) (hPrimal u hu2 hus)
    have hlogP := log_primal_of_cleanFP160 hdet (base := base) (i := s - 1 - u) (stop := s - ap)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega) hPsub hcLast dFwd
      (fun r hr => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - ap - (s - 1 - u) = L := by dsimp [L]; rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    dsimp only [] at hlogP; rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - ap), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat160 L + 809523) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]; linarith

/-- Unified bridge from unscaled `SlideDualProfile160Base` (`β₁ = 124`, `124 < s ≤ 160`)
+ a `PolyProfile ... lnGb160Match lnClamp160Match false` provider to `ChernoffProfileProvider`! -/
theorem chernoffProvider160_of_profile160Base {s β₁ pbCap maxS bLeft p1C bRight p2C nodeCap : Nat}
    {gsRatio : Nat → ℝ}
    (hβ_lo : 2 ≤ β₁) (hβ_hi : β₁ ≤ 124) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hpb_maxS : maxS - 1 ≤ pbCap)
    (hs_lo : β₁ < s) (hs_hi : s ≤ maxS) (hmaxS_le : maxS ≤ 2 * β₁) (hmaxS_160 : maxS ≤ 160)
    (hLR_le : bLeft + bRight ≤ 155000000)
    (hLeft_chk : ∀ j, 2 ≤ j → j ≤ β₁ → 2 * j * (lnGbCENat160 j + 809523) ≤ (j - 1) * bLeft ∧ lnGbCENat160 j + 809523 ≤ p1C)
    (hRight_chk : ∀ j, 2 ≤ j → j ≤ maxS - β₁ + 1 → 2 * j * (lnGbCENat160 j + 809523) ≤ (j - 1) * bRight ∧ lnGbCENat160 j + 809523 ≤ p2C)
    (havg_le1 : ∀ m0, β₁ < m0 → m0 ≤ min pbCap s → β₁ * p1C + (m0 - β₁) * (bLeft + p2C) + p2C ≤ m0 * 83886080)
    (havg_le2 : ∀ m0, min pbCap s < m0 → m0 ≤ s → β₁ * p1C + (m0 - 1 - β₁) * (bLeft + p2C) + p2C + (bLeft + bRight) ≤ m0 * 83886080)
    (hp1C_le : p1C ≤ 83886080) (h6M_le : 6059441 ≤ bLeft)
    (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile160Base s β₁ pbCap 6059441 809523 (fun j => Real.log (gsRatio j)))
    (hprov : ∀ (g' : Nat → ℝ), (∀ j < s, 0 < g' j) →
      PolyProfile s β₁ pbCap 6059441 809523 83886080 lnGb160Match lnClamp160Match false (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ g' j)) :
    ChernoffProfileProvider s nodeCap gsRatio ∧ (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  let u0 : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hneg_left : ∀ j, j ≤ β₁ → -u0 j ≤ (bLeft : ℝ) / 16777216 := fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0; have := hprof.hd0; dsimp [u0]; rw [this]; positivity
    · by_cases hj1 : j = 1
      · subst hj1
        have h1 := hprof.hlll 0 (by omega); have h0 := hprof.hd0
        have h6R : (6059441 : ℝ) ≤ (bLeft : ℝ) := by exact_mod_cast h6M_le
        dsimp [u0] at *; linarith
      · have hj2 : 2 ≤ j := by omega
        have hp := hprof.hp0 j hj2 hj
        have hd := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hj⟩)
        have hL : j + 1 - 1 = j := by omega
        simp only [hL] at hd
        have hchk := (hLeft_chk j hj2 hj).1
        have hchkR : (2 : ℝ) * ((j * (lnGbCENat160 j + 809523) : Nat) : ℝ) ≤
            ((j - 1 : Nat) : ℝ) * (bLeft : ℝ) := by
          have : 2 * (j * (lnGbCENat160 j + 809523)) ≤ (j - 1) * bLeft := by
            simpa [Nat.mul_assoc] using hchk
          exact_mod_cast this
        have hjm1 : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        dsimp [u0] at *; nlinarith
  have hneg_all : ∀ j < s, -u0 j ≤ ((bLeft + bRight : Nat) : ℝ) / 16777216 := fun j hj => by
    by_cases hle : j ≤ β₁
    · have h1 := hneg_left j hle
      have hbr : (bLeft : ℝ) ≤ ((bLeft + bRight : Nat) : ℝ) := by exact_mod_cast (show bLeft ≤ bLeft + bRight by omega)
      linarith
    · have hj_gt : β₁ < j := by omega
      have hLb_le : j - β₁ + 1 ≤ maxS - β₁ + 1 := by omega
      have hpb : ((j - (β₁ - 1) - 1 : Nat) : ℝ) * u0 (β₁ - 1) - ∑ t ∈ Finset.Ico β₁ j, u0 t ≤
          (((j - (β₁ - 1)) * (lnGbCENat160 (j - (β₁ - 1)) + 809523) : Nat) : ℝ) / 16777216 :=
        hprof.hpb j hj_gt (by omega)
      have hd := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_gt, hj⟩)
      have hLb1 : j - (β₁ - 1) = j + 1 - β₁ := by omega
      have hLb2 : j + 1 - β₁ = j - β₁ + 1 := by omega
      simp only [hLb1, hLb2] at hpb hd
      have hchk := (hRight_chk (j - β₁ + 1) (by omega) hLb_le).1
      have hchkR : (2 : ℝ) * (((j - β₁ + 1) * (lnGbCENat160 (j - β₁ + 1) + 809523) : Nat) : ℝ) ≤
          ((j - β₁ + 1 - 1 : Nat) : ℝ) * (bRight : ℝ) := by
        have : 2 * ((j - β₁ + 1) * (lnGbCENat160 (j - β₁ + 1) + 809523)) ≤ (j - β₁ + 1 - 1) * bRight := by
          simpa [Nat.mul_assoc] using hchk
        exact_mod_cast this
      have hposL : (0 : ℝ) < ((j - β₁ + 1 - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - β₁ + 1 - 1 by omega)
      have hdiff : u0 (β₁ - 1) - u0 j ≤ (bRight : ℝ) / 16777216 := by dsimp [u0] at *; nlinarith
      have hl := hneg_left (β₁ - 1) (by omega)
      push_cast; linarith
  have h122_unscaled : ∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j := fun j hj => by
    have h155 : ((bLeft + bRight : Nat) : ℝ) ≤ 155000000 := by exact_mod_cast hLR_le
    have hexp := exp_le_122sq_fast (-u0 j) (by linarith [hneg_all j hj])
    dsimp [u0] at hexp
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
    have hp := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hm := mul_le_mul_of_nonneg_left hexp hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
  have havg_u0 : ∀ m0, 2 ≤ m0 → m0 ≤ s →
      -(∑ j ∈ Finset.Ico 0 m0, u0 j) ≤ (m0 : ℝ) * ((83886080 : ℝ) / 16777216) := fun m0 hm2 hms => by
    have hsum0 : ∑ j ∈ Finset.Ico 0 m0, u0 j = ∑ j ∈ Finset.Ico 1 m0, u0 j := by
      rw [← Finset.sum_Ico_consecutive u0 (by omega : 0 ≤ 1) (by omega : 1 ≤ m0)]
      have h01 : Finset.Ico 0 1 = {0} := by decide
      rw [h01, Finset.sum_singleton]; dsimp [u0]; rw [hprof.hd0, zero_add]
    rw [hsum0]
    by_cases hleβ : m0 ≤ β₁
    · have hp := hprof.hp0 m0 hm2 hleβ
      have h43 : ((lnGbCENat160 m0 + 809523 : Nat) : ℝ) ≤ (p1C : ℝ) := by exact_mod_cast (hLeft_chk m0 hm2 hleβ).2
      have hm_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg _
      have hmul : ((m0 * (lnGbCENat160 m0 + 809523) : Nat) : ℝ) ≤ (m0 : ℝ) * (p1C : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 hm_nn
      have hp1R : (p1C : ℝ) ≤ 83886080 := by exact_mod_cast hp1C_le
      have hm83 : (m0 : ℝ) * (p1C : ℝ) ≤ (m0 : ℝ) * 83886080 := mul_le_mul_of_nonneg_left hp1R hm_nn
      dsimp [u0]; linarith
    · have hpart1 : -(∑ j ∈ Finset.Ico 1 β₁, u0 j) ≤ (β₁ : ℝ) * ((p1C : ℝ) / 16777216) := by
        have hp := hprof.hp0 β₁ hβ_lo le_rfl
        have h43 : ((lnGbCENat160 β₁ + 809523 : Nat) : ℝ) ≤ (p1C : ℝ) := by exact_mod_cast (hLeft_chk β₁ hβ_lo le_rfl).2
        have hmul : ((β₁ * (lnGbCENat160 β₁ + 809523) : Nat) : ℝ) ≤ (β₁ : ℝ) * (p1C : ℝ) := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
        dsimp [u0]; linarith
      have hpb_sum : ∀ m, β₁ < m → m ≤ min pbCap s →
          -(∑ j ∈ Finset.Ico β₁ m, u0 j) ≤
            (((m - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) + (p2C : ℝ)) / 16777216 := fun m hm_gt hm_le => by
        have hpb := hprof.hpb m hm_gt hm_le
        have hLb_eq : m - (β₁ - 1) = m - β₁ + 1 := by omega
        have hLb_m1 : m - (β₁ - 1) - 1 = m - β₁ := by omega
        simp only [hLb_m1] at hpb
        have hLb_le : m - (β₁ - 1) ≤ maxS - β₁ + 1 := by omega
        have h35 : ((lnGbCENat160 (m - (β₁ - 1)) + 809523 : Nat) : ℝ) ≤ (p2C : ℝ) := by
          exact_mod_cast (hRight_chk (m - (β₁ - 1)) (by omega) hLb_le).2
        have hmul35 : (((m - (β₁ - 1)) * (lnGbCENat160 (m - (β₁ - 1)) + 809523) : Nat) : ℝ) ≤
            (((m - β₁ : Nat) : ℝ) + 1) * (p2C : ℝ) := by
          rw [Nat.cast_mul, hLb_eq, Nat.cast_add, Nat.cast_one]
          rw [hLb_eq] at h35
          exact mul_le_mul_of_nonneg_left h35 (by positivity)
        have hβ1_lo := hneg_left (β₁ - 1) (by omega)
        have hterm1 : ((m - β₁ : Nat) : ℝ) * (-u0 (β₁ - 1)) ≤ ((m - β₁ : Nat) : ℝ) * ((bLeft : ℝ) / 16777216) :=
          mul_le_mul_of_nonneg_left hβ1_lo (Nat.cast_nonneg _)
        push_cast; dsimp [u0] at *; linarith
      by_cases hlepb : m0 ≤ min pbCap s
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0)]
        have hpart2 := hpb_sum m0 (by omega) hlepb
        have hnat := havg_le1 m0 (by omega) hlepb
        have hR : (β₁ : ℝ) * (p1C : ℝ) + ((m0 - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) + (p2C : ℝ) ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0),
            ← Finset.sum_Ico_consecutive u0 (by omega : β₁ ≤ m0 - 1) (by omega : m0 - 1 ≤ m0)]
        have hsing : Finset.Ico (m0 - 1) m0 = {m0 - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]
        have hpart2 := hpb_sum (m0 - 1) (by omega) (by omega)
        have hlast := hneg_all (m0 - 1) (by omega)
        have hnat := havg_le2 m0 (by omega) hms
        have hR : (β₁ : ℝ) * (p1C : ℝ) + ((m0 - 1 - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) +
            (p2C : ℝ) + ((bLeft + bRight : Nat) : ℝ) ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
  refine ⟨?_, h122_unscaled⟩
  intro scale hsc_lo hub hlb
  have hsc_pos : 0 < scale := lt_of_lt_of_le (by norm_num) hsc_lo
  have hu0_lo : -Real.log scale ≤ (20000 : ℝ) / 16777216 := by
    have h1 : Real.log ((10000 : ℝ) / 10011) ≤ Real.log scale := Real.log_le_log (by norm_num) hsc_lo
    have h2 : -Real.log ((10000 : ℝ) / 10011) = Real.log ((10011 : ℝ) / 10000) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    have h3 : Real.log ((10011 : ℝ) / 10000) ≤ (10011 : ℝ) / 10000 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hu0_hi : Real.log scale ≤ (83886080 : ℝ) / 16777216 := by
    rcases hlb with hle1 | ⟨m0, hm2, hms, hge⟩
    · have h0 : Real.log scale ≤ 0 := Real.log_nonpos hsc_pos.le hle1
      linarith
    · have hgb1 : (1 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
        exact_mod_cast gammaBarRatCE160_ge_one (by omega) (by omega)
      have hprod_pos : 0 < ∏ j ∈ Finset.range m0, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hge1 : (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
        have hr_pos : 0 < (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
          Real.rpow_pos_of_pos hprod_pos _
        have hfac : (1 : ℝ) ≤ (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) := by nlinarith
        nlinarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hprod_pos _) hge1
      rw [Real.log_rpow hprod_pos, Real.log_prod (fun j hj => (hpos j (by have := Finset.mem_range.mp hj; omega)).ne'),
          Real.log_div one_ne_zero hsc_pos.ne', Real.log_one, zero_sub] at hlog
      have havg := havg_u0 m0 hm2 hms
      rw [Nat.Ico_zero_eq_range] at havg
      have hm_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast (show 0 < m0 by omega)
      have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
      rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      dsimp [u0] at havg; nlinarith
  have hsc_150 : scale ≤ 150 := by
    have h1 : scale ≤ Real.exp 5 := by
      rw [← Real.exp_log hsc_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 5 ≤ (272 / 100 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (lt_trans Real.exp_one_lt_d9 (by norm_num)).le 5
    linarith [h1, h2, h3, (by norm_num : (272 / 100 : ℝ) ^ 5 ≤ 150)]
  let g' : Nat → ℝ := fun j => gsRatio j * scale
  have hg'_pos : ∀ j < s, 0 < g' j := fun j hj => mul_pos (hpos j hj) hsc_pos
  have hlog_g' : ∀ j < s, Real.log (g' j) = u0 j + Real.log scale := fun j hj => by
    dsimp [g', u0]; exact Real.log_mul (hpos j hj).ne' hsc_pos.ne'
  have hprof160 : PolyProfile s β₁ pbCap 6059441 809523 83886080 lnGb160Match lnClamp160Match false (fun j => Real.log (g' j)) := {
    hβ := hβ_lo, hpb_lo := hpb_lo, hpb_hi := hpb_hi,
    hs_lo := hs_lo, hs_hi := by omega, hs255 := by omega,
    hu0_lo := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_lo,
    hu0_hi := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_hi,
    hlll := fun j hj => by
      rw [hlog_g' j (by omega), hlog_g' (j + 1) (by omega)]
      have := hprof.hlll j hj; dsimp [u0]; linarith,
    htrim := by
      rw [hlog_g' (s - 1) (by omega), hlog_g' 0 (by omega)]
      have := hprof.htrim; have h0 := hprof.hd0; dsimp [u0]; linarith,
    hprimal := fun a L hc => by
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rcases hc with ⟨rfl, hL2, hLβ⟩ | ⟨rfl, hL2, hLstop⟩
      · rw [lnGb160Match_eq hL2 (by omega), hlog_g' 0 (by omega)]
        have hsum : ∑ j ∈ Finset.Ico 1 L, Real.log (g' j) =
            (∑ j ∈ Finset.Ico 1 L, u0 j) + ((L - 1 : Nat) : ℝ) * Real.log scale := by
          rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
              Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        simpa only [Nat.zero_add, hsum] using (by
          have := hprof.hp0 L hL2 hLβ; dsimp [u0] at *; rw [hprof.hd0, zero_add]; linarith :
          ((L - 1 : Nat) : ℝ) * (u0 0 + Real.log scale) -
            ((∑ j ∈ Finset.Ico 1 L, u0 j) + ((L - 1 : Nat) : ℝ) * Real.log scale) ≤
            ((L * (lnGbCENat160 L + 809523) : Nat) : ℝ) / 16777216)
      · have hL160 : L ≤ 160 := by omega
        rw [lnGb160Match_eq hL2 hL160, hlog_g' (β₁ - 1) (by omega)]
        have hm_eq : β₁ - 1 + L = (β₁ - 1 + L) := rfl
        have hsum : ∑ j ∈ Finset.Ico (β₁ - 1 + 1) (β₁ - 1 + L), Real.log (g' j) =
            (∑ j ∈ Finset.Ico β₁ (β₁ - 1 + L), u0 j) + ((L - 1 : Nat) : ℝ) * Real.log scale := by
          rw [show β₁ - 1 + 1 = β₁ by omega,
              Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
              Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show β₁ - 1 + L - β₁ = L - 1 by omega]
        rw [hsum]
        have hpb := hprof.hpb (β₁ - 1 + L) (by omega) hLstop
        have hLb : β₁ - 1 + L - (β₁ - 1) = L := by omega
        dsimp only [] at hpb; rw [hLb] at hpb; dsimp [u0] at *; linarith
    hdual := fun ap i hc => by
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      dsimp only
      have hL2 : 2 ≤ i + 1 - ap := by rcases hc with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      have hL160 : i + 1 - ap ≤ 160 := by rcases hc with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      rw [lnGb160Match_eq hL2 hL160, hlog_g' i (by rcases hc with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega)]
      have hsum : ∑ j ∈ Finset.Ico ap i, Real.log (g' j) =
          (∑ j ∈ Finset.Ico ap i, u0 j) + ((i + 1 - ap - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; rcases hc with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show i + 1 - ap - 1 = i - ap by rcases hc with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega]
      rw [hsum]
      have := hprof.hdual ap i hc; dsimp [u0]; linarith
    hcl := fun m hm2 hms => by
      have hsum : ∑ j ∈ Finset.Ico 0 m, Real.log (g' j) =
          (∑ j ∈ Finset.range m, u0 j) + (m : ℝ) * Real.log scale := by
        rw [Nat.Ico_zero_eq_range,
            Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := Finset.mem_range.mp hj; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      have hubm := hub m hm2 hms
      have hprod_pos : 0 < ∏ j ∈ Finset.range m, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hce_pos : (0 : ℝ) < ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) := by
        by_contra hle; push_neg at hle
        have h1 := mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_pos_of_pos hprod_pos (1 / (m : ℝ))).le
        have h2 := div_pos one_pos hsc_pos
        linarith
      have hlog := Real.log_le_log (div_pos one_pos hsc_pos) hubm
      rw [Real.log_div one_ne_zero hsc_pos.ne', Real.log_one, zero_sub,
          Real.log_mul hce_pos.ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
          Real.log_rpow hprod_pos,
          Real.log_prod (fun j hj => (hpos j (by have := Finset.mem_range.mp hj; omega)).ne')] at hlog
      have hce_eq : ceGammaNum144 m = ceGammaNum160Cut m := by
        unfold ceGammaNum144 ceGammaNum160Cut; rfl
      have hcl_sp := lnClamp160Match_spec hm2 (by omega)
      rw [← hce_eq] at hcl_sp
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmul := mul_le_mul_of_nonneg_left (hlog.trans (add_le_add hcl_sp le_rfl)) hm_pos.le
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      have hcast : ((m * lnClamp160Match m : Nat) : ℝ) / 16777216 = (m : ℝ) * ((lnClamp160Match m : ℝ) / 16777216) := by
        rw [Nat.cast_mul]; ring
      rw [hcast]; dsimp [u0]; linarith
  }
  obtain ⟨⟨ch, hch_ub, _, hch_c, hch_f0⟩, _⟩ := hprov g' hg'_pos hprof160
  exact ⟨scale, ChernoffProfile.toRM ch, Or.inr ⟨rfl, hsc_150⟩, hch_ub, hch_c, hch_f0⟩

end HermiteSVP.Gen
