import Submission.Tower.FullStep0Block

/-!
# Step 0 Primal `x`-Bound & Uniform Dual Relative-Error (`FullStep0DualRel`)

Split from `FullStep0Block.lean` to keep every file well under `1,500L`:
1. `step0_primal_x_bound` (`|x_t| < 2^21`, `∑|x_t| ≤ 2^22`, `primalPhi ≤ 2^65`).
2. `step0_dual_rho_rel_bounds` (uniform `η = 1/1001` for ALL nonzero `x`, ANY `G_hi ≤ 2^50`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0

-- =====================================================================
-- Section 4: Dual Relative-Error, Primal `x`-Bound & Raw Block Steps
-- =====================================================================

private theorem geom_1502 (d : Nat) :
    (11 : ℝ) + ∑ s ∈ Finset.range d, (502 / 1000 : ℝ) * ((11 : ℝ) * (1502 / 1000 : ℝ) ^ s) =
      (11 : ℝ) * (1502 / 1000 : ℝ) ^ d := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one]
  | succ d ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- Primal coordinate & `primalPhi` bounds under `fpRho ≤ D a`, `|μ| ≤ 502/1000`, `rowMax ≤ 2^39`:
`|x t| < 2^20`, `∑ |x t| ≤ 2^22`, and `primalPhi ≤ 2^65`. -/
theorem step0_primal_x_bound {k a q : Nat} {Bmat : Nat → Nat → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hD_lb : ∀ r < q, (2 : ℝ) ^ 300 ≤ (D (a + r) : ℝ))
    (hMU_le : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384)
    (hrem0_div : ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 103 * (D (a + r) : ℝ))
    (hrho : fpRho 384 MU D a q x ≤ D a)
    (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ 2 ^ 39) :
    (∀ t < q, |x t| < (2 : Int) ^ 21) ∧
    (∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 22) ∧
    (primalPhi k a q x Bmat ≤ 2 ^ 65) := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hrho_rem : fpRho 384 MU D a q x ≤ fpRem0 (D a) := by
    have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0
    exact hrho.trans (fpRem0_gt h0).le
  have hu_le : ∀ r < q, |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| ≤ 11 := by
    intro r hr
    have hterm : fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRem0 (D a) := by
      have h1 : fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRho 384 MU D a q x := by
        unfold fpRho fpTailRho
        exact Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2))
          (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)
      exact h1.trans hrho_rem
    have h := fsb_u_abs_le_11 (hD_lb r hr) (hrem0_div r hr) hterm
    rwa [add_comm] at h
  have hx_d : ∀ d < q, (|x (q - 1 - d)| : ℝ) ≤ (11 : ℝ) * (1502 / 1000 : ℝ) ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdq
      set r := q - 1 - d
      have hr : r < q := by omega
      have hsj_bd : |(fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| ≤
          ∑ s ∈ Finset.range d, (502 / 1000 : ℝ) * ((11 : ℝ) * (1502 / 1000 : ℝ) ^ s) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hbij : ∑ t ∈ Finset.Ico (r + 1) q, |(x t * MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ 384| =
            ∑ s ∈ Finset.range d, |(x (q - 1 - s) * MU (a + (q - 1 - s)) (a + r) : ℝ) / (2 : ℝ) ^ 384| :=
          Finset.sum_bij (fun t _ => q - 1 - t)
            (fun t ht => by have := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr (by omega))
            (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
            (fun s hs => ⟨q - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
            (fun t ht => by have := Finset.mem_Ico.mp ht; rw [show q - 1 - (q - 1 - t) = t by omega])
        simp_rw [Int.cast_mul]; rw [hbij]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsd : s < d := Finset.mem_range.mp hs
        rw [abs_div, abs_of_pos hP_pos, abs_mul]
        have hm : |(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384 ≤ 502 / 1000 := by
          rw [div_le_iff₀ hP_pos]; exact_mod_cast hMU_le (q - 1 - s) (by omega) r (by omega)
        have hxs := ih s hsd (by omega)
        have h1 : |(x (q - 1 - s) : ℝ)| * |(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384 =
            (|(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384) * |(x (q - 1 - s) : ℝ)| := by ring
        rw [h1]
        exact mul_le_mul hm (by exact_mod_cast hxs) (abs_nonneg _) (by norm_num)
      have htri : |(x r : ℝ)| ≤ |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| +
          |(fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| := by
        have h := abs_sub ((x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384) ((fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384)
        simpa only [add_sub_cancel_right] using h
      exact_mod_cast (by linarith only [htri, hu_le r hr, hsj_bd, geom_1502 d] :
        |(x r : ℝ)| ≤ (11 : ℝ) * (1502 / 1000 : ℝ) ^ d)
  have hp27 : (11 : ℝ) * (1502 / 1000 : ℝ) ^ 27 < (2 : ℝ) ^ 20 := by norm_num
  have hx20 : ∀ t < q, |x t| < (2 : Int) ^ 21 := fun t ht => by
    have h1 := hx_d (q - 1 - t) (by omega)
    rw [show q - 1 - (q - 1 - t) = t by omega] at h1
    have hp : (1502 / 1000 : ℝ) ^ (q - 1 - t) ≤ (1502 / 1000 : ℝ) ^ 27 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hR : ((|x t| : Int) : ℝ) < (((2 : Int) ^ 21 : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      have h1R : |(x t : ℝ)| ≤ (11 : ℝ) * (1502 / 1000 : ℝ) ^ (q - 1 - t) := by exact_mod_cast h1
      calc |(x t : ℝ)| ≤ (11 : ℝ) * (1502 / 1000 : ℝ) ^ 27 :=
              h1R.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
        _ < (2 : ℝ) ^ 20 := hp27
        _ < (2 : ℝ) ^ 21 := by norm_num
    exact Int.cast_lt.mp hR
  have hsum_R : ∑ t ∈ Finset.range q, |(x t : ℝ)| ≤ (2 : ℝ) ^ 22 := by
    have hbij : ∑ t ∈ Finset.range q, |(x t : ℝ)| = ∑ d ∈ Finset.range q, |(x (q - 1 - d) : ℝ)| :=
      Finset.sum_bij (fun t _ => q - 1 - t)
        (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; omega)
        (fun d hd => ⟨q - 1 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), by have := Finset.mem_range.mp hd; omega⟩)
        (fun t ht => by rw [show q - 1 - (q - 1 - t) = t by have := Finset.mem_range.mp ht; omega])
    rw [hbij]
    calc _ ≤ ∑ d ∈ Finset.range q, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d :=
            Finset.sum_le_sum fun d hd => by exact_mod_cast hx_d d (Finset.mem_range.mp hd)
      _ ≤ ∑ d ∈ Finset.range 28, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq28) fun _ _ _ => by positivity
      _ ≤ (2 : ℝ) ^ 22 := by
            have hgeom : ∑ d ∈ Finset.range 28, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d =
                (11 : ℝ) * ((1502 / 1000 : ℝ) ^ 28 - 1) / (502 / 1000 : ℝ) := by
              rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1502 / 1000 : ℝ) ≠ 1)]; ring
            rw [hgeom]; norm_num
  have hsum_Q : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 22 := by
    have hcast : ((∑ t ∈ Finset.range q, |(x t : ℚ)| : ℚ) : ℝ) ≤ (((2 : ℚ) ^ 22 : ℚ) : ℝ) := by
      simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hsum_R
    exact Rat.cast_le.mp hcast
  have hphi : primalPhi k a q x Bmat ≤ 2 ^ 65 := by
    unfold primalPhi
    have hsum_nat : ∑ t ∈ Finset.range q, (x t).natAbs ≤ 2 ^ 22 := by
      have hQ : ((∑ t ∈ Finset.range q, (x t).natAbs : Nat) : ℚ) ≤ ((2 ^ 22 : Nat) : ℚ) := by
        rw [Nat.cast_sum]
        have heq : ∑ t ∈ Finset.range q, ((x t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
          Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [heq]; exact_mod_cast hsum_Q
      exact_mod_cast hQ
    calc ∑ t ∈ Finset.range q, (x t).natAbs * rowMax k Bmat (a + t)
        ≤ ∑ t ∈ Finset.range q, (x t).natAbs * 2 ^ 39 :=
            Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hrmax t (Finset.mem_range.mp ht))
      _ = (∑ t ∈ Finset.range q, (x t).natAbs) * 2 ^ 39 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ 22 * 2 ^ 39 := Nat.mul_le_mul_right _ hsum_nat
      _ ≤ 2 ^ 65 := by decide
  exact ⟨hx20, hsum_Q, hphi⟩

private theorem step0_fpDualLInv_le_2_16 {q a : Nat} {MU : Nat → Nat → Int} (hq28 : q ≤ 28)
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384) :
    ∀ i < q, ∀ j < i, (|fpDualLInv 384 MU a i j| : ℝ) / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 16 := by
  intro i hi j hj
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  rw [div_le_iff₀ hP_pos]
  have h1 := step0_dualLInv_le_503 hq28 hmu i hi j hj
  have hp : (1503 / 1000 : ℝ) ^ (i - j - 1) ≤ (1503 / 1000 : ℝ) ^ 26 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 16 := by norm_num
  exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hnum) hP_pos.le)

/-- **Uniform Dual Relative-Error Bound (`η = 1/1001`)** for **ALL** nonzero `x : Nat → Int`,
**ANY** `G_hi ≤ 2^50`, and `gsSqQ ≥ 2^{-50}` (no `u_le` or `x_sum` assumption needed!). -/
theorem step0_dual_rho_rel_bounds {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) (step0G a G_hi))
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hgs_hi : gsSqQ B (a + (q - 1)) (by omega) ≤ (2 : ℚ) ^ 130)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + r) (by omega))
    (hgs_ratQ : ∀ l r (hl : l ≤ r) (hr : r < q),
      gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega))
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hnz : ∃ t < q, x t ≠ 0) :
    let ySq := ∑ c : Fin k, dualVecOfU B a q haq (fun r => (x (q - 1 - r) : ℝ)) c ^ 2
    ((1000 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) ≤
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384) ∧
    ((fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 ≤
      (1002 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq)) := by
  intro ySq
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hPQ_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  set G := step0G a G_hi
  have hGk : G k ≤ (2 : ℚ) ^ 50 := by
    dsimp only [G, step0G]; split_ifs
    · exact one_le_pow₀ (by norm_num)
    · exact hG_le
  set eps8 : ℝ := ((G k * (8 : ℚ) ^ k / (2 : ℚ) ^ 384 : ℚ) : ℝ)
  have heps_le : eps8 ≤ (1 : ℝ) / (2 : ℝ) ^ 139 := by
    have hQ : G k * (8 : ℚ) ^ k / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 139 := by
      rw [div_le_div_iff₀ hPQ_pos (by positivity)]
      have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 := by
        have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
        have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
        exact h2 ▸ h1
      calc G k * (8 : ℚ) ^ k * (2 : ℚ) ^ 139
          ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 195 * (2 : ℚ) ^ 139 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hGk h8 (by positivity) (by positivity)) (by positivity)
        _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add, ← pow_add]
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [eps8, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hR
  have heps_nn : 0 ≤ eps8 := by
    have hQ : 0 ≤ G k * (8 : ℚ) ^ k / (2 : ℚ) ^ 384 :=
      div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hPQ_pos.le
    exact Rat.cast_nonneg.mpr hQ
  have hgs_pos : ∀ r (hr : r < q), 0 < gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hgs_lb_R : ∀ r (hr : r < q), (1 : ℝ) / (2 : ℝ) ^ 50 ≤ gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    have hR := (Rat.cast_le (K := ℝ)).mpr (hgs_lb r hr)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hR
  have hgs_rat : ∀ l r (hl : l ≤ r) (hr : r < q),
      gsSq (rowToCol B) (a + l) ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) := fun l r hl hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega), gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    exact_mod_cast hgs_ratQ l r hl hr
  have hmu502 := step0_mu_le_502_1000 haq hchol
  have hLhat_le := step0_fpDualLInv_le_2_16 hq28 hmu502
  let u : Nat → ℝ := fun r => (x (q - 1 - r) : ℝ)
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < q ∧ j < q then (gsMuQ B (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let L_hat : Nat → Nat → ℝ := fun i j => (fpDualLInv 384 MU a i j : ℝ) / (2 : ℝ) ^ 384
  let w : Nat → ℝ := fwdSub L u
  let w_hat : Nat → ℝ := fun i => u i + ∑ j ∈ Finset.range i, L_hat i j * u j
  have hySq_eq : ySq = ∑ r ∈ Finset.range q, w r ^ 2 / gsSq (rowToCol B) (a + r) :=
    dualVecOfU_normSq haq hchol.hdet u
  -- Lower bound `ySq * gsSq(a + q - 1) ≥ 2^{-13}` using smallest `rmin < q` with `u rmin ≠ 0`
  have hS_ne : ((Finset.range q).filter (fun r => u r ≠ 0)).Nonempty := by
    obtain ⟨t, htq, htx⟩ := hnz
    refine ⟨q - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    dsimp only [u]; rw [show q - 1 - (q - 1 - t) = t by omega]; exact_mod_cast htx
  set S_u := (Finset.range q).filter (fun r => u r ≠ 0)
  set rmin := S_u.min' hS_ne
  have hrm_mem : rmin ∈ S_u := Finset.min'_mem S_u hS_ne
  have hrm_q : rmin < q := Finset.mem_range.mp (Finset.mem_filter.mp hrm_mem).1
  have hrm_nz : x (q - 1 - rmin) ≠ 0 := by
    have h := (Finset.mem_filter.mp hrm_mem).2; dsimp only [u] at h; exact_mod_cast h
  have hw_lt_zero : ∀ j < rmin, w j = 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm
      have hspec := fwdSub_spec L u j
      have huj : u j = 0 := by
        by_contra hne
        have := Finset.min'_le S_u j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
        omega
      rw [huj, Finset.sum_eq_zero fun t ht => by change L j t * w t = 0; rw [ih t (Finset.mem_range.mp ht) (by have := Finset.mem_range.mp ht; omega), mul_zero], add_zero] at hspec
      exact hspec
  have hw_rm_sq : (1 : ℝ) ≤ w rmin ^ 2 := by
    have hspec := fwdSub_spec L u rmin
    rw [Finset.sum_eq_zero fun t ht => by change L rmin t * w t = 0; rw [hw_lt_zero t (Finset.mem_range.mp ht), mul_zero], add_zero] at hspec
    change w rmin = u rmin at hspec
    rw [hspec]; dsimp only [u]
    have h1 : (1 : Int) ≤ x (q - 1 - rmin) ^ 2 := by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (x (q - 1 - rmin))]
    exact_mod_cast h1
  have hy_lb : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    have hsingle : w rmin ^ 2 / gsSq (rowToCol B) (a + rmin) ≤ ySq := by
      rw [hySq_eq]
      exact Finset.single_le_sum (fun r hr => div_nonneg (sq_nonneg _) (hgs_pos r (Finset.mem_range.mp hr)).le)
        (Finset.mem_range.mpr hrm_q)
    have h1 : 1 / gsSq (rowToCol B) (a + rmin) ≤ ySq :=
      (div_le_div_of_nonneg_right hw_rm_sq (hgs_pos rmin hrm_q).le).trans hsingle
    have h2 : gsSq (rowToCol B) (a + rmin) ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + (q - 1)) :=
      hgs_rat rmin (q - 1) (by omega) (by omega)
    have h3 : (1 : ℝ) ≤ gsSq (rowToCol B) (a + rmin) * ySq := (div_le_iff₀ (hgs_pos rmin hrm_q)).mp h1 |>.trans_eq (mul_comm _ _)
    have hy_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h3.trans ((mul_le_mul_of_nonneg_right h2 hy_nn).trans_eq (by ring))
  have hQ_pos : 0 < gsSq (rowToCol B) (a + (q - 1)) * ySq :=
    by nlinarith only [hy_lb]
  -- Perturbation bound on `|w_hat r - w r| / √gsSq(a + r)` via `dual_perturbation_identity`
  have hmu_err : ∀ i < q, ∀ j < i,
      |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ 384 - L i j| ≤ 4 * eps8 := fun i hi j hj => by
    dsimp only [L]; rw [dite_eq_left ⟨hi, by omega⟩]
    have hme := hchol.hMU_err (a + i) (a + j) (by omega) (by omega)
    have hmul : G (a + j) * (8 : ℚ) ^ (a + j) ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_mono (a + j) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hQ : |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega)| ≤
        4 * (G k * (8 : ℚ) ^ k / (2 : ℚ) ^ 384) :=
      hme.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hPQ_pos.le) (by norm_num))
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
  set δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ 114
  have hw_err_sq : ∀ r < q, (w_hat r - w r) ^ 2 / gsSq (rowToCol B) (a + r) ≤ (1 : ℝ) / (2 : ℝ) ^ 210 * ySq := by
    intro r hr
    have hid := dual_perturbation_identity L_hat L u r
    have hcoef : ∀ l < r,
        |L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l| ≤ δ := fun l hl => by
      have hres := fpDualLInv_residual (FP_P := 384) (DBKZ_K := q) (MU := MU) (a := a) hr hl
      have hdiff_eq :
          (L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l) =
          (L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 +
            ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)) +
          (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384) +
          ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff_eq]
      have h1 := abs_add_le
        ((L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 +
          ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)) +
         (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384))
        (∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384))
      have h2 := abs_add_le
        (L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 +
          ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384))
        (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384)
      have hm0 : |L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384| ≤ 4 * eps8 := by
        rw [abs_sub_comm]; exact hmu_err r hr l hl
      have hs0 : |∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)| ≤
          28 * (2 : ℝ) ^ 16 * (4 * eps8) := by
        calc _ ≤ ∑ t ∈ Finset.Ico (l + 1) r, |L_hat r t| * |L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => by rw [abs_mul])
          _ ≤ ∑ _t ∈ Finset.Ico (l + 1) r, (2 : ℝ) ^ 16 * (4 * eps8) :=
                Finset.sum_le_sum fun t ht => by
                  have ⟨h1t, h2t⟩ := Finset.mem_Ico.mp ht
                  refine mul_le_mul (by dsimp only [L_hat]; rw [abs_div, abs_of_pos hP_pos]; exact hLhat_le r hr t h2t) ?_ (abs_nonneg _) (by positivity)
                  rw [abs_sub_comm]; exact hmu_err t (by omega) l (by omega)
          _ = ((r - (l + 1) : Nat) : ℝ) * ((2 : ℝ) ^ 16 * (4 * eps8)) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ 28 * (2 : ℝ) ^ 16 * (4 * eps8) := by
                have hc : ((r - (l + 1) : Nat) : ℝ) ≤ 28 := by exact_mod_cast (by omega : r - (l + 1) ≤ 28)
                nlinarith only [hc, heps_nn]
      have hres_le : (q : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 139 := by
        have hqR : (q : ℝ) ≤ 28 := by exact_mod_cast hq28
        have hp : (28 : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 139 := by
          have hsp : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 245 * (2 : ℝ) ^ 139 := by rw [← pow_add]
          rw [hsp, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (28 : ℝ) ≤ (2 : ℝ) ^ 245 := le_trans (by norm_num : (28 : ℝ) ≤ (2 : ℝ) ^ 5) (pow_le_pow_right₀ (by norm_num) (by decide))
          have hpos : (0 : ℝ) < (2 : ℝ) ^ 139 := by positivity
          nlinarith only [this, hpos]
        exact (div_le_div_of_nonneg_right hqR hP_pos.le).trans hp
      have hsum_d : (1 : ℝ) / (2 : ℝ) ^ 139 + 4 * (1 / (2 : ℝ) ^ 139) + 28 * (2 : ℝ) ^ 16 * (4 * (1 / (2 : ℝ) ^ 139)) ≤ δ := by
        dsimp only [δ]; norm_num
      linarith only [h1, h2, hres, hm0, hs0, hres_le, heps_le, hsum_d]
    have habs : |w_hat r - w r| ≤ δ * ∑ l ∈ Finset.range r, |w l| := by
      dsimp only [w_hat, w, L_hat] at hid ⊢
      rw [hid, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoef l (Finset.mem_range.mp hl)) (abs_nonneg _)
    have hcs_l : (∑ l ∈ Finset.range r, |w l|) ^ 2 ≤ (r : ℝ) * ∑ l ∈ Finset.range r, w l ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range r) (fun _ => (1 : ℝ)) (fun l => |w l|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sq_abs] at h
      exact h
    have hsum_w : ∑ l ∈ Finset.range r, w l ^ 2 ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq := by
      calc ∑ l ∈ Finset.range r, w l ^ 2
          = ∑ l ∈ Finset.range r, gsSq (rowToCol B) (a + l) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_congr rfl fun l hl => by field_simp [(hgs_pos l (by have := Finset.mem_range.mp hl; omega)).ne']
        _ ≤ ∑ l ∈ Finset.range r, ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r)) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
                (hgs_rat l r (Finset.mem_range.mp hl).le hr) (div_nonneg (sq_nonneg _) (hgs_pos l (by have := Finset.mem_range.mp hl; omega)).le)
        _ = (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ∑ l ∈ Finset.range r, w l ^ 2 / gsSq (rowToCol B) (a + l) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hgs_pos r hr).le)
              rw [hySq_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le)
                fun j hj _ => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le
    have hsq1 : (w_hat r - w r) ^ 2 ≤ δ ^ 2 * ((28 : ℝ) * ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq)) := by
      have h0 : (w_hat r - w r) ^ 2 ≤ (δ * ∑ l ∈ Finset.range r, |w l|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hr28 : (r : ℝ) ≤ 28 := by exact_mod_cast (by omega : r ≤ 28)
      have hw_nn : 0 ≤ ∑ l ∈ Finset.range r, w l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs2 : (∑ l ∈ Finset.range r, |w l|) ^ 2 ≤ 28 * ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq) :=
        hcs_l.trans (mul_le_mul hr28 hsum_w hw_nn (by norm_num))
      exact h0.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
    have hdiv := div_le_div_of_nonneg_right hsq1 (hgs_pos r hr).le
    have hc : δ ^ 2 * 28 * (2 : ℝ) ^ 13 ≤ (1 : ℝ) / (2 : ℝ) ^ 210 := by dsimp only [δ]; norm_num
    have heq : δ ^ 2 * (28 * ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq)) / gsSq (rowToCol B) (a + r) =
        (δ ^ 2 * 28 * (2 : ℝ) ^ 13) * ySq := by field_simp [(hgs_pos r hr).ne']
    rw [heq] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Exact term-by-term bound comparing `fpTerm(fpDualD, sj, x r') / 2^384` against `gsSq(a+q-1) * w_r^2 / gsSq(a+r)`
  have hterm_err : ∀ r' ∈ Finset.range q,
      |(fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))| ≤
      (1 : ℝ) / (2 : ℝ) ^ 100 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    intro r' hr'_mem
    have hr' : r' < q := Finset.mem_range.mp hr'_mem
    set r := q - 1 - r'
    have hr : r < q := by omega
    have hu_eq : (x r' : ℝ) + (fpSj (fpDualMU 384 q MU a) 0 r' q x : ℝ) / (2 : ℝ) ^ 384 = w_hat r := by
      dsimp only [w_hat, u, fpSj]
      rw [show q - 1 - r = r' by omega, Int.cast_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_bij (fun t' _ => q - 1 - t')
        (fun t' ht' => by have := Finset.mem_Ico.mp ht'; exact Finset.mem_range.mpr (by omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
        (fun j hj => ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
        (fun t' ht' => by
          dsimp only [fpDualMU, L_hat]
          rw [Nat.zero_add, Nat.zero_add, show q - 1 - (q - 1 - t') = t' by have := Finset.mem_Ico.mp ht'; omega, Int.cast_mul]; ring)
    have hD_err_fn : ∀ s (hs : s < q),
        |(D (a + s) : ℝ) / (2 : ℝ) ^ 384 - gsSq (rowToCol B) (a + s)| ≤ eps8 * gsSq (rowToCol B) (a + s) := fun s hs => by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      have h1 := hchol.hD_err (a + s) (by omega); simp only [gsSqS_zero] at h1
      have hmul : G (a + s) * (8 : ℚ) ^ (a + s) ≤ G k * (8 : ℚ) ^ k :=
        mul_le_mul (hchol.hG_mono (a + s) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity) (by linarith only [hchol.hG_ge1 k])
      have hQ := h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hPQ_pos.le)
        (bStar_props B hchol.hdet (a + s) (by omega)).2.1.le)
      have hR := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
    have hD_last_err := hD_err_fn (q - 1) (by omega)
    have hD_r_err := hD_err_fn r hr
    set Dq := (D (a + (q - 1)) : ℝ) / (2 : ℝ) ^ 384
    set Dr := (D (a + r) : ℝ) / (2 : ℝ) ^ 384
    set gq := gsSq (rowToCol B) (a + (q - 1))
    set gr := gsSq (rowToCol B) (a + r)
    have hgq_p : 0 < gq := hgs_pos (q - 1) (by omega)
    have hgr_p : 0 < gr := hgs_pos r hr
    have hDr_p : 0 < Dr := div_pos (by exact_mod_cast hD_pos r hr) hP_pos
    have hDdual_pos : 0 ≤ (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 := by
      unfold fpDualD
      have h1 : 0 ≤ (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r')) :=
        Int.ediv_nonneg (mul_nonneg (hD_pos (q - 1) (by omega)).le hP2_pos.le) (hD_pos (q - 1 - r') (by omega)).le
      exact div_nonneg (by exact_mod_cast h1) hP_pos.le
    have hDdual_div : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr| ≤ 1 / (2 : ℝ) ^ 384 := by
      unfold fpDualD; set num := D (a + (q - 1)) * (2 : Int) ^ 384; set den := D (a + r)
      have hden_p : (0 : Int) < den := hD_pos r hr
      have hdm := Int.mul_ediv_add_emod num den
      have hr0 := Int.emod_nonneg num hden_p.ne'
      have hr1 := Int.emod_lt_of_pos num hden_p
      have hcast : (num : ℝ) = (den : ℝ) * ((num / den : Int) : ℝ) + ((num % den : Int) : ℝ) := by exact_mod_cast hdm.symm
      have hnum_eq : (num : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) = Dq / Dr := by
        dsimp only [num, den, Dq, Dr]; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp [hP_pos.ne', (show (D (a + r) : ℝ) ≠ 0 by exact_mod_cast (hD_pos r hr).ne')]
      have hsub : Dq / Dr - ((num / den : Int) : ℝ) / (2 : ℝ) ^ 384 = ((num % den : Int) : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) := by
        have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_p.ne'
        rw [← hnum_eq, hcast]; field_simp [hP_pos.ne', hden_ne]; ring
      rw [abs_sub_comm, hsub, abs_div, abs_of_pos (mul_pos (by exact_mod_cast hden_p) hP_pos),
          abs_of_nonneg (by exact_mod_cast hr0)]
      exact (div_le_div_iff₀ (mul_pos (by exact_mod_cast hden_p) hP_pos) hP_pos).mpr
        (by
          have h1 : ((num % den : Int) : ℝ) ≤ (den : ℝ) := by exact_mod_cast hr1.le
          have := mul_le_mul_of_nonneg_right h1 hP_pos.le
          linarith only [this])
    have hDq_Dr_err : |Dq / Dr - gq / gr| ≤ 3 * eps8 * (gq / gr) := by
      have he1 : eps8 ≤ 1 / 3 := heps_le.trans (by norm_num)
      have hDr_lo : (1 - eps8) * gr ≤ Dr := by linarith only [(abs_le.mp hD_r_err).1]
      have hDr_hi : Dr ≤ (1 + eps8) * gr := by linarith only [(abs_le.mp hD_r_err).2]
      have hDq_lo : (1 - eps8) * gq ≤ Dq := by linarith only [(abs_le.mp hD_last_err).1]
      have hDq_hi : Dq ≤ (1 + eps8) * gq := by linarith only [(abs_le.mp hD_last_err).2]
      have hdiff : Dq / Dr - gq / gr = (Dq * gr - gq * Dr) / (Dr * gr) := by field_simp [hDr_p.ne', hgr_p.ne']
      rw [hdiff, abs_div, abs_of_pos (mul_pos hDr_p hgr_p)]
      have hnum_bd : |Dq * gr - gq * Dr| ≤ 2 * eps8 * (gq * gr) := by
        rw [abs_le]; constructor <;> nlinarith only [hDr_lo, hDr_hi, hDq_lo, hDq_hi, hgq_p, hgr_p, heps_nn]
      have hden_lo : (2 / 3 : ℝ) * (gr * gr) ≤ Dr * gr := by
        have h1 := mul_le_mul_of_nonneg_right he1 hgr_p.le
        have h2 := mul_le_mul_of_nonneg_right (show (2 / 3 : ℝ) * gr ≤ Dr by linarith only [hDr_lo, h1]) hgr_p.le
        linarith only [h2]
      rw [show 3 * eps8 * (gq / gr) = (3 * eps8 * gq) / gr by ring, div_le_div_iff₀ (mul_pos hDr_p hgr_p) hgr_p]
      have h1 : |Dq * gr - gq * Dr| * gr ≤ 2 * eps8 * (gq * gr) * gr := mul_le_mul_of_nonneg_right hnum_bd hgr_p.le
      have h2 : 2 * eps8 * (gq * gr) * gr ≤ 3 * eps8 * gq * (Dr * gr) := by
        have h3 := mul_le_mul_of_nonneg_left hden_lo (show 0 ≤ 3 * eps8 * gq by positivity)
        linarith only [h3]
      exact h1.trans h2
    have hD_tot : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - gq / gr| ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
      have htri := abs_add_le ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr) (Dq / Dr - gq / gr)
      rw [sub_add_sub_cancel] at htri
      have h1_eps : (1 : ℝ) / (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
        have hgq_hi : gr ≤ (2 : ℝ) ^ 13 * gq := hgs_rat r (q - 1) (by omega) (by omega)
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gq / gr) := by
          rw [mul_div_assoc', le_div_iff₀ hgr_p]; linarith only [hgq_hi]
        rw [show ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) = ((2 : ℝ) ^ 13 * (gq / gr)) / (2 : ℝ) ^ 384 by ring]
        exact div_le_div_of_nonneg_right h1_le hP_pos.le
      have hadd := add_le_add (hDdual_div.trans h1_eps) hDq_Dr_err
      have hsum : ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) + 3 * eps8 * (gq / gr) ≤
          (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
        have : 0 ≤ eps8 * (gq / gr) := mul_nonneg heps_nn (div_nonneg hgq_p.le hgr_p.le)
        linarith only [this]
      exact htri.trans (hadd.trans hsum)
    have hD_le2 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 ≤ 2 * (gq / gr) := by
      have h13_384 : (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 / 2 := by
        have hp : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 := by rw [← pow_add]
        rw [hp, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 370 := one_le_pow₀ (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 14)
        rw [mul_one] at hmul
        calc (2 : ℝ) ^ 13 * 2 = (2 : ℝ) ^ 14 := by norm_num
          _ ≤ (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 := hmul
          _ = 1 * ((2 : ℝ) ^ 14 * (2 : ℝ) ^ 370) := (one_mul _).symm
      have he : 4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 := by
        linarith only [heps_le, h13_384, (by norm_num : (4 : ℝ) * (1 / (2 : ℝ) ^ 139) ≤ 1 / 2)]
      nlinarith only [(abs_le.mp hD_tot).2, he, hgq_p, hgr_p, div_nonneg hgq_p.le hgr_p.le]
    have htb : |((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384) -
        w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384)| ≤
        ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 := by
      have hDD_pos : 0 < fpDualD 384 q D a r' := by
        have hD1 := hD_pos (q - 1) (by omega); have hD2 := hD_pos (q - 1 - r') (by omega)
        -- `fpDualD = (D(a+q-1) * 2^384) / D(a+r)`, and `D(a+r) ≤ 2^14 * D(a+q-1) < 2^384 * D(a+q-1)`!
        unfold fpDualD
        have hratio : D (a + (q - 1 - r')) ≤ D (a + (q - 1)) * (2 : Int) ^ 384 := by
          have h1 := hgs_rat r (q - 1) (by omega) (by omega)
          have h2 : Dr ≤ 2 * gr := by have he : eps8 ≤ 1 := heps_le.trans (by norm_num); nlinarith only [(abs_le.mp hD_r_err).2, he, hgr_p]
          have h3 : (1 / 2 : ℝ) * gq ≤ Dq := by have he : eps8 ≤ 1 / 2 := heps_le.trans (by norm_num); nlinarith only [(abs_le.mp hD_last_err).1, he, hgq_p]
          have hR : (D (a + (q - 1 - r')) : ℝ) ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := by
            have h14 : (2 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
            have h14' : Dr ≤ (2 : ℝ) ^ 15 * Dq := by
              calc Dr ≤ 2 * gr := h2
                _ ≤ 2 * ((2 : ℝ) ^ 13 * gq) := mul_le_mul_of_nonneg_left h1 (by norm_num)
                _ = (2 : ℝ) ^ 14 * gq := by ring
                _ ≤ (2 : ℝ) ^ 14 * (2 * Dq) := mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity)
                _ = (2 : ℝ) ^ 15 * Dq := by ring
            have hle := h14'.trans (mul_le_mul_of_nonneg_right h14 (div_nonneg (by exact_mod_cast hD1.le) hP_pos.le))
            have hmul := mul_le_mul_of_nonneg_right hle hP_pos.le
            dsimp only [Dr, Dq] at hmul; field_simp [hP_pos.ne'] at hmul; rw [mul_comm] at hmul; exact hmul
          have hR' : (D (a + (q - 1 - r')) : ℝ) ≤ ((D (a + (q - 1)) * (2 : Int) ^ 384 : Int) : ℝ) := by
            rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact hR
          exact_mod_cast hR'
        have hge1 : 1 ≤ (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r')) :=
          (Int.le_ediv_iff_mul_le hD2).mpr (by rw [one_mul]; exact hratio)
        omega
      have hQ := fpTerm_div_bounds (P := 384) (sj := fpSj (fpDualMU 384 q MU a) 0 r' q x) (xr := x r') hDD_pos
      have h1R : w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) -
          ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 <
          (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 := by
        rw [← hu_eq]; exact_mod_cast hQ.1
      have h2R : (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 ≤
          w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) := by
        rw [← hu_eq]; exact_mod_cast hQ.2
      exact abs_le.mpr ⟨by linarith only [h1R], by linarith only [h2R, div_nonneg (add_nonneg hDdual_pos zero_le_one) hP_pos.le]⟩
    have hround_bd : ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 ≤
        (1 : ℝ) / (2 : ℝ) ^ 105 * (gq * ySq) := by
      have hgq_hi : gq ≤ (2 : ℝ) ^ 130 := by
        dsimp only [gq]; rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
        have hR := (Rat.cast_le (K := ℝ)).mpr hgs_hi
        simpa only [Rat.cast_pow, Rat.cast_ofNat] using hR
      have h1_gr : (1 : ℝ) / gr ≤ (2 : ℝ) ^ 50 :=
        (div_le_iff₀ hgr_p).mpr (by have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 50)).mp (hgs_lb_R r hr); linarith only [this])
      have hgq_gr : gq / gr ≤ (2 : ℝ) ^ 180 := by
        calc gq / gr = gq * (1 / gr) := by ring
          _ ≤ (2 : ℝ) ^ 130 * (2 : ℝ) ^ 50 := mul_le_mul hgq_hi h1_gr (div_nonneg zero_le_one hgr_p.le) (by positivity)
          _ = (2 : ℝ) ^ 180 := by rw [← pow_add]
      have hnum : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 195 * (gq * ySq) := by
        have h1 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 182 := by
          have hc : 2 * (2 : ℝ) ^ 180 + 1 ≤ (2 : ℝ) ^ 182 := by norm_num
          linarith only [hD_le2, hgq_gr, hc]
        have h2 := mul_le_mul_of_nonneg_left hy_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 182)
        rw [mul_one] at h2
        calc _ ≤ (2 : ℝ) ^ 182 := h1
          _ ≤ (2 : ℝ) ^ 182 * ((2 : ℝ) ^ 13 * (gq * ySq)) := h2
          _ = (2 : ℝ) ^ 195 * (gq * ySq) := by rw [← mul_assoc, ← pow_add]
      calc ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384
          ≤ ((2 : ℝ) ^ 195 * (gq * ySq)) / (2 : ℝ) ^ 384 := div_le_div_of_nonneg_right hnum hP_pos.le
        _ = ((2 : ℝ) ^ 195 / (2 : ℝ) ^ 384) * (gq * ySq) := by ring
        _ ≤ (1 / (2 : ℝ) ^ 105) * (gq * ySq) := by
              refine mul_le_mul_of_nonneg_right ?_ hQ_pos.le
              have hp : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 195 * (2 : ℝ) ^ 189 := by rw [← pow_add]
              rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
              have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 105 ≤ 189)
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hdiff_w : |w_hat r ^ 2 - w r ^ 2| / gr ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by
        rw [hySq_eq]
        exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le)
          (Finset.mem_range.mpr hr)
      have herr_r := hw_err_sq r hr
      set a1 := |w_hat r - w r| / Real.sqrt gr
      set b1 := |w r| / Real.sqrt gr
      have hsq_a : a1 ^ 2 ≤ (1 / (2 : ℝ) ^ 210) * ySq := by
        dsimp only [a1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact herr_r
      have hsq_b : b1 ^ 2 ≤ ySq := by
        dsimp only [b1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact hw_r_sq
      have hab : a1 * b1 ≤ (1 / (2 : ℝ) ^ 105) * ySq := by
        have hsq : (a1 * b1) ^ 2 ≤ ((1 / (2 : ℝ) ^ 105) * ySq) ^ 2 := by
          rw [mul_pow, mul_pow]
          have hc : (1 / (2 : ℝ) ^ 105) ^ 2 = (1 / (2 : ℝ) ^ 210 : ℝ) := by norm_num
          rw [hc]
          calc a1 ^ 2 * b1 ^ 2 ≤ ((1 / (2 : ℝ) ^ 210) * ySq) * ySq := mul_le_mul hsq_a hsq_b (sq_nonneg _) (by positivity)
            _ = (1 / (2 : ℝ) ^ 210) * ySq ^ 2 := by ring
        have hnn : 0 ≤ a1 * b1 := mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        nlinarith only [hsq, hnn, (show 0 ≤ (1 / (2 : ℝ) ^ 105) * ySq by positivity)]
      have htri_sq : |w_hat r ^ 2 - w r ^ 2| / gr ≤ 2 * (a1 * b1) + a1 ^ 2 := by
        have h0 : |w_hat r ^ 2 - w r ^ 2| ≤ |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) := by
          rw [show w_hat r ^ 2 - w r ^ 2 = (w_hat r - w r) * (w_hat r + w r) by ring, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := abs_add_le (w_hat r - w r) (2 * w r)
          rw [show (w_hat r - w r) + 2 * w r = w_hat r + w r by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
          linarith only [h1]
        have hd := div_le_div_of_nonneg_right h0 hgr_p.le
        have heq : |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) / gr = 2 * (a1 * b1) + a1 ^ 2 := by
          dsimp only [a1, b1]; field_simp [(Real.sqrt_pos.mpr hgr_p).ne']; rw [Real.sq_sqrt hgr_p.le]
        linarith only [hd, heq]
      have hnum : 2 * (1 / (2 : ℝ) ^ 105) + (1 / (2 : ℝ) ^ 210) ≤ 1 / (2 : ℝ) ^ 103 := by norm_num
      have hy_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [htri_sq, hab, hsq_a, hnum, hy_nn]
    have hw_hat_sq : w_hat r ^ 2 / gr ≤ 2 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by
        rw [hySq_eq]
        exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le)
          (Finset.mem_range.mpr hr)
      have h1 : (w_hat r ^ 2 - w r ^ 2) / gr ≤ (1 / (2 : ℝ) ^ 103) * ySq := (le_abs_self _).trans (by rw [abs_div, abs_of_pos hgr_p]; exact hdiff_w)
      have h2 : (1 : ℝ) / (2 : ℝ) ^ 103 ≤ 1 := by norm_num
      have hy_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_right h2 hy_nn; rw [one_mul] at h3
      rw [sub_div] at h1; linarith only [h1, h3, hw_r_sq]
    have h2_abs : |w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr)| ≤
        (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) * (gq * ySq) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc w_hat r ^ 2 * |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - gq / gr|
          ≤ w_hat r ^ 2 * ((4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr)) := mul_le_mul_of_nonneg_left hD_tot (sq_nonneg _)
        _ = (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (w_hat r ^ 2 / gr)) := by ring
        _ ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (2 * ySq)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_hat_sq hgq_p.le) (by positivity)
        _ = (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) * (gq * ySq) := by ring
    have h3_abs : |w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr)| ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * (gq * ySq) := by
      rw [show w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr) = gq * ((w_hat r ^ 2 - w r ^ 2) / gr) by ring,
          abs_mul, abs_of_pos hgq_p, abs_div, abs_of_pos hgr_p]
      exact (mul_le_mul_of_nonneg_left hdiff_w hgq_p.le).trans_eq (by ring)
    have htri1 := abs_add_le
      ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384))
      (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - gq * (w r ^ 2 / gr))
    have htri2 := abs_add_le
      (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr))
      (w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr))
    rw [sub_add_sub_cancel] at htri1 htri2
    have hcoef : (1 : ℝ) / (2 : ℝ) ^ 105 + (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 100 := by
      have h14_384 : 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) ≤ 1 / (2 : ℝ) ^ 139 := by
        have hp : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 := by rw [← pow_add]
        rw [show 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) = (2 : ℝ) ^ 14 / (2 : ℝ) ^ 384 by rw [pow_succ]; ring, hp,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 139 ≤ 370)
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      linarith only [heps_le, h14_384, (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 105 + 8 * (1 / (2 : ℝ) ^ 139) + 1 / (2 : ℝ) ^ 139 + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 100)]
    linarith only [htri1, htri2, htb, hround_bd, h2_abs, h3_abs, mul_le_mul_of_nonneg_right hcoef hQ_pos.le]
  have hrho_eq : (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 -
      gsSq (rowToCol B) (a + (q - 1)) * ySq =
      ∑ r' ∈ Finset.range q,
        ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
          gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))) := by
    unfold fpRho fpTailRho
    rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div]
    simp_rw [Nat.zero_add]
    have hsum_y : gsSq (rowToCol B) (a + (q - 1)) * ySq =
        ∑ r' ∈ Finset.range q, gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r'))) := by
      rw [hySq_eq, Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => q - 1 - r)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun r1 hr1 r2 hr2 h => by have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2; omega)
        (fun r' hr' => ⟨q - 1 - r', Finset.mem_range.mpr (by have := Finset.mem_range.mp hr'; omega), by have := Finset.mem_range.mp hr'; omega⟩)
        (fun r hr => by rw [show q - 1 - (q - 1 - r) = r by have := Finset.mem_range.mp hr; omega])
    rw [hsum_y, ← Finset.sum_sub_distrib]
  have htot : |(fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 -
      gsSq (rowToCol B) (a + (q - 1)) * ySq| ≤ (1 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    rw [hrho_eq]
    calc _ ≤ ∑ _r' ∈ Finset.range q, (1 / (2 : ℝ) ^ 100) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_err)
      _ = (q : ℝ) * (1 / (2 : ℝ) ^ 100) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (1 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
            refine mul_le_mul_of_nonneg_right ?_ hQ_pos.le
            have hqR : (q : ℝ) ≤ 28 := by exact_mod_cast hq28
            have hn : (28 : ℝ) * (1 / (2 : ℝ) ^ 100) ≤ 1 / 1001 := by norm_num
            linarith only [hqR, hn]
  have hab := abs_le.mp htot
  exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩

end Submission.Tower
