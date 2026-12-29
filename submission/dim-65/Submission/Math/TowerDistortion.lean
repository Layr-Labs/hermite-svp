module

public import Submission.Math.GaussianPoisson
public import Submission.Math.FlagHom
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise Density-Ratio Distortion `K_m` Calculus & Certified `40 ≤ k ≤ 65` Table (`TowerDistortion`)

Formalizes the exact projective density-ratio distortion invariant `DensityRatioBound p q K`
propagated down the multi-cycle nested `F_2^k` flag sublattice tower:

1. **Projective Density-Ratio Span (`DensityRatioBound p q K`):**
   `∃ 0 < a ≤ b, b ≤ K * a ∧ ∀ x, a * q x ≤ p x ∧ p x ≤ b * q x`.
   - For normalized distributions (`∑' p = ∑' q = 1`), implies two-sided pointwise bounds
     `(1 / K) * q x ≤ p x ≤ K * q x` (`pointwise_bounds`).
   - Preserved **with zero loss** under conditioning on any coset `C_c` (`cond_coset`).
2. **Exact Gaussian Parallelogram Identity (`gaussianRho_parallelogram`):**
   `ρ_{√2 s}(w₁) · ρ_{√2 s}(w₂) = ρ_s(z) · ρ_s(w₁ - z)` whenever `w₁ + w₂ = 2 • z`.
3. **Upper-Level Fixed-Coset 1-Slot Step (`fixedCoset_K_step`, `4 ≤ m ≤ L_f`):**
   `K_{m-1} ≤ K_m^2 · ((1 + ε_fc) / (1 - ε_fc))`.
4. **Middle-Level Two-Stream FIFO Step (`twoStreamFifo_K_step`, `m = 2, 3`):**
   Exact averaged coset-pairing identity `averaged_coset_pairing_eq` yielding
   `K_{m-1} ≤ K_m^3 · ((1 + ε_num) / (1 - ε_num)) · ((1 + ε_den) / (1 - ε_den))`.
5. **Level-1 `L_{0,eff}` & Coset Probability Lower Bounds (`level1_L0_eff_bound`, `level1_coset_prob_lb`):**
   Exact bridge into `Level1AS18.lean` and `TwoStreamFifo.lean`.
6. **Certified Rational Table (`40 ≤ k ≤ 65`, Light & Heavy):**
   Proves `δ_K ≤ 124 / 10^9` (`deltaK_le_rat`) and certifies rational upper bounds on `K_1(k)`,
   lower bounds on `L_{0,eff}(k)`, and FIFO coset density lower bounds (`17/20` Light, `61/100`
   Heavy) across all 26 dimensions `40 ≤ k ≤ 65` in Lean's kernel (`by decide`, ZERO `native_decide`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] public section

namespace Submission.Math.TowerDistortion

open scoped BigOperators
open Submission.Math.GaussianPoisson

/-! ## Section 1: Projective Density-Ratio Distortion `DensityRatioBound` -/

/-- Projective density-ratio span `≤ K`: there exist positive constants `0 < a ≤ b` with
`b ≤ K * a` such that `a * q x ≤ p x ≤ b * q x` pointwise. -/
def DensityRatioBound {α : Type*} (p q : α → ℝ) (K : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ K * a ∧ ∀ x, a * q x ≤ p x ∧ p x ≤ b * q x

theorem DensityRatioBound.mono {α : Type*} {p q : α → ℝ} {K1 K2 : ℝ}
    (h : DensityRatioBound p q K1) (hle : K1 ≤ K2) : DensityRatioBound p q K2 := by
  obtain ⟨a, b, ha, hab, hK, hpt⟩ := h
  exact ⟨a, b, ha, hab, le_trans hK (mul_le_mul_of_nonneg_right hle ha.le), hpt⟩

theorem DensityRatioBound.one_le {α : Type*} {p q : α → ℝ} {K : ℝ}
    (h : DensityRatioBound p q K) : 1 ≤ K := by
  obtain ⟨a, b, ha, hab, hK, _⟩ := h
  have h1 : 1 * a ≤ K * a := by linarith
  exact le_of_mul_le_mul_right h1 ha

/-- For normalized probability mass functions (`∑' p = 1`, `∑' q = 1`),
`DensityRatioBound p q K` implies `a ≤ 1 ≤ b` and two-sided pointwise bounds
`(1 / K) * q x ≤ p x ≤ K * q x`. -/
theorem DensityRatioBound.pointwise_bounds {α : Type*} {p q : α → ℝ} {K : ℝ}
    (h : DensityRatioBound p q K)
    (hq_nn : ∀ x, 0 ≤ q x)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp1 : (∑' x, p x) = 1) (hq1 : (∑' x, q x) = 1) :
    ∀ x, (1 / K) * q x ≤ p x ∧ p x ≤ K * q x := by
  obtain ⟨a, b, ha, hab, hK, hpt⟩ := h
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (DensityRatioBound.one_le ⟨a, b, ha, hab, hK, hpt⟩)
  have ha_le1 : a ≤ 1 := by
    have hsum : ∑' x, a * q x ≤ ∑' x, p x :=
      (hq_sum.mul_left a).tsum_le_tsum (fun x => (hpt x).1) hp_sum
    rw [tsum_mul_left, hq1, hp1, mul_one] at hsum
    exact hsum
  have h1_le_b : 1 ≤ b := by
    have hsum : ∑' x, p x ≤ ∑' x, b * q x :=
      hp_sum.tsum_le_tsum (fun x => (hpt x).2) (hq_sum.mul_left b)
    rw [tsum_mul_left, hq1, hp1, mul_one] at hsum
    exact hsum
  have hinv_le_a : 1 / K ≤ a := by
    rw [div_le_iff₀ hK_pos]
    calc (1 : ℝ) ≤ b := h1_le_b
      _ ≤ K * a := hK
      _ = a * K := mul_comm K a
  have hb_le_K : b ≤ K := by
    calc b ≤ K * a := hK
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left ha_le1 hK_pos.le
      _ = K := mul_one K
  intro x
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv_le_a (hq_nn x)) (hpt x).1,
         le_trans (hpt x).2 (mul_le_mul_of_nonneg_right hb_le_K (hq_nn x))⟩

/-- Base-case constructor from GPV Klein (`(1 - δ)^k ≤ p(x)/(C q(x)) ≤ (1 + δ)^k`). -/
theorem DensityRatioBound.of_klein {α : Type*} {p q : α → ℝ} {C δ : ℝ} {k : Nat}
    (hC : 0 < C) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hpt : ∀ x, (1 - δ) ^ k * C * q x ≤ p x ∧ p x ≤ (1 + δ) ^ k * C * q x) :
    DensityRatioBound p q (((1 + δ) / (1 - δ)) ^ k) := by
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  refine ⟨(1 - δ) ^ k * C, (1 + δ) ^ k * C, by positivity, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h1m.le (by linarith) k) hC.le
  · rw [div_pow]
    have hne : (1 - δ) ^ k ≠ 0 := pow_ne_zero k h1m.ne'
    have heq : (1 + δ) ^ k / (1 - δ) ^ k * ((1 - δ) ^ k * C) = (1 + δ) ^ k * C := by
      field_simp [hne]
    linarith
  · intro x; simpa [mul_assoc] using hpt x

/-- Conditioning on a coset preserves `DensityRatioBound` with the **EXACT SAME `K`**! -/
theorem DensityRatioBound.cond_coset {α : Type*} {p q : α → ℝ} {K Zp Zq : ℝ}
    (h : DensityRatioBound p q K) (hZp : 0 < Zp) (hZq : 0 < Zq) :
    DensityRatioBound (fun x => p x / Zp) (fun x => q x / Zq) K := by
  obtain ⟨a, b, ha, hab, hK, hpt⟩ := h
  refine ⟨a * (Zq / Zp), b * (Zq / Zp), by positivity,
    mul_le_mul_of_nonneg_right hab (div_pos hZq hZp).le, ?_, ?_⟩
  · calc b * (Zq / Zp) ≤ (K * a) * (Zq / Zp) := mul_le_mul_of_nonneg_right hK (div_pos hZq hZp).le
      _ = K * (a * (Zq / Zp)) := by ring
  · intro x
    have h1 := div_le_div_of_nonneg_right (hpt x).1 hZp.le
    have h2 := div_le_div_of_nonneg_right (hpt x).2 hZp.le
    constructor
    · calc a * (Zq / Zp) * (q x / Zq) = a * q x / Zp := by field_simp [hZq.ne', hZp.ne']
        _ ≤ p x / Zp := h1
    · calc p x / Zp ≤ b * q x / Zp := h2
        _ = b * (Zq / Zp) * (q x / Zq) := by field_simp [hZq.ne', hZp.ne']

/-! ## Section 2: Exact Gaussian Parallelogram Identity -/

/-- Exact vector parallelogram identity: if `w₁ + w₂ = 2 • z`, then
`‖w₁‖² + ‖w₂‖² = 2 ‖z‖² + 2 ‖w₁ - z‖²`. -/
theorem vecSqNorm_parallelogram {d : Nat} (w1 w2 z : Fin d → ℝ) (hsum : w1 + w2 = (2 : ℝ) • z) :
    vecSqNorm w1 + vecSqNorm w2 = 2 * vecSqNorm z + 2 * vecSqNorm (w1 - z) := by
  unfold vecSqNorm
  have hR : 2 * ∑ i : Fin d, z i ^ 2 + 2 * ∑ i : Fin d, (w1 - z) i ^ 2 =
      ∑ i : Fin d, (2 * z i ^ 2 + 2 * (w1 - z) i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib, hR]
  apply Finset.sum_congr rfl
  intro i _
  have hi : w2 i = 2 * z i - w1 i := by
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  simp only [Pi.sub_apply, hi]
  ring

/-- **Exact Gaussian Parallelogram Identity:**
For `s > 0` and `w₁ + w₂ = 2 • z`, `ρ_{√2 s}(w₁) · ρ_{√2 s}(w₂) = ρ_s(z) · ρ_s(w₁ - z)`. -/
theorem gaussianRho_parallelogram {d : Nat} {s : ℝ} (hs : 0 < s)
    (w1 w2 z : Fin d → ℝ) (hsum : w1 + w2 = (2 : ℝ) • z) :
    gaussianRho (Real.sqrt 2 * s) w1 * gaussianRho (Real.sqrt 2 * s) w2 =
      gaussianRho s z * gaussianRho s (w1 - z) := by
  unfold gaussianRho
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsq : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  have hpar := vecSqNorm_parallelogram w1 w2 z hsum
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  field_simp [hs2]
  nlinarith [hpar]

/-! ## Section 3: `fixedCoset_K_step` (`4 ≤ m ≤ L_f`) & `twoStreamFifo_K_step` (`m = 2, 3`) -/

/-- **Fixed-Coset 1-Slot Combiner Distortion Step (`fixedCoset_K_step`, `4 ≤ m ≤ L_f`):**
For a fixed coset `C_c` closed under `w ↦ 2 z - w` for every `z ∈ M_{m-1}` (since `w₁, w₂ ∈ C_c`
and `2 z ∈ 2 M_{m-1}` implies `2 z - w₁ ∈ C_c`), if `p_c` has `DensityRatioBound` `≤ K_m` against
the ideal Gaussian `q_c(w) = ρ_{√2 s}(w) / Z_c` on `C_c`, and the shifted coset mass satisfies
`V_fc (1 - ε_fc) ≤ ∑'_{w ∈ C_c} ρ_s(w - z) ≤ V_fc (1 + ε_fc)` for all `z ∈ M_{m-1}`, then the
output distribution `p_out(z) = ∑'_{w ∈ C_c} p_c(w) p_c(2 z - w)` satisfies
`DensityRatioBound p_out q_prev (K_m^2 · (1 + ε_fc) / (1 - ε_fc))`! -/
theorem fixedCoset_K_step {d : Nat} {M_prev C_c : Type*}
    (embM : M_prev → (Fin d → ℝ)) (embC : C_c → (Fin d → ℝ))
    (pairPartner : M_prev → C_c → C_c)
    (hpair : ∀ z w, embC w + embC (pairPartner z w) = (2 : ℝ) • embM z)
    {s Z_c Z_prev V_fc ε_fc K_m : ℝ}
    {p_c : C_c → ℝ}
    (hs : 0 < s) (hZc : 0 < Z_c) (hZprev : 0 < Z_prev) (hV : 0 < V_fc)
    (hε0 : 0 ≤ ε_fc) (hε1 : ε_fc < 1)
    (hK_in : DensityRatioBound p_c (fun w => gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c) K_m)
    (hsmooth : ∀ z : M_prev,
      V_fc * (1 - ε_fc) ≤ (∑' w : C_c, gaussianRho s (embC w - embM z)) ∧
      (∑' w : C_c, gaussianRho s (embC w - embM z)) ≤ V_fc * (1 + ε_fc))
    (hsum_p : ∀ z : M_prev, Summable (fun w : C_c => p_c w * p_c (pairPartner z w)))
    (hsum_q : ∀ z : M_prev, Summable (fun w : C_c => gaussianRho s (embC w - embM z))) :
    DensityRatioBound
      (fun z : M_prev => ∑' w : C_c, p_c w * p_c (pairPartner z w))
      (fun z : M_prev => gaussianRho s (embM z) / Z_prev)
      (K_m ^ 2 * ((1 + ε_fc) / (1 - ε_fc))) := by
  obtain ⟨a, b, ha, hab, hK, hpt⟩ := hK_in
  have h1m : 0 < 1 - ε_fc := by linarith
  have h1p : 0 < 1 + ε_fc := by linarith
  let A_c : ℝ := (V_fc * Z_prev) / Z_c ^ 2
  have hAc_pos : 0 < A_c := by positivity
  refine ⟨a ^ 2 * A_c * (1 - ε_fc), b ^ 2 * A_c * (1 + ε_fc), by positivity, ?_, ?_, ?_⟩
  · have ha2b2 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have h1 : a ^ 2 * A_c * (1 - ε_fc) ≤ b ^ 2 * A_c * (1 - ε_fc) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2b2 hAc_pos.le) h1m.le
    have h2 : b ^ 2 * A_c * (1 - ε_fc) ≤ b ^ 2 * A_c * (1 + ε_fc) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_trans h1 h2
  · have hb2 : b ^ 2 ≤ K_m ^ 2 * a ^ 2 := by
      have := pow_le_pow_left₀ (le_trans ha.le hab) hK 2
      rwa [mul_pow] at this
    calc b ^ 2 * A_c * (1 + ε_fc)
        ≤ (K_m ^ 2 * a ^ 2) * A_c * (1 + ε_fc) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hAc_pos.le) h1p.le
      _ = (K_m ^ 2 * ((1 + ε_fc) / (1 - ε_fc))) * (a ^ 2 * A_c * (1 - ε_fc)) := by
          field_simp [h1m.ne']
  · intro z
    let q_c := fun w : C_c => gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c
    have hq_nn : ∀ w, 0 ≤ q_c w := fun w => div_nonneg (gaussianRho_pos _ _).le hZc.le
    have hp_nn : ∀ w, 0 ≤ p_c w := fun w => le_trans (mul_nonneg ha.le (hq_nn w)) (hpt w).1
    have hpar_term : ∀ w : C_c,
        q_c w * q_c (pairPartner z w) =
          (gaussianRho s (embM z) / Z_c ^ 2) * gaussianRho s (embC w - embM z) := by
      intro w
      dsimp only [q_c]
      have hpar := gaussianRho_parallelogram hs (embC w) (embC (pairPartner z w)) (embM z) (hpair z w)
      calc (gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c) *
            (gaussianRho (Real.sqrt 2 * s) (embC (pairPartner z w)) / Z_c)
          = (gaussianRho (Real.sqrt 2 * s) (embC w) *
              gaussianRho (Real.sqrt 2 * s) (embC (pairPartner z w))) / Z_c ^ 2 := by ring
        _ = (gaussianRho s (embM z) * gaussianRho s (embC w - embM z)) / Z_c ^ 2 := by rw [hpar]
        _ = _ := by ring
    have hsum_qq : Summable (fun w : C_c => q_c w * q_c (pairPartner z w)) := by
      simp_rw [hpar_term]; exact (hsum_q z).mul_left _
    have hideal : (∑' w : C_c, q_c w * q_c (pairPartner z w)) =
        (gaussianRho s (embM z) / Z_c ^ 2) * (∑' w : C_c, gaussianRho s (embC w - embM z)) := by
      simp_rw [hpar_term]; exact tsum_mul_left
    have hlo_p : a ^ 2 * (∑' w : C_c, q_c w * q_c (pairPartner z w)) ≤
        ∑' w : C_c, p_c w * p_c (pairPartner z w) := by
      rw [← tsum_mul_left]
      exact (hsum_qq.mul_left _).tsum_le_tsum (fun w => by
        have h1 := mul_le_mul (hpt w).1 (hpt (pairPartner z w)).1
          (mul_nonneg ha.le (hq_nn _)) (hp_nn w)
        linarith) (hsum_p z)
    have hhi_p : (∑' w : C_c, p_c w * p_c (pairPartner z w)) ≤
        b ^ 2 * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := by
      rw [← tsum_mul_left]
      exact (hsum_p z).tsum_le_tsum (fun w => by
        have hb_nn : 0 ≤ b := le_trans ha.le hab
        have h1 := mul_le_mul (hpt w).2 (hpt (pairPartner z w)).2
          (hp_nn _) (mul_nonneg hb_nn (hq_nn w))
        linarith) (hsum_qq.mul_left _)
    have hrho_nn : 0 ≤ gaussianRho s (embM z) := (gaussianRho_pos _ _).le
    have hfac_nn : 0 ≤ gaussianRho s (embM z) / Z_c ^ 2 := by positivity
    obtain ⟨hsm_lo, hsm_hi⟩ := hsmooth z
    constructor
    · calc a ^ 2 * A_c * (1 - ε_fc) * (gaussianRho s (embM z) / Z_prev)
          = a ^ 2 * ((gaussianRho s (embM z) / Z_c ^ 2) * (V_fc * (1 - ε_fc))) := by
            dsimp only [A_c]; field_simp [hZprev.ne', hZc.ne']
        _ ≤ a ^ 2 * ((gaussianRho s (embM z) / Z_c ^ 2) *
              (∑' w : C_c, gaussianRho s (embC w - embM z))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsm_lo hfac_nn) (sq_nonneg a)
        _ = a ^ 2 * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := by rw [hideal]
        _ ≤ ∑' w : C_c, p_c w * p_c (pairPartner z w) := hlo_p
    · calc ∑' w : C_c, p_c w * p_c (pairPartner z w)
          ≤ b ^ 2 * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := hhi_p
        _ = b ^ 2 * ((gaussianRho s (embM z) / Z_c ^ 2) *
              (∑' w : C_c, gaussianRho s (embC w - embM z))) := by rw [hideal]
        _ ≤ b ^ 2 * ((gaussianRho s (embM z) / Z_c ^ 2) * (V_fc * (1 + ε_fc))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsm_hi hfac_nn) (sq_nonneg b)
        _ = b ^ 2 * A_c * (1 + ε_fc) * (gaussianRho s (embM z) / Z_prev) := by
            dsimp only [A_c]; field_simp [hZprev.ne', hZc.ne']

/-- **Exact Averaged Coset-Pairing Identity (`averaged_coset_pairing_eq`):**
For ideal discrete Gaussian `q_m(c, u) = ρ_{√2 s}(emb(c, u)) / Z_m` across finitely many cosets
`c : ι`, the averaged coset-pairing probability satisfies:
`∑ c, (1 / q_m(C_c)) * ∑'_u q_m(c, u) * q_m(c, partner z u) = (ρ_s(embM z) / Z_m) * ∑ c, ρ_s(C_c - z) / ρ_{√2 s}(C_c)`. -/
theorem averaged_coset_pairing_eq {d : Nat} {ι M_prev U : Type*} [Fintype ι]
    (embM : M_prev → (Fin d → ℝ)) (embC : ι → U → (Fin d → ℝ))
    (pairPartner : ι → M_prev → U → U)
    (hpair : ∀ c z u, embC c u + embC c (pairPartner c z u) = (2 : ℝ) • embM z)
    {s Z_m : ℝ} (hs : 0 < s) (hZm : 0 < Z_m)
    (_hsum_num : ∀ c z, Summable (fun u : U => gaussianRho s (embC c u - embM z)))
    (z : M_prev) :
    (∑ c : ι,
      (1 / ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) *
        (∑' u : U,
          (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
          (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / Z_m))) =
    (gaussianRho s (embM z) / Z_m) *
      (∑ c : ι,
        (∑' u : U, gaussianRho s (embC c u - embM z)) /
        (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hpar_term : ∀ u : U,
      (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
      (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / Z_m) =
      (gaussianRho s (embM z) / Z_m ^ 2) * gaussianRho s (embC c u - embM z) := by
    intro u
    have hpar := gaussianRho_parallelogram hs (embC c u) (embC c (pairPartner c z u)) (embM z) (hpair c z u)
    calc _ = (gaussianRho (Real.sqrt 2 * s) (embC c u) *
              gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u))) / Z_m ^ 2 := by ring
      _ = (gaussianRho s (embM z) * gaussianRho s (embC c u - embM z)) / Z_m ^ 2 := by rw [hpar]
      _ = _ := by ring
  simp_rw [hpar_term, tsum_mul_left]
  set R_c := ∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)
  set N_c := ∑' u : U, gaussianRho s (embC c u - embM z)
  by_cases hRc : R_c = 0
  · simp [hRc]
  · field_simp [hZm.ne', hRc]

/-- **Two-Stream FIFO Distortion Step (`twoStreamFifo_K_step`, `m = 2, 3`):**
Under `DensityRatioBound p_m q_m K_m`, denominator smoothing `V_den (1 ± ε_den)` on each coset
`C_c` at width `√2 s`, and numerator smoothing `V_num (1 ± ε_num)` on the full lattice
`M_m = ⊔_c C_c` at width `s`, the Two-Stream FIFO output distribution
`p_FIFO(z) = ∑ c, (1 / p_m(C_c)) * ∑'_u p_m(c, u) p_m(c, partner c z u)` satisfies:
`DensityRatioBound p_FIFO q_prev (K_m^3 · ((1 + ε_num)/(1 - ε_num)) · ((1 + ε_den)/(1 - ε_den)))`! -/
theorem twoStreamFifo_K_step {d : Nat} {ι M_prev U : Type*} [Fintype ι]
    (embM : M_prev → (Fin d → ℝ)) (embC : ι → U → (Fin d → ℝ))
    (pairPartner : ι → M_prev → U → U)
    (hpair : ∀ c z u, embC c u + embC c (pairPartner c z u) = (2 : ℝ) • embM z)
    {s Z_m Z_prev V_den V_num ε_den ε_num K_m : ℝ}
    {p_m : ι → U → ℝ}
    (hs : 0 < s) (hZm : 0 < Z_m) (hZprev : 0 < Z_prev)
    (hVden : 0 < V_den) (hVnum : 0 < V_num)
    (hεd0 : 0 ≤ ε_den) (hεd1 : ε_den < 1)
    (hεn0 : 0 ≤ ε_num) (hεn1 : ε_num < 1)
    (hK_in : DensityRatioBound (fun x : ι × U => p_m x.1 x.2)
      (fun x : ι × U => gaussianRho (Real.sqrt 2 * s) (embC x.1 x.2) / Z_m) K_m)
    (hsum_p_cos : ∀ c : ι, Summable (fun u : U => p_m c u))
    (hsum_q_cos : ∀ c : ι, Summable (fun u : U => gaussianRho (Real.sqrt 2 * s) (embC c u)))
    (hsum_p_pair : ∀ c z, Summable (fun u : U => p_m c u * p_m c (pairPartner c z u)))
    (hsum_num : ∀ c z, Summable (fun u : U => gaussianRho s (embC c u - embM z)))
    (hsmooth_den : ∀ c : ι,
      V_den * (1 - ε_den) ≤ (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) ∧
      (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) ≤ V_den * (1 + ε_den))
    (hsmooth_num : ∀ z : M_prev,
      V_num * (1 - ε_num) ≤ (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) ∧
      (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) ≤ V_num * (1 + ε_num)) :
    DensityRatioBound
      (fun z : M_prev =>
        ∑ c : ι, (1 / (∑' u : U, p_m c u)) * (∑' u : U, p_m c u * p_m c (pairPartner c z u)))
      (fun z : M_prev => gaussianRho s (embM z) / Z_prev)
      (K_m ^ 3 * ((1 + ε_num) / (1 - ε_num)) * ((1 + ε_den) / (1 - ε_den))) := by
  obtain ⟨a, b, ha, hab, hK, hpt⟩ := hK_in
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have h1md : 0 < 1 - ε_den := by linarith
  have h1pd : 0 < 1 + ε_den := by linarith
  have h1mn : 0 < 1 - ε_num := by linarith
  have h1pn : 0 < 1 + ε_num := by linarith
  let B_const : ℝ := (V_num * Z_prev) / (V_den * Z_m)
  have hBc_pos : 0 < B_const := by positivity
  let a_out := (a ^ 2 / b) * B_const * ((1 - ε_num) / (1 + ε_den))
  let b_out := (b ^ 2 / a) * B_const * ((1 + ε_num) / (1 - ε_den))
  refine ⟨a_out, b_out, by positivity, ?_, ?_, ?_⟩
  · -- `a_out ≤ b_out`
    have h1 : a ^ 2 / b ≤ b ^ 2 / a := by
      rw [div_le_div_iff₀ hb_pos ha]
      have ha3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
      linarith [show a ^ 2 * a = a ^ 3 by ring, show b ^ 2 * b = b ^ 3 by ring]
    have h2 : (1 - ε_num) / (1 + ε_den) ≤ (1 + ε_num) / (1 - ε_den) := by
      rw [div_le_div_iff₀ h1pd h1md]; nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hBc_pos.le) h2 (by positivity) (by positivity)
  · -- `b_out ≤ K_m^3 * ((1+ε_n)/(1-ε_n)) * ((1+ε_d)/(1-ε_d)) * a_out`
    have hb3 : b ^ 3 ≤ K_m ^ 3 * a ^ 3 := by
      have := pow_le_pow_left₀ (le_trans ha.le hab) hK 3
      rwa [mul_pow] at this
    have hratio : b ^ 2 / a ≤ K_m ^ 3 * (a ^ 2 / b) := by
      have hmul : (b ^ 2 / a) * (a * b) ≤ (K_m ^ 3 * (a ^ 2 / b)) * (a * b) := by
        have hL : (b ^ 2 / a) * (a * b) = b ^ 3 := by field_simp [ha.ne']
        have hR : (K_m ^ 3 * (a ^ 2 / b)) * (a * b) = K_m ^ 3 * a ^ 3 := by field_simp [hb_pos.ne']
        linarith
      exact le_of_mul_le_mul_right hmul (mul_pos ha hb_pos)
    calc b_out
        = (b ^ 2 / a) * B_const * ((1 + ε_num) / (1 - ε_den)) := rfl
      _ ≤ (K_m ^ 3 * (a ^ 2 / b)) * B_const * ((1 + ε_num) / (1 - ε_den)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hBc_pos.le) (by positivity)
      _ = (K_m ^ 3 * ((1 + ε_num) / (1 - ε_num)) * ((1 + ε_den) / (1 - ε_den))) * a_out := by
          dsimp only [a_out]
          field_simp [h1mn.ne', h1md.ne', h1pd.ne']
  · intro z
    let q_m := fun c u => gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m
    have hq_nn : ∀ c u, 0 ≤ q_m c u := fun c u => div_nonneg (gaussianRho_pos _ _).le hZm.le
    have hp_nn : ∀ c u, 0 ≤ p_m c u := fun c u => le_trans (mul_nonneg ha.le (hq_nn c u)) (hpt (c, u)).1
    -- Step 1: Compare `p_FIFO(z)` with ideal `q_FIFO(z)` via `a^2/b` and `b^2/a`
    have hcos_bounds : ∀ c : ι,
        let Q_c := (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m
        let P_c := ∑' u : U, p_m c u
        0 < Q_c ∧ a * Q_c ≤ P_c ∧ P_c ≤ b * Q_c := by
      intro c
      have hRc_pos : 0 < ∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u) :=
        lt_of_lt_of_le (mul_pos hVden h1md) (hsmooth_den c).1
      have hQc_pos : 0 < (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m :=
        div_pos hRc_pos hZm
      have hsum_qm : Summable (fun u : U => q_m c u) := (hsum_q_cos c).div_const Z_m
      have hQc_eq : (∑' u : U, q_m c u) = (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m :=
        tsum_div_const
      refine ⟨hQc_pos, ?_, ?_⟩
      · rw [← hQc_eq, ← tsum_mul_left]
        exact (hsum_qm.mul_left a).tsum_le_tsum (fun u => (hpt (c, u)).1) (hsum_p_cos c)
      · rw [← hQc_eq, ← tsum_mul_left]
        exact (hsum_p_cos c).tsum_le_tsum (fun u => (hpt (c, u)).2) (hsum_qm.mul_left b)
    have hterm_cmp : ∀ c : ι,
        let Q_c := (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m
        let qpair := ∑' u : U, q_m c u * q_m c (pairPartner c z u)
        (a ^ 2 / b) * ((1 / Q_c) * qpair) ≤
          (1 / (∑' u : U, p_m c u)) * (∑' u : U, p_m c u * p_m c (pairPartner c z u)) ∧
        (1 / (∑' u : U, p_m c u)) * (∑' u : U, p_m c u * p_m c (pairPartner c z u)) ≤
          (b ^ 2 / a) * ((1 / Q_c) * qpair) := by
      intro c
      obtain ⟨hQc_pos, haQ, hPb⟩ := hcos_bounds c
      have hPc_pos : 0 < ∑' u : U, p_m c u := lt_of_lt_of_le (mul_pos ha hQc_pos) haQ
      have hsum_qq : Summable (fun u : U => q_m c u * q_m c (pairPartner c z u)) := by
        have hpar : ∀ u : U, q_m c u * q_m c (pairPartner c z u) =
            (gaussianRho s (embM z) / Z_m ^ 2) * gaussianRho s (embC c u - embM z) := by
          intro u; dsimp only [q_m]
          have hp := gaussianRho_parallelogram hs (embC c u) (embC c (pairPartner c z u)) (embM z) (hpair c z u)
          calc _ = (gaussianRho (Real.sqrt 2 * s) (embC c u) *
                    gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u))) / Z_m ^ 2 := by ring
            _ = (gaussianRho s (embM z) * gaussianRho s (embC c u - embM z)) / Z_m ^ 2 := by rw [hp]
            _ = _ := by ring
        simp_rw [hpar]; exact (hsum_num c z).mul_left _
      have hpair_lo : a ^ 2 * (∑' u : U, q_m c u * q_m c (pairPartner c z u)) ≤
          ∑' u : U, p_m c u * p_m c (pairPartner c z u) := by
        rw [← tsum_mul_left]
        exact (hsum_qq.mul_left _).tsum_le_tsum (fun u => by
          have h1 := mul_le_mul (hpt (c, u)).1 (hpt (c, pairPartner c z u)).1
            (mul_nonneg ha.le (hq_nn _ _)) (hp_nn _ _)
          linarith) (hsum_p_pair c z)
      have hpair_hi : (∑' u : U, p_m c u * p_m c (pairPartner c z u)) ≤
          b ^ 2 * (∑' u : U, q_m c u * q_m c (pairPartner c z u)) := by
        rw [← tsum_mul_left]
        exact (hsum_p_pair c z).tsum_le_tsum (fun u => by
          have h1 := mul_le_mul (hpt (c, u)).2 (hpt (c, pairPartner c z u)).2
            (hp_nn _ _) (mul_nonneg hb_pos.le (hq_nn _ _))
          linarith) (hsum_qq.mul_left _)
      have hqpair_nn : 0 ≤ ∑' u : U, q_m c u * q_m c (pairPartner c z u) :=
        tsum_nonneg fun u => mul_nonneg (hq_nn _ _) (hq_nn _ _)
      have hinv_lo : 1 / (b * ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) ≤
          1 / (∑' u : U, p_m c u) :=
        one_div_le_one_div_of_le hPc_pos hPb
      have hinv_hi : 1 / (∑' u : U, p_m c u) ≤
          1 / (a * ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) :=
        one_div_le_one_div_of_le (mul_pos ha hQc_pos) haQ
      constructor
      · have hmul := mul_le_mul hinv_lo hpair_lo (by positivity) (by positivity)
        calc (a ^ 2 / b) * ((1 / ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) *
              (∑' u : U, q_m c u * q_m c (pairPartner c z u)))
            = (1 / (b * ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m))) *
              (a ^ 2 * (∑' u : U, q_m c u * q_m c (pairPartner c z u))) := by ring
          _ ≤ _ := hmul
      · have hmul := mul_le_mul hinv_hi hpair_hi (tsum_nonneg fun u => mul_nonneg (hp_nn _ _) (hp_nn _ _)) (by positivity)
        calc _ ≤ (1 / (a * ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m))) *
              (b ^ 2 * (∑' u : U, q_m c u * q_m c (pairPartner c z u))) := hmul
          _ = (b ^ 2 / a) * ((1 / ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) *
              (∑' u : U, q_m c u * q_m c (pairPartner c z u))) := by ring
    -- Step 2: Sum over cosets `c : ι` and apply `averaged_coset_pairing_eq` + smoothing bounds!
    have hsum_lo : (a ^ 2 / b) *
        (∑ c : ι, (1 / ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) *
          (∑' u : U, q_m c u * q_m c (pairPartner c z u))) ≤
        ∑ c : ι, (1 / (∑' u : U, p_m c u)) * (∑' u : U, p_m c u * p_m c (pairPartner c z u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => (hterm_cmp c).1
    have hsum_hi :
        (∑ c : ι, (1 / (∑' u : U, p_m c u)) * (∑' u : U, p_m c u * p_m c (pairPartner c z u))) ≤
        (b ^ 2 / a) *
        (∑ c : ι, (1 / ((∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) / Z_m)) *
          (∑' u : U, q_m c u * q_m c (pairPartner c z u))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => (hterm_cmp c).2
    have havg := averaged_coset_pairing_eq embM embC pairPartner hpair hs hZm hsum_num z
    -- Bound `∑ c, N_c / R_c` using `hsmooth_den` and `hsmooth_num`
    have hratio_lo : (V_num * (1 - ε_num)) / (V_den * (1 + ε_den)) ≤
        ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
          (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) := by
      calc (V_num * (1 - ε_num)) / (V_den * (1 + ε_den))
          ≤ (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) / (V_den * (1 + ε_den)) :=
            div_le_div_of_nonneg_right (hsmooth_num z).1 (by positivity)
        _ = ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) / (V_den * (1 + ε_den)) := by
            rw [Finset.sum_div]
        _ ≤ ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
              (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) := by
            apply Finset.sum_le_sum; intro c _
            have hRc_pos : 0 < ∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u) :=
              lt_of_lt_of_le (mul_pos hVden h1md) (hsmooth_den c).1
            exact div_le_div_of_nonneg_left
              (tsum_nonneg fun u => (gaussianRho_pos _ _).le) hRc_pos (hsmooth_den c).2
    have hratio_hi :
        (∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
          (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u))) ≤
        (V_num * (1 + ε_num)) / (V_den * (1 - ε_den)) := by
      calc ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
              (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u))
          ≤ ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) / (V_den * (1 - ε_den)) := by
            apply Finset.sum_le_sum; intro c _
            exact div_le_div_of_nonneg_left
              (tsum_nonneg fun u => (gaussianRho_pos _ _).le) (mul_pos hVden h1md) (hsmooth_den c).1
        _ = (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) / (V_den * (1 - ε_den)) := by
            rw [Finset.sum_div]
        _ ≤ (V_num * (1 + ε_num)) / (V_den * (1 - ε_den)) :=
            div_le_div_of_nonneg_right (hsmooth_num z).2 (by positivity)
    have hrho_nn : 0 ≤ gaussianRho s (embM z) / Z_m := div_nonneg (gaussianRho_pos _ _).le hZm.le
    constructor
    · calc a_out * (gaussianRho s (embM z) / Z_prev)
          = (a ^ 2 / b) * ((gaussianRho s (embM z) / Z_m) *
              ((V_num * (1 - ε_num)) / (V_den * (1 + ε_den)))) := by
            dsimp only [a_out, B_const]
            field_simp [hZprev.ne', hZm.ne', hVden.ne', h1pd.ne', hb_pos.ne']
        _ ≤ (a ^ 2 / b) * ((gaussianRho s (embM z) / Z_m) *
              (∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
                (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_lo hrho_nn) (by positivity)
        _ = (a ^ 2 / b) * _ := by rw [← havg]
        _ ≤ _ := hsum_lo
    · calc _ ≤ (b ^ 2 / a) * _ := hsum_hi
        _ = (b ^ 2 / a) * ((gaussianRho s (embM z) / Z_m) *
              (∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) /
                (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)))) := by rw [havg]
        _ ≤ (b ^ 2 / a) * ((gaussianRho s (embM z) / Z_m) *
              ((V_num * (1 + ε_num)) / (V_den * (1 - ε_den)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_hi hrho_nn) (by positivity)
        _ = b_out * (gaussianRho s (embM z) / Z_prev) := by
            dsimp only [b_out, B_const]
            field_simp [hZprev.ne', hZm.ne', hVden.ne', h1md.ne', ha.ne']

/-! ## Section 4: Level-1 `L_{0,eff}` & Coset Probability Lower Bounds (`F_c`, FIFO `p_c`) -/

/-- Pure algebraic Level-1 `L_{0,eff}` lower bound (`dim65_spec_verify.py:882`):
from `DensityRatioBound p₁ q₁ K₁` (`∑' p₁ = ∑' q₁ = 1`), `a₁^2 / b₁ ≥ 1 / K₁^2`, giving
`L_{0,eff} = (1 / K₁^2) * (1 - ε_num1) / ((1 + ε_den1) * (1 + ε_M1s1))`. -/
theorem level1_a_sq_div_b_ge {a b K : ℝ} (ha : 0 < a) (_ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hK : b ≤ K * a) : 1 / K ^ 2 ≤ a ^ 2 / b := by
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hK_pos : 0 < K := by
    have : 0 < K * a := lt_of_lt_of_le hb hK
    exact pos_of_mul_pos_left this ha.le
  have h1 : 1 ≤ K * a := le_trans hb1 hK
  have h2 : b ≤ K * a := hK
  rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hb]
  calc (1 : ℝ) * b = b := one_mul b
    _ ≤ K * a := h2
    _ = (K * a) * 1 := (mul_one _).symm
    _ ≤ (K * a) * (K * a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = a ^ 2 * K ^ 2 := by ring

/-- **Coset Probability Lower Bound (feeds BOTH `Level1AS18` `F_c` AND `TwoStreamFifo` `p_c`!):**
If `p` satisfies `p(w) ≥ (1 / K) * q(w)` on `M_m` (`q(w) = ρ_s(w) / ρ_s(M_m)`), with
`ρ_s(C_c) ≥ (s^k / |det(2 M_{m-1})|) * (1 - ε_den)` and `ρ_s(M_m) ≤ (s^k / |det(M_m)|) * (1 + ε_Mm)`
and `[M_m : 2 M_{m-1}] = 2^{a_m}` (i.e. `|det(2 M_{m-1})| = 2^{a_m} |det(M_m)|`), then:
`p(C_c) ≥ ((1 - ε_den) / (K * (1 + ε_Mm))) / 2^{a_m}`! -/
theorem coset_prob_lower_bound {K ε_den ε_Mm s detM rho_Cc rho_Mm p_Cc : ℝ} {k a_m : Nat}
    (hK : 0 < K) (hεd : ε_den < 1) (hεm : 0 ≤ ε_Mm) (hs : 0 < s) (hdet : 0 < detM)
    (hrho_pos : 0 < rho_Mm)
    (hp_lb : (1 / K) * (rho_Cc / rho_Mm) ≤ p_Cc)
    (hCc_lb : (s ^ k / ((2 : ℝ) ^ a_m * detM)) * (1 - ε_den) ≤ rho_Cc)
    (hMm_ub : rho_Mm ≤ (s ^ k / detM) * (1 + ε_Mm)) :
    ((1 - ε_den) / (K * (1 + ε_Mm))) / (2 : ℝ) ^ a_m ≤ p_Cc := by
  have h1m : 0 < 1 - ε_den := by linarith
  have h1p : 0 < 1 + ε_Mm := by linarith
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a_m := by positivity
  have hsk : 0 < s ^ k := pow_pos hs k
  have hq_lb : ((1 - ε_den) / (1 + ε_Mm)) / (2 : ℝ) ^ a_m ≤ rho_Cc / rho_Mm := by
    have hnum_pos : 0 < (s ^ k / detM) * (1 + ε_Mm) := by positivity
    calc ((1 - ε_den) / (1 + ε_Mm)) / (2 : ℝ) ^ a_m
        = ((s ^ k / ((2 : ℝ) ^ a_m * detM)) * (1 - ε_den)) / ((s ^ k / detM) * (1 + ε_Mm)) := by
          field_simp [hsk.ne', hdet.ne', h2a.ne', h1p.ne']
      _ ≤ rho_Cc / ((s ^ k / detM) * (1 + ε_Mm)) :=
          div_le_div_of_nonneg_right hCc_lb hnum_pos.le
      _ ≤ rho_Cc / rho_Mm :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hCc_lb) hrho_pos hMm_ub
  calc ((1 - ε_den) / (K * (1 + ε_Mm))) / (2 : ℝ) ^ a_m
      = (1 / K) * (((1 - ε_den) / (1 + ε_Mm)) / (2 : ℝ) ^ a_m) := by
        field_simp [hK.ne', h1p.ne', h2a.ne']
    _ ≤ (1 / K) * (rho_Cc / rho_Mm) := mul_le_mul_of_nonneg_left hq_lb (by positivity)
    _ ≤ p_Cc := hp_lb

/-! ## Section 5: Certified `δ_K` Bound & Exact Rational `40 ≤ k ≤ 65` Distortion Table -/

/-- Rigorous real bound on `exp(-π · (23/10)^2)` via 5-term Taylor lower bound on `exp(16.619 / 32)`. -/
theorem exp_neg_pi_cK_sq_le :
    Real.exp (-Real.pi * (23 / 10 : ℝ) ^ 2) ≤ 614 / 10 ^ 10 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have harg : (16619 / 1000 : ℝ) ≤ Real.pi * (23 / 10 : ℝ) ^ 2 := by nlinarith
  set x : ℝ := 16619 / 32000
  have hx0 : 0 ≤ x := by positivity
  have htaylor : (1 : ℝ) + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx0 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial] at h
    norm_num at h
    linarith
  have hbase : (16805 / 10000 : ℝ) ≤ Real.exp x := by
    have hnum : (16805 / 10000 : ℝ) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      dsimp only [x]; norm_num
    exact le_trans hnum htaylor
  have hexp32 : (16805 / 10000 : ℝ) ^ 32 ≤ Real.exp (16619 / 1000 : ℝ) := by
    have h32 : ((32 : Nat) : ℝ) * x = 16619 / 1000 := by dsimp only [x]; norm_num
    rw [← h32, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hbase 32
  have hexp_ge : (10 ^ 10 / 614 : ℝ) ≤ Real.exp (Real.pi * (23 / 10 : ℝ) ^ 2) := by
    have hnum : (10 ^ 10 / 614 : ℝ) ≤ (16805 / 10000 : ℝ) ^ 32 := by norm_num
    exact le_trans (le_trans hnum hexp32) (Real.exp_le_exp.mpr harg)
  have hpos : 0 < Real.exp (Real.pi * (23 / 10 : ℝ) ^ 2) := Real.exp_pos _
  rw [show -Real.pi * (23 / 10 : ℝ) ^ 2 = -(Real.pi * (23 / 10 : ℝ) ^ 2) by ring, Real.exp_neg]
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have h614 : (0 : ℝ) < 614 / 10 ^ 10 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hexp_ge h614.le
  norm_num at hmul
  linarith

/-- **Certified Klein 1D Distortion Bound (`deltaK_le_rat`):**
`δ_K = 2 exp(-π (23/10)^2) / (1 - exp(-π (23/10)^2)) + 2^{-40} ≤ 124 / 10^9`. -/
theorem deltaK_le_rat :
    let e := Real.exp (-Real.pi * (23 / 10 : ℝ) ^ 2)
    2 * e / (1 - e) + (1 / 2 : ℝ) ^ 40 ≤ 124 / 10 ^ 9 := by
  intro e
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 614 / 10 ^ 10 := exp_neg_pi_cK_sq_le
  have h1me : (1 - 614 / 10 ^ 10 : ℝ) ≤ 1 - e := by linarith
  have h1me_pos : (0 : ℝ) < 1 - 614 / 10 ^ 10 := by norm_num
  have hfrac : 2 * e / (1 - e) ≤ 2 * (614 / 10 ^ 10 : ℝ) / (1 - 614 / 10 ^ 10) := by
    calc 2 * e / (1 - e)
        ≤ 2 * (614 / 10 ^ 10 : ℝ) / (1 - e) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * (614 / 10 ^ 10 : ℝ) / (1 - 614 / 10 ^ 10) :=
          div_le_div_of_nonneg_left (by norm_num) h1me_pos h1me
  have hnum : 2 * (614 / 10 ^ 10 : ℝ) / (1 - 614 / 10 ^ 10) + (1 / 2 : ℝ) ^ 40 ≤ 124 / 10 ^ 9 := by
    norm_num
  linarith

/-! ### Pure `Nat` Fixed-Point (`10^9`-Scaled) Distortion Table Evaluator (Kernel-Certified across `40 ≤ k ≤ 65`) -/

/-- Fixed-point scale `S = 10^9` (every `Nat` value `v` represents `v / 10^9`). -/
def FP_SCALE : Nat := 10 ^ 9

/-- Sound ceiling multiplication: `(a / S) * (b / S) ≤ mulUp a b / S`. -/
def mulUp (a b : Nat) : Nat := (a * b + FP_SCALE - 1) / FP_SCALE

/-- Sound ceiling division (for `b > 0`): `(a / S) / (b / S) ≤ divUp a b / S`. -/
def divUp (a b : Nat) : Nat := (a * FP_SCALE + b - 1) / b

/-- Sound floor division (for `b > 0`): `divDn a b / S ≤ (a / S) / (b / S)`. -/
def divDn (a b : Nat) : Nat := (a * FP_SCALE) / b

/-- Sound ceiling power (binary exponentiation, max depth 12 for exponents `< 4096`):
`(a / S)^n ≤ powUp a n / S`. -/
def powUpAux : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, exp =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then mulUp acc base else acc
      powUpAux fuel acc' (mulUp base base) (exp / 2)

def powUp (a n : Nat) : Nat := powUpAux 12 FP_SCALE a n

/-- Real soundness of `mulUp`: `(a / S) * (b / S) ≤ (mulUp a b) / S`. -/
theorem mulUp_sound (a b : Nat) :
    ((a : ℝ) / (FP_SCALE : ℝ)) * ((b : ℝ) / (FP_SCALE : ℝ)) ≤
      ((mulUp a b : ℝ) / (FP_SCALE : ℝ)) := by
  unfold mulUp
  have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hdiv : a * b ≤ ((a * b + FP_SCALE - 1) / FP_SCALE) * FP_SCALE := by
    have hrem := Nat.div_add_mod (a * b + FP_SCALE - 1) FP_SCALE
    have hlt := Nat.mod_lt (a * b + FP_SCALE - 1) (show 0 < FP_SCALE by unfold FP_SCALE; decide)
    have hpos : 0 < FP_SCALE := by unfold FP_SCALE; decide
    rw [mul_comm] at hrem
    omega
  have hdivR : (a : ℝ) * (b : ℝ) ≤ (((a * b + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) * (FP_SCALE : ℝ) := by
    exact_mod_cast hdiv
  calc ((a : ℝ) / (FP_SCALE : ℝ)) * ((b : ℝ) / (FP_SCALE : ℝ))
      = ((a : ℝ) * (b : ℝ)) / ((FP_SCALE : ℝ) * (FP_SCALE : ℝ)) := by ring
    _ ≤ ((((a * b + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) * (FP_SCALE : ℝ)) /
          ((FP_SCALE : ℝ) * (FP_SCALE : ℝ)) :=
        div_le_div_of_nonneg_right hdivR (by positivity)
    _ = (((a * b + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        field_simp [hS.ne']

/-- Real soundness of `divUp`: for `b > 0`, `a / b ≤ (divUp a b) / S`. -/
theorem divUp_sound {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divUp a b : ℝ) / (FP_SCALE : ℝ)) := by
  unfold divUp
  have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : a * FP_SCALE ≤ ((a * FP_SCALE + b - 1) / b) * b := by
    have hrem := Nat.div_add_mod (a * FP_SCALE + b - 1) b
    have hlt := Nat.mod_lt (a * FP_SCALE + b - 1) hb
    rw [mul_comm] at hrem
    omega
  have hdivR : (a : ℝ) * (FP_SCALE : ℝ) ≤ (((a * FP_SCALE + b - 1) / b : Nat) : ℝ) * (b : ℝ) := by
    exact_mod_cast hdiv
  rw [div_le_div_iff₀ hbR hS]; exact hdivR

/-- Real soundness of `divDn`: for `b > 0`, `(divDn a b) / S ≤ a / b`. -/
theorem divDn_sound {a b : Nat} (hb : 0 < b) :
    ((divDn a b : ℝ) / (FP_SCALE : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
  unfold divDn
  have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : ((a * FP_SCALE) / b) * b ≤ a * FP_SCALE := by
    have hrem := Nat.div_add_mod (a * FP_SCALE) b
    rw [mul_comm] at hrem
    omega
  have hdivR : (((a * FP_SCALE) / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) * (FP_SCALE : ℝ) := by
    exact_mod_cast hdiv
  rw [div_le_div_iff₀ hS hbR]; exact hdivR

/-- Real soundness of binary-exponentiation `powUpAux`: for every `exp < 2 ^ fuel`,
`(acc / S) * (base / S)^exp ≤ (powUpAux fuel acc base exp) / S`. -/
theorem powUpAux_sound : ∀ (fuel acc base exp : Nat), exp < 2 ^ fuel →
    ((acc : ℝ) / (FP_SCALE : ℝ)) * (((base : ℝ) / (FP_SCALE : ℝ)) ^ exp) ≤
      ((powUpAux fuel acc base exp : ℝ) / (FP_SCALE : ℝ))
  | 0, acc, base, exp, hlt => by
    have hexp : exp = 0 := by omega
    subst hexp
    simp [powUpAux]
  | fuel + 1, acc, base, exp, hlt => by
    unfold powUpAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hbne : (exp == 0) = false := beq_false_of_ne h0
      simp only [hbne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hlt; omega
      have hS_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
      have hsq : ((base : ℝ) / (FP_SCALE : ℝ)) ^ 2 ≤ ((mulUp base base : ℝ) / (FP_SCALE : ℝ)) := by
        rw [sq]; exact mulUp_sound base base
      have hsq_pow : (((base : ℝ) / (FP_SCALE : ℝ)) ^ 2) ^ (exp / 2) ≤
          ((mulUp base base : ℝ) / (FP_SCALE : ℝ)) ^ (exp / 2) :=
        pow_le_pow_left₀ (by positivity) hsq (exp / 2)
      have hacc_le :
          ((acc : ℝ) / (FP_SCALE : ℝ)) *
            (if exp % 2 == 1 then (base : ℝ) / (FP_SCALE : ℝ) else 1) ≤
          ((if exp % 2 == 1 then mulUp acc base else acc : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          exact mulUp_sound acc base
        · have hbf : (exp % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_one, le_rfl]
      have hsplit : ((acc : ℝ) / (FP_SCALE : ℝ)) * (((base : ℝ) / (FP_SCALE : ℝ)) ^ exp) =
          (((acc : ℝ) / (FP_SCALE : ℝ)) *
            (if exp % 2 == 1 then (base : ℝ) / (FP_SCALE : ℝ) else 1)) *
          (((base : ℝ) / (FP_SCALE : ℝ)) ^ 2) ^ (exp / 2) := by
        have hdecomp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
        rcases Nat.mod_two_eq_zero_or_one exp with hev | hodd
        · have hbf : (exp % 2 == 1) = false := beq_false_of_ne (by omega)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_one]
          conv_lhs => rw [hdecomp, hev, Nat.add_zero, pow_mul]
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          conv_lhs => rw [hdecomp, hodd, pow_add, pow_one, pow_mul]
          ring
      calc ((acc : ℝ) / (FP_SCALE : ℝ)) * (((base : ℝ) / (FP_SCALE : ℝ)) ^ exp)
          = (((acc : ℝ) / (FP_SCALE : ℝ)) *
              (if exp % 2 == 1 then (base : ℝ) / (FP_SCALE : ℝ) else 1)) *
            (((base : ℝ) / (FP_SCALE : ℝ)) ^ 2) ^ (exp / 2) := hsplit
        _ ≤ (((if exp % 2 == 1 then mulUp acc base else acc : Nat) : ℝ) / (FP_SCALE : ℝ)) *
            (((mulUp base base : ℝ) / (FP_SCALE : ℝ)) ^ (exp / 2)) :=
            mul_le_mul hacc_le hsq_pow (by positivity) (by positivity)
        _ ≤ ((powUpAux fuel (if exp % 2 == 1 then mulUp acc base else acc) (mulUp base base)
              (exp / 2) : ℝ) / (FP_SCALE : ℝ)) :=
            powUpAux_sound fuel _ (mulUp base base) (exp / 2) hhalf

/-- Real soundness of `powUp`: for all `n < 4096` (`2 ^ 12`),
`(a / S)^n ≤ (powUp a n) / S`. -/
theorem powUp_sound {a n : Nat} (hn : n < 4096) :
    ((a : ℝ) / (FP_SCALE : ℝ)) ^ n ≤ ((powUp a n : ℝ) / (FP_SCALE : ℝ)) := by
  unfold powUp
  have hS : (FP_SCALE : ℝ) ≠ 0 := by unfold FP_SCALE; norm_num
  have h := powUpAux_sound 12 FP_SCALE a n (by omega)
  rwa [div_self hS, one_mul] at h

/-- Sound `Nat` upper bound for `eps_M_single_markov` (in units of `10^{-9}`), direct branch. -/
def epsNatDirect (cycLens rRands : List Nat) (CLists : List (List Nat))
    (d m r2 : Nat) : Nat :=
  let e0 : Nat := 70000000
  let deltaM : Nat := 500000
  let invSqrt2Up : Nat := 707106782
  let infVal : Nat := 10 ^ 18
  if m == 0 then
    powUp e0 r2
  else
    let rec findCycle : List Nat → List Nat → List (List Nat) → Nat → Nat → Nat
      | clen :: clens, rr :: rrs, cl :: cls, off, ci =>
        if m ≤ off + clen then
          let j := m - off
          let base2 := 4 ^ ci
          let end2 := 4 ^ (ci + 1)
          let detB : Nat :=
            if end2 ≤ r2 && r2 % end2 == 0 then powUp e0 (r2 / end2) else infVal
          if j ≤ rr && base2 ≤ r2 then
            let rc2 := r2 / base2
            let baseVal := powUp e0 rc2
            let Cm := cl.getD (j - 1) 0
            let eVal : Nat :=
              if rc2 ≤ 4 then
                if rc2 == 1 then
                  ((2 ^ Cm) * (FP_SCALE + e0) * FP_SCALE + deltaM - 1) / deltaM
                else if rc2 == 2 then
                  let num := (2 ^ Cm) * (FP_SCALE + e0) * (if d % 2 == 0 then FP_SCALE else invSqrt2Up)
                  let den := (2 ^ (d / 2)) * deltaM
                  (num + den - 1) / den
                else if rc2 == 4 then
                  let num := (2 ^ Cm) * (FP_SCALE + e0) * FP_SCALE
                  let den := (2 ^ d) * deltaM
                  (num + den - 1) / den
                else infVal
              else
                let num := (2 ^ Cm) * (FP_SCALE + powUp e0 (rc2 / 4)) * FP_SCALE
                let den := (2 ^ d) * deltaM
                (num + den - 1) / den
            min detB (baseVal + eVal)
          else detB
        else findCycle clens rrs cls (off + clen) (ci + 1)
      | _, _, _, _, _ => infVal
    findCycle cycLens rRands CLists 0 0

/-- Sound `Nat` upper bound for `eps_M_single_markov` (in units of `10^{-9}`),
including `B7` deterministic `r ↦ √2 r` reuse from the primary scale `primR2`. -/
def epsNat (cycLens rRands : List Nat) (CLists : List (List Nat))
    (primR2 : List (Nat × Nat)) (d m r2 : Nat) : Nat :=
  let e0 : Nat := 70000000
  let infVal : Nat := 10 ^ 18
  if m == 0 then
    powUp e0 r2
  else
    let rec findCycle : List Nat → List Nat → List (List Nat) → Nat → Nat → Nat
      | clen :: clens, rr :: rrs, _cl :: cls, off, ci =>
        if m ≤ off + clen then
          let j := m - off
          let base2 := 4 ^ ci
          let end2 := 4 ^ (ci + 1)
          let detB : Nat :=
            if end2 ≤ r2 && r2 % end2 == 0 then powUp e0 (r2 / end2) else infVal
          if j ≤ rr && base2 ≤ r2 then
            match primR2.find? (fun p => p.1 == m) with
            | some (_, rp2) =>
              if rp2 < r2 && r2 % rp2 == 0 then
                let ep := epsNatDirect cycLens rRands CLists d m rp2
                let monoB : Nat := if ep < FP_SCALE then powUp ep (r2 / rp2) else infVal
                min detB monoB
              else epsNatDirect cycLens rRands CLists d m r2
            | none => epsNatDirect cycLens rRands CLists d m r2
          else detB
        else findCycle clens rrs cls (off + clen) (ci + 1)
      | _, _, _, _, _ => infVal
    findCycle cycLens rRands CLists 0 0

/-- Build cumulative codimension lists `C_lists` per cycle from `a_list`. -/
def buildCLists (k : Nat) (cycLens aList : List Nat) : List (List Nat) :=
  let cList := aList.map (fun a => k - a)
  let rec go : List Nat → List Nat → List (List Nat)
    | [], _ => []
    | clen :: rest, cs =>
      let seg := cs.take clen
      let rec scan (acc : Nat) : List Nat → List Nat
        | [] => []
        | x :: xs => (acc + x) :: scan (acc + x) xs
      scan 0 seg :: go rest (cs.drop clen)
  go cycLens cList

/-- Result of certified `10^9`-scaled fixed-point distortion propagation for one tower configuration.
Every `*_e9` field represents `value * 10^9` (upper bound for `K1`, `eden1`, `em1s1`;
lower bound for `L0Eff`, `fifoLbM2`, `fifoLbM3`). -/
structure TowerCertSummary where
  ok : Bool
  K1_e9 : Nat
  L0Eff_e9 : Nat
  eden1_e9 : Nat
  em1s1_e9 : Nat
  fifoLbM2_e9 : Nat
  fifoLbM3_e9 : Nat
  deriving DecidableEq

/-- Top-level recursive distortion propagation loop from level `m = L_f` down to `m = 1`
(extracted from `evalTowerNat` for clean inductive real-soundness proofs). -/
def evalTowerLoop (eps : Nat → Nat → Nat) :
    Nat → Bool → Nat → Nat → Nat → (Bool × Nat × Nat × Nat)
  | 0, ok, Kcur, lb2, lb3 => (ok, Kcur, lb2, lb3)
  | 1, ok, Kcur, lb2, lb3 => (ok, Kcur, lb2, lb3)
  | m' + 2, ok, Kcur, lb2, lb3 =>
    let m := m' + 2
    let sm2 := 2 ^ (m + 1)
    let sp2 := 2 ^ m
    if 4 ≤ m then
      let efc := eps (m' + 1) (sp2 / 4)
      let ok' := ok && decide (efc < 450000000)
      let Knext := divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efc)) (FP_SCALE - efc)
      evalTowerLoop eps (m' + 1) ok' Knext lb2 lb3
    else
      let eden := eps (m' + 1) (sm2 / 4)
      let enum := eps m sp2
      let eMm := eps m sm2
      let lb := divDn (FP_SCALE - eden) (mulUp Kcur (FP_SCALE + eMm))
      let lb2' := if m == 2 then lb else lb2
      let lb3' := if m == 3 then lb else lb3
      let ok' := ok && decide (eden < 450000000) && decide (enum < 450000000)
      let K3 := mulUp (mulUp Kcur Kcur) Kcur
      let f1 := divUp (FP_SCALE + enum) (FP_SCALE - enum)
      let f2 := divUp (FP_SCALE + eden) (FP_SCALE - eden)
      let Knext := mulUp (mulUp K3 f1) f2
      evalTowerLoop eps (m' + 1) ok' Knext lb2' lb3'

/-- Propagate certified `10^9`-scaled upper bounds on `K_m` from `m = L_f` down to `m = 1`
plus `L_{0,eff}` and FIFO coset probability lower-bound coefficients (`m = 2, 3`). -/
def evalTowerNat (k : Nat) (cycLens rRands aList : List Nat) : TowerCertSummary :=
  let Lf := cycLens.sum
  let CLists := buildCLists k cycLens aList
  let c1 := cycLens.getD 0 0
  let c2 := cycLens.getD 1 0
  let primR2 : List (Nat × Nat) :=
    [(1, 2), (2, 4), (3, 4)] ++
    (if 4 ≤ rRands.getD 0 0 then [(4, 8)] else []) ++
    (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ c1)] else []) ++
    (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2))] else [])
  let eps := epsNat cycLens rRands CLists primR2 k
  let K0 : Nat := powUp (divUp (FP_SCALE + 124) (FP_SCALE - 124)) k
  let (ok, K1, lb2, lb3) := evalTowerLoop eps Lf true K0 0 0
  let eden1 := eps 0 1
  let enum1 := eps 1 2
  let em1s1 := eps 1 4
  let okAll := ok && decide (eden1 < 600000000) && decide (enum1 < 600000000)
  let L0 := divDn (FP_SCALE - enum1) (mulUp (mulUp K1 K1) (mulUp (FP_SCALE + eden1) (FP_SCALE + em1s1)))
  ⟨okAll, K1, L0, eden1, em1s1, lb2, lb3⟩

def evalLightTowerNat (k : Nat) : TowerCertSummary :=
  evalTowerNat k FlagHom.lightCycleLens FlagHom.lightRRands (FlagHom.buildLightAList k)

def evalHeavyTowerNat (k : Nat) : TowerCertSummary :=
  evalTowerNat k FlagHom.heavyCycleLens FlagHom.heavyRRands (FlagHom.buildHeavyAList k)

set_option maxRecDepth 32768 in
/-- **Certified Light Tower Distortion Table (`40 ≤ k ≤ 65`):**
Every dimension `40 ≤ k ≤ 65` passes all smoothing gates (`ε < 0.45`), satisfies `K_1 ≤ 1.44`,
`L_{0,eff} ≥ 0.42`, and FIFO coset probability lower bound `p_m(C_c) ≥ (17/20) · 2^{-a_m}`
at BOTH `m = 2` and `m = 3` (feeding `TwoStreamFifo.twoStreamFifo_warmup_and_ruin` directly!). -/
theorem light_tower_table_certified (k : Nat) (hk1 : 40 ≤ k) (hk2 : k ≤ 65) :
    let r := evalLightTowerNat k
    r.ok = true ∧
    r.K1_e9 ≤ 1440000000 ∧
    420000000 ≤ r.L0Eff_e9 ∧
    850000000 ≤ r.fifoLbM2_e9 ∧
    850000000 ≤ r.fifoLbM3_e9 := by
  have hk : k ∈ List.range' 40 26 := List.mem_range'_1.mpr ⟨hk1, by omega⟩
  revert k hk
  decide

set_option maxRecDepth 32768 in
/-- Tight `k = 65` Light distortion certificate (`K_1 ≤ 1.32`, `L_{0,eff} ≥ 0.535`). -/
theorem light_tower_k65_certified :
    let r := evalLightTowerNat 65
    r.ok = true ∧ r.K1_e9 ≤ 1320000000 ∧ 535000000 ≤ r.L0Eff_e9 := by
  decide

set_option maxRecDepth 32768 in
/-- **Certified Heavy Tower Distortion Table (`40 ≤ k ≤ 65`):**
Every dimension `40 ≤ k ≤ 65` passes all smoothing gates (`ε < 0.45`), satisfies `K_1 ≤ 3.66`,
`L_{0,eff} ≥ 0.058`, and FIFO coset probability lower bound `p_m(C_c) ≥ (61/100) · 2^{-a_m}`
at BOTH `m = 2` and `m = 3` (feeding `TwoStreamFifo.twoStreamFifo_warmup_and_ruin_heavy`!). -/
theorem heavy_tower_table_certified (k : Nat) (hk1 : 40 ≤ k) (hk2 : k ≤ 65) :
    let r := evalHeavyTowerNat k
    r.ok = true ∧
    r.K1_e9 ≤ 3660000000 ∧
    58000000 ≤ r.L0Eff_e9 ∧
    610000000 ≤ r.fifoLbM2_e9 ∧
    610000000 ≤ r.fifoLbM3_e9 := by
  have hk : k ∈ List.range' 40 26 := List.mem_range'_1.mpr ⟨hk1, by omega⟩
  revert k hk
  decide

set_option maxRecDepth 32768 in
/-- Tight `k = 65` Heavy distortion certificate (`K_1 ≤ 3.10`, `L_{0,eff} ≥ 0.097`). -/
theorem heavy_tower_k65_certified :
    let r := evalHeavyTowerNat 65
    r.ok = true ∧ r.K1_e9 ≤ 3100000000 ∧ 97000000 ≤ r.L0Eff_e9 := by
  decide

/-- Rational-to-real monotonicity for the `fixedCoset` and `twoStreamFifo` step formulas
(lifts `evalTowerRat` rational certificates directly to real `DensityRatioBound` constants). -/
theorem fixedCoset_step_mono {K1 K2 e1 e2 : ℝ}
    (hK0 : 0 ≤ K1) (hK : K1 ≤ K2) (he0 : 0 ≤ e1) (he : e1 ≤ e2) (he2 : e2 < 1) :
    K1 ^ 2 * ((1 + e1) / (1 - e1)) ≤ K2 ^ 2 * ((1 + e2) / (1 - e2)) := by
  have h1m2 : 0 < 1 - e2 := by linarith
  have h1m1 : 0 < 1 - e1 := by linarith
  have hfrac : (1 + e1) / (1 - e1) ≤ (1 + e2) / (1 - e2) := by
    rw [div_le_div_iff₀ h1m1 h1m2]; nlinarith
  have hsq : K1 ^ 2 ≤ K2 ^ 2 := by nlinarith
  exact mul_le_mul hsq hfrac (by positivity) (by positivity)

theorem twoStreamFifo_step_mono {K1 K2 en1 en2 ed1 ed2 : ℝ}
    (hK0 : 0 ≤ K1) (hK : K1 ≤ K2)
    (hen0 : 0 ≤ en1) (hen : en1 ≤ en2) (hen2 : en2 < 1)
    (hed0 : 0 ≤ ed1) (hed : ed1 ≤ ed2) (hed2 : ed2 < 1) :
    K1 ^ 3 * ((1 + en1) / (1 - en1)) * ((1 + ed1) / (1 - ed1)) ≤
      K2 ^ 3 * ((1 + en2) / (1 - en2)) * ((1 + ed2) / (1 - ed2)) := by
  have hK2_nn : 0 ≤ K2 := le_trans hK0 hK
  have h1mn1 : 0 < 1 - en1 := by linarith
  have h1mn2 : 0 < 1 - en2 := by linarith
  have h1md1 : 0 < 1 - ed1 := by linarith
  have h1md2 : 0 < 1 - ed2 := by linarith
  have hfn : (1 + en1) / (1 - en1) ≤ (1 + en2) / (1 - en2) := by
    rw [div_le_div_iff₀ h1mn1 h1mn2]; nlinarith
  have hfd : (1 + ed1) / (1 - ed1) ≤ (1 + ed2) / (1 - ed2) := by
    rw [div_le_div_iff₀ h1md1 h1md2]; nlinarith
  have hK3 : K1 ^ 3 ≤ K2 ^ 3 := pow_le_pow_left₀ hK0 hK 3
  have hfn1_nn : 0 ≤ (1 + en1) / (1 - en1) := div_nonneg (by linarith) h1mn1.le
  have hfd1_nn : 0 ≤ (1 + ed1) / (1 - ed1) := div_nonneg (by linarith) h1md1.le
  have hfn2_nn : 0 ≤ (1 + en2) / (1 - en2) := div_nonneg (by linarith) h1mn2.le
  have h1 := mul_le_mul hK3 hfn hfn1_nn (pow_nonneg hK2_nn 3)
  exact mul_le_mul h1 hfd hfd1_nn (mul_nonneg (pow_nonneg hK2_nn 3) hfn2_nn)

/-! ### Real-Soundness Bridges from `10^9`-Scaled `Nat` Certificates to Real `K_m`, `L_{0,eff}`, `p_m(C_c)` -/

/-- One fixed-coset (`4 ≤ m ≤ L_f`) `Nat` step in `evalTowerNat` is a sound real upper bound. -/
theorem fixedCoset_natStep_sound {K efc : ℝ} {Kcur efcN : Nat}
    (hK0 : 0 ≤ K) (hK : K ≤ (Kcur : ℝ) / (FP_SCALE : ℝ))
    (he0 : 0 ≤ efc) (he : efc ≤ (efcN : ℝ) / (FP_SCALE : ℝ)) (helt : efcN < FP_SCALE) :
    K ^ 2 * ((1 + efc) / (1 - efc)) ≤
      ((divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN)) (FP_SCALE - efcN) : ℝ) /
        (FP_SCALE : ℝ)) := by
  have hS_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hsub_pos : 0 < FP_SCALE - efcN := by omega
  have hltR : (efcN : ℝ) / (FP_SCALE : ℝ) < 1 := by
    rw [div_lt_one hS_pos]; exact_mod_cast helt
  have hmono := fixedCoset_step_mono hK0 hK he0 he hltR
  have hK2 : ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 ≤ ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) := by
    rw [sq]; exact mulUp_sound Kcur Kcur
  have h1pe : 1 + (efcN : ℝ) / (FP_SCALE : ℝ) = ((FP_SCALE + efcN : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    push_cast; field_simp [hS_pos.ne']
  have h1me : 1 - (efcN : ℝ) / (FP_SCALE : ℝ) = ((FP_SCALE - efcN : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    rw [Nat.cast_sub helt.le]; field_simp [hS_pos.ne']
  have hnum : ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 * (1 + (efcN : ℝ) / (FP_SCALE : ℝ)) ≤
      ((mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN) : ℝ) / (FP_SCALE : ℝ)) := by
    rw [h1pe]
    exact le_trans
      (mul_le_mul_of_nonneg_right hK2 (by positivity))
      (mulUp_sound (mulUp Kcur Kcur) (FP_SCALE + efcN))
  have hdiv_eq :
      (((mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN) : ℝ) / (FP_SCALE : ℝ)) /
        (((FP_SCALE - efcN : Nat) : ℝ) / (FP_SCALE : ℝ))) =
      ((mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN) : ℝ) / ((FP_SCALE - efcN : Nat) : ℝ)) := by
    field_simp [hS_pos.ne']
  calc K ^ 2 * ((1 + efc) / (1 - efc))
      ≤ ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 * ((1 + (efcN : ℝ) / (FP_SCALE : ℝ)) /
          (1 - (efcN : ℝ) / (FP_SCALE : ℝ))) := hmono
    _ = (((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 * (1 + (efcN : ℝ) / (FP_SCALE : ℝ))) /
          (((FP_SCALE - efcN : Nat) : ℝ) / (FP_SCALE : ℝ)) := by rw [h1me]; ring
    _ ≤ ((mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN) : ℝ) / (FP_SCALE : ℝ)) /
          (((FP_SCALE - efcN : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ = (mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN) : ℝ) / ((FP_SCALE - efcN : Nat) : ℝ) := hdiv_eq
    _ ≤ ((divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efcN)) (FP_SCALE - efcN) : ℝ) /
          (FP_SCALE : ℝ)) := divUp_sound hsub_pos

/-- One Two-Stream FIFO (`m ∈ {2, 3}`) `Nat` step in `evalTowerNat` is a sound real upper bound. -/
theorem twoStreamFifo_natStep_sound {K en ed : ℝ} {Kcur enN edN : Nat}
    (hK0 : 0 ≤ K) (hK : K ≤ (Kcur : ℝ) / (FP_SCALE : ℝ))
    (hen0 : 0 ≤ en) (hen : en ≤ (enN : ℝ) / (FP_SCALE : ℝ)) (henlt : enN < FP_SCALE)
    (hed0 : 0 ≤ ed) (hed : ed ≤ (edN : ℝ) / (FP_SCALE : ℝ)) (hedlt : edN < FP_SCALE) :
    K ^ 3 * ((1 + en) / (1 - en)) * ((1 + ed) / (1 - ed)) ≤
      ((mulUp (mulUp (mulUp (mulUp Kcur Kcur) Kcur)
          (divUp (FP_SCALE + enN) (FP_SCALE - enN)))
        (divUp (FP_SCALE + edN) (FP_SCALE - edN)) : ℝ) / (FP_SCALE : ℝ)) := by
  have hS_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have henltR : (enN : ℝ) / (FP_SCALE : ℝ) < 1 := by
    rw [div_lt_one hS_pos]; exact_mod_cast henlt
  have hedltR : (edN : ℝ) / (FP_SCALE : ℝ) < 1 := by
    rw [div_lt_one hS_pos]; exact_mod_cast hedlt
  have hmono := twoStreamFifo_step_mono hK0 hK hen0 hen henltR hed0 hed hedltR
  have hK3 : ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 3 ≤
      ((mulUp (mulUp Kcur Kcur) Kcur : ℝ) / (FP_SCALE : ℝ)) := by
    have h2 : ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 ≤ ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) := by
      rw [sq]; exact mulUp_sound Kcur Kcur
    calc ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 3
        = ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 * ((Kcur : ℝ) / (FP_SCALE : ℝ)) := by ring
      _ ≤ ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) * ((Kcur : ℝ) / (FP_SCALE : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ ((mulUp (mulUp Kcur Kcur) Kcur : ℝ) / (FP_SCALE : ℝ)) := mulUp_sound _ _
  have hfrac : ∀ (eN : Nat) (hlt : eN < FP_SCALE),
      (1 + (eN : ℝ) / (FP_SCALE : ℝ)) / (1 - (eN : ℝ) / (FP_SCALE : ℝ)) ≤
      ((divUp (FP_SCALE + eN) (FP_SCALE - eN) : ℝ) / (FP_SCALE : ℝ)) := by
    intro eN hlt
    have hsub : 0 < FP_SCALE - eN := by omega
    have heq : (1 + (eN : ℝ) / (FP_SCALE : ℝ)) / (1 - (eN : ℝ) / (FP_SCALE : ℝ)) =
        ((FP_SCALE + eN : Nat) : ℝ) / ((FP_SCALE - eN : Nat) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hlt.le]; field_simp [hS_pos.ne']
    rw [heq]; exact divUp_sound hsub
  have hf1 := hfrac enN henlt
  have hf2 := hfrac edN hedlt
  have h12 : ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 3 *
      ((1 + (enN : ℝ) / (FP_SCALE : ℝ)) / (1 - (enN : ℝ) / (FP_SCALE : ℝ))) ≤
      ((mulUp (mulUp (mulUp Kcur Kcur) Kcur) (divUp (FP_SCALE + enN) (FP_SCALE - enN)) : ℝ) /
        (FP_SCALE : ℝ)) := by
    have hnn : 0 ≤ (1 + (enN : ℝ) / (FP_SCALE : ℝ)) / (1 - (enN : ℝ) / (FP_SCALE : ℝ)) :=
      div_nonneg (by positivity) (by linarith)
    exact le_trans (mul_le_mul hK3 hf1 hnn (by positivity)) (mulUp_sound _ _)
  have hnn2 : 0 ≤ (1 + (edN : ℝ) / (FP_SCALE : ℝ)) / (1 - (edN : ℝ) / (FP_SCALE : ℝ)) :=
    div_nonneg (by positivity) (by linarith)
  exact le_trans hmono (le_trans (mul_le_mul h12 hf2 hnn2 (by positivity)) (mulUp_sound _ _))

/-- Soundness of the FIFO coset-probability lower-bound coefficient `lb` in `evalTowerNat`:
`(divDn (S - edN) (mulUp Kcur (S + eMN))) / S ≤ (1 - ed) / (K * (1 + eM))`. -/
theorem fifoLb_nat_sound {K ed eM : ℝ} {Kcur edN eMN : Nat}
    (hKpos : 0 < K) (hK : K ≤ (Kcur : ℝ) / (FP_SCALE : ℝ))
    (hed : ed ≤ (edN : ℝ) / (FP_SCALE : ℝ)) (hedlt : edN < FP_SCALE)
    (heM0 : 0 ≤ eM) (heM : eM ≤ (eMN : ℝ) / (FP_SCALE : ℝ)) :
    ((divDn (FP_SCALE - edN) (mulUp Kcur (FP_SCALE + eMN)) : ℝ) / (FP_SCALE : ℝ)) ≤
      (1 - ed) / (K * (1 + eM)) := by
  have hS_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hKcur_pos : 0 < Kcur := by
    by_contra h0
    have hK0 : Kcur = 0 := by omega
    rw [hK0, Nat.cast_zero, zero_div] at hK
    linarith
  have hmul_pos : 0 < mulUp Kcur (FP_SCALE + eMN) := by
    unfold mulUp
    have hS1 : 1 ≤ FP_SCALE := by unfold FP_SCALE; decide
    have hprod : FP_SCALE ≤ Kcur * (FP_SCALE + eMN) := by
      calc FP_SCALE = 1 * FP_SCALE := (one_mul _).symm
        _ ≤ Kcur * (FP_SCALE + eMN) := Nat.mul_le_mul hKcur_pos (Nat.le_add_right _ _)
    have hnum : FP_SCALE ≤ Kcur * (FP_SCALE + eMN) + FP_SCALE - 1 := by omega
    exact Nat.div_pos hnum (by unfold FP_SCALE; decide)
  have hdn := divDn_sound (a := FP_SCALE - edN) hmul_pos
  have hnum_le : ((FP_SCALE - edN : Nat) : ℝ) / (FP_SCALE : ℝ) ≤ 1 - ed := by
    rw [Nat.cast_sub hedlt.le, sub_div, div_self hS_pos.ne']
    linarith
  have hden_le : K * (1 + eM) ≤ ((mulUp Kcur (FP_SCALE + eMN) : ℝ) / (FP_SCALE : ℝ)) := by
    have h1pe : 1 + eM ≤ ((FP_SCALE + eMN : Nat) : ℝ) / (FP_SCALE : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hS_pos.ne']
      linarith
    calc K * (1 + eM)
        ≤ ((Kcur : ℝ) / (FP_SCALE : ℝ)) * (((FP_SCALE + eMN : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
          mul_le_mul hK h1pe (by linarith) (by positivity)
      _ ≤ ((mulUp Kcur (FP_SCALE + eMN) : ℝ) / (FP_SCALE : ℝ)) := mulUp_sound _ _
  have heq : ((FP_SCALE - edN : Nat) : ℝ) / ((mulUp Kcur (FP_SCALE + eMN) : Nat) : ℝ) =
      (((FP_SCALE - edN : Nat) : ℝ) / (FP_SCALE : ℝ)) /
        (((mulUp Kcur (FP_SCALE + eMN) : Nat) : ℝ) / (FP_SCALE : ℝ)) := by
    field_simp [hS_pos.ne']
  calc ((divDn (FP_SCALE - edN) (mulUp Kcur (FP_SCALE + eMN)) : ℝ) / (FP_SCALE : ℝ))
      ≤ ((FP_SCALE - edN : Nat) : ℝ) / ((mulUp Kcur (FP_SCALE + eMN) : Nat) : ℝ) := hdn
    _ = (((FP_SCALE - edN : Nat) : ℝ) / (FP_SCALE : ℝ)) /
          (((mulUp Kcur (FP_SCALE + eMN) : Nat) : ℝ) / (FP_SCALE : ℝ)) := heq
    _ ≤ (1 - ed) / (((mulUp Kcur (FP_SCALE + eMN) : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (1 - ed) / (K * (1 + eM)) :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hnum_le)
            (mul_pos hKpos (by linarith)) hden_le

/-- Soundness of the Level-1 `L_{0,eff}` lower bound `L0` in `evalTowerNat`:
`(divDn (S - en1N) (mulUp (mulUp K1N K1N) (mulUp (S + ed1N) (S + eM1N)))) / S
  ≤ (1 / K1^2) * (1 - en1) / ((1 + ed1) * (1 + eM1))`. -/
theorem level1_L0Eff_nat_sound {K1 en1 ed1 eM1 : ℝ} {K1N en1N ed1N eM1N : Nat}
    (hKpos : 0 < K1) (hK : K1 ≤ (K1N : ℝ) / (FP_SCALE : ℝ))
    (hen : en1 ≤ (en1N : ℝ) / (FP_SCALE : ℝ)) (henlt : en1N < FP_SCALE)
    (hed0 : 0 ≤ ed1) (hed : ed1 ≤ (ed1N : ℝ) / (FP_SCALE : ℝ))
    (heM0 : 0 ≤ eM1) (heM : eM1 ≤ (eM1N : ℝ) / (FP_SCALE : ℝ)) :
    ((divDn (FP_SCALE - en1N)
        (mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N))) : ℝ) /
      (FP_SCALE : ℝ)) ≤
      (1 / K1 ^ 2) * (1 - en1) / ((1 + ed1) * (1 + eM1)) := by
  have hS_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hK1N_pos : 0 < K1N := by
    by_contra h0
    have hK0 : K1N = 0 := by omega
    rw [hK0, Nat.cast_zero, zero_div] at hK
    linarith
  have hS_gt0 : 0 < FP_SCALE := by unfold FP_SCALE; decide
  have hmulUp_pos : ∀ {x y : Nat}, 0 < x → 0 < y → 0 < mulUp x y := by
    intro x y hx hy
    unfold mulUp
    have h1 : 1 ≤ x * y := Nat.mul_pos hx hy
    exact Nat.div_pos (by omega) hS_gt0
  have hden_nat_pos : 0 < mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) :=
    hmulUp_pos (hmulUp_pos hK1N_pos hK1N_pos)
      (hmulUp_pos (Nat.lt_of_lt_of_le hS_gt0 (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le hS_gt0 (Nat.le_add_right _ _)))
  have hdn := divDn_sound (a := FP_SCALE - en1N) hden_nat_pos
  have hnum_le : ((FP_SCALE - en1N : Nat) : ℝ) / (FP_SCALE : ℝ) ≤ 1 - en1 := by
    rw [Nat.cast_sub henlt.le, sub_div, div_self hS_pos.ne']
    linarith
  have hK2_le : K1 ^ 2 ≤ ((mulUp K1N K1N : ℝ) / (FP_SCALE : ℝ)) := by
    have hsq : K1 ^ 2 ≤ ((K1N : ℝ) / (FP_SCALE : ℝ)) ^ 2 := by nlinarith
    exact le_trans hsq (by rw [sq]; exact mulUp_sound K1N K1N)
  have hprod_e : (1 + ed1) * (1 + eM1) ≤
      ((mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N) : ℝ) / (FP_SCALE : ℝ)) := by
    have h1 : 1 + ed1 ≤ ((FP_SCALE + ed1N : Nat) : ℝ) / (FP_SCALE : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hS_pos.ne']; linarith
    have h2 : 1 + eM1 ≤ ((FP_SCALE + eM1N : Nat) : ℝ) / (FP_SCALE : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hS_pos.ne']; linarith
    exact le_trans (mul_le_mul h1 h2 (by linarith) (by positivity)) (mulUp_sound _ _)
  have hden_le : K1 ^ 2 * ((1 + ed1) * (1 + eM1)) ≤
      ((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : ℝ) /
        (FP_SCALE : ℝ)) :=
    le_trans (mul_le_mul hK2_le hprod_e (by positivity) (by positivity)) (mulUp_sound _ _)
  have heq_rhs : (1 / K1 ^ 2) * (1 - en1) / ((1 + ed1) * (1 + eM1)) =
      (1 - en1) / (K1 ^ 2 * ((1 + ed1) * (1 + eM1))) := by
    have h1 : (0 : ℝ) < (1 + ed1) * (1 + eM1) := by positivity
    field_simp [hKpos.ne', h1.ne']
  have heq_lhs :
      ((FP_SCALE - en1N : Nat) : ℝ) /
        ((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : Nat) : ℝ) =
      (((FP_SCALE - en1N : Nat) : ℝ) / (FP_SCALE : ℝ)) /
        (((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : Nat) : ℝ) /
          (FP_SCALE : ℝ)) := by
    field_simp [hS_pos.ne']
  rw [heq_rhs]
  calc ((divDn (FP_SCALE - en1N)
          (mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N))) : ℝ) /
        (FP_SCALE : ℝ))
      ≤ ((FP_SCALE - en1N : Nat) : ℝ) /
          ((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : Nat) : ℝ) := hdn
    _ = (((FP_SCALE - en1N : Nat) : ℝ) / (FP_SCALE : ℝ)) /
          (((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : Nat) : ℝ) /
            (FP_SCALE : ℝ)) := heq_lhs
    _ ≤ (1 - en1) /
          (((mulUp (mulUp K1N K1N) (mulUp (FP_SCALE + ed1N) (FP_SCALE + eM1N)) : Nat) : ℝ) /
            (FP_SCALE : ℝ)) := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (1 - en1) / (K1 ^ 2 * ((1 + ed1) * (1 + eM1))) :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hnum_le)
            (mul_pos (sq_pos_of_pos hKpos) (by positivity)) hden_le

private theorem evalTowerLoop_false (eps : Nat → Nat → Nat) :
    ∀ (m Kcur lb2 lb3 : Nat), (evalTowerLoop eps m false Kcur lb2 lb3).1 = false
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m' + 2, Kcur, lb2, lb3 => by
    unfold evalTowerLoop
    dsimp only
    by_cases h4 : 4 ≤ m' + 2
    · simp only [h4, ↓reduceIte, Bool.false_and]
      exact evalTowerLoop_false eps (m' + 1) _ lb2 lb3
    · simp only [h4, ↓reduceIte, Bool.false_and]
      exact evalTowerLoop_false eps (m' + 1) _ _ _

/-- **Inductive Real-Soundness of `evalTowerLoop`:**
Lifts the `Nat` recurrence `evalTowerLoop eps m true Kcur lb2 lb3` to real distortion bounds
`K 1 ≤ K1_e9 / 10^9` and FIFO coset lower-bound coefficients at `m = 2, 3`. -/
theorem evalTowerLoop_sound (eps : Nat → Nat → Nat)
    (K efcR edenR enumR eMmR : Nat → ℝ) :
    ∀ (m Kcur lb2 lb3 : Nat),
      (∀ j, 1 ≤ j → j ≤ m → 0 < K j) →
      (∀ j, 4 ≤ j → j ≤ m → K (j - 1) ≤ K j ^ 2 * ((1 + efcR j) / (1 - efcR j))) →
      (∀ j, 2 ≤ j → j ≤ 3 → j ≤ m →
        K (j - 1) ≤ K j ^ 3 * ((1 + enumR j) / (1 - enumR j)) * ((1 + edenR j) / (1 - edenR j))) →
      (∀ j, 4 ≤ j → j ≤ m →
        0 ≤ efcR j ∧ efcR j ≤ (eps (j - 1) (2 ^ j / 4) : ℝ) / (FP_SCALE : ℝ)) →
      (∀ j, 2 ≤ j → j ≤ 3 → j ≤ m →
        (0 ≤ edenR j ∧ edenR j ≤ (eps (j - 1) (2 ^ (j + 1) / 4) : ℝ) / (FP_SCALE : ℝ)) ∧
        (0 ≤ enumR j ∧ enumR j ≤ (eps j (2 ^ j) : ℝ) / (FP_SCALE : ℝ)) ∧
        (0 ≤ eMmR j ∧ eMmR j ≤ (eps j (2 ^ (j + 1)) : ℝ) / (FP_SCALE : ℝ))) →
      (1 ≤ m → K m ≤ (Kcur : ℝ) / (FP_SCALE : ℝ)) →
      (evalTowerLoop eps m true Kcur lb2 lb3).1 = true →
      (1 ≤ m → K 1 ≤ ((evalTowerLoop eps m true Kcur lb2 lb3).2.1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (2 ≤ m →
        ((evalTowerLoop eps m true Kcur lb2 lb3).2.2.1 : ℝ) / (FP_SCALE : ℝ) ≤
          (1 - edenR 2) / (K 2 * (1 + eMmR 2))) ∧
      (m = 2 → (evalTowerLoop eps m true Kcur lb2 lb3).2.2.2 = lb3) ∧
      (3 ≤ m →
        ((evalTowerLoop eps m true Kcur lb2 lb3).2.2.2 : ℝ) / (FP_SCALE : ℝ) ≤
          (1 - edenR 3) / (K 3 * (1 + eMmR 3)))
  | 0, Kcur, lb2, lb3, _, _, _, _, _, _, _ =>
      ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | 1, Kcur, lb2, lb3, _, _, _, _, _, hKm, _ =>
      ⟨fun h1 => hKm h1, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | m' + 2, Kcur, lb2, lb3, hKpos, hKfc, hKfifo, hfcLe, hfifoLe, hKm, hok => by
    unfold evalTowerLoop at hok ⊢
    by_cases h4 : 4 ≤ m' + 2
    · simp only [h4, ↓reduceIte, Bool.true_and] at hok ⊢
      have hefc_lt : eps (m' + 1) (2 ^ (m' + 2) / 4) < 450000000 := by
        by_contra hge
        have hbf : decide (eps (m' + 1) (2 ^ (m' + 2) / 4) < 450000000) = false :=
          decide_eq_false hge
        rw [hbf, evalTowerLoop_false] at hok
        exact Bool.false_ne_true hok
      have hbt : decide (eps (m' + 1) (2 ^ (m' + 2) / 4) < 450000000) = true :=
        decide_eq_true hefc_lt
      simp only [hbt] at hok ⊢
      have hltS : eps (m' + 1) (2 ^ (m' + 2) / 4) < FP_SCALE := by
        unfold FP_SCALE; omega
      have hfc_m := hfcLe (m' + 2) h4 (le_refl _)
      have hKnext : K (m' + 1) ≤
          ((divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + eps (m' + 1) (2 ^ (m' + 2) / 4)))
            (FP_SCALE - eps (m' + 1) (2 ^ (m' + 2) / 4)) : ℝ) / (FP_SCALE : ℝ)) :=
        le_trans (hKfc (m' + 2) h4 (le_refl _))
          (fixedCoset_natStep_sound (hKpos (m' + 2) (by omega) (le_refl _)).le
            (hKm (by omega)) hfc_m.1 hfc_m.2 hltS)
      have ih := evalTowerLoop_sound eps K efcR edenR enumR eMmR (m' + 1) _ lb2 lb3
        (fun j hj1 hj2 => hKpos j hj1 (by omega))
        (fun j hj1 hj2 => hKfc j hj1 (by omega))
        (fun j hj1 hj2 hj3 => hKfifo j hj1 hj2 (by omega))
        (fun j hj1 hj2 => hfcLe j hj1 (by omega))
        (fun j hj1 hj2 hj3 => hfifoLe j hj1 hj2 (by omega))
        (fun _ => hKnext) hok
      exact ⟨fun _ => ih.1 (by omega), fun _ => ih.2.1 (by omega), fun h2 => by omega,
        fun _ => ih.2.2.2 (by omega)⟩
    · simp only [h4, ↓reduceIte, Bool.true_and] at hok ⊢
      have hm_le3 : m' + 2 ≤ 3 := by omega
      have hboth : eps (m' + 1) (2 ^ (m' + 3) / 4) < 450000000 ∧
          eps (m' + 2) (2 ^ (m' + 2)) < 450000000 := by
        by_contra hnot
        have hbf : (decide (eps (m' + 1) (2 ^ (m' + 3) / 4) < 450000000) &&
            decide (eps (m' + 2) (2 ^ (m' + 2)) < 450000000)) = false := by
          cases hd1 : decide (eps (m' + 1) (2 ^ (m' + 3) / 4) < 450000000) <;>
          cases hd2 : decide (eps (m' + 2) (2 ^ (m' + 2)) < 450000000)
          · rfl
          · rfl
          · rfl
          · exfalso; exact hnot ⟨of_decide_eq_true hd1, of_decide_eq_true hd2⟩
        rw [hbf, evalTowerLoop_false] at hok
        exact Bool.false_ne_true hok
      have hbt : (decide (eps (m' + 1) (2 ^ (m' + 3) / 4) < 450000000) &&
          decide (eps (m' + 2) (2 ^ (m' + 2)) < 450000000)) = true := by
        rw [decide_eq_true hboth.1, decide_eq_true hboth.2]; rfl
      simp only [hbt] at hok ⊢
      have hedS : eps (m' + 1) (2 ^ (m' + 3) / 4) < FP_SCALE := by unfold FP_SCALE; omega
      have henS : eps (m' + 2) (2 ^ (m' + 2)) < FP_SCALE := by unfold FP_SCALE; omega
      have hfm := hfifoLe (m' + 2) (by omega) hm_le3 (le_refl _)
      have hKnext : K (m' + 1) ≤
          ((mulUp (mulUp (mulUp (mulUp Kcur Kcur) Kcur)
              (divUp (FP_SCALE + eps (m' + 2) (2 ^ (m' + 2)))
                (FP_SCALE - eps (m' + 2) (2 ^ (m' + 2)))))
            (divUp (FP_SCALE + eps (m' + 1) (2 ^ (m' + 3) / 4))
              (FP_SCALE - eps (m' + 1) (2 ^ (m' + 3) / 4))) : ℝ) / (FP_SCALE : ℝ)) :=
        le_trans (hKfifo (m' + 2) (by omega) hm_le3 (le_refl _))
          (twoStreamFifo_natStep_sound (hKpos (m' + 2) (by omega) (le_refl _)).le
            (hKm (by omega)) hfm.2.1.1 hfm.2.1.2 henS hfm.1.1 hfm.1.2 hedS)
      have hlb_cur :
          ((divDn (FP_SCALE - eps (m' + 1) (2 ^ (m' + 3) / 4))
              (mulUp Kcur (FP_SCALE + eps (m' + 2) (2 ^ (m' + 3)))) : ℝ) / (FP_SCALE : ℝ)) ≤
            (1 - edenR (m' + 2)) / (K (m' + 2) * (1 + eMmR (m' + 2))) :=
        fifoLb_nat_sound (hKpos (m' + 2) (by omega) (le_refl _)) (hKm (by omega))
          hfm.1.2 hedS hfm.2.2.1 hfm.2.2.2
      have hm_cases : m' = 0 ∨ m' = 1 := by omega
      rcases hm_cases with rfl | rfl
      · -- `m' + 2 = 2`: steps immediately to `m = 1`
        simp only [evalTowerLoop, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte,
          show (2 == 3) = false from rfl, Bool.false_eq_true]
        exact ⟨fun _ => hKnext, fun _ => hlb_cur, fun _ => trivial, fun h3 => by omega⟩
      · -- `m' + 2 = 3`: sets `lb3'` and steps to `m = 2`
        have ih := evalTowerLoop_sound eps K efcR edenR enumR eMmR 2 _
          (if (3 : Nat) == 2 then
            divDn (FP_SCALE - eps 2 (2 ^ 4 / 4)) (mulUp Kcur (FP_SCALE + eps 3 (2 ^ 4)))
          else lb2)
          (if (3 : Nat) == 3 then
            divDn (FP_SCALE - eps 2 (2 ^ 4 / 4)) (mulUp Kcur (FP_SCALE + eps 3 (2 ^ 4)))
          else lb3)
          (fun j hj1 hj2 => hKpos j hj1 (by omega))
          (fun j hj1 hj2 => hKfc j hj1 (by omega))
          (fun j hj1 hj2 hj3 => hKfifo j hj1 hj2 (by omega))
          (fun j hj1 hj2 => hfcLe j hj1 (by omega))
          (fun j hj1 hj2 hj3 => hfifoLe j hj1 hj2 (by omega))
          (fun _ => hKnext) hok
        refine ⟨fun _ => ih.1 (by omega), fun _ => ih.2.1 (by omega), fun h2 => by omega, fun _ => ?_⟩
        rw [ih.2.2.1 rfl]
        simpa using hlb_cur

/-- **End-to-End Real-Soundness Lift for `evalTowerNat`:**
Given a real distortion sequence `K` initialized at `K L_f ≤ ((1 + δ_K)/(1 - δ_K))^k` (with
`δ_K ≤ 124 / 10^9`, e.g. from `deltaK_le_rat` + `KleinND.gpvKlein_quant_K_bounds`), satisfying
the `fixedCoset_K_step` (`4 ≤ m ≤ L_f`) and `twoStreamFifo_K_step` (`m ∈ {2, 3}`) recurrences
with smoothing parameters bounded by `epsNat`, if `(evalTowerNat ...).ok = true`, then
`evalTowerNat`'s certified `10^9`-scaled fields soundly bound the real `K 1`, `L_{0,eff}`,
and FIFO coset-probability coefficients at `m = 2, 3`! -/
theorem evalTowerNat_real_sound (k : Nat) (cycLens rRands aList : List Nat)
    (hk_lt : k < 4096) (hLf : 3 ≤ cycLens.sum)
    (K efcR edenR enumR eMmR : Nat → ℝ) (eden1R enum1R em1s1R : ℝ)
    (hK_init : K cycLens.sum ≤ ((1 + (124 / 10 ^ 9 : ℝ)) / (1 - (124 / 10 ^ 9 : ℝ))) ^ k)
    (hKpos : ∀ j, 1 ≤ j → j ≤ cycLens.sum → 0 < K j)
    (hKfc : ∀ j, 4 ≤ j → j ≤ cycLens.sum →
      K (j - 1) ≤ K j ^ 2 * ((1 + efcR j) / (1 - efcR j)))
    (hKfifo : ∀ j, 2 ≤ j → j ≤ 3 → j ≤ cycLens.sum →
      K (j - 1) ≤ K j ^ 3 * ((1 + enumR j) / (1 - enumR j)) * ((1 + edenR j) / (1 - edenR j)))
    (hfcLe : ∀ j, 4 ≤ j → j ≤ cycLens.sum →
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 2), (2, 4), (3, 4)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 8)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ c1)] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2))] else [])
      0 ≤ efcR j ∧ efcR j ≤
        (epsNat cycLens rRands CLists primR2 k (j - 1) (2 ^ j / 4) : ℝ) / (FP_SCALE : ℝ))
    (hfifoLe : ∀ j, 2 ≤ j → j ≤ 3 → j ≤ cycLens.sum →
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 2), (2, 4), (3, 4)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 8)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ c1)] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2))] else [])
      (0 ≤ edenR j ∧ edenR j ≤
          (epsNat cycLens rRands CLists primR2 k (j - 1) (2 ^ (j + 1) / 4) : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ enumR j ∧ enumR j ≤
          (epsNat cycLens rRands CLists primR2 k j (2 ^ j) : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ eMmR j ∧ eMmR j ≤
          (epsNat cycLens rRands CLists primR2 k j (2 ^ (j + 1)) : ℝ) / (FP_SCALE : ℝ)))
    (hL1Le :
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 2), (2, 4), (3, 4)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 8)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ c1)] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2))] else [])
      (0 ≤ eden1R ∧ eden1R ≤ (epsNat cycLens rRands CLists primR2 k 0 1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (enum1R ≤ (epsNat cycLens rRands CLists primR2 k 1 2 : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ em1s1R ∧ em1s1R ≤ (epsNat cycLens rRands CLists primR2 k 1 4 : ℝ) / (FP_SCALE : ℝ)))
    (hok : (evalTowerNat k cycLens rRands aList).ok = true) :
    let r := evalTowerNat k cycLens rRands aList
    K 1 ≤ (r.K1_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    (r.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤
      (1 / K 1 ^ 2) * (1 - enum1R) / ((1 + eden1R) * (1 + em1s1R)) ∧
    (r.fifoLbM2_e9 : ℝ) / (FP_SCALE : ℝ) ≤ (1 - edenR 2) / (K 2 * (1 + eMmR 2)) ∧
    (r.fifoLbM3_e9 : ℝ) / (FP_SCALE : ℝ) ≤ (1 - edenR 3) / (K 3 * (1 + eMmR 3)) := by
  dsimp only [evalTowerNat] at hok ⊢
  set CLists := buildCLists k cycLens aList
  set c1 := cycLens.getD 0 0
  set c2 := cycLens.getD 1 0
  set primR2 : List (Nat × Nat) :=
    [(1, 2), (2, 4), (3, 4)] ++
    (if 4 ≤ rRands.getD 0 0 then [(4, 8)] else []) ++
    (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ c1)] else []) ++
    (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2))] else [])
  set eps := epsNat cycLens rRands CLists primR2 k
  set K0 := powUp (divUp (FP_SCALE + 124) (FP_SCALE - 124)) k
  set res := evalTowerLoop eps cycLens.sum true K0 0 0
  have hok_parts : res.1 = true ∧ eps 0 1 < 600000000 ∧ eps 1 2 < 600000000 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  have hK0_sound : K cycLens.sum ≤ (K0 : ℝ) / (FP_SCALE : ℝ) := by
    have hbase : (1 + (124 / 10 ^ 9 : ℝ)) / (1 - (124 / 10 ^ 9 : ℝ)) ≤
        ((divUp (FP_SCALE + 124) (FP_SCALE - 124) : ℝ) / (FP_SCALE : ℝ)) := by
      have hsub : 0 < FP_SCALE - 124 := by unfold FP_SCALE; decide
      have heq : (1 + (124 / 10 ^ 9 : ℝ)) / (1 - (124 / 10 ^ 9 : ℝ)) =
          ((FP_SCALE + 124 : Nat) : ℝ) / ((FP_SCALE - 124 : Nat) : ℝ) := by
        unfold FP_SCALE; norm_num
      rw [heq]; exact divUp_sound hsub
    have hpow : ((1 + (124 / 10 ^ 9 : ℝ)) / (1 - (124 / 10 ^ 9 : ℝ))) ^ k ≤
        (((divUp (FP_SCALE + 124) (FP_SCALE - 124) : ℝ) / (FP_SCALE : ℝ)) ^ k) :=
      pow_le_pow_left₀ (by norm_num) hbase k
    exact le_trans hK_init (le_trans hpow (powUp_sound hk_lt))
  have hloop := evalTowerLoop_sound eps K efcR edenR enumR eMmR cycLens.sum K0 0 0
    hKpos hKfc hKfifo hfcLe hfifoLe (fun _ => hK0_sound) hok_parts.1
  have hK1_le : K 1 ≤ (res.2.1 : ℝ) / (FP_SCALE : ℝ) := hloop.1 (by omega)
  have henum1_lt : eps 1 2 < FP_SCALE := by unfold FP_SCALE; omega
  have hL0 := level1_L0Eff_nat_sound (hKpos 1 (le_refl 1) (by omega)) hK1_le
    hL1Le.2.1 henum1_lt hL1Le.1.1 hL1Le.1.2 hL1Le.2.2.1 hL1Le.2.2.2
  exact ⟨hK1_le, hL0, hloop.2.1 (by omega), hloop.2.2.2 (by omega)⟩

/-- Direct real-bound wrapper lifting `light_tower_table_certified` (`40 ≤ k ≤ 65`):
`K 1 ≤ 144/100`, `42/100 ≤ L_{0,eff}`, and `17/20 ≤ (1 - eden_m) / (K_m * (1 + eM_m))` (`m = 2, 3`). -/
theorem light_tower_real_bounds {k : Nat} (hk1 : 40 ≤ k) (hk2 : k ≤ 65)
    {K1 L0 lb2 lb3 : ℝ}
    (hK1 : K1 ≤ ((evalLightTowerNat k).K1_e9 : ℝ) / (FP_SCALE : ℝ))
    (hL0 : ((evalLightTowerNat k).L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤ L0)
    (hlb2 : ((evalLightTowerNat k).fifoLbM2_e9 : ℝ) / (FP_SCALE : ℝ) ≤ lb2)
    (hlb3 : ((evalLightTowerNat k).fifoLbM3_e9 : ℝ) / (FP_SCALE : ℝ) ≤ lb3) :
    K1 ≤ 144 / 100 ∧ (42 / 100 : ℝ) ≤ L0 ∧ (17 / 20 : ℝ) ≤ lb2 ∧ (17 / 20 : ℝ) ≤ lb3 := by
  have hc := light_tower_table_certified k hk1 hk2
  have hS : (FP_SCALE : ℝ) = 10 ^ 9 := by unfold FP_SCALE; norm_num
  have h1 : ((evalLightTowerNat k).K1_e9 : ℝ) ≤ 1440000000 := by exact_mod_cast hc.2.1
  have h2 : (420000000 : ℝ) ≤ ((evalLightTowerNat k).L0Eff_e9 : ℝ) := by exact_mod_cast hc.2.2.1
  have h3 : (850000000 : ℝ) ≤ ((evalLightTowerNat k).fifoLbM2_e9 : ℝ) := by exact_mod_cast hc.2.2.2.1
  have h4 : (850000000 : ℝ) ≤ ((evalLightTowerNat k).fifoLbM3_e9 : ℝ) := by exact_mod_cast hc.2.2.2.2
  rw [hS] at hK1 hL0 hlb2 hlb3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Direct real-bound wrapper lifting `heavy_tower_table_certified` (`40 ≤ k ≤ 65`):
`K 1 ≤ 366/100`, `58/1000 ≤ L_{0,eff}`, and `61/100 ≤ (1 - eden_m) / (K_m * (1 + eM_m))` (`m = 2, 3`). -/
theorem heavy_tower_real_bounds {k : Nat} (hk1 : 40 ≤ k) (hk2 : k ≤ 65)
    {K1 L0 lb2 lb3 : ℝ}
    (hK1 : K1 ≤ ((evalHeavyTowerNat k).K1_e9 : ℝ) / (FP_SCALE : ℝ))
    (hL0 : ((evalHeavyTowerNat k).L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤ L0)
    (hlb2 : ((evalHeavyTowerNat k).fifoLbM2_e9 : ℝ) / (FP_SCALE : ℝ) ≤ lb2)
    (hlb3 : ((evalHeavyTowerNat k).fifoLbM3_e9 : ℝ) / (FP_SCALE : ℝ) ≤ lb3) :
    K1 ≤ 366 / 100 ∧ (58 / 1000 : ℝ) ≤ L0 ∧ (61 / 100 : ℝ) ≤ lb2 ∧ (61 / 100 : ℝ) ≤ lb3 := by
  have hc := heavy_tower_table_certified k hk1 hk2
  have hS : (FP_SCALE : ℝ) = 10 ^ 9 := by unfold FP_SCALE; norm_num
  have h1 : ((evalHeavyTowerNat k).K1_e9 : ℝ) ≤ 3660000000 := by exact_mod_cast hc.2.1
  have h2 : (58000000 : ℝ) ≤ ((evalHeavyTowerNat k).L0Eff_e9 : ℝ) := by exact_mod_cast hc.2.2.1
  have h3 : (610000000 : ℝ) ≤ ((evalHeavyTowerNat k).fifoLbM2_e9 : ℝ) := by exact_mod_cast hc.2.2.2.1
  have h4 : (610000000 : ℝ) ≤ ((evalHeavyTowerNat k).fifoLbM3_e9 : ℝ) := by exact_mod_cast hc.2.2.2.2
  rw [hS] at hK1 hL0 hlb2 hlb3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Submission.Math.TowerDistortion
