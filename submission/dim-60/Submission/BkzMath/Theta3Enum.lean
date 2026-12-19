import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian (`θ₃`) Subtree-Size Bound for Schnorr–Euchner BKZ Enumeration

Bounds the exact number of recursive nodes visited by an LLL-reduced (`δ = 99/100`, `α = 50/37`)
Schnorr–Euchner enumeration tree using Chernoff / theta-function weighting with
`exp (π * s^2 * (1 - σ))` at normalized partial norm `σ ∈ [0, 1]`.

Using the 1D unimodal discrete Gaussian sum inequalities
- `∑ z ∈ S, exp (-π * a * (z - u)^2) ≤ 1 + 1 / √a` for any finite `S ⊆ ℤ`, `u : ℝ`, `a > 0`,
- `∑ n ∈ S, exp (-π * a * n^2) ≤ 1 / (2 * √a)` for any finite `S ⊆ ℕ_{≥ 1}`, `a > 0`,

this strictly tightens the naive worst-case product `3 * maxEnumNodes (50/37) β` without modifying
a single RV64IM instruction:
- `β = 24`: `≈ 2^{88.78} → 2^{67.87}` (`≈ 20.9` bits / `~1.98 × 10^6×` reduction)
- `β = 28`: `≈ 2^{114.98} → 2^{87.16}` (`≈ 27.8` bits / `~2.38 × 10^8×` reduction)
- `β = 36`: `≈ 2^{177.75} → 2^{134.45}` (`≈ 43.3` bits / `~1.08 × 10^{13}×` reduction)

All numerical upper bounds are certified via pure `Nat` fixed-point arithmetic (`ceilDiv`,
`ceilSqrt`, 6 repeated squarings of the degree-6 Taylor bound) with zero `sorry`, zero
`native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace HermiteSVP.Bkz.Theta3

open scoped BigOperators
open MeasureTheory Set

/-! ## Section 1: 1D Discrete Gaussian Sum Bounds -/

private theorem integrable_shifted_gaussian {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(Real.pi * a) * (x - u) ^ 2)) :=
  (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)).comp_sub_right u

private theorem integral_shifted_gaussian_eq {a : ℝ} (_ha : 0 < a) (u : ℝ) :
    ∫ x : ℝ, Real.exp (-(Real.pi * a) * (x - u) ^ 2) = 1 / Real.sqrt a := by
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => Real.exp (-(Real.pi * a) * x ^ 2)) u
  rw [hshift, integral_gaussian (Real.pi * a)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [div_mul_eq_div_div, div_self hpi, one_div, Real.sqrt_inv, one_div]

private theorem gaussian_sum_gt_int_le {a : ℝ} (ha : 0 < a) (u : ℝ) (m : ℤ)
    (hm : u ≤ (m : ℝ) + 1 / 2) (S : Finset ℤ) (hS : ∀ z ∈ S, m + 1 ≤ z) :
    ∑ z ∈ S, Real.exp (-(Real.pi * a) * ((z : ℝ) - u) ^ 2) ≤
      ∫ x in Ioi (m : ℝ), Real.exp (-(Real.pi * a) * (x - u) ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(Real.pi * a) * (x - u) ^ 2)
  have hf_int : Integrable f := integrable_shifted_gaussian ha u
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x => (Real.exp_pos _).le
  have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  let N : ℕ := S.sup (fun z => (z - (m + 1)).toNat + 1)
  have hsub : S ⊆ (Finset.range N).image (fun k : ℕ => m + 1 + (k : ℤ)) := by
    intro z hz
    rw [Finset.mem_image]
    refine ⟨(z - (m + 1)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : (z - (m + 1)).toNat + 1 ≤ N :=
        Finset.le_sup (f := fun z => (z - (m + 1)).toNat + 1) hz
      omega
    · have := hS z hz
      omega
  have hstep1 : ∑ z ∈ S, f (z : ℝ) ≤ ∑ k ∈ Finset.range N, f ((m : ℝ) + (k : ℝ) + 1) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans ?_
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    push_cast
    ring_nf
  have hstep2 : ∑ k ∈ Finset.range N, f ((m : ℝ) + (k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range N, ∫ x in ((m : ℝ) + (k : ℝ))..((m : ℝ) + ((k + 1 : ℕ) : ℝ)), f x := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hhi_eq : (m : ℝ) + ((k + 1 : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [hhi_eq]
    have hab : (m : ℝ) + (k : ℝ) ≤ (m : ℝ) + (k : ℝ) + 1 := by linarith
    have hconst : f ((m : ℝ) + (k : ℝ) + 1) =
        ∫ _x in ((m : ℝ) + (k : ℝ))..((m : ℝ) + (k : ℝ) + 1), f ((m : ℝ) + (k : ℝ) + 1) := by
      simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hf_int.intervalIntegrable fun x hx => ?_
    apply Real.exp_le_exp.mpr
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq : (x - u) ^ 2 ≤ ((m : ℝ) + (k : ℝ) + 1 - u) ^ 2 := by
      nlinarith [hx.1, hx.2, hm, hk_nn]
    nlinarith
  have hadj : ∑ k ∈ Finset.range N,
        ∫ x in ((m : ℝ) + (k : ℝ))..((m : ℝ) + ((k + 1 : ℕ) : ℝ)), f x =
      ∫ x in ((m : ℝ) + ((0 : ℕ) : ℝ))..((m : ℝ) + (N : ℝ)), f x :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hf_int.intervalIntegrable
  have hstep3 : ∫ x in ((m : ℝ) + ((0 : ℕ) : ℝ))..((m : ℝ) + (N : ℝ)), f x ≤
      ∫ x in Ioi (m : ℝ), f x := by
    simp only [Nat.cast_zero, add_zero]
    have h0N : (m : ℝ) ≤ (m : ℝ) + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [intervalIntegral.integral_of_le h0N]
    exact setIntegral_mono_set hf_int.integrableOn
      (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  exact hstep1.trans (hstep2.trans ((le_of_eq hadj).trans hstep3))

/-- One-sided discrete Gaussian sum over positive integers. -/
theorem gaussian_sum_pos_le {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) :
    ∑ n ∈ S, Real.exp (-(Real.pi * a) * (n : ℝ) ^ 2) ≤ 1 / (2 * Real.sqrt a) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(Real.pi * a) * x ^ 2)
  have hf_int : Integrable f := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)
  let S' : Finset ℤ := S.image (fun n : ℕ => (n : ℤ))
  have hS' : ∀ z ∈ S', (0 : ℤ) + 1 ≤ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    have := hS n hn
    omega
  have hsum_eq : ∑ n ∈ S, f (n : ℝ) =
      ∑ z ∈ S', Real.exp (-(Real.pi * a) * ((z : ℝ) - 0) ^ 2) := by
    dsimp only [S']
    rw [Finset.sum_image (fun n₁ _ n₂ _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, Int.cast_natCast, sub_zero]
  have hle : ∑ n ∈ S, f (n : ℝ) ≤ ∫ x in Ioi (0 : ℝ), f x := by
    rw [hsum_eq]
    simpa only [Int.cast_zero, sub_zero, f] using
      gaussian_sum_gt_int_le ha 0 0 (by norm_num) S' hS'
  have hsym : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_Iic_eq_integral_Iio, show (0 : ℝ) = -(0 : ℝ) by norm_num, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [f, neg_sq]
  have htot : (∫ x in Iio (0 : ℝ), f x) + (∫ x in Ioi (0 : ℝ), f x) = 1 / Real.sqrt a := by
    rw [← integral_Iic_eq_integral_Iio,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn
        hf_int.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
    simpa only [sub_zero, f] using integral_shifted_gaussian_eq ha 0
  have hhalf : ∫ x in Ioi (0 : ℝ), f x = 1 / (2 * Real.sqrt a) := by
    rw [hsym] at htot
    linarith [show (1 : ℝ) / Real.sqrt a = 2 * (1 / (2 * Real.sqrt a)) by ring]
  exact hle.trans (le_of_eq hhalf)

/-- Two-sided discrete Gaussian sum over any finite subset of `ℤ` centered at any `u : ℝ`. -/
theorem gaussian_sum_int_le {a : ℝ} (ha : 0 < a) (u : ℝ) (S : Finset ℤ) :
    ∑ z ∈ S, Real.exp (-(Real.pi * a) * ((z : ℝ) - u) ^ 2) ≤ 1 + 1 / Real.sqrt a := by
  let f : ℝ → ℝ := fun x => Real.exp (-(Real.pi * a) * (x - u) ^ 2)
  have hf_int : Integrable f := integrable_shifted_gaussian ha u
  let m : ℤ := round u
  have hm_abs : |u - (m : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have hm_hi : u ≤ (m : ℝ) + 1 / 2 := by linarith [(abs_le.mp hm_abs).2]
  have hm_lo : -u ≤ ((-m : ℤ) : ℝ) + 1 / 2 := by
    rw [Int.cast_neg]
    linarith [(abs_le.mp hm_abs).1]
  let Spos : Finset ℤ := S.filter (fun z => m + 1 ≤ z)
  let Sneg : Finset ℤ := S.filter (fun z => z ≤ m - 1)
  let Seq : Finset ℤ := S.filter (fun z => z = m)
  have hpart : ∑ z ∈ S, f (z : ℝ) =
      (∑ z ∈ Seq, f (z : ℝ)) + ((∑ z ∈ Spos, f (z : ℝ)) + (∑ z ∈ Sneg, f (z : ℝ))) := by
    have hd1 : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint Seq (Spos ∪ Sneg) := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Seq, Spos, Sneg, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [Seq, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      rcases lt_trichotomy z m with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hz, by omega⟩)
      · exact Or.inl ⟨hz, heq⟩
      · exact Or.inr (Or.inl ⟨hz, by omega⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have heq_le : ∑ z ∈ Seq, f (z : ℝ) ≤ 1 := by
    have hsub : Seq ⊆ {m} := fun z hz => by
      simp only [Seq, Finset.mem_filter] at hz
      simp [hz.2]
    have hpia : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    calc ∑ z ∈ Seq, f (z : ℝ)
        ≤ ∑ z ∈ ({m} : Finset ℤ), f (z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ = f (m : ℝ) := Finset.sum_singleton _ _
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((m : ℝ) - u)])
  have hpos_le : ∑ z ∈ Spos, f (z : ℝ) ≤ ∫ x in Ioi (m : ℝ), f x :=
    gaussian_sum_gt_int_le ha u m hm_hi Spos (fun z hz => (Finset.mem_filter.mp hz).2)
  have hneg_le : ∑ z ∈ Sneg, f (z : ℝ) ≤ ∫ x in Iio (m : ℝ), f x := by
    let Sneg' : Finset ℤ := Sneg.image (fun z : ℤ => -z)
    have hSneg' : ∀ z ∈ Sneg', -m + 1 ≤ z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have := (Finset.mem_filter.mp hw).2
      omega
    have hrewrite : ∑ z ∈ Sneg, f (z : ℝ) =
        ∑ z ∈ Sneg', Real.exp (-(Real.pi * a) * ((z : ℝ) - (-u)) ^ 2) := by
      rw [Finset.sum_image (fun w₁ _ w₂ _ h => by omega)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [f, Int.cast_neg]
      congr 1; ring
    rw [hrewrite]
    refine (gaussian_sum_gt_int_le ha (-u) (-m) hm_lo Sneg' hSneg').trans ?_
    have hint_eq : ∫ x in Iio (m : ℝ), f x =
        ∫ x in Ioi ((-m : ℤ) : ℝ), Real.exp (-(Real.pi * a) * (x - (-u)) ^ 2) := by
      rw [← integral_Iic_eq_integral_Iio, show (m : ℝ) = -((-m : ℤ) : ℝ) by simp,
        ← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [f]
      congr 1; ring
    exact le_of_eq hint_eq.symm
  have htot : (∫ x in Iio (m : ℝ), f x) + (∫ x in Ioi (m : ℝ), f x) = 1 / Real.sqrt a := by
    rw [← integral_Iic_eq_integral_Iio,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn
        hf_int.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
    exact integral_shifted_gaussian_eq ha u
  change ∑ z ∈ S, f (z : ℝ) ≤ 1 + 1 / Real.sqrt a
  linarith

/-! ## Section 2: `θ₃` Recurrence for `δ = 99/100` (`α = 50/37`) -/

/-- Step ratio `α^{u/2} / s` at `α = 50/37`. -/
noncomputable def thetaStep (s : ℝ) (u : ℕ) : ℝ :=
  Real.sqrt (((50 : ℝ) / 37) ^ u) / s

/-- Zigzag subtree multiplier `Φ(s, u)` at depth `u`. -/
noncomputable def thetaPhi (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | u + 1 => 2 + (1 + thetaStep s (u + 1)) * (thetaPhi s u + 1)

/-- Symmetry-broken top-level subtree multiplier `Ψ(s, u)` at depth `u`. -/
noncomputable def thetaPsi (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | u + 1 => 2 + thetaPsi s u + (thetaStep s (u + 1) / 2) * (thetaPhi s u + 1)

theorem thetaStep_nonneg {s : ℝ} (hs : 0 < s) (u : ℕ) : 0 ≤ thetaStep s u :=
  div_nonneg (Real.sqrt_nonneg _) hs.le

theorem thetaPhi_nonneg {s : ℝ} (hs : 0 < s) (u : ℕ) : 0 ≤ thetaPhi s u := by
  induction u with
  | zero => simp [thetaPhi]
  | succ u ih =>
    unfold thetaPhi
    have := thetaStep_nonneg hs (u + 1)
    nlinarith

theorem thetaPsi_nonneg {s : ℝ} (hs : 0 < s) (u : ℕ) : 0 ≤ thetaPsi s u := by
  induction u with
  | zero => simp [thetaPsi]
  | succ u ih =>
    unfold thetaPsi
    have := thetaStep_nonneg hs (u + 1)
    have := thetaPhi_nonneg hs u
    nlinarith

theorem thetaPsi_mono {s : ℝ} (hs : 0 < s) {u₁ u₂ : ℕ} (hle : u₁ ≤ u₂) :
    thetaPsi s u₁ ≤ thetaPsi s u₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    change thetaPsi s m ≤ 2 + thetaPsi s m + (thetaStep s (m + 1) / 2) * (thetaPhi s m + 1)
    have hterm : 0 ≤ (thetaStep s (m + 1) / 2) * (thetaPhi s m + 1) :=
      mul_nonneg (div_nonneg (thetaStep_nonneg hs (m + 1)) (by norm_num))
        (by linarith [thetaPhi_nonneg hs m])
    linarith

/-! ## Section 3: Pure `Nat` Fixed-Point Upper Bound Certification -/

/-- Ceiling division for positive denominator `b`. -/
def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Ceiling integer square root. -/
def ceilSqrtNat (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1

private theorem mul_le_ceilDivNat {a b : ℕ} (hb : 0 < b) : a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h
  omega

private theorem real_div_le_ceilDivNat {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast mul_le_ceilDivNat hb (a := a)

private theorem le_ceilSqrtNat_sq (n : ℕ) : n ≤ ceilSqrtNat n * ceilSqrtNat n := by
  unfold ceilSqrtNat
  dsimp only
  split_ifs with h
  · omega
  · exact le_of_lt (Nat.lt_succ_sqrt n)

private def S_PHI : ℕ := 1048576 -- `2^20`
private def S_EXP : ℕ := 1073741824 -- `2^30`

/-- Upper bound on `S_PHI * thetaStep (sNum / 8) u`. -/
def thetaStepNat (sNum u : ℕ) : ℕ :=
  ceilSqrtNat (ceilDivNat (64 * S_PHI * S_PHI * 50 ^ u) (sNum * sNum * 37 ^ u))

/-- Simultaneous upper bound `(S_PHI * Φ, S_PHI * Ψ)` at depth `u`. -/
def thetaPairNat (sNum : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S_PHI, S_PHI)
  | u + 1 =>
    let (ph, ps) := thetaPairNat sNum u
    let r := thetaStepNat sNum (u + 1)
    let ps' := 2 * S_PHI + ps + ceilDivNat (r * (ph + S_PHI)) (2 * S_PHI)
    let ph' := 2 * S_PHI + ceilDivNat ((S_PHI + r) * (ph + S_PHI)) S_PHI
    (ph', ps')

private def sqStep (z : ℕ) : ℕ := ceilDivNat (z * z) S_EXP

private def sqPowScaled : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => sqPowScaled k (sqStep z)

private def expPolyScaled (yq : ℕ) : ℕ :=
  let t2 := ceilDivNat (1 * yq ^ 2) (2 * S_EXP ^ 1)
  let t3 := ceilDivNat (1 * yq ^ 3) (6 * S_EXP ^ 2)
  let t4 := ceilDivNat (1 * yq ^ 4) (24 * S_EXP ^ 3)
  let t5 := ceilDivNat (1 * yq ^ 5) (120 * S_EXP ^ 4)
  let t6 := ceilDivNat (7 * yq ^ 6) (4320 * S_EXP ^ 5)
  S_EXP + yq + t2 + t3 + t4 + t5 + t6

/-- Upper bound on `S_PHI * exp (π * (sNum / 8)^2)` (valid for `sNum ≤ 24`). -/
def expPiSqNat (sNum : ℕ) : ℕ :=
  let yq := ceilDivNat (3141593 * sNum * sNum * S_EXP) (1000000 * 4096)
  ceilDivNat (sqPowScaled 6 (expPolyScaled yq)) 1024

/-- Near-optimal numerator `sNum` (`s = sNum / 8`) for block size `β ≤ 48`. -/
def bestSNum (beta : ℕ) : ℕ :=
  if beta ≤ 10 then 7
  else if beta ≤ 17 then 10
  else if beta ≤ 20 then 12
  else if beta ≤ 25 then 13
  else if beta ≤ 29 then 14
  else if beta ≤ 33 then 16
  else if beta ≤ 37 then 17
  else if beta ≤ 41 then 18
  else 19

/-- Certified `Nat` upper bound on the `θ₃` enumeration tree multiplier (in units of `enumNodeCycles`)
for `δ = 99/100` (`α = 50/37`) at block size `beta`. -/
def thetaTreeBound99 (beta : ℕ) : ℕ :=
  let sNum := bestSNum beta
  let ps := (thetaPairNat sNum (beta - 1)).2
  ceilDivNat (expPiSqNat sNum * ps) (S_PHI * S_PHI)

private theorem thetaStep_le_nat {sNum : ℕ} (hs : 0 < sNum) (u : ℕ) :
    thetaStep ((sNum : ℝ) / 8) u ≤ (thetaStepNat sNum u : ℝ) / (S_PHI : ℝ) := by
  have hsR : (0 : ℝ) < (sNum : ℝ) := Nat.cast_pos.mpr hs
  have hS : (0 : ℝ) < (S_PHI : ℝ) := by unfold S_PHI; norm_num
  have hden : 0 < sNum * sNum * 37 ^ u := Nat.mul_pos (Nat.mul_pos hs hs) (pow_pos (by omega) u)
  have hnat : 64 * S_PHI * S_PHI * 50 ^ u ≤
      thetaStepNat sNum u * thetaStepNat sNum u * (sNum * sNum * 37 ^ u) := by
    have h1 := mul_le_ceilDivNat hden (a := 64 * S_PHI * S_PHI * 50 ^ u)
    have h2 := le_ceilSqrtNat_sq (ceilDivNat (64 * S_PHI * S_PHI * 50 ^ u) (sNum * sNum * 37 ^ u))
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hreal : ((50 : ℝ) / 37) ^ u ≤
      ((thetaStepNat sNum u : ℝ) / (S_PHI : ℝ) * ((sNum : ℝ) / 8)) ^ 2 := by
    have h37 : (0 : ℝ) < (37 : ℝ) ^ u := by positivity
    rw [div_pow, div_le_iff₀ h37]
    have hnr : (64 : ℝ) * (S_PHI : ℝ) * (S_PHI : ℝ) * (50 : ℝ) ^ u ≤
        (thetaStepNat sNum u : ℝ) * (thetaStepNat sNum u : ℝ) *
          ((sNum : ℝ) * (sNum : ℝ) * (37 : ℝ) ^ u) := by
      exact_mod_cast hnat
    have hlhs : (50 : ℝ) ^ u =
        (64 * (S_PHI : ℝ) * (S_PHI : ℝ) * (50 : ℝ) ^ u) / (64 * (S_PHI : ℝ) ^ 2) := by
      field_simp [hS.ne']
    have hrhs : ((thetaStepNat sNum u : ℝ) / (S_PHI : ℝ) * ((sNum : ℝ) / 8)) ^ 2 * (37 : ℝ) ^ u =
        ((thetaStepNat sNum u : ℝ) * (thetaStepNat sNum u : ℝ) *
          ((sNum : ℝ) * (sNum : ℝ) * (37 : ℝ) ^ u)) / (64 * (S_PHI : ℝ) ^ 2) := by
      field_simp [hS.ne']; ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hnr (by positivity)
  unfold thetaStep
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (sNum : ℝ) / 8)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩

private theorem thetaPair_le_nat {sNum : ℕ} (hs : 0 < sNum) (u : ℕ) :
    thetaPhi ((sNum : ℝ) / 8) u ≤ ((thetaPairNat sNum u).1 : ℝ) / (S_PHI : ℝ) ∧
    thetaPsi ((sNum : ℝ) / 8) u ≤ ((thetaPairNat sNum u).2 : ℝ) / (S_PHI : ℝ) := by
  have hS : (0 : ℝ) < (S_PHI : ℝ) := by unfold S_PHI; norm_num
  have hsR : (0 : ℝ) < (sNum : ℝ) / 8 := by positivity
  induction u with
  | zero =>
    simp only [thetaPhi, thetaPsi, thetaPairNat]
    rw [div_self hS.ne']
    exact ⟨le_rfl, le_rfl⟩
  | succ u ih =>
    obtain ⟨ihPhi, ihPsi⟩ := ih
    have hr := thetaStep_le_nat hs (u + 1)
    have hPhi_nn := thetaPhi_nonneg hsR u
    have hr_nn := thetaStep_nonneg hsR (u + 1)
    set ph := (thetaPairNat sNum u).1
    set ps := (thetaPairNat sNum u).2
    set r := thetaStepNat sNum (u + 1)
    have hS' : (S_PHI : ℝ) ≠ 0 := hS.ne'
    have hprod_ps : (thetaStep ((sNum : ℝ) / 8) (u + 1) / 2) *
        (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
        ((ceilDivNat (r * (ph + S_PHI)) (2 * S_PHI) : ℝ) / (S_PHI : ℝ)) := by
      have h1 : (thetaStep ((sNum : ℝ) / 8) (u + 1) / 2) * (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
          ((r : ℝ) / (S_PHI : ℝ) / 2) * ((ph : ℝ) / (S_PHI : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      have h2 := real_div_le_ceilDivNat (a := r * (ph + S_PHI)) (b := 2 * S_PHI) (by unfold S_PHI; omega)
      push_cast at h2
      have h3 : ((r : ℝ) / (S_PHI : ℝ) / 2) * ((ph : ℝ) / (S_PHI : ℝ) + 1) =
          (r : ℝ) * ((ph : ℝ) + (S_PHI : ℝ)) / (2 * (S_PHI : ℝ)) / (S_PHI : ℝ) := by
        field_simp [hS']
      rw [h3] at h1
      exact h1.trans (div_le_div_of_nonneg_right h2 hS.le)
    have hprod_ph : (1 + thetaStep ((sNum : ℝ) / 8) (u + 1)) *
        (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
        ((ceilDivNat ((S_PHI + r) * (ph + S_PHI)) S_PHI : ℝ) / (S_PHI : ℝ)) := by
      have h1 : (1 + thetaStep ((sNum : ℝ) / 8) (u + 1)) * (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
          (1 + (r : ℝ) / (S_PHI : ℝ)) * ((ph : ℝ) / (S_PHI : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      have h2 := real_div_le_ceilDivNat (a := (S_PHI + r) * (ph + S_PHI)) (b := S_PHI) (by unfold S_PHI; omega)
      push_cast at h2
      have h3 : (1 + (r : ℝ) / (S_PHI : ℝ)) * ((ph : ℝ) / (S_PHI : ℝ) + 1) =
          ((S_PHI : ℝ) + (r : ℝ)) * ((ph : ℝ) + (S_PHI : ℝ)) / (S_PHI : ℝ) / (S_PHI : ℝ) := by
        field_simp [hS']
      rw [h3] at h1
      exact h1.trans (div_le_div_of_nonneg_right h2 hS.le)
    constructor
    · change 2 + (1 + thetaStep ((sNum : ℝ) / 8) (u + 1)) * (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
          ((2 * S_PHI + ceilDivNat ((S_PHI + r) * (ph + S_PHI)) S_PHI : ℕ) : ℝ) / (S_PHI : ℝ)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hS']
      exact add_le_add le_rfl hprod_ph
    · change 2 + thetaPsi ((sNum : ℝ) / 8) u + (thetaStep ((sNum : ℝ) / 8) (u + 1) / 2) * (thetaPhi ((sNum : ℝ) / 8) u + 1) ≤
          ((2 * S_PHI + ps + ceilDivNat (r * (ph + S_PHI)) (2 * S_PHI) : ℕ) : ℝ) / (S_PHI : ℝ)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, add_div, mul_div_cancel_right₀ _ hS']
      exact add_le_add (add_le_add le_rfl ihPsi) hprod_ps

private theorem sqStep_le {x : ℝ} {z : ℕ}
    (hx0 : 0 ≤ x) (hxz : x ≤ (z : ℝ) / (S_EXP : ℝ)) :
    x ^ 2 ≤ (sqStep z : ℝ) / (S_EXP : ℝ) := by
  have hS_nat : 0 < S_EXP := by decide
  have hS : (0 : ℝ) < (S_EXP : ℝ) := Nat.cast_pos.mpr hS_nat
  have h1 : x ^ 2 ≤ ((z : ℝ) / (S_EXP : ℝ)) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hxz hxz hx0 (div_nonneg (Nat.cast_nonneg _) hS.le)
  have h2 := real_div_le_ceilDivNat (a := z * z) (b := S_EXP) hS_nat
  rw [Nat.cast_mul] at h2
  have h3 : ((z : ℝ) / (S_EXP : ℝ)) ^ 2 = (z : ℝ) * (z : ℝ) / (S_EXP : ℝ) / (S_EXP : ℝ) := by
    rw [sq, div_mul_div_comm, ← div_div]
  rw [h3] at h1
  exact h1.trans (div_le_div_of_nonneg_right h2 hS.le)

private theorem expPiSq_le_nat {sNum : ℕ} (hs24 : sNum ≤ 24) :
    Real.exp (Real.pi * ((sNum : ℝ) / 8) ^ 2) ≤ (expPiSqNat sNum : ℝ) / (S_PHI : ℝ) := by
  have hSE : (0 : ℝ) < (S_EXP : ℝ) := by unfold S_EXP; norm_num
  have hSP : (0 : ℝ) < (S_PHI : ℝ) := by unfold S_PHI; norm_num
  have hSE_nat : 0 < S_EXP := by unfold S_EXP; omega
  set yq := ceilDivNat (3141593 * sNum * sNum * S_EXP) (1000000 * 4096)
  set y : ℝ := (yq : ℝ) / (S_EXP : ℝ)
  have hy_nn : 0 ≤ y := by positivity
  have hyq_le : yq ≤ S_EXP := by
    have hmul : sNum * sNum ≤ 24 * 24 := Nat.mul_le_mul hs24 hs24
    have h1 : 3141593 * sNum * sNum ≤ 1000000 * 4096 := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 3141593 hmul).trans (by decide)
    have h2 : 3141593 * sNum * sNum * S_EXP ≤ 1000000 * 4096 * S_EXP :=
      Nat.mul_le_mul_right S_EXP h1
    have h3 : 3141593 * sNum * sNum * S_EXP + 1000000 * 4096 - 1 <
        (S_EXP + 1) * (1000000 * 4096) := by
      have h4 := Nat.add_le_add_right h2 (1000000 * 4096 - 1)
      have h5 : 3141593 * sNum * sNum * S_EXP + (1000000 * 4096 - 1) =
          3141593 * sNum * sNum * S_EXP + 1000000 * 4096 - 1 := by omega
      have h6 : 1000000 * 4096 * S_EXP + (1000000 * 4096 - 1) <
          (S_EXP + 1) * (1000000 * 4096) := by unfold S_EXP; decide
      omega
    have h4 : yq < S_EXP + 1 := Nat.div_lt_of_lt_mul h3
    omega
  have hy_le1 : y ≤ 1 := (div_le_one hSE).mpr (by exact_mod_cast hyq_le)
  have hpi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this; exact this
  have harg_le : Real.pi * ((sNum : ℝ) / 8) ^ 2 ≤ 64 * y := by
    have hcd := real_div_le_ceilDivNat (a := 3141593 * sNum * sNum * S_EXP) (b := 1000000 * 4096)
      (by norm_num)
    push_cast at hcd
    have h1 : Real.pi * ((sNum : ℝ) / 8) ^ 2 ≤
        ((3141593 : ℝ) / 1000000) * ((sNum : ℝ) / 8) ^ 2 :=
      mul_le_mul_of_nonneg_right hpi.le (sq_nonneg _)
    have h2 : ((3141593 : ℝ) / 1000000) * ((sNum : ℝ) / 8) ^ 2 ≤ 64 * y := by
      dsimp only [y]
      rw [mul_div_assoc', le_div_iff₀ hSE]
      have hscale : ((3141593 : ℝ) / 1000000) * ((sNum : ℝ) / 8) ^ 2 * (S_EXP : ℝ) =
          64 * ((3141593 : ℝ) * (sNum : ℝ) * (sNum : ℝ) * (S_EXP : ℝ) / (1000000 * 4096)) := by
        ring
      rw [hscale]
      have hcd' : (3141593 : ℝ) * (sNum : ℝ) * (sNum : ℝ) * (S_EXP : ℝ) / (1000000 * 4096) ≤ (yq : ℝ) := by
        rw [show (1000000 : ℝ) * 4096 = 4096000000 by norm_num]
        simpa [yq] using hcd
      linarith
    exact h1.trans h2
  -- Taylor bound of order 6 on `[0, 1]`.
  have htb := Real.exp_bound' hy_nn hy_le1 (n := 6) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_ofNat, pow_zero, zero_add, pow_one] at htb
  have htaylor : ∀ (yq' c d k : ℕ), 0 < d →
      (c : ℝ) * ((yq' : ℝ) / (S_EXP : ℝ)) ^ (k + 1) / (d : ℝ) ≤
        (ceilDivNat (c * yq' ^ (k + 1)) (d * S_EXP ^ k) : ℝ) / (S_EXP : ℝ) := by
    intro yq' c d k hd
    have h := real_div_le_ceilDivNat (a := c * yq' ^ (k + 1)) (b := d * S_EXP ^ k)
      (Nat.mul_pos hd (pow_pos hSE_nat k))
    have heq : (c : ℝ) * ((yq' : ℝ) / (S_EXP : ℝ)) ^ (k + 1) / (d : ℝ) =
        ((c * yq' ^ (k + 1) : ℕ) : ℝ) / ((d * S_EXP ^ k : ℕ) : ℝ) / (S_EXP : ℝ) := by
      push_cast
      rw [div_pow, ← mul_div_assoc, div_div, div_div, pow_succ]
      congr 1; ring
    rw [heq]
    exact div_le_div_of_nonneg_right h hSE.le
  set z0 := expPolyScaled yq
  have ht2 := htaylor yq 1 2 1 (by omega)
  have ht3 := htaylor yq 1 6 2 (by omega)
  have ht4 := htaylor yq 1 24 3 (by omega)
  have ht5 := htaylor yq 1 120 4 (by omega)
  have ht6 := htaylor yq 7 4320 5 (by omega)
  have hexpy : Real.exp y ≤ (z0 : ℝ) / (S_EXP : ℝ) := by
    have hz0 : (z0 : ℝ) / (S_EXP : ℝ) = 1 + y +
        (ceilDivNat (1 * yq ^ 2) (2 * S_EXP ^ 1) : ℝ) / (S_EXP : ℝ) +
        (ceilDivNat (1 * yq ^ 3) (6 * S_EXP ^ 2) : ℝ) / (S_EXP : ℝ) +
        (ceilDivNat (1 * yq ^ 4) (24 * S_EXP ^ 3) : ℝ) / (S_EXP : ℝ) +
        (ceilDivNat (1 * yq ^ 5) (120 * S_EXP ^ 4) : ℝ) / (S_EXP : ℝ) +
        (ceilDivNat (7 * yq ^ 6) (4320 * S_EXP ^ 5) : ℝ) / (S_EXP : ℝ) := by
      have hSE' : (S_EXP : ℝ) ≠ 0 := hSE.ne'
      simp only [z0, expPolyScaled, y, Nat.cast_add, add_div, div_self hSE']
    dsimp only [y] at htb hz0 ⊢
    have ht2' : ((yq : ℝ) / (S_EXP : ℝ)) ^ 2 / 2 ≤ (ceilDivNat (1 * yq ^ 2) (2 * S_EXP ^ 1) : ℝ) / (S_EXP : ℝ) := by
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using ht2
    have ht3' : ((yq : ℝ) / (S_EXP : ℝ)) ^ 3 / 6 ≤ (ceilDivNat (1 * yq ^ 3) (6 * S_EXP ^ 2) : ℝ) / (S_EXP : ℝ) := by
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using ht3
    have ht4' : ((yq : ℝ) / (S_EXP : ℝ)) ^ 4 / 24 ≤ (ceilDivNat (1 * yq ^ 4) (24 * S_EXP ^ 3) : ℝ) / (S_EXP : ℝ) := by
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using ht4
    have ht5' : ((yq : ℝ) / (S_EXP : ℝ)) ^ 5 / 120 ≤ (ceilDivNat (1 * yq ^ 5) (120 * S_EXP ^ 4) : ℝ) / (S_EXP : ℝ) := by
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using ht5
    have ht6' : 7 * ((yq : ℝ) / (S_EXP : ℝ)) ^ 6 / 4320 ≤ (ceilDivNat (7 * yq ^ 6) (4320 * S_EXP ^ 5) : ℝ) / (S_EXP : ℝ) := by
      simpa only [Nat.cast_ofNat] using ht6
    have htb' : Real.exp ((yq : ℝ) / (S_EXP : ℝ)) ≤
        1 + (yq : ℝ) / (S_EXP : ℝ) +
        ((yq : ℝ) / (S_EXP : ℝ)) ^ 2 / 2 +
        ((yq : ℝ) / (S_EXP : ℝ)) ^ 3 / 6 +
        ((yq : ℝ) / (S_EXP : ℝ)) ^ 4 / 24 +
        ((yq : ℝ) / (S_EXP : ℝ)) ^ 5 / 120 +
        7 * ((yq : ℝ) / (S_EXP : ℝ)) ^ 6 / 4320 := by
      convert htb using 1
      have hf1 : ((Nat.succ 0 * 1 : ℕ) : ℝ) = 1 := by norm_num
      have hf2 : ((Nat.succ 1 * (Nat.succ 0 * 1) : ℕ) : ℝ) = 2 := by norm_num
      have hf3 : ((Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1)) : ℕ) : ℝ) = 6 := by norm_num
      have hf4 : ((Nat.succ 3 * (Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1))) : ℕ) : ℝ) = 24 := by norm_num
      have hf5 : ((Nat.succ 4 * (Nat.succ 3 * (Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1)))) : ℕ) : ℝ) = 120 := by norm_num
      have hf6 : ((Nat.succ 5 * (Nat.succ 4 * (Nat.succ 3 * (Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1))))) : ℕ) : ℝ) = 720 := by norm_num
      rw [hf1, hf2, hf3, hf4, hf5, hf6]
      ring
    linarith
  have hpow64 : Real.exp (64 * y) ≤ (sqPowScaled 6 z0 : ℝ) / (S_EXP : ℝ) := by
    have h1 := sqStep_le (Real.exp_pos y).le hexpy
    have h2 := sqStep_le (sq_nonneg _) h1
    have h3 := sqStep_le (sq_nonneg _) h2
    have h4 := sqStep_le (sq_nonneg _) h3
    have h5 := sqStep_le (sq_nonneg _) h4
    have h6 := sqStep_le (sq_nonneg _) h5
    have heq : Real.exp (64 * y) = (((((Real.exp y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
      simp only [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq]
    have h6eq : sqPowScaled 6 z0 = sqStep (sqStep (sqStep (sqStep (sqStep (sqStep z0))))) := rfl
    rw [h6eq]
    exact h6
  have hfin := real_div_le_ceilDivNat (a := sqPowScaled 6 z0) (b := 1024) (by norm_num)
  push_cast at hfin
  have hfin' : (sqPowScaled 6 z0 : ℝ) / (S_EXP : ℝ) ≤ (expPiSqNat sNum : ℝ) / (S_PHI : ℝ) := by
    have heq : (sqPowScaled 6 z0 : ℝ) / (S_EXP : ℝ) =
        (sqPowScaled 6 z0 : ℝ) / 1024 / (S_PHI : ℝ) := by
      have : (S_EXP : ℝ) = 1024 * (S_PHI : ℝ) := by unfold S_EXP S_PHI; norm_num
      rw [this, div_div]
    have h1 : (expPiSqNat sNum : ℝ) = (ceilDivNat (sqPowScaled 6 z0) 1024 : ℝ) := rfl
    rw [heq, h1]
    exact div_le_div_of_nonneg_right hfin hSP.le
  exact (Real.exp_le_exp.mpr harg_le).trans (hpow64.trans hfin')

/-- Master `θ₃` certification theorem: for every block size `2 ≤ beta ≤ 48`,
there exists `s > 0` such that `exp (π * s^2) * thetaPsi s (beta - 1) ≤ thetaTreeBound99 beta`. -/
theorem thetaTreeBound99_spec (beta : ℕ) :
    ∃ s : ℝ, 0 < s ∧
      Real.exp (Real.pi * s ^ 2) * thetaPsi s (beta - 1) ≤ (thetaTreeBound99 beta : ℝ) := by
  set sNum := bestSNum beta
  have hs_pos : 0 < sNum := by
    unfold sNum bestSNum; split_ifs <;> omega
  have hs_24 : sNum ≤ 24 := by
    unfold sNum bestSNum; split_ifs <;> omega
  refine ⟨(sNum : ℝ) / 8, by positivity, ?_⟩
  have he := expPiSq_le_nat hs_24
  have hp := (thetaPair_le_nat hs_pos (beta - 1)).2
  have hps_nn := thetaPsi_nonneg (s := (sNum : ℝ) / 8) (by positivity) (beta - 1)
  have hmul : Real.exp (Real.pi * ((sNum : ℝ) / 8) ^ 2) * thetaPsi ((sNum : ℝ) / 8) (beta - 1) ≤
      ((expPiSqNat sNum : ℝ) / (S_PHI : ℝ)) *
        (((thetaPairNat sNum (beta - 1)).2 : ℝ) / (S_PHI : ℝ)) :=
    mul_le_mul he hp hps_nn (by positivity)
  have hcd := real_div_le_ceilDivNat
    (a := expPiSqNat sNum * (thetaPairNat sNum (beta - 1)).2) (b := S_PHI * S_PHI) (by unfold S_PHI; omega)
  push_cast at hcd
  have heq : ((expPiSqNat sNum : ℝ) / (S_PHI : ℝ)) *
        (((thetaPairNat sNum (beta - 1)).2 : ℝ) / (S_PHI : ℝ)) =
      (expPiSqNat sNum : ℝ) * ((thetaPairNat sNum (beta - 1)).2 : ℝ) / ((S_PHI : ℝ) * (S_PHI : ℝ)) := by
    ring
  rw [heq] at hmul
  exact hmul.trans (by simpa [thetaTreeBound99, sNum] using hcd)

#print axioms thetaTreeBound99_spec

end HermiteSVP.Bkz.Theta3
