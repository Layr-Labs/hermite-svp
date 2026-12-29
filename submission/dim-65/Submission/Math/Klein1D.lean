module

public import Submission.Math.ChebyshevCap
public import Submission.Math.GaussianPoisson
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Exact 1D Discrete Gaussian Sampler: `Pow2-Geom(1/2)` + `CKS20`-Factored (`Klein1D`)

Complete formalization of `dim65-spec.md` §4.2 (`B2 + S10 + B6`):
1. **Signed-Integer Bijection & Ideal Exponent (`pow2GeomIndex`, `idealExp`):**
   - `pow2Geom_E_nonneg`: `E ≥ 0` for ALL `G : ℕ` (in particular `G ∈ [0, 23]`).
   - `pow2Geom_G_ge_24_E_ge`: `G ≥ 24 ⇒ E ≥ 127.8` and `exp(-E) ≤ exp(-127.8) < 2^{-183}`
     (even `< 2^{-184}`!), justifying immediate reject on `G ≥ 24` with zero 2nd `RAND64`.
2. **Exact Distribution & Acceptance Probability Bounds (`pow2Geom_cks20_exact`, `pow2Geom_p_acc_bounds`):**
   - Conditioned on acceptance, the ideal `Pow2-Geom(1/2)` sampler reproduces `D_{ℤ - c, σ}`
     identically.
   - Elementary 4-line monotonicity proof (zero calculus!) proves
     `p_acc ∈ [39296/100000, 5482/10000] ⊆ [3929/10000, 5482/10000]` for all `σ ≥ 2.3`,
     `α ∈ [1/√2, √2]`, `c ∈ [0, 1]`.
3. **Exact `B2 + S10` Fixed-Point Quantization (`P = 126` 2-limb `M_{Klein}`, `46`-bit `c_fp`):**
   - `klein1D_d_fp_lt_two_pow_64`: for `m_j ≤ 13, G ≤ 23, c_fp < 2^46`, `y < 2^18` and
     `d_fp = (y << 46) + (c_fp or 2^46 - c_fp) < 2^64` (fits in ONE `uint64`, incl. `c_fp = 0, s_bit = true`!).
   - `klein1D_center_error`: `|ĉ - c_exact| ≤ 65 * 2^{-65} + 2^{-46}`.
   - `klein1D_arith_error_lt_two_neg56`: pure fixed-point rounding around `ĉ` is `< 2^{-56}`!
   - `klein1D_quant_error_lt_two_neg40`: total error `|Ê - E_exact| ≤ (58/100) * 2^{-40} < 2^{-40}`!
   - `klein1D_E_fp_nonneg`: integer `E_fp ≥ 0` when `C_max_fp ≥ ⌈C_max · 2^64⌉ + 2`.
   - `klein1D_quant_density_bounds`: exact truncated+quantized normalizing mass `Z_quant` bounds
     and pointwise ratio bounds directly consumed by `KleinND.lean`.
4. **Weighted-Tick i.i.d. Dominating Distribution (`B6`, `klein1DDomDist`):**
   - Explicit `DiscDist` `klein1DDomDist` with `expect ≤ 2948/100` (`29.48`) and
     `variance ≤ 5553/10` (`555.3`), plus stochastic domination for `Bern(1/e)` (`1 - 1/e ≥ 63/100`),
     Von Neumann (`Pr[V_vn > m] ≤ 1/m!`), and `Bern(1/k)` (`3 ≤ k ≤ 63 ⇒ (2^64 % k)/2^64 < 2^{-58} < 2^{-10}`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Quot.sound, Classical.choice]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] public section

namespace Submission.Math.Klein1D

open scoped BigOperators
open Real
open Submission.Math.GaussianPoisson
open Submission.Math.ChebyshevCap

/-! ## Section 1: `Pow2-Geom(1/2)` Bijection & Exponent Inequalities (`B2 + S10`) -/

/-- Bijection `(s_bit, y) ↦ ℤ`: `false ↦ -y`, `true ↦ y + 1`. -/
def encodeSignedInt (s_bit : Bool) (y : ℕ) : ℤ :=
  if s_bit then (y : ℤ) + 1 else -(y : ℤ)

/-- Inverse of `encodeSignedInt`. -/
def decodeSignedInt (k : ℤ) : Bool × ℕ :=
  if 0 < k then (true, (k - 1).toNat) else (false, (-k).toNat)

/-- Equivalence `(Bool × ℕ) ≃ ℤ`. -/
def encodeSignedIntEquiv : Bool × ℕ ≃ ℤ where
  toFun p := encodeSignedInt p.1 p.2
  invFun := decodeSignedInt
  left_inv := by
    rintro ⟨b, y⟩
    cases b <;> simp [encodeSignedInt, decodeSignedInt]
  right_inv := by
    intro k
    unfold encodeSignedInt decodeSignedInt
    split_ifs with hk <;> simp <;> omega

/-- Full proposal-to-integer bijection `(Bool × ℕ × Fin (2 ^ m)) ≃ ℤ` via `y = G * 2^m + r`. -/
def pow2GeomIndex (m : ℕ) : (Bool × ℕ × Fin (2 ^ m)) ≃ ℤ where
  toFun x := encodeSignedInt x.1 (x.2.1 * 2 ^ m + x.2.2.val)
  invFun k :=
    let p := decodeSignedInt k
    (p.1, p.2 / 2 ^ m, ⟨p.2 % 2 ^ m, Nat.mod_lt _ (pow_pos (by norm_num) m)⟩)
  left_inv := by
    rintro ⟨b, G, ⟨r, hr⟩⟩
    have hp : decodeSignedInt (encodeSignedInt b (G * 2 ^ m + r)) = (b, G * 2 ^ m + r) :=
      encodeSignedIntEquiv.left_inv (b, G * 2 ^ m + r)
    have hpow : 0 < 2 ^ m := pow_pos (by norm_num) m
    have hdiv : (G * 2 ^ m + r) / 2 ^ m = G := by
      rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : (G * 2 ^ m + r) % 2 ^ m = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simp [hp, hdiv, hmod]
  right_inv := by
    intro k
    have hpow : 0 < 2 ^ m := pow_pos (by norm_num) m
    have hre : (decodeSignedInt k).2 / 2 ^ m * 2 ^ m + (decodeSignedInt k).2 % 2 ^ m =
        (decodeSignedInt k).2 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    simp only [hre]
    exact encodeSignedIntEquiv.right_inv k

/-- Distance `d = y + (if s_bit then 1 - c else c)` for `c ∈ [0, 1]`. -/
def kleinDist (m : ℕ) (c : ℝ) (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) : ℝ :=
  ((G * 2 ^ m + r.val : ℕ) : ℝ) + (if s_bit then 1 - c else c)

theorem kleinDist_eq_abs (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) :
    |((pow2GeomIndex m (s_bit, G, r) : ℤ) : ℝ) - c| = kleinDist m c s_bit G r := by
  change |((encodeSignedInt s_bit (G * 2 ^ m + r.val) : ℤ) : ℝ) - c| = kleinDist m c s_bit G r
  unfold encodeSignedInt kleinDist
  cases s_bit
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    have hnn : 0 ≤ ((G * 2 ^ m + r.val : ℕ) : ℝ) + c := by positivity
    rw [show -((G * 2 ^ m + r.val : ℕ) : ℝ) - c = -(((G * 2 ^ m + r.val : ℕ) : ℝ) + c) by ring,
      abs_neg, abs_of_nonneg hnn]
  · simp only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hnn : 0 ≤ ((G * 2 ^ m + r.val : ℕ) : ℝ) + (1 - c) := by
      have : (0 : ℝ) ≤ ((G * 2 ^ m + r.val : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [show ((G * 2 ^ m + r.val : ℕ) : ℝ) + 1 - c = ((G * 2 ^ m + r.val : ℕ) : ℝ) + (1 - c) by ring,
      abs_of_nonneg hnn]

theorem kleinDist_ge_G_mul_pow (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) :
    (G : ℝ) * (2 : ℝ) ^ m ≤ kleinDist m c s_bit G r := by
  unfold kleinDist
  push_cast
  have hr : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
  cases s_bit <;> simp <;> linarith

/-- Standard deviation `τ = σ / √(2π)` so `π d² / σ² = d² / (2 τ²)`. -/
noncomputable def tauOfSigma (σ : ℝ) : ℝ := σ / Real.sqrt (2 * Real.pi)

/-- Scale ratio `α = 2^m / τ ∈ [1/√2, √2]`. -/
noncomputable def alphaOf (σ : ℝ) (m : ℕ) : ℝ := (2 : ℝ) ^ m / tauOfSigma σ

/-- Envelope shift `C_max(α) = (ln 2)² / (2 α²)`. -/
noncomputable def cMaxOf (α : ℝ) : ℝ := (Real.log 2) ^ 2 / (2 * α ^ 2)

/-- Exact ideal rejection exponent `E = π d² / σ² - G ln 2 + C_max(α)`. -/
noncomputable def idealExp (σ : ℝ) (m : ℕ) (c : ℝ) (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) : ℝ :=
  Real.pi * (kleinDist m c s_bit G r) ^ 2 / σ ^ 2 - (G : ℝ) * Real.log 2 + cMaxOf (alphaOf σ m)

theorem tauOfSigma_pos {σ : ℝ} (hσ : 0 < σ) : 0 < tauOfSigma σ :=
  div_pos hσ (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))

theorem alphaOf_pos {σ : ℝ} (hσ : 0 < σ) (m : ℕ) : 0 < alphaOf σ m :=
  div_pos (pow_pos (by norm_num) m) (tauOfSigma_pos hσ)

theorem pi_div_sq_eq_half_inv_tau_sq {σ : ℝ} (hσ : 0 < σ) :
    Real.pi / σ ^ 2 = 1 / (2 * (tauOfSigma σ) ^ 2) := by
  unfold tauOfSigma
  rw [div_pow, Real.sq_sqrt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).le]
  field_simp [hσ.ne', Real.pi_pos.ne']

/-- Completing-the-square lower bound on `idealExp`:
`E ≥ (1/2) * (α G - ln 2 / α)²`. -/
theorem idealExp_ge_half_sq {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) :
    (1 / 2 : ℝ) * (alphaOf σ m * (G : ℝ) - Real.log 2 / alphaOf σ m) ^ 2 ≤
      idealExp σ m c s_bit G r := by
  have hτ := tauOfSigma_pos hσ
  have hα := alphaOf_pos hσ m
  have hd_ge := kleinDist_ge_G_mul_pow m hc0 hc1 s_bit G r
  have h2m_eq : (2 : ℝ) ^ m = alphaOf σ m * tauOfSigma σ := by
    unfold alphaOf; field_simp [hτ.ne']
  have hd_ge' : alphaOf σ m * (G : ℝ) * tauOfSigma σ ≤ kleinDist m c s_bit G r := by
    rw [h2m_eq] at hd_ge; linarith
  have hsq : (alphaOf σ m * (G : ℝ) * tauOfSigma σ) ^ 2 ≤ (kleinDist m c s_bit G r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hd_ge' 2
  have hquad : (1 / 2 : ℝ) * (alphaOf σ m) ^ 2 * (G : ℝ) ^ 2 ≤
      Real.pi * (kleinDist m c s_bit G r) ^ 2 / σ ^ 2 := by
    have hrew : Real.pi * (kleinDist m c s_bit G r) ^ 2 / σ ^ 2 =
        (kleinDist m c s_bit G r) ^ 2 / (2 * (tauOfSigma σ) ^ 2) := by
      rw [mul_div_right_comm, pi_div_sq_eq_half_inv_tau_sq hσ, one_div_mul_eq_div]
    rw [hrew, le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hτ))]
    nlinarith
  have hcomp : (1 / 2 : ℝ) * (alphaOf σ m * (G : ℝ) - Real.log 2 / alphaOf σ m) ^ 2 =
      (1 / 2 : ℝ) * (alphaOf σ m) ^ 2 * (G : ℝ) ^ 2 - (G : ℝ) * Real.log 2 +
        cMaxOf (alphaOf σ m) := by
    unfold cMaxOf
    field_simp [hα.ne']
    ring
  unfold idealExp
  linarith

/-- **`E ≥ 0` unconditionally for ALL `G : ℕ` (in particular `G ∈ [0, 23]`).** -/
theorem pow2Geom_E_nonneg {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m)) :
    0 ≤ idealExp σ m c s_bit G r :=
  le_trans (by positivity) (idealExp_ge_half_sq hσ m hc0 hc1 s_bit G r)

/-- **`G ≥ 24` immediate reject (`B2 + S10`):**
For `α ≥ 1 / √2` and `G ≥ 24`, `E ≥ 127.8` and `exp(-E) ≤ exp(-127.8) < 2^{-183}` (and `< 2^{-184}`). -/
theorem pow2Geom_G_ge_24_E_ge {σ : ℝ} (hσ : 0 < σ) (m : ℕ)
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ m) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s_bit : Bool) {G : ℕ} (hG : 24 ≤ G) (r : Fin (2 ^ m)) :
    (1278 / 10 : ℝ) ≤ idealExp σ m c s_bit G r ∧
      Real.exp (-(idealExp σ m c s_bit G r)) < (2 : ℝ) ^ (-183 : ℤ) := by
  have hα := alphaOf_pos hσ m
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG_real : (24 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hln2_hi : Real.log 2 < 6932 / 10000 := by
    have := Real.log_two_lt_d9; linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm1 : 24 / Real.sqrt 2 ≤ alphaOf σ m * (G : ℝ) := by
    calc 24 / Real.sqrt 2 = (1 / Real.sqrt 2) * 24 := by ring
      _ ≤ alphaOf σ m * (G : ℝ) := mul_le_mul hα_lo hG_real (by norm_num) hα.le
  have hterm2 : Real.log 2 / alphaOf σ m ≤ Real.sqrt 2 * Real.log 2 := by
    rw [div_le_iff₀ hα]
    have hmul := mul_le_mul_of_nonneg_left hα_lo (mul_nonneg hsq2_pos.le hln2_pos.le)
    have hsimp : Real.sqrt 2 * Real.log 2 * (1 / Real.sqrt 2) = Real.log 2 := by
      field_simp [hsq2_pos.ne']
    linarith
  have hdiff_ge : Real.sqrt 2 * (12 - Real.log 2) ≤
      alphaOf σ m * (G : ℝ) - Real.log 2 / alphaOf σ m := by
    have h24 : 24 / Real.sqrt 2 = Real.sqrt 2 * 12 := by
      rw [div_eq_iff hsq2_pos.ne']
      nlinarith [hsq2_sq]
    linarith
  have hbase_pos : 0 ≤ Real.sqrt 2 * (12 - Real.log 2) :=
    mul_nonneg hsq2_pos.le (by linarith)
  have hsq_ge : (12 - Real.log 2) ^ 2 ≤
      (1 / 2 : ℝ) * (alphaOf σ m * (G : ℝ) - Real.log 2 / alphaOf σ m) ^ 2 := by
    have h1 := pow_le_pow_left₀ hbase_pos hdiff_ge 2
    rw [mul_pow, hsq2_sq] at h1
    linarith
  have hE_ge : (1278 / 10 : ℝ) ≤ idealExp σ m c s_bit G r := by
    have hnum : (1278 / 10 : ℝ) ≤ (12 - Real.log 2) ^ 2 := by nlinarith
    exact le_trans hnum (le_trans hsq_ge (idealExp_ge_half_sq hσ m hc0 hc1 s_bit G r))
  refine ⟨hE_ge, ?_⟩
  have hpow2 : (2 : ℝ) ^ (-183 : ℤ) = Real.exp (-183 * Real.log 2) := by
    rw [zpow_neg]
    conv_lhs => rw [show (2 : ℝ) ^ (183 : ℤ) = (2 : ℝ) ^ (183 : ℕ) from rfl,
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; norm_num
  rw [hpow2]
  apply Real.exp_lt_exp.mpr
  linarith

/-! ## Section 2: Exact Ideal Distribution & Acceptance Probability (`[3929/10000, 5482/10000]`) -/

/-- Joint proposal probability `q(s_bit, G, r) = 2^{-(G + m + 2)}`. -/
noncomputable def proposalProb (m : ℕ) (G : ℕ) : ℝ :=
  (1 / (4 * (2 : ℝ) ^ m)) * (1 / 2 : ℝ) ^ G

/-- Joint ideal accept probability `q(x) * exp(-E(x))`. -/
noncomputable def idealAcceptWeight (σ : ℝ) (m : ℕ) (c : ℝ) (x : Bool × ℕ × Fin (2 ^ m)) : ℝ :=
  proposalProb m x.2.1 * Real.exp (-idealExp σ m c x.1 x.2.1 x.2.2)

/-- Ideal total acceptance probability `p_acc = ∑'_x q(x) * exp(-E(x))`. -/
noncomputable def idealPAcc (σ : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  ∑' x : Bool × ℕ × Fin (2 ^ m), idealAcceptWeight σ m c x

/-- Exact proposal-acceptance cancellation identity:
`q(s_bit, G, r) * exp(-E) = exp(-π (k - c)² / σ²) / (4 * 2^m * exp(C_max))`. -/
theorem idealAcceptWeight_eq {σ : ℝ} (_hσ : 0 < σ) (m : ℕ) {c : ℝ} (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1)
    (x : Bool × ℕ × Fin (2 ^ m)) :
    idealAcceptWeight σ m c x =
      (1 / (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m)))) *
        gaussianRho1D σ (((pow2GeomIndex m x : ℤ) : ℝ) - c) := by
  rcases x with ⟨s_bit, G, r⟩
  unfold idealAcceptWeight proposalProb idealExp gaussianRho1D
  have h2pow : (1 / 2 : ℝ) ^ G = Real.exp (-(G : ℝ) * Real.log 2) := by
    rw [one_div, inv_pow]
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have hdist : ((pow2GeomIndex m (s_bit, G, r) : ℤ) : ℝ) - c =
      if s_bit then kleinDist m c s_bit G r else -(kleinDist m c s_bit G r) := by
    change ((encodeSignedInt s_bit (G * 2 ^ m + r.val) : ℤ) : ℝ) - c = _
    unfold encodeSignedInt kleinDist
    cases s_bit <;> simp <;> ring
  have hsq : (((pow2GeomIndex m (s_bit, G, r) : ℤ) : ℝ) - c) ^ 2 =
      (kleinDist m c s_bit G r) ^ 2 := by
    rw [hdist]; cases s_bit <;> simp
  rw [h2pow, hsq]
  have hrew : (1 / (4 * (2 : ℝ) ^ m)) * Real.exp (-(G : ℝ) * Real.log 2) *
      Real.exp (-(Real.pi * (kleinDist m c s_bit G r) ^ 2 / σ ^ 2 - (G : ℝ) * Real.log 2 +
        cMaxOf (alphaOf σ m))) =
      (1 / (4 * (2 : ℝ) ^ m)) *
        Real.exp (-Real.pi * (kleinDist m c s_bit G r) ^ 2 / σ ^ 2 - cMaxOf (alphaOf σ m)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrew, Real.exp_sub]
  field_simp [(Real.exp_pos _).ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']

theorem idealPAcc_eq {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    idealPAcc σ m c =
      (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) /
        (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m))) := by
  unfold idealPAcc
  simp_rw [idealAcceptWeight_eq hσ m hc0 hc1]
  rw [tsum_mul_left, (pow2GeomIndex m).tsum_eq (fun k : ℤ => gaussianRho1D σ ((k : ℝ) - c)),
    one_div_mul_eq_div]

theorem idealPAcc_pos {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < idealPAcc σ m c := by
  rw [idealPAcc_eq hσ m hc0 hc1]
  have hsum : Summable (fun k : ℤ => gaussianRho1D σ ((k : ℝ) - c)) := by
    simpa [sub_eq_add_neg] using summable_gaussianRho1D hσ (-c)
  have hmass_pos : 0 < ∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c) := by
    have h0 : 0 < gaussianRho1D σ (((0 : ℤ) : ℝ) - c) := Real.exp_pos _
    have hle := hsum.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    linarith
  exact div_pos hmass_pos (by positivity)

/-- **Exact 1D Discrete Gaussian Distribution Theorem (`pow2Geom_cks20_exact`):**
Conditioned on acceptance, the `Pow2-Geom(1/2)` + `CKS20`-Factored sampler outputs `k ∈ ℤ`
with exact probability `D_{ℤ - c, σ}(k) = exp(-π (k - c)² / σ²) / ρ_σ(ℤ - c)`. -/
theorem pow2Geom_cks20_exact {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℤ) :
    idealAcceptWeight σ m c ((pow2GeomIndex m).symm k) / idealPAcc σ m c =
      gaussianRho1D σ ((k : ℝ) - c) / (∑' j : ℤ, gaussianRho1D σ ((j : ℝ) - c)) := by
  rw [idealAcceptWeight_eq hσ m hc0 hc1, Equiv.apply_symm_apply, idealPAcc_eq hσ m hc0 hc1]
  have hD_pos : 0 < 4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m)) := by positivity
  rw [one_div_mul_eq_div, div_div_div_cancel_right₀ hD_pos.ne']

/-- Pure 4-line elementary monotonicity (ZERO calculus!):
`u ↦ u * exp((ln 2)² / u)` is non-decreasing for `u ≥ 1/2` (since `(ln 2)² < 1/2`). -/
private lemma u_mul_exp_mono {u₁ u₂ : ℝ} (hu₁ : 1 / 2 ≤ u₁) (hle : u₁ ≤ u₂) :
    u₁ * Real.exp ((Real.log 2) ^ 2 / u₁) ≤ u₂ * Real.exp ((Real.log 2) ^ 2 / u₂) := by
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  have ha_le : (Real.log 2) ^ 2 ≤ u₁ := by
    have h1 := Real.log_two_lt_d9
    have h0 := Real.log_two_gt_d9
    nlinarith
  have hlog : 1 - u₁ / u₂ ≤ Real.log (u₂ / u₁) := by
    have h1 := Real.add_one_le_exp (-Real.log (u₂ / u₁))
    rw [Real.exp_neg, Real.exp_log (div_pos hu₂_pos hu₁_pos), inv_div] at h1
    linarith
  have hdiff : (Real.log 2) ^ 2 / u₁ - (Real.log 2) ^ 2 / u₂ ≤ Real.log (u₂ / u₁) := by
    have hrew : (Real.log 2) ^ 2 / u₁ - (Real.log 2) ^ 2 / u₂ =
        ((Real.log 2) ^ 2 / u₁) * (1 - u₁ / u₂) := by
      field_simp [hu₁_pos.ne', hu₂_pos.ne']
    have hfrac_le : (Real.log 2) ^ 2 / u₁ ≤ 1 := (div_le_one hu₁_pos).mpr ha_le
    have h1m_nn : 0 ≤ 1 - u₁ / u₂ := sub_nonneg.mpr ((div_le_one hu₂_pos).mpr hle)
    calc (Real.log 2) ^ 2 / u₁ - (Real.log 2) ^ 2 / u₂
        = ((Real.log 2) ^ 2 / u₁) * (1 - u₁ / u₂) := hrew
      _ ≤ 1 * (1 - u₁ / u₂) := mul_le_mul_of_nonneg_right hfrac_le h1m_nn
      _ = 1 - u₁ / u₂ := one_mul _
      _ ≤ Real.log (u₂ / u₁) := hlog
  have hexp := Real.exp_le_exp.mpr hdiff
  rw [Real.exp_sub, Real.exp_log (div_pos hu₂_pos hu₁_pos),
    div_le_div_iff₀ (Real.exp_pos _) hu₁_pos] at hexp
  linarith

/-- Envelope constant `g(α) = √(2π) / (4 α exp(C_max(α)))` lies in `[392961/1000000, 54815/100000]`. -/
theorem envelope_factor_bounds {α : ℝ} (hα_lo : 1 / Real.sqrt 2 ≤ α) (hα_hi : α ≤ Real.sqrt 2) :
    (392961 / 1000000 : ℝ) ≤ Real.sqrt (2 * Real.pi) / (4 * α * Real.exp (cMaxOf α)) ∧
      Real.sqrt (2 * Real.pi) / (4 * α * Real.exp (cMaxOf α)) ≤ (54815 / 100000 : ℝ) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hα2_lo : (1 / 2 : ℝ) ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hα_lo 2
    rw [div_pow, one_pow, hsq2_sq] at h; exact h
  have hα2_hi : α ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ hα_pos.le hα_hi 2
    rw [hsq2_sq] at h; exact h
  -- Monotonicity of `α * exp(C_max(α)) = √(α² * exp((ln 2)² / α²))` on `α² ∈ [1/2, 2]`!
  have hprod_sq : ∀ x : ℝ, 0 < x →
      (x * Real.exp (cMaxOf x)) ^ 2 = x ^ 2 * Real.exp ((Real.log 2) ^ 2 / x ^ 2) := by
    intro x hx
    unfold cMaxOf
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hden_le : α * Real.exp (cMaxOf α) ≤ Real.sqrt 2 * Real.exp ((Real.log 2) ^ 2 / 4) := by
    have hmono := u_mul_exp_mono hα2_lo hα2_hi
    have hsq : (α * Real.exp (cMaxOf α)) ^ 2 ≤
        (Real.sqrt 2 * Real.exp ((Real.log 2) ^ 2 / 4)) ^ 2 := by
      rw [hprod_sq α hα_pos, mul_pow, hsq2_sq, ← Real.exp_nat_mul]
      have hrew : (2 : ℕ) * ((Real.log 2) ^ 2 / 4) = (Real.log 2) ^ 2 / 2 := by push_cast; ring
      rw [hrew]; exact hmono
    nlinarith [mul_pos hα_pos (Real.exp_pos (cMaxOf α)),
      mul_pos hsq2_pos (Real.exp_pos ((Real.log 2) ^ 2 / 4))]
  have hden_ge : (1 / Real.sqrt 2) * Real.exp ((Real.log 2) ^ 2) ≤ α * Real.exp (cMaxOf α) := by
    have hmono := u_mul_exp_mono (le_refl (1 / 2 : ℝ)) hα2_lo
    have hsq : ((1 / Real.sqrt 2) * Real.exp ((Real.log 2) ^ 2)) ^ 2 ≤
        (α * Real.exp (cMaxOf α)) ^ 2 := by
      rw [hprod_sq α hα_pos, mul_pow, div_pow, one_pow, hsq2_sq, ← Real.exp_nat_mul]
      have hrew : (2 : ℕ) * (Real.log 2) ^ 2 = (Real.log 2) ^ 2 / (1 / 2) := by push_cast; ring
      rw [hrew]; exact hmono
    nlinarith [mul_pos hα_pos (Real.exp_pos (cMaxOf α)),
      mul_pos (one_div_pos.mpr hsq2_pos) (Real.exp_pos ((Real.log 2) ^ 2))]
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  constructor
  · -- Lower bound: `√π / (4 exp((ln 2)² / 4)) ≥ 392961 / 1000000`
    have hx_le : (Real.log 2) ^ 2 / 4 ≤ 120114 / 1000000 := by nlinarith
    have hexp_le : Real.exp ((Real.log 2) ^ 2 / 4) ≤ 1127626 / 1000000 := by
      have h1 : Real.exp ((Real.log 2) ^ 2 / 4) ≤ Real.exp (120114 / 1000000) :=
        Real.exp_le_exp.mpr hx_le
      have h2 := Real.exp_bound' (x := (120114 / 1000000 : ℝ)) (by norm_num) (by norm_num)
        (n := 5) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      linarith
    have hsqrt_pi_lo : (1772453 / 1000000 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; norm_num; linarith
    have hden_pos : 0 < 4 * α * Real.exp (cMaxOf α) := by positivity
    rw [le_div_iff₀ hden_pos, hsqrt2pi]
    have h4 : 4 * α * Real.exp (cMaxOf α) ≤
        4 * Real.sqrt 2 * (1127626 / 1000000 : ℝ) := by
      have h1 : 4 * (α * Real.exp (cMaxOf α)) ≤
          4 * (Real.sqrt 2 * Real.exp ((Real.log 2) ^ 2 / 4)) := by linarith
      have h2 : 4 * (Real.sqrt 2 * Real.exp ((Real.log 2) ^ 2 / 4)) ≤
          4 * (Real.sqrt 2 * (1127626 / 1000000 : ℝ)) := by nlinarith
      linarith
    nlinarith
  · -- Upper bound: `√π / (2 exp((ln 2)²)) ≤ 54815 / 100000`
    have hy_ge : (480452 / 1000000 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
    have hexp_ge : (1616780 / 1000000 : ℝ) ≤ Real.exp ((Real.log 2) ^ 2) := by
      have h1 : Real.exp (120113 / 250000) ≤ Real.exp ((Real.log 2) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := Real.sum_le_exp_of_nonneg (x := (120113 / 250000 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      linarith
    have hsqrt_pi_hi : Real.sqrt Real.pi ≤ (1772454 / 1000000 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
    have hden_pos : 0 < 4 * α * Real.exp (cMaxOf α) := by positivity
    rw [div_le_iff₀ hden_pos, hsqrt2pi]
    have h4 : 2 * Real.sqrt 2 * (1616780 / 1000000 : ℝ) ≤
        4 * α * Real.exp (cMaxOf α) := by
      have h1 : 4 * ((1 / Real.sqrt 2) * Real.exp ((Real.log 2) ^ 2)) =
          2 * Real.sqrt 2 * Real.exp ((Real.log 2) ^ 2) := by
        field_simp [hsq2_pos.ne']; nlinarith [hsq2_sq]
      nlinarith
    nlinarith

/-- Smoothing parameter `δ_σ = 2 exp(-π σ²) / (1 - exp(-π σ²))` satisfies `δ_σ ≤ 2 * 10⁻⁷` for `σ ≥ 2.3`. -/
theorem delta_smooth_le_of_cK {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ) :
    2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) ≤ 2 / 10 ^ 7 := by
  have hpi := Real.pi_gt_d2
  have harg : (166 / 10 : ℝ) ≤ Real.pi * σ ^ 2 := by nlinarith
  have hexp_le : Real.exp (-Real.pi * σ ^ 2) ≤ (1 / 10 ^ 7 : ℝ) := by
    have h1 : Real.exp (-Real.pi * σ ^ 2) ≤ Real.exp (-166 / 10) :=
      Real.exp_le_exp.mpr (by linarith)
    -- `exp(16.6) = exp(1)^16 * exp(0.6) ≥ 2.718^16 * 1.6 > 10^7`
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have he16 : (2718 / 1000 : ℝ) ^ 16 ≤ Real.exp 16 := by
      have h := pow_le_pow_left₀ (by norm_num) he1 16
      rw [← Real.exp_nat_mul] at h; simpa using h
    have he06 : (16 / 10 : ℝ) ≤ Real.exp (6 / 10) := by
      linarith [Real.add_one_le_exp (6 / 10 : ℝ)]
    have hprod : (10 ^ 7 : ℝ) ≤ Real.exp (166 / 10) := by
      have hadd : Real.exp (166 / 10) = Real.exp 16 * Real.exp (6 / 10) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hadd]
      have hnum : (10 ^ 7 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 16 * (16 / 10) := by norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2718 / 1000) 16]
    have hinv : Real.exp (-166 / 10) ≤ 1 / (10 ^ 7 : ℝ) := by
      rw [show (-166 / 10 : ℝ) = -(166 / 10) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hprod
    linarith
  have hden_ge : (9999999 / 10000000 : ℝ) ≤ 1 - Real.exp (-Real.pi * σ ^ 2) := by linarith
  have hden_pos : 0 < 1 - Real.exp (-Real.pi * σ ^ 2) := by linarith
  -- Actually `exp(-16.6) < 6.2e-8`, refine to `9/10^8` so `2 * 9e-8 / 0.9999999 < 2e-7`!
  have hexp_tight : Real.exp (-Real.pi * σ ^ 2) ≤ (9 / 10 ^ 8 : ℝ) := by
    have h1 : Real.exp (-Real.pi * σ ^ 2) ≤ Real.exp (-166 / 10) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have he16 : (2718 / 1000 : ℝ) ^ 16 ≤ Real.exp 16 := by
      have h := pow_le_pow_left₀ (by norm_num) he1 16
      rw [← Real.exp_nat_mul] at h; simpa using h
    have he06 : (16 / 10 : ℝ) ≤ Real.exp (6 / 10) := by
      linarith [Real.add_one_le_exp (6 / 10 : ℝ)]
    have hprod : (10 ^ 8 / 9 : ℝ) ≤ Real.exp (166 / 10) := by
      have hadd : Real.exp (166 / 10) = Real.exp 16 * Real.exp (6 / 10) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hadd]
      have hnum : (10 ^ 8 / 9 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 16 * (16 / 10) := by norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2718 / 1000) 16]
    have hinv : Real.exp (-166 / 10) ≤ 9 / (10 ^ 8 : ℝ) := by
      rw [show (-166 / 10 : ℝ) = -(166 / 10) by ring, Real.exp_neg,
        show (9 / (10 ^ 8 : ℝ)) = (10 ^ 8 / 9 : ℝ)⁻¹ by ring]
      exact inv_anti₀ (by positivity) hprod
    linarith
  rw [div_le_iff₀ hden_pos]
  linarith

/-- **Acceptance Probability Bounds (`p_acc ∈ [39296/100000, 5482/10000] ⊆ [3929/10000, 5482/10000]`):** -/
theorem pow2Geom_p_acc_bounds {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ) (m : ℕ)
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ m) (hα_hi : alphaOf σ m ≤ Real.sqrt 2)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (39296 / 100000 : ℝ) ≤ idealPAcc σ m c ∧ idealPAcc σ m c ≤ (5482 / 10000 : ℝ) := by
  have hσ_pos : 0 < σ := by linarith
  have hsm := smoothing_1D_bounds hσ_pos (-c)
  dsimp only at hsm
  have hsm' : σ * (1 - 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))) ≤
      (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) ∧
      (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) ≤
      σ * (1 + 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))) := by
    simpa [sub_eq_add_neg] using hsm
  have hδ := delta_smooth_le_of_cK hσ
  have hδ_nn : 0 ≤ 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) := by
    have hr : Real.exp (-Real.pi * σ ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ_pos])
    exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)
  have hmass_lo : σ * (1 - 2 / 10 ^ 7) ≤ ∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c) := by
    nlinarith [hsm'.1]
  have hmass_hi : (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) ≤ σ * (1 + 2 / 10 ^ 7) := by
    nlinarith [hsm'.2]
  have hsig_div : σ / (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m))) =
      Real.sqrt (2 * Real.pi) / (4 * alphaOf σ m * Real.exp (cMaxOf (alphaOf σ m))) := by
    unfold alphaOf tauOfSigma
    have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
    field_simp [hσ_pos.ne', hsq.ne', (Real.exp_pos _).ne',
      (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  obtain ⟨hg_lo, hg_hi⟩ := envelope_factor_bounds hα_lo hα_hi
  rw [idealPAcc_eq hσ_pos m hc0 hc1]
  have hden_pos : 0 < 4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m)) := by positivity
  constructor
  · have h1 : (1 - 2 / 10 ^ 7 : ℝ) * (σ / (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m)))) ≤
        (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) /
          (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m))) := by
      rw [mul_div_assoc', mul_comm (1 - 2 / 10 ^ 7 : ℝ) σ]
      exact div_le_div_of_nonneg_right hmass_lo hden_pos.le
    rw [hsig_div] at h1
    nlinarith
  · have h1 : (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c)) /
          (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m))) ≤
        (1 + 2 / 10 ^ 7 : ℝ) * (σ / (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m)))) := by
      rw [mul_div_assoc', mul_comm (1 + 2 / 10 ^ 7 : ℝ) σ]
      exact div_le_div_of_nonneg_right hmass_hi hden_pos.le
    rw [hsig_div] at h1
    nlinarith

/-! ## Section 3: Exact `B2 + S10` Fixed-Point Quantization (`P = 126`, `46`-bit `c_fp`) -/

/-- **`S10` Single-`uint64` `d_fp` Bound:**
For `m_j ≤ 13`, `G ≤ 23`, `r < 2^{m_j}`, `c_fp < 2^{46}`, and either `s_bit`:
`y < 2^{18}` AND `d_fp = y * 2^{46} + (if s_bit then 2^{46} - c_fp else c_fp) < 2^{64}`
(including the `c_fp = 0, s_bit = true` corner `d_fp ≤ 3 * 2^{62} < 2^{64}`!). -/
theorem klein1D_d_fp_lt_two_pow_64 {m_j G r c_fp : ℕ}
    (hm : m_j ≤ 13) (hG : G ≤ 23) (hr : r < 2 ^ m_j) (hc : c_fp < 2 ^ 46) (s_bit : Bool) :
    let y := G * 2 ^ m_j + r
    let d_fp := y * 2 ^ 46 + (if s_bit then 2 ^ 46 - c_fp else c_fp)
    y < 2 ^ 18 ∧ d_fp < 2 ^ 64 := by
  intro y d_fp
  have h2m : 2 ^ m_j ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) hm
  have hG23 : G * 2 ^ m_j ≤ 23 * 2 ^ 13 := Nat.mul_le_mul hG h2m
  have hy_le : y ≤ 24 * 2 ^ 13 - 1 := by
    dsimp only [y]; omega
  have hy_lt : y < 2 ^ 18 := by omega
  refine ⟨hy_lt, ?_⟩
  dsimp only [d_fp]
  cases s_bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **`B2` Center Accumulation Error (`P = 126` 2-limb `M_{Klein}`, `46`-bit `c_fp`):**
For `d ≤ 65`, `|M_{i}/2^{126} - μ_i| ≤ 2^{-127}`, `|z_i| < 2^{62}`:
splitting `acc = -∑_{i > j} M_i * z_i` into `z_base = acc / 2^{126}` and
`c_fp = (acc % 2^{126}) / 2^{80}` gives `0 ≤ c_fp < 2^{46}` and
`|z_base + c_fp / 2^{46} - (-∑_{i > j} μ_i z_i)| ≤ 65 * 2^{-65} + 2^{-46}`. -/
theorem klein1D_center_error {d : ℕ} (hd : d ≤ 65) (j : Fin d)
    (M_col : Fin d → ℤ) (mu_col : Fin d → ℝ) (z : Fin d → ℤ)
    (hM : ∀ i : Fin d, j < i → |((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i| ≤ (2 : ℝ) ^ (-127 : ℤ))
    (hz : ∀ i : Fin d, j < i → |(z i : ℝ)| ≤ (2 : ℝ) ^ 62) :
    let S := Finset.univ.filter (fun i : Fin d => j < i)
    let acc : ℤ := -(∑ i ∈ S, M_col i * z i)
    let z_base : ℤ := acc / (2 : ℤ) ^ 126
    let rem : ℤ := acc % (2 : ℤ) ^ 126
    let c_fp : ℤ := rem / (2 : ℤ) ^ 80
    0 ≤ c_fp ∧ c_fp < 2 ^ 46 ∧
      |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))| ≤
        65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) := by
  intro S acc z_base rem c_fp
  have h126_pos : (0 : ℤ) < (2 : ℤ) ^ 126 := by positivity
  have h80_pos : (0 : ℤ) < (2 : ℤ) ^ 80 := by positivity
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg acc h126_pos.ne'
  have hrem_lt : rem < (2 : ℤ) ^ 126 := Int.emod_lt_of_pos acc h126_pos
  have hc_nn : 0 ≤ c_fp := Int.ediv_nonneg hrem_nn h80_pos.le
  have hc_lt : c_fp < 2 ^ 46 := by
    have hmul : (2 : ℤ) ^ 80 * (2 : ℤ) ^ 46 = (2 : ℤ) ^ 126 := by norm_num
    exact (Int.ediv_lt_iff_lt_mul h80_pos).mpr (by rw [mul_comm, hmul]; exact hrem_lt)
  refine ⟨hc_nn, hc_lt, ?_⟩
  -- Truncation error: |(z_base + c_fp/2^46) - acc/2^126| < 2^{-46}
  have hacc_split : acc = (2 : ℤ) ^ 126 * z_base + rem := (Int.mul_ediv_add_emod acc _).symm
  have hrem_split : rem = (2 : ℤ) ^ 80 * c_fp + rem % (2 : ℤ) ^ 80 :=
    (Int.mul_ediv_add_emod rem _).symm
  have hlow_nn : 0 ≤ rem % (2 : ℤ) ^ 80 := Int.emod_nonneg rem h80_pos.ne'
  have hlow_lt : rem % (2 : ℤ) ^ 80 < (2 : ℤ) ^ 80 := Int.emod_lt_of_pos rem h80_pos
  have htrunc : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126| ≤
      (2 : ℝ) ^ (-46 : ℤ) := by
    have hdiff : ((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126 =
        -((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) / (2 : ℝ) ^ 126 := by
      have hcast : (acc : ℝ) = (2 : ℝ) ^ 126 * (z_base : ℝ) +
          (2 : ℝ) ^ 80 * (c_fp : ℝ) + ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) := by
        have h1 : acc = (2 : ℤ) ^ 126 * z_base + (2 : ℤ) ^ 80 * c_fp + rem % (2 : ℤ) ^ 80 := by
          linarith
        exact_mod_cast h1
      rw [hcast]
      field_simp [(by positivity : (2 : ℝ) ^ 126 ≠ 0), (by positivity : (2 : ℝ) ^ 46 ≠ 0)]
      norm_num
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by exact_mod_cast hlow_nn),
      abs_of_pos (by positivity)]
    have hlow_r : ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) ≤ (2 : ℝ) ^ 80 := by
      exact_mod_cast hlow_lt.le
    calc ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) / (2 : ℝ) ^ 126
        ≤ (2 : ℝ) ^ 80 / (2 : ℝ) ^ 126 := div_le_div_of_nonneg_right hlow_r (by positivity)
      _ = (2 : ℝ) ^ (-46 : ℤ) := by norm_num
  -- Matrix error: |acc / 2^126 - (-∑ μ_i z_i)| ≤ 65 * 2^{-65}
  have hmat : |(acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) := by
    have hrew : (acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ))) =
        -(∑ i ∈ S, (((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i) * (z i : ℝ)) := by
      have hcast : (acc : ℝ) = -(∑ i ∈ S, (M_col i : ℝ) * (z i : ℝ)) := by
        dsimp only [acc]; push_cast; rfl
      rw [hcast, neg_div, Finset.sum_div, sub_neg_eq_add, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, abs_neg]
    have htri := Finset.abs_sum_le_sum_abs
      (fun i => (((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i) * (z i : ℝ)) S
    have hterm : ∀ i ∈ S,
        |(((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i) * (z i : ℝ)| ≤ (2 : ℝ) ^ (-65 : ℤ) := by
      intro i hi
      have hji : j < i := (Finset.mem_filter.mp hi).2
      rw [abs_mul]
      calc |((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i| * |(z i : ℝ)|
          ≤ (2 : ℝ) ^ (-127 : ℤ) * (2 : ℝ) ^ 62 :=
            mul_le_mul (hM i hji) (hz i hji) (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-65 : ℤ) := by norm_num
    have hcard : (S.card : ℝ) ≤ 65 := by
      have hc1 : S.card ≤ d := by
        calc S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
          _ = d := Finset.card_fin d
      exact_mod_cast le_trans hc1 hd
    calc |∑ i ∈ S, (((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i) * (z i : ℝ)|
        ≤ ∑ i ∈ S, |(((M_col i : ℝ) / (2 : ℝ) ^ 126) - mu_col i) * (z i : ℝ)| := htri
      _ ≤ ∑ _i ∈ S, (2 : ℝ) ^ (-65 : ℤ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-65 : ℤ) := by simp
      _ ≤ 65 * (2 : ℝ) ^ (-65 : ℤ) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsplit_tri :
      ((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (-(∑ i ∈ S, mu_col i * (z i : ℝ))) =
      (((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126) +
      ((acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))) := by ring
  rw [hsplit_tri]
  calc _ ≤ |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126| +
          |(acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ (-46 : ℤ) + 65 * (2 : ℝ) ^ (-65 : ℤ) := add_le_add htrunc hmat
    _ = 65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) := add_comm _ _

/-- Fixed-point exponent computed in RV64IM (`E_hat = E_fp / 2^64`). -/
noncomputable def quantExp (σ : ℝ) (m_j : ℕ) (cMax_fp : ℕ) (c_fp : ℕ)
    (s_bit : Bool) (G : ℕ) (r : Fin (2 ^ m_j)) : ℝ :=
  let y : ℕ := G * 2 ^ m_j + r.val
  let d_fp : ℕ := y * 2 ^ 46 + (if s_bit then 2 ^ 46 - c_fp else c_fp)
  let inv_sig2_fp : ℕ := Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)
  let ln2_fp : ℕ := Nat.floor (Real.log 2 * (2 : ℝ) ^ 64)
  let term1_fp : ℕ := (d_fp * d_fp * inv_sig2_fp) / 2 ^ 132
  ((term1_fp : ℝ) - (G : ℝ) * (ln2_fp : ℝ) + (cMax_fp : ℝ)) / (2 : ℝ) ^ 64

/-- **Pure Arithmetic Fixed-Point Error Around Rounded Center `ĉ` (`< 2^{-56}`):**
Compares `quantExp` to `idealExp` evaluated at the rounded fractional center `c_frac = c_fp / 2^46`.
This tight `2^{-56}` bound lets `KleinND` normalize around `ĉ` without losing a factor of 2 on `2^{-40}`! -/
theorem klein1D_arith_error_lt_two_neg56 {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {m_j G c_fp cMax_fp : ℕ} (hm : m_j ≤ 13) (hG : G ≤ 23) (hc : c_fp < 2 ^ 46)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) ≤ cMax_fp)
    (hcMax_hi : cMax_fp ≤ Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) + 3)
    (s_bit : Bool) (r : Fin (2 ^ m_j)) :
    |quantExp σ m_j cMax_fp c_fp s_bit G r -
      idealExp σ m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r| < (2 : ℝ) ^ (-56 : ℤ) := by
  have hσ_pos : 0 < σ := by linarith
  set y : ℕ := G * 2 ^ m_j + r.val
  set d_fp : ℕ := y * 2 ^ 46 + (if s_bit then 2 ^ 46 - c_fp else c_fp)
  set inv_sig2_fp : ℕ := Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)
  set ln2_fp : ℕ := Nat.floor (Real.log 2 * (2 : ℝ) ^ 64)
  set term1_fp : ℕ := (d_fp * d_fp * inv_sig2_fp) / 2 ^ 132
  have hd_fp_lt : d_fp < 2 ^ 64 := (klein1D_d_fp_lt_two_pow_64 hm hG r.isLt hc s_bit).2
  have hd_eq : (d_fp : ℝ) / (2 : ℝ) ^ 46 =
      kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r := by
    dsimp only [d_fp, y]
    unfold kleinDist
    cases s_bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0)]
      norm_num
    · simp only [↓reduceIte]
      have hcle : c_fp ≤ 2 ^ 46 := hc.le
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hcle]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0)]
      norm_num
  have hd_lt_18 : (d_fp : ℝ) / (2 : ℝ) ^ 46 < (2 : ℝ) ^ 18 := by
    have h1 : (d_fp : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast hd_fp_lt
    rw [div_lt_iff₀ (by positivity)]
    calc (d_fp : ℝ) < (2 : ℝ) ^ 64 := h1
      _ = (2 : ℝ) ^ 18 * (2 : ℝ) ^ 46 := by norm_num
  have hd_nn : 0 ≤ (d_fp : ℝ) / (2 : ℝ) ^ 46 := by positivity
  -- Bound 1: |term1_fp / 2^64 - π d^2 / σ^2| < 2^{-64} + 2^{-68}
  have hinv_le : (inv_sig2_fp : ℝ) ≤ (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 :=
    Nat.floor_le (by positivity)
  have hinv_gt : (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 - 1 < (inv_sig2_fp : ℝ) := by
    have h := Nat.lt_floor_add_one ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)
    change (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 < (inv_sig2_fp : ℝ) + 1 at h
    linarith
  have hdiv_le : (term1_fp : ℝ) ≤ ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132 := by
    have h1 : term1_fp * 2 ^ 132 ≤ d_fp * d_fp * inv_sig2_fp := Nat.div_mul_le_self _ _
    have h2 : (term1_fp : ℝ) * (2 : ℝ) ^ 132 ≤ (d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ) := by
      have hcast : ((term1_fp * 2 ^ 132 : ℕ) : ℝ) ≤ ((d_fp * d_fp * inv_sig2_fp : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at hcast; linarith
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hdiv_gt : ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132 - 1 < (term1_fp : ℝ) := by
    have h1 : d_fp * d_fp * inv_sig2_fp < (term1_fp + 1) * 2 ^ 132 := by
      have hrem := Nat.mod_lt (d_fp * d_fp * inv_sig2_fp) (by positivity : 0 < 2 ^ 132)
      have hdm : 2 ^ 132 * term1_fp + d_fp * d_fp * inv_sig2_fp % 2 ^ 132 = d_fp * d_fp * inv_sig2_fp :=
        Nat.div_add_mod _ _
      omega
    have h2 : (d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ) < ((term1_fp : ℝ) + 1) * (2 : ℝ) ^ 132 := by
      have hcast : ((d_fp * d_fp * inv_sig2_fp : ℕ) : ℝ) < (((term1_fp + 1) * 2 ^ 132 : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at hcast; linarith
    have h3 : ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132 < (term1_fp : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  have hterm1_err : |(term1_fp : ℝ) / (2 : ℝ) ^ 64 -
      Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2| ≤
      (2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-68 : ℤ) := by
    rw [← hd_eq]
    have hexact_eq : Real.pi * ((d_fp : ℝ) / (2 : ℝ) ^ 46) ^ 2 / σ ^ 2 =
        ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 196 := by
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0), hσ_pos.ne']
    have hd2_lt : (d_fp : ℝ) ^ 2 < (2 : ℝ) ^ 128 := by
      have h1 : (d_fp : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast hd_fp_lt
      calc (d_fp : ℝ) ^ 2 < ((2 : ℝ) ^ 64) ^ 2 := by nlinarith
        _ = (2 : ℝ) ^ 128 := by norm_num
    rw [hexact_eq, abs_le]
    have hup : (term1_fp : ℝ) / (2 : ℝ) ^ 64 ≤
        ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 196 := by
      calc (term1_fp : ℝ) / (2 : ℝ) ^ 64
          ≤ ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ) / (2 : ℝ) ^ 132) / (2 : ℝ) ^ 64 :=
            div_le_div_of_nonneg_right hdiv_le (by positivity)
        _ = ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 196 := by
            rw [div_div]; norm_num
        _ ≤ ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 196 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)) (by positivity)
    have hlo : ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 196 -
        ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-68 : ℤ)) ≤ (term1_fp : ℝ) / (2 : ℝ) ^ 64 := by
      have h1 : ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 196 - (2 : ℝ) ^ (-64 : ℤ) ≤
          (term1_fp : ℝ) / (2 : ℝ) ^ 64 := by
        have h := div_le_div_of_nonneg_right hdiv_gt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 64)
        rw [sub_div, div_div] at h
        have hpow1 : (2 : ℝ) ^ 132 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 196 := by norm_num
        have hpow2 : (1 : ℝ) / (2 : ℝ) ^ 64 = (2 : ℝ) ^ (-64 : ℤ) := by norm_num
        rw [hpow1, hpow2] at h; exact h
      have h2 : ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 196 -
          ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 196 ≤ (2 : ℝ) ^ (-68 : ℤ) := by
        rw [← sub_div, ← mul_sub]
        have hsub : (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 - (inv_sig2_fp : ℝ) ≤ 1 := by linarith
        calc (d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 - (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 196
            ≤ (2 : ℝ) ^ 128 * 1 / (2 : ℝ) ^ 196 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul hd2_lt.le hsub (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (-68 : ℤ) := by norm_num
      linarith
    constructor <;> linarith
  -- Bound 2: |G * ln2_fp / 2^64 - G * ln 2| ≤ 23 * 2^{-64}
  have hln2_err : |(G : ℝ) * (ln2_fp : ℝ) / (2 : ℝ) ^ 64 - (G : ℝ) * Real.log 2| ≤
      23 * (2 : ℝ) ^ (-64 : ℤ) := by
    have hfl_le : (ln2_fp : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ 64 :=
      Nat.floor_le (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
    have hfl_gt : Real.log 2 * (2 : ℝ) ^ 64 - 1 < (ln2_fp : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log 2 * (2 : ℝ) ^ 64); linarith
    have hG_r : (G : ℝ) ≤ 23 := by exact_mod_cast hG
    have hrew : (G : ℝ) * (ln2_fp : ℝ) / (2 : ℝ) ^ 64 - (G : ℝ) * Real.log 2 =
        -((G : ℝ) * (Real.log 2 * (2 : ℝ) ^ 64 - (ln2_fp : ℝ)) / (2 : ℝ) ^ 64) := by
      field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0)]; ring
    rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg G) (by linarith)) (by positivity))]
    calc (G : ℝ) * (Real.log 2 * (2 : ℝ) ^ 64 - (ln2_fp : ℝ)) / (2 : ℝ) ^ 64
        ≤ 23 * 1 / (2 : ℝ) ^ 64 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hG_r (by linarith) (by linarith) (by norm_num)
      _ = 23 * (2 : ℝ) ^ (-64 : ℤ) := by norm_num
  -- Bound 3: |cMax_fp / 2^64 - C_max| ≤ 4 * 2^{-64}
  have hcMax_err : |(cMax_fp : ℝ) / (2 : ℝ) ^ 64 - cMaxOf (alphaOf σ m_j)| ≤
      4 * (2 : ℝ) ^ (-64 : ℤ) := by
    have hceil_ge : cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64 ≤
        (Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) : ℝ) <
        cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64 + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by unfold cMaxOf; positivity) (by positivity))
    have hc_lo_r : cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64 ≤ (cMax_fp : ℝ) :=
      le_trans hceil_ge (by exact_mod_cast hcMax_lo)
    have hc_hi_r : (cMax_fp : ℝ) ≤ cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64 + 4 := by
      have h1 : (cMax_fp : ℝ) ≤ (Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) : ℝ) + 3 := by
        exact_mod_cast hcMax_hi
      linarith
    have hrew : (cMax_fp : ℝ) / (2 : ℝ) ^ 64 - cMaxOf (alphaOf σ m_j) =
        ((cMax_fp : ℝ) - cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) / (2 : ℝ) ^ 64 := by
      field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0)]
    rw [hrew, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    calc ((cMax_fp : ℝ) - cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) / (2 : ℝ) ^ 64
        ≤ 4 / (2 : ℝ) ^ 64 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * (2 : ℝ) ^ (-64 : ℤ) := by norm_num
  -- Combine all 3 rounding terms: (1 + 1/16 + 23 + 4) * 2^{-64} = 28.0625 * 2^{-64} < 2^{-56}!
  have hsplit : quantExp σ m_j cMax_fp c_fp s_bit G r -
      idealExp σ m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r =
      ((term1_fp : ℝ) / (2 : ℝ) ^ 64 -
        Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2) -
      ((G : ℝ) * (ln2_fp : ℝ) / (2 : ℝ) ^ 64 - (G : ℝ) * Real.log 2) +
      ((cMax_fp : ℝ) / (2 : ℝ) ^ 64 - cMaxOf (alphaOf σ m_j)) := by
    unfold quantExp idealExp
    dsimp only [y, d_fp, inv_sig2_fp, ln2_fp, term1_fp]
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((term1_fp : ℝ) / (2 : ℝ) ^ 64 -
      Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2) -
      ((G : ℝ) * (ln2_fp : ℝ) / (2 : ℝ) ^ 64 - (G : ℝ) * Real.log 2))
    ((cMax_fp : ℝ) / (2 : ℝ) ^ 64 - cMaxOf (alphaOf σ m_j))
  have htri2 := abs_sub
    ((term1_fp : ℝ) / (2 : ℝ) ^ 64 -
      Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2)
    ((G : ℝ) * (ln2_fp : ℝ) / (2 : ℝ) ^ 64 - (G : ℝ) * Real.log 2)
  have hnum : ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-68 : ℤ)) + 23 * (2 : ℝ) ^ (-64 : ℤ) +
      4 * (2 : ℝ) ^ (-64 : ℤ) < (2 : ℝ) ^ (-56 : ℤ) := by norm_num
  linarith

/-- **Non-underflow of integer `E_fp`:** when `cMax_fp ≥ ⌈C_max · 2^64⌉ + 2`,
`G * ln2_fp ≤ term1_fp + cMax_fp` holds unconditionally (zero unsigned underflow in RV64IM!). -/
theorem klein1D_E_fp_nonneg {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {m_j G c_fp cMax_fp : ℕ} (hm : m_j ≤ 13) (hG : G ≤ 23) (hc : c_fp < 2 ^ 46)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) + 2 ≤ cMax_fp)
    (s_bit : Bool) (r : Fin (2 ^ m_j)) :
    let y := G * 2 ^ m_j + r.val
    let d_fp := y * 2 ^ 46 + (if s_bit then 2 ^ 46 - c_fp else c_fp)
    let inv_sig2_fp := Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)
    let ln2_fp := Nat.floor (Real.log 2 * (2 : ℝ) ^ 64)
    let term1_fp := (d_fp * d_fp * inv_sig2_fp) / 2 ^ 132
    G * ln2_fp ≤ term1_fp + cMax_fp := by
  intro y d_fp inv_sig2_fp ln2_fp term1_fp
  have hσ_pos : 0 < σ := by linarith
  have hc0 : (0 : ℝ) ≤ (c_fp : ℝ) / (2 : ℝ) ^ 46 := by positivity
  have hc1 : (c_fp : ℝ) / (2 : ℝ) ^ 46 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hc.le
  have hE_nn := pow2Geom_E_nonneg hσ_pos m_j hc0 hc1 s_bit G r
  have hd_fp_lt : d_fp < 2 ^ 64 := (klein1D_d_fp_lt_two_pow_64 hm hG r.isLt hc s_bit).2
  have hd_eq : (d_fp : ℝ) / (2 : ℝ) ^ 46 =
      kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r := by
    dsimp only [d_fp, y]; unfold kleinDist
    cases s_bit
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0)]; norm_num
    · simp only [↓reduceIte]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc.le]; push_cast
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0)]; norm_num
  have hinv_le : (inv_sig2_fp : ℝ) ≤ (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 :=
    Nat.floor_le (by positivity)
  have hinv_gt : (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 - 1 < (inv_sig2_fp : ℝ) := by
    have h := Nat.lt_floor_add_one ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)
    change (Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 < (inv_sig2_fp : ℝ) + 1 at h
    linarith
  have hdiv_gt : ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132 - 1 < (term1_fp : ℝ) := by
    have h1 : d_fp * d_fp * inv_sig2_fp < (term1_fp + 1) * 2 ^ 132 := by
      have hrem := Nat.mod_lt (d_fp * d_fp * inv_sig2_fp) (by positivity : 0 < 2 ^ 132)
      have hdm : 2 ^ 132 * term1_fp + d_fp * d_fp * inv_sig2_fp % 2 ^ 132 = d_fp * d_fp * inv_sig2_fp :=
        Nat.div_add_mod _ _
      omega
    have h2 : (d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ) < ((term1_fp : ℝ) + 1) * (2 : ℝ) ^ 132 := by
      have hcast : ((d_fp * d_fp * inv_sig2_fp : ℕ) : ℝ) < (((term1_fp + 1) * 2 ^ 132 : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at hcast; linarith
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 132)).mpr h2
    linarith
  have hd2_lt : (d_fp : ℝ) ^ 2 < (2 : ℝ) ^ 128 := by
    have h1 : (d_fp : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast hd_fp_lt
    calc (d_fp : ℝ) ^ 2 < ((2 : ℝ) ^ 64) ^ 2 := by nlinarith
      _ = (2 : ℝ) ^ 128 := by norm_num
  have hterm1_ge : Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2 *
      (2 : ℝ) ^ 64 - 2 < (term1_fp : ℝ) := by
    rw [← hd_eq]
    have hex : Real.pi * ((d_fp : ℝ) / (2 : ℝ) ^ 46) ^ 2 / σ ^ 2 * (2 : ℝ) ^ 64 =
        ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 132 := by
      field_simp [(by positivity : (2 : ℝ) ^ 46 ≠ 0), hσ_pos.ne']
    rw [hex]
    have hgap : ((d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104)) / (2 : ℝ) ^ 132 -
        ((d_fp : ℝ) ^ 2 * (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132 < 1 := by
      rw [← sub_div, ← mul_sub]
      calc (d_fp : ℝ) ^ 2 * ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104 - (inv_sig2_fp : ℝ)) / (2 : ℝ) ^ 132
          ≤ (2 : ℝ) ^ 128 * 1 / (2 : ℝ) ^ 132 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hd2_lt.le (by linarith) (by linarith) (by positivity)
        _ < 1 := by norm_num
    linarith
  have hln2_le : (G : ℝ) * (ln2_fp : ℝ) ≤ (G : ℝ) * Real.log 2 * (2 : ℝ) ^ 64 := by
    have hfl := Nat.floor_le (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 64))
    nlinarith [Nat.cast_nonneg (α := ℝ) G]
  have hcMax_ge : cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64 + 2 ≤ (cMax_fp : ℝ) := by
    have h1 := Nat.le_ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64)
    have h2 : (Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) : ℝ) + 2 ≤ (cMax_fp : ℝ) := by
      exact_mod_cast hcMax_lo
    linarith
  have hreal : ((G * ln2_fp : ℕ) : ℝ) ≤ ((term1_fp + cMax_fp : ℕ) : ℝ) := by
    push_cast
    unfold idealExp at hE_nn
    have hE2 : 0 ≤ (Real.pi * (kleinDist m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) s_bit G r) ^ 2 / σ ^ 2 -
        (G : ℝ) * Real.log 2 + cMaxOf (alphaOf σ m_j)) * (2 : ℝ) ^ 64 := by positivity
    linarith
  exact_mod_cast hreal

/-- **Total Quantization Error `|Ê - E_exact| ≤ (58/100) * 2^{-40} < 2^{-40}` (`B2 + S10`):**
Under `P = 126` `M_{Klein}`, `46`-bit `c_fp`, `m_j ≤ 13`, `G ≤ 23`, `σ ≥ 2.3`, `α ∈ [1/√2, √2]`,
and `|ĉ - c_exact| ≤ 65 * 2^{-65} + 2^{-46}`! -/
theorem klein1D_quant_error_lt_two_neg40 {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {m_j G c_fp cMax_fp : ℕ} (hm : m_j ≤ 13) (hG : G ≤ 23) (hc : c_fp < 2 ^ 46)
    (hα_hi : alphaOf σ m_j ≤ Real.sqrt 2)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) ≤ cMax_fp)
    (hcMax_hi : cMax_fp ≤ Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) + 3)
    (z_base : ℤ) (c_exact : ℝ)
    (hcenter : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - c_exact| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ))
    (s_bit : Bool) (r : Fin (2 ^ m_j)) :
    let k_int := pow2GeomIndex m_j (s_bit, G, r)
    let E_exact := Real.pi * (((z_base + k_int : ℤ) : ℝ) - c_exact) ^ 2 / σ ^ 2 -
      (G : ℝ) * Real.log 2 + cMaxOf (alphaOf σ m_j)
    |quantExp σ m_j cMax_fp c_fp s_bit G r - E_exact| ≤ (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ∧
      |quantExp σ m_j cMax_fp c_fp s_bit G r - E_exact| < (2 : ℝ) ^ (-40 : ℤ) := by
  intro k_int E_exact
  have hσ_pos : 0 < σ := by linarith
  have hc0 : (0 : ℝ) ≤ (c_fp : ℝ) / (2 : ℝ) ^ 46 := by positivity
  have hc1 : (c_fp : ℝ) / (2 : ℝ) ^ 46 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hc.le
  set c_frac : ℝ := (c_fp : ℝ) / (2 : ℝ) ^ 46
  set c_hat : ℝ := (z_base : ℝ) + c_frac
  set δc : ℝ := c_hat - c_exact
  have hδc_le : |δc| ≤ 65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) := hcenter
  -- Distance at rounded center: d_hat = |z_j - c_hat| ≤ 24 * 2^{m_j} ≤ 24 * σ / √π
  set d_hat : ℝ := kleinDist m_j c_frac s_bit G r
  have hd_hat_nn : 0 ≤ d_hat := by
    have := kleinDist_ge_G_mul_pow m_j hc0 hc1 s_bit G r; linarith [mul_nonneg (Nat.cast_nonneg G) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m_j)]
  have hd_hat_le_24 : d_hat ≤ 24 * (2 : ℝ) ^ m_j := by
    unfold d_hat kleinDist
    have hr_le : (r.val : ℝ) ≤ (2 : ℝ) ^ m_j - 1 := by
      have : r.val + 1 ≤ 2 ^ m_j := r.isLt
      have hcast : ((r.val + 1 : ℕ) : ℝ) ≤ ((2 ^ m_j : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hG_r : (G : ℝ) ≤ 23 := by exact_mod_cast hG
    push_cast
    cases s_bit <;> simp <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m_j]
  have hd_hat_le_sig : d_hat ≤ 24 * σ / Real.sqrt Real.pi := by
    have h2m_le : (2 : ℝ) ^ m_j ≤ σ / Real.sqrt Real.pi := by
      unfold alphaOf tauOfSigma at hα_hi
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsq2p : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) Real.pi
      have htau_pos : 0 < σ / Real.sqrt (2 * Real.pi) := div_pos hσ_pos (by positivity)
      have h1 := (div_le_iff₀ htau_pos).mp hα_hi
      rw [hsq2p] at h1
      calc (2 : ℝ) ^ m_j ≤ Real.sqrt 2 * (σ / (Real.sqrt 2 * Real.sqrt Real.pi)) := h1
        _ = σ / Real.sqrt Real.pi := by field_simp [hsq2.ne', hsqp.ne']
    calc d_hat ≤ 24 * (2 : ℝ) ^ m_j := hd_hat_le_24
      _ ≤ 24 * (σ / Real.sqrt Real.pi) := by linarith
      _ = 24 * σ / Real.sqrt Real.pi := by ring
  -- Center-perturbation error: |π (z_j - c_exact)² / σ² - π d_hat² / σ²|
  have hdiff_sq : |((z_base + k_int : ℤ) : ℝ) - c_exact - (((k_int : ℤ) : ℝ) - c_frac)| = |δc| := by
    have hrew : ((z_base + k_int : ℤ) : ℝ) - c_exact - (((k_int : ℤ) : ℝ) - c_frac) = δc := by
      dsimp only [δc, c_hat]; push_cast; ring
    rw [hrew]
  have habs_k : |((k_int : ℤ) : ℝ) - c_frac| = d_hat :=
    kleinDist_eq_abs m_j hc0 hc1 s_bit G r
  have hcenter_E_err :
      |idealExp σ m_j c_frac s_bit G r - E_exact| ≤
        (Real.pi / σ ^ 2) * (|δc| * (2 * d_hat + |δc|)) := by
    have hrew : idealExp σ m_j c_frac s_bit G r - E_exact =
        (Real.pi / σ ^ 2) * ((((k_int : ℤ) : ℝ) - c_frac) ^ 2 -
          (((z_base + k_int : ℤ) : ℝ) - c_exact) ^ 2) := by
      unfold idealExp E_exact
      have hsq_eq : (d_hat) ^ 2 = (((k_int : ℤ) : ℝ) - c_frac) ^ 2 := by
        rw [← habs_k, sq_abs]
      dsimp only [d_hat] at hsq_eq
      rw [hsq_eq]; ring
    rw [hrew, abs_mul, abs_of_pos (div_pos Real.pi_pos (sq_pos_of_pos hσ_pos))]
    apply mul_le_mul_of_nonneg_left _ (div_pos Real.pi_pos (sq_pos_of_pos hσ_pos)).le
    set a : ℝ := ((k_int : ℤ) : ℝ) - c_frac
    set b : ℝ := ((z_base + k_int : ℤ) : ℝ) - c_exact
    have hba : b - a = δc := by dsimp only [a, b, δc, c_hat]; push_cast; ring
    have hfact : a ^ 2 - b ^ 2 = -(δc * (2 * a + δc)) := by
      have : b = a + δc := by linarith
      rw [this]; ring
    rw [hfact, abs_neg, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg δc)
    calc |2 * a + δc| ≤ |2 * a| + |δc| := abs_add_le _ _
      _ = 2 * |a| + |δc| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * d_hat + |δc| := by rw [habs_k]
  -- Bound `(π / σ²) * 2 * d_hat ≤ 48 √π / 2.3 < 37` and `(π / σ²) * |δc| < 10^{-13}`
  have hslope : (Real.pi / σ ^ 2) * (2 * d_hat) ≤ 37 := by
    have hsqp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : (Real.pi / σ ^ 2) * (2 * d_hat) ≤ 48 * Real.sqrt Real.pi / σ := by
      calc (Real.pi / σ ^ 2) * (2 * d_hat)
          ≤ (Real.pi / σ ^ 2) * (2 * (24 * σ / Real.sqrt Real.pi)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos Real.pi_pos (sq_pos_of_pos hσ_pos)).le
        _ = 48 * (Real.pi / Real.sqrt Real.pi) / σ := by
            field_simp [hσ_pos.ne', hsqp_pos.ne']; ring
        _ = 48 * Real.sqrt Real.pi / σ := by rw [Real.div_sqrt]
    have hsqp_hi : Real.sqrt Real.pi ≤ 17725 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.pi_lt_d6; norm_num; linarith
    calc (Real.pi / σ ^ 2) * (2 * d_hat)
        ≤ 48 * Real.sqrt Real.pi / σ := h1
      _ ≤ 48 * (17725 / 10000) / (23 / 10) := by
          apply div_le_div₀ (by positivity) (by linarith) (by norm_num) hσ
      _ ≤ 37 := by norm_num
  have hpi_sig2_le : Real.pi / σ ^ 2 ≤ 1 := by
    have hpi := Real.pi_lt_four
    rw [div_le_one (sq_pos_of_pos hσ_pos)]
    nlinarith
  have hcenter_num : |idealExp σ m_j c_frac s_bit G r - E_exact| ≤
      (579 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
    have hquad : (Real.pi / σ ^ 2) * (|δc| * (2 * d_hat + |δc|)) =
        |δc| * ((Real.pi / σ ^ 2) * (2 * d_hat)) + (Real.pi / σ ^ 2) * |δc| ^ 2 := by ring
    have hδc_bound : |δc| ≤ (10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ) := by
      have hnum : 65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) ≤
          (10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ) := by norm_num
      exact le_trans hδc_le hnum
    have hsq_term : (Real.pi / σ ^ 2) * |δc| ^ 2 ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      have h1 : |δc| ^ 2 ≤ ((10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hδc_bound 2
      have h2 : ((10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ)) ^ 2 ≤ (2 : ℝ) ^ (-80 : ℤ) := by
        norm_num
      nlinarith [sq_nonneg |δc|]
    have hlin_term : |δc| * ((Real.pi / σ ^ 2) * (2 * d_hat)) ≤
        ((10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ)) * 37 :=
      mul_le_mul hδc_bound hslope (by positivity) (by positivity)
    have hnum_tot : ((10002 / 10000 : ℝ) * (2 : ℝ) ^ (-46 : ℤ)) * 37 + (2 : ℝ) ^ (-80 : ℤ) ≤
        (579 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    linarith
  have harith := klein1D_arith_error_lt_two_neg56 hσ hm hG hc hcMax_lo hcMax_hi s_bit r
  change |quantExp σ m_j cMax_fp c_fp s_bit G r - idealExp σ m_j c_frac s_bit G r| <
    (2 : ℝ) ^ (-56 : ℤ) at harith
  have htot : |quantExp σ m_j cMax_fp c_fp s_bit G r - E_exact| ≤
      (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
    have htri : |quantExp σ m_j cMax_fp c_fp s_bit G r - E_exact| ≤
        |quantExp σ m_j cMax_fp c_fp s_bit G r - idealExp σ m_j c_frac s_bit G r| +
        |idealExp σ m_j c_frac s_bit G r - E_exact| := by
      have hrew : quantExp σ m_j cMax_fp c_fp s_bit G r - E_exact =
          (quantExp σ m_j cMax_fp c_fp s_bit G r - idealExp σ m_j c_frac s_bit G r) +
          (idealExp σ m_j c_frac s_bit G r - E_exact) := by ring
      rw [hrew]; exact abs_add_le _ _
    have hnum : (2 : ℝ) ^ (-56 : ℤ) + (579 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤
        (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    exact le_trans htri (le_trans (add_le_add harith.le hcenter_num) hnum)
  refine ⟨htot, ?_⟩
  have hlt : (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) < (2 : ℝ) ^ (-40 : ℤ) := by norm_num
  exact lt_of_le_of_lt htot hlt

/-! ## Section 4: `B6` Weighted-Tick Dominating Distribution (`E ≤ 29.48, Var ≤ 555.3`) -/

/-- `Geom_1(p)` on `{1, 2, ...}`: `pmf 0 = 0`, `pmf (k + 1) = p * (1 - p)^k`. -/
noncomputable def geom1Dist (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : DiscDist where
  pmf := fun n => match n with | 0 => 0 | k + 1 => p * (1 - p) ^ k
  nonneg := fun n => by cases n with | zero => exact le_rfl | succ k => positivity
  summable := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
  sum_eq_one := by
    have hsum : Summable (fun n : ℕ => match n with | 0 => (0 : ℝ) | k + 1 => p * (1 - p) ^ k) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left p
    rw [hsum.tsum_eq_zero_add]
    simp only [zero_add, tsum_mul_left, tsum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)]
    have h1m : 1 - (1 - p) = p := by ring
    rw [h1m]; field_simp [hp0.ne']

/-- Exact tail of `Geom_1(p)`: `Pr[X > t] = (1 - p)^t`. -/
theorem geom1Dist_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    (geom1Dist p hp0 hp1).tail t = (1 - p) ^ t := by
  set d := geom1Dist p hp0 hp1
  have hrew : (∑' n : ℕ, if t < n then d.pmf n else 0) =
      ∑' k : ℕ, p * (1 - p) ^ (t + k) := by
    have hsum : Summable (fun k : ℕ => p * (1 - p) ^ (t + k)) := by
      have h1 : (fun k : ℕ => p * (1 - p) ^ (t + k)) = fun k => (p * (1 - p) ^ t) * (1 - p) ^ k := by
        funext k; rw [pow_add]; ring
      rw [h1]
      exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
    have hshift := (d.summable_tail t).sum_add_tsum_nat_add (t + 1)
    have hfin : ∑ i ∈ Finset.range (t + 1), (if t < i then d.pmf i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hle : ¬ (t < i) := by have := Finset.mem_range.mp hi; omega
      simp [hle]
    rw [hfin, zero_add] at hshift
    rw [← hshift]
    congr 1; funext k
    have hlt : t < k + (t + 1) := by omega
    simp only [hlt, ↓reduceIte]
    change d.pmf ((k + t) + 1) = p * (1 - p) ^ (t + k)
    simp only [d, geom1Dist, add_comm k t]
  unfold DiscDist.tail
  rw [hrew]
  have hfac : (fun k : ℕ => p * (1 - p) ^ (t + k)) = fun k => (p * (1 - p) ^ t) * (1 - p) ^ k := by
    funext k; rw [pow_add]; ring
  rw [hfac, tsum_mul_left, tsum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)]
  have h1m : 1 - (1 - p) = p := by ring
  rw [h1m]; field_simp [hp0.ne']

/-- Exact closed-form sums for geometric moments:
`∑' k, (k + 1) * r^k = 1 / (1 - r)²` and `∑' k, (k + 1)² * r^k = (1 + r) / (1 - r)³` for `0 ≤ r < 1`. -/
private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) ∧
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) = 1 / (1 - r) ^ 2 := by
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hconv := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun k : ℕ => r ^ k) (g := fun k : ℕ => r ^ k)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hgeom)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hgeom)
  have hanti : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, r ^ p.1 * r ^ p.2 = ((k + 1 : ℕ) : ℝ) * r ^ k := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r ^ i * r ^ j) k]
    have hcongr : ∑ i ∈ Finset.range (k + 1), r ^ i * r ^ (k - i) =
        ∑ _i ∈ Finset.range (k + 1), r ^ k :=
      Finset.sum_congr rfl fun i hi => by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_anti := summable_sum_mul_antidiagonal_of_summable_norm'
    (f := fun k : ℕ => r ^ k) (g := fun k : ℕ => r ^ k)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hgeom) hgeom
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hgeom) hgeom
  refine ⟨hsum_anti.congr hanti, ?_⟩
  simp_rw [hanti] at hconv
  rw [← hconv, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := by linarith
  field_simp [hne]

private lemma summable_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) ∧
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) = (1 + r) / (1 - r) ^ 3 := by
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  obtain ⟨h1s, h1e⟩ := summable_nat_mul_pow hr0 hr1
  have h1_norm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℝ) * r ^ k‖) :=
    h1s.congr fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))]
  have hgeom_norm : Summable (fun k : ℕ => ‖r ^ k‖) :=
    hgeom.congr fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
  have hconv := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1_norm hgeom_norm
  have hsum_anti := summable_sum_mul_antidiagonal_of_summable_norm' h1_norm h1s hgeom_norm hgeom
  -- `∑_{i=0}^k (i+1) r^k = ((k+1)(k+2)/2) r^k`!
  have htri_sum : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hanti : ∀ k : ℕ,
      ∑ p ∈ Finset.antidiagonal k, (((p.1 + 1 : ℕ) : ℝ) * r ^ p.1) * r ^ p.2 =
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 * r ^ k := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((i + 1 : ℕ) : ℝ) * r ^ i) * r ^ j) k]
    have hcongr : ∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℝ) * r ^ i) * r ^ (k - i) =
        (∑ i ∈ Finset.range (k + 1), ((i + 1 : ℕ) : ℝ)) * r ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hcongr, htri_sum k]
  have htri_s : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 * r ^ k) :=
    hsum_anti.congr hanti
  have htri_eq : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 * r ^ k) = 1 / (1 - r) ^ 3 := by
    simp_rw [hanti] at hconv
    rw [← hconv, h1e, tsum_geometric_of_lt_one hr0 hr1]
    have hne : 1 - r ≠ 0 := by linarith
    field_simp [hne]
  -- Now `(k+1)² = 2 * ((k+1)(k+2)/2) - (k+1)`!
  have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) =
      fun k => 2 * (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 * r ^ k) -
        ((k + 1 : ℕ) : ℝ) * r ^ k := by
    funext k; push_cast; ring
  rw [hrew]
  refine ⟨(htri_s.mul_left 2).sub h1s, ?_⟩
  rw [(htri_s.mul_left 2).tsum_sub h1s, tsum_mul_left, htri_eq, h1e]
  have hne : (1 - r) ≠ 0 := by linarith
  field_simp [hne]; ring

theorem geom1Dist_moments {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geom1Dist p hp0 hp1).HasFiniteSecondMoment ∧
    (geom1Dist p hp0 hp1).expect = 1 / p ∧
    (geom1Dist p hp0 hp1).variance = (1 - p) / p ^ 2 := by
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  obtain ⟨h1s, h1e⟩ := summable_nat_mul_pow hr0 hr1
  obtain ⟨h2s, h2e⟩ := summable_nat_sq_mul_pow hr0 hr1
  have h2 : (geom1Dist p hp0 hp1).HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment
    rw [← summable_nat_add_iff 1]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (geom1Dist p hp0 hp1).pmf (k + 1)) =
        fun k => p * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ k) := by
      funext k; simp only [geom1Dist]; ring
    rw [hrew]
    exact h2s.mul_left p
  have hexp : (geom1Dist p hp0 hp1).expect = 1 / p := by
    have hs1 := (geom1Dist p hp0 hp1).summable_expect_of_secondMoment h2
    unfold DiscDist.expect
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (geom1Dist p hp0 hp1).pmf (k + 1)) =
        fun k => p * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k) := by
      funext k; simp only [geom1Dist]; ring
    rw [hrew, tsum_mul_left, h1e]
    have h1m : 1 - (1 - p) = p := by ring
    rw [h1m]; field_simp [hp0.ne']
  have hsec : (geom1Dist p hp0 hp1).secondMoment = (2 - p) / p ^ 2 := by
    unfold DiscDist.secondMoment
    rw [h2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (geom1Dist p hp0 hp1).pmf (k + 1)) =
        fun k => p * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ k) := by
      funext k; simp only [geom1Dist]; ring
    rw [hrew, tsum_mul_left, h2e]
    have h1m : 1 - (1 - p) = p := by ring
    rw [h1m]; field_simp [hp0.ne']; ring
  refine ⟨h2, hexp, ?_⟩
  rw [(geom1Dist p hp0 hp1).variance_eq_secondMoment_sub_sq h2, hsec, hexp]
  field_simp [hp0.ne']; ring

/-- Compound distribution `∑_{i=1}^{N} X_i` where `N ~ countDist` and `X_i ~ stepDist` are i.i.d. -/
noncomputable def compoundDist (countDist stepDist : DiscDist) : DiscDist where
  pmf := fun m => ∑' n : ℕ, countDist.pmf n * (DiscDist.iidSum n stepDist).pmf m
  nonneg := fun m => tsum_nonneg fun n => mul_nonneg (countDist.nonneg n) ((DiscDist.iidSum n stepDist).nonneg m)
  summable := by
    have hprod : Summable (fun a : ℕ × ℕ => countDist.pmf a.1 * (DiscDist.iidSum a.1 stepDist).pmf a.2) := by
      rw [summable_prod_of_nonneg (fun a => mul_nonneg (countDist.nonneg a.1) ((DiscDist.iidSum a.1 stepDist).nonneg a.2))]
      refine ⟨fun n => ?_, ?_⟩
      · change Summable fun m => countDist.pmf n * (DiscDist.iidSum n stepDist).pmf m
        exact (DiscDist.iidSum n stepDist).summable.mul_left _
      · refine countDist.summable.congr fun n => ?_
        dsimp only
        rw [tsum_mul_left, (DiscDist.iidSum n stepDist).sum_eq_one, mul_one]
    have hsym : Summable (fun b : ℕ × ℕ => countDist.pmf b.2 * (DiscDist.iidSum b.2 stepDist).pmf b.1) :=
      hprod.prod_symm
    exact ((summable_prod_of_nonneg (fun b => mul_nonneg (countDist.nonneg b.2)
      ((DiscDist.iidSum b.2 stepDist).nonneg b.1))).mp hsym).2
  sum_eq_one := by
    have hprod : Summable (fun a : ℕ × ℕ => countDist.pmf a.1 * (DiscDist.iidSum a.1 stepDist).pmf a.2) := by
      rw [summable_prod_of_nonneg (fun a => mul_nonneg (countDist.nonneg a.1) ((DiscDist.iidSum a.1 stepDist).nonneg a.2))]
      refine ⟨fun n => ?_, ?_⟩
      · change Summable fun m => countDist.pmf n * (DiscDist.iidSum n stepDist).pmf m
        exact (DiscDist.iidSum n stepDist).summable.mul_left _
      · refine countDist.summable.congr fun n => ?_
        dsimp only
        rw [tsum_mul_left, (DiscDist.iidSum n stepDist).sum_eq_one, mul_one]
    rw [Summable.tsum_comm (f := fun n m => countDist.pmf n * (DiscDist.iidSum n stepDist).pmf m) hprod]
    have hinner : ∀ n : ℕ, (∑' m : ℕ, countDist.pmf n * (DiscDist.iidSum n stepDist).pmf m) = countDist.pmf n := by
      intro n; rw [tsum_mul_left, (DiscDist.iidSum n stepDist).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact countDist.sum_eq_one

/-- **Wald's First and Second Moment Equations** for `compoundDist countDist stepDist`:
`E[S] = E[N] * E[X]` and `Var[S] = E[N] * Var[X] + Var[N] * E[X]²`. -/
theorem compoundDist_moments {N X : DiscDist}
    (hN2 : N.HasFiniteSecondMoment) (hX2 : X.HasFiniteSecondMoment) :
    (compoundDist N X).HasFiniteSecondMoment ∧
    (compoundDist N X).expect = N.expect * X.expect ∧
    (compoundDist N X).variance = N.expect * X.variance + N.variance * X.expect ^ 2 := by
  have hN1 := N.summable_expect_of_secondMoment hN2
  have hsec_iid : ∀ n : ℕ, (DiscDist.iidSum n X).secondMoment =
      (n : ℝ) * X.variance + (n : ℝ) ^ 2 * X.expect ^ 2 := by
    intro n
    have hi2 := DiscDist.iidSum_hasFiniteSecondMoment n hX2
    have hv := (DiscDist.iidSum n X).variance_eq_secondMoment_sub_sq hi2
    rw [DiscDist.variance_iidSum n hX2, DiscDist.expect_iidSum n hX2] at hv
    linarith
  have hprod2 : Summable (fun a : ℕ × ℕ =>
      (a.2 : ℝ) ^ 2 * (N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2)) := by
    rw [summable_prod_of_nonneg (fun a => mul_nonneg (sq_nonneg _) (mul_nonneg (N.nonneg _) ((DiscDist.iidSum _ X).nonneg _)))]
    refine ⟨fun n => ?_, ?_⟩
    · have hrew : (fun m : ℕ => (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
          fun m : ℕ => N.pmf n * ((m : ℝ) ^ 2 * (DiscDist.iidSum n X).pmf m) := by funext m; ring
      change Summable fun m : ℕ => (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)
      rw [hrew]
      exact (DiscDist.iidSum_hasFiniteSecondMoment n hX2).mul_left (N.pmf n)
    · have hrew : (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
          fun n : ℕ => X.variance * ((n : ℝ) * N.pmf n) + X.expect ^ 2 * ((n : ℝ) ^ 2 * N.pmf n) := by
        funext n
        have h1 : (fun m : ℕ => (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
            fun m : ℕ => N.pmf n * ((m : ℝ) ^ 2 * (DiscDist.iidSum n X).pmf m) := by funext m; ring
        rw [h1, tsum_mul_left]
        change N.pmf n * (DiscDist.iidSum n X).secondMoment = _
        rw [hsec_iid n]; ring
      change Summable fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)
      rw [hrew]
      exact (hN1.mul_left X.variance).add (hN2.mul_left (X.expect ^ 2))
  have h2 : (compoundDist N X).HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment
    have hsym : Summable (fun b : ℕ × ℕ =>
        (b.1 : ℝ) ^ 2 * (N.pmf b.2 * (DiscDist.iidSum b.2 X).pmf b.1)) := hprod2.prod_symm
    have houter : Summable (fun m : ℕ =>
        ∑' n : ℕ, (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) :=
      ((summable_prod_of_nonneg (fun b => mul_nonneg (sq_nonneg _)
        (mul_nonneg (N.nonneg _) ((DiscDist.iidSum _ X).nonneg _)))).mp hsym).2
    refine houter.congr fun m => ?_
    unfold compoundDist
    rw [← tsum_mul_left]
  have hprod1 : Summable (fun a : ℕ × ℕ =>
      (a.2 : ℝ) * (N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2)) := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (N.nonneg _) ((DiscDist.iidSum _ X).nonneg _)))
      (fun a => ?_) hprod2
    have hle : (a.2 : ℝ) ≤ (a.2 : ℝ) ^ 2 := by
      cases a.2 with
      | zero => simp
      | succ k =>
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (N.nonneg _) ((DiscDist.iidSum _ X).nonneg _))
  have hexp : (compoundDist N X).expect = N.expect * X.expect := by
    conv_lhs => unfold DiscDist.expect compoundDist
    simp_rw [← tsum_mul_left]
    rw [Summable.tsum_comm (f := fun n (m : ℕ) => (m : ℝ) * (N.pmf n * (DiscDist.iidSum n X).pmf m)) hprod1]
    have hinner : ∀ n : ℕ, (∑' m : ℕ, (m : ℝ) * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
        X.expect * ((n : ℝ) * N.pmf n) := by
      intro n
      have h1 : (fun m : ℕ => (m : ℝ) * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
          fun m : ℕ => N.pmf n * ((m : ℝ) * (DiscDist.iidSum n X).pmf m) := by funext m; ring
      rw [h1, tsum_mul_left]
      change N.pmf n * (DiscDist.iidSum n X).expect = _
      rw [DiscDist.expect_iidSum n hX2]; ring
    simp_rw [hinner]
    rw [tsum_mul_left]; change X.expect * N.expect = _; ring
  have hsec : (compoundDist N X).secondMoment = N.expect * X.variance + N.secondMoment * X.expect ^ 2 := by
    conv_lhs => unfold DiscDist.secondMoment compoundDist
    simp_rw [← tsum_mul_left]
    rw [Summable.tsum_comm (f := fun n (m : ℕ) => (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) hprod2]
    have hinner : ∀ n : ℕ, (∑' m : ℕ, (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
        X.variance * ((n : ℝ) * N.pmf n) + X.expect ^ 2 * ((n : ℝ) ^ 2 * N.pmf n) := by
      intro n
      have h1 : (fun m : ℕ => (m : ℝ) ^ 2 * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
          fun m : ℕ => N.pmf n * ((m : ℝ) ^ 2 * (DiscDist.iidSum n X).pmf m) := by funext m; ring
      rw [h1, tsum_mul_left]
      change N.pmf n * (DiscDist.iidSum n X).secondMoment = _
      rw [hsec_iid n]; ring
    simp_rw [hinner]
    rw [(hN1.mul_left X.variance).tsum_add (hN2.mul_left (X.expect ^ 2)), tsum_mul_left, tsum_mul_left]
    change X.variance * N.expect + X.expect ^ 2 * N.secondMoment = _; ring
  refine ⟨h2, hexp, ?_⟩
  rw [(compoundDist N X).variance_eq_secondMoment_sub_sq h2, hsec, hexp,
    N.variance_eq_secondMoment_sub_sq hN2]
  ring

/-- Tail of `2 + B * G_1` (`B ~ Bern(1/2), G_1 ~ Geom_1(2/3)`): dominates the Von Neumann
stopping time `V_vn` (`Pr[V_vn > m] ≤ 1/m!`) for EVERY `p ∈ [0, 1]`! -/
noncomputable def vnExtraStepsDist : DiscDist where
  pmf := fun n => match n with
    | 0 => 1 / 2
    | k + 1 => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k
  nonneg := fun n => by cases n <;> positivity
  summable := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
  sum_eq_one := by
    have hs : Summable (fun n : ℕ => match n with | 0 => (1 / 2 : ℝ) | k + 1 => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
    rw [hs.tsum_eq_zero_add]
    simp only [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
    norm_num

theorem vnExtraStepsDist_moments :
    vnExtraStepsDist.HasFiniteSecondMoment ∧
    vnExtraStepsDist.expect = 3 / 4 ∧
    vnExtraStepsDist.variance = 15 / 16 := by
  obtain ⟨h1s, h1e⟩ := summable_nat_mul_pow (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨h2s, h2e⟩ := summable_nat_sq_mul_pow (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h2 : vnExtraStepsDist.HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment
    rw [← summable_nat_add_iff 1]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * vnExtraStepsDist.pmf (k + 1)) =
        fun k => (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k) := by
      funext k; simp only [vnExtraStepsDist]; ring
    rw [hrew]; exact h2s.mul_left (1 / 3)
  have hexp : vnExtraStepsDist.expect = 3 / 4 := by
    have hs1 := vnExtraStepsDist.summable_expect_of_secondMoment h2
    unfold DiscDist.expect
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * vnExtraStepsDist.pmf (k + 1)) =
        fun k => (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k) := by
      funext k; simp only [vnExtraStepsDist]; ring
    rw [hrew, tsum_mul_left, h1e]; norm_num
  have hsec : vnExtraStepsDist.secondMoment = 3 / 2 := by
    unfold DiscDist.secondMoment
    rw [h2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * vnExtraStepsDist.pmf (k + 1)) =
        fun k => (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k) := by
      funext k; simp only [vnExtraStepsDist]; ring
    rw [hrew, tsum_mul_left, h2e]; norm_num
  refine ⟨h2, hexp, ?_⟩
  rw [vnExtraStepsDist.variance_eq_secondMoment_sub_sq h2, hsec, hexp]; norm_num

/-- **2-line factorial domination (`1 / (k + 2)! ≤ (1/2) * (1/3)^k`)**:
justifies dominating `V_vn` (with `Pr[V_vn > m] = p^m / m! ≤ 1/m!`) by `2 + vnExtraStepsDist`! -/
theorem inv_factorial_le_vn_tail (k : ℕ) :
    1 / ((Nat.factorial (k + 2) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ]
    have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (m + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 2)
    have h1 : 1 / (((m + 3 : ℕ) : ℝ) * ((Nat.factorial (m + 2) : ℕ) : ℝ)) ≤
        (1 / 3 : ℝ) * (1 / ((Nat.factorial (m + 2) : ℕ) : ℝ)) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hm3 hfac_pos.le)
    have hcast : ((Nat.factorial (m + 2 + 1) : ℕ) : ℝ) =
        ((m + 3 : ℕ) : ℝ) * ((Nat.factorial (m + 2) : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (1 / 3 : ℝ) * (1 / ((Nat.factorial (m + 2) : ℕ) : ℝ)) ≤
        (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    push_cast at h1 ⊢
    have hadd : ((m : ℝ) + 2 + 1) = (m : ℝ) + 3 := by ring
    rw [hadd]
    linarith

/-- **`k ≥ 64` Von Neumann truncation TV tail (`#123`):** `1 / 64! < 2^{-295}`. -/
theorem vn_trunc_64_tail_lt :
    1 / ((Nat.factorial 64 : ℕ) : ℝ) < (2 : ℝ) ^ (-295 : ℤ) := by
  have hnat : 2 ^ 150 * 2 ^ 145 < Nat.factorial 64 := by decide
  have hnat' : 2 ^ 295 < Nat.factorial 64 := by
    rw [show (295 : ℕ) = 150 + 145 by rfl, pow_add]; exact hnat
  have hreal : (2 : ℝ) ^ 295 < ((Nat.factorial 64 : ℕ) : ℝ) := by exact_mod_cast hnat'
  have hpow : (2 : ℝ) ^ (-295 : ℤ) = 1 / (2 : ℝ) ^ 295 := by rw [zpow_neg, one_div]; rfl
  rw [hpow]
  exact one_div_lt_one_div_of_lt (by positivity) hreal

/-- For `3 ≤ k ≤ 63` (enforced by the `k ≥ 64` guard in `Klein1DCode`), the `Bern(1/k)`
modulo rejection probability `(2^64 % k) / 2^64` is `< 2^{-58} < 1 / 1024`. -/
theorem bern_inv_k_reject_lt {k : ℕ} (hk3 : 3 ≤ k) (hk63 : k ≤ 63) :
    ((2 ^ 64 % k : ℕ) : ℝ) / (2 : ℝ) ^ 64 < (2 : ℝ) ^ (-58 : ℤ) ∧
      ((2 ^ 64 % k : ℕ) : ℝ) / (2 : ℝ) ^ 64 < 1 / 1024 := by
  have hmod : 2 ^ 64 % k < k := Nat.mod_lt _ (by omega)
  have hlt64 : ((2 ^ 64 % k : ℕ) : ℝ) < 64 := by exact_mod_cast (by omega : 2 ^ 64 % k < 64)
  have h1 : ((2 ^ 64 % k : ℕ) : ℝ) / (2 : ℝ) ^ 64 < (2 : ℝ) ^ (-58 : ℤ) := by
    calc ((2 ^ 64 % k : ℕ) : ℝ) / (2 : ℝ) ^ 64
        < 64 / (2 : ℝ) ^ 64 := div_lt_div_of_pos_right hlt64 (by positivity)
      _ = (2 : ℝ) ^ (-58 : ℤ) := by norm_num
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ (-58 : ℤ) < 1 / 1024 := by norm_num
  linarith

/-- One `Bern(1/k)` (`k ≥ 3`) iteration tick cost `1 + 2 * D_k` where `D_k ~ Geom_1(1023/1024)`. -/
noncomputable def divStepTickDist : DiscDist where
  pmf := fun m =>
    if m ≥ 3 ∧ (m - 1) % 2 = 0 then
      (geom1Dist (1023 / 1024) (by norm_num) (by norm_num)).pmf ((m - 1) / 2)
    else 0
  nonneg := fun m => by
    split_ifs
    · exact (geom1Dist _ _ _).nonneg _
    · exact le_rfl
  summable := by
    let g := geom1Dist (1023 / 1024) (by norm_num) (by norm_num)
    let f : ℕ → ℕ := fun k => 2 * k + 1
    have hf_inj : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
    have hext : ∀ m, (if m ≥ 3 ∧ (m - 1) % 2 = 0 then g.pmf ((m - 1) / 2) else 0) =
        Function.extend f g.pmf 0 m := by
      intro m
      split_ifs with h
      · have hfeq : f ((m - 1) / 2) = m := by dsimp only [f]; omega
        conv_rhs => rw [← hfeq]
        rw [hf_inj.extend_apply]
      · by_cases hmem : ∃ k, f k = m
        · rcases hmem with ⟨k, rfl⟩
          rw [hf_inj.extend_apply]
          have hk0 : k = 0 := by dsimp only [f] at h; omega
          subst hk0; simp [g, geom1Dist]
        · rw [Function.extend_apply' _ _ _ hmem]; rfl
    change Summable fun m => if m ≥ 3 ∧ (m - 1) % 2 = 0 then g.pmf ((m - 1) / 2) else 0
    simp_rw [hext]
    exact (hf_inj.summable_iff (fun m hm => by
      rw [Function.extend_apply' _ _ _ hm]; rfl)).mp
      (g.summable.congr fun k => (hf_inj.extend_apply g.pmf 0 k).symm)
  sum_eq_one := by
    let g := geom1Dist (1023 / 1024) (by norm_num) (by norm_num)
    let f : ℕ → ℕ := fun k => 2 * k + 1
    have hf_inj : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
    have hext : (fun m => if m ≥ 3 ∧ (m - 1) % 2 = 0 then g.pmf ((m - 1) / 2) else 0) =
        Function.extend f g.pmf 0 := by
      funext m
      split_ifs with h
      · have hfeq : f ((m - 1) / 2) = m := by dsimp only [f]; omega
        conv_rhs => rw [← hfeq]
        rw [hf_inj.extend_apply]
      · by_cases hmem : ∃ k, f k = m
        · rcases hmem with ⟨k, rfl⟩
          rw [hf_inj.extend_apply]
          have hk0 : k = 0 := by dsimp only [f] at h; omega
          subst hk0; simp [g, geom1Dist]
        · rw [Function.extend_apply' _ _ _ hmem]; rfl
    change (∑' m, if m ≥ 3 ∧ (m - 1) % 2 = 0 then g.pmf ((m - 1) / 2) else 0) = 1
    rw [hext, tsum_extend_zero hf_inj]
    exact g.sum_eq_one

theorem divStepTickDist_moments :
    divStepTickDist.HasFiniteSecondMoment ∧
    divStepTickDist.expect = 1 + 2 * (1024 / 1023 : ℝ) ∧
    divStepTickDist.variance = 4 * ((1 / 1024 : ℝ) / (1023 / 1024 : ℝ) ^ 2) := by
  let g := geom1Dist (1023 / 1024) (by norm_num) (by norm_num)
  obtain ⟨hg2, hge, hgv⟩ := geom1Dist_moments (p := (1023 / 1024 : ℝ)) (by norm_num) (by norm_num)
  have hg1 := g.summable_expect_of_secondMoment hg2
  let f : ℕ → ℕ := fun k => 2 * k + 1
  have hf_inj : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
  have hext_pmf : divStepTickDist.pmf = Function.extend f g.pmf 0 := by
    funext m; dsimp only [divStepTickDist, g]
    split_ifs with h
    · have hfeq : f ((m - 1) / 2) = m := by dsimp only [f]; omega
      conv_rhs => rw [← hfeq]
      rw [hf_inj.extend_apply]
    · by_cases hmem : ∃ k, f k = m
      · rcases hmem with ⟨k, rfl⟩; rw [hf_inj.extend_apply]
        have hk0 : k = 0 := by dsimp only [f] at h; omega
        subst hk0; simp [geom1Dist]
      · rw [Function.extend_apply' _ _ _ hmem]; rfl
  have hpush : ∀ φ : ℕ → ℝ,
      (fun m => φ m * divStepTickDist.pmf m) =
      Function.extend f (fun k => φ (f k) * g.pmf k) 0 := by
    intro φ; funext m; rw [hext_pmf]
    by_cases hmem : ∃ k, f k = m
    · rcases hmem with ⟨k, rfl⟩; rw [hf_inj.extend_apply, hf_inj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hmem, Function.extend_apply' _ _ _ hmem]; simp
  have h2_inner : Summable (fun k : ℕ => ((f k : ℕ) : ℝ) ^ 2 * g.pmf k) := by
    have hrew : (fun k : ℕ => ((f k : ℕ) : ℝ) ^ 2 * g.pmf k) =
        fun k : ℕ => 4 * ((k : ℝ) ^ 2 * g.pmf k) + 4 * ((k : ℝ) * g.pmf k) + g.pmf k := by
      funext k; dsimp only [f]; push_cast; ring
    rw [hrew]; exact ((hg2.mul_left 4).add (hg1.mul_left 4)).add g.summable
  have h2 : divStepTickDist.HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment
    rw [hpush (fun m => (m : ℝ) ^ 2)]
    exact (hf_inj.summable_iff (fun m hm => by
      rw [Function.extend_apply' _ _ _ hm]; rfl)).mp
      (h2_inner.congr fun k => (hf_inj.extend_apply (fun k => ((f k : ℕ) : ℝ) ^ 2 * g.pmf k) 0 k).symm)
  have hexp : divStepTickDist.expect = 1 + 2 * (1024 / 1023 : ℝ) := by
    unfold DiscDist.expect
    rw [hpush (fun m => (m : ℝ)), tsum_extend_zero hf_inj]
    have hrew : (fun k : ℕ => ((f k : ℕ) : ℝ) * g.pmf k) =
        fun k : ℕ => 2 * ((k : ℝ) * g.pmf k) + g.pmf k := by
      funext k; dsimp only [f]; push_cast; ring
    rw [hrew, (hg1.mul_left 2).tsum_add g.summable, tsum_mul_left, g.sum_eq_one]
    change 2 * g.expect + 1 = _
    rw [hge]; norm_num
  have hsec : divStepTickDist.secondMoment = 4 * g.secondMoment + 4 * g.expect + 1 := by
    unfold DiscDist.secondMoment
    rw [hpush (fun m => (m : ℝ) ^ 2), tsum_extend_zero hf_inj]
    have hrew : (fun k : ℕ => ((f k : ℕ) : ℝ) ^ 2 * g.pmf k) =
        fun k : ℕ => 4 * ((k : ℝ) ^ 2 * g.pmf k) + 4 * ((k : ℝ) * g.pmf k) + g.pmf k := by
      funext k; dsimp only [f]; push_cast; ring
    rw [hrew, ((hg2.mul_left 4).add (hg1.mul_left 4)).tsum_add g.summable,
      (hg2.mul_left 4).tsum_add (hg1.mul_left 4), tsum_mul_left, tsum_mul_left, g.sum_eq_one]
    rfl
  refine ⟨h2, hexp, ?_⟩
  rw [divStepTickDist.variance_eq_secondMoment_sub_sq h2, hsec, hexp]
  have hgsec : g.secondMoment = g.variance + g.expect ^ 2 := by
    linarith [g.variance_eq_secondMoment_sub_sq hg2]
  rw [hgsec, hgv, hge]; norm_num

/-- Dominating tick distribution for a SINGLE proposal (`5 + G_e + 2 + ∑_{i=1}^{Y} (1 + 2 D_i)`):
- `5` outer ticks + `2` base Von Neumann ticks = `dirac 7`,
- `G_e ~ Geom_1(63/100)` (`1 - 1/e > 63/100`),
- `compoundDist vnExtraStepsDist divStepTickDist`. -/
noncomputable def klein1DPropDomDist : DiscDist :=
  DiscDist.conv (DiscDist.dirac 7)
    (DiscDist.conv (geom1Dist (63 / 100) (by norm_num) (by norm_num))
      (compoundDist vnExtraStepsDist divStepTickDist))

/-- **Dominating Weighted-Tick Distribution for ONE Coordinate (`B6`):**
`compoundDist (geom1Dist (3929/10000)) klein1DPropDomDist`. -/
noncomputable def klein1DDomDist : DiscDist :=
  compoundDist (geom1Dist (3929 / 10000) (by norm_num) (by norm_num)) klein1DPropDomDist

theorem dirac_moments (k : ℕ) :
    (DiscDist.dirac k).HasFiniteSecondMoment ∧
    (DiscDist.dirac k).expect = (k : ℝ) ∧
    (DiscDist.dirac k).variance = 0 := by
  have h2 : (DiscDist.dirac k).HasFiniteSecondMoment :=
    summable_of_ne_finset_zero (s := {k}) fun n hn => by
      simp [DiscDist.dirac, Finset.mem_singleton.not.mp hn]
  have hexp : (DiscDist.dirac k).expect = (k : ℝ) := by
    unfold DiscDist.expect DiscDist.dirac
    rw [tsum_eq_single k (fun n hn => by simp [hn])]; simp
  have hvar : (DiscDist.dirac k).variance = 0 := by
    unfold DiscDist.variance
    rw [hexp]
    unfold DiscDist.dirac
    rw [tsum_eq_single k (fun n hn => by simp [hn])]; simp
  exact ⟨h2, hexp, hvar⟩

/-- **Exact `B6` Per-Coordinate Moment Bounds (`E ≤ 29.48`, `Var ≤ 555.3`):**
Proves finite second moment, `klein1DDomDist.expect ≤ 2948/100`, and
`klein1DDomDist.variance ≤ 5553/10` (with substantial headroom: actual `E ≈ 27.59, Var ≈ 486.0`!). -/
theorem klein1DDomDist_bounds :
    klein1DDomDist.HasFiniteSecondMoment ∧
    klein1DDomDist.expect ≤ 2948 / 100 ∧
    klein1DDomDist.variance ≤ 5553 / 10 := by
  obtain ⟨h7_2, h7_e, h7_v⟩ := dirac_moments 7
  obtain ⟨hge_2, hge_e, hge_v⟩ := geom1Dist_moments (p := (63 / 100 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨hvn_2, hvn_e, hvn_v⟩ := vnExtraStepsDist_moments
  obtain ⟨hdv_2, hdv_e, hdv_v⟩ := divStepTickDist_moments
  obtain ⟨hc_2, hc_e, hc_v⟩ := compoundDist_moments hvn_2 hdv_2
  have hinner_2 := DiscDist.conv_hasFiniteSecondMoment hge_2 hc_2
  have hprop_2 : klein1DPropDomDist.HasFiniteSecondMoment :=
    DiscDist.conv_hasFiniteSecondMoment h7_2 hinner_2
  have hprop_e : klein1DPropDomDist.expect =
      7 + 1 / (63 / 100 : ℝ) + (3 / 4 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) := by
    unfold klein1DPropDomDist
    rw [DiscDist.expect_conv h7_2 hinner_2, DiscDist.expect_conv hge_2 hc_2,
      h7_e, hge_e, hc_e, hvn_e, hdv_e]
    norm_num
  have hprop_v : klein1DPropDomDist.variance =
      (1 - 63 / 100 : ℝ) / (63 / 100 : ℝ) ^ 2 +
        ((3 / 4 : ℝ) * (4 * ((1 / 1024 : ℝ) / (1023 / 1024 : ℝ) ^ 2)) +
          (15 / 16 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) ^ 2) := by
    unfold klein1DPropDomDist
    rw [DiscDist.variance_conv h7_2 hinner_2, DiscDist.variance_conv hge_2 hc_2,
      h7_v, hge_v, hc_v, hvn_e, hvn_v, hdv_e, hdv_v]
    ring
  obtain ⟨hacc_2, hacc_e, hacc_v⟩ :=
    geom1Dist_moments (p := (3929 / 10000 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨htot_2, htot_e, htot_v⟩ := compoundDist_moments hacc_2 hprop_2
  refine ⟨htot_2, ?_, ?_⟩
  · unfold klein1DDomDist
    rw [htot_e, hacc_e, hprop_e]
    norm_num
  · unfold klein1DDomDist
    rw [htot_v, hacc_e, hacc_v, hprop_e, hprop_v]
    norm_num

/-- `Bern(1/e)` rejection probability satisfies `1 - exp(-1) ≥ 63/100` (justifying `geom1Dist (63/100)`). -/
theorem one_sub_inv_e_ge : (63 / 100 : ℝ) ≤ 1 - Real.exp (-1) := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hinv : Real.exp (-1) ≤ (1000 / 2718 : ℝ) := by
    rw [Real.exp_neg, show (1000 / 2718 : ℝ) = (2718 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) he
  linarith

/-- **Direct `B6` Global Chebyshev Cap for `Klein1D` (`klein1D_global_chebyshev_cap`):**
Combines `ChebyshevCap.chebyshev_adapted_global_cap` with `klein1DDomDist_bounds` (`E₁ = 29.48,
V₁ = 555.3`): for ANY `N ≥ 1` adapted (history-dependent) coordinate steps dominated by
`klein1DDomDist`,
`Pr[∑ T_i > 1.05 * N * 29.48] ≤ 400 * 555.3 / (N * 29.48²)`. -/
theorem klein1D_global_chebyshev_cap {N : ℕ} (hN : 1 ≤ N) {total : DiscDist}
    (hadapt : DiscDist.AdaptedDom klein1DDomDist N total) :
    total.tailReal ((21 / 20 : ℝ) * ((N : ℝ) * (2948 / 100))) ≤
      400 * (5553 / 10 : ℝ) / ((N : ℝ) * (2948 / 100 : ℝ) ^ 2) := by
  obtain ⟨h2, hmean, hvar⟩ := klein1DDomDist_bounds
  have hcap := chebyshev_adapted_global_cap h2 hN hadapt (by norm_num) hmean hvar
  rwa [DiscDist.chebyshev_cap_formula hN (by norm_num)] at hcap

/-! ## Section 5: Quantized 1D Acceptance Probability & Conditional Density Bridge (`B2 + S10`) -/

/-- Quantized + truncated 1D proposal acceptance weight matching `Klein1DCode`
(`G ≤ 23` AND `quantExp < 96`; rejects immediately otherwise). -/
noncomputable def quantAcceptWeight (σ : ℝ) (m_j cMax_fp c_fp : ℕ)
    (x : Bool × ℕ × Fin (2 ^ m_j)) : ℝ :=
  if x.2.1 ≤ 23 ∧ quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 96 then
    proposalProb m_j x.2.1 * Real.exp (-quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2)
  else 0

/-- Total quantized 1D acceptance probability `p_acc^{quant} = ∑'_x quantAcceptWeight x`. -/
noncomputable def quantPAcc (σ : ℝ) (m_j cMax_fp c_fp : ℕ) : ℝ :=
  ∑' x : Bool × ℕ × Fin (2 ^ m_j), quantAcceptWeight σ m_j cMax_fp c_fp x

/-- Conditional PMF on `ℤ` emitted by the quantized `Pow2-Geom(1/2) + CKS20-Factored` sampler
shifted by `z_base`. -/
noncomputable def quantCondPMF (σ : ℝ) (m_j cMax_fp c_fp : ℕ) (z_base k : ℤ) : ℝ :=
  quantAcceptWeight σ m_j cMax_fp c_fp ((pow2GeomIndex m_j).symm (k - z_base)) /
    quantPAcc σ m_j cMax_fp c_fp

theorem summable_proposalProb (m : ℕ) :
    Summable (fun x : Bool × ℕ × Fin (2 ^ m) => proposalProb m x.2.1) ∧
    (∑' x : Bool × ℕ × Fin (2 ^ m), proposalProb m x.2.1) = 1 := by
  have hgeom := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hgeom_sum : (∑' G : ℕ, (1 / 2 : ℝ) ^ G) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hinner : ∀ _b : Bool, Summable (fun p : ℕ × Fin (2 ^ m) => proposalProb m p.1) ∧
      (∑' p : ℕ × Fin (2 ^ m), proposalProb m p.1) = 1 / 2 := by
    intro _b
    have hprod : Summable (fun p : ℕ × Fin (2 ^ m) => proposalProb m p.1) := by
      rw [summable_prod_of_nonneg (fun p => by unfold proposalProb; positivity)]
      refine ⟨fun G => (hasSum_fintype _).summable, ?_⟩
      have hrew : (fun G : ℕ => ∑' _r : Fin (2 ^ m), proposalProb m G) =
          fun G => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ G := by
        funext G
        rw [tsum_fintype]
        unfold proposalProb
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
      dsimp only
      change Summable fun G : ℕ => ∑' _r : Fin (2 ^ m), proposalProb m G
      rw [hrew]
      exact hgeom.mul_left (1 / 4)
    refine ⟨hprod, ?_⟩
    rw [hprod.tsum_prod]
    have hrew : (fun G : ℕ => ∑' _r : Fin (2 ^ m), proposalProb m G) =
        fun G => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ G := by
      funext G
      rw [tsum_fintype]
      unfold proposalProb
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
    rw [hrew, tsum_mul_left, hgeom_sum]; norm_num
  have hsum : Summable (fun x : Bool × ℕ × Fin (2 ^ m) => proposalProb m x.2.1) := by
    rw [summable_prod_of_nonneg (fun x => by unfold proposalProb; positivity)]
    exact ⟨fun b => (hinner b).1, (hasSum_fintype _).summable⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  have hrew : (fun _b : Bool => ∑' p : ℕ × Fin (2 ^ m), proposalProb m p.1) = fun _ => (1 / 2 : ℝ) := by
    funext b; exact (hinner b).2
  rw [hrew, tsum_fintype]
  norm_num

theorem summable_quantAcceptWeight (σ : ℝ) (m_j cMax_fp c_fp : ℕ) :
    Summable (quantAcceptWeight σ m_j cMax_fp c_fp) := by
  let S : Finset (Bool × ℕ × Fin (2 ^ m_j)) :=
    Finset.univ ×ˢ (Finset.range 24 ×ˢ Finset.univ)
  refine summable_of_ne_finset_zero (s := S) fun x hx => ?_
  have hgt : ¬ (x.2.1 ≤ 23) := by
    intro hle
    apply hx
    simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]
    omega
  unfold quantAcceptWeight
  rw [ite_eq_right_iff]
  intro h; exact absurd h.1 hgt

theorem summable_idealAcceptWeight {σ : ℝ} (hσ : 0 < σ) (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Summable (idealAcceptWeight σ m c) := by
  have h1 : Summable (fun k : ℤ => gaussianRho1D σ ((k : ℝ) - c)) := by
    simpa [sub_eq_add_neg] using summable_gaussianRho1D hσ (-c)
  have h2 := ((pow2GeomIndex m).summable_iff.mpr h1).mul_left
    (1 / (4 * (2 : ℝ) ^ m * Real.exp (cMaxOf (alphaOf σ m))))
  exact h2.congr fun x => (idealAcceptWeight_eq hσ m hc0 hc1 x).symm

/-- **Quantized Acceptance Probability & Partition-Function Bounds (`B2 + S10`):**
With `σ ≥ 2.3`, `m_j ≤ 13`, `α ∈ [1/√2, √2]`, `c_fp < 2^{46}`, and `cMax_fp ∈ [⌈C_max·2^64⌉, +3]`:
1. `quantPAcc ∈ [3929/10000, 5482/10000]` (matching the `B6` geometric rate!),
2. `Z_quant = (4 * 2^{m_j} * exp(C_max)) * quantPAcc` lies in
   `[σ * ((1 - δ_sm) * (1 - 2^{-55}) - 2^{-130}), σ * (1 + δ_sm) * (1 + 2^{-55})]`. -/
theorem klein1D_quant_p_acc_and_Z_bounds {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {m_j c_fp cMax_fp : ℕ} (hm : m_j ≤ 13) (hc : c_fp < 2 ^ 46)
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ m_j) (hα_hi : alphaOf σ m_j ≤ Real.sqrt 2)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) ≤ cMax_fp)
    (hcMax_hi : cMax_fp ≤ Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) + 3) :
    let D : ℝ := 4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ m_j))
    let δ_sm : ℝ := 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))
    (3929 / 10000 : ℝ) ≤ quantPAcc σ m_j cMax_fp c_fp ∧
    quantPAcc σ m_j cMax_fp c_fp ≤ (5482 / 10000 : ℝ) ∧
    σ * ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) ≤
      D * quantPAcc σ m_j cMax_fp c_fp ∧
    D * quantPAcc σ m_j cMax_fp c_fp ≤
      σ * ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ))) := by
  intro D δ_sm
  have hσ_pos : 0 < σ := by linarith
  set c_frac : ℝ := (c_fp : ℝ) / (2 : ℝ) ^ 46
  have hc0 : 0 ≤ c_frac := by positivity
  have hc1 : c_frac ≤ 1 := by dsimp only [c_frac]; rw [div_le_one (by positivity)]; exact_mod_cast hc.le
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  -- Elementary scalar exponential bounds for `|Δ| < 2^{-56}` and `E > 95`
  have hexp_pos56 : Real.exp ((2 : ℝ) ^ (-56 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-55 : ℤ) := by
    have h := Real.exp_bound' (x := (2 : ℝ) ^ (-56 : ℤ)) (by positivity) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢
    exact le_trans h (by norm_num)
  have hexp_neg56 : 1 - (2 : ℝ) ^ (-55 : ℤ) ≤ Real.exp (-(2 : ℝ) ^ (-56 : ℤ)) := by
    have h1 := Real.add_one_le_exp (-(2 : ℝ) ^ (-56 : ℤ))
    have h2 : (1 : ℝ) - (2 : ℝ) ^ (-55 : ℤ) ≤ -(2 : ℝ) ^ (-56 : ℤ) + 1 := by norm_num
    exact le_trans h2 h1
  have hexp_neg95 : Real.exp (-95 : ℝ) ≤ (2 : ℝ) ^ (-137 : ℤ) := by
    have hln2 := Real.log_two_lt_d9
    have harg : -95 ≤ -((137 : ℝ) * Real.log 2) := by linarith
    calc Real.exp (-95 : ℝ) ≤ Real.exp (-((137 : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp ((137 : ℕ) * Real.log 2))⁻¹ := by rw [Real.exp_neg]; push_cast; rfl
      _ = ((2 : ℝ) ^ (137 : ℕ))⁻¹ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ = (2 : ℝ) ^ (-137 : ℤ) := by rw [zpow_neg]; rfl
  -- Pointwise two-sided bound on EVERY `x : Bool × ℕ × Fin (2 ^ m_j)`!
  have hpt_hi : ∀ x : Bool × ℕ × Fin (2 ^ m_j),
      quantAcceptWeight σ m_j cMax_fp c_fp x ≤
        (1 + (2 : ℝ) ^ (-55 : ℤ)) * idealAcceptWeight σ m_j c_frac x := by
    rintro ⟨s_bit, G, r⟩
    unfold quantAcceptWeight idealAcceptWeight
    dsimp only
    split_ifs with h
    · have harith := klein1D_arith_error_lt_two_neg56 hσ hm h.1 hc hcMax_lo hcMax_hi s_bit r
      have hdiff : -quantExp σ m_j cMax_fp c_fp s_bit G r ≤
          -idealExp σ m_j c_frac s_bit G r + (2 : ℝ) ^ (-56 : ℤ) := by
        have habs := (abs_lt.mp harith).1
        dsimp only [c_frac]; linarith
      have hexp : Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r) ≤
          (1 + (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r) := by
        calc Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r)
            ≤ Real.exp (-idealExp σ m_j c_frac s_bit G r + (2 : ℝ) ^ (-56 : ℤ)) :=
              Real.exp_le_exp.mpr hdiff
          _ = Real.exp ((2 : ℝ) ^ (-56 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r) := by
              rw [Real.exp_add, mul_comm]
          _ ≤ (1 + (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r) :=
              mul_le_mul_of_nonneg_right hexp_pos56 (Real.exp_pos _).le
      have hq_nn : 0 ≤ proposalProb m_j G := by unfold proposalProb; positivity
      calc proposalProb m_j G * Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r)
          ≤ proposalProb m_j G *
              ((1 + (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r)) :=
            mul_le_mul_of_nonneg_left hexp hq_nn
        _ = (1 + (2 : ℝ) ^ (-55 : ℤ)) *
              (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r)) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (by unfold proposalProb; positivity) (Real.exp_pos _).le)
  have hpt_lo : ∀ x : Bool × ℕ × Fin (2 ^ m_j),
      (1 - (2 : ℝ) ^ (-55 : ℤ)) * idealAcceptWeight σ m_j c_frac x -
        (2 : ℝ) ^ (-137 : ℤ) * proposalProb m_j x.2.1 ≤
        quantAcceptWeight σ m_j cMax_fp c_fp x := by
    rintro ⟨s_bit, G, r⟩
    have hq_nn : 0 ≤ proposalProb m_j G := by unfold proposalProb; positivity
    unfold quantAcceptWeight idealAcceptWeight
    dsimp only
    split_ifs with h
    · have harith := klein1D_arith_error_lt_two_neg56 hσ hm h.1 hc hcMax_lo hcMax_hi s_bit r
      have hdiff : -idealExp σ m_j c_frac s_bit G r + (-(2 : ℝ) ^ (-56 : ℤ)) ≤
          -quantExp σ m_j cMax_fp c_fp s_bit G r := by
        have habs := (abs_lt.mp harith).2
        dsimp only [c_frac]; linarith
      have hexp : (1 - (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r) ≤
          Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r) := by
        calc (1 - (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r)
            ≤ Real.exp (-(2 : ℝ) ^ (-56 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r) :=
              mul_le_mul_of_nonneg_right hexp_neg56 (Real.exp_pos _).le
          _ = Real.exp (-idealExp σ m_j c_frac s_bit G r + (-(2 : ℝ) ^ (-56 : ℤ))) := by
              rw [Real.exp_add, mul_comm]
          _ ≤ Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r) := Real.exp_le_exp.mpr hdiff
      have hsub : 0 ≤ (2 : ℝ) ^ (-137 : ℤ) * proposalProb m_j G := by positivity
      calc (1 - (2 : ℝ) ^ (-55 : ℤ)) *
              (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r)) -
              (2 : ℝ) ^ (-137 : ℤ) * proposalProb m_j G
          ≤ (1 - (2 : ℝ) ^ (-55 : ℤ)) *
              (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r)) := by
            linarith
        _ = proposalProb m_j G *
              ((1 - (2 : ℝ) ^ (-55 : ℤ)) * Real.exp (-idealExp σ m_j c_frac s_bit G r)) := by ring
        _ ≤ proposalProb m_j G * Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r) :=
            mul_le_mul_of_nonneg_left hexp hq_nn
    · -- Truncated case: either `G ≥ 24` (`exp(-E) < 2^{-183}`) or `G ≤ 23 ∧ quantExp ≥ 96` (`exp(-E) < 2^{-137}`)
      have hexp_tiny : Real.exp (-idealExp σ m_j c_frac s_bit G r) ≤ (2 : ℝ) ^ (-137 : ℤ) := by
        by_cases hG23 : G ≤ 23
        · have hge96 : (96 : ℝ) ≤ quantExp σ m_j cMax_fp c_fp s_bit G r := by
            by_contra hlt; push Not at hlt; exact h ⟨hG23, hlt⟩
          have harith := klein1D_arith_error_lt_two_neg56 hσ hm hG23 hc hcMax_lo hcMax_hi s_bit r
          have h56_lt1 : (2 : ℝ) ^ (-56 : ℤ) < 1 := by norm_num
          have hE_ge95 : (95 : ℝ) ≤ idealExp σ m_j c_frac s_bit G r := by
            have habs : quantExp σ m_j cMax_fp c_fp s_bit G r - idealExp σ m_j c_frac s_bit G r < 1 :=
              lt_trans (abs_lt.mp harith).2 h56_lt1
            linarith
          exact le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_neg95
        · have hG24 : 24 ≤ G := by omega
          have hrej := (pow2Geom_G_ge_24_E_ge hσ_pos m_j hα_lo hc0 hc1 s_bit hG24 r).2
          have h183 : (2 : ℝ) ^ (-183 : ℤ) ≤ (2 : ℝ) ^ (-137 : ℤ) := by norm_num
          exact le_trans hrej.le h183
      have h1m_le1 : 1 - (2 : ℝ) ^ (-55 : ℤ) ≤ 1 := by
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-55 : ℤ) by positivity]
      have hterm : (1 - (2 : ℝ) ^ (-55 : ℤ)) *
          (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r)) ≤
          (2 : ℝ) ^ (-137 : ℤ) * proposalProb m_j G := by
        calc (1 - (2 : ℝ) ^ (-55 : ℤ)) *
                (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r))
            ≤ 1 * (proposalProb m_j G * Real.exp (-idealExp σ m_j c_frac s_bit G r)) :=
              mul_le_mul_of_nonneg_right h1m_le1 (mul_nonneg hq_nn (Real.exp_pos _).le)
          _ = Real.exp (-idealExp σ m_j c_frac s_bit G r) * proposalProb m_j G := by ring
          _ ≤ (2 : ℝ) ^ (-137 : ℤ) * proposalProb m_j G :=
              mul_le_mul_of_nonneg_right hexp_tiny hq_nn
      linarith
  -- Sum the pointwise bounds over `x : Bool × ℕ × Fin (2 ^ m_j)`
  have hs_q := summable_quantAcceptWeight σ m_j cMax_fp c_fp
  have hs_id := summable_idealAcceptWeight hσ_pos m_j hc0 hc1
  obtain ⟨hs_prop, hsum_prop⟩ := summable_proposalProb m_j
  have hp_hi : quantPAcc σ m_j cMax_fp c_fp ≤
      (1 + (2 : ℝ) ^ (-55 : ℤ)) * idealPAcc σ m_j c_frac := by
    unfold quantPAcc idealPAcc
    rw [← tsum_mul_left]
    exact hs_q.tsum_le_tsum hpt_hi (hs_id.mul_left _)
  have hp_lo : (1 - (2 : ℝ) ^ (-55 : ℤ)) * idealPAcc σ m_j c_frac - (2 : ℝ) ^ (-137 : ℤ) ≤
      quantPAcc σ m_j cMax_fp c_fp := by
    have h1 := ((hs_id.mul_left (1 - (2 : ℝ) ^ (-55 : ℤ))).sub
      (hs_prop.mul_left ((2 : ℝ) ^ (-137 : ℤ)))).tsum_le_tsum hpt_lo hs_q
    rw [(hs_id.mul_left _).tsum_sub (hs_prop.mul_left _), tsum_mul_left, tsum_mul_left, hsum_prop,
      mul_one] at h1
    exact h1
  -- Part 1: `quantPAcc ∈ [3929/10000, 5482/10000]`
  obtain ⟨hid_lo, hid_hi⟩ := pow2Geom_p_acc_bounds hσ m_j hα_lo hα_hi hc0 hc1
  have h1m55_nn : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-55 : ℤ) := by norm_num
  have hq_lo_num : (3929 / 10000 : ℝ) ≤ quantPAcc σ m_j cMax_fp c_fp := by
    have hstep : (1 - (2 : ℝ) ^ (-55 : ℤ)) * (39296 / 100000 : ℝ) - (2 : ℝ) ^ (-137 : ℤ) ≤
        quantPAcc σ m_j cMax_fp c_fp :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hid_lo h1m55_nn) _) hp_lo
    have hnum : (3929 / 10000 : ℝ) ≤
        (1 - (2 : ℝ) ^ (-55 : ℤ)) * (39296 / 100000 : ℝ) - (2 : ℝ) ^ (-137 : ℤ) := by norm_num
    exact le_trans hnum hstep
  have hq_hi_num : quantPAcc σ m_j cMax_fp c_fp ≤ (5482 / 10000 : ℝ) := by
    -- Actually `idealPAcc ≤ (1 + 2e-7) * 0.54815 < 0.548151`, so `(1 + 2^{-55}) * idealPAcc < 0.5482`!
    -- Re-derive tight `idealPAcc ≤ 54816 / 100000` cleanly from `envelope_factor_bounds` + `smoothing_1D_bounds`
    have hsm := smoothing_1D_bounds hσ_pos (-c_frac)
    dsimp only at hsm
    have hsm' : (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) ≤ σ * (1 + δ_sm) := by
      simpa [sub_eq_add_neg, δ_sm] using hsm.2
    have hδ_le : δ_sm ≤ 2 / 10 ^ 7 := delta_smooth_le_of_cK hσ
    have hsig_div : σ / D =
        Real.sqrt (2 * Real.pi) / (4 * alphaOf σ m_j * Real.exp (cMaxOf (alphaOf σ m_j))) := by
      dsimp only [D]; unfold alphaOf tauOfSigma
      have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      field_simp [hσ_pos.ne', hsq.ne', (Real.exp_pos _).ne',
        (pow_pos (by norm_num : (0 : ℝ) < 2) m_j).ne']
    obtain ⟨_, hg_hi⟩ := envelope_factor_bounds hα_lo hα_hi
    have hid_tight : idealPAcc σ m_j c_frac ≤ 54816 / 100000 := by
      rw [idealPAcc_eq hσ_pos m_j hc0 hc1]
      have h1 : (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) / D ≤ (1 + δ_sm) * (σ / D) := by
        rw [mul_div_assoc', mul_comm (1 + δ_sm) σ]
        exact div_le_div_of_nonneg_right hsm' hD_pos.le
      rw [hsig_div] at h1
      have h2 : (1 + δ_sm) * (Real.sqrt (2 * Real.pi) /
          (4 * alphaOf σ m_j * Real.exp (cMaxOf (alphaOf σ m_j)))) ≤
          (1 + 2 / 10 ^ 7 : ℝ) * (54815 / 100000 : ℝ) :=
        mul_le_mul (by linarith) hg_hi (by positivity) (by linarith)
      have h3 : (1 + 2 / 10 ^ 7 : ℝ) * (54815 / 100000 : ℝ) ≤ 54816 / 100000 := by norm_num
      exact le_trans h1 (le_trans h2 h3)
    have hstep := le_trans hp_hi (mul_le_mul_of_nonneg_left hid_tight (by positivity))
    have hnum : (1 + (2 : ℝ) ^ (-55 : ℤ)) * (54816 / 100000 : ℝ) ≤ 5482 / 10000 := by norm_num
    exact le_trans hstep hnum
  -- Part 2: Partition function `D * quantPAcc` bounds around `σ`!
  have hsm := smoothing_1D_bounds hσ_pos (-c_frac)
  dsimp only at hsm
  have hsm' : σ * (1 - δ_sm) ≤ (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) ∧
      (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) ≤ σ * (1 + δ_sm) := by
    simpa [sub_eq_add_neg, δ_sm] using hsm
  have hD_ideal : D * idealPAcc σ m_j c_frac = ∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac) := by
    rw [idealPAcc_eq hσ_pos m_j hc0 hc1]; dsimp only [D]; field_simp [hD_pos.ne']
  have hD_le_3sig : D ≤ 3 * σ := by
    have hsig_div : σ / D =
        Real.sqrt (2 * Real.pi) / (4 * alphaOf σ m_j * Real.exp (cMaxOf (alphaOf σ m_j))) := by
      dsimp only [D]; unfold alphaOf tauOfSigma
      have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      field_simp [hσ_pos.ne', hsq.ne', (Real.exp_pos _).ne',
        (pow_pos (by norm_num : (0 : ℝ) < 2) m_j).ne']
    have hg_lo := (envelope_factor_bounds hα_lo hα_hi).1
    have hge_third : (1 / 3 : ℝ) ≤ σ / D := by linarith [hsig_div, hg_lo]
    have h1 := (le_div_iff₀ hD_pos).mp hge_third
    linarith
  have hZ_lo : σ * ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) ≤
      D * quantPAcc σ m_j cMax_fp c_fp := by
    have h1 : (1 - (2 : ℝ) ^ (-55 : ℤ)) * (D * idealPAcc σ m_j c_frac) -
        D * (2 : ℝ) ^ (-137 : ℤ) ≤ D * quantPAcc σ m_j cMax_fp c_fp := by
      calc (1 - (2 : ℝ) ^ (-55 : ℤ)) * (D * idealPAcc σ m_j c_frac) - D * (2 : ℝ) ^ (-137 : ℤ)
          = D * ((1 - (2 : ℝ) ^ (-55 : ℤ)) * idealPAcc σ m_j c_frac - (2 : ℝ) ^ (-137 : ℤ)) := by ring
        _ ≤ D * quantPAcc σ m_j cMax_fp c_fp := mul_le_mul_of_nonneg_left hp_lo hD_pos.le
    rw [hD_ideal] at h1
    have h2 : (1 - (2 : ℝ) ^ (-55 : ℤ)) * (σ * (1 - δ_sm)) ≤
        (1 - (2 : ℝ) ^ (-55 : ℤ)) * (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) :=
      mul_le_mul_of_nonneg_left hsm'.1 h1m55_nn
    have h3 : D * (2 : ℝ) ^ (-137 : ℤ) ≤ σ * (2 : ℝ) ^ (-130 : ℤ) := by
      calc D * (2 : ℝ) ^ (-137 : ℤ) ≤ (3 * σ) * (2 : ℝ) ^ (-137 : ℤ) :=
            mul_le_mul_of_nonneg_right hD_le_3sig (by positivity)
        _ = σ * (3 * (2 : ℝ) ^ (-137 : ℤ)) := by ring
        _ ≤ σ * (2 : ℝ) ^ (-130 : ℤ) :=
            mul_le_mul_of_nonneg_left (by norm_num) hσ_pos.le
    calc σ * ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))
        = (1 - (2 : ℝ) ^ (-55 : ℤ)) * (σ * (1 - δ_sm)) - σ * (2 : ℝ) ^ (-130 : ℤ) := by ring
      _ ≤ (1 - (2 : ℝ) ^ (-55 : ℤ)) * (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) -
            D * (2 : ℝ) ^ (-137 : ℤ) := sub_le_sub h2 h3
      _ ≤ D * quantPAcc σ m_j cMax_fp c_fp := h1
  have hZ_hi : D * quantPAcc σ m_j cMax_fp c_fp ≤
      σ * ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ))) := by
    have h1 : D * quantPAcc σ m_j cMax_fp c_fp ≤
        (1 + (2 : ℝ) ^ (-55 : ℤ)) * (D * idealPAcc σ m_j c_frac) := by
      calc D * quantPAcc σ m_j cMax_fp c_fp
          ≤ D * ((1 + (2 : ℝ) ^ (-55 : ℤ)) * idealPAcc σ m_j c_frac) :=
            mul_le_mul_of_nonneg_left hp_hi hD_pos.le
        _ = (1 + (2 : ℝ) ^ (-55 : ℤ)) * (D * idealPAcc σ m_j c_frac) := by ring
    rw [hD_ideal] at h1
    calc D * quantPAcc σ m_j cMax_fp c_fp
        ≤ (1 + (2 : ℝ) ^ (-55 : ℤ)) * (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) - c_frac)) := h1
      _ ≤ (1 + (2 : ℝ) ^ (-55 : ℤ)) * (σ * (1 + δ_sm)) :=
          mul_le_mul_of_nonneg_left hsm'.2 (by positivity)
      _ = σ * ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ))) := by ring
  exact ⟨hq_lo_num, hq_hi_num, hZ_lo, hZ_hi⟩

/-- **1D Quantized Conditional Density Bridge (`klein1D_quant_cond_bounds`):**
Directly produces the EXACT two-sided inequality required by `KleinND.QuantKlein1DCond`:
- **Upper bound holds UNCONDITIONALLY for EVERY `k : ℤ`** (even truncated points where `quantCondPMF = 0`!),
- **Lower bound holds for every `k : ℤ` whose proposal satisfies `G ≤ 23 ∧ quantExp < 96`**. -/
theorem klein1D_quant_cond_bounds {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {m_j c_fp cMax_fp : ℕ} (hm : m_j ≤ 13) (hc : c_fp < 2 ^ 46)
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ m_j) (hα_hi : alphaOf σ m_j ≤ Real.sqrt 2)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) ≤ cMax_fp)
    (hcMax_hi : cMax_fp ≤ Nat.ceil (cMaxOf (alphaOf σ m_j) * (2 : ℝ) ^ 64) + 3)
    (z_base : ℤ) (c_exact : ℝ)
    (hcenter : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - c_exact| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ))
    (k : ℤ) :
    let δ_sm : ℝ := 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))
    let w : ℝ := gaussianRho1D σ ((k : ℝ) - c_exact)
    let x := (pow2GeomIndex m_j).symm (k - z_base)
    0 ≤ quantCondPMF σ m_j cMax_fp c_fp z_base k ∧
    quantCondPMF σ m_j cMax_fp c_fp z_base k ≤
      (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
        ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) * (w / σ) ∧
    (x.2.1 ≤ 23 ∧ quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 96 →
      (Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
        ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ)))) * (w / σ) ≤
      quantCondPMF σ m_j cMax_fp c_fp z_base k) := by
  intro δ_sm w x
  have hσ_pos : 0 < σ := by linarith
  set D : ℝ := 4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ m_j))
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  obtain ⟨hp_lo, _, hZ_lo, hZ_hi⟩ :=
    klein1D_quant_p_acc_and_Z_bounds hσ hm hc hα_lo hα_hi hcMax_lo hcMax_hi
  have hp_pos : 0 < quantPAcc σ m_j cMax_fp c_fp := lt_of_lt_of_le (by norm_num) hp_lo
  have hZ_pos : 0 < D * quantPAcc σ m_j cMax_fp c_fp := mul_pos hD_pos hp_pos
  have hδ_le : δ_sm ≤ 2 / 10 ^ 7 := delta_smooth_le_of_cK hσ
  have hδ_nn : 0 ≤ δ_sm := by
    dsimp only [δ_sm]
    have hr : Real.exp (-Real.pi * σ ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ_pos])
    exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)
  have hden_lo_pos : 0 < (1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have h55 : (2 : ℝ) ^ (-55 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have h130 : (2 : ℝ) ^ (-130 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have hprod : (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) ≤
        (1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hgt : (1 / 10 ^ 10 : ℝ) < (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) := by norm_num
    exact sub_pos.mpr (lt_of_lt_of_le (lt_trans h130 hgt) hprod)
  have hcond_nn : 0 ≤ quantCondPMF σ m_j cMax_fp c_fp z_base k := by
    unfold quantCondPMF quantAcceptWeight
    refine div_nonneg ?_ hp_pos.le
    split_ifs
    · exact mul_nonneg (by unfold proposalProb; positivity) (Real.exp_pos _).le
    · exact le_rfl
  -- Exact identity for `D * proposalProb m_j x * exp(-quantExp)` when `x = (pow2GeomIndex m_j).symm (k - z_base)`
  have hkx : z_base + pow2GeomIndex m_j x = k := by
    dsimp only [x]; rw [Equiv.apply_symm_apply]; ring
  have hnum_eq : D * (proposalProb m_j x.2.1 * Real.exp (-quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) =
      Real.exp ((Real.pi * ((k : ℝ) - c_exact) ^ 2 / σ ^ 2 - (x.2.1 : ℝ) * Real.log 2 +
        cMaxOf (alphaOf σ m_j)) - quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2) * w := by
    rcases hx_eq : x with ⟨s_bit, G, r⟩
    dsimp only [D, w]; unfold proposalProb gaussianRho1D
    have h2pow : (1 / 2 : ℝ) ^ G = Real.exp (-(G : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow]
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [h2pow]
    have hcancel : (4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ m_j))) *
        (1 / (4 * (2 : ℝ) ^ m_j) * Real.exp (-(G : ℝ) * Real.log 2) *
          Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r)) =
        Real.exp (cMaxOf (alphaOf σ m_j)) * Real.exp (-(G : ℝ) * Real.log 2) *
          Real.exp (-quantExp σ m_j cMax_fp c_fp s_bit G r) := by
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m_j).ne']
    rw [hcancel, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hcond_D : quantCondPMF σ m_j cMax_fp c_fp z_base k =
      (D * quantAcceptWeight σ m_j cMax_fp c_fp x) / (D * quantPAcc σ m_j cMax_fp c_fp) := by
    unfold quantCondPMF; dsimp only [x]
    rw [mul_div_mul_left _ _ hD_pos.ne']
  refine ⟨hcond_nn, ?_, ?_⟩
  · -- Upper bound (unconditional!)
    rw [hcond_D]
    unfold quantAcceptWeight
    split_ifs with hgood
    · have herr := (klein1D_quant_error_lt_two_neg40 hσ hm hgood.1 hc hα_hi hcMax_lo hcMax_hi
        z_base c_exact hcenter x.1 x.2.2).1
      rw [hkx] at herr
      have hdiff_le : (Real.pi * ((k : ℝ) - c_exact) ^ 2 / σ ^ 2 - (x.2.1 : ℝ) * Real.log 2 +
          cMaxOf (alphaOf σ m_j)) - quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2 ≤
          (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
        have h1 := (abs_le.mp herr).1; linarith
      rw [hnum_eq]
      have hnum_le : Real.exp ((Real.pi * ((k : ℝ) - c_exact) ^ 2 / σ ^ 2 -
          (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ m_j)) -
          quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2) * w ≤
          Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * w :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff_le) (Real.exp_pos _).le
      calc Real.exp _ * w / (D * quantPAcc σ m_j cMax_fp c_fp)
          ≤ (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * w) /
              (σ * ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) :=
            div_le_div₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              hnum_le (mul_pos hσ_pos hden_lo_pos) hZ_lo
        _ = (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
              ((1 - δ_sm) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) * (w / σ) := by
            rw [mul_comm σ, div_mul_div_comm]
    · rw [mul_zero, zero_div]
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le hden_lo_pos.le)
        (div_nonneg (Real.exp_pos _).le hσ_pos.le)
  · -- Lower bound (for accepted support `G ≤ 23 ∧ quantExp < 96`)
    intro hgood
    rw [hcond_D]
    unfold quantAcceptWeight
    rw [ite_eq_left_iff.mpr (fun nh => absurd hgood nh), hnum_eq]
    have herr := (klein1D_quant_error_lt_two_neg40 hσ hm hgood.1 hc hα_hi hcMax_lo hcMax_hi
      z_base c_exact hcenter x.1 x.2.2).1
    rw [hkx] at herr
    have hdiff_ge : -(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤
        (Real.pi * ((k : ℝ) - c_exact) ^ 2 / σ ^ 2 - (x.2.1 : ℝ) * Real.log 2 +
          cMaxOf (alphaOf σ m_j)) - quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2 := by
      have h2 := (abs_le.mp herr).2; linarith
    have hnum_ge : Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * w ≤
        Real.exp ((Real.pi * ((k : ℝ) - c_exact) ^ 2 / σ ^ 2 -
          (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ m_j)) -
          quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2) * w :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff_ge) (Real.exp_pos _).le
    calc (Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
            ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ)))) * (w / σ)
        = (Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * w) /
            (σ * ((1 + δ_sm) * (1 + (2 : ℝ) ^ (-55 : ℤ)))) := by
          rw [div_mul_div_comm, mul_comm _ σ]
      _ ≤ Real.exp _ * w / (D * quantPAcc σ m_j cMax_fp c_fp) :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnum_ge hZ_pos hZ_hi

end Submission.Math.Klein1D
