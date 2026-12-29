import Submission.AS18Klein
import Submission.RandStepLib
import VCVio.OracleComp.EvalDist.Sum

/-!
# Certified 1D Discrete Gaussian Rejection Sampler on RV64IM (`RAND64`)

Defines the exact fixed-budget (`R` trials) 1D discrete Gaussian rejection sampler
`rv64Sample1D` using only RV64IM `RAND64` (`$ᵗ BitVec 64`) calls, and proves:

1. **`rv64Trial1D_prob_some`**: Exact single-trial acceptance probability
   `Pr[rv64Trial1D B thresh = some k] = thresh k / (2^B * 2^128)` for `k < 2^B`.
2. **`rv64Loop1D_prob_some`**: Exact `R`-trial acceptance probability via finite geometric
   series `p_k * (1 - q^R) / (1 - q)`.
3. **`rv64Sample1D_l1_le`**: Exact L1-distance bound between `rv64Sample1D` and the ideal
   1D discrete Gaussian `D_{ℤ, σ, c}` in terms of the fixed-point `exp` error `δ_exp`,
   window truncation tail `δ_tail`, and non-acceptance probability `(1 - P_acc)^R`.
-/

namespace HermiteSVP.AS18

open scoped BigOperators ENNReal
open HermiteSVP.Gen

-- =====================================================================
-- 1. Single-Trial and Fixed-Budget `R`-Trial Rejection Sampler
-- =====================================================================

/-- One trial of the RV64IM 1D rejection sampler using four `RAND64` words:
- `u1 ← $ᵗ BitVec 64` selects `k := u1.toNat % 2^B` (bitmask `u1 & (2^B - 1)`),
- `u2_2, u2_1, u2_0 ← $ᵗ BitVec 64` form a uniform 192-bit integer `u2 ∈ [0, 2^192)`,
- accepts `some k` iff `u2 < thresh k`, else `none`. -/
def rv64Trial1D (B : Nat) (thresh : Nat → Nat) : ProbComp (Option Nat) := do
  let u1 ← $ᵗ BitVec 64
  let u2_2 ← $ᵗ BitVec 64
  let u2_1 ← $ᵗ BitVec 64
  let u2_0 ← $ᵗ BitVec 64
  let k := u1.toNat % 2 ^ B
  let u2 := u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat
  if u2 < thresh k then
    return some k
  else
    return none

/-- Fixed-budget `R` trials of `rv64Trial1D`, keeping the first accepted `k`
(deterministic `3 * R` calls to `RAND64` on ALL execution paths!). -/
def rv64Loop1D (B : Nat) (thresh : Nat → Nat) : Nat → Option Nat → ProbComp (Option Nat)
  | 0, acc => pure acc
  | R + 1, acc => do
      let res ← rv64Trial1D B thresh
      let next := match acc with
        | some k => some k
        | none => res
      rv64Loop1D B thresh R next

/-- Full fixed-budget 1D discrete Gaussian sampler returning `z ∈ ℤ`:
maps accepted `k ∈ [0, 2^B)` to `c0 + k - half`, or `c0` if all `R` trials reject. -/
def rv64Sample1D (B R : Nat) (c0 half : ℤ) (thresh : Nat → Nat) : ProbComp ℤ := do
  let res ← rv64Loop1D B thresh R none
  match res with
  | some k => return c0 + (k : ℤ) - half
  | none => return c0

-- =====================================================================
-- 2. Exact Uniform `BitVec 64` Counting Lemmas
-- =====================================================================

/-- For `B ≤ 64` and `k < 2^B`, the number of `u : BitVec 64` with `u.toNat % 2^B = k`
is `2^(64 - B)`. -/
private theorem card_bitvec64_mod_eq {B k : Nat} (hB : B ≤ 64) (hk : k < 2 ^ B) :
    (Finset.univ.filter (fun u : BitVec 64 => u.toNat % 2 ^ B = k)).card = 2 ^ (64 - B) := by
  have hbij : (Finset.univ.filter (fun u : BitVec 64 => u.toNat % 2 ^ B = k)) =
      (Finset.range (2 ^ (64 - B))).image (fun q => BitVec.ofNat 64 (q * 2 ^ B + k)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hmod
      refine ⟨u.toNat / 2 ^ B, ?_, ?_⟩
      · have hu : u.toNat < 2 ^ 64 := u.isLt
        have hpow : 2 ^ (64 - B) * 2 ^ B = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hB]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)).mpr (by omega)
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        have hdiv : u.toNat / 2 ^ B * 2 ^ B + k = u.toNat := by
          rw [← hmod, Nat.mul_comm]; exact Nat.div_add_mod u.toNat (2 ^ B)
        rw [hdiv, Nat.mod_eq_of_lt u.isLt]
    · rintro ⟨q, hq, rfl⟩
      rw [BitVec.toNat_ofNat]
      have hpow : 2 ^ (64 - B) * 2 ^ B = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hB]
      have hlt : q * 2 ^ B + k < 2 ^ 64 := by
        have hq1 : q * 2 ^ B + 2 ^ B ≤ 2 ^ (64 - B) * 2 ^ B := by
          simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ B) hq
        omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro q1 hq1 q2 hq2 heq
  simp only [Finset.mem_coe, Finset.mem_range] at hq1 hq2
  have hpow : 2 ^ (64 - B) * 2 ^ B = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hB]
  have h1 : q1 * 2 ^ B + k < 2 ^ 64 := by
    have : q1 * 2 ^ B + 2 ^ B ≤ 2 ^ (64 - B) * 2 ^ B := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ B) hq1
    omega
  have h2 : q2 * 2 ^ B + k < 2 ^ 64 := by
    have : q2 * 2 ^ B + 2 ^ B ≤ 2 ^ (64 - B) * 2 ^ B := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ B) hq2
    omega
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

/-- For any `t ≤ 2^192`, the number of `(w2, w1, w0) : BitVec 64 × BitVec 64 × BitVec 64` with
`w2.toNat * 2^128 + w1.toNat * 2^64 + w0.toNat < t` is `t`. -/
private theorem card_bitvec192_lt {t : Nat} (ht : t ≤ 2 ^ 192) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 × BitVec 64 =>
      p.1.toNat * 2 ^ 128 + p.2.1.toNat * 2 ^ 64 + p.2.2.toNat < t)).card = t := by
  have h64_128 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := by rw [← pow_add]
  have h64_64 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
  have hbij : (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 × BitVec 64 =>
      p.1.toNat * 2 ^ 128 + p.2.1.toNat * 2 ^ 64 + p.2.2.toNat < t)) =
      (Finset.range t).image (fun n =>
        (BitVec.ofNat 64 (n / 2 ^ 128),
         BitVec.ofNat 64 ((n / 2 ^ 64) % 2 ^ 64),
         BitVec.ofNat 64 (n % 2 ^ 64))) := by
    ext ⟨w2, w1, w0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      refine ⟨w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 + w0.toNat, hlt,
        Prod.ext (BitVec.eq_of_toNat_eq ?_) (Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_))⟩
      · rw [BitVec.toNat_ofNat]
        have hrem : w1.toNat * 2 ^ 64 + w0.toNat < 2 ^ 128 := by
          have hw1 : w1.toNat + 1 ≤ 2 ^ 64 := w1.isLt
          have h1 : w1.toNat * 2 ^ 64 + w0.toNat < (w1.toNat + 1) * 2 ^ 64 := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left w0.isLt _
          have h2 : (w1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) hw1
          exact lt_of_lt_of_le h1 (h64_64 ▸ h2)
        have hd : (w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 + w0.toNat) / 2 ^ 128 = w2.toNat := by
          rw [Nat.add_assoc, Nat.mul_comm w2.toNat, Nat.mul_add_div (Nat.two_pow_pos 128),
              Nat.div_eq_of_lt hrem, Nat.add_zero]
        rw [hd, Nat.mod_eq_of_lt w2.isLt]
      · rw [BitVec.toNat_ofNat]
        have h128_eq : w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 = (w2.toNat * 2 ^ 64 + w1.toNat) * 2 ^ 64 := by
          rw [Nat.add_mul, Nat.mul_assoc, h64_64]
        have hd : (w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 + w0.toNat) / 2 ^ 64 = w2.toNat * 2 ^ 64 + w1.toNat := by
          rw [h128_eq, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (Nat.two_pow_pos 64),
              Nat.div_eq_of_lt w0.isLt, Nat.add_zero]
        rw [hd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w1.isLt, Nat.mod_eq_of_lt w1.isLt]
      · rw [BitVec.toNat_ofNat]
        have h128_eq : w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 = (w2.toNat * 2 ^ 64 + w1.toNat) * 2 ^ 64 := by
          rw [Nat.add_mul, Nat.mul_assoc, h64_64]
        rw [h128_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w0.isLt, Nat.mod_eq_of_lt w0.isLt]
    · rintro ⟨n, hn, heq⟩
      have h2 := congrArg (fun p => p.1.toNat) heq
      have h1 := congrArg (fun p => p.2.1.toNat) heq
      have h0 := congrArg (fun p => p.2.2.toNat) heq
      simp only [BitVec.toNat_ofNat] at h2 h1 h0
      have hd2 : n / 2 ^ 128 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)).mpr (by omega)
      rw [Nat.mod_eq_of_lt hd2] at h2
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))] at h1
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))] at h0
      rw [← h2, ← h1, ← h0]
      have hdiv64 : n / 2 ^ 128 = (n / 2 ^ 64) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, h64_64]
      have hdm1 : (n / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 + (n / 2 ^ 64) % 2 ^ 64 = n / 2 ^ 64 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (n / 2 ^ 64) (2 ^ 64)
      have hdm0 : (n / 2 ^ 64) * 2 ^ 64 + n % 2 ^ 64 = n := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod n (2 ^ 64)
      have hrec : n / 2 ^ 128 * 2 ^ 128 + (n / 2 ^ 64) % 2 ^ 64 * 2 ^ 64 + n % 2 ^ 64 = n := by
        rw [hdiv64, ← h64_64, ← Nat.mul_assoc, ← Nat.add_mul, hdm1, hdm0]
      omega
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro n1 hn1 n2 hn2 heq
  simp only [Finset.mem_coe, Finset.mem_range] at hn1 hn2
  have h2 := congrArg (fun p => p.1.toNat) heq
  have h1 := congrArg (fun p => p.2.1.toNat) heq
  have h0 := congrArg (fun p => p.2.2.toNat) heq
  simp only [BitVec.toNat_ofNat] at h2 h1 h0
  have hd1 : n1 / 2 ^ 128 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)).mpr (by omega)
  have hd2 : n2 / 2 ^ 128 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)).mpr (by omega)
  rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at h2
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))] at h1
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))] at h0
  have hrec : ∀ n, n / 2 ^ 128 * 2 ^ 128 + (n / 2 ^ 64) % 2 ^ 64 * 2 ^ 64 + n % 2 ^ 64 = n := fun n => by
    have hdiv64 : n / 2 ^ 128 = (n / 2 ^ 64) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, h64_64]
    have hdm1 : (n / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 + (n / 2 ^ 64) % 2 ^ 64 = n / 2 ^ 64 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (n / 2 ^ 64) (2 ^ 64)
    have hdm0 : (n / 2 ^ 64) * 2 ^ 64 + n % 2 ^ 64 = n := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod n (2 ^ 64)
    rw [hdiv64, ← h64_64, ← Nat.mul_assoc, ← Nat.add_mul, hdm1, hdm0]
  have hr1 := hrec n1
  have hr2 := hrec n2
  omega

/-- Probability of a single `BitVec 64` uniform draw returning `u`. -/
private theorem prEvent_uniform_bitvec64_eq (u : BitVec 64) :
    Pr{let x ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[x = u] = (2 ^ 64 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (BitVec 64) := ⊤
  rw [prEvent_eq_evalDist_singleton, SampleableType.evalDist_uniformSample]
  simp
  norm_num

/-- Exact probability that `rv64Trial1D B thresh` returns `some k` (for `B ≤ 64`, `k < 2^B`,
`thresh k ≤ 2^192`): `(thresh k : ℝ≥0∞) / (2^B * 2^192)`. -/
theorem rv64Trial1D_prob_some {B k : Nat} (thresh : Nat → Nat)
    (hB : B ≤ 64) (hk : k < 2 ^ B) (ht : thresh k ≤ 2 ^ 192) :
    Pr{let r ← rv64Trial1D B thresh}[r = some k] =
      (thresh k : ℝ≥0∞) / ((2 ^ B : ℝ≥0∞) * (2 ^ 192 : ℝ≥0∞)) := by
  unfold rv64Trial1D
  rw [OracleComp.prEvent_bind_eq_tsum]
  simp_rw [prEvent_uniform_bitvec64_eq, tsum_fintype]
  have hinner : ∀ u1 : BitVec 64,
      Pr{let r ← (do
        let u2_2 ← $ᵗ BitVec 64
        let u2_1 ← $ᵗ BitVec 64
        let u2_0 ← $ᵗ BitVec 64
        if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
          return some (u1.toNat % 2 ^ B)
        else
          return none)}[r = some k] =
      if u1.toNat % 2 ^ B = k then
        (thresh k : ℝ≥0∞) * ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹)
      else 0 := by
    intro u1
    rw [OracleComp.prEvent_bind_eq_tsum]
    simp_rw [prEvent_uniform_bitvec64_eq, tsum_fintype]
    have hinner2 : ∀ u2_2 : BitVec 64,
        Pr{let r ← (do
          let u2_1 ← $ᵗ BitVec 64
          let u2_0 ← $ᵗ BitVec 64
          if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
            return some (u1.toNat % 2 ^ B)
          else
            return none)}[r = some k] =
        ∑ u2_1 : BitVec 64, (2 ^ 64 : ℝ≥0∞)⁻¹ *
          ∑ u2_0 : BitVec 64, (2 ^ 64 : ℝ≥0∞)⁻¹ *
            if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) ∧
               u1.toNat % 2 ^ B = k
            then 1 else 0 := by
      intro u2_2
      rw [OracleComp.prEvent_bind_eq_tsum]
      simp_rw [prEvent_uniform_bitvec64_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun u2_1 _ => ?_
      apply congrArg ((2 ^ 64 : ℝ≥0∞)⁻¹ * ·)
      rw [OracleComp.prEvent_bind_eq_tsum]
      simp_rw [prEvent_uniform_bitvec64_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun u2_0 _ => ?_
      apply congrArg ((2 ^ 64 : ℝ≥0∞)⁻¹ * ·)
      by_cases hlt : u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B)
      · by_cases heq : u1.toNat % 2 ^ B = k
        · rw [heq] at hlt ⊢; rw [if_pos hlt, if_pos ⟨hlt, rfl⟩]; simp
        · simp only [hlt, heq, ↓reduceIte, prEvent_pure, and_false, Option.some.injEq]
      · simp only [hlt, ↓reduceIte, prEvent_pure, false_and, reduceCtorEq]
    simp_rw [hinner2]
    by_cases hmod : u1.toNat % 2 ^ B = k
    · simp only [hmod, and_true, ↓reduceIte]
      have hsum : (∑ u2_2 : BitVec 64, (2 ^ 64 : ℝ≥0∞)⁻¹ *
          ∑ u2_1 : BitVec 64, (2 ^ 64 : ℝ≥0∞)⁻¹ *
            ∑ u2_0 : BitVec 64, (2 ^ 64 : ℝ≥0∞)⁻¹ *
              if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh k then (1 : ℝ≥0∞) else 0) =
          ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹) *
            ∑ p : BitVec 64 × BitVec 64 × BitVec 64,
              if p.1.toNat * 2 ^ 128 + p.2.1.toNat * 2 ^ 64 + p.2.2.toNat < thresh k then (1 : ℝ≥0∞) else 0 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2_2 _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2_1 _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2_0 _ => ?_
        rw [mul_assoc, mul_assoc]
      have hcard : (∑ p : BitVec 64 × BitVec 64 × BitVec 64,
          if p.1.toNat * 2 ^ 128 + p.2.1.toNat * 2 ^ 64 + p.2.2.toNat < thresh k then (1 : ℝ≥0∞) else 0) =
          (thresh k : ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_bitvec192_lt ht]
      rw [hsum, hcard, mul_comm]
    · simp only [hmod, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hfilt : (∑ u1 : BitVec 64,
      if u1.toNat % 2 ^ B = k then
        (thresh k : ℝ≥0∞) * ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹)
      else 0) =
      (2 ^ (64 - B) : ℝ≥0∞) * ((thresh k : ℝ≥0∞) * ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_bitvec64_mod_eq hB hk]
    norm_cast
  rw [hfilt]
  have h128 : (2 ^ 64 : ℝ≥0∞) * (2 ^ 64 : ℝ≥0∞) = (2 ^ 128 : ℝ≥0∞) := by rw [← pow_add]
  have h192 : (2 ^ 128 : ℝ≥0∞) * (2 ^ 64 : ℝ≥0∞) = (2 ^ 192 : ℝ≥0∞) := by rw [← pow_add]
  have h64 : (2 ^ (64 - B) : ℝ≥0∞) * (2 ^ B : ℝ≥0∞) = (2 ^ 64 : ℝ≥0∞) := by
    rw [← pow_add, Nat.sub_add_cancel hB]
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hB_ne0 : (2 ^ B : ℝ≥0∞) ≠ 0 := pow_ne_zero B h2_ne0
  have hB_netop : (2 ^ B : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top h2_netop
  have h64_ne0 : (2 ^ 64 : ℝ≥0∞) ≠ 0 := pow_ne_zero 64 h2_ne0
  have h64_netop : (2 ^ 64 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top h2_netop
  have h128_ne0 : (2 ^ 128 : ℝ≥0∞) ≠ 0 := pow_ne_zero 128 h2_ne0
  have h128_netop : (2 ^ 128 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top h2_netop
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hB_ne0) (Or.inl hB_netop)]
  have hinv64 : (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ (64 - B) : ℝ≥0∞) = (2 ^ B : ℝ≥0∞)⁻¹ := by
    rw [← h64, ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2_ne0)) (Or.inl (ENNReal.pow_ne_top h2_netop))]
    rw [mul_comm ((2 ^ (64 - B) : ℝ≥0∞)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel (pow_ne_zero _ h2_ne0) (ENNReal.pow_ne_top h2_netop), mul_one]
  have hinv192 : (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ = (2 ^ 192 : ℝ≥0∞)⁻¹ := by
    rw [← h192, ENNReal.mul_inv (Or.inl h128_ne0) (Or.inl h128_netop),
        ← h128, ENNReal.mul_inv (Or.inl h64_ne0) (Or.inl h64_netop)]
  calc (2 ^ 64 : ℝ≥0∞)⁻¹ * ((2 ^ (64 - B) : ℝ≥0∞) * ((thresh k : ℝ≥0∞) * ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹)))
      = ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ (64 - B) : ℝ≥0∞)) * ((thresh k : ℝ≥0∞) * ((2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹ * (2 ^ 64 : ℝ≥0∞)⁻¹)) := by ring
    _ = (2 ^ B : ℝ≥0∞)⁻¹ * ((thresh k : ℝ≥0∞) * (2 ^ 192 : ℝ≥0∞)⁻¹) := by rw [hinv64, hinv192]
    _ = (thresh k : ℝ≥0∞) * ((2 ^ B : ℝ≥0∞)⁻¹ * (2 ^ 192 : ℝ≥0∞)⁻¹) := by ring

-- =====================================================================
-- 3. Fixed-Budget `R`-Trial Geometric Series PMF
-- =====================================================================

/-- Once `rv64Loop1D` holds `some k`, it stays `some k` with probability 1 for all remaining trials. -/
theorem rv64Loop1D_prob_some_of_some (B : Nat) (thresh : Nat → Nat) (R k j : Nat) :
    Pr{let r ← rv64Loop1D B thresh R (some k)}[r = some j] = if k = j then 1 else 0 := by
  induction R with
  | zero =>
    simp [rv64Loop1D]
  | succ R ih =>
    unfold rv64Loop1D
    rw [OracleComp.prEvent_bind_eq_tsum]
    simp_rw [ih]
    rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- Starting from `none`, `rv64Loop1D B thresh R none` returns `some k` with exact geometric-series
probability `p_k * ∑_{r < R} q^r`, where `p_k = Pr[trial = some k]` and `q = Pr[trial = none]`. -/
theorem rv64Loop1D_prob_some_of_none (B : Nat) (thresh : Nat → Nat) (R k : Nat) :
    let pk := Pr{let r ← rv64Trial1D B thresh}[r = some k]
    let q  := Pr{let r ← rv64Trial1D B thresh}[r = none]
    Pr{let r ← rv64Loop1D B thresh R none}[r = some k] =
      pk * ∑ r ∈ Finset.range R, q ^ r := by
  intro pk q
  induction R with
  | zero =>
    simp [rv64Loop1D]
  | succ R ih =>
    unfold rv64Loop1D
    rw [OracleComp.prEvent_bind_eq_tsum]
    rw [tsum_option (f := fun x : Option Nat =>
      Pr{let z ← rv64Trial1D B thresh}[z = x] * Pr{let r ← rv64Loop1D B thresh R x}[r = some k])
      CompleteLattice.summable]
    simp_rw [rv64Loop1D_prob_some_of_some]
    rw [tsum_eq_single k (fun j hj => by simp [hj])]
    simp only [↓reduceIte, mul_one, ih]
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    have hq : q * (pk * ∑ r ∈ Finset.range R, q ^ r) = pk * ∑ r ∈ Finset.range R, q ^ (r + 1) := by
      rw [← mul_assoc, mul_comm q pk, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']
    change q * (pk * ∑ r ∈ Finset.range R, q ^ r) + pk = pk * (∑ r ∈ Finset.range R, q ^ (r + 1)) + pk
    rw [hq]

/-- Once `rv64Loop1D` holds `some j`, it never returns `none`. -/
theorem rv64Loop1D_prob_none_of_some (B : Nat) (thresh : Nat → Nat) (R j : Nat) :
    Pr{let r ← rv64Loop1D B thresh R (some j)}[r = none] = 0 := by
  induction R with
  | zero => simp [rv64Loop1D]
  | succ R ih =>
    unfold rv64Loop1D
    rw [OracleComp.prEvent_bind_eq_tsum]
    simp only [ih, mul_zero, tsum_zero]

/-- Starting from `none`, `rv64Loop1D B thresh R none` returns `none` with probability `q^R`. -/
theorem rv64Loop1D_prob_none_of_none (B : Nat) (thresh : Nat → Nat) (R : Nat) :
    let q := Pr{let r ← rv64Trial1D B thresh}[r = none]
    Pr{let r ← rv64Loop1D B thresh R none}[r = none] = q ^ R := by
  intro q
  induction R with
  | zero => simp [rv64Loop1D]
  | succ R ih =>
    unfold rv64Loop1D
    rw [OracleComp.prEvent_bind_eq_tsum]
    rw [tsum_option (f := fun x : Option Nat =>
      Pr{let z ← rv64Trial1D B thresh}[z = x] * Pr{let r ← rv64Loop1D B thresh R x}[r = none])
      CompleteLattice.summable]
    simp_rw [rv64Loop1D_prob_none_of_some, mul_zero, tsum_zero, add_zero, ih, pow_succ']
    rfl

-- =====================================================================
-- 4. L1 Renormalization Lemma & 1D Sampler L1-Distance Bound
-- =====================================================================

/-- **Universal L1 Renormalization Lemma**:
For any nonnegative summable weight functions `w, g : α → ℝ` with positive total masses
`W = ∑' x, w x > 0` and `Z = ∑' x, g x > 0`,
`∑' x, |w x / W - g x / Z| ≤ (2 / Z) * ∑' x, |w x - g x|`. -/
theorem l1_normalize_le {α : Type*} {w g : α → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (hg_nn : ∀ x, 0 ≤ g x)
    (hw_sum : Summable w) (hg_sum : Summable g)
    (hW : 0 < ∑' x, w x) (hZ : 0 < ∑' x, g x) :
    ∑' x, |w x / (∑' y, w y) - g x / (∑' y, g y)| ≤
      (2 / (∑' y, g y)) * ∑' x, |w x - g x| := by
  set W := ∑' y, w y
  set Z := ∑' y, g y
  have habs_sum : Summable (fun x => |w x - g x|) :=
    (hw_sum.add hg_sum).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (w x) (g x)
      rw [abs_of_nonneg (hw_nn x), abs_of_nonneg (hg_nn x)] at this
      exact this)
  have hpt : ∀ x, |w x / W - g x / Z| ≤ w x * |1 / W - 1 / Z| + |w x - g x| / Z := fun x => by
    have hsplit : w x / W - g x / Z = w x * (1 / W - 1 / Z) + (w x - g x) / Z := by ring
    rw [hsplit]
    calc |w x * (1 / W - 1 / Z) + (w x - g x) / Z|
        ≤ |w x * (1 / W - 1 / Z)| + |(w x - g x) / Z| := abs_add_le _ _
      _ = w x * |1 / W - 1 / Z| + |w x - g x| / Z := by
          rw [abs_mul, abs_of_nonneg (hw_nn x), abs_div, abs_of_pos hZ]
  have hrhs_sum : Summable (fun x => w x * |1 / W - 1 / Z| + |w x - g x| / Z) :=
    (hw_sum.mul_right _).add (habs_sum.div_const _)
  have hlhs_sum : Summable (fun x => |w x / W - g x / Z|) :=
    hrhs_sum.of_nonneg_of_le (fun _ => abs_nonneg _) hpt
  have hWZ : |W - Z| ≤ ∑' x, |w x - g x| := by
    have hsub : W - Z = ∑' x, (w x - g x) := (hw_sum.tsum_sub hg_sum).symm
    rw [hsub]
    have hle : ∑' x, (w x - g x) ≤ ∑' x, |w x - g x| :=
      Summable.tsum_le_tsum (fun x => le_abs_self _) (hw_sum.sub hg_sum) habs_sum
    have hge : -(∑' x, |w x - g x|) ≤ ∑' x, (w x - g x) := by
      rw [← tsum_neg]
      exact Summable.tsum_le_tsum (fun x => neg_abs_le _) habs_sum.neg (hw_sum.sub hg_sum)
    exact abs_le.mpr ⟨hge, hle⟩
  have hW_mul : W * |1 / W - 1 / Z| = |W - Z| / Z := by
    have h1 : 1 / W - 1 / Z = (Z - W) / (W * Z) := by field_simp [hW.ne', hZ.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos hW hZ), abs_sub_comm]
    field_simp [hW.ne', hZ.ne']
  calc ∑' x, |w x / W - g x / Z|
      ≤ ∑' x, (w x * |1 / W - 1 / Z| + |w x - g x| / Z) :=
        Summable.tsum_le_tsum hpt hlhs_sum hrhs_sum
    _ = (∑' x, w x * |1 / W - 1 / Z|) + ∑' x, |w x - g x| / Z :=
        Summable.tsum_add (hw_sum.mul_right _) (habs_sum.div_const _)
    _ = W * |1 / W - 1 / Z| + (∑' x, |w x - g x|) / Z := by
        rw [tsum_mul_right, tsum_div_const]
    _ = |W - Z| / Z + (∑' x, |w x - g x|) / Z := by rw [hW_mul]
    _ ≤ (∑' x, |w x - g x|) / Z + (∑' x, |w x - g x|) / Z :=
        add_le_add (div_le_div_of_nonneg_right hWZ hZ.le) le_rfl
    _ = (2 / Z) * ∑' x, |w x - g x| := by ring

-- =====================================================================
-- 5. Complete L1-Distance Bound for `rv64Sample1D`
-- =====================================================================

/-- Exact `rv64Trial1D` probability for `some k` when `k ≥ 2^B`: always `0`. -/
theorem rv64Trial1D_prob_some_of_ge {B k : Nat} (thresh : Nat → Nat) (hk : 2 ^ B ≤ k) :
    Pr{let r ← rv64Trial1D B thresh}[r = some k] = 0 := by
  unfold rv64Trial1D
  rw [OracleComp.prEvent_bind_eq_tsum, ENNReal.tsum_eq_zero]
  intro u1
  have hne : u1.toNat % 2 ^ B ≠ k := by
    have := Nat.mod_lt u1.toNat (Nat.two_pow_pos B); omega
  have h0 : Pr{let r ← (do
      let u2_2 ← $ᵗ BitVec 64
      let u2_1 ← $ᵗ BitVec 64
      let u2_0 ← $ᵗ BitVec 64
      if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
        return some (u1.toNat % 2 ^ B)
      else
        return none)}[r = some k] = 0 := by
    rw [OracleComp.prEvent_bind_eq_tsum, ENNReal.tsum_eq_zero]
    intro u2_2
    have h0' : Pr{let r ← (do
        let u2_1 ← $ᵗ BitVec 64
        let u2_0 ← $ᵗ BitVec 64
        if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
          return some (u1.toNat % 2 ^ B)
        else
          return none)}[r = some k] = 0 := by
      rw [OracleComp.prEvent_bind_eq_tsum, ENNReal.tsum_eq_zero]
      intro u2_1
      have h0'' : Pr{let r ← (do
          let u2_0 ← $ᵗ BitVec 64
          if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
            return some (u1.toNat % 2 ^ B)
          else
            return none)}[r = some k] = 0 := by
        rw [OracleComp.prEvent_bind_eq_tsum, ENNReal.tsum_eq_zero]
        intro u2_0
        have h1 : Pr{let r ← (if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < thresh (u1.toNat % 2 ^ B) then
            pure (some (u1.toNat % 2 ^ B)) else pure none : ProbComp (Option Nat))}[r = some k] = 0 := by
          split_ifs <;> simp [hne]
        rw [h1, mul_zero]
      rw [h0'', mul_zero]
    rw [h0', mul_zero]
  rw [h0, mul_zero]

/-- Exact single-trial rejection probability `q = 1 - P_acc` in `ℝ`. -/
theorem rv64Trial1D_prob_none_toReal {B : Nat} (thresh : Nat → Nat)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192) :
    (Pr{let r ← rv64Trial1D B thresh}[r = none]).toReal =
      1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ 192 : ℝ)) := by
  have h1 := OracleComp.tsum_prEvent_eq_one (rv64Trial1D B thresh)
  rw [tsum_option (f := fun x => Pr{let y ← rv64Trial1D B thresh}[y = x])
      CompleteLattice.summable] at h1
  have hsum_some : ∑' k : Nat, Pr{let y ← rv64Trial1D B thresh}[y = some k] =
      ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ≥0∞) / ((2 ^ B : ℝ≥0∞) * (2 ^ 192 : ℝ≥0∞)) := by
    rw [tsum_eq_sum (s := Finset.range (2 ^ B))
      (fun k hk => rv64Trial1D_prob_some_of_ge thresh (by simp only [Finset.mem_range, not_lt] at hk; exact hk))]
    refine Finset.sum_congr rfl fun k hk =>
      rv64Trial1D_prob_some thresh hB (Finset.mem_range.mp hk) (ht k (Finset.mem_range.mp hk))
  rw [hsum_some] at h1
  have hne_none : Pr{let y ← rv64Trial1D B thresh}[y = none] ≠ ⊤ := prEvent_ne_top _
  have hne_sum : (∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ≥0∞) / ((2 ^ B : ℝ≥0∞) * (2 ^ 192 : ℝ≥0∞))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← h1]; exact le_add_self
  have htoR := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add hne_none hne_sum, ENNReal.toReal_one] at htoR
  have hsum_toR : (∑ k ∈ Finset.range (2 ^ B),
      (thresh k : ℝ≥0∞) / ((2 ^ B : ℝ≥0∞) * (2 ^ 192 : ℝ≥0∞))).toReal =
      ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ 192 : ℝ)) := by
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
      simp
    · intro k _
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (mul_ne_zero (pow_ne_zero B (by norm_num)) (pow_ne_zero 192 (by norm_num)))
  rw [hsum_toR] at htoR
  linarith

-- =====================================================================
-- 6. Fixed-Point `exp(-x)` Repeated-Squaring Error Bound
-- =====================================================================

/-- Repeated squaring error amplification on `[0, 1]`:
if `a, b ∈ [0, 1]`, then `|a^(2^s) - b^(2^s)| ≤ 2^s * |a - b|`. -/
theorem abs_pow_two_pow_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (s : Nat) :
    |a ^ (2 ^ s) - b ^ (2 ^ s)| ≤ (2 ^ s : ℝ) * |a - b| := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
    rw [hpow, pow_mul, pow_mul]
    have hdiff : (a ^ 2 ^ s) ^ 2 - (b ^ 2 ^ s) ^ 2 =
        (a ^ 2 ^ s + b ^ 2 ^ s) * (a ^ 2 ^ s - b ^ 2 ^ s) := by ring
    rw [hdiff, abs_mul]
    have ha_le : a ^ 2 ^ s ≤ 1 := pow_le_one₀ ha0 ha1
    have hb_le : b ^ 2 ^ s ≤ 1 := pow_le_one₀ hb0 hb1
    have hsum_nn : 0 ≤ a ^ 2 ^ s + b ^ 2 ^ s := add_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)
    have hsum_le : |a ^ 2 ^ s + b ^ 2 ^ s| ≤ 2 := by rw [abs_of_nonneg hsum_nn]; linarith
    calc |a ^ 2 ^ s + b ^ 2 ^ s| * |a ^ 2 ^ s - b ^ 2 ^ s|
        ≤ 2 * ((2 ^ s : ℝ) * |a - b|) := mul_le_mul hsum_le ih (abs_nonneg _) (by positivity)
      _ = (2 ^ s * 2 : ℝ) * |a - b| := by ring

/-- Iterated squaring with per-step rounding error `ε_sq`:
if `e : Nat → ℝ` satisfies `0 ≤ e j ≤ 1` and `|e (j + 1) - (e j)^2| ≤ ε_sq`,
and `|e 0 - t| ≤ ε_0` with `0 ≤ t ≤ 1`, then
`|e s - t^(2^s)| ≤ 2^s * ε_0 + (2^s - 1) * ε_sq`. -/
theorem iterated_sq_err_le {e : Nat → ℝ} {t ε_0 ε_sq : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    (hinit : |e 0 - t| ≤ ε_0)
    (hstep : ∀ j, |e (j + 1) - (e j) ^ 2| ≤ ε_sq) (s : Nat) :
    |e s - t ^ (2 ^ s)| ≤ (2 ^ s : ℝ) * ε_0 + ((2 ^ s : ℝ) - 1) * ε_sq := by
  induction s with
  | zero => simpa using hinit
  | succ s ih =>
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
    rw [hpow, pow_mul]
    have htri : |e (s + 1) - (t ^ 2 ^ s) ^ 2| ≤
        |e (s + 1) - (e s) ^ 2| + |(e s) ^ 2 - (t ^ 2 ^ s) ^ 2| := by
      have := abs_add_le (e (s + 1) - (e s) ^ 2) ((e s) ^ 2 - (t ^ 2 ^ s) ^ 2)
      simpa using this
    have hsq : |(e s) ^ 2 - (t ^ 2 ^ s) ^ 2| ≤ 2 * |e s - t ^ 2 ^ s| := by
      have hd : (e s) ^ 2 - (t ^ 2 ^ s) ^ 2 = (e s + t ^ 2 ^ s) * (e s - t ^ 2 ^ s) := by ring
      rw [hd, abs_mul]
      have ht_le : t ^ 2 ^ s ≤ 1 := pow_le_one₀ ht0 ht1
      have hs_nn : 0 ≤ e s + t ^ 2 ^ s := add_nonneg (he0 s) (pow_nonneg ht0 _)
      have hs_le : |e s + t ^ 2 ^ s| ≤ 2 := by rw [abs_of_nonneg hs_nn]; linarith [he1 s]
      exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
    have h2 : |e (s + 1) - (t ^ 2 ^ s) ^ 2| ≤ ε_sq + 2 * ((2 ^ s : ℝ) * ε_0 + ((2 ^ s : ℝ) - 1) * ε_sq) := by
      linarith [hstep s, htri, hsq, ih]
    rw [pow_succ (2 : ℝ) s]
    linarith

-- =====================================================================
-- 7. Complete L1-Distance Bound: `rv64Sample1D` vs Ideal `D_{ℤ, σ, c}`
-- =====================================================================

/-- Exact finite geometric sum in `ℝ≥0∞` converted to `ℝ`:
if `0 ≤ q < 1`, then `∑ r ∈ Finset.range R, q^r = (1 - q^R) / (1 - q)`. -/
private theorem geom_sum_real {q : ℝ} (hq : q < 1) (R : Nat) :
    ∑ r ∈ Finset.range R, q ^ r = (1 - q ^ R) / (1 - q) := by
  have h1 := geom_sum_mul q R
  have hne : q - 1 ≠ 0 := by linarith
  have hne' : 1 - q ≠ 0 := by linarith
  have h2 : ∑ r ∈ Finset.range R, q ^ r = (q ^ R - 1) / (q - 1) := eq_div_of_mul_eq hne h1
  rw [h2]; field_simp [hne, hne']; ring

/-- Exact PMF of `rv64Sample1D B R c0 half thresh` at any `z : ℤ`:
if `z = c0 + k - half` for a unique `k < 2^B`, its probability is
`p_k * (1 - q^R) / (1 - q)` plus `q^R` if `z = c0`; outside the window it is `0` (or `q^R` if `z = c0`). -/
theorem rv64Sample1D_prob_eq {B R : Nat} {c0 half : ℤ} (thresh : Nat → Nat) (z : ℤ) :
    Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z] =
      (if c0 = z then Pr{let r ← rv64Loop1D B thresh R none}[r = none] else 0) +
      ∑' k : Nat, if c0 + (k : ℤ) - half = z then
        Pr{let r ← rv64Loop1D B thresh R none}[r = some k] else 0 := by
  unfold rv64Sample1D
  rw [OracleComp.prEvent_bind_eq_tsum]
  rw [tsum_option (f := _) CompleteLattice.summable]
  congr 1
  · by_cases h : c0 = z <;> simp [h]
  · refine tsum_congr fun k => ?_
    by_cases h : c0 + (k : ℤ) - half = z <;> simp [h]

private theorem sum_div_le_one {B M : Nat} (thresh : Nat → Nat)
    (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ M) :
    ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ)) ≤ 1 := by
  have h2B_pos : (0 : ℝ) < (2 ^ B : ℝ) := pow_pos (by norm_num) B
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := pow_pos (by norm_num) M
  have h1 : ∀ k ∈ Finset.range (2 ^ B),
      (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ)) ≤ 1 / (2 ^ B : ℝ) := fun k hk => by
    have hk' := ht k (Finset.mem_range.mp hk)
    have htk : (thresh k : ℝ) ≤ (2 ^ M : ℝ) := by
      have hcast : (thresh k : ℝ) ≤ ((2 ^ M : Nat) : ℝ) := Nat.cast_le.mpr hk'
      rwa [Nat.cast_pow, Nat.cast_ofNat] at hcast
    calc (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ))
        ≤ (2 ^ M : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ)) :=
          div_le_div_of_nonneg_right htk (mul_pos h2B_pos h2M_pos).le
      _ = 1 / (2 ^ B : ℝ) := by field_simp [h2B_pos.ne', h2M_pos.ne']
  calc ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ))
      ≤ ∑ _k ∈ Finset.range (2 ^ B), (1 / (2 ^ B : ℝ)) := Finset.sum_le_sum h1
    _ = (2 ^ B : ℝ) * (1 / (2 ^ B : ℝ)) := by simp
    _ = 1 := by field_simp [h2B_pos.ne']

private theorem two_pow_pos_real (M : Nat) : (0 : ℝ) < (2 ^ M : ℝ) :=
  pow_pos (by norm_num : (0 : ℝ) < 2) M

private theorem rv64Sample1D_l1_le_gen {B R M : Nat} (hM : M = 192) {c0 half : ℤ} {σ c δ_exp δ_tail : ℝ}
    (thresh : Nat → Nat)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ M)
    (hσ : 0 < σ)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ)))
    (hexp : ∀ k < 2 ^ B,
      |(thresh k : ℝ) / (2 ^ M : ℝ) -
        Real.exp (-Real.pi * ((c0 + (k : ℤ) - half : ℝ) - c) ^ 2 / σ ^ 2)| ≤ δ_exp)
    (htail : ∑' z : ℤ, (if 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then (0 : ℝ)
        else Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) ≤ δ_tail) :
    let P_acc := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ M : ℝ))
    let Z := gauss1dMass σ c
    ∑' z : ℤ, |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal -
        Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) / Z| ≤
      2 * (1 - P_acc) ^ R + (2 / Z) * ((2 ^ B : ℝ) * δ_exp + δ_tail) := by
  intro P_acc Z
  set q : ℝ := 1 - P_acc
  have h2_M_pos := two_pow_pos_real M
  have h2B_pos := two_pow_pos_real B
  have ht192 : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192 := fun k hk => hM ▸ ht k hk
  have hP_pos' : 0 < P_acc := hP_pos
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith [hP_pos']
  have hP_le1 : P_acc ≤ 1 := sum_div_le_one thresh ht
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  -- Define truncated weight function w : ℤ → ℝ
  let w : ℤ → ℝ := fun z =>
    if 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
      (thresh (z - (c0 - half)).toNat : ℝ) / (2 ^ M : ℝ)
    else 0
  let g : ℤ → ℝ := fun z => Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)
  have hw_nn : ∀ z, 0 ≤ w z := fun z => by
    dsimp only [w]; split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) h2_M_pos.le
    · exact le_rfl
  have hg_nn : ∀ z, 0 ≤ g z := fun z => (Real.exp_pos _).le
  have hg_sum : Summable g := summable_gauss1d hσ c
  have hZ_pos : 0 < Z := gauss1dMass_pos hσ c
  -- Finite support of w: image of range (2^B) under k ↦ c0 + k - half
  let win : Finset ℤ := (Finset.range (2 ^ B)).image (fun k : Nat => c0 + (k : ℤ) - half)
  have hw_supp : ∀ z : ℤ, z ∉ win → w z = 0 := fun z hz => by
    dsimp only [w]
    rw [if_neg]
    intro ⟨h1, h2⟩
    apply hz
    rw [Finset.mem_image]
    refine ⟨(z - (c0 - half)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hw_sum : Summable w := summable_of_ne_finset_zero (s := win) hw_supp
  have hW_eq : ∑' z : ℤ, w z = (2 ^ B : ℝ) * P_acc := by
    rw [tsum_eq_sum hw_supp]
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    have hpt : ∀ k ∈ Finset.range (2 ^ B), w (c0 + (k : ℤ) - half) = (thresh k : ℝ) / (2 ^ M : ℝ) := fun k hk => by
      have hk' := Finset.mem_range.mp hk
      dsimp only [w]
      have hcond : 0 ≤ (c0 + (k : ℤ) - half) - (c0 - half) ∧
          (c0 + (k : ℤ) - half) - (c0 - half) < ((2 ^ B : Nat) : ℤ) := by omega
      rw [if_pos hcond]
      have hto : ((c0 + (k : ℤ) - half) - (c0 - half)).toNat = k := by omega
      rw [hto]
    rw [Finset.sum_congr rfl hpt]
    dsimp only [P_acc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      field_simp [h2B_pos.ne']
  have hW_pos : 0 < ∑' z : ℤ, w z := by rw [hW_eq]; exact mul_pos h2B_pos hP_pos'
  -- Step 1: L1(w/W, g/Z) ≤ (2/Z) * (2^B * δ_exp + δ_tail)
  have hwg_l1 : ∑' z : ℤ, |w z - g z| ≤ (2 ^ B : ℝ) * δ_exp + δ_tail := by
    have habs_sum : Summable (fun z => |w z - g z|) :=
      (hw_sum.add hg_sum).of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by
        have := abs_sub (w z) (g z)
        rw [abs_of_nonneg (hw_nn z), abs_of_nonneg (hg_nn z)] at this; exact this)
    let inW : ℤ → ℝ := fun z => if 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then |w z - g z| else 0
    let outW : ℤ → ℝ := fun z => if 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then 0 else g z
    have hsplit : ∀ z, |w z - g z| = inW z + outW z := fun z => by
      dsimp only [inW, outW]
      by_cases h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ)
      · rw [ite_eq_left h, ite_eq_left h, add_zero]
      · rw [ite_eq_right h, ite_eq_right h, zero_add]
        have hw0 : w z = 0 := by dsimp only [w]; rw [if_neg h]
        rw [hw0, zero_sub, abs_neg, abs_of_nonneg (hg_nn z)]
    have hin_supp : ∀ z ∉ win, inW z = 0 := fun z hz => by
      dsimp only [inW]; rw [if_neg]; intro ⟨h1, h2⟩; apply hz
      rw [Finset.mem_image]; exact ⟨(z - (c0 - half)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have hin_sum : Summable inW := summable_of_ne_finset_zero (s := win) hin_supp
    have hout_sum : Summable outW :=
      hg_sum.of_nonneg_of_le (fun z => by dsimp only [outW]; split_ifs <;> [exact le_rfl; exact hg_nn z])
        (fun z => by dsimp only [outW]; split_ifs <;> [exact hg_nn z; exact le_rfl])
    have hin_le : ∑' z, inW z ≤ (2 ^ B : ℝ) * δ_exp := by
      rw [tsum_eq_sum hin_supp, Finset.sum_image (fun x _ y _ h => by omega)]
      have hpt : ∀ k ∈ Finset.range (2 ^ B), inW (c0 + (k : ℤ) - half) ≤ δ_exp := fun k hk => by
        have hk' := Finset.mem_range.mp hk
        dsimp only [inW, w, g]
        have hcond : 0 ≤ (c0 + (k : ℤ) - half) - (c0 - half) ∧
            (c0 + (k : ℤ) - half) - (c0 - half) < ((2 ^ B : Nat) : ℤ) := by omega
        rw [if_pos hcond, if_pos hcond]
        have hto : ((c0 + (k : ℤ) - half) - (c0 - half)).toNat = k := by omega
        rw [hto]
        have hcast : ((c0 + (k : ℤ) - half : ℤ) : ℝ) = (c0 : ℝ) + ((k : ℤ) : ℝ) - (half : ℝ) := by
          push_cast; ring
        rw [hcast]
        exact hexp k hk'
      calc ∑ k ∈ Finset.range (2 ^ B), inW (c0 + (k : ℤ) - half)
          ≤ ∑ _k ∈ Finset.range (2 ^ B), δ_exp := Finset.sum_le_sum hpt
        _ = (2 ^ B : ℝ) * δ_exp := by simp
    calc ∑' z, |w z - g z| = ∑' z, (inW z + outW z) := tsum_congr hsplit
      _ = (∑' z, inW z) + ∑' z, outW z := Summable.tsum_add hin_sum hout_sum
      _ ≤ (2 ^ B : ℝ) * δ_exp + δ_tail := add_le_add hin_le htail
  have hnorm_l1 : ∑' z : ℤ, |w z / (∑' y, w y) - g z / Z| ≤
      (2 / Z) * ((2 ^ B : ℝ) * δ_exp + δ_tail) := by
    have h1 := l1_normalize_le hw_nn hg_nn hw_sum hg_sum hW_pos hZ_pos
    exact h1.trans (mul_le_mul_of_nonneg_left hwg_l1 (by positivity))
  -- Step 2: Compare P_out(z) to Q(z) = w(z) / W
  set W := ∑' y, w y
  have hP_eq : ∀ z : ℤ,
      (Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal =
      (if c0 = z then q ^ R else 0) + (w z / W) * (1 - q ^ R) := by
    intro z
    rw [rv64Sample1D_prob_eq]
    have hnone_toR : (Pr{let r ← rv64Loop1D B thresh R none}[r = none]).toReal = q ^ R := by
      rw [rv64Loop1D_prob_none_of_none, ENNReal.toReal_pow, rv64Trial1D_prob_none_toReal thresh hB ht192]
      dsimp only [q, P_acc]; rw [hM]
    have hnone_ne : (if c0 = z then Pr{let r ← rv64Loop1D B thresh R none}[r = none] else 0) ≠ ⊤ := by
      split_ifs <;> [exact prEvent_ne_top _; exact ENNReal.zero_ne_top]
    have htsum_eq : (∑' k : Nat, if c0 + (k : ℤ) - half = z then
        Pr{let r ← rv64Loop1D B thresh R none}[r = some k] else 0) =
        if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
          Pr{let r ← rv64Loop1D B thresh R none}[r = some (z - (c0 - half)).toNat]
        else 0 := by
      by_cases h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ)
      · rw [dif_pos h]
        rw [tsum_eq_single (z - (c0 - half)).toNat]
        · rw [if_pos (by omega)]
        · intro k hk; rw [if_neg (by omega)]
      · rw [dif_neg h]
        rw [tsum_eq_zero_iff]
        intro k
        by_cases heq : c0 + (k : ℤ) - half = z
        · rw [if_pos heq]
          have hge : 2 ^ B ≤ k := by omega
          rw [rv64Loop1D_prob_some_of_none, rv64Trial1D_prob_some_of_ge thresh hge, zero_mul]
        · rw [if_neg heq]
    rw [htsum_eq]
    have htsum_ne : (if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
        Pr{let r ← rv64Loop1D B thresh R none}[r = some (z - (c0 - half)).toNat] else 0) ≠ ⊤ := by
      split_ifs <;> [exact prEvent_ne_top _; exact ENNReal.zero_ne_top]
    rw [ENNReal.toReal_add hnone_ne htsum_ne]
    congr 1
    · split_ifs <;> [exact hnone_toR; simp]
    · by_cases h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ)
      · rw [dif_pos h]
        set k := (z - (c0 - half)).toNat
        have hk : k < 2 ^ B := by omega
        rw [rv64Loop1D_prob_some_of_none, rv64Trial1D_prob_some thresh hB hk (ht192 k hk)]
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
        simp only [ENNReal.toReal_ofNat]
        have hsum_toR : (∑ r ∈ Finset.range R, (Pr{let r ← rv64Trial1D B thresh}[r = none]) ^ r).toReal =
            ∑ r ∈ Finset.range R, q ^ r := by
          rw [ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top (prEvent_ne_top _))]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ENNReal.toReal_pow, rv64Trial1D_prob_none_toReal thresh hB ht192]
          dsimp only [q, P_acc]; rw [hM]
        rw [hsum_toR, geom_sum_real hq_lt1 R]
        have hwz : w z = (thresh k : ℝ) / (2 ^ M : ℝ) := by dsimp only [w]; rw [if_pos h]
        rw [hwz, hW_eq]
        have h1q : 1 - q = P_acc := by dsimp only [q]; ring
        rw [h1q, ← hM]
        field_simp [hP_pos.ne', h2B_pos.ne', h2_M_pos.ne']
      · rw [dif_neg h, ENNReal.toReal_zero]
        have hwz : w z = 0 := by dsimp only [w]; rw [if_neg h]
        rw [hwz, zero_div, zero_mul]
  -- Step 3: L1(P_out, w/W) ≤ 2 * q^R
  have hPQ_pt : ∀ z : ℤ,
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W| ≤
      (if c0 = z then q ^ R else 0) + (w z / W) * q ^ R := fun z => by
    rw [hP_eq z]
    have hdiff : ((if c0 = z then q ^ R else 0) + (w z / W) * (1 - q ^ R)) - w z / W =
        (if c0 = z then q ^ R else 0) - (w z / W) * q ^ R := by ring
    rw [hdiff]
    have h1 : 0 ≤ if c0 = z then q ^ R else 0 := by split_ifs <;> positivity
    have h2 : 0 ≤ (w z / W) * q ^ R := mul_nonneg (div_nonneg (hw_nn z) hW_pos.le) (pow_nonneg hq_nn R)
    calc |(if c0 = z then q ^ R else 0) - (w z / W) * q ^ R|
        ≤ |(if c0 = z then q ^ R else 0)| + |(w z / W) * q ^ R| := abs_sub _ _
      _ = (if c0 = z then q ^ R else 0) + (w z / W) * q ^ R := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hPQ_rhs_sum : Summable (fun z : ℤ => (if c0 = z then q ^ R else 0) + (w z / W) * q ^ R) :=
    (summable_of_ne_finset_zero (s := {c0}) fun z hz => by
      simp only [Finset.mem_singleton] at hz; rw [if_neg (Ne.symm hz)]).add
      ((hw_sum.div_const W).mul_right (q ^ R))
  have hPQ_lhs_sum : Summable (fun z : ℤ =>
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W|) :=
    hPQ_rhs_sum.of_nonneg_of_le (fun _ => abs_nonneg _) hPQ_pt
  have hPQ_l1 : ∑' z : ℤ,
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W| ≤ 2 * q ^ R := by
    calc ∑' z : ℤ, |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W|
        ≤ ∑' z : ℤ, ((if c0 = z then q ^ R else 0) + (w z / W) * q ^ R) :=
          Summable.tsum_le_tsum hPQ_pt hPQ_lhs_sum hPQ_rhs_sum
      _ = (∑' z : ℤ, if c0 = z then q ^ R else 0) + ∑' z : ℤ, (w z / W) * q ^ R :=
          Summable.tsum_add (summable_of_ne_finset_zero (s := {c0}) fun z hz => by
            simp only [Finset.mem_singleton] at hz; rw [if_neg (Ne.symm hz)])
            ((hw_sum.div_const W).mul_right (q ^ R))
      _ = q ^ R + ((∑' z : ℤ, w z) / W) * q ^ R := by
          rw [tsum_eq_single c0 (fun z hz => if_neg (Ne.symm hz)), if_pos rfl,
              tsum_mul_right, tsum_div_const]
      _ = 2 * q ^ R := by rw [div_self hW_pos.ne']; ring
  -- Step 4: Triangle inequality L1(P_out, g/Z) ≤ L1(P_out, w/W) + L1(w/W, g/Z)
  have htri_pt : ∀ z : ℤ,
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - g z / Z| ≤
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W| +
      |w z / W - g z / Z| := fun z => abs_sub_le _ _ _
  have hnorm_sum : Summable (fun z : ℤ => |w z / W - g z / Z|) :=
    ((hw_sum.div_const W).add (hg_sum.div_const Z)).of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by
      have := abs_sub (w z / W) (g z / Z)
      rw [abs_of_nonneg (div_nonneg (hw_nn z) hW_pos.le),
          abs_of_nonneg (div_nonneg (hg_nn z) hZ_pos.le)] at this; exact this)
  have hfin_sum : Summable (fun z : ℤ =>
      |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - g z / Z|) :=
    (hPQ_lhs_sum.add hnorm_sum).of_nonneg_of_le (fun _ => abs_nonneg _) htri_pt
  calc ∑' z : ℤ, |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - g z / Z|
      ≤ ∑' z : ℤ, (|(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W| +
          |w z / W - g z / Z|) := Summable.tsum_le_tsum htri_pt hfin_sum (hPQ_lhs_sum.add hnorm_sum)
    _ = (∑' z : ℤ, |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal - w z / W|) +
        ∑' z : ℤ, |w z / W - g z / Z| := Summable.tsum_add hPQ_lhs_sum hnorm_sum
    _ ≤ 2 * q ^ R + (2 / Z) * ((2 ^ B : ℝ) * δ_exp + δ_tail) := add_le_add hPQ_l1 hnorm_l1

/-- **Complete 1D Discrete Gaussian L1-Distance Bound (`rv64Sample1D_l1_le`)**:
If `thresh k / 2^192` approximates `exp(-π (c0 + k - half - c)^2 / σ^2)` to within `δ_exp`
for every `k < 2^B`, the Gaussian tail outside the window `[c0 - half, c0 + 2^B - 1 - half]`
is at most `δ_tail`, and the single-trial acceptance probability `P_acc > 0`, then:
`∑' z : ℤ, |(Pr[rv64Sample1D = z]).toReal - D_{ℤ, σ, c}(z)| ≤
   2 * (1 - P_acc)^R + (2 / gauss1dMass σ c) * (2^B * δ_exp + δ_tail)`! -/
theorem rv64Sample1D_l1_le {B R : Nat} {c0 half : ℤ} {σ c δ_exp δ_tail : ℝ}
    (thresh : Nat → Nat)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hσ : 0 < σ)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ 192 : ℝ)))
    (hexp : ∀ k < 2 ^ B,
      |(thresh k : ℝ) / (2 ^ 192 : ℝ) -
        Real.exp (-Real.pi * ((c0 + (k : ℤ) - half : ℝ) - c) ^ 2 / σ ^ 2)| ≤ δ_exp)
    (htail : ∑' z : ℤ, (if 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then (0 : ℝ)
        else Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) ≤ δ_tail) :
    let P_acc := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 ^ 192 : ℝ))
    let Z := gauss1dMass σ c
    ∑' z : ℤ, |(Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z]).toReal -
        Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) / Z| ≤
      2 * (1 - P_acc) ^ R + (2 / Z) * ((2 ^ B : ℝ) * δ_exp + δ_tail) :=
  rv64Sample1D_l1_le_gen rfl thresh hB ht hσ hP_pos hexp htail

end HermiteSVP.AS18
