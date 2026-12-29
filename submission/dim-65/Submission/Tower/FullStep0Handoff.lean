import Submission.Tower.FullStep0Leaf

/-!
# Step 0 Mathematical Handoff & Win-Condition Bridges (`FullStep0Handoff`)

Self-contained pure-math bridges connecting Step 0's `FPCholeskyInvGen` / `log2Fp32` / `detSqFp32`
/ `certifiedTSq` invariants to `TrialLoopModel.Step0Step1Contract` and `FullStep1Bridge`:
1. `detSqFp32_sound_65` — covers full `det2m ≤ 65 * 2^66` (closing the `0.022`-bit margin above `2^72`
   without editing `Step0Bundle.lean`!), proving `2^32 ≤ detSqFp32 < 2^105` and `avg_hi < 95`.
2. `certifiedTSq_lt_two_pow_128_of_le_65` — proves `certifiedTSq m 384 D < 2^128`.
3. `fpCholesky_D_bounds_of_inv` — extracts `D i > 0` and `(1 ± 2^{-36})` accuracy from
   `FPCholeskyInvGen` with `G = fun _ => 1`.
4. `step0_pref_le_of_drop` — one-step `prefix_drop_log2Fp_sound` monotonicity (`det^{1/(j+1)} ≤ det^{1/m}`).
5. `step0_win_hermite` — bridges `‖b_0‖^2 ≤ certifiedTSq m 384 D` to `HermiteShortVector`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 1: `detSqFp32` & `certifiedTSq` Bounds for ALL `det2m ≤ 65 * 2^66`
-- =====================================================================

/-- Exact `detSqFp32` soundness for ALL `det2m ≤ 65 * 2^66` (`1 ≤ k ≤ p ≤ 65`),
closing the `0.022`-bit margin above `2^72` with zero edit to `Step0Bundle.lean`. -/
theorem detSqFp32_sound_65 {m : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_lo : ∀ i < m, (1 - η) * r_sq i ≤ (D i : ℝ) / (2 : ℝ) ^ 384)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hdet_hi : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66) :
    let S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
    let det2m := (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ))
    384 * 2 ^ 32 ≤ S / m + 9 ∧
    (S / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95 ∧
    2 ^ 32 ≤ detSqFp32 m D ∧
    detSqFp32 m D < 2 ^ 105 ∧
    det2m * (2 : ℝ) ^ 32 < ((detSqFp32 m D + 1 : Nat) : ℝ) ∧
    (detSqFp32 m D : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
  intro S det2m
  obtain ⟨havg_lo, _, hge32, hsound, htight, _⟩ :=
    detSqFp32_sound hm hη0 hη1 hr hdet_ge1 hD_pos hD_lo hD_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2_32_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := by positivity
  have h2_384_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have h1p_pos : (0 : ℝ) < 1 + η := by linarith only [hη0]
  have havg_hi : (S / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95 := by
    have hprod_lo := (prod_log2Fp32_bounds hD_pos).1
    have hprod_hi : ∏ i ∈ Finset.range m, (D i : ℝ) ≤
        ((1 + η) * (2 : ℝ) ^ 384 * ((65 : ℝ) * (2 : ℝ) ^ 66)) ^ m := by
      have h1 : ∏ i ∈ Finset.range m, (D i : ℝ) ≤
          ∏ i ∈ Finset.range m, ((1 + η) * (2 : ℝ) ^ 384 * r_sq i) := by
        refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => ?_
        have hDi := (div_le_iff₀ h2_384_pos).mp (hD_hi i (Finset.mem_range.mp hi))
        linarith only [hDi]
      have h2 : ∏ i ∈ Finset.range m, ((1 + η) * (2 : ℝ) ^ 384 * r_sq i) =
          ((1 + η) * (2 : ℝ) ^ 384) ^ m * ∏ i ∈ Finset.range m, r_sq i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have h3 : ∏ i ∈ Finset.range m, r_sq i ≤ ((65 : ℝ) * (2 : ℝ) ^ 66) ^ m := by
        have hnn : 0 ≤ ∏ i ∈ Finset.range m, r_sq i :=
          Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hdet_hi (Nat.cast_nonneg m)
        rw [← Real.rpow_mul hnn, show (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 by field_simp [hm_pos.ne'],
            Real.rpow_one, Real.rpow_natCast] at hpow
        exact hpow
      rw [mul_pow]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hpow_le : (2 : ℝ) ^ ((S : ℝ) / (2 : ℝ) ^ 32) ≤
        (2 : ℝ) ^ (((384 + 94 : Nat) : ℝ) * (m : ℝ)) := by
      have h1 : (1 + η) * ((65 : ℝ) * (2 : ℝ) ^ 66) ≤ (2 : ℝ) ^ 94 := by
        have hη2 : 1 + η ≤ 2 := by
          have : (1 : ℝ) / (2 : ℝ) ^ 36 ≤ 1 := by norm_num
          linarith only [hη1, this]
        have h65 : (65 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        calc (1 + η) * ((65 : ℝ) * (2 : ℝ) ^ 66)
            ≤ 2 * ((2 : ℝ) ^ 7 * (2 : ℝ) ^ 66) :=
              mul_le_mul hη2 (mul_le_mul_of_nonneg_right h65 (by positivity)) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 74 := by rw [← pow_add, ← pow_succ']
          _ ≤ (2 : ℝ) ^ 94 := pow_le_pow_right₀ (by norm_num) (by decide)
      have h2 : (1 + η) * (2 : ℝ) ^ 384 * ((65 : ℝ) * (2 : ℝ) ^ 66) ≤ (2 : ℝ) ^ (384 + 94) := by
        rw [pow_add]
        calc (1 + η) * (2 : ℝ) ^ 384 * ((65 : ℝ) * (2 : ℝ) ^ 66)
            = (2 : ℝ) ^ 384 * ((1 + η) * ((65 : ℝ) * (2 : ℝ) ^ 66)) := by ring
          _ ≤ (2 : ℝ) ^ 384 * (2 : ℝ) ^ 94 := mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (2 : ℝ) ^ ((S : ℝ) / (2 : ℝ) ^ 32)
          ≤ ∏ i ∈ Finset.range m, (D i : ℝ) := hprod_lo
        _ ≤ ((1 + η) * (2 : ℝ) ^ 384 * ((65 : ℝ) * (2 : ℝ) ^ 66)) ^ m := hprod_hi
        _ ≤ ((2 : ℝ) ^ (384 + 94)) ^ m := pow_le_pow_left₀ (by positivity) h2 m
        _ = (2 : ℝ) ^ (((384 + 94 : Nat) : ℝ) * (m : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
    have hS_le : (S : ℝ) ≤ (478 * 2 ^ 32 : ℝ) * (m : ℝ) := by
      have h1 := (div_le_iff₀ h2_32_pos).mp hexp
      push_cast at h1; linarith only [h1]
    have hdiv_le : S / m ≤ 478 * 2 ^ 32 := by
      have hnat : S ≤ (478 * 2 ^ 32) * m := by exact_mod_cast hS_le
      exact (Nat.div_le_iff_le_mul_add_pred hm).mpr (by omega)
    omega
  have hlt105 : detSqFp32 m D < 2 ^ 105 := by
    have hR : (detSqFp32 m D : ℝ) < ((2 ^ 105 : Nat) : ℝ) := by
      have h1 : (10001 / 10000 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66) * (2 : ℝ) ^ 32 < (2 : ℝ) ^ 105 := by
        have h66 : (10001 / 10000 : ℝ) * 65 < (2 : ℝ) ^ 7 := by norm_num
        calc (10001 / 10000 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66) * (2 : ℝ) ^ 32
            = ((10001 / 10000 : ℝ) * 65) * ((2 : ℝ) ^ 66 * (2 : ℝ) ^ 32) := by ring
          _ = ((10001 / 10000 : ℝ) * 65) * (2 : ℝ) ^ 98 := by rw [← pow_add]
          _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 98 := mul_lt_mul_of_pos_right h66 (by positivity)
          _ = (2 : ℝ) ^ 105 := by rw [← pow_add]
      have h2 := htight.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdet_hi (by norm_num)) h2_32_pos.le)
      exact (h2.trans_lt h1).trans_eq (by rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow])
    exact_mod_cast hR
  exact ⟨havg_lo, havg_hi, hge32, hlt105, hsound, htight⟩

/-- Proves `certifiedTSq m 384 D < 2^128` for ANY `det2m ≤ 65 * 2^66`. -/
theorem certifiedTSq_lt_two_pow_128_of_le_65 {m : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hdet_hi : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66) :
    certifiedTSq m 384 D < 2 ^ 128 := by
  have hT := certifiedTSq_le_gamma_sq (m := m) (P := 384) hm hη0 hη1 hr hdet_ge1 hD_pos hD_hi
  have hgam : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ 9 := by
    unfold GAMMA_NUM GAMMA_DEN; norm_num
  have hR : (certifiedTSq m 384 D : ℝ) < ((2 ^ 128 : Nat) : ℝ) := by
    have h1 : (9 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66) < (2 : ℝ) ^ 128 := by
      have h585 : (9 : ℝ) * 65 < (2 : ℝ) ^ 10 := by norm_num
      calc (9 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66)
          = (9 * 65 : ℝ) * (2 : ℝ) ^ 66 := by ring
        _ < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 66 := mul_lt_mul_of_pos_right h585 (by positivity)
        _ = (2 : ℝ) ^ 76 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hnn : 0 ≤ (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le) _
    have h2 : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤ 9 * ((65 : ℝ) * (2 : ℝ) ^ 66) :=
      mul_le_mul hgam hdet_hi hnn (by norm_num)
    exact (hT.trans h2).trans_lt (h1.trans_eq (by rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]))
  exact_mod_cast hR

-- =====================================================================
-- Section 2: `FPCholeskyInvGen` → Two-Sided `(1 ± 2^{-36})` Diagonal Bounds
-- =====================================================================

/-- Extract `0 < D i` and `(1 ± 2^{-36})` bounds on `D i / 2^384` vs `gsSqR B i`
directly from `FPCholeskyInvGen` with `G = fun _ => 1` (`k ≤ 65`). -/
theorem fpCholesky_D_bounds_of_inv {k m : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk65 : k ≤ 65) (hm_k : m ≤ k)
    (hchol : FPCholeskyInvGen B MU D m 384 0 (136 / 100) (fun _ => 1)) :
    (∀ i < m, 0 < D i) ∧
    (∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ ((D i).toNat : ℝ) / (2 : ℝ) ^ 384) ∧
    (∀ i < m, ((D i).toNat : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i) := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hsm_all : ∀ i < m, (8 : ℝ) ^ i / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 36 := fun i hi => by
    have h1 : (8 : ℝ) ^ i ≤ (8 : ℝ) ^ 65 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (8 : ℝ) ^ 65 = (2 : ℝ) ^ 195 := by
      have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [this, ← pow_mul]
    rw [div_le_div_iff₀ hP_pos (by positivity)]
    calc (8 : ℝ) ^ i * (2 : ℝ) ^ 36
        ≤ (2 : ℝ) ^ 195 * (2 : ℝ) ^ 36 := mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity)
      _ = (2 : ℝ) ^ 231 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = 1 * (2 : ℝ) ^ 384 := (one_mul _).symm
  have hband : ∀ i < m,
      (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ (D i : ℝ) / (2 : ℝ) ^ 384 ∧
      (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i := fun i hi => by
    have hik : i < k := by omega
    have herrQ := hchol.hD_err i hi
    have herrR : |(D i : ℝ) / (2 : ℝ) ^ 384 - gsSqR B i| ≤
        ((8 : ℝ) ^ i / (2 : ℝ) ^ 384) * gsSqR B i := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr herrQ
      have hgs_eq : (gsSqS B i hik 0 : ℝ) = gsSqR B i := by
        unfold gsSqS gsSqR; rw [pow_zero, div_one, dite_eq_left hik]
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, one_mul, hgs_eq] using hcast
    have hsm := mul_le_mul_of_nonneg_right (hsm_all i hi) (gsSqR_pos hchol.hdet i).le
    have hab := abs_le.mp (herrR.trans hsm)
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hpos : ∀ i < m, 0 < D i := fun i hi => by
    have hlo := (hband i hi).1
    have h1m : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ 36 := by norm_num
    have hgp := gsSqR_pos hchol.hdet i
    have hD_pos_R : (0 : ℝ) < (D i : ℝ) :=
      (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (mul_pos h1m hgp) hlo)
    exact_mod_cast hD_pos_R
  refine ⟨hpos, fun i hi => ?_, fun i hi => ?_⟩
  · have hcast : ((D i).toNat : ℝ) = (D i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hpos i hi).le
    rw [hcast]; exact (hband i hi).1
  · have hcast : ((D i).toNat : ℝ) = (D i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hpos i hi).le
    rw [hcast]; exact (hband i hi).2

-- =====================================================================
-- Section 3: Prefix-Drop Monotonicity & Win-Condition Bridge
-- =====================================================================

/-- One-step prefix-drop monotonicity: if `prefix_drop_log2Fp_sound` fires at `j + 1 < m`,
then `det(prefix)^{1/(j+1)} ≤ det(full)^{1/m}` (zero slack!). -/
theorem step0_pref_le_of_drop {m j : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hj : j + 1 < m)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hD_pos : ∀ i < m, 0 < D i)
    (hD_lo : ∀ i < m, (1 - η) * r_sq i ≤ (D i : ℝ) / (2 : ℝ) ^ 384)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hdrop : m * (∑ i ∈ Finset.range (j + 1), log2Fp32 (D i)) + 4 * m * (j + 1) ≤
      (j + 1) * (∑ i ∈ Finset.range m, log2Fp32 (D i))) :
    (∏ i ∈ Finset.range (j + 1), r_sq i) ^ ((1 : ℝ) / ((j + 1 : Nat) : ℝ)) ≤
      (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hpow := (prefix_drop_log2Fp_sound (P := 384) hm (by omega) hη0 hη1 hr hD_pos hD_lo hD_hi).1 hdrop
  have hp1_nn : 0 ≤ ∏ i ∈ Finset.range (j + 1), r_sq i :=
    Finset.prod_nonneg fun i hi => (hr i (by have := Finset.mem_range.mp hi; omega)).le
  have hp2_nn : 0 ≤ ∏ i ∈ Finset.range m, r_sq i :=
    Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hj1_pos : (0 : ℝ) < ((j + 1 : Nat) : ℝ) := by positivity
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) * ((j + 1 : Nat) : ℝ)) := by positivity
  have h := Real.rpow_le_rpow (pow_nonneg hp1_nn m) hpow hexp_nn
  rw [← Real.rpow_natCast _ m, ← Real.rpow_natCast _ (j + 1),
      ← Real.rpow_mul hp1_nn, ← Real.rpow_mul hp2_nn] at h
  have he1 : (m : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((j + 1 : Nat) : ℝ))) = (1 : ℝ) / ((j + 1 : Nat) : ℝ) := by
    field_simp [hm_pos.ne', hj1_pos.ne']
  have he2 : ((j + 1 : Nat) : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((j + 1 : Nat) : ℝ))) = (1 : ℝ) / (m : ℝ) := by
    field_simp [hm_pos.ne', hj1_pos.ne']
  rwa [he1, he2] at h

/-- Win-condition bridge: if `b_0` of `B` (`SameRowLat B (basisRows basis)`) satisfies
`∑ c, (B 0 c)^2 ≤ certifiedTSq m 384 D`, then `readOutVec sf outPtr k` satisfies
`HermiteShortVector GAMMA_NUM GAMMA_DEN basis`. -/
theorem step0_win_hermite {k m : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {sf : State} {outPtr : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    (hdetB : (Matrix.of B).det ≠ 0)
    (hlatB : SameRowLat B (basisRows basis))
    (hout_eq : ∀ c (hc : c < k), (rdW sf (outPtr + 8 * c)).toInt = B ⟨0, hk1⟩ ⟨c, hc⟩)
    (hsq : (∑ c : Fin k, (B ⟨0, hk1⟩ c).natAbs ^ 2) ≤ certifiedTSq m 384 D)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hpref_le : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ))) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k) := by
  have hv_eq : readOutVec sf outPtr k = B ⟨0, hk1⟩ := funext fun c => hout_eq c.val c.isLt
  rw [hv_eq]
  have hnz : B ⟨0, hk1⟩ ≠ 0 := fun h0 => by
    apply hdetB
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ fun c => congrFun h0 c
  exact hermite_of_sqNorm_le_TSq hk1 hm1 hη0 hη1 hr hdet_ge1 hD_pos hD_hi hpref_le
    hnz (inLattice_of_sameRowLat_row hlatB ⟨0, hk1⟩) hsq

end Submission.Tower
