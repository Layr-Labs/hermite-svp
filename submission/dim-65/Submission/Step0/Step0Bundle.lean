import Submission.Step0.Step0Run
import Submission.Step0.Step1Trial

/-!
# Unified Relocatable Step 0 + Step 1Trial Code Bundle & `detSqFp32` Soundness (`Step0Bundle`)

Provides:
1. **`detSqFp32_sound`**: Two-sided certified real-analysis theorem proving that for EVERY
   full-rank integer lattice (`1 ≤ ∏ r_sq`) with `FPCholesky` diagonals `D i / 2^384 ∈ [(1 - η) r_sq i, (1 + η) r_sq i]`
   (`0 ≤ η ≤ 2^{-36}`):
   - `2 ^ 32 ≤ detSqFp32 m D`,
   - `det2m * 2^32 < (detSqFp32 m D + 1 : ℝ)` (exact soundness hypothesis for `step1_rmin_gate_sound`!),
   - `(detSqFp32 m D : ℝ) ≤ (10001 / 10000) * det2m * 2^32`,
   - `det2m < 2 ^ 72 → detSqFp32 m D < 2 ^ 105` (exact `step1RminGate_spec` hypothesis!),
   - `384 * 2 ^ 32 ≤ S / m + 9` and `(S / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95` (exact `fpDetSqFp32_spec` hypotheses!).
2. **`step0AllCode (base : Nat)`**: Single contiguous relocatable RV64IM instruction list bundling
   ALL 43 Step 0 + Step 1Trial subroutines (15 leaves, 7 LLL, `fpLLLRange`, 4 Enum/Euclid, 3 S8Sub,
   5 S8Mid/UVec16, 3 S8Top/UVec28, 8 RunSub/CertTSq, 7 Step1Export/TrialSub, plus locked
   `step0RunCode` and `step1TrialCode`).
3. **`step0All_slicesOk`**: Extracts BOTH `(step0AllRunBases base).SlicesOk image`,
   `SliceAt image (step0AllRunBase base) (step0RunCode ...)`,
   `(step0AllTrialBases base).SlicesOk image`, AND
   `SliceAt image (step0AllTrialBase base) (step1TrialCode ...)` from ONE `SliceAt image base (step0AllCode base)`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open Real
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Certified Two-Sided Real Bounds for `detSqFp32`
-- =====================================================================

private theorem bdl_root2Pow_ge_B63 (j : Nat) : B63 ≤ root2Pow j := by
  induction j with
  | zero => unfold root2Pow; rw [B63_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ j ih => unfold root2Pow; rw [← B63_eq]; exact Nat.le_sqrt.mpr (Nat.mul_le_mul_right B63 ih)

private theorem bdl_root2Pow_rpow_le (j : Nat) :
    (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) ≤
      ((root2Pow j : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 2 := by
  set c : ℝ := 1 + (1 : ℝ) / (B63 : ℝ)
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hc_ge1 : (1 : ℝ) ≤ c := le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le)
  have hpow : (2 : ℝ) ≤ (((root2Pow j : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ j) := by
    induction j with
    | zero =>
      unfold root2Pow
      have h64 : ((2 ^ 64 : Nat) : ℝ) = 2 * (B63 : ℝ) := by
        have h' : ((2 ^ 64 : Nat) : ℝ) = ((2 * B63 : Nat) : ℝ) := congrArg Nat.cast (by unfold B63; rw [Nat.pow_succ, Nat.mul_comm])
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
      rw [Nat.pow_zero, pow_one, h64, mul_div_cancel_right₀ _ h2_63_pos.ne']
      have hc2 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc_ge1
      nlinarith
    | succ j ih =>
      have hlt_nat : root2Pow j * B63 < (root2Pow (j + 1) + 1) * (root2Pow (j + 1) + 1) := by
        have h := Nat.lt_succ_sqrt (root2Pow j * 2 ^ 63)
        simpa only [root2Pow, B63_eq, sq] using h
      have hlt_R : (root2Pow j : ℝ) / (B63 : ℝ) ≤ (((root2Pow (j + 1) : ℝ) + 1) / (B63 : ℝ)) ^ 2 := by
        have hR : ((root2Pow j * B63 : Nat) : ℝ) ≤ (((root2Pow (j + 1) + 1) * (root2Pow (j + 1) + 1) : Nat) : ℝ) := Nat.cast_le.mpr hlt_nat.le
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
        rw [div_pow, div_le_div_iff₀ h2_63_pos (pow_pos h2_63_pos 2)]; nlinarith [h2_63_pos]
      have hr_ge1 : (1 : ℝ) ≤ (root2Pow (j + 1) : ℝ) / (B63 : ℝ) := by
        rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr (bdl_root2Pow_ge_B63 (j + 1))
      have hlin : ((root2Pow (j + 1) : ℝ) + 1) / (B63 : ℝ) ≤ ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c := by
        dsimp only [c]; rw [add_div, mul_add, mul_one, mul_one_div]
        have h1 : (1 : ℝ) / (B63 : ℝ) ≤ ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) / (B63 : ℝ) := div_le_div_of_nonneg_right hr_ge1 h2_63_pos.le
        linarith
      have hstep : (root2Pow j : ℝ) / (B63 : ℝ) * c ^ 2 ≤ (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ 2 := by
        have hsq2 : (root2Pow j : ℝ) / (B63 : ℝ) ≤ (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c) ^ 2 :=
          hlt_R.trans (pow_le_pow_left₀ (by positivity) hlin 2)
        exact (mul_le_mul_of_nonneg_right hsq2 (sq_nonneg c)).trans_eq (by ring)
      calc (2 : ℝ) ≤ (((root2Pow j : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ j) := ih
        _ ≤ ((((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ 2) ^ (2 ^ j) := pow_le_pow_left₀ (by positivity) hstep (2 ^ j)
        _ = (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ (j + 1)) := by rw [← pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ j)]
  have h1 := Real.rpow_le_rpow (by norm_num) hpow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ j)
  rw [← Real.rpow_natCast _ (2 ^ j), ← Real.rpow_mul (by positivity)] at h1
  have hexp : ((2 ^ j : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) = 1 := by push_cast; field_simp
  rwa [hexp, Real.rpow_one] at h1

private theorem bdl_exp2Frac32_ge_B63 (F : Nat) : B63 ≤ exp2Frac32 F := by
  have hl : ∀ k, B63 ≤ exp2Frac32Loop F k (2 ^ 63) := fun k => by
    induction k with
    | zero => unfold exp2Frac32Loop B63; exact le_rfl
    | succ k ih =>
      unfold exp2Frac32Loop; dsimp only; split_ifs
      · rw [← B63_eq]; exact (Nat.le_div_iff_mul_le (by unfold B63; exact Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul ih (bdl_root2Pow_ge_B63 (k + 1)))
      · exact ih
  exact hl 30

private theorem bdl_rpow_le_exp2Frac32 {F : Nat} (hF : F < 2 ^ 32) :
    (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) ≤
      ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) := by
  set c : ℝ := 1 + (1 : ℝ) / (B63 : ℝ)
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hc_ge1 : (1 : ℝ) ≤ c := le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le)
  have hloop : ∀ k ≤ 30,
      (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) ≤
        ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / (B63 : ℝ)) * c ^ (3 * k) := by
    intro k; induction k with
    | zero =>
      intro _; unfold exp2Frac32Loop
      rw [Nat.sub_zero, Nat.div_eq_of_lt hF, Nat.cast_zero, zero_div, Real.rpow_zero,
          ← B63_eq, div_self h2_63_pos.ne', Nat.mul_zero, pow_zero, mul_one]
    | succ k ih =>
      intro hk; unfold exp2Frac32Loop; dsimp only
      have ihk := ih (by omega)
      have hq : F / 2 ^ (32 - (k + 1)) = 2 * (F / 2 ^ (32 - k)) + (F / 2 ^ (32 - (k + 1))) % 2 := by
        have h2 : 2 ^ (32 - k) = 2 ^ (32 - (k + 1)) * 2 := by rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ]
        rw [h2, ← Nat.div_div_eq_div_mul]; have := Nat.div_add_mod (F / 2 ^ (32 - (k + 1))) 2; omega
      split_ifs with hbit
      · have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1) =
            ((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k + (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [hq, hbit, pow_succ]; push_cast; field_simp
        rw [hqR, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_le_mul ihk (bdl_root2Pow_rpow_le (k + 1)) (by positivity) (by positivity)
        set acc := exp2Frac32Loop F k (2 ^ 63)
        set r := root2Pow (k + 1)
        set acc' := (acc * r) / 2 ^ 63
        have hlt_nat : acc * r < (acc' + 1) * B63 := by
          have hdm := Nat.div_add_mod (acc * r) B63
          have hml := Nat.mod_lt (acc * r) (show 0 < B63 by rw [B63_eq]; exact Nat.pow_pos (by decide))
          rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; dsimp only [acc']; rw [← B63_eq]; omega
        have hge_B : B63 ≤ acc' := by
          have hl : ∀ j, B63 ≤ exp2Frac32Loop F j (2 ^ 63) := fun j => by
            induction j with
            | zero => unfold exp2Frac32Loop B63; exact le_rfl
            | succ j ihj =>
              unfold exp2Frac32Loop; dsimp only; split_ifs
              · rw [← B63_eq]; exact (Nat.le_div_iff_mul_le (by unfold B63; exact Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul ihj (bdl_root2Pow_ge_B63 (j + 1)))
              · exact ihj
          dsimp only [acc']; rw [← B63_eq]
          exact (Nat.le_div_iff_mul_le (by unfold B63; exact Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul (hl k) (bdl_root2Pow_ge_B63 (k + 1)))
        have hacc'_ge1 : (1 : ℝ) ≤ (acc' : ℝ) / (B63 : ℝ) := by rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr hge_B
        have hdiv_step : ((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ)) ≤ ((acc' : ℝ) / (B63 : ℝ)) * c := by
          have hR : ((acc * r : Nat) : ℝ) ≤ (((acc' + 1) * B63 : Nat) : ℝ) := Nat.cast_le.mpr hlt_nat.le
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
          have h1 : ((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ)) ≤ ((acc' : ℝ) + 1) / (B63 : ℝ) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2_63_pos h2_63_pos) h2_63_pos]; nlinarith [h2_63_pos]
          have h2 : ((acc' : ℝ) + 1) / (B63 : ℝ) ≤ ((acc' : ℝ) / (B63 : ℝ)) * c := by
            dsimp only [c]; rw [add_div, mul_add, mul_one, mul_one_div]
            have := div_le_div_of_nonneg_right hacc'_ge1 h2_63_pos.le; linarith
          exact h1.trans h2
        calc _ ≤ (((acc : ℝ) / (B63 : ℝ)) * c ^ (3 * k)) * (((r : ℝ) / (B63 : ℝ)) * c ^ 2) := hmul
          _ = (((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ))) * c ^ (3 * k + 2) := by rw [pow_add]; ring
          _ ≤ (((acc' : ℝ) / (B63 : ℝ)) * c) * c ^ (3 * k + 2) := mul_le_mul_of_nonneg_right hdiv_step (pow_nonneg (by linarith) _)
          _ = ((acc' : ℝ) / (B63 : ℝ)) * c ^ (3 * (k + 1)) := by rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, pow_succ]; ring
      · have hbit0 : (F / 2 ^ (32 - (k + 1))) % 2 = 0 := by omega
        have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1) =
            ((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k := by rw [hq, hbit0, Nat.add_zero, pow_succ]; push_cast; field_simp
        rw [hqR]; exact ihk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc_ge1 (by omega)) (by positivity))
  have h30 := hloop 30 le_rfl
  have hF_le : (F : ℝ) / (2 : ℝ) ^ 32 ≤ ((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30 + (3 : ℝ) / (2 : ℝ) ^ 32 := by
    have hnat : F ≤ 4 * (F / 4) + 3 := by omega
    have hR : (F : ℝ) ≤ ((4 * (F / 4) + 3 : Nat) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hR; rw [show (32 - 30 : Nat) = 2 by decide, show (2 ^ 2 : Nat) = 4 by decide, show (32 : Nat) = 2 + 30 by decide, pow_add]
    have h30p : (0 : ℝ) < (2 : ℝ) ^ 30 := two_pow_pos_R 30
    rw [div_le_iff₀ (mul_pos (by norm_num) h30p)]; field_simp [h30p.ne']; linarith
  calc (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32)
      ≤ (2 : ℝ) ^ (((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30 + (3 : ℝ) / (2 : ℝ) ^ 32) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hF_le
    _ = (2 : ℝ) ^ (((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30) * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) := Real.rpow_add (by norm_num) _ _
    _ ≤ (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * c ^ 90) * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) := mul_le_mul_of_nonneg_right h30 (by positivity)

/-- **Certified Two-Sided Soundness of `detSqFp32`:**
For any full-rank integer lattice (`1 ≤ ∏ r_sq`) with `D i / 2^{384} ∈ [(1 - η) r_sq i, (1 + η) r_sq i]`
(`0 ≤ η ≤ 2^{-36}`), letting `det2m := (∏_{i < m} r_sq i)^{1/m}`:
1. `384 * 2^32 ≤ S / m + 9` (no underflow in `fpDetSqFp32Code`),
2. `det2m < 2^72 → (S / m + 9 - 384 * 2^32) / 2^32 < 95` (no 128-bit shift overflow),
3. `2 ^ 32 ≤ detSqFp32 m D`,
4. `det2m * 2 ^ 32 < (detSqFp32 m D + 1 : Nat)` (EXACT soundness hypothesis of `step1_rmin_gate_sound`!),
5. `(detSqFp32 m D : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32`,
6. `det2m < 2 ^ 72 → detSqFp32 m D < 2 ^ 105` (EXACT `step1RminGate_spec` hypothesis!). -/
theorem detSqFp32_sound {m : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_lo : ∀ i < m, (1 - η) * r_sq i ≤ (D i : ℝ) / (2 : ℝ) ^ 384)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i) :
    let S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
    let det2m := (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ))
    384 * 2 ^ 32 ≤ S / m + 9 ∧
    (det2m < (2 : ℝ) ^ 72 → (S / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95) ∧
    2 ^ 32 ≤ detSqFp32 m D ∧
    det2m * (2 : ℝ) ^ 32 < ((detSqFp32 m D + 1 : Nat) : ℝ) ∧
    (detSqFp32 m D : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 ∧
    (det2m < (2 : ℝ) ^ 72 → detSqFp32 m D < 2 ^ 105) := by
  intro S det2m
  set avg := S / m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : (0 : ℝ) < 1 - η := by have h36 : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 2 := (by norm_num); linarith only [hη1, h36]
  have h1p_pos : (0 : ℝ) < 1 + η := by linarith only [hη0]
  have h2_384_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := pow_pos (zero_lt_two : (0 : ℝ) < 2) 384
  have h2_32_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := two_pow_pos_R 32
  have h2_31_pos : (0 : ℝ) < (2 : ℝ) ^ 31 := two_pow_pos_R 31
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hdet_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hr i (Finset.mem_range.mp hi)) _
  -- Step 1: Lower/upper log-average bounds on `det2m`
  have hR_le : (1 - η) * (2 : ℝ) ^ 384 * det2m ≤ (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) := by
    have hprod_lo : ((1 - η) * (2 : ℝ) ^ 384) ^ m * ∏ i ∈ Finset.range m, r_sq i ≤ ∏ i ∈ Finset.range m, (D i : ℝ) := by
      rw [show ((1 - η) * (2 : ℝ) ^ 384) ^ m = ∏ _i ∈ Finset.range m, ((1 - η) * (2 : ℝ) ^ 384) by rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
      exact prod_range_le_prod_range (fun i hi => by have := hr i hi; positivity)
        (fun i hi => by
          have h := mul_le_mul_of_nonneg_right (hD_lo i hi) h2_384_pos.le
          rw [div_mul_cancel₀ _ h2_384_pos.ne'] at h
          calc (1 - η) * (2 : ℝ) ^ 384 * r_sq i = (1 - η) * r_sq i * (2 : ℝ) ^ 384 := mul_right_comm _ _ _
            _ ≤ (D i : ℝ) := h)
    have hroot := Real.rpow_le_rpow (by positivity) (hprod_lo.trans (prod_log2Fp32_bounds (n := m) hD_pos).2) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le),
        ← Real.rpow_natCast ((1 - η) * (2 : ℝ) ^ 384) m, ← Real.rpow_mul (by positivity),
        show (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hroot
    refine hroot.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hS_lt : S < (avg + 1) * m := by
      have hdm : avg * m + S % m = S := by rw [Nat.mul_comm]; exact Nat.div_add_mod S m
      have hml : S % m < m := Nat.mod_lt S (by omega)
      rw [Nat.add_mul, Nat.one_mul]; clear * - hdm hml; omega
    have hSR : (S : ℝ) ≤ ((avg : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hS_lt.le
    rw [show (((S + 2 * m : Nat) : ℝ) / (2 : ℝ) ^ 32) * (1 / (m : ℝ)) = (((S : ℝ) + 2 * (m : ℝ)) / (m : ℝ)) / (2 : ℝ) ^ 32 by push_cast; field_simp [hm_pos.ne', h2_32_pos.ne']]
    apply div_le_div_of_nonneg_right _ h2_32_pos.le; rw [div_le_iff₀ hm_pos]; linarith only [hSR]
  have hR_ge : (2 : ℝ) ^ ((avg : ℝ) / (2 : ℝ) ^ 32) ≤ (1 + η) * (2 : ℝ) ^ 384 * det2m := by
    have hprod_hi : ∏ i ∈ Finset.range m, (D i : ℝ) ≤ ((1 + η) * (2 : ℝ) ^ 384) ^ m * ∏ i ∈ Finset.range m, r_sq i := by
      rw [show ((1 + η) * (2 : ℝ) ^ 384) ^ m = ∏ _i ∈ Finset.range m, ((1 + η) * (2 : ℝ) ^ 384) by rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
      exact prod_range_le_prod_range (fun _ _ => Nat.cast_nonneg _)
        (fun i hi => by
          have h := mul_le_mul_of_nonneg_right (hD_hi i hi) h2_384_pos.le
          rw [div_mul_cancel₀ _ h2_384_pos.ne'] at h
          calc (D i : ℝ) ≤ (1 + η) * r_sq i * (2 : ℝ) ^ 384 := h
            _ = (1 + η) * (2 : ℝ) ^ 384 * r_sq i := mul_right_comm _ _ _)
    have hroot := Real.rpow_le_rpow (by positivity) ((prod_log2Fp32_bounds (n := m) hD_pos).1.trans hprod_hi) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le),
        ← Real.rpow_natCast ((1 + η) * (2 : ℝ) ^ 384) m,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (1 + η) * (2 : ℝ) ^ 384),
        show (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hroot
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hroot
    have havg_R : (avg : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.div_mul_le_self S m
    rw [show (S : ℝ) / (2 : ℝ) ^ 32 * (1 / (m : ℝ)) = ((S : ℝ) / (m : ℝ)) / (2 : ℝ) ^ 32 by ring]
    apply div_le_div_of_nonneg_right _ h2_32_pos.le; rw [le_div_iff₀ hm_pos]; linarith only [havg_R]
  -- Step 2: Tiny factor bounds
  have h1m_ge : (2 : ℝ) ^ ((-1 : ℝ) / (2 : ℝ) ^ 32) ≤ 1 - η := by
    have h1 := one_add_div_one_sub_le_rpow32 hη0 hη1
    have hinv : (1 : ℝ) / (1 - η) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
      have : (1 : ℝ) / (1 - η) ≤ (1 + η) / (1 - η) := div_le_div_of_nonneg_right (by linarith only [hη0]) h1m_pos.le
      exact this.trans h1
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) h1m_pos).mpr (by simpa only [one_div] using hinv)
  have havg_lo : 384 * 2 ^ 32 ≤ avg + 9 := by
    have hdet1 : (1 : ℝ) ≤ det2m := Real.one_le_rpow hdet_ge1 (by positivity)
    have h1 : (2 : ℝ) ^ (((384 * 2 ^ 32 - 1 : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) := by
      have hexp : (((384 * 2 ^ 32 - 1 : Nat) : ℝ) / (2 : ℝ) ^ 32) = 384 + (-1 : ℝ) / (2 : ℝ) ^ 32 := by
        have hnat : ((384 * 2 ^ 32 - 1 : Nat) : ℝ) = 384 * (2 : ℝ) ^ 32 - 1 := by
          rw [Nat.cast_sub (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one]
        rw [hnat]; field_simp [h2_32_pos.ne']; ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_ofNat]
      have hle1 : (2 : ℝ) ^ 384 * (2 : ℝ) ^ ((-1 : ℝ) / (2 : ℝ) ^ 32) ≤ (1 - η) * (2 : ℝ) ^ 384 * det2m := by
        have h2 := mul_le_mul_of_nonneg_left h1m_ge h2_384_pos.le
        have h3 := le_mul_of_one_le_right (mul_nonneg h1m_pos.le h2_384_pos.le) hdet1
        exact (h2.trans_eq (mul_comm _ _)).trans h3
      exact hle1.trans hR_le
    have h2 : (((384 * 2 ^ 32 - 1 : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ ((avg : ℝ) + 3) / (2 : ℝ) ^ 32 :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h1
    have h3 : ((384 * 2 ^ 32 - 1 : Nat) : ℝ) ≤ (avg : ℝ) + 3 := (div_le_div_iff_of_pos_right h2_32_pos).mp h2
    have h4 : (384 * 2 ^ 32 - 1 : Nat) ≤ avg + 3 := by exact_mod_cast h3
    clear * - h4; omega
  set adj := avg + 9 - 384 * 2 ^ 32
  set E := adj / 2 ^ 32
  set F := adj % 2 ^ 32
  have hF_lt : F < 2 ^ 32 := Nat.mod_lt adj (Nat.pow_pos (by decide))
  have hadj_dm : adj = 2 ^ 32 * E + F := (Nat.div_add_mod adj (2 ^ 32)).symm
  have hdet_eq : detSqFp32 m D = exp2Frac32 F * 2 ^ E / 2 ^ 31 := rfl
  -- Step 3: Lower bound `2^32 ≤ detSqFp32`
  have hge32 : 2 ^ 32 ≤ detSqFp32 m D := by
    rw [hdet_eq]
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr ?_
    have h1 : 2 ^ 63 ≤ exp2Frac32 F := B63_eq ▸ bdl_exp2Frac32_ge_B63 F
    have h2 : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by decide)
    calc 2 ^ 32 * 2 ^ 31 = 2 ^ 63 * 1 := by
          rw [Nat.mul_one]
          exact (Nat.pow_add 2 32 31).symm.trans (congrArg (2 ^ ·) (by decide : 32 + 31 = 63))
      _ ≤ exp2Frac32 F * 2 ^ E := Nat.mul_le_mul h1 h2
  -- Step 4: Strict soundness `det2m * 2^32 < detSqFp32 m D + 1`
  have hsound : det2m * (2 : ℝ) ^ 32 < ((detSqFp32 m D + 1 : Nat) : ℝ) := by
    have hc90_lt : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 < (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
      have h1 : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤ Real.exp ((90 : ℝ) / (B63 : ℝ)) := by
        have hexp1 : 1 + (1 : ℝ) / (B63 : ℝ) ≤ Real.exp ((1 : ℝ) / (B63 : ℝ)) := by
          have := Real.add_one_le_exp ((1 : ℝ) / (B63 : ℝ)); linarith only [this]
        calc _ ≤ (Real.exp ((1 : ℝ) / (B63 : ℝ))) ^ 90 := pow_le_pow_left₀ (by positivity) hexp1 90
          _ = Real.exp ((90 : ℝ) * ((1 : ℝ) / (B63 : ℝ))) := (Real.exp_nat_mul _ 90).symm
          _ = Real.exp ((90 : ℝ) / (B63 : ℝ)) := by rw [mul_one_div]
      have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
        have hu := exp_le_expUpperQ (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by decide)
        have hq : expUpperQ (1 / 2) 4 < 2 := by norm_num [expUpperQ, expLowerQ, Nat.factorial]
        have hqR : (expUpperQ (1 / 2) 4 : ℝ) < 2 := by have h := Rat.cast_lt (K := ℝ).mpr hq; simpa only [Rat.cast_ofNat] using h
        have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [hhalf] at hu
        exact hu.trans_lt hqR
      have harg : (90 : ℝ) / (B63 : ℝ) < Real.log 2 * ((1 : ℝ) / (2 : ℝ) ^ 32) := by
        have hB : (90 : ℝ) * (2 : ℝ) ^ 33 < (B63 : ℝ) := by
          have hlt_n : 90 * 2 ^ 33 < B63 := by
            rw [B63_eq, show (63 : Nat) = 30 + 33 by decide, Nat.pow_add]
            exact Nat.mul_lt_mul_of_pos_right (by decide : 90 < 2 ^ 30) (Nat.pow_pos (by decide))
          have hR := Nat.cast_lt (α := ℝ).mpr hlt_n
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
        have hdiv : (90 : ℝ) / (B63 : ℝ) < (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 32) := by
          rw [div_lt_iff₀ h2_63_pos]
          calc (90 : ℝ) = ((90 : ℝ) * (2 : ℝ) ^ 33) * ((1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 32)) := by
                  rw [show (2 : ℝ) ^ 33 = 2 * (2 : ℝ) ^ 32 by rw [pow_succ']]; field_simp [h2_32_pos.ne']
            _ < (B63 : ℝ) * ((1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 32)) :=
                  mul_lt_mul_of_pos_right hB (by positivity)
            _ = (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 32) * (B63 : ℝ) := by ring
        exact hdiv.trans (mul_lt_mul_of_pos_right hln2 (by positivity))
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact h1.trans_lt (Real.exp_lt_exp.mpr harg)
    have hinv_le : (1 : ℝ) / (1 - η) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
      have : (1 : ℝ) / (1 - η) ≤ (1 + η) / (1 - η) := div_le_div_of_nonneg_right (by linarith only [hη0]) h1m_pos.le
      exact this.trans (one_add_div_one_sub_le_rpow32 hη0 hη1)
    have hdet_lt_exp : det2m < ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E := by
      have havg_eq : (avg : ℝ) + 3 = 384 * (2 : ℝ) ^ 32 + (E : ℝ) * (2 : ℝ) ^ 32 + (F : ℝ) - 6 := by
        have hnat : avg + 9 = 384 * 2 ^ 32 + E * 2 ^ 32 + F := by clear * - havg_lo hadj_dm; omega
        have hR : ((avg + 9 : Nat) : ℝ) = ((384 * 2 ^ 32 + E * 2 ^ 32 + F : Nat) : ℝ) := congrArg Nat.cast hnat
        push_cast at hR; linarith only [hR]
      have h1 : (1 - η) * det2m ≤ (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) := by
        have h2 : (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) = (2 : ℝ) ^ 384 * (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) := by
          rw [havg_eq, show (384 * (2 : ℝ) ^ 32 + (E : ℝ) * (2 : ℝ) ^ 32 + (F : ℝ) - 6) / (2 : ℝ) ^ 32 =
              (384 : ℝ) + ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) by field_simp [h2_32_pos.ne']; ring,
              Real.rpow_add (by norm_num), Real.rpow_ofNat]
        rw [h2] at hR_le
        have hR_le' : ((1 - η) * det2m) * (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ 384 := by
          calc ((1 - η) * det2m) * (2 : ℝ) ^ 384 = (1 - η) * (2 : ℝ) ^ 384 * det2m := mul_right_comm _ _ _
            _ ≤ (2 : ℝ) ^ 384 * (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) := hR_le
            _ = _ := mul_comm _ _
        exact le_of_mul_le_mul_right hR_le' h2_384_pos
      have h2 : det2m ≤ (1 / (1 - η)) * (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (6 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h1m_pos]; rwa [mul_comm]
      have h3 : det2m ≤ (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (5 : ℝ) / (2 : ℝ) ^ 32) := by
        refine h2.trans ((mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq ?_)
        rw [← Real.rpow_add (by norm_num)]; exact congrArg ((2 : ℝ) ^ ·) (by ring)
      have h4 : (2 : ℝ) ^ ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (5 : ℝ) / (2 : ℝ) ^ 32) =
          (2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((-5 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [show (E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32 - (5 : ℝ) / (2 : ℝ) ^ 32 = ((E : ℝ) + (F : ℝ) / (2 : ℝ) ^ 32) + (-5 : ℝ) / (2 : ℝ) ^ 32 by ring,
            Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast]
      have h5 : (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((-5 : ℝ) / (2 : ℝ) ^ 32) = (2 : ℝ) ^ ((-2 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [← Real.rpow_add (by norm_num)]; exact congrArg ((2 : ℝ) ^ ·) (by ring)
      have h6 : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (2 : ℝ) ^ ((-2 : ℝ) / (2 : ℝ) ^ 32) < 1 := by
        have hlt := mul_lt_mul_of_pos_right hc90_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((-2 : ℝ) / (2 : ℝ) ^ 32))
        rw [← Real.rpow_add (by norm_num)] at hlt
        have hneg : (1 : ℝ) / (2 : ℝ) ^ 32 + (-2 : ℝ) / (2 : ℝ) ^ 32 < 0 := by
          have : (0 : ℝ) < (2 : ℝ) ^ 32 := h2_32_pos; rw [← add_div]; exact div_neg_of_neg_of_pos (by norm_num) this
        exact hlt.trans ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg).trans_eq (Real.rpow_zero 2))
      have hc_alg : ∀ (a b c d e : ℝ), a * (b * c * d) * e = (b * a) * (c * (d * e)) :=
        fun a b c d e => by ring
      calc det2m ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((-5 : ℝ) / (2 : ℝ) ^ 32) := h4 ▸ h3
        _ ≤ (2 : ℝ) ^ E * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32)) * (2 : ℝ) ^ ((-5 : ℝ) / (2 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bdl_rpow_le_exp2Frac32 hF_lt) (by positivity)) (by positivity)
        _ = (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) * ((1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * ((2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((-5 : ℝ) / (2 : ℝ) ^ 32))) := hc_alg _ _ _ _ _
        _ = (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) * ((1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (2 : ℝ) ^ ((-2 : ℝ) / (2 : ℝ) ^ 32)) := by rw [h5]
        _ < (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) * 1 := mul_lt_mul_of_pos_left h6 (by
            have : (0 : ℝ) < (exp2Frac32 F : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by unfold B63; exact Nat.pow_pos (by decide)) (bdl_exp2Frac32_ge_B63 F))
            positivity)
        _ = ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E := mul_one _
    have hmul32 : det2m * (2 : ℝ) ^ 32 < ((exp2Frac32 F * 2 ^ E : Nat) : ℝ) / (2 : ℝ) ^ 31 := by
      have h1 := mul_lt_mul_of_pos_right hdet_lt_exp h2_32_pos
      refine h1.trans_eq ?_
      have hB63 : (B63 : ℝ) = (2 : ℝ) ^ 31 * (2 : ℝ) ^ 32 := by
        rw [B63_eq, Nat.cast_pow, Nat.cast_ofNat]
        exact (congrArg ((2 : ℝ) ^ ·) (by decide : 63 = 31 + 32)).trans (pow_add (2 : ℝ) 31 32)
      push_cast; rw [hB63]; field_simp [h2_31_pos.ne', h2_32_pos.ne']
    have hdiv_lt : ((exp2Frac32 F * 2 ^ E : Nat) : ℝ) / (2 : ℝ) ^ 31 < ((detSqFp32 m D + 1 : Nat) : ℝ) := by
      rw [div_lt_iff₀ h2_31_pos]
      have hnat : exp2Frac32 F * 2 ^ E < (detSqFp32 m D + 1) * 2 ^ 31 := by
        rw [hdet_eq]
        have hdm := Nat.div_add_mod (exp2Frac32 F * 2 ^ E) (2 ^ 31)
        have hml := Nat.mod_lt (exp2Frac32 F * 2 ^ E) (show 0 < 2 ^ 31 by decide)
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; clear * - hdm hml; omega
      have hR : ((exp2Frac32 F * 2 ^ E : Nat) : ℝ) < (((detSqFp32 m D + 1) * 2 ^ 31 : Nat) : ℝ) := Nat.cast_lt.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
    exact hmul32.trans hdiv_lt
  -- Step 5: Tight upper bound `detSqFp32 m D ≤ (10001 / 10000) * det2m * 2^32`
  have htight : (detSqFp32 m D : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
    have hdiv_le : (detSqFp32 m D : ℝ) ≤ ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E * (2 : ℝ) ^ 32 := by
      rw [hdet_eq]
      have hnat := Nat.div_mul_le_self (exp2Frac32 F * 2 ^ E) (2 ^ 31)
      have hR : (((exp2Frac32 F * 2 ^ E / 2 ^ 31 : Nat) : ℝ) * (2 : ℝ) ^ 31) ≤ (exp2Frac32 F : ℝ) * (2 : ℝ) ^ E := by
        have h := Nat.cast_le (α := ℝ).mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      have hB63 : (B63 : ℝ) = (2 : ℝ) ^ 31 * (2 : ℝ) ^ 32 := by
        rw [B63_eq, Nat.cast_pow, Nat.cast_ofNat]
        exact (congrArg ((2 : ℝ) ^ ·) (by decide : 63 = 31 + 32)).trans (pow_add (2 : ℝ) 31 32)
      refine le_of_mul_le_mul_right ?_ h2_31_pos
      calc ((exp2Frac32 F * 2 ^ E / 2 ^ 31 : Nat) : ℝ) * (2 : ℝ) ^ 31 ≤ (exp2Frac32 F : ℝ) * (2 : ℝ) ^ E := hR
        _ = ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 31 := by
            rw [hB63]; field_simp [h2_31_pos.ne', h2_32_pos.ne']
    have hexp_le : ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) := by
      refine (mul_le_mul_of_nonneg_right (exp2Frac32_le_rpow F) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast 2 E, ← Real.rpow_add (by norm_num)]
      refine congrArg ((2 : ℝ) ^ ·) ?_
      have hR : (adj : ℝ) = (2 : ℝ) ^ 32 * (E : ℝ) + (F : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hadj_dm; simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
      rw [hR]; field_simp [h2_32_pos.ne']; ring
    have hadj_le : (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) ≤ (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) * (1 + η) * det2m := by
      have havg_adj : (adj : ℝ) / (2 : ℝ) ^ 32 = (avg : ℝ) / (2 : ℝ) ^ 32 + (9 : ℝ) / (2 : ℝ) ^ 32 - 384 := by
        have hnat : adj + 384 * 2 ^ 32 = avg + 9 := by clear * - havg_lo; omega
        have hR : ((adj + 384 * 2 ^ 32 : Nat) : ℝ) = ((avg + 9 : Nat) : ℝ) := congrArg Nat.cast hnat
        push_cast at hR; field_simp [h2_32_pos.ne']; linarith only [hR]
      rw [havg_adj, show (avg : ℝ) / (2 : ℝ) ^ 32 + (9 : ℝ) / (2 : ℝ) ^ 32 - 384 = ((avg : ℝ) / (2 : ℝ) ^ 32 - 384) + (9 : ℝ) / (2 : ℝ) ^ 32 by ring,
          Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_ofNat]
      have hdiv_r : (2 : ℝ) ^ ((avg : ℝ) / (2 : ℝ) ^ 32) / (2 : ℝ) ^ 384 ≤ (1 + η) * det2m := by
        rw [div_le_iff₀ h2_384_pos]
        calc (2 : ℝ) ^ ((avg : ℝ) / (2 : ℝ) ^ 32) ≤ (1 + η) * (2 : ℝ) ^ 384 * det2m := hR_ge
          _ = (1 + η) * det2m * (2 : ℝ) ^ 384 := mul_right_comm _ _ _
      have hmul := mul_le_mul_of_nonneg_right hdiv_r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32))
      calc (2 : ℝ) ^ ((avg : ℝ) / (2 : ℝ) ^ 32) / (2 : ℝ) ^ 384 * (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32)
          ≤ (1 + η) * det2m * (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) := hmul
        _ = (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) * (1 + η) * det2m := by ring
    have hfac : (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) * (1 + η) ≤ 10001 / 10000 := by
      have h9 : (2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) ≤ 100005 / 100000 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hln2 : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [h]
        have harg : Real.log 2 * ((9 : ℝ) / (2 : ℝ) ^ 32) ≤ (1 / 100000 : ℚ) := by
          rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          have h9le : (9 : ℝ) / (2 : ℝ) ^ 32 ≤ 1 / 100000 := by norm_num
          exact (mul_le_of_le_one_left (by positivity) hln2).trans h9le
        have hu := exp_le_expUpperQ (x := 1 / 100000) (by norm_num) (by norm_num) (n := 1) (by decide)
        have hq : expUpperQ (1 / 100000) 1 ≤ 100005 / 100000 := by norm_num [expUpperQ, expLowerQ, Nat.factorial]
        have hqR : (expUpperQ (1 / 100000) 1 : ℝ) ≤ 100005 / 100000 := by have h := Rat.cast_le (K := ℝ).mpr hq; push_cast at h; exact h
        exact (Real.exp_le_exp.mpr harg).trans (hu.trans hqR)
      have h1p : 1 + η ≤ 100001 / 100000 := by have h36 : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 100000 := (by norm_num); linarith only [hη1, h36]
      have hmul := mul_le_mul h9 h1p (by positivity) (by norm_num)
      exact hmul.trans (by norm_num)
    calc (detSqFp32 m D : ℝ) ≤ ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E * (2 : ℝ) ^ 32 := hdiv_le
      _ ≤ (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_right hexp_le h2_32_pos.le
      _ ≤ ((2 : ℝ) ^ ((9 : ℝ) / (2 : ℝ) ^ 32) * (1 + η) * det2m) * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_right hadj_le h2_32_pos.le
      _ ≤ ((10001 / 10000 : ℝ) * det2m) * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hdet_pos.le) h2_32_pos.le
  -- Step 6: Upper bounds when `det2m < 2^72`
  have hhi72 : det2m < (2 : ℝ) ^ 72 → E < 95 ∧ detSqFp32 m D < 2 ^ 105 := fun h72 => by
    have hlt105_R : (detSqFp32 m D : ℝ) < ((2 ^ 105 : Nat) : ℝ) := by
      have h1 : (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 < (10001 / 10000 : ℝ) * (2 : ℝ) ^ 72 * (2 : ℝ) ^ 32 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h72 (by norm_num)) h2_32_pos
      have h2 : (10001 / 10000 : ℝ) * (2 : ℝ) ^ 72 * (2 : ℝ) ^ 32 < ((2 ^ 105 : Nat) : ℝ) := by
        have h105 : (2 : ℝ) ^ 105 = 2 * ((2 : ℝ) ^ 72 * (2 : ℝ) ^ 32) := by
          have h104 : (2 : ℝ) ^ 72 * (2 : ℝ) ^ 32 = (2 : ℝ) ^ 104 :=
            (pow_add (2 : ℝ) 72 32).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide))
          rw [h104, ← pow_succ']
        rw [Nat.cast_pow, Nat.cast_ofNat, h105]
        have hp : (0 : ℝ) < (2 : ℝ) ^ 72 * (2 : ℝ) ^ 32 := mul_pos (two_pow_pos_R 72) h2_32_pos
        calc (10001 / 10000 : ℝ) * (2 : ℝ) ^ 72 * (2 : ℝ) ^ 32
            = (10001 / 10000 : ℝ) * ((2 : ℝ) ^ 72 * (2 : ℝ) ^ 32) := mul_assoc _ _ _
          _ < 2 * ((2 : ℝ) ^ 72 * (2 : ℝ) ^ 32) := mul_lt_mul_of_pos_right (by norm_num) hp
      exact htight.trans_lt (h1.trans h2)
    have hlt105 : detSqFp32 m D < 2 ^ 105 := Nat.cast_lt.mp hlt105_R
    have hE95 : E < 95 := by
      by_contra hge
      have hge95 : 95 ≤ E := Nat.le_of_not_lt hge
      have hdet_ge : 2 ^ 127 ≤ detSqFp32 m D := by
        rw [hdet_eq]
        refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr ?_
        have h1 : 2 ^ 63 ≤ exp2Frac32 F := B63_eq ▸ bdl_exp2Frac32_ge_B63 F
        have h2 : 2 ^ 95 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hge95
        calc 2 ^ 127 * 2 ^ 31 = 2 ^ 63 * 2 ^ 95 :=
          (Nat.pow_add 2 127 31).symm.trans ((congrArg (2 ^ ·) (by decide : 127 + 31 = 63 + 95)).trans (Nat.pow_add 2 63 95))
          _ ≤ exp2Frac32 F * 2 ^ E := Nat.mul_le_mul h1 h2
      have hlt_pow : 2 ^ 105 < 2 ^ 127 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.not_lt.mpr hdet_ge (hlt105.trans hlt_pow)
    exact ⟨hE95, hlt105⟩
  exact ⟨havg_lo, fun h => (hhi72 h).1, hge32, hsound, htight, fun h => (hhi72 h).2⟩

-- =====================================================================
-- Section 2: Unified Relocatable `step0AllCode` Bundle
-- =====================================================================

/-- Structured result returned by `step0AllLayout base`: ALL instruction bases + single contiguous code list. -/
structure Step0AllLayout where
  B          : Step0LeafBases
  L          : Step0LLLBases
  bLLL       : Nat
  S          : S8SubBases
  M          : S8MidBases
  U          : S8TopBases
  T          : S8UVec28Bases
  R          : Step0RunBases
  E          : Step1ExportBases
  Trial      : Step1TrialBases
  bStep0Run  : Nat
  bStep1Trial : Nat
  code       : List Instruction

/-- Build the complete contiguous Step 0 + Step 1Trial relocatable code layout starting at `base`
(total 3,575 instructions = 14,300 bytes). -/
def step0AllLayout (base : Nat) : Step0AllLayout :=
  -- 1. 15 leaf routines (Step0LeafBases, offsets 0..547)
  let p0  := base;        let c0  := biZeroCode
  let p1  := base + 8;    let c1  := biCopyCode
  let p2  := base + 18;   let c2  := biAddCode
  let p3  := base + 37;   let c3  := biSubCode
  let p4  := base + 56;   let c4  := biNegCode
  let p5  := base + 70;   let c5  := biCmpUCode
  let p6  := base + 87;   let c6  := biCmpSCode
  let p7  := base + 111;  let c7  := biMulUCode
  let p8  := base + 152;  let c8  := biMulSCode
  let p9  := base + 243;  let c9  := biIsqrtCode
  let p10 := base + 316;  let c10 := biSextCode
  let p11 := base + 333;  let c11 := biShlWordsCode
  let p12 := base + 352;  let c12 := biSarBitsCode
  let p13 := base + 405;  let c13 := biDivUCode
  let p14 := base + 491;  let c14 := biDivFloorSCode p14 p13 p4
  let B : Step0LeafBases :=
    { bZero := p0, bCopy := p1, bAdd := p2, bSub := p3, bNeg := p4, bCmpU := p5, bCmpS := p6,
      bMulU := p7, bMulS := p8, bIsqrt := p9, bSext := p10, bShlW := p11, bSar := p12, bDivU := p13, bDivS := p14 }
  -- 2. 7 LLL subroutines + fpLLLRange (offsets 547..1210)
  let p15 := base + 547;  let c15 := fpGramShiftCode p15 B
  let p16 := base + 607;  let c16 := fpCholRowCode p16 B p15
  let p17 := base + 734;  let c17 := fpSwapRowsCode
  let p18 := base + 765;  let c18 := fpStoreRowCode p18 B
  let p19 := base + 814;  let c19 := fpLovaszTestCode p19 B
  let p20 := base + 883;  let c20 := fpPsiSubModCode p20 B
  let p21 := base + 958;  let c21 := fpSizeRedCode p21 B p20
  let L : Step0LLLBases :=
    { B := B, bGram := p15, bChol := p16, bSwap := p17, bStore := p18, bLov := p19, bPsi := p20, bSizeRed := p21 }
  let p22 := base + 1121; let c22 := fpLLLRangeCode p22 L
  -- 3. Enum + Euclid + S8Sub (offsets 1210..2063)
  let p23 := base + 1210; let c23 := fpDualSetupCode p23 B
  let p24 := base + 1344; let c24 := fpEnumCode p24 B
  let p25 := base + 1630; let c25 := fpEuclidPrimalCode p25 B
  let p26 := base + 1770; let c26 := fpEuclidDualCode p26 B
  let S : S8SubBases :=
    { B := B, bGram := p15, bCholRow := p16, bStoreRow := p18, bDualSetup := p23, bEnum := p24, bEuclidPrim := p25, bEuclidDual := p26 }
  let p27 := base + 1940; let c27 := fpPrimalSvpRawCode p27 S
  let p28 := base + 1981; let c28 := fpDualSvpRawCode p28 S
  let p29 := base + 2031; let c29 := fpCholRefreshCode p29 S
  -- 4. S8Mid + UVec16 + S8Top + UVec28 (offsets 2063..2577)
  let p30 := base + 2063; let c30 := fpSizeRedRngCode p30 L
  let p31 := base + 2109
  let p32 := base + 2153
  let M : S8MidBases :=
    { L := L, S := S, hB_eq := rfl, hGram_eq := rfl, hChol_eq := rfl, hStore_eq := rfl,
      bLLL := p22, bPrimRaw := p27, bDualRaw := p28, bSizeRedRng := p30, bSweepP16 := p31, bSweepD16 := p32 }
  let c31 := fpSweepPrimal16Code p31 M
  let c32 := fpSweepDual16Code p32 M
  let p33 := base + 2192; let c33 := fpUVec16DualCode p33 M
  let p34 := base + 2261; let c34 := fpUVec16PrimalCode p34 M
  let U : S8TopBases := { M := M, bUVec16D := p33, bUVec16P := p34 }
  let p35 := base + 2323; let c35 := fpS8Primal28Code p35 U
  let p36 := base + 2415; let c36 := fpS8Dual28Code p36 U
  let T : S8UVec28Bases := { U := U, bS8Prim28 := p35, bS8Dual28 := p36 }
  let p37 := base + 2512; let c37 := fpUVec28PrimalCode p37 T
  -- 5. Log2, Exp2, CertTSq, RunSub (offsets 2598..2939)
  let p38 := base + 2598; let c38 := biLog2FpCode
  let p39 := base + 2644; let c39 := biExp2Frac32Code p39 B
  let p40 := base + 2688; let c40 := biCertTSqCode p40 B p38 p39
  let p41 := base + 2784; let c41 := fpLoadInputCode
  let p42 := base + 2807; let c42 := fpWriteOutVecCode
  let p43 := base + 2819; let c43 := fpCopyBOrigCode
  let p44 := base + 2834; let c44 := fpPrefixDropCode p44 p38
  let p45 := base + 2880; let c45 := fpDetSqFp32Code p45 p38 p39
  let R : Step0RunBases :=
    { T := T, bUVec28 := p37, bCholRef := p29, bLoadInput := p41, bWriteOut := p42, bCopyBOrig := p43,
      bLog2 := p38, bExp2 := p39, bCertTSq := p40, bPrefDrop := p44, bDetSqFp32 := p45 }
  -- 6. Step1Export + Step1TrialSub (offsets 2939..3386)
  let p46 := base + 2939; let c46 := fpExportMKleinCode
  let p47 := base + 2989; let c47 := fpExportMuBabaiCode
  let p48 := base + 3018; let c48 := fpExportDBabaiCode p48 p38
  let p49 := base + 3090; let c49 := fpExportKleinMetaCode p49 p38 B
  let E : Step1ExportBases :=
    { B := B, bLog2 := p38, bMKlein := p46, bMuBabai := p47, bDBabai := p48, bKleinMeta := p49 }
  let p50 := base + 3236; let c50 := fpCholExportCode p50 E
  let p51 := base + 3260; let c51 := step1DivCheckCodeFixed p51 B
  let p52 := base + 3332; let c52 := step1RminGateCode p52 B
  let Trial : Step1TrialBases :=
    { L := L, E := E, bLLL := p22, bDivCheck := p51, bRminGate := p52, bCholExport := p50 }
  -- 7. Top-level locked entrypoints: Step0Run + Step1Trial (offsets 3386..3575)
  let p53 := base + 3386; let c53 := step0RunCode p53 R
  let p54 := base + 3516; let c54 := step1TrialCode p54 Trial
  let code :=
    c0  ++ (c1  ++ (c2  ++ (c3  ++ (c4  ++ (c5  ++ (c6  ++ (c7  ++ (c8  ++ (c9  ++
    (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++
    (c20 ++ (c21 ++ (c22 ++ (c23 ++ (c24 ++ (c25 ++ (c26 ++ (c27 ++ (c28 ++ (c29 ++
    (c30 ++ (c31 ++ (c32 ++ (c33 ++ (c34 ++ (c35 ++ (c36 ++ (c37 ++ (c38 ++ (c39 ++
    (c40 ++ (c41 ++ (c42 ++ (c43 ++ (c44 ++ (c45 ++ (c46 ++ (c47 ++ (c48 ++ (c49 ++
    (c50 ++ (c51 ++ (c52 ++ (c53 ++ c54)))))))))))))))))))))))))))))))))))))))))))))))))))))
  { B := B, L := L, bLLL := p22, S := S, M := M, U := U, T := T, R := R, E := E, Trial := Trial,
    bStep0Run := p53, bStep1Trial := p54, code := code }

private theorem bdl_l14 (p q r : Nat) : (biDivFloorSCode p q r).length = 56 := rfl
private theorem bdl_l15 (p : Nat) (B : Step0LeafBases) : (fpGramShiftCode p B).length = 60 := rfl
private theorem bdl_l17 : fpSwapRowsCode.length = 31 := rfl
private theorem bdl_l18 (p : Nat) (B : Step0LeafBases) : (fpStoreRowCode p B).length = 49 := rfl
private theorem bdl_l19 (p : Nat) (B : Step0LeafBases) : (fpLovaszTestCode p B).length = 69 := rfl
private theorem bdl_l20 (p : Nat) (B : Step0LeafBases) : (fpPsiSubModCode p B).length = 75 := rfl
private theorem bdl_l21 (p : Nat) (B : Step0LeafBases) (q : Nat) : (fpSizeRedCode p B q).length = 163 := rfl
private theorem bdl_l22 (p : Nat) (L : Step0LLLBases) : (fpLLLRangeCode p L).length = 89 := rfl
private theorem bdl_l23 (p : Nat) (B : Step0LeafBases) : (fpDualSetupCode p B).length = 134 := rfl
private theorem bdl_l24 (p : Nat) (B : Step0LeafBases) : (fpEnumCode p B).length = 286 := rfl
private theorem bdl_l25 (p : Nat) (B : Step0LeafBases) : (fpEuclidPrimalCode p B).length = 140 := rfl
private theorem bdl_l26 (p : Nat) (B : Step0LeafBases) : (fpEuclidDualCode p B).length = 170 := rfl
private theorem bdl_l51 (p : Nat) (B : Step0LeafBases) : (step1DivCheckCodeFixed p B).length = 72 := rfl

private theorem sliceAt_cons_step {image : Image} {base k a_len next : Nat} {a b : List Instruction}
    (h : SliceAt image (base + k) (a ++ b)) (hlen : a.length = a_len) (hnext : k + a_len = next) :
    SliceAt image (base + k) a ∧ SliceAt image (base + next) b :=
  ⟨h.left, by have hr := h.right; rw [hlen, Nat.add_assoc, hnext] at hr; exact hr⟩

theorem step0AllLayout_length (base : Nat) : (step0AllLayout base).code.length = 3575 := by
  dsimp only [step0AllLayout]
  simp only [List.length_append,
    bdl_l14, bdl_l15, bdl_l17, bdl_l18, bdl_l19, bdl_l20, bdl_l21, bdl_l22,
    bdl_l23, bdl_l24, bdl_l25, bdl_l26, bdl_l51,
    fpCholRowCode_length, fpPrimalSvpRawCode_length, fpDualSvpRawCode_length,
    fpCholRefreshCode_length, fpSizeRedRngCode_length, fpSweepPrimal16Code_length,
    fpSweepDual16Code_length, fpUVec16DualCode_length, fpUVec16PrimalCode_length,
    fpS8Primal28Code_length, fpS8Dual28Code_length, fpUVec28PrimalCode_length,
    biLog2FpCode_length, biExp2Frac32Code_length, biCertTSqCode_length, fpLoadInputCode_length,
    fpWriteOutVecCode_length, fpCopyBOrigCode_length, fpPrefixDropCode_length,
    fpDetSqFp32Code_length, fpExportMKleinCode_length, fpExportMuBabaiCode_length,
    fpExportDBabaiCode_length, fpExportKleinMetaCode_length,
    fpCholExportCode_length, step1RminGateCode_length, step0RunCode_length, step1TrialCode_length]
  rfl

/-- **Single-Shot Bundle Verification Theorem:**
If `step0AllLayout base` resides in `image` at `base` with `base + 3575 < 2^17`,
then BOTH `Step0Run` AND `Step1Trial` (and ALL 55 internal subroutines!) satisfy their full `SlicesOk` invariants! -/
theorem step0All_slicesOk {image : Image} {base : Nat}
    (hslice : SliceAt image base (step0AllLayout base).code)
    (hlt : base + (step0AllLayout base).code.length < 2 ^ 17) :
    let lay := step0AllLayout base
    lay.R.SlicesOk image ∧
    SliceAt image lay.bStep0Run (step0RunCode lay.bStep0Run lay.R) ∧
    lay.bStep0Run + 130 < 2 ^ 17 ∧
    lay.Trial.SlicesOk image ∧
    SliceAt image lay.bStep1Trial (step1TrialCode lay.bStep1Trial lay.Trial) ∧
    lay.bStep1Trial + 59 < 2 ^ 17 := by
  rw [step0AllLayout_length] at hlt
  have hlt_0 : base < 2 ^ 17 := by clear * - hlt; omega
  have hlt_1 : ∀ k, k ≤ 3575 → base + k < 2 ^ 17 := fun k h => by clear * - hlt h; omega
  have hlt_2 : ∀ k n, k + n ≤ 3575 → base + k + n < 2 ^ 17 := fun k n h => by clear * - hlt h; omega
  dsimp only [step0AllLayout] at hslice
  obtain ⟨h0,  r0⟩  := sliceAt_cons_step (k := 0)    (a_len := 8)   (next := 8)    hslice rfl rfl
  obtain ⟨h1,  r1⟩  := sliceAt_cons_step (k := 8)    (a_len := 10)  (next := 18)   r0  rfl rfl
  obtain ⟨h2,  r2⟩  := sliceAt_cons_step (k := 18)   (a_len := 19)  (next := 37)   r1  rfl rfl
  obtain ⟨h3,  r3⟩  := sliceAt_cons_step (k := 37)   (a_len := 19)  (next := 56)   r2  rfl rfl
  obtain ⟨h4,  r4⟩  := sliceAt_cons_step (k := 56)   (a_len := 14)  (next := 70)   r3  rfl rfl
  obtain ⟨h5,  r5⟩  := sliceAt_cons_step (k := 70)   (a_len := 17)  (next := 87)   r4  rfl rfl
  obtain ⟨h6,  r6⟩  := sliceAt_cons_step (k := 87)   (a_len := 24)  (next := 111)  r5  rfl rfl
  obtain ⟨h7,  r7⟩  := sliceAt_cons_step (k := 111)  (a_len := 41)  (next := 152)  r6  rfl rfl
  obtain ⟨h8,  r8⟩  := sliceAt_cons_step (k := 152)  (a_len := 91)  (next := 243)  r7  rfl rfl
  obtain ⟨h9,  r9⟩  := sliceAt_cons_step (k := 243)  (a_len := 73)  (next := 316)  r8  rfl rfl
  obtain ⟨h10, r10⟩ := sliceAt_cons_step (k := 316)  (a_len := 17)  (next := 333)  r9  rfl rfl
  obtain ⟨h11, r11⟩ := sliceAt_cons_step (k := 333)  (a_len := 19)  (next := 352)  r10 rfl rfl
  obtain ⟨h12, r12⟩ := sliceAt_cons_step (k := 352)  (a_len := 53)  (next := 405)  r11 rfl rfl
  obtain ⟨h13, r13⟩ := sliceAt_cons_step (k := 405)  (a_len := 86)  (next := 491)  r12 rfl rfl
  obtain ⟨h14, r14⟩ := sliceAt_cons_step (k := 491)  (a_len := 56)  (next := 547)  r13 (bdl_l14 _ _ _) rfl
  obtain ⟨h15, r15⟩ := sliceAt_cons_step (k := 547)  (a_len := 60)  (next := 607)  r14 (bdl_l15 _ _) rfl
  obtain ⟨h16, r16⟩ := sliceAt_cons_step (k := 607)  (a_len := 127) (next := 734)  r15 (fpCholRowCode_length _ _ _) rfl
  obtain ⟨h17, r17⟩ := sliceAt_cons_step (k := 734)  (a_len := 31)  (next := 765)  r16 bdl_l17 rfl
  obtain ⟨h18, r18⟩ := sliceAt_cons_step (k := 765)  (a_len := 49)  (next := 814)  r17 (bdl_l18 _ _) rfl
  obtain ⟨h19, r19⟩ := sliceAt_cons_step (k := 814)  (a_len := 69)  (next := 883)  r18 (bdl_l19 _ _) rfl
  obtain ⟨h20, r20⟩ := sliceAt_cons_step (k := 883)  (a_len := 75)  (next := 958)  r19 (bdl_l20 _ _) rfl
  obtain ⟨h21, r21⟩ := sliceAt_cons_step (k := 958)  (a_len := 163) (next := 1121) r20 (bdl_l21 _ _ _) rfl
  obtain ⟨h22, r22⟩ := sliceAt_cons_step (k := 1121) (a_len := 89)  (next := 1210) r21 (bdl_l22 _ _) rfl
  obtain ⟨h23, r23⟩ := sliceAt_cons_step (k := 1210) (a_len := 134) (next := 1344) r22 (bdl_l23 _ _) rfl
  obtain ⟨h24, r24⟩ := sliceAt_cons_step (k := 1344) (a_len := 286) (next := 1630) r23 (bdl_l24 _ _) rfl
  obtain ⟨h25, r25⟩ := sliceAt_cons_step (k := 1630) (a_len := 140) (next := 1770) r24 (bdl_l25 _ _) rfl
  obtain ⟨h26, r26⟩ := sliceAt_cons_step (k := 1770) (a_len := 170) (next := 1940) r25 (bdl_l26 _ _) rfl
  obtain ⟨h27, r27⟩ := sliceAt_cons_step (k := 1940) (a_len := 41)  (next := 1981) r26 (fpPrimalSvpRawCode_length _ _) rfl
  obtain ⟨h28, r28⟩ := sliceAt_cons_step (k := 1981) (a_len := 50)  (next := 2031) r27 (fpDualSvpRawCode_length _ _) rfl
  obtain ⟨h29, r29⟩ := sliceAt_cons_step (k := 2031) (a_len := 32)  (next := 2063) r28 (fpCholRefreshCode_length _ _) rfl
  obtain ⟨h30, r30⟩ := sliceAt_cons_step (k := 2063) (a_len := 46)  (next := 2109) r29 (fpSizeRedRngCode_length _ _) rfl
  obtain ⟨h31, r31⟩ := sliceAt_cons_step (k := 2109) (a_len := 44)  (next := 2153) r30 (fpSweepPrimal16Code_length _ _) rfl
  obtain ⟨h32, r32⟩ := sliceAt_cons_step (k := 2153) (a_len := 39)  (next := 2192) r31 (fpSweepDual16Code_length _ _) rfl
  obtain ⟨h33, r33⟩ := sliceAt_cons_step (k := 2192) (a_len := 69)  (next := 2261) r32 (fpUVec16DualCode_length _ _) rfl
  obtain ⟨h34, r34⟩ := sliceAt_cons_step (k := 2261) (a_len := 62)  (next := 2323) r33 (fpUVec16PrimalCode_length _ _) rfl
  obtain ⟨h35, r35⟩ := sliceAt_cons_step (k := 2323) (a_len := 92)  (next := 2415) r34 (fpS8Primal28Code_length _ _) rfl
  obtain ⟨h36, r36⟩ := sliceAt_cons_step (k := 2415) (a_len := 97)  (next := 2512) r35 (fpS8Dual28Code_length _ _) rfl
  obtain ⟨h37, r37⟩ := sliceAt_cons_step (k := 2512) (a_len := 86)  (next := 2598) r36 (fpUVec28PrimalCode_length _ _) rfl
  obtain ⟨h38, r38⟩ := sliceAt_cons_step (k := 2598) (a_len := 46)  (next := 2644) r37 biLog2FpCode_length rfl
  obtain ⟨h39, r39⟩ := sliceAt_cons_step (k := 2644) (a_len := 44)  (next := 2688) r38 (biExp2Frac32Code_length _ _) rfl
  obtain ⟨h40, r40⟩ := sliceAt_cons_step (k := 2688) (a_len := 96)  (next := 2784) r39 (biCertTSqCode_length _ _ _ _) rfl
  obtain ⟨h41, r41⟩ := sliceAt_cons_step (k := 2784) (a_len := 23)  (next := 2807) r40 fpLoadInputCode_length rfl
  obtain ⟨h42, r42⟩ := sliceAt_cons_step (k := 2807) (a_len := 12)  (next := 2819) r41 fpWriteOutVecCode_length rfl
  obtain ⟨h43, r43⟩ := sliceAt_cons_step (k := 2819) (a_len := 15)  (next := 2834) r42 fpCopyBOrigCode_length rfl
  obtain ⟨h44, r44⟩ := sliceAt_cons_step (k := 2834) (a_len := 46)  (next := 2880) r43 (fpPrefixDropCode_length _ _) rfl
  obtain ⟨h45, r45⟩ := sliceAt_cons_step (k := 2880) (a_len := 59)  (next := 2939) r44 (fpDetSqFp32Code_length _ _ _) rfl
  obtain ⟨h46, r46⟩ := sliceAt_cons_step (k := 2939) (a_len := 50)  (next := 2989) r45 fpExportMKleinCode_length rfl
  obtain ⟨h47, r47⟩ := sliceAt_cons_step (k := 2989) (a_len := 29)  (next := 3018) r46 fpExportMuBabaiCode_length rfl
  obtain ⟨h48, r48⟩ := sliceAt_cons_step (k := 3018) (a_len := 72)  (next := 3090) r47 (fpExportDBabaiCode_length _ _) rfl
  obtain ⟨h49, r49⟩ := sliceAt_cons_step (k := 3090) (a_len := 146) (next := 3236) r48 (fpExportKleinMetaCode_length _ _ _) rfl
  obtain ⟨h50, r50⟩ := sliceAt_cons_step (k := 3236) (a_len := 24)  (next := 3260) r49 (fpCholExportCode_length _ _) rfl
  obtain ⟨h51, r51⟩ := sliceAt_cons_step (k := 3260) (a_len := 72)  (next := 3332) r50 (bdl_l51 _ _) rfl
  obtain ⟨h52, r52⟩ := sliceAt_cons_step (k := 3332) (a_len := 54)  (next := 3386) r51 (step1RminGateCode_length _ _) rfl
  obtain ⟨h53, h54⟩ := sliceAt_cons_step (k := 3386) (a_len := 130) (next := 3516) r52 (step0RunCode_length _ _) rfl
  have hB : Step0LeafBases.SlicesOk (step0AllLayout base).B image :=
    { hZero := h0, hCopy := h1, hAdd := h2, hSub := h3, hNeg := h4, hCmpU := h5, hCmpS := h6,
      hMulU := h7, hMulS := h8, hIsqrt := h9, hSext := h10, hShlW := h11, hSar := h12, hDivU := h13, hDivS := h14,
      hbZero := hlt_0, hbCopy := hlt_1 8 (by decide), hbAdd := hlt_1 18 (by decide),
      hbSub := hlt_1 37 (by decide), hbNeg := hlt_1 56 (by decide), hbCmpU := hlt_1 70 (by decide),
      hbCmpS := hlt_1 87 (by decide), hbMulU := hlt_1 111 (by decide), hbMulS := hlt_1 152 (by decide),
      hbIsq := hlt_1 243 (by decide), hbSext := hlt_1 316 (by decide), hbShlW := hlt_1 333 (by decide),
      hbSar := hlt_1 352 (by decide), hbDivU := hlt_1 405 (by decide), hbDivS := hlt_2 491 56 (by decide) }
  have hL : Step0LLLBases.SlicesOk (step0AllLayout base).L image :=
    { hB := hB, hGram := h15, hChol := h16, hSwap := h17, hStore := h18, hLov := h19, hPsi := h20, hSizeRed := h21,
      hbGram := hlt_2 547 60 (by decide), hbChol := hlt_2 607 127 (by decide), hbSwap := hlt_2 734 31 (by decide),
      hbStore := hlt_2 765 49 (by decide), hbLov := hlt_2 814 69 (by decide), hbPsi := hlt_2 883 75 (by decide),
      hbSR := hlt_2 958 163 (by decide) }
  have hS : S8SubBases.SlicesOk (step0AllLayout base).S image :=
    { hB := hB, hGram := h15, hCholRow := h16, hStoreRow := h18, hDualSetup := h23, hEnum := h24, hEuclidPrim := h25, hEuclidDual := h26,
      hbGram := hlt_2 547 60 (by decide), hbCholRow := hlt_2 607 127 (by decide), hbStoreRow := hlt_2 765 49 (by decide),
      hbDualSetup := hlt_2 1210 134 (by decide), hbEnum := hlt_2 1344 286 (by decide),
      hbEuclidPrim := hlt_2 1630 140 (by decide), hbEuclidDual := hlt_2 1770 170 (by decide) }
  have hM : S8MidBases.SlicesOk (step0AllLayout base).M image :=
    { hL := hL, hS := hS, hLLL := h22, hPrimRaw := h27, hDualRaw := h28, hSizeRedRng := h30, hSweepP16 := h31, hSweepD16 := h32,
      hbLLL := hlt_2 1121 89 (by decide), hbPrimRaw := hlt_2 1940 41 (by decide), hbDualRaw := hlt_2 1981 50 (by decide),
      hbSizeRedR := hlt_2 2063 46 (by decide), hbSweepP16 := hlt_2 2109 44 (by decide), hbSweepD16 := hlt_2 2153 39 (by decide) }
  have hU : S8TopBases.SlicesOk (step0AllLayout base).U image :=
    { hM := hM, hUVec16D := h33, hUVec16P := h34,
      hbUVec16D := hlt_2 2192 69 (by decide), hbUVec16P := hlt_2 2261 62 (by decide) }
  have hT : S8UVec28Bases.SlicesOk (step0AllLayout base).T image :=
    { hU := hU, hS8Prim28 := h35, hS8Dual28 := h36,
      hbS8Prim := hlt_2 2323 92 (by decide), hbS8Dual := hlt_2 2415 97 (by decide) }
  have hR : Step0RunBases.SlicesOk (step0AllLayout base).R image :=
    { hT := hT, hUVec28 := h37, hCholRef := h29, hLoadInput := h41, hWriteOut := h42, hCopyBOrig := h43,
      hLog2 := h38, hExp2 := h39, hCertTSq := h40, hPrefDrop := h44, hDetSqFp32 := h45,
      hbUVec28 := hlt_2 2512 86 (by decide), hbCholRef := hlt_2 2031 32 (by decide), hbLoadInput := hlt_2 2784 23 (by decide),
      hbWriteOut := hlt_2 2807 12 (by decide), hbCopyBOrig := hlt_2 2819 15 (by decide), hbLog2 := hlt_1 2598 (by decide),
      hbExp2 := hlt_2 2644 44 (by decide), hbCertTSq := hlt_2 2688 96 (by decide), hbPrefDrop := hlt_2 2834 46 (by decide),
      hbDetSqFp32 := hlt_2 2880 59 (by decide) }
  have hE : Step1ExportBases.SlicesOk (step0AllLayout base).E image :=
    { hB := hB, hLog2 := h38, hMKlein := h46, hMuBabai := h47, hDBabai := h48, hKleinMeta := h49,
      hbLog2 := hlt_1 2598 (by decide), hbMKlein := hlt_1 2939 (by decide), hbMuBabai := hlt_1 2989 (by decide),
      hbDBabai := hlt_2 3018 72 (by decide), hbKleinMeta := hlt_2 3090 146 (by decide) }
  have hTr : Step1TrialBases.SlicesOk (step0AllLayout base).Trial image :=
    { hL := hL, hE := hE, hLLL := h22, hDivCheck := h51, hRminGate := h52, hCholExport := h50,
      hbLLL := hlt_2 1121 89 (by decide), hbDivCheck := hlt_2 3260 72 (by decide),
      hbRminGate := hlt_2 3332 54 (by decide), hbCholExport := hlt_2 3236 24 (by decide) }
  exact ⟨hR, h53, hlt_2 3386 130 (by decide), hTr, h54, hlt_2 3516 59 (by decide)⟩

end Submission.Step0