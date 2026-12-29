import Submission.Step0.UVecDim65Cert
import Submission.Step0Base.FPEnumMath
import Submission.Step0Base.FPDualMath
import Submission.Math.CohnElkies65.CohnElkiesData28
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# `dim-65` Fixed-Point Parameters, `UVecDim65Cert` Bridge, `B9` `log2_fp32` / `T_sq`, & `S8`/`S9` Math (`FPArith65`)

Pure mathematical foundation for `Submission/Step0/`:
1. **Concrete `dim-65` Fixed-Point Constants (`S8 + S11 + B4`):**
   `FP_N = 65`, `FP_MAX_Q = 28`, `FP_L_B = 4`, `FP_P_WORDS = 6`, `FP_P = 384`,
   `FP_L_BTMP = 7`, `FP_L_MU = 7`, `FP_L_W = 14`, `alpha_inner = 1341/1000`, `alpha_outer = 136/100`.
2. **Rational `Real.log` / `Real.exp` Bounds + `Blichfeldt1914(16)` + `CohnElkiesData28`:**
   Zero-`sorry` bridges for all 6 fixed-point log constants in `UVecDim65Cert.lean` via
   `Real.sum_le_exp_of_nonneg` and `Real.exp_bound'`.
3. **Zero-`sorry` `UVecOptValid` Bridge (`Option Nat` → `DualBKZ.BlockStep`):**
   Proves `stepPrimalOpt_valid`, `stepDualOpt_valid`, `uvec_small_k_gamma_le`, and
   `uvec_step0_bmax_bound` (`b_max(65) ≤ 600881 / 100000`).
4. **`B9` Repeated-Squaring `log2Fp32` & Certified `FPCholesky` `T_sq` (`root2Pow` / `exp2Frac32`):**
   - Exact lower bound `2^(log2Fp32 x / 2^32) ≤ x` and tight upper bound `x ≤ 2^((log2Fp32 x + 2) / 2^32)`.
   - `prefix_drop_log2Fp_sound`: drop strictly decreases `det^{1/m}`; non-drop guarantees `10000/10001` slack.
   - `certifiedTSq_le_gamma_sq`: certified integer `T_sq ≤ γ^2 · (∏ r_i^2)^{1/m}` with zero false positives
     and relative tightness `≥ 1 - 2^{-25}`.
5. **`S9` `0.99-LLL` `b_max` Non-Increase Lemma & `S8` Core-10 Telescoping Lemma.**
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open Real HermiteSVP.FP HermiteSVP.Gen Submission.Step0.UVecDim65Cert
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ

-- =====================================================================
-- Section 1: Concrete `dim-65` Fixed-Point Parameters (`S8 + S11 + B4`)
-- =====================================================================

def FP_N : Nat := 65
def FP_MAX_Q : Nat := 28
def FP_L_B : Nat := 4
def FP_P_WORDS : Nat := 6
def FP_P : Nat := 384
def FP_L_BTMP : Nat := 7
def FP_L_MU : Nat := 7
def FP_L_W : Nat := 14

def FP_ALPHA_INNER : ℚ := 1341 / 1000
def FP_ALPHA_OUTER : ℚ := 136 / 100
def FP_DELTA_NUM : Nat := 99
def FP_DELTA_DEN : Nat := 100
def FP_M_SQ_0 : ℚ := (2 : ℚ) ^ 204
def FP_S1_NAT : Nat := 2 ^ 106

/-- Target Hermite multiplier `γ = 2951135 / 1000000`. -/
def GAMMA_NUM : Nat := 2951135
def GAMMA_DEN : Nat := 1000000

theorem fp_params_consistent :
    FP_P = 64 * FP_P_WORDS ∧
    0 < FP_P_WORDS ∧
    0 < FP_L_B ∧
    FP_L_B < FP_L_BTMP ∧
    FP_L_BTMP ≤ FP_L_W ∧
    FP_L_MU ≤ FP_L_W ∧
    FP_P_WORDS < FP_L_MU ∧
    FP_P_WORDS < FP_L_W ∧
    2 * FP_L_B + 1 ≤ FP_L_W ∧
    FP_N = 65 ∧
    FP_MAX_Q = 28 := by
  decide

/-- Fixed-point Cholesky precision margin at `FP_N = 65, FP_P = 384`:
`8^65 * 10000 ≤ 2^384` (actually `8^65 = 2^195`, leaving `189` bits of headroom!). -/
theorem fp_cholesky_prec_65 : (8 : ℚ) ^ 65 * 10000 ≤ (2 : ℚ) ^ FP_P := by
  have h8 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by
    rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
  rw [h8]
  calc (2 : ℚ) ^ 195 * 10000
      ≤ (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 209 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by decide)

/-- Step 0 + Step 1 (`s_p`-shifted Gram `≤ 2^{138}`) fits comfortably under `FP_M_SQ_0 = 2^{204}`
and `(1 + 65) * 2^{204} ≤ (2^{106})^2`. -/
theorem fp_m_sq_0_le_s1_sq : (1 + (FP_N : ℚ)) * FP_M_SQ_0 ≤ (FP_S1_NAT : ℚ) ^ 2 := by
  unfold FP_N FP_M_SQ_0 FP_S1_NAT
  push_cast
  calc (1 + (65 : ℚ)) * (2 : ℚ) ^ 204
      ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 204 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 211 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 212 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ = ((2 : ℚ) ^ 106) ^ 2 := by rw [← pow_mul]

/-- Entry headroom for `S11` unified `FP_L_B = 4` (`255` signed bits): `2^{185} < 2^{255}`. -/
theorem fp_lb4_entry_headroom : (2 : Int) ^ 185 < (2 : Int) ^ (64 * FP_L_B - 1) :=
  pow_lt_pow_right₀ (by decide) (by decide)

-- =====================================================================
-- Section 2: Rational `Real.exp` / `Real.log` Certificates (Zero `sorry`)
-- =====================================================================

/-- Exact rational Taylor partial sum `∑_{k < n} x^k / k!` (computable via `decide` on `ℚ`). -/
def expLowerQ (x : ℚ) : Nat → ℚ
  | 0 => 0
  | n + 1 => expLowerQ x n + x ^ n / (n.factorial : ℚ)

theorem expLowerQ_eq_sum (x : ℚ) (n : Nat) :
    (expLowerQ x n : ℝ) = ∑ m ∈ Finset.range n, (x : ℝ) ^ m / (m.factorial : ℝ) := by
  induction n with
  | zero => simp [expLowerQ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [expLowerQ]
    push_cast
    rfl

theorem expLowerQ_le_exp {x : ℚ} (hx : 0 ≤ x) (n : Nat) :
    (expLowerQ x n : ℝ) ≤ Real.exp (x : ℝ) := by
  rw [expLowerQ_eq_sum]
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) n

/-- Exact rational Taylor upper bound for `exp x` when `0 ≤ x ≤ 1`. -/
def expUpperQ (x : ℚ) (n : Nat) : ℚ :=
  expLowerQ x n + x ^ n * ((n : ℚ) + 1) / ((n.factorial : ℚ) * (n : ℚ))

theorem exp_le_expUpperQ {x : ℚ} (h1 : 0 ≤ x) (h2 : x ≤ 1) {n : Nat} (hn : 0 < n) :
    Real.exp (x : ℝ) ≤ (expUpperQ x n : ℝ) := by
  unfold expUpperQ
  push_cast
  rw [expLowerQ_eq_sum]
  exact Real.exp_bound' (by exact_mod_cast h1) (by exact_mod_cast h2) hn

theorem log_rat_le_of_expLowerQ {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) (n : Nat)
    (hchk : a ≤ expLowerQ x n) :
    Real.log (a : ℝ) ≤ (x : ℝ) := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast ha)]
  exact (Rat.cast_le (K := ℝ).mpr hchk).trans (expLowerQ_le_exp hx n)

theorem rat_le_log_of_expUpperQ_half {a x : ℚ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    {n : Nat} (hn : 0 < n) (hchk : (expUpperQ (x / 2) n) ^ 2 ≤ a) :
    (x : ℝ) ≤ Real.log (a : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ha)]
  have hhalf : Real.exp ((x / 2 : ℚ) : ℝ) ≤ (expUpperQ (x / 2) n : ℝ) :=
    exp_le_expUpperQ (by linarith) (by linarith) hn
  have hexp : Real.exp (x : ℝ) = (Real.exp ((x / 2 : ℚ) : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hexp]
  calc (Real.exp ((x / 2 : ℚ) : ℝ)) ^ 2
      ≤ (expUpperQ (x / 2) n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    _ = (((expUpperQ (x / 2) n) ^ 2 : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (a : ℝ) := Rat.cast_le.mpr hchk

theorem log_1341_le : Real.log ((1341 : ℝ) / 1000) ≤ (LOG_A_1341_UB : ℝ) / (SCALE : ℝ) := by
  have h := log_rat_le_of_expLowerQ (a := 1341 / 1000)
    (x := (LOG_A_1341_UB : ℚ) / (SCALE : ℚ)) (by norm_num) (by norm_num [LOG_A_1341_UB, SCALE]) 12
    (by norm_num [expLowerQ, Nat.factorial, LOG_A_1341_UB, SCALE])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem log_136_le : Real.log ((136 : ℝ) / 100) ≤ (LOG_A_136_UB : ℝ) / (SCALE : ℝ) := by
  have h := log_rat_le_of_expLowerQ (a := 136 / 100)
    (x := (LOG_A_136_UB : ℚ) / (SCALE : ℚ)) (by norm_num) (by norm_num [LOG_A_136_UB, SCALE]) 12
    (by norm_num [expLowerQ, Nat.factorial, LOG_A_136_UB, SCALE])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem log_h16_le : Real.log ((177771 : ℝ) / 100000) ≤ (LOG_H16_UB : ℝ) / (SCALE : ℝ) := by
  have h := log_rat_le_of_expLowerQ (a := 177771 / 100000)
    (x := (LOG_H16_UB : ℚ) / (SCALE : ℚ)) (by norm_num) (by norm_num [LOG_H16_UB, SCALE]) 14
    (by norm_num [expLowerQ, Nat.factorial, LOG_H16_UB, SCALE])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem log_h28_le : Real.log ((212091 : ℝ) / 100000) ≤ (LOG_H28_UB : ℝ) / (SCALE : ℝ) := by
  have h := log_rat_le_of_expLowerQ (a := 212091 / 100000)
    (x := (LOG_H28_UB : ℚ) / (SCALE : ℚ)) (by norm_num) (by norm_num [LOG_H28_UB, SCALE]) 16
    (by norm_num [expLowerQ, Nat.factorial, LOG_H28_UB, SCALE])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem log_slack_le : Real.log ((10001 : ℝ) / 10000) ≤ (LOG_SLACK_UB : ℝ) / (SCALE : ℝ) := by
  have h := log_rat_le_of_expLowerQ (a := 10001 / 10000)
    (x := (LOG_SLACK_UB : ℚ) / (SCALE : ℚ)) (by norm_num) (by norm_num [LOG_SLACK_UB, SCALE]) 4
    (by norm_num [expLowerQ, Nat.factorial, LOG_SLACK_UB, SCALE])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem log_gamma_ge : (LOG_GAMMA_LB : ℝ) / (SCALE : ℝ) ≤ Real.log ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) := by
  have h := rat_le_log_of_expUpperQ_half (a := (GAMMA_NUM : ℚ) / (GAMMA_DEN : ℚ))
    (x := (LOG_GAMMA_LB : ℚ) / (SCALE : ℚ))
    (by norm_num [GAMMA_NUM, GAMMA_DEN]) (by norm_num [LOG_GAMMA_LB, SCALE])
    (by norm_num [LOG_GAMMA_LB, SCALE]) (n := 14) (by decide)
    (by norm_num [expUpperQ, expLowerQ, Nat.factorial, LOG_GAMMA_LB, SCALE, GAMMA_NUM, GAMMA_DEN])
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem exp_bmax65_le : Real.exp ((bmaxLogBound 65 : ℝ) / (SCALE : ℝ)) ≤ (600881 : ℝ) / 100000 := by
  have h65 : bmaxLogBound 65 = 1793225196601 := by decide
  rw [h65]
  have h := rat_le_log_of_expUpperQ_half (a := 600881 / 100000)
    (x := (1793225196601 : ℚ) / (SCALE : ℚ))
    (by norm_num) (by norm_num [SCALE]) (by norm_num [SCALE]) (n := 16) (by decide)
    (by norm_num [expUpperQ, expLowerQ, Nat.factorial, SCALE])
  have h' : (1793225196601 : ℝ) / (SCALE : ℝ) ≤ Real.log ((600881 : ℝ) / 100000) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  calc Real.exp ((1793225196601 : ℝ) / (SCALE : ℝ))
      ≤ Real.exp (Real.log ((600881 : ℝ) / 100000)) := Real.exp_le_exp.mpr h'
    _ = (600881 : ℝ) / 100000 := Real.exp_log (by norm_num)

/-- Verified Blichfeldt(16) constant (`177593 / 100000`) with `1001/1000` Cholesky slack
strictly below `177771 / 100000`. -/
theorem blichfeldt_16_eff_le :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ))) *
      ((1001 : ℝ) / 1000) ≤ (177771 : ℝ) / 100000 := by
  have hb := blichfeldt_bound_of_check (k := 16) (gNum := 177593) (gDen := 100000)
    (by decide) (by decide) (by decide)
  have hsqrt : Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ))) ≤
      (177593 : ℝ) / 100000 := by
    calc _ ≤ Real.sqrt (((177593 : ℝ) / 100000) ^ 2) := Real.sqrt_le_sqrt hb
      _ = (177593 : ℝ) / 100000 := Real.sqrt_sq (by norm_num)
  nlinarith

/-- Verified `CohnElkiesData28` constant (`√(448924 / 100000)`) with `1001/1000` Cholesky slack
strictly below `212091 / 100000`. -/
theorem ce28_eff_le :
    Real.sqrt ((448924 : ℝ) / 100000) * ((1001 : ℝ) / 1000) ≤ (212091 : ℝ) / 100000 := by
  have hsq : (448924 : ℝ) / 100000 ≤ ((211879 : ℝ) / 100000) ^ 2 := by norm_num
  have hsqrt : Real.sqrt ((448924 : ℝ) / 100000) ≤ (211879 : ℝ) / 100000 := by
    calc _ ≤ Real.sqrt (((211879 : ℝ) / 100000) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (211879 : ℝ) / 100000 := Real.sqrt_sq (by norm_num)
  nlinarith

-- =====================================================================
-- Section 3: Zero-`sorry` `UVecOptValid` Bridge (`Option Nat` → `DualBKZ`)
-- =====================================================================

/-- Real-valued fixed-point invariant linking normalized prefix log-determinants `y m`
to the kernel-checked `Option Nat` profile `U` (erased `none` entries impose no constraint!). -/
def UVecOptValid (n : Nat) (y : Nat → ℝ) (U : List (Option Nat)) : Prop :=
  U.length = n + 1 ∧ ∀ m ≤ n, ∀ v : Nat, getOpt U m = some v → y m ≤ (v : ℝ) / (SCALE : ℝ)

theorem uvecOptValid_initLLL {n logA : Nat} {y : Nat → ℝ} {alpha : ℝ}
    (hlogA : Real.log alpha ≤ (logA : ℝ) / (SCALE : ℝ))
    (hinit : ∀ m ≤ n, y m ≤ ((m : ℝ) * ((n - m : Nat) : ℝ) / 4) * Real.log alpha) :
    UVecOptValid n y (initLLL logA n) := by
  refine ⟨by simp [initLLL], fun m hm v hv => ?_⟩
  have hget : getOpt (initLLL logA n) m = some ((m * (n - m) * logA + 3) / 4) := by
    unfold getOpt initLLL
    have hlt : m < n + 1 := by omega
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  rw [hget] at hv
  injection hv with hv'
  subst hv'
  have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
  have hmn_nn : (0 : ℝ) ≤ (m : ℝ) * ((n - m : Nat) : ℝ) / 4 := by positivity
  have hceil : ((m * (n - m) * logA : Nat) : ℝ) / 4 ≤ (((m * (n - m) * logA + 3) / 4 : Nat) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (ceil_div_sound (d := 4) (by decide) (m * (n - m) * logA))
    push_cast at h ⊢; linarith
  calc y m ≤ ((m : ℝ) * ((n - m : Nat) : ℝ) / 4) * Real.log alpha := hinit m hm
    _ ≤ ((m : ℝ) * ((n - m : Nat) : ℝ) / 4) * ((logA : ℝ) / (SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogA hmn_nn
    _ = (((m * (n - m) * logA : Nat) : ℝ) / 4) / (SCALE : ℝ) := by push_cast; ring
    _ ≤ (((m * (n - m) * logA + 3) / 4 : Nat) : ℝ) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right hceil hS.le

/-- Single `PRIMAL(a, a + beta)` step preserves `UVecOptValid` with ZERO `sorry`! -/
theorem stepPrimalOpt_valid {n beta logH a : Nat} {y y' : Nat → ℝ} {U : List (Option Nat)}
    (hbeta : 2 ≤ beta) (ha : a + beta ≤ n)
    (hvalid : UVecOptValid n y U)
    (hout : ∀ m ≤ n, m ≤ a ∨ a + beta ≤ m → y' m ≤ y m)
    (hgain : y' (a + 1) ≤ (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * y a +
      (1 / (beta : ℝ)) * y (a + beta) + (logH : ℝ) / (SCALE : ℝ)) :
    UVecOptValid n y' (stepPrimalOpt beta logH a U) := by
  refine ⟨by rw [stepPrimalOpt, writeWindowOpt_length, hvalid.1], fun m hm v hv => ?_⟩
  unfold stepPrimalOpt at hv
  by_cases hm1 : m = a + 1
  · subst hm1
    rw [getOpt_writeWindowOpt_pos (by rw [hvalid.1]; omega)] at hv
    cases hUa : getOpt U a with
    | none => simp only [hUa] at hv; cases hv
    | some ua =>
      cases hUb : getOpt U (a + beta) with
      | none => simp only [hUa, hUb] at hv; cases hv
      | some ub =>
        simp only [hUa, hUb] at hv
        injection hv with hv'; subst hv'
        have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
        have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
        have hya := hvalid.2 a (by omega) ua hUa
        have hyb := hvalid.2 (a + beta) ha ub hUb
        have hceil : (((beta - 1) * ua + ub : Nat) : ℝ) / (beta : ℝ) ≤
            ((((beta - 1) * ua + ub + (beta - 1)) / beta : Nat) : ℝ) := by
          have h := Nat.cast_le (α := ℝ).mpr
            (ceil_div_sound (d := beta) (by omega) ((beta - 1) * ua + ub))
          rw [div_le_iff₀ hb_pos]; push_cast at h ⊢; linarith
        push_cast
        rw [add_div]
        calc y' (a + 1)
            ≤ (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((ua : ℝ) / (SCALE : ℝ)) +
              (1 / (beta : ℝ)) * ((ub : ℝ) / (SCALE : ℝ)) + (logH : ℝ) / (SCALE : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hya (by positivity : (0 : ℝ) ≤ ((beta - 1 : Nat) : ℝ) / (beta : ℝ))
                have h2 := mul_le_mul_of_nonneg_left hyb (by positivity : (0 : ℝ) ≤ 1 / (beta : ℝ))
                linarith
          _ = ((((beta - 1) * ua + ub : Nat) : ℝ) / (beta : ℝ)) / (SCALE : ℝ) + (logH : ℝ) / (SCALE : ℝ) := by
                push_cast; ring
          _ ≤ ((((beta - 1) * ua + ub + (beta - 1)) / beta : Nat) : ℝ) / (SCALE : ℝ) + (logH : ℝ) / (SCALE : ℝ) :=
                add_le_add (div_le_div_of_nonneg_right hceil hS.le) le_rfl
  · by_cases hin : a < m ∧ m < a + beta
    · rw [getOpt_writeWindowOpt_erased hm1 hin.1 hin.2] at hv
      cases hv
    · have hout_m : m ≤ a ∨ a + beta ≤ m := by omega
      rw [getOpt_writeWindowOpt_outside hm1 hout_m] at hv
      exact (hout m hm hout_m).trans (hvalid.2 m hm v hv)

/-- Single `DUAL(a, a + beta)` step preserves `UVecOptValid` with ZERO `sorry`! -/
theorem stepDualOpt_valid {n beta logH a : Nat} {y y' : Nat → ℝ} {U : List (Option Nat)}
    (hbeta : 2 ≤ beta) (ha : a + beta ≤ n)
    (hvalid : UVecOptValid n y U)
    (hout : ∀ m ≤ n, m ≤ a ∨ a + beta ≤ m → y' m ≤ y m)
    (hgain : y' (a + beta - 1) ≤ (1 / (beta : ℝ)) * y a +
      (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * y (a + beta) + (logH : ℝ) / (SCALE : ℝ)) :
    UVecOptValid n y' (stepDualOpt beta logH a U) := by
  refine ⟨by rw [stepDualOpt, writeWindowOpt_length, hvalid.1], fun m hm v hv => ?_⟩
  unfold stepDualOpt at hv
  by_cases hm1 : m = a + beta - 1
  · subst hm1
    rw [getOpt_writeWindowOpt_pos (by rw [hvalid.1]; omega)] at hv
    cases hUa : getOpt U a with
    | none => simp only [hUa] at hv; cases hv
    | some ua =>
      cases hUb : getOpt U (a + beta) with
      | none => simp only [hUa, hUb] at hv; cases hv
      | some ub =>
        simp only [hUa, hUb] at hv
        injection hv with hv'; subst hv'
        have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
        have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
        have hya := hvalid.2 a (by omega) ua hUa
        have hyb := hvalid.2 (a + beta) ha ub hUb
        have hceil : ((ua + (beta - 1) * ub : Nat) : ℝ) / (beta : ℝ) ≤
            (((ua + (beta - 1) * ub + (beta - 1)) / beta : Nat) : ℝ) := by
          have h := Nat.cast_le (α := ℝ).mpr
            (ceil_div_sound (d := beta) (by omega) (ua + (beta - 1) * ub))
          rw [div_le_iff₀ hb_pos]; push_cast at h ⊢; linarith
        push_cast
        rw [add_div]
        calc y' (a + beta - 1)
            ≤ (1 / (beta : ℝ)) * ((ua : ℝ) / (SCALE : ℝ)) +
              (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((ub : ℝ) / (SCALE : ℝ)) + (logH : ℝ) / (SCALE : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hya (by positivity : (0 : ℝ) ≤ 1 / (beta : ℝ))
                have h2 := mul_le_mul_of_nonneg_left hyb (by positivity : (0 : ℝ) ≤ ((beta - 1 : Nat) : ℝ) / (beta : ℝ))
                linarith
          _ = (((ua + (beta - 1) * ub : Nat) : ℝ) / (beta : ℝ)) / (SCALE : ℝ) + (logH : ℝ) / (SCALE : ℝ) := by
                push_cast; ring
          _ ≤ (((ua + (beta - 1) * ub + (beta - 1)) / beta : Nat) : ℝ) / (SCALE : ℝ) + (logH : ℝ) / (SCALE : ℝ) :=
                add_le_add (div_le_div_of_nonneg_right hceil hS.le) le_rfl
  · by_cases hin : a < m ∧ m < a + beta
    · rw [getOpt_writeWindowOpt_erased hm1 hin.1 hin.2] at hv
      cases hv
    · have hout_m : m ≤ a ∨ a + beta ≤ m := by omega
      rw [getOpt_writeWindowOpt_outside hm1 hout_m] at hv
      exact (hout m hm hout_m).trans (hvalid.2 m hm v hv)

/-- Small-`k` (`29 ≤ k ≤ 39`) final Hermite bound from `UVecDim65Cert.cert_small_k_le_gamma`. -/
theorem uvec_small_k_gamma_le {k : Nat} (h1 : 29 ≤ k) (h2 : k ≤ 39) {y1 : ℝ}
    (hy : ∀ v, evalPrunedDBKZ 28 2 LOG_A_136_UB LOG_H28_UB k = some v → y1 ≤ (v : ℝ) / (SCALE : ℝ)) :
    Real.exp y1 ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by
  obtain ⟨v, hev, hle⟩ := cert_small_k_le_gamma h1 h2
  have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
  have h1' : y1 ≤ (LOG_GAMMA_LB : ℝ) / (SCALE : ℝ) :=
    (hy v hev).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hS.le)
  calc Real.exp y1 ≤ Real.exp (Real.log ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ))) :=
        Real.exp_le_exp.mpr (h1'.trans log_gamma_ge)
    _ = (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := Real.exp_log (by unfold GAMMA_NUM GAMMA_DEN; positivity)

-- =====================================================================
-- Section 4: `B9` Fixed-Point `log2Fp32` & Prefix-Drop Soundness
-- =====================================================================

def B63 : Nat := 2 ^ 63

theorem B63_eq : B63 = 2 ^ 63 := rfl

theorem B63_pos_R : (0 : ℝ) < (B63 : ℝ) :=
  Nat.cast_pos.mpr (by unfold B63; exact Nat.pow_pos (by decide))

theorem two_pow_pos_R (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n :=
  pow_pos (by norm_num : (0 : ℝ) < 2) n

theorem prod_range_le_prod_range {n : Nat} {f g : Nat → ℝ}
    (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp only [Finset.prod_range_zero, le_refl]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega)))
      (h1 n (by omega)) (h0 n (by omega)) ?_
    exact Finset.prod_nonneg fun i hi => (h0 i (by have := Finset.mem_range.mp hi; omega)).trans
      (h1 i (by have := Finset.mem_range.mp hi; omega))

/-- One repeated-squaring fractional bit step on normalized 64-bit mantissa `m ∈ [2^63, 2^64)`. -/
def log2FracIter : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, m, acc =>
    let sq := (m * m) / 2 ^ 63
    if 2 ^ 64 ≤ sq then
      log2FracIter k (sq / 2) (2 * acc + 1)
    else
      log2FracIter k sq (2 * acc)

/-- 32-bit fractional binary logarithm `log2Fp32 x ≈ ⌊2^32 · log₂(x)⌋` (pure integer, zero LUT!). -/
def log2Fp32 (x : Nat) : Nat :=
  let e := Nat.log2 x
  let m0 := if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)
  e * 2 ^ 32 + log2FracIter 32 m0 0

/-- Exact repeated-squaring lower invariant:
`(2 : ℝ) ^ (log2FracIter k m acc) ≤ (2 : ℝ) ^ (acc * 2^k) * ((m : ℝ) / B63) ^ (2^k)`! -/
theorem log2FracIter_lower : ∀ (k m acc : Nat),
    2 ^ 63 ≤ m → m < 2 ^ 64 →
    (2 : ℝ) ^ (log2FracIter k m acc) ≤
      (2 : ℝ) ^ (acc * 2 ^ k) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ k)
  | 0, m, acc, hm_lo, _ => by
    simp only [log2FracIter, Nat.pow_zero, Nat.mul_one, pow_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) / (B63 : ℝ) := by
      rw [one_le_div B63_pos_R]
      exact Nat.cast_le.mpr hm_lo
    exact le_mul_of_one_le_right (by positivity) hm1
  | k + 1, m, acc, hm_lo, hm_hi => by
    unfold log2FracIter
    dsimp only
    set sq := (m * m) / 2 ^ 63
    have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
    have hsq_le : (sq : ℝ) ≤ (m : ℝ) ^ 2 / (B63 : ℝ) := by
      rw [le_div_iff₀ h2_63_pos]
      have hdiv : sq * B63 ≤ m * m := Nat.div_mul_le_self (m * m) B63
      have hR : ((sq * B63 : Nat) : ℝ) ≤ ((m * m : Nat) : ℝ) := Nat.cast_le.mpr hdiv
      rw [Nat.cast_mul, Nat.cast_mul] at hR
      nlinarith
    have hsq_ge : 2 ^ 63 ≤ sq := by
      have : 2 ^ 63 * 2 ^ 63 ≤ m * m := Nat.mul_le_mul hm_lo hm_lo
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr this
    have hsq_lt : sq < 2 ^ 65 := by
      have : m * m < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hm_hi hm_hi
      have hpow : 2 ^ 64 * 2 ^ 64 = 2 ^ 65 * 2 ^ 63 := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      rw [hpow] at this
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr this
    split_ifs with hge
    · have hm'_lo : 2 ^ 63 ≤ sq / 2 := by
        have h64 : 2 ^ 64 = 2 ^ 63 * 2 := Nat.pow_succ 2 63
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (h64 ▸ hge)
      have hm'_hi : sq / 2 < 2 ^ 64 := by
        have h65 : 2 ^ 65 = 2 ^ 64 * 2 := Nat.pow_succ 2 64
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (h65 ▸ hsq_lt)
      have ih := log2FracIter_lower k (sq / 2) (2 * acc + 1) hm'_lo hm'_hi
      have hm'_le : ((sq / 2 : Nat) : ℝ) / (B63 : ℝ) ≤ ((m : ℝ) / (B63 : ℝ)) ^ 2 / 2 := by
        have h2 : ((sq / 2 : Nat) : ℝ) ≤ (sq : ℝ) / 2 := by
          have : (sq / 2) * 2 ≤ sq := Nat.div_mul_le_self sq 2
          have hR : (((sq / 2) * 2 : Nat) : ℝ) ≤ (sq : ℝ) := Nat.cast_le.mpr this
          push_cast at hR; linarith
        calc ((sq / 2 : Nat) : ℝ) / (B63 : ℝ)
            ≤ ((sq : ℝ) / 2) / (B63 : ℝ) := div_le_div_of_nonneg_right h2 h2_63_pos.le
          _ ≤ (((m : ℝ) ^ 2 / (B63 : ℝ)) / 2) / (B63 : ℝ) :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsq_le (by norm_num)) h2_63_pos.le
          _ = ((m : ℝ) / (B63 : ℝ)) ^ 2 / 2 := by ring
      have hpow_step : (2 : ℝ) ^ ((2 * acc + 1) * 2 ^ k) * (((sq / 2 : Nat) : ℝ) / (B63 : ℝ)) ^ (2 ^ k) ≤
          (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1)) := by
        calc _ ≤ (2 : ℝ) ^ ((2 * acc + 1) * 2 ^ k) * (((m : ℝ) / (B63 : ℝ)) ^ 2 / 2) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) h2_63_pos.le) hm'_le _) (by positivity)
          _ = (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1)) := by
              rw [div_pow, ← pow_mul, show (2 * acc + 1) * 2 ^ k = acc * (2 ^ k * 2) + 2 ^ k by ring,
                pow_add, show 2 ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ 2 k, show 2 * 2 ^ k = 2 ^ k * 2 by ring]
              have hne : (2 : ℝ) ^ (2 ^ k) ≠ 0 := by positivity
              field_simp [hne]
      exact ih.trans hpow_step
    · have hm'_hi : sq < 2 ^ 64 := Nat.lt_of_not_ge hge
      have ih := log2FracIter_lower k sq (2 * acc) hsq_ge hm'_hi
      have hm'_le : (sq : ℝ) / (B63 : ℝ) ≤ ((m : ℝ) / (B63 : ℝ)) ^ 2 := by
        calc (sq : ℝ) / (B63 : ℝ)
            ≤ ((m : ℝ) ^ 2 / (B63 : ℝ)) / (B63 : ℝ) :=
              div_le_div_of_nonneg_right hsq_le h2_63_pos.le
          _ = ((m : ℝ) / (B63 : ℝ)) ^ 2 := by ring
      have hpow_step : (2 : ℝ) ^ (2 * acc * 2 ^ k) * ((sq : ℝ) / (B63 : ℝ)) ^ (2 ^ k) ≤
          (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1)) := by
        calc _ ≤ (2 : ℝ) ^ (2 * acc * 2 ^ k) * (((m : ℝ) / (B63 : ℝ)) ^ 2) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) h2_63_pos.le) hm'_le _) (by positivity)
          _ = (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1)) := by
              rw [← pow_mul, show 2 ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ 2 k,
                show 2 * acc * 2 ^ k = acc * (2 ^ k * 2) by ring, show 2 * 2 ^ k = 2 ^ k * 2 by ring]
      exact ih.trans hpow_step

/-- Exact repeated-squaring upper invariant:
`(2 : ℝ) ^ (acc * 2^k) * ((m : ℝ) / B63) ^ (2^k) ≤ (2 : ℝ) ^ (log2FracIter k m acc + 1) * (1 + 1/B63)^(2^k - 1)`. -/
theorem log2FracIter_upper : ∀ (k m acc : Nat),
    2 ^ 63 ≤ m → m < 2 ^ 64 →
    (2 : ℝ) ^ (acc * 2 ^ k) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (log2FracIter k m acc + 1) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k - 1)
  | 0, m, acc, _, hm_hi => by
    simp only [log2FracIter, pow_one, Nat.sub_self, pow_zero, mul_one, pow_succ]
    have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
    have hm2 : (m : ℝ) / (B63 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ h2_63_pos]
      have hnat : m ≤ 2 * B63 := by
        have h64 : 2 ^ 64 = 2 * B63 := by unfold B63; rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hR : (m : ℝ) ≤ ((2 * B63 : Nat) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_mul, Nat.cast_ofNat] at hR; exact hR
    exact mul_le_mul_of_nonneg_left hm2 (by positivity)
  | k + 1, m, acc, hm_lo, hm_hi => by
    unfold log2FracIter
    dsimp only
    set sq := (m * m) / 2 ^ 63
    have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
    have hsq_ge : 2 ^ 63 ≤ sq := by
      have : 2 ^ 63 * 2 ^ 63 ≤ m * m := Nat.mul_le_mul hm_lo hm_lo
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr this
    have hsq_lt : sq < 2 ^ 65 := by
      have : m * m < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hm_hi hm_hi
      have hpow : 2 ^ 64 * 2 ^ 64 = 2 ^ 65 * 2 ^ 63 := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      rw [hpow] at this
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr this
    have hsq_lb : (m : ℝ) ^ 2 / (B63 : ℝ) - 1 ≤ (sq : ℝ) := by
      have hmod := Nat.div_add_mod (m * m) (2 ^ 63)
      have hlt : (m * m) % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hnat : m * m < (sq + 1) * B63 := by
        unfold B63; rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hmod; omega
      have hR : ((m * m : Nat) : ℝ) < (((sq + 1) * B63 : Nat) : ℝ) := Nat.cast_lt.mpr hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
      rw [sub_le_iff_le_add, div_le_iff₀ h2_63_pos]
      nlinarith
    have h1p_nn : (0 : ℝ) ≤ 1 + (1 : ℝ) / (B63 : ℝ) := add_nonneg zero_le_one (div_nonneg zero_le_one h2_63_pos.le)
    have hsub_pow : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]; omega
    split_ifs with hge
    · have hm'_lo : 2 ^ 63 ≤ sq / 2 := by
        have h64 : 2 ^ 64 = 2 ^ 63 * 2 := Nat.pow_succ 2 63
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (h64 ▸ hge)
      have hm'_hi : sq / 2 < 2 ^ 64 := by
        have h65 : 2 ^ 65 = 2 ^ 64 * 2 := Nat.pow_succ 2 64
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (h65 ▸ hsq_lt)
      have ih := log2FracIter_upper k (sq / 2) (2 * acc + 1) hm'_lo hm'_hi
      have hm'_ge : ((m : ℝ) / (B63 : ℝ)) ^ 2 / 2 ≤
          (((sq / 2 : Nat) : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) := by
        have hdiv2 : (sq : ℝ) / 2 - 1 / 2 ≤ ((sq / 2 : Nat) : ℝ) := by
          have : sq ≤ 2 * (sq / 2) + 1 := by omega
          have hR : (sq : ℝ) ≤ (2 * (sq / 2) + 1 : Nat) := Nat.cast_le.mpr this
          push_cast at hR; linarith
        have hge1 : (1 : ℝ) ≤ ((sq / 2 : Nat) : ℝ) / (B63 : ℝ) := by
          rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr hm'_lo
        have h1 : ((m : ℝ) / (B63 : ℝ)) ^ 2 / 2 ≤ ((sq / 2 : Nat) : ℝ) / (B63 : ℝ) + 1 / (B63 : ℝ) := by
          have h2 : (m : ℝ) ^ 2 / (B63 : ℝ) / 2 ≤ ((sq / 2 : Nat) : ℝ) + 1 := by linarith
          calc ((m : ℝ) / (B63 : ℝ)) ^ 2 / 2
              = ((m : ℝ) ^ 2 / (B63 : ℝ) / 2) / (B63 : ℝ) := by ring
            _ ≤ (((sq / 2 : Nat) : ℝ) + 1) / (B63 : ℝ) := div_le_div_of_nonneg_right h2 h2_63_pos.le
            _ = ((sq / 2 : Nat) : ℝ) / (B63 : ℝ) + 1 / (B63 : ℝ) := by ring
        nlinarith [div_pos zero_lt_one h2_63_pos]
      calc (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1))
          = (2 : ℝ) ^ ((2 * acc + 1) * 2 ^ k) * (((m : ℝ) / (B63 : ℝ)) ^ 2 / 2) ^ (2 ^ k) := by
              symm
              rw [div_pow, ← pow_mul, show (2 * acc + 1) * 2 ^ k = acc * (2 ^ k * 2) + 2 ^ k by ring,
                pow_add, show 2 ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ 2 k, show 2 * 2 ^ k = 2 ^ k * 2 by ring]
              have hne : (2 : ℝ) ^ (2 ^ k) ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ (2 : ℝ) ^ ((2 * acc + 1) * 2 ^ k) *
              ((((sq / 2 : Nat) : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ))) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm'_ge _) (by positivity)
        _ = ((2 : ℝ) ^ ((2 * acc + 1) * 2 ^ k) * (((sq / 2 : Nat) : ℝ) / (B63 : ℝ)) ^ (2 ^ k)) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k) := by rw [mul_pow]; ring
        _ ≤ ((2 : ℝ) ^ (log2FracIter k (sq / 2) (2 * acc + 1) + 1) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k - 1)) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_right ih (pow_nonneg h1p_nn _)
        _ = (2 : ℝ) ^ (log2FracIter k (sq / 2) (2 * acc + 1) + 1) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1) - 1) := by
              rw [hsub_pow, pow_add]; ring
    · have hm'_hi : sq < 2 ^ 64 := Nat.lt_of_not_ge hge
      have ih := log2FracIter_upper k sq (2 * acc) hsq_ge hm'_hi
      have hm'_ge : ((m : ℝ) / (B63 : ℝ)) ^ 2 ≤
          ((sq : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) := by
        have hge1 : (1 : ℝ) ≤ (sq : ℝ) / (B63 : ℝ) := by
          rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr hsq_ge
        have h1 : ((m : ℝ) / (B63 : ℝ)) ^ 2 ≤ (sq : ℝ) / (B63 : ℝ) + 1 / (B63 : ℝ) := by
          calc ((m : ℝ) / (B63 : ℝ)) ^ 2
              = ((m : ℝ) ^ 2 / (B63 : ℝ)) / (B63 : ℝ) := by ring
            _ ≤ ((sq : ℝ) + 1) / (B63 : ℝ) := div_le_div_of_nonneg_right (by linarith) h2_63_pos.le
            _ = (sq : ℝ) / (B63 : ℝ) + 1 / (B63 : ℝ) := by ring
        nlinarith [div_pos zero_lt_one h2_63_pos]
      calc (2 : ℝ) ^ (acc * 2 ^ (k + 1)) * ((m : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1))
          = (2 : ℝ) ^ (2 * acc * 2 ^ k) * (((m : ℝ) / (B63 : ℝ)) ^ 2) ^ (2 ^ k) := by
              rw [← pow_mul, show 2 ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ 2 k,
                show 2 * acc * 2 ^ k = acc * (2 ^ k * 2) by ring, show 2 * 2 ^ k = 2 ^ k * 2 by ring]
        _ ≤ (2 : ℝ) ^ (2 * acc * 2 ^ k) *
              (((sq : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ))) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm'_ge _) (by positivity)
        _ = ((2 : ℝ) ^ (2 * acc * 2 ^ k) * ((sq : ℝ) / (B63 : ℝ)) ^ (2 ^ k)) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k) := by rw [mul_pow]; ring
        _ ≤ ((2 : ℝ) ^ (log2FracIter k sq (2 * acc) + 1) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k - 1)) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_right ih (pow_nonneg h1p_nn _)
        _ = (2 : ℝ) ^ (log2FracIter k sq (2 * acc) + 1) *
              (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ (k + 1) - 1) := by
              rw [hsub_pow, pow_add]; ring

private theorem norm_m0_bounds {x : Nat} (hx : 0 < x) :
    let e := Nat.log2 x
    let m0 := if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)
    2 ^ 63 ≤ m0 ∧ m0 < 2 ^ 64 ∧
    (2 : ℝ) ^ e * ((m0 : ℝ) / (B63 : ℝ)) ≤ (x : ℝ) ∧
    (x : ℝ) ≤ (2 : ℝ) ^ e * ((m0 : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) := by
  dsimp only
  set e := Nat.log2 x
  have hlo : 2 ^ e ≤ x := Nat.log2_self_le (by omega)
  have hhi : x < 2 ^ (e + 1) := Nat.lt_log2_self
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  split_ifs with he
  · have hpow_e : 2 ^ e = B63 * 2 ^ (e - 63) := by
      unfold B63; rw [← Nat.pow_add, show 63 + (e - 63) = e by omega]
    have hpow_e1 : 2 ^ (e + 1) = 2 ^ 64 * 2 ^ (e - 63) := by
      rw [← Nat.pow_add, show 64 + (e - 63) = e + 1 by omega]
    have hm_lo : 2 ^ 63 ≤ x / 2 ^ (e - 63) :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (hpow_e ▸ hlo)
    have hm_hi : x / 2 ^ (e - 63) < 2 ^ 64 :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hpow_e1 ▸ hhi)
    have hpR : (2 : ℝ) ^ e = (B63 : ℝ) * (2 : ℝ) ^ (e - 63) := by
      have h' : ((2 ^ e : Nat) : ℝ) = ((B63 * 2 ^ (e - 63) : Nat) : ℝ) := congrArg Nat.cast hpow_e
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
    refine ⟨hm_lo, hm_hi, ?_, ?_⟩
    · have hdiv : (x / 2 ^ (e - 63)) * 2 ^ (e - 63) ≤ x := Nat.div_mul_le_self _ _
      have hR : (((x / 2 ^ (e - 63)) * 2 ^ (e - 63) : Nat) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hdiv
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
      rw [hpR]; field_simp [h2_63_pos.ne']; linarith
    · have hlt : x < (x / 2 ^ (e - 63) + 1) * 2 ^ (e - 63) := by
        have hdm := Nat.div_add_mod x (2 ^ (e - 63))
        have hml := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := e - 63) (by decide))
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
      have hR : (x : ℝ) ≤ ((x / 2 ^ (e - 63) : Nat) : ℝ) * (2 : ℝ) ^ (e - 63) + (2 : ℝ) ^ (e - 63) := by
        have hR' : (x : ℝ) ≤ (((x / 2 ^ (e - 63) + 1) * 2 ^ (e - 63) : Nat) : ℝ) := Nat.cast_le.mpr hlt.le
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hR'
        linarith
      have hm1 : (1 : ℝ) ≤ ((x / 2 ^ (e - 63) : Nat) : ℝ) / (B63 : ℝ) := by
        rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr hm_lo
      rw [hpR]
      have hsimp : (B63 : ℝ) * (2 : ℝ) ^ (e - 63) * (((x / 2 ^ (e - 63) : Nat) : ℝ) / (B63 : ℝ)) *
          (1 + 1 / (B63 : ℝ)) =
          ((x / 2 ^ (e - 63) : Nat) : ℝ) * (2 : ℝ) ^ (e - 63) +
          (((x / 2 ^ (e - 63) : Nat) : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ (e - 63) := by
        field_simp [h2_63_pos.ne']
      rw [hsimp]
      have hge_term : (2 : ℝ) ^ (e - 63) ≤ (((x / 2 ^ (e - 63) : Nat) : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ (e - 63) :=
        le_mul_of_one_le_left (pow_nonneg (by norm_num) _) hm1
      linarith
  · have hpow63 : B63 = 2 ^ e * 2 ^ (63 - e) := by
      unfold B63; rw [← Nat.pow_add, show e + (63 - e) = 63 by omega]
    have hpow64 : 2 ^ 64 = 2 ^ (e + 1) * 2 ^ (63 - e) := by
      rw [← Nat.pow_add, show e + 1 + (63 - e) = 64 by omega]
    have hm_lo : 2 ^ 63 ≤ x * 2 ^ (63 - e) := by
      rw [← B63_eq, hpow63]; exact Nat.mul_le_mul_right _ hlo
    have hm_hi : x * 2 ^ (63 - e) < 2 ^ 64 := by
      rw [hpow64]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
    have hpR : (B63 : ℝ) = (2 : ℝ) ^ e * (2 : ℝ) ^ (63 - e) := by
      have h' : (B63 : ℝ) = ((2 ^ e * 2 ^ (63 - e) : Nat) : ℝ) := congrArg Nat.cast hpow63
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
    have heq : (2 : ℝ) ^ e * (((x * 2 ^ (63 - e) : Nat) : ℝ) / (B63 : ℝ)) = (x : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpR]; field_simp
    refine ⟨hm_lo, hm_hi, heq.le, ?_⟩
    rw [heq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg x) (le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le))

private theorem one_add_inv2_63_pow_le_two :
    (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ 33) ≤ 2 := by
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have h1 : 1 + (1 : ℝ) / (B63 : ℝ) ≤ Real.exp ((1 : ℝ) / (B63 : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 : ℝ) / (B63 : ℝ))]
  have hpow : (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ 33) ≤ Real.exp ((2 : ℝ) ^ 33 / (B63 : ℝ)) := by
    calc (1 + (1 : ℝ) / (B63 : ℝ)) ^ (2 ^ 33)
        ≤ (Real.exp ((1 : ℝ) / (B63 : ℝ))) ^ (2 ^ 33) :=
          pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg zero_le_one h2_63_pos.le)) h1 (2 ^ 33)
      _ = Real.exp (((2 ^ 33 : Nat) : ℝ) * ((1 : ℝ) / (B63 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((2 : ℝ) ^ 33 / (B63 : ℝ)) := by rw [Nat.cast_pow, Nat.cast_ofNat]; ring_nf
  have hexp_le : (2 : ℝ) ^ 33 / (B63 : ℝ) ≤ (1 / 2 : ℚ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have h63_nat : B63 = 2 ^ 33 * 2 ^ 30 := by unfold B63; rw [← Nat.pow_add]
    have h63 : (B63 : ℝ) = (2 : ℝ) ^ 33 * (2 : ℝ) ^ 30 := by
      have h' : (B63 : ℝ) = ((2 ^ 33 * 2 ^ 30 : Nat) : ℝ) := congrArg Nat.cast h63_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
    rw [h63, div_mul_eq_div_div, div_self (two_pow_pos_R 33).ne']
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 30 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ 30 := pow_le_pow_right₀ (by norm_num) (by decide)
      simpa only [pow_one] using this
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hhalf : Real.exp ((1 / 2 : ℚ) : ℝ) ≤ 2 := by
    have hu := exp_le_expUpperQ (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by decide)
    have hq : expUpperQ (1 / 2) 4 ≤ 2 := by norm_num [expUpperQ, expLowerQ, Nat.factorial]
    exact hu.trans (by exact_mod_cast hq)
  exact hpow.trans ((Real.exp_le_exp.mpr hexp_le).trans hhalf)

/-- **Certified `B9` `log2Fp32` Two-Sided Accuracy Theorem:**
For EVERY `x > 0`:
`2 ^ (log2Fp32 x / 2^32) ≤ x ≤ 2 ^ ((log2Fp32 x + 2) / 2^32)`!
Zero LUTs, zero `Real.log` derivatives, error strictly `< 2^{-31}` bits! -/
theorem log2Fp32_bounds {x : Nat} (hx : 0 < x) :
    (2 : ℝ) ^ ((log2Fp32 x : ℝ) / (2 : ℝ) ^ 32) ≤ (x : ℝ) ∧
    (x : ℝ) ≤ (2 : ℝ) ^ (((log2Fp32 x : ℝ) + 2) / (2 : ℝ) ^ 32) := by
  unfold log2Fp32
  set e := Nat.log2 x
  set m0 := if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)
  set f := log2FracIter 32 m0 0
  obtain ⟨hm_lo, hm_hi, hxm_lo, hxm_hi⟩ := norm_m0_bounds hx
  have h2_32_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := two_pow_pos_R 32
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hlow := log2FracIter_lower 32 m0 0 hm_lo hm_hi
  simp only [Nat.zero_mul, pow_zero, one_mul] at hlow
  have hup := log2FracIter_upper 32 m0 0 hm_lo hm_hi
  simp only [Nat.zero_mul, pow_zero, one_mul] at hup
  have hinv_cancel : ((2 ^ 32 : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 32) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2_32_pos.ne']
  constructor
  · have hstep := Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hlow (div_nonneg zero_le_one h2_32_pos.le)
    rw [← Real.rpow_natCast 2 f, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((m0 : ℝ) / (B63 : ℝ)) (2 ^ 32),
        ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) h2_63_pos.le), hinv_cancel, Real.rpow_one] at hstep
    have hexp_eq : ((e * 2 ^ 32 + f : Nat) : ℝ) / (2 : ℝ) ^ 32 =
        (e : ℝ) + (f : ℝ) * (1 / (2 : ℝ) ^ 32) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2_32_pos.ne']
    rw [hexp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg (by norm_num) _)).trans hxm_lo
  · have hpow_x : (x : ℝ) ^ (2 ^ 32) ≤ (2 : ℝ) ^ (e * 2 ^ 32 + f + 2) := by
      have h1 : (x : ℝ) ^ (2 ^ 32) ≤
          ((2 : ℝ) ^ e * ((m0 : ℝ) / (B63 : ℝ)) * (1 + 1 / (B63 : ℝ))) ^ (2 ^ 32) :=
        pow_le_pow_left₀ (Nat.cast_nonneg x) hxm_hi (2 ^ 32)
      have h2 : ((2 : ℝ) ^ e * ((m0 : ℝ) / (B63 : ℝ)) * (1 + 1 / (B63 : ℝ))) ^ (2 ^ 32) =
          (2 : ℝ) ^ (e * 2 ^ 32) * ((m0 : ℝ) / (B63 : ℝ)) ^ (2 ^ 32) *
          (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32) := by
        rw [mul_pow, mul_pow, ← pow_mul]
      have h1p_nn : (0 : ℝ) ≤ 1 + 1 / (B63 : ℝ) := add_nonneg zero_le_one (div_nonneg zero_le_one h2_63_pos.le)
      have h3 : (2 : ℝ) ^ (e * 2 ^ 32) * ((m0 : ℝ) / (B63 : ℝ)) ^ (2 ^ 32) *
          (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32) ≤
          (2 : ℝ) ^ (e * 2 ^ 32) *
            ((2 : ℝ) ^ (f + 1) * (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32 - 1)) *
            (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hup (pow_nonneg (by norm_num) _)) (pow_nonneg h1p_nn _)
      have h4 : (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32 - 1) * (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32) ≤ 2 := by
        rw [← pow_add]
        have hle_exp : (2 ^ 32 - 1) + 2 ^ 32 ≤ 2 ^ 33 := by decide
        have hmono := pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le)) hle_exp
        exact hmono.trans one_add_inv2_63_pow_le_two
      calc (x : ℝ) ^ (2 ^ 32)
          ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := h3
        _ = (2 : ℝ) ^ (e * 2 ^ 32 + f + 1) *
            ((1 + 1 / (B63 : ℝ)) ^ (2 ^ 32 - 1) * (1 + 1 / (B63 : ℝ)) ^ (2 ^ 32)) := by
            rw [show e * 2 ^ 32 + f + 1 = e * 2 ^ 32 + (f + 1) by omega,
                pow_add (2 : ℝ) (e * 2 ^ 32) (f + 1)]
            simp only [mul_assoc]
        _ ≤ (2 : ℝ) ^ (e * 2 ^ 32 + f + 1) * 2 :=
            mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (e * 2 ^ 32 + f + 2) := by
            rw [← pow_succ]
    have hstep := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg x) _) hpow_x (div_nonneg zero_le_one h2_32_pos.le)
    rw [← Real.rpow_natCast (x : ℝ) (2 ^ 32), ← Real.rpow_mul (Nat.cast_nonneg x),
        hinv_cancel, Real.rpow_one,
        ← Real.rpow_natCast 2 (e * 2 ^ 32 + f + 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hstep
    refine hstep.trans_eq ?_
    congr 1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- Product form of `log2Fp32_bounds` over `Finset.range n`. -/
theorem prod_log2Fp32_bounds {D : Nat → Nat} {n : Nat} (hD : ∀ i < n, 0 < D i) :
    (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤
      ∏ i ∈ Finset.range n, (D i : ℝ) ∧
    ∏ i ∈ Finset.range n, (D i : ℝ) ≤
      (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) + 2 * n : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih fun i hi => hD i (by omega)
    obtain ⟨h_lo, h_hi⟩ := log2Fp32_bounds (hD n (Nat.lt_succ_self n))
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    constructor
    · calc (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) + log2Fp32 (D n) : Nat) : ℝ) / (2 : ℝ) ^ 32)
          = (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
            (2 : ℝ) ^ ((log2Fp32 (D n) : ℝ) / (2 : ℝ) ^ 32) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
        _ ≤ (∏ i ∈ Finset.range n, (D i : ℝ)) * (D n : ℝ) :=
              mul_le_mul ih_lo h_lo (by positivity) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    · calc (∏ i ∈ Finset.range n, (D i : ℝ)) * (D n : ℝ)
          ≤ (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) + 2 * n : Nat) : ℝ) / (2 : ℝ) ^ 32) *
            (2 : ℝ) ^ (((log2Fp32 (D n) : ℝ) + 2) / (2 : ℝ) ^ 32) :=
              mul_le_mul ih_hi h_hi (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (((∑ i ∈ Finset.range n, log2Fp32 (D i) + log2Fp32 (D n) + 2 * (n + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring

/-- Helper: `((1 + η) / (1 - η)) ≤ 2 ^ (1 / 2^32)` whenever `0 ≤ η ≤ 1 / 2^36`. -/
theorem one_add_div_one_sub_le_rpow32 {η : ℝ} (_h0 : 0 ≤ η) (h1 : η ≤ 1 / (2 : ℝ) ^ 36) :
    (1 + η) / (1 - η) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
  have h1m : (0 : ℝ) < 1 - η := by
    have : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 2 := by norm_num
    linarith
  have h2pow : (1 + (1 : ℝ) / (2 : ℝ) ^ 33) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
    have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := rat_le_log_of_expUpperQ_half (a := 2) (x := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (n := 4) (by decide) (by norm_num [expUpperQ, expLowerQ, Nat.factorial])
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_ge : 1 + Real.log 2 * (1 / (2 : ℝ) ^ 32) ≤ Real.exp (Real.log 2 * (1 / (2 : ℝ) ^ 32)) := by
      linarith [Real.add_one_le_exp (Real.log 2 * (1 / (2 : ℝ) ^ 32))]
    have hmul : (1 : ℝ) / (2 : ℝ) ^ 33 ≤ Real.log 2 * (1 / (2 : ℝ) ^ 32) := by
      have : (1 : ℝ) / (2 : ℝ) ^ 33 = (1 / 2) * (1 / (2 : ℝ) ^ 32) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hln2 (by positivity)
    linarith
  have hfrac : (1 + η) / (1 - η) ≤ 1 + (1 : ℝ) / (2 : ℝ) ^ 33 := by
    rw [div_le_iff₀ h1m]
    have h36 : (1 : ℝ) / (2 : ℝ) ^ 36 ≤ (1 : ℝ) / (2 : ℝ) ^ 35 := by norm_num
    have h33 : (1 : ℝ) / (2 : ℝ) ^ 33 = 8 * ((1 : ℝ) / (2 : ℝ) ^ 36) := by norm_num
    nlinarith
  exact hfrac.trans h2pow

/-- **`B9` Fixed-Point `log2Fp32` Prefix-Drop Soundness Theorem:**
Given `FPCholesky` diagonals `D i ≈ 2^P * r_sq i` with relative error `η ≤ 2^{-36}`:
1. **Drop (`m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full`):** strictly implies
   `(∏_{i ≤ j} r_sq i)^m ≤ (∏_{i < m} r_sq i)^(j + 1)` (`det(prefix)^{1/(j+1)} ≤ det(full)^{1/m}`).
2. **Non-drop (`(j + 1) * S_full < m * S_pref + 4 * m * (j + 1)`):** implies
   `(∏_{i < m} r_sq i)^(j + 1) ≤ (10001 / 10000)^(2 * m * (j + 1)) * (∏_{i ≤ j} r_sq i)^m`
   (`det(full)^{1/m} ≤ (10001 / 10000) * det(prefix)^{1/(j+1)}`). -/
theorem prefix_drop_log2Fp_sound {m j P : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hj : j + 1 ≤ m)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_lo : ∀ i < m, (1 - η) * r_sq i ≤ (D i : ℝ) / (2 : ℝ) ^ P)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ P ≤ (1 + η) * r_sq i) :
    let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (D i)
    let S_full := ∑ i ∈ Finset.range m, log2Fp32 (D i)
    (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full →
      (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m ≤ (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1)) ∧
    ((j + 1) * S_full < m * S_pref + 4 * m * (j + 1) →
      (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) ≤
        ((10001 : ℝ) / 10000) ^ (2 * m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m) := by
  dsimp only
  set S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (D i)
  set S_full := ∑ i ∈ Finset.range m, log2Fp32 (D i)
  have h1m_pos : (0 : ℝ) < 1 - η := by
    have : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 2 := by norm_num
    linarith
  have h1p_pos : (0 : ℝ) < 1 + η := by linarith
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hprod_lo : ∀ n ≤ m, ((1 - η) * (2 : ℝ) ^ P) ^ n * ∏ i ∈ Finset.range n, r_sq i ≤
      ∏ i ∈ Finset.range n, (D i : ℝ) := by
    intro n hn
    have hconst : ((1 - η) * (2 : ℝ) ^ P) ^ n = ∏ _i ∈ Finset.range n, ((1 - η) * (2 : ℝ) ^ P) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_range_le_prod_range
      (fun i hi => by have := hr i (by omega); positivity) ?_
    intro i hi
    have him : i < m := by omega
    have := (le_div_iff₀ h2P_pos).mp (hD_lo i him)
    nlinarith
  have hprod_hi : ∀ n ≤ m, ∏ i ∈ Finset.range n, (D i : ℝ) ≤
      ((1 + η) * (2 : ℝ) ^ P) ^ n * ∏ i ∈ Finset.range n, r_sq i := by
    intro n hn
    have hconst : ((1 + η) * (2 : ℝ) ^ P) ^ n = ∏ _i ∈ Finset.range n, ((1 + η) * (2 : ℝ) ^ P) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_range_le_prod_range (fun _ _ => Nat.cast_nonneg _) ?_
    intro i hi
    have him : i < m := by omega
    have := (div_le_iff₀ h2P_pos).mp (hD_hi i him)
    nlinarith
  obtain ⟨hpref_lo, hpref_hi⟩ := prod_log2Fp32_bounds (n := j + 1) (fun i hi => hD_pos i (by omega))
  obtain ⟨hfull_lo, hfull_hi⟩ := prod_log2Fp32_bounds (n := m) hD_pos
  have hrat := one_add_div_one_sub_le_rpow32 hη0 hη1
  have hrat_pow : ((1 + η) / (1 - η)) ^ (m * (j + 1)) ≤
      (2 : ℝ) ^ (((m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
    calc ((1 + η) / (1 - η)) ^ (m * (j + 1))
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32)) ^ (m * (j + 1)) :=
          pow_le_pow_left₀ (by positivity) hrat (m * (j + 1))
      _ = (2 : ℝ) ^ (((m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
          rw [← Real.rpow_natCast _ (m * (j + 1)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
  have hr_pref_nn : 0 ≤ ∏ i ∈ Finset.range (j + 1), r_sq i :=
    Finset.prod_nonneg fun i hi => (hr i (by have := Finset.mem_range.mp hi; omega)).le
  have hr_full_nn : 0 ≤ ∏ i ∈ Finset.range m, r_sq i :=
    Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le
  constructor
  · intro hdrop
    have hD_pref : ((1 - η) * (2 : ℝ) ^ P) ^ ((j + 1) * m) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m ≤
        (2 : ℝ) ^ (((m * (S_pref + 2 * (j + 1)) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) hr_pref_nn)
        ((hprod_lo (j + 1) hj).trans hpref_hi) m
      rw [mul_pow, ← pow_mul] at h1
      calc ((1 - η) * (2 : ℝ) ^ P) ^ ((j + 1) * m) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m
          ≤ ((2 : ℝ) ^ (((S_pref + 2 * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32)) ^ m := h1
        _ = (2 : ℝ) ^ (((m * (S_pref + 2 * (j + 1)) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
            rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
    have hD_full : (2 : ℝ) ^ ((((j + 1) * S_full : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤
        ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) := by
      have h1 := pow_le_pow_left₀ (by positivity) (hfull_lo.trans (hprod_hi m le_rfl)) (j + 1)
      rw [mul_pow, ← pow_mul] at h1
      calc (2 : ℝ) ^ ((((j + 1) * S_full : Nat) : ℝ) / (2 : ℝ) ^ 32)
          = ((2 : ℝ) ^ (((S_full : Nat) : ℝ) / (2 : ℝ) ^ 32)) ^ (j + 1) := by
              rw [← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
        _ ≤ ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) := h1
    have hexp_le : (((m * (S_pref + 2 * (j + 1)) + m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤
        ((((j + 1) * S_full : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show m * (S_pref + 2 * (j + 1)) + m * (j + 1) ≤ (j + 1) * S_full by nlinarith)
    have h2_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    rw [show (((m * (S_pref + 2 * (j + 1)) + m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) =
        (((m * (S_pref + 2 * (j + 1)) : Nat) : ℝ) / (2 : ℝ) ^ 32) +
        (((m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) by push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2_le
    have hcomb : ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m *
        ((1 + η) / (1 - η)) ^ (m * (j + 1)) ≤
        ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) := by
      rw [show (j + 1) * m = m * (j + 1) by ring] at hD_pref
      exact (mul_le_mul hD_pref hrat_pow (by positivity) (by positivity)).trans (h2_le.trans hD_full)
    have hcancel : ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m *
        ((1 + η) / (1 - η)) ^ (m * (j + 1)) =
        ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m := by
      rw [mul_pow, mul_pow, div_pow]
      have hne : (1 - η) ^ (m * (j + 1)) ≠ 0 := pow_ne_zero _ h1m_pos.ne'
      field_simp [hne]
    rw [hcancel] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  · intro hnodrop
    have hD_full : ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) ≤
        (2 : ℝ) ^ ((((j + 1) * (S_full + 2 * m) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) hr_full_nn)
        ((hprod_lo m le_rfl).trans hfull_hi) (j + 1)
      rw [mul_pow, ← pow_mul] at h1
      calc ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1)
          ≤ ((2 : ℝ) ^ (((S_full + 2 * m : Nat) : ℝ) / (2 : ℝ) ^ 32)) ^ (j + 1) := h1
        _ = (2 : ℝ) ^ ((((j + 1) * (S_full + 2 * m) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
            rw [← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
    have hD_pref : (2 : ℝ) ^ (((m * S_pref : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤
        ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m := by
      have h1 := pow_le_pow_left₀ (by positivity) (hpref_lo.trans (hprod_hi (j + 1) hj)) m
      rw [mul_pow, ← pow_mul, show (j + 1) * m = m * (j + 1) by ring] at h1
      calc (2 : ℝ) ^ (((m * S_pref : Nat) : ℝ) / (2 : ℝ) ^ 32)
          = ((2 : ℝ) ^ (((S_pref : Nat) : ℝ) / (2 : ℝ) ^ 32)) ^ m := by
              rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
        _ ≤ ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m := h1
    have hexp_le : ((((j + 1) * (S_full + 2 * m) : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤
        (((m * S_pref + 6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (j + 1) * (S_full + 2 * m) ≤ m * S_pref + 6 * m * (j + 1) by nlinarith)
    have h2_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    rw [show (((m * S_pref + 6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) =
        (((m * S_pref : Nat) : ℝ) / (2 : ℝ) ^ 32) +
        (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) by push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2_le
    have h7_le : (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ ((10001 : ℝ) / 10000) ^ 2 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hln2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have harg : Real.log 2 * ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ (1 / 10000 : ℚ) := by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        have : (7 : ℝ) / (2 : ℝ) ^ 32 ≤ 1 / 10000 := by norm_num
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hu := exp_le_expUpperQ (x := 1 / 10000) (by norm_num) (by norm_num) (n := 3) (by decide)
      have hq : expUpperQ (1 / 10000) 3 ≤ (10001 / 10000 : ℚ) ^ 2 := by
        norm_num [expUpperQ, expLowerQ, Nat.factorial]
      have hqR : (expUpperQ (1 / 10000) 3 : ℝ) ≤ ((10001 : ℝ) / 10000) ^ 2 := by
        have h' := Rat.cast_le (K := ℝ).mpr hq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h'
      exact (Real.exp_le_exp.mpr harg).trans (hu.trans hqR)
    have h7_pow : (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
        ((1 + η) / (1 - η)) ^ (m * (j + 1)) ≤
        ((10001 : ℝ) / 10000) ^ (2 * m * (j + 1)) := by
      have hmul_pow : (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
          (2 : ℝ) ^ (((m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) =
          ((2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32)) ^ (m * (j + 1)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast _ (m * (j + 1)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
              ((1 + η) / (1 - η)) ^ (m * (j + 1))
          ≤ (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
              (2 : ℝ) ^ (((m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) :=
              mul_le_mul_of_nonneg_left hrat_pow (by positivity)
        _ = ((2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32)) ^ (m * (j + 1)) := hmul_pow
        _ ≤ (((10001 : ℝ) / 10000) ^ 2) ^ (m * (j + 1)) :=
              pow_le_pow_left₀ (by positivity) h7_le (m * (j + 1))
        _ = ((10001 : ℝ) / 10000) ^ (2 * m * (j + 1)) := by
              rw [← pow_mul, mul_assoc]
    have hcomb : ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) ≤
        ((1 + η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m *
        (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) :=
      hD_full.trans (h2_le.trans (mul_le_mul_of_nonneg_right hD_pref (by positivity)))
    have hdiv_step : (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1) ≤
        ((1 + η) / (1 - η)) ^ (m * (j + 1)) *
        (2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
        (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m := by
      have hpos_den : (0 : ℝ) < ((1 - η) * (2 : ℝ) ^ P) ^ (m * (j + 1)) := by positivity
      refine le_of_mul_le_mul_left ?_ hpos_den
      refine hcomb.trans_eq ?_
      rw [mul_pow, mul_pow, div_pow]
      have hne : (1 - η) ^ (m * (j + 1)) ≠ 0 := pow_ne_zero _ h1m_pos.ne'
      field_simp [hne]
    calc (∏ i ∈ Finset.range m, r_sq i) ^ (j + 1)
        ≤ ((2 : ℝ) ^ (((6 * m * (j + 1) : Nat) : ℝ) / (2 : ℝ) ^ 32) *
            ((1 + η) / (1 - η)) ^ (m * (j + 1))) *
            (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m := by linarith
      _ ≤ ((10001 : ℝ) / 10000) ^ (2 * m * (j + 1)) * (∏ i ∈ Finset.range (j + 1), r_sq i) ^ m :=
            mul_le_mul_of_nonneg_right h7_pow (pow_nonneg hr_pref_nn m)

-- =====================================================================
-- Section 6: `S9` `0.99-LLL` `b_max` Non-Increase Lemma
-- =====================================================================

/-- One elementary `0.99-LLL` size-reduction preserves `max_t gsSqQ B t ≤ M`. -/
theorem max_gsSqQ_preserved_rowUpdate {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) {M : ℚ}
    (hmax : ∀ t (ht : t < k), gsSqQ B t ht ≤ M)
    {i j : Nat} (hji : j < i) (hik : i < k) (q : Int) :
    ∀ t (ht : t < k), gsSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) t ht ≤ M := by
  intro t ht
  rw [gsSqQ_rowUpdate_eq B hdet hji hik ht q]
  exact hmax t ht

/-- One failing Lovász swap preserves `max_t gsSqQ B t ≤ M` (`S9` `b_max` non-increase!). -/
theorem max_gsSqQ_preserved_lovaszSwap {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) {M : ℚ}
    (hmax : ∀ t (ht : t < k), gsSqQ B t ht ≤ M)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    ∀ t (ht : t < k), gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht ≤ M := by
  have hswap := (fp_swap_decreases_phi_and_preserves_max B hdet hi hik (by decide) (by decide) hlt).2
  intro t ht
  exact (hswap t ht).trans (max_le (hmax (i - 1) (by omega)) (hmax t ht))

end Submission.Step0
