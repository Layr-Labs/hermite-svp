import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.Bound

/-!
# Certified RV64IM 2-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-64`, `n ≤ 64`)

Implements and formally certifies word-aligned (`P = 320 = 5 × 64` bits, `L_MU = 6`, `L_W = 9`)
2-stage Progressive Fixed-Point Cholesky LLL:
- Stage 1: `delta_1 = 800/1000` (`alpha_1 = 182151/100000`, `d_swap = 4001/5000`)
- Stage 2: `delta_2 = 960/1000` (`alpha_2 = 141045/100000`, `d_swap = 96001/100000`, `gamma = 226`)
across all `1 ≤ k ≤ p ≤ 64` and all eligible inputs `RiscvDimensionInput p basis`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 227171464954227

def spaceBound : Nat := 1486944

def gammaNumerator : Nat := 120

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificates (`fpParams64_s1`, `fpParams64_s2`)
-- =====================================================================

private theorem pow_56_25_64 : (56 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 76 := by
  have h1 : (56 / 25 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 38 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  calc (56 / 25 : ℚ) ^ 64 = ((56 / 25 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 38) ^ 2 := h2
    _ = (2 : ℚ) ^ 76 := by rw [← pow_mul]

private theorem pow_K_64 : (64 / 5 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 236 := by
  have h1 : (64 / 5 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 59 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  calc (64 / 5 : ℚ) ^ 64 = ((64 / 5 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 59) ^ 4 := h2
    _ = (2 : ℚ) ^ 236 := by rw [← pow_mul]

private theorem pow_18_64 : (18 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 268 := by
  have h1 : (18 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 67 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  calc (18 : ℚ) ^ 64 = ((18 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 67) ^ 4 := h2
    _ = (2 : ℚ) ^ 268 := by rw [← pow_mul]

private theorem pow_half_d1_6 : 2 * 883001 ^ 6 < 1000000 ^ 6 := by norm_num

private theorem pow_half_d2_63 : 2 * 989001 ^ 63 < 1000000 ^ 63 := by norm_num

private theorem pow_70_d1_390 : (2 : ℚ) ^ 70 * (883001 : ℚ) ^ 390 < (1000000 : ℚ) ^ 390 := by
  have h : (2 : ℚ) ^ 35 * (883001 : ℚ) ^ 195 < (1000000 : ℚ) ^ 195 := by norm_num
  have h2 := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : Nat) ≠ 0)
  calc (2 : ℚ) ^ 70 * (883001 : ℚ) ^ 390
      = ((2 : ℚ) ^ 35 * (883001 : ℚ) ^ 195) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ < ((1000000 : ℚ) ^ 195) ^ 2 := h2
    _ = (1000000 : ℚ) ^ 390 := by rw [← pow_mul]

private theorem pow_d1_223_40 : (2 : ℚ) ^ 40 * (883001 : ℚ) ^ 223 < (1000000 : ℚ) ^ 223 := by
  norm_num

private theorem pow_alpha1_104 : (500000 / 315999 : ℚ) ^ 104 ≤ (2 : ℚ) ^ 69 := by
  have h1 : (500000 / 315999 : ℚ) ^ 8 ≤ 79 / 2 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 13
  calc (500000 / 315999 : ℚ) ^ 104 = ((500000 / 315999 : ℚ) ^ 8) ^ 13 := by rw [← pow_mul]
    _ ≤ (79 / 2 : ℚ) ^ 13 := h2
    _ ≤ (2 : ℚ) ^ 69 := by norm_num

private theorem pow_alpha_63 :
    (500000 / 368999 : ℚ) ^ 63 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have h1 : (500000 / 368999 : ℚ) ^ 9 ≤ 154 / 10 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 7
  have h3 : (154 / 10 : ℚ) ^ 7 ≤
      ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
    unfold gammaNumerator gammaDenominator; norm_num
  calc (500000 / 368999 : ℚ) ^ 63 = ((500000 / 368999 : ℚ) ^ 9) ^ 7 := by rw [← pow_mul]
    _ ≤ (154 / 10 : ℚ) ^ 7 := h2
    _ ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := h3

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem hP_big_64 : (64 / 5 : ℚ) ^ 64 * 10000 ≤ (2 : ℚ) ^ 320 := by
  calc (64 / 5 : ℚ) ^ 64 * 10000
      ≤ (2 : ℚ) ^ 236 * (2 : ℚ) ^ 14 := mul_le_mul pow_K_64 (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 250 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 320 := q_pow2_le (by decide)

private theorem hP_fine_64 : (64 / 5 : ℚ) ^ 64 * 100000000 ≤ (2 : ℚ) ^ 320 := by
  calc (64 / 5 : ℚ) ^ 64 * 100000000
      ≤ (2 : ℚ) ^ 236 * (2 : ℚ) ^ 27 :=
        mul_le_mul pow_K_64 (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 263 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 320 := q_pow2_le (by decide)

private theorem hP_unred_64 : 7000 * (18 : ℚ) ^ 64 * ((2 ^ 39 : Nat) : ℚ) ≤ (2 : ℚ) ^ 320 := by
  push_cast
  calc 7000 * (18 : ℚ) ^ 64 * (2 : ℚ) ^ 39
      ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 268 * (2 : ℚ) ^ 39 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_18_64 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 320 := by rw [← pow_add, ← pow_add]

private def fpParams64_s1 : FPParams where
  delta_num := 883
  alpha := 500000 / 315999
  M_sq_0 := (2 : ℚ) ^ 70
  S1_nat := 2 ^ 39
  d_swap_num := 883001
  d_swap_den := 1000000
  e_half := 6
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_4W := by decide
  hLMU_le_W := by decide
  hP_lt_LMU := by decide
  hP_lt_W := by decide
  h2LB1_le_W := by decide
  hN_lt := by decide
  hW_lt := by decide
  hdelta_den_pos := by decide
  hdelta_le := by decide
  hdelta_lt63 := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hS1_le := by decide
  hM_S1 := by
    change (1 + (64 : ℚ)) * (2 : ℚ) ^ 70 ≤ ((2 ^ 39 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (64 : ℚ)) * (2 : ℚ) ^ 70
        ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 77 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 78 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 39) ^ 2 := by rw [← pow_mul]
  hP_big := hP_big_64
  hP_fine := hP_fine_64
  hP_unred := hP_unred_64
  halpha_def := by unfold FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_d1_6
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 1 - 1 = 63 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 39 < 63))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 1 + 1) - 1 = 191 by decide]
    have hnat : 64 * (2 ^ 39) ^ 2 < 2 ^ 191 := by
      calc 64 * (2 ^ 39) ^ 2 = 2 ^ 6 * (2 ^ 39) ^ 2 := by rw [show (64 : Nat) = 2 ^ 6 by decide]
        _ = 2 ^ 6 * 2 ^ (39 * 2) := by rw [← pow_mul]
        _ = 2 ^ (6 + 39 * 2) := by rw [← pow_add]
        _ < 2 ^ 191 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (9 - 5) - 1 = 255 by decide]
    have hnat : 64 * (2 ^ 39) ^ 2 < 2 ^ 255 := by
      calc 64 * (2 ^ 39) ^ 2 = 2 ^ 6 * (2 ^ 39) ^ 2 := by rw [show (64 : Nat) = 2 ^ 6 by decide]
        _ = 2 ^ 6 * 2 ^ (39 * 2) := by rw [← pow_mul]
        _ = 2 ^ (6 + 39 * 2) := by rw [← pow_add]
        _ < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 39 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 320 < (2 : ℚ) ^ 575
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 39) ^ 2 * (2 : ℚ) ^ 320
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 78 * (2 : ℚ) ^ 320 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 407 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (56 / 25 : ℚ) ^ 64 * ((2 ^ 39 : Nat) : ℚ) < (2 : ℚ) ^ 191
    push_cast
    calc 3 * (56 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 39
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 39 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 117 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 191 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (56 / 25 : ℚ) ^ 64 * ((2 ^ 39 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 191
    push_cast
    calc 6 * (56 / 25 : ℚ) ^ 64 * ((2 : ℚ) ^ 39) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 78 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 157 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 191 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (56 / 25 : ℚ) ^ 64 * ((2 ^ 39 : Nat) : ℚ) * (2 : ℚ) ^ 320 < (2 : ℚ) ^ 575
    push_cast
    calc 3 * (56 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 39 * (2 : ℚ) ^ 320
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 39 * (2 : ℚ) ^ 320 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 437 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (56 / 25 : ℚ) ^ 64 * ((2 ^ 39 : Nat) : ℚ) * (2 : ℚ) ^ 320 < (2 : ℚ) ^ 575
    push_cast
    calc 6 * (56 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 39 * (2 : ℚ) ^ 320
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 39 * (2 : ℚ) ^ 320 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 438 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 320 < (2 : ℚ) ^ 383
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 39 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 320 * (1000 : ℚ) < (2 : ℚ) ^ 575
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 39) ^ 2 * (2 : ℚ) ^ 320 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 78 * (2 : ℚ) ^ 320 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 417 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)

private def fpParams64_s2 : FPParams :=
  { fpParams64_s1 with
    delta_num := 989
    alpha := 500000 / 368999
    d_swap_num := 989001
    d_swap_den := 1000000
    e_half := 63
    hdelta_le := by decide
    hdelta_lt63 := by decide
    halpha_ge := by norm_num
    halpha_le := by norm_num
    halpha_def := by unfold FP_DELTA_DEN; norm_num
    hd_swap_den_pos := by decide
    hd_swap_lt := by decide
    hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
    he_half_pos := by decide
    hpow_half := pow_half_d2_63 }

-- =====================================================================
-- 2. Exact `getS` <-> `decodeSigned` bridge, ABI bounds, and layout
-- =====================================================================

private theorem bv64_toInt_eq_if (w : BitVec 64) :
    w.toInt = if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond w]
  have hiff : 2 * w.toNat < 2 ^ 64 ↔ w.toNat < 2 ^ 63 := by omega
  by_cases h : w.toNat < 2 ^ 63
  · simp only [h, hiff.mpr h, ite_true]
  · simp only [h, show ¬(2 * w.toNat < 2 ^ 64) from fun hc => h (hiff.mp hc), ite_false]

private theorem getS_eq_decodeSigned (s : State) :
    ∀ (L ptr : Nat), getS s ptr L = decodeSigned L (fun j => rdW s (ptr + 8 * j)) := by
  intro L
  induction L with
  | zero =>
    intro ptr
    simp [getS, getU, decodeSigned]
  | succ L ih =>
    intro ptr
    cases L with
    | zero =>
      simp only [getS, getU, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero,
        add_zero, pow_zero, mul_one, decodeSigned]
      exact (bv64_toInt_eq_if (rdW s ptr)).symm
    | succ m =>
      have hsp : getU s ptr (m + 2) = (rdW s ptr).toNat + 2 ^ 64 * getU s (ptr + 8) (m + 1) := by
        have h := getU_split s ptr 1 (m + 1)
        rw [show 1 + (m + 1) = m + 2 by omega] at h
        simpa [getU] using h
      have hlo_lt : (rdW s ptr).toNat < 2 ^ 64 := (rdW s ptr).isLt
      have hpow_hi : 2 ^ (64 * (m + 2) - 1) = 2 ^ 64 * 2 ^ (64 * (m + 1) - 1) := by
        rw [show 64 * (m + 2) - 1 = 64 + (64 * (m + 1) - 1) by omega, pow_add]
      have hpow_full : ((2 ^ (64 * (m + 2)) : Nat) : Int) =
          (2 : Int) ^ 64 * ((2 ^ (64 * (m + 1)) : Nat) : Int) := by
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [show 64 * (m + 2) = 64 + 64 * (m + 1) by omega, pow_add]
      have hiff : getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1) ↔
          getU s (ptr + 8) (m + 1) < 2 ^ (64 * (m + 1) - 1) := by
        rw [hsp, hpow_hi]; constructor <;> intro h <;> nlinarith
      have hstep : getS s ptr (m + 2) = (rdW s ptr).toNat + (2 : Int) ^ 64 * getS s (ptr + 8) (m + 1) := by
        by_cases h2 : getU s (ptr + 8) (m + 1) < 2 ^ (64 * (m + 1) - 1)
        · have h1 : getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1) := hiff.mpr h2
          simp only [getS, h1, h2, ite_true]
          rw [hsp]; push_cast; ring
        · have h1 : ¬(getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1)) := fun hc => h2 (hiff.mp hc)
          simp only [getS, h1, h2, ite_false]
          rw [hsp, hpow_full]; push_cast; ring
      have hfun : (fun j => rdW s (ptr + 8 + 8 * j)) = (fun j => rdW s (ptr + 8 * (j + 1))) :=
        funext fun j => by rw [show ptr + 8 + 8 * j = ptr + 8 * (j + 1) by ring]
      rw [hstep, decodeSigned, ih (ptr + 8), hfun]
      simp only [mul_zero, add_zero]

private theorem entryBits_le_32 {p : Nat} (hp : p ≤ 64) : riscvDimensionEntryBits p ≤ 32 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 16 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 64) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_32 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 64) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 1 := by
  have hb := entryBits_le_32 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 120 := by decide
  have hlog : (120 : Nat).log2 = 6 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 5652 := by
  simp [Riscv.Image.byteSize, Gen.image_code_len, Gen.codeLen, Gen.image_data_empty]

private theorem regionContains_of_bounds {base len addr : Nat}
    (h1 : base ≤ addr) (h2 : addr + 8 ≤ base + len) :
    regionContains (base, len) addr 8 = true := by
  unfold regionContains; simp only [decide_eq_true_eq]; exact ⟨h1, h2⟩

private theorem permits_input {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.input.1 ≤ addr) (h2 : addr + 8 ≤ regions.input.1 + regions.input.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_output {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.output.1 ≤ addr) (h2 : addr + 8 ≤ regions.output.1 + regions.output.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_scratch {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.scratch.1 ≤ addr) (h2 : addr + 8 ≤ regions.scratch.1 + regions.scratch.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp64 : p ≤ 64) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hinB := inputLimbs_bounds hp64
  have houtB := outputLimbs_bounds hp64
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 64 * 64 := Nat.mul_le_mul hk64 hk64
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (by omega))
  have hin_words : k * k * inL ≤ 64 * 64 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 64 * 1 := Nat.mul_le_mul hk64 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5652 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
      3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk64
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 64 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
        3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU) +
        (33 * 64 + 8 * (5652 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1))) ≤ spaceBound := by
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound; decide
    omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold spaceBound; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE spaceBound Riscv.dataBase MEMORY_BYTES
      rw [Gen.image_data_empty, hin_eq, hout_eq]
      simp only [List.length_nil, Nat.sub_zero]; omega
  have hsb_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hsb_lt : regions.scratch.1 + 8 * scrWords < 2 ^ 64 := by
    rw [hsb_eq]
    dsimp only [scrWords] at hscr_le ⊢
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hscr_le ⊢
    unfold DIMENSION_INPUT_BASE; omega
  have hin_ok : BufOk regions (DIMENSION_INPUT_BASE + 8) (k * k * inL) false := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_input
      (by simp [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega)
      (by simp [regions, dimensionRegions, hin_eq]; omega) false
  have hout_ok : BufOk regions regions.output.1 (k * outL) true := by
    refine ⟨by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_output
      (by simp [regions, dimensionRegions])
      (by simp [regions, dimensionRegions, hout_eq]; omega) true
  have hsb_ok : BufOk regions regions.scratch.1 scrWords true := by
    refine ⟨by rw [hsb_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; exact hsb_lt.le, fun t ht => ?_⟩
    exact permits_scratch
      (by simp [regions, dimensionRegions])
      (by simp [regions, dimensionRegions]; omega) true
  refine ⟨hvalid, ⟨{
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := regions.scratch.1
    hk1 := hk1
    hkN := hk64
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := hsb_lt
    hin_sb := by rw [hsb_eq]; omega
    hout_sb := by rw [hout_base_eq, hsb_eq]
    hin_out := by rw [hout_base_eq]; omega }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 3. Pure lattice math bridges (Stage 1 Hadamard, Stage 2 Progressive, Hermite)
-- =====================================================================

private theorem finset_prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

private theorem det_sq_eq_of_sameRowLat {k : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlat : SameRowLat B1 B2) (hdet2 : (Matrix.of B2).det ≠ 0) :
    (Matrix.of B1).det ^ 2 = (Matrix.of B2).det ^ 2 := by
  have h1 : ∀ i : Fin k, ∃ c : Fin k → Int, ∀ j : Fin k, B1 i j = ∑ t : Fin k, c t * B2 t j := hlat.2
  have h2 : ∀ i : Fin k, ∃ c : Fin k → Int, ∀ j : Fin k, B2 i j = ∑ t : Fin k, c t * B1 t j := hlat.1
  choose U hU using h1
  choose V hV using h2
  have hMU : Matrix.of B1 = Matrix.of U * Matrix.of B2 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hU i j
  have hMV : Matrix.of B2 = Matrix.of V * Matrix.of B1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hV i j
  have hdU : (Matrix.of B1).det = (Matrix.of U).det * (Matrix.of B2).det := by rw [hMU, Matrix.det_mul]
  have hdV : (Matrix.of B2).det = (Matrix.of V).det * (Matrix.of B1).det := by rw [hMV, Matrix.det_mul]
  have hmul : (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det = 1 * (Matrix.of B2).det := by
    calc (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det
        = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of B2).det) := mul_assoc _ _ _
      _ = (Matrix.of V).det * (Matrix.of B1).det := by rw [← hdU]
      _ = (Matrix.of B2).det := hdV.symm
      _ = 1 * (Matrix.of B2).det := (one_mul _).symm
  have huv : (Matrix.of V).det * (Matrix.of U).det = 1 := mul_right_cancel₀ hdet2 hmul
  have hu_sq : (Matrix.of U).det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [hdU, mul_pow, hu_sq, one_mul]

private theorem hadamard_stage1_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70) (hk2 : 2 ≤ k) :
    (883001 : ℚ) ^ (390 * (k * (k - 1) / 2)) * (lllPhi (gramMat B0) : ℚ) <
      (1000000 : ℚ) ^ (390 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 70) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 70 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (70 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 70) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  set E := k * (k - 1) / 2
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hpow_lt : ((2 : ℚ) ^ 70 * (883001 : ℚ) ^ 390) ^ E < ((1000000 : ℚ) ^ 390) ^ E :=
    pow_lt_pow_left₀ pow_70_d1_390 (by positivity) (by omega)
  have hL : (883001 : ℚ) ^ (390 * E) * (2 : ℚ) ^ (70 * E) = ((2 : ℚ) ^ 70 * (883001 : ℚ) ^ 390) ^ E := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hR : (1000000 : ℚ) ^ (390 * E) = ((1000000 : ℚ) ^ 390) ^ E := by rw [← pow_mul]
  have hmul : (883001 : ℚ) ^ (390 * E) * (lllPhi (gramMat B0) : ℚ) ≤
      (883001 : ℚ) ^ (390 * E) * (2 : ℚ) ^ (70 * E) :=
    mul_le_mul_of_nonneg_left hphi_le (by positivity)
  rw [hL] at hmul
  rw [hR]
  exact lt_of_le_of_lt hmul hpow_lt

private def maxSwaps2Of (k : Nat) : Nat :=
  63 * 69 * ((k * (k * k - 1) / 6 + 103) / 104)

/-- Layer-cake stage-1 cycle budget. -/
private def cycSwaps1 : Nat := 223 * 2804

private theorem lllPhi_le_pow70 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hk1 : 1 ≤ k) :
    (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (70 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 70) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 70 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  unfold lllPhi; push_cast
  have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
      ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 70) ^ m :=
    finset_prod_le_prod_q (Finset.Ico 1 k) _ _
      (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
      (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
  have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
    have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
    rw [← h0, ← Nat.Ico_zero_eq_range]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
  rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
  exact h1

private theorem layer_cycle_cert {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    ((883001 : ℚ) / 1000000) ^ cycSwaps1 * ((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) *
      (lllPhi (gramMat B0) : ℚ) < 1 := by
  have hphi := lllPhi_le_pow70 B0 hdet0 hrows0 hk1
  set Q : Nat := (k * (k * k - 1) / 6 + 103) / 104
  have hmEq : maxSwaps2Of k = 63 * (69 * Q) := by
    unfold maxSwaps2Of; dsimp only [Q]; ring
  have hEm : 70 * (k * (k - 1) / 2) ≤ 112160 + 69 * Q := by
    dsimp only [Q]
    interval_cases k <;> decide
  have hphi_bound : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (112160 + 69 * Q) := by
    refine hphi.trans ?_
    refine pow_le_pow_right₀ (by norm_num) ?_
    exact hEm
  have hb1 : ((883001 : ℚ) / 1000000) ^ 223 < 1 / (2 : ℚ) ^ 40 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 40 * (883001 : ℚ) ^ 223 < (1000000 : ℚ) ^ 223 := pow_d1_223_40
    nlinarith [hpow]
  have hd1_lt : ((883001 : ℚ) / 1000000) ^ cycSwaps1 < 1 / (2 : ℚ) ^ 112160 := by
    have hpow := pow_lt_pow_left₀ hb1 (by positivity) (by decide : (2804 : Nat) ≠ 0)
    have hL : (((883001 : ℚ) / 1000000) ^ 223) ^ 2804 = ((883001 : ℚ) / 1000000) ^ cycSwaps1 := by
      unfold cycSwaps1; exact (pow_mul ((883001 : ℚ) / 1000000) 223 2804).symm
    have hR : ((1 : ℚ) / (2 : ℚ) ^ 40) ^ 2804 = 1 / (2 : ℚ) ^ 112160 := by
      rw [div_pow, one_pow, ← pow_mul]
    rwa [hL, hR] at hpow
  have hd2_5 : ((989001 : ℚ) / 1000000) ^ 63 < 1 / 2 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h5 : (2 : ℚ) * (989001 : ℚ) ^ 63 < (1000000 : ℚ) ^ 63 := by norm_num
    nlinarith [h5]
  have hd2_le : ((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) ≤ 1 / (2 : ℚ) ^ (69 * Q) := by
    rw [hmEq]
    have hpow : ((989001 : ℚ) / 1000000) ^ (63 * (69 * Q)) =
        (((989001 : ℚ) / 1000000) ^ 63) ^ (69 * Q) := by
      rw [← pow_mul]
    rw [hpow]
    have hbase := pow_le_pow_left₀ (by positivity) (le_of_lt hd2_5) (69 * Q)
    have hhalf : ((1 : ℚ) / 2) ^ (69 * Q) = 1 / (2 : ℚ) ^ (69 * Q) := by
      rw [div_pow, one_pow]
    rwa [hhalf] at hbase
  have ha1_pos : (0 : ℚ) < (883001 : ℚ) / 1000000 := by norm_num
  have ha2_pos : (0 : ℚ) < (989001 : ℚ) / 1000000 := by norm_num
  have hd2m_pos : (0 : ℚ) < ((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) := pow_pos ha2_pos _
  have hphi_pos : (0 : ℚ) < (lllPhi (gramMat B0) : ℚ) := by exact_mod_cast lllPhi_pos B0 hdet0
  have step1 : ((883001 : ℚ) / 1000000) ^ cycSwaps1 *
        (((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) * (lllPhi (gramMat B0) : ℚ)) <
      (1 / (2 : ℚ) ^ 112160) *
        (((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) * (lllPhi (gramMat B0) : ℚ)) :=
    mul_lt_mul_of_pos_right hd1_lt (mul_pos hd2m_pos hphi_pos)
  have step2 : (1 / (2 : ℚ) ^ 112160) *
        (((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) * (lllPhi (gramMat B0) : ℚ)) ≤
      (1 / (2 : ℚ) ^ 112160) * ((1 / (2 : ℚ) ^ (69 * Q)) * (2 : ℚ) ^ (112160 + 69 * Q)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hd2_le hphi_bound (le_of_lt hphi_pos) (by positivity)
  have step3 : (1 / (2 : ℚ) ^ 112160) * ((1 / (2 : ℚ) ^ (69 * Q)) * (2 : ℚ) ^ (112160 + 69 * Q)) = 1 := by
    have hnz1 : (2 : ℚ) ^ 112160 ≠ 0 := by positivity
    have hnz2 : (2 : ℚ) ^ (69 * Q) ≠ 0 := by positivity
    rw [pow_add]
    field_simp [hnz1, hnz2]
  calc ((883001 : ℚ) / 1000000) ^ cycSwaps1 * ((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) *
        (lllPhi (gramMat B0) : ℚ)
      = ((883001 : ℚ) / 1000000) ^ cycSwaps1 *
          (((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) * (lllPhi (gramMat B0) : ℚ)) := by ring
    _ < (1 / (2 : ℚ) ^ 112160) *
          (((989001 : ℚ) / 1000000) ^ (maxSwaps2Of k) * (lllPhi (gramMat B0) : ℚ)) := step1
    _ ≤ (1 / (2 : ℚ) ^ 112160) * ((1 / (2 : ℚ) ^ (69 * Q)) * (2 : ℚ) ^ (112160 + 69 * Q)) := step2
    _ = 1 := step3

private theorem stage2_progressive_bound {k : Nat} (B0 : Fin k → Fin k → Int) (hk2 : 2 ≤ k) :
    ∀ B1 : Fin k → Fin k → Int,
      SameRowLat B1 B0 → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ fpParams64_s1.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ phiMin : ℚ, 0 < phiMin ∧
        (∀ B' : Fin k → Fin k → Int, SameRowLat B' B1 → (Matrix.of B').det ≠ 0 →
          phiMin ≤ (lllPhi (gramMat B') : ℚ)) ∧
        (fpParams64_s2.d_swap_num : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) <
          (fpParams64_s2.d_swap_den : ℚ) ^ maxSwaps2Of k * phiMin := by
  intro B1 _ hdet1 hlov1
  set M := k * (k * k - 1) / 6
  set Q := (M + 103) / 104
  have hM_pos : 1 ≤ M := by
    have hkk : 6 ≤ k * (k * k - 1) := by
      have h1 : 4 ≤ k * k := Nat.mul_le_mul hk2 hk2
      have h2 : 3 ≤ k * k - 1 := by omega
      exact (show 6 = 2 * 3 by decide) ▸ Nat.mul_le_mul hk2 h2
    dsimp only [M]; omega
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hM_le : M ≤ 104 * Q := by dsimp only [Q]; omega
  have hphi1_pos : (0 : ℚ) < (lllPhi (gramMat B1) : ℚ) := by exact_mod_cast lllPhi_pos B1 hdet1
  have ha_pos : (0 : ℚ) < (500000 / 315999 : ℚ) ^ M := by positivity
  let phiMin : ℚ := (lllPhi (gramMat B1) : ℚ) / (500000 / 315999 : ℚ) ^ M
  refine ⟨phiMin, div_pos hphi1_pos ha_pos, ?_, ?_⟩
  · intro B' hlat' hdet'
    have hrat := lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz B1 B' hdet1 hdet' hlat'
      (by norm_num : (1 : ℚ) ≤ 500000 / 315999) (by simpa [fpParams64_s1] using hlov1)
    dsimp only [phiMin]
    rw [div_le_iff₀ ha_pos]
    simpa [M, mul_comm] using hrat
  · have hpow_le : (500000 / 315999 : ℚ) ^ M ≤ (2 : ℚ) ^ (69 * Q) := by
      calc (500000 / 315999 : ℚ) ^ M ≤ (500000 / 315999 : ℚ) ^ (104 * Q) := pow_le_pow_right₀ (by norm_num) hM_le
        _ = ((500000 / 315999 : ℚ) ^ 104) ^ Q := by rw [pow_mul]
        _ ≤ ((2 : ℚ) ^ 69) ^ Q := pow_le_pow_left₀ (by positivity) pow_alpha1_104 Q
        _ = (2 : ℚ) ^ (69 * Q) := by rw [← pow_mul]
    have hstep : (2 : ℚ) * (989001 : ℚ) ^ 63 < (1000000 : ℚ) ^ 63 := by norm_num
    have hpow_lt : ((2 : ℚ) * (989001 : ℚ) ^ 63) ^ (69 * Q) < ((1000000 : ℚ) ^ 63) ^ (69 * Q) :=
      pow_lt_pow_left₀ hstep (by positivity) (by omega)
    have hL : (989001 : ℚ) ^ (63 * (69 * Q)) * (2 : ℚ) ^ (69 * Q) = ((2 : ℚ) * (989001 : ℚ) ^ 63) ^ (69 * Q) := by
      rw [mul_pow, ← pow_mul, mul_comm]
    have hR : (1000000 : ℚ) ^ (63 * (69 * Q)) = ((1000000 : ℚ) ^ 63) ^ (69 * Q) := by rw [← pow_mul]
    have hms_eq : maxSwaps2Of k = 63 * (69 * Q) := by unfold maxSwaps2Of; dsimp only [Q, M]; ring
    have hmain : (989001 : ℚ) ^ maxSwaps2Of k * (500000 / 315999 : ℚ) ^ M < (1000000 : ℚ) ^ maxSwaps2Of k := by
      rw [hms_eq, hR]
      have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℚ) ≤ (989001 : ℚ) ^ (63 * (69 * Q)))
      rw [hL] at hmul
      exact lt_of_le_of_lt hmul hpow_lt
    have hfin := mul_lt_mul_of_pos_right hmain (div_pos hphi1_pos ha_pos)
    have heqL : (989001 : ℚ) ^ maxSwaps2Of k * (500000 / 315999 : ℚ) ^ M * ((lllPhi (gramMat B1) : ℚ) / (500000 / 315999 : ℚ) ^ M) =
        (989001 : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) := by
      field_simp [ha_pos.ne']
    rw [heqL] at hfin
    rw [show fpParams64_s2.d_swap_num = 989001 from rfl,
        show fpParams64_s2.d_swap_den = 1000000 from rfl]
    rw [show phiMin = (lllPhi (gramMat B1) : ℚ) / (500000 / 315999 : ℚ) ^ M from rfl]
    exact hfin

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s2.alpha * gsSqQ Bf (a + 1) (by omega)) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (Bf ⟨0, by omega⟩) := by
  let v : Vector k := Bf ⟨0, by omega⟩
  have hgs0 : gsSqQ Bf 0 (by omega) = (squaredNorm v : ℚ) := by
    rw [← gsR_self Bf hdetf (by omega), gsR_eq_cholesky Bf (by omega) (by omega)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    unfold gramMat squaredNorm v
    simp only [Matrix.of_apply, sq]
  have hsq_nn : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun r _ => sq_nonneg (v r))
  have hdet_sq : ((Matrix.of Bf).det : ℝ) ^ 2 = (|basis.det| : ℝ) ^ 2 := by
    have htr : (Matrix.of (fun r c => basis c r)).det = basis.det := by
      have : Matrix.of (fun r c => basis c r) = basis.transpose := by ext r c; rfl
      rw [this, Matrix.det_transpose]
    have h1 := det_sq_eq_of_sameRowLat hlat (by rw [htr]; exact hdet)
    rw [htr] at h1
    have h2 : ((Matrix.of Bf).det : ℝ) ^ 2 = (basis.det : ℝ) ^ 2 := by exact_mod_cast h1
    rw [h2, sq_abs]
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams64_s2.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams64_s2.alpha : ℝ) ^ (k - 1) ≤ (fpParams64_s2.alpha : ℝ) ^ 63 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams64_s2.halpha_ge) (by omega)
    have h2 : (fpParams64_s2.alpha : ℝ) ^ 63 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have hq := pow_alpha_63
      have hR := Rat.cast_le (K := ℝ).mpr hq
      simpa [fpParams64_s2] using hR
    have halpha_nn : (0 : ℝ) ≤ (fpParams64_s2.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams64_s2.alpha : ℝ) := by exact_mod_cast fpParams64_s2.halpha_ge
      linarith
    exact pow_le_pow_left₀ (pow_nonneg halpha_nn _) (h1.trans h2) k
  have hpow4k : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) := by
    have hL : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) = ((squaredNorm v : ℝ) ^ k) ^ 2 := by
      rw [show 4 * k = 2 * (k * 2) by ring, pow_mul, Real.sq_sqrt hsq_nn, pow_mul]
    have hR : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
        (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow]
      have hdet_rpow : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) = ((|basis.det| : ℝ) ^ 2) ^ 2 := by
        rw [mul_comm 4 k, pow_mul, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        ring
      rw [hdet_rpow, pow_mul]
    rw [hL, hR]
    calc ((squaredNorm v : ℝ) ^ k) ^ 2
        ≤ (((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp64 : p ≤ 64) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * cycSwaps1 + k) (2 * maxSwaps2Of k + k) + 1 ≤ cycleBound := by
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hin1 : inputLimbs p ≤ 1 := (inputLimbs_bounds hp64).2
  have hout1 : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hp64).2
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (by omega))
  have hcub : k * (k * k - 1) / 6 ≤ 64 * (64 * 64 - 1) / 6 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (Nat.sub_le_sub_right (Nat.mul_le_mul hk64 hk64) 1))
  have hms2 : maxSwaps2Of k ≤ maxSwaps2Of 64 := by
    unfold maxSwaps2Of
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  have hIters1 : 2 * cycSwaps1 + k ≤ 2 * cycSwaps1 + 64 := by omega
  have hIters2 : 2 * maxSwaps2Of k + k ≤ 2 * maxSwaps2Of 64 + 64 := by omega
  have hgram : cyFPGram k ≤ cyFPGram 64 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _) _
  have hchol : cyFPChol k ≤ cyFPChol 64 := by
    unfold cyFPChol cyFPCholAt
    have hf : cyFPCholOuterFixed k ≤ cyFPCholOuterFixed 64 := by
      unfold cyFPCholOuterFixed
      omega
    have h1 : k * cyFPCholOuterFixed k ≤ 64 * cyFPCholOuterFixed 64 :=
      Nat.mul_le_mul hk64 hf
    have h2 : cyFCTri k * cyFPCholInner ≤ cyFCTri 64 * cyFPCholInner :=
      Nat.mul_le_mul_right _ (cyFCTri_mono hk64)
    omega
  have hchol0 : cyFPCholAt k (k - 1) ≤ cyFPCholAt 64 (64 - 1) := by
    unfold cyFPCholAt
    have hf : cyFPCholOuterFixed k ≤ cyFPCholOuterFixed 64 := by
      unfold cyFPCholOuterFixed
      omega
    have h1 : (k - 1) * cyFPCholOuterFixed k ≤ 63 * cyFPCholOuterFixed 64 :=
      Nat.mul_le_mul (by omega) hf
    have h2 : cyFCTri (k - 1) * cyFPCholInner ≤ cyFCTri (64 - 1) * cyFPCholInner :=
      Nat.mul_le_mul_right _ (cyFCTri_mono (by omega))
    omega
  have hsr : cyFPSR k ≤ cyFPSR 64 := by
    unfold cyFPSR
    have hup : cyFPUpdb k ≤ cyFPUpdb 64 := by
      unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have hstep : cyFPSRStep k ≤ cyFPSRStep 64 := by
      unfold cyFPSRStep
      omega
    have h1 : k * cyFPSRStep k ≤ 64 * cyFPSRStep 64 := Nat.mul_le_mul hk64 hstep
    have h2 : cyFCTri k * cyFPUpdmStep ≤ cyFCTri 64 * cyFPUpdmStep :=
      Nat.mul_le_mul_right _ (cyFCTri_mono hk64)
    omega
  have hiter : cyIter k ≤ cyIter 64 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 64 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 64 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have h3 : cyLov k ≤ cyLov 64 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 64 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk64; omega
    have h5 : cyPass k ≤ cyPass 64 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk64; omega
    unfold cyIter; omega
  have hmain_mono : cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * cycSwaps1 + k) (2 * maxSwaps2Of k + k) ≤
      cyMain 64 1 1 (2 * cycSwaps1 + 64) (2 * maxSwaps2Of 64 + 64) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 1 FP_L_B := max_le_max_right _ hin1
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 1 := max_le_max_left _ hout1
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 64 * (30 + (7 + 9 * max 1 FP_L_B)) :=
      Nat.mul_le_mul hk64 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        64 * (15 + 64 * (30 + (7 + 9 * max 1 FP_L_B))) := Nat.mul_le_mul hk64 (by omega)
    have h5a : (2 * cycSwaps1 + k) * cyIter k ≤
        (2 * cycSwaps1 + 64) * cyIter 64 := Nat.mul_le_mul hIters1 hiter
    have h5b : (2 * maxSwaps2Of k + k) * cyIter k ≤
        (2 * maxSwaps2Of 64 + 64) * cyIter 64 := Nat.mul_le_mul hIters2 hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        64 * (20 + (7 + 9 * max FP_L_B 1)) := Nat.mul_le_mul hk64 (by omega)
    omega
  have h64_le : cyMain 64 1 1 (2 * cycSwaps1 + 64) (2 * maxSwaps2Of 64 + 64) + 1 ≤ cycleBound := by
    unfold cyMain cyFPLLL cyIter cyLov cySwap cyPass cyFPSR cyFPSRStep cyFPUpdb
      cyFPUpdmStep cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholAt cyFPCholOuterFixed cyFPCholInner cyFPGram cyFPGramStep maxSwaps2Of
      cycSwaps1 cyFCTri
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W cycleBound
    decide
  omega

-- =====================================================================
-- 4. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk64 : k ≤ 64 := hkp.trans hpn
  obtain ⟨hvalid, lay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkFPLayout hk hkp hpn
  refine ⟨hvalid, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  let B0 : Fin k → Fin k → Int := fun r c => basis c r
  have hdet0 : (Matrix.of B0).det ≠ 0 := by
    have : Matrix.of B0 = basis.transpose := by ext r c; rfl
    rw [this, Matrix.det_transpose]; exact hdet
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams64_s1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_32 hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 32) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 32 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 32 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 6 := by
      have : k ≤ 2 ^ 6 := hk64
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 32) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 64 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 70 := by rw [← pow_add]
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (lay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro r u hr hu
    rw [getS_eq_decodeSigned]
    have hdec_congr : ∀ (L : Nat) (f g : Nat → BitVec 64), (∀ j < L, f j = g j) →
        decodeSigned L f = decodeSigned L g := by
      intro L
      induction L with
      | zero => intro _ _ _; rfl
      | succ L ih =>
        cases L with
        | zero => intro f g h; simp [decodeSigned, h 0 (by omega)]
        | succ m =>
          intro f g h
          simp only [decodeSigned, h 0 (by omega)]
          rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]
    rw [hdec_congr (inputLimbs p) _ (signedLimb (basis ⟨u, hu⟩ ⟨r, hr⟩)) (fun j hj => by
      have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Gen.image basis spaceBound
        gammaNumerator gammaDenominator ⟨u, hu⟩ ⟨r, hr⟩ j hj
      unfold rdW
      rw [hinBase_eq, show DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * j =
        DIMENSION_INPUT_BASE + 8 * ((k * u + r) * inputLimbs p + j + 1) by ring]
      exact hlimb)]
    have hin_pos : 0 < inputLimbs p := (inputLimbs_bounds hpn).1
    have hroom : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
      have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l (riscvDimensionEntryBits p + SIGN_BIT_COUNT)
      simpa [inputLimbs, WORD_BITS, SIGN_BIT_COUNT] using h
    have hmag : |basis ⟨u, hu⟩ ⟨r, hr⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
      rw [← Int.natCast_natAbs]
      have h1 : (basis ⟨u, hu⟩ ⟨r, hr⟩).natAbs < 2 ^ (64 * inputLimbs p - 1) :=
        (hfit ⟨u, hu⟩ ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast h1
    exact decodeSigned_signedLimb hin_pos _ (abs_lt.mp hmag).1.le (abs_lt.mp hmag).2
  have hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hk64 basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams64_s1 fpParams64_s2 B0 (s0 := s0)
      (maxSwaps1 := 390 * (k * (k - 1) / 2)) (maxSwaps2 := maxSwaps2Of k)
      (cycSwaps1 := cycSwaps1)
      rfl rfl rfl rfl
      hdet0 hrows0 (hadamard_stage1_bound B0 hdet0 hrows0)
      (by show (0 : Nat) < 883001; decide)
      (by show (0 : Nat) < 989001; decide)
      (by show ((883001 : ℚ) / 1000000) ≤ ((989001 : ℚ) / 1000000); norm_num)
      (layer_cycle_cert B0 hdet0 (fun r hr => show rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70 from hrows0 r hr) hk hk64)
      (stage2_progressive_bound B0) hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hcy := cyMain_le_cycleBound hk hkp hpn
  have hhalt := rMain.halt_success (W := cycleBound) hcy hcy hfetch hx5 hx10
  refine ⟨hhalt.1, ?_, hhalt.2.2⟩
  change HermiteShortVector gammaNumerator gammaDenominator basis
    (riscvDimensionOutput p k gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
  rw [hhalt.2.1]
  have hout_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf = Bf ⟨0, by omega⟩ := by
    funext c
    unfold riscvDimensionOutput
    dsimp only
    have h1 := hout_f c.val c.isLt
    rw [getS_eq_decodeSigned] at h1
    rw [← h1, houtBase_eq]
    congr 1
    funext j
    unfold rdW
    simp only [dimensionRegions]
    congr 2; ring
  rw [hout_eq]
  refine ⟨?_, ?_, hermite_bound_from_lll hk hk64 basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
