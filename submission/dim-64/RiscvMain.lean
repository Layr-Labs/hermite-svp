import OutputCapacity
import RiscvArtifact
import Submission.GenAS18Bkz

/-!
# Certified RV64IM Randomized AS18 Single-Exponential BKZ-44 Solver (`dim-64`, `n ≤ 64`)

Implements and formally certifies a randomized RV64IM lattice reduction solver combining:
- Word-aligned (`P = 384 = 6 × 64` bits) fixed-point Cholesky LLL (`delta = 990/1000`,
  certified Lovász ratio `alpha = 339/250 = 1.356`).
- Deterministic fixed-point enumeration for tail blocks `m < 27`.
- Randomized **Aggarwal–Stephens-Davidowitz (SOSA 2018, "Just Take the Average!")**
  single-exponential (`2^{O(β)}`) discrete Gaussian SVP oracle (`RAND64` via `x5 = 2; ECALL`,
  Klein sampler + 28-level pairwise averaging ladder + 4 independent ladders) for projected
  blocks `27 ≤ m ≤ 44`, achieving `γ_64 ≤ 103 / 20 = 5.15` across all `1 ≤ k ≤ p ≤ 64`
  with all-paths resource confinement and `≥ 99/100` success probability.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP OracleComp

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 3756716248531894428167409486762216210843006531320624

def spaceBound : Nat := 1418633882623792672

def gammaNumerator : Nat := 103

def gammaDenominator : Nat := 20

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams64`)
-- =====================================================================

private theorem pow_48_25_64 : (48 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 61 := by
  have h1 : (48 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 61 := by norm_num
  exact h1

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 216 := by
  have h1 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 54 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  calc (10 : ℚ) ^ 64 = ((10 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 54) ^ 4 := h2
    _ = (2 : ℚ) ^ 216 := by rw [← pow_mul]

private theorem pow_half_991_77 : 2 * 991 ^ 77 < 1000 ^ 77 := by
  have h1 : (991 / 1000 : ℚ) ^ 11 ≤ 90534 / 100000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 7
  have h3 : (2 : ℚ) * (90534 / 100000 : ℚ) ^ 7 < 1 := by norm_num
  have h4 : (2 : ℚ) * (991 / 1000 : ℚ) ^ 77 < 1 := by
    have heq : (991 / 1000 : ℚ) ^ 77 = ((991 / 1000 : ℚ) ^ 11) ^ 7 := by rw [← pow_mul]
    linarith
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (1000 : ℚ) ^ 77 := by positivity
  have h5 : (2 : ℚ) * (991 : ℚ) ^ 77 < (1000 : ℚ) ^ 77 := by
    rwa [mul_div_assoc', div_lt_one hden] at h4
  exact_mod_cast h5

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private def fpParams64 : FPParams where
  alpha := 339 / 250
  M_sq_0 := (2 : ℚ) ^ 192
  S1_nat := 2 ^ 100
  d_swap_num := 991
  d_swap_den := 1000
  e_half := 77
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
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (64 : ℚ)) * (2 : ℚ) ^ 192 ≤ ((2 ^ 100 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (64 : ℚ)) * (2 : ℚ) ^ 192
        ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 192 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 199 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 200 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 100) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 64 * 10000 ≤ (2 : ℚ) ^ 384
    calc (8 : ℚ) ^ 64 * 10000
        = ((2 : ℚ) ^ 3) ^ 64 * 10000 := by norm_num
      _ = (2 : ℚ) ^ 192 * 10000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 206 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 64 * ((2 ^ 100 : Nat) : ℚ) ≤ (2 : ℚ) ^ 384
    push_cast
    calc 7000 * (10 : ℚ) ^ 64 * (2 : ℚ) ^ 100
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 216 * (2 : ℚ) ^ 100 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 329 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_991_77
  hS1_fit_B := by
    change ((2 ^ 100 : Nat) : Int) < ((2 ^ 127 : Nat) : Int)
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 100 < 127))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 2 + 1) - 1 = 319 by decide]
    have hnat : 64 * (2 ^ 100) ^ 2 < 2 ^ 319 := by
      calc 64 * (2 ^ 100) ^ 2 ≤ 2 ^ 6 * (2 ^ 100) ^ 2 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 6 * 2 ^ (100 * 2) := by rw [← pow_mul]
        _ = 2 ^ (6 + 100 * 2) := by rw [← pow_add]
        _ < 2 ^ 319 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hint : ((64 * (2 ^ 100) ^ 2 : Nat) : Int) < ((2 ^ 319 : Nat) : Int) := Int.ofNat_lt.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hint
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (14 - 6) - 1 = 511 by decide]
    have hnat : 64 * (2 ^ 100) ^ 2 < 2 ^ 511 := by
      calc 64 * (2 ^ 100) ^ 2 ≤ 2 ^ 6 * (2 ^ 100) ^ 2 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 6 * 2 ^ (100 * 2) := by rw [← pow_mul]
        _ = 2 ^ (6 + 100 * 2) := by rw [← pow_add]
        _ < 2 ^ 511 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hint : ((64 * (2 ^ 100) ^ 2 : Nat) : Int) < ((2 ^ 511 : Nat) : Int) := Int.ofNat_lt.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hint
  hChol_R_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 100 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 100) ^ 2 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 593 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 100 : Nat) : ℚ) < (2 : ℚ) ^ 319
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 100
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 100 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 163 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 100 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 319
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 64 * ((2 : ℚ) ^ 100) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 200 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 264 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 100 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 547 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 100 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 548 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 447
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 100 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 * (1000 : ℚ) < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 100) ^ 2 * (2 : ℚ) ^ 384 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 603 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Exact `getS` <-> `decodeSigned` bridge, ABI bounds, and AS18 layout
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

private theorem entryBits_le_track {p : Nat} (hp : p ≤ 64) : riscvDimensionEntryBits p ≤ 32 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 16 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 64) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_track hp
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
  have hb := entryBits_le_track hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 6 := by decide
  have hlog : (6 : Nat).log2 = 2 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 11044 := by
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

private theorem mkAS18Layout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpMax : p ≤ 64) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ al : AS18Layout regions k inL outL,
      al.bl.lay.inBase = DIMENSION_INPUT_BASE ∧
      al.bl.lay.outBase = regions.output.1 ∧
      al.bl.lay.sb = regions.scratch.1 ∧
      (regions.input.1 + regions.input.2 ≤ al.as18TableBase ∨ al.as18End ≤ regions.input.1) ∧
      (regions.output.1 + regions.output.2 ≤ al.as18TableBase ∨ al.as18End ≤ regions.output.1) ∧
      (regions.scratch.1 = al.bl.lay.sb ∧ al.bl.lay.sbEnd ≤ regions.scratch.1 + regions.scratch.2) := by
  intro regions inL outL
  have hkMax : k ≤ 64 := hkp.trans hpMax
  have hinB := inputLimbs_bounds hpMax
  have houtB := outputLimbs_bounds hpMax
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 64 * 64 := Nat.mul_le_mul hkMax hkMax
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkMax (by omega))
  have hin_words : k * k * inL ≤ 64 * 64 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 64 * 1 := Nat.mul_le_mul hkMax houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (11044 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
      3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkMax
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 64 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * (scrWords + BKZ_EXTRA_WORDS + AS18_EXTRA_WORDS) ≤
      (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
        3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU + BKZ_EXTRA_WORDS + AS18_EXTRA_WORDS) +
        (33 * 64 + 8 * (11044 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1))) ≤ spaceBound := by
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU BKZ_EXTRA_WORDS AS18_EXTRA_WORDS AS18_HDR_WORDS
        AS18_TABLE_WORDS AS18_T AS18_SLOT_WORDS AS18_BETA spaceBound; norm_num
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
  have htot_lt : regions.scratch.1 + 8 * (scrWords + BKZ_EXTRA_WORDS + AS18_EXTRA_WORDS) < 2 ^ 64 := by
    rw [hsb_eq]
    dsimp only [scrWords] at hscr_le ⊢
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hscr_le ⊢
    unfold BKZ_EXTRA_WORDS AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_TABLE_WORDS AS18_T AS18_SLOT_WORDS AS18_BETA
      DIMENSION_INPUT_BASE; omega
  have hsb_lt : regions.scratch.1 + 8 * scrWords < 2 ^ 64 := by omega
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
  let lay : FPLayout regions k inL outL := {
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := regions.scratch.1
    hk1 := hk1
    hkN := hkMax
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
    hin_out := by rw [hout_base_eq]; omega }
  have hsbEnd : lay.sbEnd = regions.scratch.1 + 8 * scrWords := lay.sbEnd_eq
  have hbkz_lt : lay.sbEnd + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := by
    rw [hsbEnd]; omega
  have hbkz_ok : BufOk regions lay.sbEnd BKZ_EXTRA_WORDS true := by
    rw [hsbEnd]
    refine ⟨by rw [hsb_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_scratch
      (by omega)
      (by simp [regions, dimensionRegions]; omega) true
  let bl : BkzLayout regions k inL outL := ⟨lay, hbkz_ok, hbkz_lt⟩
  have hbkzEnd : bl.bkzEnd = regions.scratch.1 + 8 * (scrWords + BKZ_EXTRA_WORDS) := by
    unfold BkzLayout.bkzEnd BkzLayout.bkzBase; dsimp only [bl]; rw [hsbEnd]; ring
  have has18_lt : bl.bkzEnd + 8 * AS18_EXTRA_WORDS < 2 ^ 64 := by
    rw [hbkzEnd]; omega
  have has18_ok : BufOk regions bl.bkzEnd AS18_EXTRA_WORDS true := by
    rw [hbkzEnd]
    refine ⟨by rw [hsb_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_scratch
      (by omega)
      (by simp [regions, dimensionRegions]; omega) true
  let al : AS18Layout regions k inL outL := ⟨bl, has18_ok, has18_lt⟩
  refine ⟨hvalid, ⟨al, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩⟩
  · left
    have h1 : regions.input.1 + regions.input.2 = regions.output.1 := by
      simp [regions, dimensionRegions, riscvDimensionOutputBase]
    have h2 : regions.output.1 ≤ regions.scratch.1 := by rw [hout_base_eq, hsb_eq]; omega
    have h3 : regions.scratch.1 ≤ al.as18TableBase := by
      unfold AS18Layout.as18TableBase AS18Layout.as18Base; dsimp only [al]; rw [hbkzEnd]; omega
    omega
  · left
    have h1 : regions.output.1 + regions.output.2 = regions.scratch.1 := by
      simp [regions, dimensionRegions, riscvDimensionOutputBase]
    have h3 : regions.scratch.1 ≤ al.as18TableBase := by
      unfold AS18Layout.as18TableBase AS18Layout.as18Base; dsimp only [al]; rw [hbkzEnd]; omega
    omega
  · rw [hsbEnd]
    simp only [regions, dimensionRegions]
    omega

-- =====================================================================
-- 3. Hermite length bound bridge, LLL output fit, and cycle bound
-- =====================================================================

private theorem hermite_bound_from_as18 {k : Nat} (hk1 : 1 ≤ k)
    (basis : Basis k) (Bf : Fin k → Fin k → Int) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hbD1 : (bD (gramMat Bf) 1 : ℝ) ≤
      (103 / 20 : ℝ) ^ 2 * (|(Matrix.of (fun r c => basis c r)).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (Bf ⟨0, by omega⟩) := by
  let v : Vector k := Bf ⟨0, by omega⟩
  have hgs0 : gsSqQ Bf 0 (by omega) = (squaredNorm v : ℚ) := by
    rw [← gsR_self Bf hdetf (by omega), gsR_eq_cholesky Bf (by omega) (by omega)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    unfold gramMat squaredNorm v
    simp only [Matrix.of_apply, sq]
  have hbD1_eq : (bD (gramMat Bf) 1 : ℝ) = (squaredNorm v : ℝ) := by
    have hq : (bD (gramMat Bf) 1 : ℚ) = (squaredNorm v : ℚ) := by
      rw [bD_eq_prod_gsSqQ Bf hdetf hk1, Fin.prod_univ_one]
      exact hgs0
    exact_mod_cast hq
  have htr : (Matrix.of (fun r c => basis c r)).det = basis.det := by
    have : Matrix.of (fun r c => basis c r) = basis.transpose := by ext r c; rfl
    rw [this, Matrix.det_transpose]
  rw [hbD1_eq, htr] at hbD1
  unfold HermiteLengthBound
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hrhs : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
      (103 / 20 : ℝ) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    rw [mul_pow, show (gammaNumerator : ℝ) / (gammaDenominator : ℝ) = 103 / 20 by
          unfold gammaNumerator gammaDenominator; norm_num]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  rw [hrhs]
  exact hbD1

private theorem lll_output_fits_all {k : Nat} (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    {B0 Bf : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat Bf B0)
    (hinv : ∃ MUf Df, FPCholeskyInv Bf MUf Df k FP_P (339 / 250)) :
    ∀ c : Fin k, -(2 ^ 63 : Int) ≤ Bf ⟨0, by omega⟩ c ∧ Bf ⟨0, by omega⟩ c < 2 ^ 63 := by
  obtain ⟨MUf, Df, hch⟩ := hinv
  have hdetf := hch.hdet
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 (by norm_num : (1 : ℚ) ≤ 339 / 250) hch.hlov
  have hdet_eq : ((Matrix.of Bf).det : ℝ) ^ 2 = ((Matrix.of B0).det : ℝ) ^ 2 := by
    have hZ : (Matrix.of Bf).det ^ 2 = (Matrix.of B0).det ^ 2 := by
      have hsub1 : ∃ U : Matrix (Fin k) (Fin k) Int, Matrix.of Bf = U * Matrix.of B0 := by
        choose c hc using hlat.2
        exact ⟨Matrix.of c, by ext i j; simp [Matrix.mul_apply, hc i j]⟩
      have hsub2 : ∃ V : Matrix (Fin k) (Fin k) Int, Matrix.of B0 = V * Matrix.of Bf := by
        choose c hc using hlat.1
        exact ⟨Matrix.of c, by ext i j; simp [Matrix.mul_apply, hc i j]⟩
      obtain ⟨U, hU⟩ := hsub1; obtain ⟨V, hV⟩ := hsub2
      have h1 : (Matrix.of Bf).det = U.det * (Matrix.of B0).det := by rw [hU, Matrix.det_mul]
      have h2 : (Matrix.of B0).det = V.det * (Matrix.of Bf).det := by rw [hV, Matrix.det_mul]
      have huv : U.det * V.det = 1 := by
        have h3 : (Matrix.of B0).det = (V.det * U.det) * (Matrix.of B0).det := by
          calc (Matrix.of B0).det = V.det * (Matrix.of Bf).det := h2
            _ = V.det * (U.det * (Matrix.of B0).det) := by rw [h1]
            _ = (V.det * U.det) * (Matrix.of B0).det := by ring
        have h4 : (V.det * U.det - 1) * (Matrix.of B0).det = 0 := by linarith
        rcases mul_eq_zero.mp h4 with hvu | h0
        · linarith
        · exact absurd h0 hdet0
      have hu2 : U.det ^ 2 = 1 := by
        have hdiv : U.det ∣ 1 := ⟨V.det, huv.symm⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdiv) with h | h <;> simp [h]
      rw [h1, mul_pow, hu2, one_mul]
    exact_mod_cast hZ
  have prod_mono : ∀ (s : Finset (Fin k)) (f g : Fin k → ℚ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
  have hhad : (((Matrix.of B0).det : ℝ) ^ 2) ≤ ((2 : ℝ) ^ 70) ^ k := by
    have hq : ((Matrix.of B0).det : ℚ) ^ 2 ≤ ∏ r : Fin k, rowSqQ B0 r.val r.isLt := by
      have hfull : bD (gramMat B0) k = (Matrix.of B0).det ^ 2 := by
        unfold bD gramMat
        simp only [le_rfl, ↓reduceDIte]
        have hcast : (Matrix.of fun (i j : Fin k) =>
            (Matrix.of fun r c : Fin k => ∑ t : Fin k, B0 r t * B0 c t) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) =
            Matrix.of B0 * (Matrix.of B0).transpose := by
          ext i j; simp [Matrix.mul_apply]
        rw [hcast, Matrix.det_mul, Matrix.det_transpose, sq]
      have hprod : ((Matrix.of B0).det : ℚ) ^ 2 = ∏ r : Fin k, gsSqQ B0 r.val r.isLt := by
        have h1 := bD_eq_prod_gsSqQ B0 hdet0 le_rfl
        rw [hfull] at h1; exact_mod_cast h1
      rw [hprod]
      exact prod_mono Finset.univ (fun r => gsSqQ B0 r.val r.isLt) (fun r => rowSqQ B0 r.val r.isLt)
        (fun r _ => (bStar_props B0 hdet0 r.val r.isLt).2.1.le)
        (fun r _ => by
          rw [rowSqQ_eq_gsSqQ_add_sum B0 hdet0 r.isLt]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
            mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 j (by omega)).2.1.le))
    have hq2 : ∏ r : Fin k, rowSqQ B0 r.val r.isLt ≤ ((2 : ℚ) ^ 70) ^ k := by
      have hle : ∏ r : Fin k, rowSqQ B0 r.val r.isLt ≤ ∏ _r : Fin k, (2 : ℚ) ^ 70 :=
        prod_mono Finset.univ (fun r => rowSqQ B0 r.val r.isLt) (fun _ => (2 : ℚ) ^ 70)
          (fun r _ => by rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (fun r _ => hrows0 r.val r.isLt)
      simpa using hle
    exact_mod_cast hq.trans hq2
  have halpha_pow : ((339 / 250 : ℝ) ^ (k * (k - 1) / 2)) ≤ ((2 : ℝ) ^ 32) ^ k := by
    have hexp : k * (k - 1) / 2 ≤ 32 * k := by
      have h1 : k * (k - 1) ≤ k * 64 := Nat.mul_le_mul_left k (by omega)
      omega
    calc (339 / 250 : ℝ) ^ (k * (k - 1) / 2)
        ≤ (2 : ℝ) ^ (k * (k - 1) / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (2 : ℝ) ^ (32 * k) := pow_le_pow_right₀ (by norm_num) hexp
      _ = ((2 : ℝ) ^ 32) ^ k := by rw [pow_mul]
  have hlll' : (gsSqQ Bf 0 (by omega) : ℝ) ^ k ≤
      ((339 / 250 : ℝ) ^ (k * (k - 1) / 2)) * (((Matrix.of Bf).det : ℝ) ^ 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hlll
  have hgs0_pow : (gsSqQ Bf 0 (by omega) : ℝ) ^ k ≤ ((2 : ℝ) ^ 102) ^ k := by
    calc (gsSqQ Bf 0 (by omega) : ℝ) ^ k
        ≤ ((339 / 250 : ℝ) ^ (k * (k - 1) / 2)) * (((Matrix.of Bf).det : ℝ) ^ 2) := hlll'
      _ = ((339 / 250 : ℝ) ^ (k * (k - 1) / 2)) * (((Matrix.of B0).det : ℝ) ^ 2) := by rw [hdet_eq]
      _ ≤ ((2 : ℝ) ^ 32) ^ k * ((2 : ℝ) ^ 70) ^ k := mul_le_mul halpha_pow hhad (sq_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 70) ^ k := (mul_pow _ _ _).symm
      _ = ((2 : ℝ) ^ 102) ^ k := by rw [← pow_add]
  have hgs0_nn : (0 : ℝ) ≤ (gsSqQ Bf 0 (by omega) : ℝ) := by
    exact_mod_cast (bStar_props Bf hdetf 0 (by omega)).2.1.le
  have hgs0_le : (gsSqQ Bf 0 (by omega) : ℝ) ≤ (2 : ℝ) ^ 102 :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hgs0_pow
  have hgs0_eq : (gsSqQ Bf 0 (by omega) : ℝ) = ∑ j : Fin k, (Bf ⟨0, by omega⟩ j : ℝ) ^ 2 := by
    have hq : gsSqQ Bf 0 (by omega) = ∑ j : Fin k, (Bf ⟨0, by omega⟩ j : ℚ) ^ 2 := by
      rw [← gsR_self Bf hdetf (by omega), gsR_eq_cholesky Bf (by omega) (by omega)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, gramMat, Matrix.of_apply, sq]
      push_cast; rfl
    exact_mod_cast hq
  intro c
  have hsq_le : (Bf ⟨0, by omega⟩ c : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 51) ^ 2 := by
    have hmem : (Bf ⟨0, by omega⟩ c : ℝ) ^ 2 ≤ ∑ j : Fin k, (Bf ⟨0, by omega⟩ j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin k => (Bf ⟨0, by omega⟩ j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ c)
    calc (Bf ⟨0, by omega⟩ c : ℝ) ^ 2
        ≤ (gsSqQ Bf 0 (by omega) : ℝ) := by rw [hgs0_eq]; exact hmem
      _ ≤ (2 : ℝ) ^ 102 := hgs0_le
      _ = ((2 : ℝ) ^ 51) ^ 2 := by rw [← pow_mul]
  have habs_R : |(Bf ⟨0, by omega⟩ c : ℝ)| ≤ (2 : ℝ) ^ 51 :=
    abs_le_of_sq_le_sq hsq_le (by positivity)
  have habs_Z : |Bf ⟨0, by omega⟩ c| ≤ (2 : Int) ^ 51 := by exact_mod_cast habs_R
  have hlt_Z : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ 63 := lt_of_le_of_lt habs_Z (by decide)
  exact ⟨(abs_lt.mp hlt_Z).1.le, (abs_lt.mp hlt_Z).2⟩

private theorem cyAS18BkzMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpMax : p ≤ 64) :
    cyAS18BkzMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) + 1 ≤ cycleBound := by
  have hkMax : k ≤ 64 := hkp.trans hpMax
  have hinM : inputLimbs p ≤ 1 := (inputLimbs_bounds hpMax).2
  have houtM : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hpMax).2
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkMax (by omega))
  have hswaps : maxSwaps192 k ≤ maxSwaps192 64 := by
    unfold maxSwaps192; omega
  have hgram : cyFPGram k ≤ cyFPGram 64 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hkMax) _) _
  have hchol : cyFPChol k ≤ cyFPChol 64 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hkMax
    have h2 : cyFPCholOuter k ≤ cyFPCholOuter 64 := by unfold cyFPCholOuter; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) h2) _
  have hsr : cyFPSR k ≤ cyFPSR 64 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 64 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkMax) _
    have h2 : cyFPUpdm k ≤ cyFPUpdm 64 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkMax) _
    unfold cyFPSR
    exact Nat.add_le_add_left (Nat.mul_le_mul hkMax (by omega)) _
  have hiter : cyIter k ≤ cyIter 64 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 64 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkMax) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 64 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkMax) _
    have h3 : cyLov k ≤ cyLov 64 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 64 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hkMax; omega
    have h5 : cyPass k ≤ cyPass 64 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hkMax; omega
    unfold cyIter; omega
  have hfplll : cyFPLLL k (2 * maxSwaps192 k + k) ≤ cyFPLLL 64 (2 * maxSwaps192 64 + 64) := by
    unfold cyFPLLL
    have hmul := Nat.mul_le_mul (show 2 * maxSwaps192 k + k ≤ 2 * maxSwaps192 64 + 64 by omega) hiter
    omega
  have hins : cyInsert k 44 ≤ cyInsert 64 44 := by
    unfold cyInsert cyInsAbsLp cyInsNegCol cyInsOuter cyInsWhile cyInsWhileIter
    omega
  have hpos : cyAS18PosStep k ≤ cyAS18PosStep 64 := by
    unfold cyAS18PosStep; omega
  have htour : cyAS18Tour k ≤ cyAS18Tour 64 := by
    unfold cyAS18Tour
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hpos) _
  have hrun : cyAS18BkzRun k ≤ cyAS18BkzRun 64 := by
    unfold cyAS18BkzRun
    have := Nat.mul_le_mul_left AS18_BKZ_TOURS htour; omega
  have hmain_mono : cyAS18BkzMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) ≤
      cyAS18BkzMain 64 1 1 := by
    unfold cyAS18BkzMain
    have h1 : max (inputLimbs p) FP_L_B ≤ max 1 FP_L_B := max_le_max_right _ hinM
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 1 := max_le_max_left _ houtM
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 64 * (30 + (7 + 9 * max 1 FP_L_B)) :=
      Nat.mul_le_mul hkMax (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        64 * (15 + 64 * (30 + (7 + 9 * max 1 FP_L_B))) := Nat.mul_le_mul hkMax (by omega)
    have h5 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        64 * (20 + (7 + 9 * max FP_L_B 1)) := Nat.mul_le_mul hkMax (by omega)
    omega
  have h64_le : cyAS18BkzMain 64 1 1 + 1 ≤ cycleBound := by
    unfold cyAS18BkzMain cyAS18BkzRun cyAS18Tour cyAS18PosStep
      cyAS18Oracle cyOrLadStep cyOrSampStep cyOrLvlStep cyKlein cyKleinStep cyS1d cyS1dTrial cyS1dMid
      cyExp192 cyExpTayIter cyExpSqIter
      AS18_BKZ_TOURS AS18_ORACLE_LADDERS AS18_ORACLE_K AS18_ORACLE_K_SHIFT AS18_KLEIN_R AS18_T
      maxSwaps192 cyInsert cyInsAbsLp cyInsNegCol cyInsOuter cyInsWhile cyInsWhileIter
      cyFPLLL cyIter cyLov cySwap cyPass cyFPSR cyFPUpdb cyFPUpdm cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholOuter cyFPCholInner cyFPGram cyFPGramStep
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W cycleBound
    norm_num
  omega

-- =====================================================================
-- 4. Randomized HALT extraction from `fetch image sf = some (.base .ECALL)`
-- =====================================================================

private theorem executeRandomized_halt_of_fetch {regions : MemoryRegions} {s : State} {fuel : Nat}
    (hfetch : fetch Gen.image s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1#64) (hx10 : s.getReg .x10 = 0#64) :
    executeRandomized Gen.image (fuel + 1) s (some regions) =
      pure { exit := .success, state := s, cycles := 1 } := by
  simp only [executeRandomized, hfetch, hx5, hx10, haltResult]
  simp

private theorem halt_success_of_fetch {regions : MemoryRegions} {s : State} {S C : Nat}
    {α : Type} {comp : ProbComp α} {Post : α → State → Prop}
    (h : RandSpec regions s S C comp Post)
    (hhalt : ∀ a sf, Post a sf →
      fetch Gen.image sf = some (.base .ECALL) ∧ sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64)
    (fuel : Nat) (hfuel : S + 1 ≤ fuel) :
    (∀ r ∈ support (executeRandomized Gen.image fuel s (some regions)),
      r.withinResources (C + 1)) ∧
    (∀ E : α → Prop,
      Pr{let a ← comp}[E a] ≤
        Pr{let r ← executeRandomized Gen.image fuel s (some regions)}[
          r.exit = .success ∧ ∃ a, E a ∧ Post a r.state]) := by
  obtain ⟨run, hfst, hsupp, hsupp_ex, hdist_ex⟩ := h.exists_run
  let finalComp : ProbComp Execution :=
    (fun p => ({ exit := .success, state := p.2.1, cycles := 1 } : Execution).charge p.2.2.2) <$> run
  have hsupp_eq : support (executeRandomized Gen.image fuel s (some regions)) = support finalComp := by
    rw [hsupp_ex fuel ((Nat.le_add_right S 1).trans hfuel)]
    simp only [finalComp, map_eq_bind_pure_comp]
    ext r
    simp only [support_bind, Set.mem_iUnion, exists_prop]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    obtain ⟨hst, _, hP⟩ := hsupp p hp
    obtain ⟨hfetch, hx5, hx10⟩ := hhalt p.1 p.2.1 hP
    have hge1 : 1 ≤ fuel - p.2.2.1 := by omega
    have hsp : (fuel - p.2.2.1 - 1) + 1 = fuel - p.2.2.1 := Nat.sub_add_cancel hge1
    conv_lhs => rw [← hsp]
    rw [executeRandomized_halt_of_fetch hfetch hx5 hx10]
    dsimp only [Function.comp_apply]
    simp only [support_pure, Set.mem_singleton_iff, exists_eq_left]
  have hdist_eq : ∀ [MeasurableSpace Execution],
      𝒟[executeRandomized Gen.image fuel s (some regions)] = 𝒟[finalComp] := by
    intro _
    rw [hdist_ex fuel ((Nat.le_add_right S 1).trans hfuel)]
    simp only [finalComp, map_eq_bind_pure_comp]
    refine evalDist_bind_congr_of_support run _ _ fun p hp => ?_
    obtain ⟨hst, _, hP⟩ := hsupp p hp
    obtain ⟨hfetch, hx5, hx10⟩ := hhalt p.1 p.2.1 hP
    have hge1 : 1 ≤ fuel - p.2.2.1 := by omega
    have hsp : (fuel - p.2.2.1 - 1) + 1 = fuel - p.2.2.1 := Nat.sub_add_cancel hge1
    conv_lhs => rw [← hsp]
    rw [executeRandomized_halt_of_fetch hfetch hx5 hx10, pure_bind]
    rfl
  constructor
  · intro r hr
    rw [hsupp_eq, support_map, Set.mem_image] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨_, hcyc, _⟩ := hsupp p hp
    exact ⟨Or.inl rfl, by simp only [Execution.charge]; omega⟩
  · intro E
    have hpr_eq : Pr{let r ← executeRandomized Gen.image fuel s (some regions)}[
          r.exit = .success ∧ ∃ a, E a ∧ Post a r.state] =
        Pr{let r ← finalComp}[r.exit = .success ∧ ∃ a, E a ∧ Post a r.state] := by
      let : MeasurableSpace Execution := ⊤
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hdist_eq]
    have hcomp_eq : Pr{let a ← comp}[E a] = Pr{let p ← run}[E p.1] := by
      rw [← prEvent_map run Prod.fst E]
      let : MeasurableSpace α := ⊤
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hfst]
    rw [hpr_eq, hcomp_eq, prEvent_map]
    refine prEvent_mono_of_support run _ _ fun p hp hEp => ?_
    obtain ⟨_, _, hP⟩ := hsupp p hp
    exact ⟨rfl, p.1, hEp, hP⟩

-- =====================================================================
-- 5. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

private theorem image_eq_gen : image = Gen.image := rfl

private theorem riscvDimensionInitial_mem_zero {k : Nat} (p : Nat) (basis : Basis k)
    (S a b addr : Nat) (hlt : addr < 2 ^ 64) (hge : riscvDimensionOutputBase p k ≤ addr) :
    rdW (riscvDimensionInitial p Gen.image basis S a b) addr = 0#64 := by
  have hmem : (riscvDimensionInitial p Gen.image basis S a b).mem =
      fun word : BitVec 64 =>
        let address := word.toNat
        if DIMENSION_INPUT_BASE ≤ address ∧ address < riscvDimensionOutputBase p k then
          dimensionInputWord p basis ((address - DIMENSION_INPUT_BASE) / 8)
        else if Riscv.dataBase Gen.image ≤ address then
          Gen.image.dataWord (address - Riscv.dataBase Gen.image)
        else 0 := by
    unfold riscvDimensionInitial
    simp only [mem_setReg]
  have hdb : Riscv.dataBase Gen.image = 2 ^ 64 := by
    unfold Riscv.dataBase MEMORY_BYTES; rw [Gen.image_data_empty]; norm_num
  unfold rdW MachineState.getMem
  rw [hmem]
  dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hdb]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private theorem solves_gen (p k W : Nat) (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 64)
    (hW : cyAS18BkzMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) + 1 ≤ W) :
    RiscvDimensionSolvesWithin p k Gen.image W spaceBound gammaNumerator gammaDenominator := by
  have hkMax : k ≤ 64 := hkp.trans hpn
  obtain ⟨_, al, hinBase_eq, houtBase_eq, hsb_eq, hdisj_in, hdisj_out, hscr_range⟩ :=
    mkAS18Layout hk hkp hpn
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  let B0 : Fin k → Fin k → Int := fun r c => basis c r
  have hdet0 : (Matrix.of B0).det ≠ 0 := by
    have : Matrix.of B0 = basis.transpose := by ext r c; rfl
    rw [this, Matrix.det_transpose]; exact hdet
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_track hpn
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
      have : k ≤ 2 ^ 6 := by omega
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 32) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 64 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 70 := by rw [← pow_add]
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (al.bl.lay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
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
  have htable0 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)),
      rdW s0 (al.slotGenAddr t.val idx.val) = 0#64 := by
    intro t idx
    have hlt64 : al.slotGenAddr t.val idx.val < 2 ^ 64 := by
      have h := (al.slotGen_word_ok t.isLt idx.isLt).1; unfold MEMORY_BYTES at h; omega
    have hge_out : riscvDimensionOutputBase p k ≤ al.slotGenAddr t.val idx.val := by
      have h1 : riscvDimensionOutputBase p k ≤ al.bl.lay.sb := by
        rw [hsb_eq]; simp [dimensionRegions]
      have h2 : al.bl.lay.sb ≤ al.slotGenAddr t.val idx.val := by
        unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18Base
          BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
          FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
      omega
    exact riscvDimensionInitial_mem_zero p basis spaceBound gammaNumerator gammaDenominator
      (al.slotGenAddr t.val idx.val) hlt64 hge_out
  have hout_fit_all : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 →
      (∃ MUf Df, FPCholeskyInv Bf MUf Df k FP_P (339 / 250)) ∨ Bf = B0 →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    have hout1 : outputLimbs p gammaNumerator gammaDenominator = 1 := by
      have hb := outputLimbs_bounds hpn; omega
    rw [hout1, show 64 * 1 - 1 = 63 by decide]
    intro Bf hlat hcase c
    rcases hcase with hinv | rfl
    · exact lll_output_fits_all hk hkMax hdet0 hrows0 hlat hinv c
    · have hbits := entryBits_le_track hpn
      have hmag : (basis c ⟨0, by omega⟩).natAbs < 2 ^ 63 :=
        (hfit c ⟨0, by omega⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have habs : |B0 ⟨0, by omega⟩ c| < (2 : Int) ^ 63 := by
        dsimp only [B0]; rw [← Int.natCast_natAbs]; exact_mod_cast hmag
      exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨comp, hsucc, hspec⟩ :=
    run_as18_bkz_main al fpParams64 B0 rfl rfl rfl hkMax (s0 := s0)
      hdet0 hrows0 hout_fit_all hdisj_in hdisj_out hscr_range
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem htable0
  have hhalt := halt_success_of_fetch hspec
    (fun _ sf ⟨_, hfetch, hx5, hx10, _⟩ => ⟨hfetch, hx5, hx10⟩)
    W hW
  have hprob_req : REQUIRED_SUCCESS_PROBABILITY = ENNReal.ofReal (99 / 100) := by
    unfold REQUIRED_SUCCESS_PROBABILITY
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  refine ⟨fun r hr => ⟨(hhalt.1 r hr).1, (hhalt.1 r hr).2.trans hW⟩, ?_⟩
  rw [hprob_req]
  refine hsucc.trans ((hhalt.2 (fun ok => ok = true)).trans ?_)
  refine prEvent_mono_of_support _ _ _ fun r _ ⟨hexit, ok, hok, Bf, _, _, _, hlatf, hdetf, hbD1f, hout_f⟩ => ?_
  refine ⟨hexit, ?_⟩
  have hout_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator r.state = Bf ⟨0, by omega⟩ := by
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
  refine ⟨?_, ?_, hermite_bound_from_as18 hk basis Bf hdetf (hbD1f hok)⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_gen]
  refine ⟨by unfold SupportedDimension n; decide,
    by simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; norm_num, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  exact ⟨(mkAS18Layout hk hkp hpn).1, solves_gen p k cycleBound hk hkp hpn (cyAS18BkzMain_le_cycleBound hk hkp hpn)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
