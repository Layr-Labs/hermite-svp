import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.Blichfeldt1914
import Submission.FPEnumArith32
import Submission.BKZMain
import Submission.BkzMath.ZubrilinaData32
import Submission.BkzMath.JointCompactData32
import Submission.BkzMath.BasisQRBridge

/-! Rank-dependent BKZ with maximum beta=19, final LLL and exact
fixed-point SVP enumeration. The actual RV64IM image and rank-dependent
cycle bound are verified end to end by Submission.BKZMain. -/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 32

def cycleBound : Nat := 83676846334762922429028056826

def spaceBound : Nat := 476672

def gammaNumerator : Nat := 221046688

def gammaDenominator : Nat := 100000000

-- =====================================================================
-- 1. Blichfeldt (1914) numerical bound for all 1 ≤ k ≤ 29
-- =====================================================================

private def oddProd (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

private theorem blichfeldt_even_nat :
    ∀ m ∈ Finset.Icc 1 14, (m + 1).factorial * 1000000 ^ m ≤ 7600000 ^ m := by
  decide

private theorem blichfeldt_odd_nat :
    ∀ m ∈ Finset.range 15,
      (oddProd (m + 2)) ^ 2 * 3141593 * 1000000 ^ (2 * m + 1) ≤
        4 ^ (m + 2) * 1000000 * 7600000 ^ (2 * m + 1) := by
  decide

private theorem blichfeldt_dim29_bound {k : Nat} (hk1 : 1 ≤ k) (hk29 : k ≤ 29) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  set C : ℝ := 7600000 / 1000000
  have hC_pos : 0 < C := by positivity
  have hC_le : C ≤ (Real.pi / 2) * ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
    unfold gammaNumerator gammaDenominator
    have h1 : (7600000 / 1000000 : ℝ) ≤ (3.141592 / 2 : ℝ) * ((221046688 : ℝ) / 100000000) ^ 2 := by norm_num
    have h2 : (3.141592 / 2 : ℝ) * ((221046688 : ℝ) / 100000000) ^ 2 ≤ (Real.pi / 2) * ((221046688 : ℝ) / 100000000) ^ 2 := by
      have : (0 : ℝ) ≤ ((221046688 : ℝ) / 100000000) ^ 2 := by positivity
      nlinarith
    linarith
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ C ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hm14 : m ≤ 14 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      have hnat := blichfeldt_even_nat m (Finset.mem_Icc.mpr ⟨hm1, hm14⟩)
      have hR : ((m + 1).factorial : ℝ) * (1000000 : ℝ) ^ m ≤ (7600000 : ℝ) ^ m := by exact_mod_cast hnat
      have hle : ((m + 1).factorial : ℝ) ≤ C ^ m := by
        dsimp only [C]; rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ) ^ m)]; exact hR
      exact pow_le_pow_left₀ (by positivity) hle 2
    · have hm15 : m < 15 := by omega
      have hG_half : ∀ r : Nat, Real.Gamma ((r : ℝ) + 1 / 2) =
          ((oddProd r : ℝ) / (2 : ℝ) ^ r) * Real.sqrt Real.pi := by
        intro r
        induction r with
        | zero =>
          simp [oddProd]
          rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.Gamma_one_half_eq
        | succ r ih =>
          rw [Nat.cast_succ, show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
              Real.Gamma_add_one (by positivity), ih]
          have hodd : oddProd (r + 1) = oddProd r * (2 * r + 1) := by
            unfold oddProd; rw [Finset.prod_range_succ]
          rw [hodd]; push_cast; rw [pow_succ]; ring
      have hG : Real.Gamma (((2 * m + 1 : Nat) : ℝ) / 2 + 2) =
          ((oddProd (m + 2) : ℝ) / (2 : ℝ) ^ (m + 2)) * Real.sqrt Real.pi := by
        rw [show (((2 * m + 1 : Nat) : ℝ) / 2 + 2) = ((m + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
        exact hG_half (m + 2)
      rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have h2pow : ((2 : ℝ) ^ (m + 2)) ^ 2 = (4 : ℝ) ^ (m + 2) := by
        rw [← pow_mul, mul_comm (m + 2) 2, pow_mul]; norm_num
      rw [h2pow]
      have hstep1 : (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * Real.pi ≤
          (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnat := blichfeldt_odd_nat m (Finset.mem_range.mpr hm15)
      have hR : (oddProd (m + 2) : ℝ) ^ 2 * 3141593 * (1000000 : ℝ) ^ (2 * m + 1) ≤
          (4 : ℝ) ^ (m + 2) * 1000000 * (7600000 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hnat
      have hstep2 : (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) ≤
          C ^ (2 * m + 1) := by
        dsimp only [C]
        rw [div_pow, show (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) =
            ((oddProd (m + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (m + 2) * 1000000) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_comm ((7600000 : ℝ) ^ (2 * m + 1))]
        exact hR
      exact hstep1.trans hstep2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hGrpow : Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤ C := by
    have h1 : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) ≤ (C ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hG_sq_le (by positivity)
    have hL : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) =
        Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (Real.Gamma ((k : ℝ) / 2 + 2)) 2, ← Real.rpow_mul hG_pos.le]
      congr 1
    have hR : (C ^ k) ^ ((k : ℝ)⁻¹) = C := by
      rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC_pos.le, mul_inv_cancel₀ hk0, Real.rpow_one]
    rwa [hL, hR] at h1
  have hmul : (2 / Real.pi) * Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤
      (2 / Real.pi) * ((Real.pi / 2) * ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left (hGrpow.trans hC_le) (by positivity)
  have hcancel : (2 / Real.pi) * ((Real.pi / 2) * ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2) =
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
    field_simp [hpi_pos.ne']
  linarith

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

private theorem entryBits_le_24 {p : Nat} (hp : p ≤ 32) : riscvDimensionEntryBits p ≤ 24 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 8 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 32) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_24 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 32) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 1 := by
  have hb := entryBits_le_24 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 3 := by decide
  have hlog : (3 : Nat).log2 = 1 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 10120 := by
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

private theorem mkEnumLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp24 : p ≤ 32) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ L : BKZLayout regions k inL outL,
      L.initial.inBase = DIMENSION_INPUT_BASE ∧
      L.initial.outBase = regions.output.1 ∧
      L.initial.sb = regions.scratch.1 := by
  intro regions inL outL
  have hp32 : p ≤ 32 := hp24.trans (by decide)
  have hk24 : k ≤ 32 := hkp.trans hp24
  have hk32 : k ≤ 32 := hk24.trans (by decide)
  have hinB := inputLimbs_bounds hp32
  have houtB := outputLimbs_bounds hp32
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 32 * 32 := Nat.mul_le_mul hk24 hk24
  have htri : k * (k - 1) / 2 ≤ 32 * 31 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk24 (by omega))
  have hin_words : k * k * inL ≤ 32 * 32 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 32 * 1 := Nat.mul_le_mul hk24 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (10120 + 8 * (1 + 32 * 32 * 1) + 8 * (32 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + k + 29
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 32 * 32 * FP_L_B + 32 * FP_L_BTMP +
      3 * 32 * FP_L_W + (32 * 31 / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk24
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 32 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 32 * 32 * FP_L_B + 32 * FP_L_BTMP +
        3 * 32 * FP_L_W + (32 * 31 / 2) * FP_L_MU) + fpEnumWords + 32 + 29) +
        (33 * 64 + 8 * (10120 + 8 * (1 + 32 * 32 * 1) + 8 * (32 * 1))) ≤ spaceBound := by
      unfold fpEnumWords FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound; decide
    dsimp only [scrWords]; omega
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
  have hscr_lt : regions.scratch.1 + 8 * scrWords < 2 ^ 63 := by
    rw [hsb_eq]
    dsimp only [scrWords, lllWords] at hlll_le ⊢
    unfold fpEnumWords FP_MAX_Q
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hlll_le ⊢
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
  have hall_scr_ok : BufOk regions regions.scratch.1 scrWords true := by
    refine ⟨by rw [hsb_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_scratch
      (by simp [regions, dimensionRegions])
      (by simp [regions, dimensionRegions]; omega) true
  have hsb_ok : BufOk regions regions.scratch.1 lllWords true :=
    hall_scr_ok.sub (off := 0) (n := lllWords) (by dsimp only [scrWords]; omega)
  let lay : FPLayout regions k inL outL := {
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := regions.scratch.1
    hk1 := hk1
    hkN := by unfold FP_N; omega
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := by dsimp only [scrWords] at hscr_lt; omega
    hin_sb := by rw [hsb_eq]; omega
    hout_sb := by rw [hout_base_eq, hsb_eq]
    hin_out := by rw [hout_base_eq]; omega
  }
  have hsbEnd_eq : lay.sbEnd = regions.scratch.1 + 8 * lllWords := by
    simpa only [lay, lllWords] using lay.sbEnd_eq
  have henum_ok : BufOk regions lay.sbEnd fpEnumWords true := by
    have h := hall_scr_ok.sub (off := lllWords) (n := fpEnumWords) (by dsimp only [scrWords]; omega)
    rwa [← hsbEnd_eq] at h
  have henum_lt : lay.sbEnd + 8 * fpEnumWords < 2 ^ 64 := by
    rw [hsbEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  let elay : EnumLayout regions k inL outL := {
    toFPLayout := { lay with ctrl2 := BitVec.ofNat 64 (bkzCtrlAddr lay) }
    henum_ok := henum_ok
    henum_lt := henum_lt }
  have hctrl : bkzCtrlAddr elay.toFPLayout = regions.scratch.1 + 8*(lllWords+fpEnumWords+k+23) := by
    change lay.sbEnd+4904+lay.bStride+184 = _
    rw [hsbEnd_eq]
    norm_num [fpEnumWords,FP_MAX_Q,FP_L_W,FPLayout.bStride,FP_L_B]
    omega
  have hctrlBuf : BufOk regions (bkzCtrlAddr elay.toFPLayout) 6 true := by
    rw [hctrl]
    exact hall_scr_ok.sub (off:=lllWords+fpEnumWords+k+23) (n:=6) (by dsimp [scrWords]; omega)
  have hrect : BufOk regions elay.sb (32 + 21*FP_L_W+(k+1)*k*FP_L_B+k*FP_L_BTMP+2+
      3*(k+1)*FP_L_W+(k+1)*k/2*FP_L_MU) true := by
    apply hall_scr_ok.sub (off:=0)
    dsimp [scrWords,lllWords]
    have hb : ∀ t : Nat, t ≤ 32 →
        0 + (32 + 21*FP_L_W+(t+1)*t*FP_L_B+t*FP_L_BTMP+2+
          3*(t+1)*FP_L_W+(t+1)*t/2*FP_L_MU) ≤
        32+21*FP_L_W+t*t*FP_L_B+t*FP_L_BTMP+3*t*FP_L_W+t*(t-1)/2*FP_L_MU+fpEnumWords+t+29 := by
      intro t ht
      interval_cases t <;> decide
    exact hb k hk24
  have hsmall : bkzCtrlAddr elay.toFPLayout + 48 < 2^63 := by
    rw [hctrl]
    dsimp [scrWords] at hscr_lt
    omega
  let L : BKZLayout regions k inL outL := ⟨elay,hk24,rfl,hctrlBuf,hrect,hsmall⟩
  exact ⟨hvalid,⟨L,rfl,rfl,rfl⟩⟩

-- =====================================================================
-- 3. Pure lattice math bridges (Hadamard phi bound, det invariance, Hermite)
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

private theorem nat_mul_pow_lt_int {c a b e : Nat} (h : c * a ^ e < b ^ e) :
    (c : Int) * (a : Int) ^ e < (b : Int) ^ e := by
  exact_mod_cast h

private theorem hadamard_lllPhi_bound (p : FPParams) {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 53) (hk2 : 2 ≤ k) :
    (p.d_swap_num : Int) ^ (p.e_half * (53 * (k * (k - 1) / 2))) * lllPhi (gramMat B0) <
      (p.d_swap_den : Int) ^ (p.e_half * (53 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 53) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 53 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (53 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 53) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat B0) ≤ (2 : Int) ^ (53 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 53 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (p.d_swap_num : Int) ^ p.e_half < (p.d_swap_den : Int) ^ p.e_half :=
    nat_mul_pow_lt_int p.hpow_half
  have hpow_lt : ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E < ((p.d_swap_den : Int) ^ p.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E = ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (p.d_swap_den : Int) ^ (p.e_half * E) = ((p.d_swap_den : Int) ^ p.e_half) ^ E := by rw [← pow_mul]
  have hmul : (p.d_swap_num : Int) ^ (p.e_half * E) * lllPhi (gramMat B0) ≤ (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem hadamard_lllPhi_bound_gs (p : FPParams) {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hgs0 : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ (2 : ℚ) ^ 53) (hk2 : 2 ≤ k) :
    (p.d_swap_num : Int) ^ (p.e_half * (53 * (k * (k - 1) / 2))) * lllPhi (gramMat B0) <
      (p.d_swap_den : Int) ^ (p.e_half * (53 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 53) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 53 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      exact hgs0 j.val (by omega)
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (53 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 53) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat B0) ≤ (2 : Int) ^ (53 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 53 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (p.d_swap_num : Int) ^ p.e_half < (p.d_swap_den : Int) ^ p.e_half :=
    nat_mul_pow_lt_int p.hpow_half
  have hpow_lt : ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E < ((p.d_swap_den : Int) ^ p.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E = ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (p.d_swap_den : Int) ^ (p.e_half * E) = ((p.d_swap_den : Int) ^ p.e_half) ^ E := by rw [← pow_mul]
  have hmul : (p.d_swap_num : Int) ^ (p.e_half * E) * lllPhi (gramMat B0) ≤ (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem inLattice_of_sameRowLat {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hlat : SameRowLat B (fun i j => basis j i)) :
    InLattice basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.2 j
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  choose C hC using hrow
  refine ⟨fun t => ∑ j : Fin k, bx j * C j t, fun r => ?_⟩
  calc ∑ j : Fin k, bx j * B j r
      = ∑ j : Fin k, bx j * ∑ t : Fin k, basis r t * C j t :=
        Finset.sum_congr rfl fun j _ => by rw [hC j r]
    _ = ∑ j : Fin k, ∑ t : Fin k, basis r t * (bx j * C j t) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin k, ∑ j : Fin k, basis r t * (bx j * C j t) := Finset.sum_comm
    _ = ∑ t : Fin k, basis r t * ∑ j : Fin k, bx j * C j t :=
        Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm

private theorem qform_gramMat_eq_sqNorm {k : Nat} (B : Fin k → Fin k → Int) (bx : Fin k → Int) :
    qform (gramMat B) bx = squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) := by
  unfold qform squaredNorm gramMat
  simp only [Matrix.of_apply]
  have hL : (∑ i : Fin k, ∑ j : Fin k, bx i * (∑ r : Fin k, B i r * B j r) * bx j) =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, bx i * (B i r * B j r) * bx j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private theorem nonzero_of_sameRowLat {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hdet : basis.det ≠ 0) (hlat : SameRowLat B (fun i j => basis j i))
    (hbx_ne : bx ≠ 0) :
    (fun r => ∑ j : Fin k, bx j * B j r) ≠ 0 := by
  intro hv0
  have hdetB : (Matrix.of B).det ≠ 0 := by
    choose U hU using hlat.1
    have htr : (Matrix.of (fun i j => basis j i)).det = basis.det := by
      have : Matrix.of (fun i j => basis j i) = basis.transpose := by ext i j; rfl
      rw [this, Matrix.det_transpose]
    have hM : Matrix.of (fun i j => basis j i) = Matrix.of U * Matrix.of B := by
      ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hU i j
    intro h0
    have h1 := congrArg Matrix.det hM
    rw [htr, Matrix.det_mul, h0, mul_zero] at h1
    exact hdet h1
  let M : Matrix (Fin k) (Fin k) ℝ := (Matrix.of B).transpose.map (Int.cast : Int → ℝ)
  have hdetM : M.det ≠ 0 := by
    have h1 : M.det = ((Matrix.of B).transpose.det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
    rw [h1, Matrix.det_transpose]
    exact Int.cast_ne_zero.mpr hdetB
  have hmul0 : M.mulVec (fun j => (bx j : ℝ)) = 0 := by
    funext r
    have hr := congrFun hv0 r
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, Pi.zero_apply]
    have : (∑ j : Fin k, (B j r : ℝ) * (bx j : ℝ)) = ((∑ j : Fin k, bx j * B j r : Int) : ℝ) := by
      push_cast; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, hr]; simp
  let M_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    Matrix.toLin' M |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  have hbx0 : (fun j : Fin k => (bx j : ℝ)) = 0 :=
    M_lin.injective (by change M.mulVec _ = M_lin 0; rw [hmul0, map_zero])
  exact hbx_ne (funext fun j => Int.cast_eq_zero.mp (congrFun hbx0 j))

private theorem hermite_bound_of_short_sq {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} {g : ℝ} (hlat : SameRowLat B (fun i j => basis j i))
    (hmin : ∀ y : Fin k → Int, y ≠ 0 → qform (gramMat B) bx ≤ qform (gramMat B) y)
    (hex : ∃ w : Vector k, w ≠ 0 ∧ InLattice basis w ∧
      (squaredNorm w : ℝ) ≤ g ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)))
    (hg : g ^ 2 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  obtain ⟨w, hw_ne, ⟨c, hc⟩, hsq_w⟩ := hex
  choose D hD using hlat.1
  let y : Fin k → Int := fun t => ∑ j : Fin k, c j * D j t
  have hw_eq : ∀ r : Fin k, w r = ∑ t : Fin k, y t * B t r := fun r => by
    rw [hc r]
    calc ∑ j : Fin k, basis r j * c j
        = ∑ j : Fin k, c j * (∑ t : Fin k, D j t * B t r) :=
          Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← hD j r]
      _ = ∑ j : Fin k, ∑ t : Fin k, (c j * D j t) * B t r :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, (c j * D j t) * B t r := Finset.sum_comm
      _ = ∑ t : Fin k, y t * B t r :=
          Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
  have hy_ne : y ≠ 0 := by
    intro hy0; apply hw_ne; funext r; rw [hw_eq r, hy0]; simp
  have hsq_le : squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) ≤ squaredNorm w := by
    rw [← qform_gramMat_eq_sqNorm B bx]
    have hwy : squaredNorm w = qform (gramMat B) y := by
      rw [qform_gramMat_eq_sqNorm B y]; unfold squaredNorm
      exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hw_eq r]
    rw [hwy]; exact hmin y hy_ne
  have hsq_real : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have h1 : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤ (squaredNorm w : ℝ) := by
      exact_mod_cast hsq_le
    have h2 : g ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    have hrhs : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) =
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (|basis.det| : ℝ))]
      congr 2; push_cast; ring
    exact h1.trans ((hsq_w.trans h2).trans_eq hrhs)
  unfold HermiteLengthBound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_real⟩

private theorem hermite_bound_dim32 {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hk1 : 1 ≤ k) (hk32 : k ≤ 32) (hdet : basis.det ≠ 0)
    (hlat : SameRowLat B (fun i j => basis j i))
    (hmin : ∀ y : Fin k → Int, y ≠ 0 → qform (gramMat B) bx ≤ qform (gramMat B) y) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  by_cases hk32eq : k = 32
  · subst hk32eq
    have hex : ∃ w : Vector 32, w ≠ 0 ∧ InLattice basis w ∧
        (squaredNorm w : ℝ) ≤ (Real.sqrt ((48861638055 : ℝ) / 10000000000)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / 32) := by
      rw [Real.sq_sqrt (by norm_num)]
      exact HermiteSVP.Bkz.BasisQRBridge.exists_short_sq_of_upperTriangular (by decide) hdet
        HermiteSVP.Bkz.JointCompactData32.zubBound_32
    exact hermite_bound_of_short_sq hlat hmin hex
      (by rw [Real.sq_sqrt (by norm_num)]; unfold gammaNumerator gammaDenominator; norm_num)
  by_cases hk31eq : k = 31
  · subst hk31eq
    have hex : ∃ w : Vector 31, w ≠ 0 ∧ InLattice basis w ∧
        (squaredNorm w : ℝ) ≤ (Real.sqrt ((483281 : ℝ) / 100000)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / 31) := by
      rw [Real.sq_sqrt (by norm_num)]
      exact HermiteSVP.Bkz.BasisQRBridge.exists_short_sq_of_upperTriangular (by decide) hdet
        HermiteSVP.Bkz.ZubrilinaData32.ceBound_31
    exact hermite_bound_of_short_sq hlat hmin hex
      (by rw [Real.sq_sqrt (by norm_num)]; unfold gammaNumerator gammaDenominator; norm_num)
  by_cases hk30eq : k = 30
  · subst hk30eq
    have hex : ∃ w : Vector 30, w ≠ 0 ∧ InLattice basis w ∧
        (squaredNorm w : ℝ) ≤ (Real.sqrt ((471436 : ℝ) / 100000)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / 30) := by
      rw [Real.sq_sqrt (by norm_num)]
      exact HermiteSVP.Bkz.BasisQRBridge.exists_short_sq_of_upperTriangular (by decide) hdet
        HermiteSVP.Bkz.ZubrilinaData32.ceBound_30
    exact hermite_bound_of_short_sq hlat hmin hex
      (by rw [Real.sq_sqrt (by norm_num)]; unfold gammaNumerator gammaDenominator; norm_num)
  have hk29 : k ≤ 29 := by omega
  let A : Matrix (Fin k) (Fin k) ℝ := basis.map (Int.cast : Int → ℝ)
  have hmap : A.det = (basis.det : ℝ) := ((Int.castRingHom ℝ).map_det basis).symm
  have hdetA : A.det ≠ 0 := by rw [hmap]; exact Int.cast_ne_zero.mpr hdet
  obtain ⟨c, hc_ne, hblich⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 A hdetA
  choose D hD using hlat.1
  let y : Fin k → Int := fun t => ∑ j : Fin k, c j * D j t
  have hw_eq : ∀ r : Fin k, ∑ j : Fin k, basis r j * c j = ∑ t : Fin k, y t * B t r := fun r => by
    calc ∑ j : Fin k, basis r j * c j
        = ∑ j : Fin k, c j * (∑ t : Fin k, D j t * B t r) :=
          Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← hD j r]
      _ = ∑ j : Fin k, ∑ t : Fin k, (c j * D j t) * B t r :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, (c j * D j t) * B t r := Finset.sum_comm
      _ = ∑ t : Fin k, y t * B t r :=
          Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmul0 : A.mulVec (fun j => (c j : ℝ)) = 0 := by
      funext r
      have hr : ∑ j : Fin k, basis r j * c j = 0 := by
        rw [hw_eq r, hy0]; simp
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have : (∑ j : Fin k, (basis r j : ℝ) * (c j : ℝ)) = ((∑ j : Fin k, basis r j * c j : Int) : ℝ) := by
        push_cast; rfl
      rw [this, hr]; simp
    let A_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
      Matrix.toLin' A |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
    have hc0 : (fun j : Fin k => (c j : ℝ)) = 0 := A_lin.injective (by change A.mulVec _ = A_lin 0; rw [hmul0, map_zero])
    exact hc_ne (funext fun j => Int.cast_eq_zero.mp (congrFun hc0 j))
  have hsq_le_int : squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) ≤
      squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) := by
    rw [← qform_gramMat_eq_sqNorm B bx]
    have hwy : squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) = qform (gramMat B) y := by
      rw [qform_gramMat_eq_sqNorm B y]; unfold squaredNorm
      exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hw_eq r]
    rw [hwy]; exact hmin y hy_ne
  have hsq_cast : (squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) : ℝ) =
      ∑ i : Fin k, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    unfold squaredNorm
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A, Matrix.mulVec, dotProduct]
  have hdet_eq : |A.det| = (|basis.det| : ℝ) := by rw [hmap, ← Int.cast_abs]
  have hgam := blichfeldt_dim29_bound hk1 hk29
  have hdet_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by positivity
  have hsq_real : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have h1 : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤
        (squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) : ℝ) := by exact_mod_cast hsq_le_int
    have h2 : (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) *
        (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hgam hdet_nn
    have hrhs_sq : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (|basis.det| : ℝ))]
      congr 2; push_cast; ring
    rw [hrhs_sq]
    rw [hdet_eq] at hblich
    exact h1.trans ((hsq_cast.le.trans hblich).trans h2)
  unfold HermiteLengthBound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_real⟩

-- =====================================================================
-- 4. Memoized cycle bound check for all 1 ≤ k ≤ 32
-- =====================================================================

-- Materialize the small fixed block-cost table once. The proof below
-- checks each value against the very same rounded ellipsoid recurrence.
private def cyEnRaw (q : Nat) : Nat :=
  cyEnInit q + (fpEllipRow aBound32 (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp (q-1)).sum
private def cyEnTable : List Nat :=
  [717250, 717733, 2043063, 6539377, 22206906, 78824994, 292986049, 1147789949, 4769527833, 21158159465, 100743043140, 517476993908, 2880807387583, 17452702576703, 115512496863211, 838167288012963, 6689332222065487, 58900511509143754, 573832729712929286, 6201807160042434017]
private def cyEnFast (q : Nat) : Nat :=
  if q ≤ 19 then cyEnTable.getD q 0 else cyEnRaw q
private theorem cyEnFast_eq (q : Nat) : cyEnBlock aBound32 q = cyEnFast q := by
  have he : cyEnBlock aBound32 q = cyEnRaw q := by
    unfold cyEnBlock cyEnRaw
    rw [fpEllipTotal_eq_row_sum]
  rw [he]
  unfold cyEnFast
  split_ifs with h
  · interval_cases q <;> decide
  · rfl
private def cyRemainingFastAux (k l beta : Nat) : Nat → Nat → Nat
  | 0, _ => 9
  | n+1, a => 9+323+cyEnFast (min beta (l-a))+cyBKZAccept k l a (min beta (l-a))+4+
      cyRemainingFastAux k l beta n (a+1)
private def cyRemainingFast (k l beta a : Nat) : Nat :=
  cyRemainingFastAux k l beta (l-1-a) a
private theorem cyRemainingFast_eq (k l beta a : Nat) : cyBKZRemaining k l beta a = cyRemainingFast k l beta a := by
  rw [cyBKZRemaining]
  split_ifs with h
  · rw [cyBKZStep,cyEnFast_eq,cyRemainingFast_eq k l beta (a+1)]
    unfold cyRemainingFast
    rw [show l-1-a = (l-1-(a+1))+1 by omega]
    rfl
  · unfold cyRemainingFast
    rw [show l-1-a = 0 by omega]
    rfl
termination_by l-1-a
private def cyRanksFast (k : Nat) : Nat → Nat
  | 0 => 21
  | l+1 => if l+1<5 then 21 else 21+bkTours (l+1)*(10+cyRemainingFast k (l+1) (bkBeta (l+1)) 0)+cyRanksFast k l
private theorem cyRanksFast_eq (k l : Nat) : cyBKZRanks k l = cyRanksFast k l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [cyBKZRanks,cyRanksFast]
    split_ifs
    · rfl
    · rw [cyBKZRank,cyBKZOneTour,cyRemainingFast_eq,ih]
private def cyMainFast (k : Nat) : Nat :=
  66+6*FP_L_W+(k*(15+k*(30+(7+9*max 1 FP_L_B)))+2)+
  (20+cyFPLLL k (2*bkMaxSwaps k+k)+cyRanksFast k k+
    cyFPLLL k (2*bkMaxSwaps k+k)+bkFinalBudget k+10)+
  (k*cyRecC k 1+2)+(20+(7+9*max FP_L_B 1))+4
private theorem cyMainFast_le {k : Nat} (hk : 1≤k) (hk24 : k≤32) :
    cyMainFast k + 1 ≤ cycleBound := by
  interval_cases k <;> decide
private theorem cyFPSVPMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 32) :
    cyBKZSVP k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) + 1 ≤ cycleBound := by
  have hp32 : p ≤ 32 := hpN.trans (by decide)
  have hin1 : inputLimbs p = 1 := by have := inputLimbs_bounds hp32; omega
  have hout1 : outputLimbs p gammaNumerator gammaDenominator = 1 := by have := outputLimbs_bounds hp32; omega
  rw [hin1,hout1,cyBKZSVP,cyRanksFast_eq]
  exact cyMainFast_le hk1 (by omega)

-- =====================================================================
-- 5. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpnN
  unfold n at hpnN
  have hkN : k ≤ 32 := hkp.trans hpnN
  have hpn : p ≤ 32 := hpnN.trans (by decide)
  have hk32 : k ≤ 32 := hkN.trans (by decide)
  obtain ⟨hvalid, L, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkEnumLayout hk hkp hpnN
  let elay := L.initial
  change elay.inBase = DIMENSION_INPUT_BASE at hinBase_eq
  change elay.outBase = _ at houtBase_eq
  change elay.sb = _ at hsb_eq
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams32.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_24 hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 24) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 24 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 24 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 5 := by
      have : k ≤ 2 ^ 5 := hk32
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 24) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 5 * (2 : ℚ) ^ 48 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 53 := by rw [← pow_add]
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (elay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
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
  have hout_k1 : k = 1 →
      -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ B0 ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      B0 ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro _
    have hout1 : outputLimbs p gammaNumerator gammaDenominator = 1 := by have := outputLimbs_bounds hpn; omega
    have hbits := entryBits_le_24 hpn
    have hmag : (basis ⟨0, by omega⟩ ⟨0, by omega⟩).natAbs < 2 ^ 63 :=
      (hfit ⟨0, by omega⟩ ⟨0, by omega⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have habs : |B0 ⟨0, by omega⟩ ⟨0, by omega⟩| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [hout1]; dsimp only [B0]; rw [← Int.natCast_natAbs]; exact_mod_cast hmag
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  have hrec_fit : ∀ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (bestX : Nat → Int),
      2 ≤ k → SameRowLat Bf B0 → FPCholeskyInv Bf MUf Df k FP_P fpParams32.alpha →
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ fpParams32.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ fpParams32.S1 ^ 2) →
      (∃ t < k, bestX t ≠ 0) →
      (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y) →
      (∀ t < k, -(2 ^ 62 : Int) ≤ bestX t ∧ bestX t < 2 ^ 62) ∧
      (∀ c (hc : c < k), ∀ t (ht : t < k), |bestX t * Bf ⟨t, ht⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c (hc : c < k), ∀ m ≤ k, |∑ u ∈ Finset.range m, if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ (∑ u : Fin k, bestX u.val * Bf u c) ∧
        (∑ u : Fin k, bestX u.val * Bf u c) < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1)) := by
    intro Bf MUf Df bestX hk2 hlatf hinvf hgsf hrowsf hnz_bx hmin_bx
    have hinter := mkRecInterBounds32 hk2 hk32 hinvf hgsf hrowsf hmin_bx
    have hexact := mkExactSVP32 hk2 hk32 hinvf hgsf hnz_bx hmin_bx
    have hhb := hermite_bound_dim32 hk hkN hdet hlatf hexact
    refine ⟨hinter.1, hinter.2.1, hinter.2.2, fun c => ?_⟩
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |∑ u : Fin k, bestX u.val * Bf u c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, bestX, rMain, hfetch, hx5, hx10, hlatf, hnzf, hk1_bx, hminf, hout_f⟩ :=
    run_bkz_svp_main L B0 (s0 := s0)
      (by unfold FP_MAX_Q; exact hk32)
      hdet0 hrows0 (hadamard_lllPhi_bound fpParams32 B0 hdet0 hrows0) hout_k1
      (fun hk2 B hd gs => hadamard_lllPhi_bound_gs fpParams32 B hd gs hk2)
      hrec_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0,riscvDimensionInitial,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]; decide)
      hin_mem
  have hcy := cyFPSVPMain_le_cycleBound hk hkp hpnN
  have hhalt := rMain.halt_success (W := cycleBound) hcy hcy hfetch hx5 hx10
  refine ⟨hhalt.1, ?_, hhalt.2.2⟩
  change HermiteShortVector gammaNumerator gammaDenominator basis
    (riscvDimensionOutput p k gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
  rw [hhalt.2.1]
  let bxFin : Fin k → Int := fun i => bestX i.val
  have hout_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf =
      fun c => ∑ u : Fin k, bxFin u * Bf u c := by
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
  have hbx_ne : bxFin ≠ 0 := by
    obtain ⟨t, ht, hne⟩ := hnzf
    intro h0; exact hne (congrFun h0 ⟨t, ht⟩)
  have hexact_all : ∀ y : Fin k → Int, y ≠ 0 → qform (gramMat Bf) bxFin ≤ qform (gramMat Bf) y := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨MUf, Df, hinvf, hgsf, hmin_bx⟩ := hminf hk2
      exact mkExactSVP32 hk2 hk32 hinvf hgsf hnzf hmin_bx
    · have hk_eq1 : k = 1 := by omega
      intro y hy_ne
      have hy0_ne : y ⟨0, by omega⟩ ≠ 0 := by
        intro h0; apply hy_ne; funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by omega); rwa [this]
      rw [qform_gramMat_eq_sqNorm, qform_gramMat_eq_sqNorm]
      unfold squaredNorm
      have hsum_single : ∀ f : Fin k → Int,
          (∑ r : Fin k, (∑ j : Fin k, f j * Bf j r) ^ 2) = (f ⟨0, by omega⟩ * Bf ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 := by
        intro f
        have h1 : ∀ x : Fin k, x = ⟨0, by omega⟩ := fun x => Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro b _ hb; exact (hb (h1 b)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; exact (hb (h1 b)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_single bxFin, hsum_single y]
      have hbx0_eq : bxFin ⟨0, by omega⟩ = 1 := hk1_bx hk_eq1
      rw [hbx0_eq, one_mul, mul_pow]
      have hy0_ge1 : 1 ≤ y ⟨0, by omega⟩ ^ 2 := by
        rcases lt_or_gt_of_ne hy0_ne with h | h <;> nlinarith
      exact le_mul_of_one_le_left (sq_nonneg _) hy0_ge1
  exact ⟨nonzero_of_sameRowLat hdet hlatf hbx_ne,
    inLattice_of_sameRowLat hlatf,
    hermite_bound_dim32 hk hkN hdet hlatf hexact_all⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
