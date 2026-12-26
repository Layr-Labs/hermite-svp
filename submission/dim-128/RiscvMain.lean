import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith1024

/-!
# Certified RV64IM Fixed-Point 2-Level `SlideDual-104` Hermite-SVP Solver (`dim-128`, `n ≤ 128`)

Certifies a track-tuned 3,523-instruction RV64IM binary tailored to `n = 128` with deterministic
(100%) worst-case guarantees:
- `W = 307486229705301831100649166135029313133379872454402` (`≈ 2^167.72 < 2^256`),
- `S = 12717536` bits (`0.0127 Gbits`, `1.52 MiB`) with per-cutoff widths `P = 640`,
  `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`, `FP_L_W = 20`,
- `gamma = 9562000 / 1000000` across all `1 ≤ k ≤ p ≤ 128`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz
open HermiteSVP.Gen.FPSlideDualCertsAll104

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 128

def cycleBound : Nat := 307486229705301831100649166135029313133379872454402

def spaceBound : Nat := 12717536

def gammaNumerator : Nat := 9562000

def gammaDenominator : Nat := 1000000

-- =====================================================================
-- 1. Track-Specific Progressive Hermite Quality Bound (`n = 128`)
-- =====================================================================

private theorem c2_track :
    (24 / 127 : ℝ) ^ SD_TOURS2 ≤ ((576 / 16129 : Rat) : ℝ) := by
  unfold SD_TOURS2
  norm_num

private theorem target_track :
    ∀ k, 1 ≤ k → k ≤ 128 →
      progBkzHermiteBoundSharp gammaBarRatCE106_9919 (99 / 100) k 32 SD_TOURS1 64 SD_TOURS2 ≤
        (gammaNumerator : ℝ) / (gammaDenominator : ℝ) :=
  target_fpsd64_of_c2 (N := 128) (a := gammaNumerator) (b := gammaDenominator)
    (by decide) (by decide) (225775 / 100000)
    (by unfold gammaDenominator; decide) (by unfold gammaNumerator gammaDenominator; norm_num)
    (by norm_num) (by norm_num)
    (by unfold gammaNumerator gammaDenominator gammaBarRatCE106_9919 gammaBarCENum106
          gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num)
    (by
      intro k hk65 hk128
      interval_cases k <;>
        norm_num [optP1Rat, optCTRat, optPot, optP64N, optP32N, optCTrans64,
          sharpC2Rat, sharpWeight, sharpW64, List.getD, SD_TOURS2])
    (by unfold gammaNumerator gammaDenominator; norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

-- =====================================================================
-- 2. Exact `getS` <-> `decodeSigned` Bridge, ABI Bounds & `FPSlideDualLayout`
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
  | zero => intro ptr; simp [getS, getU, decodeSigned]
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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 128) : riscvDimensionEntryBits p ≤ 48 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 32 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 128) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 128) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 1 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 10 := by decide
  have hlog : (10 : Nat).log2 = 3 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 14092 := by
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 128) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 128 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 128 * 128 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 128 * (128 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 128 * 128 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 128 * 1 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (14092 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 128 * 128 * FP_L_B + 128 * FP_L_BTMP +
      3 * 128 * FP_L_W + (128 * (128 - 1) / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 128 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 128 * 128 * FP_L_B + 128 * FP_L_BTMP +
        3 * 128 * FP_L_W + (128 * (128 - 1) / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (14092 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 1))) ≤ spaceBound := by
      unfold sdExtraWords sdDualFPWords fpEnumWords FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound
      decide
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
    unfold sdExtraWords sdDualFPWords fpEnumWords FP_MAX_Q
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
    lay with
    henum_ok := henum_ok
    henum_lt := henum_lt
  }
  have henumEnd_eq : elay.enumEnd = regions.scratch.1 + 8 * (lllWords + fpEnumWords) := by
    have h1 := elay.enumEnd_eq
    have h2 : elay.eb = regions.scratch.1 + 8 * lllWords := hsbEnd_eq
    rw [h1, h2]; ring
  have hsd_ok : BufOk regions elay.enumEnd sdExtraWords true := by
    have h := hall_scr_ok.sub (off := lllWords + fpEnumWords) (n := sdExtraWords) (by dsimp only [scrWords]; omega)
    rwa [← henumEnd_eq] at h
  have hsd_lt : elay.enumEnd + 8 * sdExtraWords < 2 ^ 63 := by
    rw [henumEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  exact ⟨hvalid, ⟨{
    elay with
    hsd_ok := hsd_ok
    hsd_lt := hsd_lt
  }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 3. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 128`
-- =====================================================================

private theorem cyFPLLL_mono {k1 k2 m1 m2 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyFPLLL k1 m1 ≤ cyFPLLL k2 m2 := by
  have hgram : cyFPGram k1 ≤ cyFPGram k2 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _) _
  have hchol : cyFPChol k1 ≤ cyFPChol k2 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hk
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  have hsr : cyFPSR k1 ≤ cyFPSR k2 := by
    have h1 : cyFPUpdb k1 ≤ cyFPUpdb k2 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have h2 : cyFPUpdm k1 ≤ cyFPUpdm k2 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    unfold cyFPSR; exact Nat.add_le_add_left (Nat.mul_le_mul hk (by omega)) _
  have hiter : cyIter k1 ≤ cyIter k2 := by
    have h1 : cyFPLdtmp k1 ≤ cyFPLdtmp k2 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have h2 : cyFPSttmp k1 ≤ cyFPSttmp k2 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have h3 : cyLov k1 ≤ cyLov k2 := by unfold cyLov; omega
    have h4 : cySwap k1 ≤ cySwap k2 := by unfold cySwap; have := Nat.mul_le_mul_right FP_L_B hk; omega
    have h5 : cyPass k1 ≤ cyPass k2 := by unfold cyPass; have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk; omega
    unfold cyIter; omega
  unfold cyFPLLL
  have hmul := Nat.mul_le_mul hm hiter
  omega

private theorem cyDbRowSwap_mono {k1 k2 : Nat} (hk : k1 ≤ k2) : cyDbRowSwap k1 ≤ cyDbRowSwap k2 := by
  unfold cyDbRowSwap; have := Nat.mul_le_mul_right FP_L_B hk; omega

private theorem cyDbRowAddmul_mono {k1 k2 : Nat} (hk : k1 ≤ k2) : cyDbRowAddmul k1 ≤ cyDbRowAddmul k2 := by
  unfold cyDbRowAddmul
  have := Nat.mul_le_mul_right (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) hk
  omega

private theorem cyDbRowAddmul128_mono {k1 k2 : Nat} (hk : k1 ≤ k2) :
    cyDbRowAddmul128 k1 ≤ cyDbRowAddmul128 k2 := by
  unfold cyDbRowAddmul128
  have := Nat.mul_le_mul_right (45 + cyBiAddmul128 FP_L_B) hk
  omega

private theorem cyEuclidPrimal128_mono_k {k1 k2 q Bu : Nat} (hk : k1 ≤ k2) :
    cyEuclidPrimal128 k1 q Bu ≤ cyEuclidPrimal128 k2 q Bu := by
  unfold cyEuclidPrimal128 cyEuclidPrimal128Step
  have hm := max_le_max (cyDbRowAddmul128_mono hk) (cyDbRowSwap_mono hk)
  have h1 := Nat.mul_le_mul_left (4 * Bu + 5) (show 20500 + max (cyDbRowAddmul128 k1) (cyDbRowSwap k1) ≤
    20500 + max (cyDbRowAddmul128 k2) (cyDbRowSwap k2) by omega)
  have h2 := Nat.mul_le_mul_left q (show 64 + (4 * Bu + 5) * (20500 + max (cyDbRowAddmul128 k1) (cyDbRowSwap k1)) ≤
    64 + (4 * Bu + 5) * (20500 + max (cyDbRowAddmul128 k2) (cyDbRowSwap k2)) by omega)
  omega

private theorem cyEuclidDual_mono_k {k1 k2 q Bu : Nat} (hk : k1 ≤ k2) :
    cyEuclidDual k1 q Bu ≤ cyEuclidDual k2 q Bu := by
  unfold cyEuclidDual cyEuclidDualRound cyEuclidDualRedStep
  have hs := cyDbRowSwap_mono hk
  have ha := cyDbRowAddmul_mono hk
  have h1 := Nat.mul_le_mul_left q (show 80 + cyDbRowAddmul k1 ≤ 80 + cyDbRowAddmul k2 by omega)
  have h2 := Nat.mul_le_mul_left Bu (show 66 + 15 * q + q * (80 + cyDbRowAddmul k1) ≤
    66 + 15 * q + q * (80 + cyDbRowAddmul k2) by omega)
  omega

private theorem cyDirectStep_mono_k {k1 k2 q m1 m2 BuP BuD nc : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyDirectStep k1 q m1 BuP BuD nc ≤ cyDirectStep k2 q m2 BuP BuD nc := by
  have hf := cyFPLLL_mono hk (show 2 * m1 + k1 ≤ 2 * m2 + k2 by omega)
  have hp : cyDirectStepPrimal k1 q m1 BuP nc ≤ cyDirectStepPrimal k2 q m2 BuP nc := by
    unfold cyDirectStepPrimal; have := cyEuclidPrimal128_mono_k (q := q) (Bu := BuP) hk; omega
  have hd : cyDirectStepDual k1 q m1 BuD nc ≤ cyDirectStepDual k2 q m2 BuD nc := by
    unfold cyDirectStepDual; have := cyEuclidDual_mono_k (q := q) (Bu := BuD) hk; omega
  exact max_le_max hp hd

private theorem cyLoopSplit_mono_cy {rem qSplit s1 s2 l1 l2 : Nat} (hs : s1 ≤ s2) (hl : l1 ≤ l2) :
    cyLoopSplit rem qSplit s1 l1 ≤ cyLoopSplit rem qSplit s2 l2 := by
  unfold cyLoopSplit
  have h1 := Nat.mul_le_mul_left (min rem (qSplit - 1)) (show 75 + s1 ≤ 75 + s2 by omega)
  have h2 := Nat.mul_le_mul_left (rem - min rem (qSplit - 1)) (show 75 + l1 ≤ 75 + l2 by omega)
  omega

private theorem cySDFrame_mono {k1 k2 maxS b1 qSplit m1 m2 BuP BuD f1 f3 s1 s2 l1 l2 ncP3 ncF rep : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hs : s1 ≤ s2) (hl : l1 ≤ l2) :
    cySDFrame k1 maxS b1 qSplit m1 BuP BuD f1 f3 s1 l1 ncP3 ncF rep ≤
      cySDFrame k2 maxS b1 qSplit m2 BuP BuD f1 f3 s2 l2 ncP3 ncF rep := by
  have hpass : cySDPass k1 maxS b1 qSplit m1 BuP BuD s1 l1 ncP3 ≤
      cySDPass k2 maxS b1 qSplit m2 BuP BuD s2 l2 ncP3 := by
    unfold cySDPass
    have h1 := cyLoopSplit_mono_cy (rem := maxS - 1 - b1) (qSplit := qSplit) hs hl
    have h2 := cyLoopSplit_mono_cy (rem := b1 - 1) (qSplit := qSplit) hs hl
    have h3 := cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncP3) hk hm
    omega
  have htail : cySDTail k1 maxS m1 BuP BuD ncF ≤ cySDTail k2 maxS m2 BuP BuD ncF := by
    unfold cySDTail
    have h1 := cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncF) hk hm
    omega
  have hmul3 := Nat.mul_le_mul_left (f3 + 1) hpass
  unfold cySDFrame
  split_ifs
  · omega
  · have hmul1 := Nat.mul_le_mul_left (f1 + 1)
      (show 40 + (f3 + 1) * cySDPass k1 maxS b1 qSplit m1 BuP BuD s1 l1 ncP3 + cySDTail k1 maxS m1 BuP BuD ncF ≤
        40 + (f3 + 1) * cySDPass k2 maxS b1 qSplit m2 BuP BuD s2 l2 ncP3 + cySDTail k2 maxS m2 BuP BuD ncF by omega)
    omega

private theorem cySlideLvl0_mono {k1 k2 q m1 m2 BuP BuD f1 nc rep : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl0 k1 q m1 BuP BuD f1 nc rep ≤ cySlideLvl0 k2 q m2 BuP BuD f1 nc rep := by
  unfold cySlideLvl0 cyDirectRun
  have h1 := cyDirectStep_mono_k (q := q) (BuP := BuP) (BuD := BuD) (nc := nc) hk hm
  split_ifs
  · omega
  · have h2 := Nat.mul_le_mul_left (f1 + 1) (show 40 + cyDirectStep k1 q m1 BuP BuD nc ≤
      40 + cyDirectStep k2 q m2 BuP BuD nc by omega)
    omega

private theorem cySlideLvl1_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc31 nc32 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1 k1 m1 BuP BuD f1 f3 nc31 nc32 ≤ cySlideLvl1 k2 m2 BuP BuD f1 f3 nc31 nc32 :=
  cySDFrame_mono hk hm (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm)

private theorem cySlideLvl1_0_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc31 nc32 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1_0 k1 m1 BuP BuD f1 f3 nc31 nc32 ≤ cySlideLvl1_0 k2 m2 BuP BuD f1 f3 nc31 nc32 := by
  unfold cySlideLvl1_0
  exact cySDFrame_mono hk hm (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm)

private theorem cySlideLvl2_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc31 nc32 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl2 k1 m1 BuP BuD f1 f3 nc31 nc32 ≤ cySlideLvl2 k2 m2 BuP BuD f1 f3 nc31 nc32 :=
  cySDFrame_mono hk hm
    (max_le_max (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm))
    (cySlideLvl1_mono hk hm)

private theorem cyLoopSplit_mono_rem {r1 r2 qSplit cyS cyL : Nat} (h : r1 ≤ r2) :
    cyLoopSplit r1 qSplit cyS cyL ≤ cyLoopSplit r2 qSplit cyS cyL := by
  unfold cyLoopSplit
  by_cases h1 : r1 ≤ qSplit - 1
  · by_cases h2 : r2 ≤ qSplit - 1
    · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
      simp only [Nat.sub_self, Nat.zero_mul, add_zero]
      exact Nat.mul_le_mul_right (75 + cyS) h
    · rw [Nat.min_eq_left h1, Nat.min_eq_right (by omega)]
      simp only [Nat.sub_self, Nat.zero_mul, add_zero]
      have hA : r1 * (75 + cyS) ≤ (qSplit - 1) * (75 + cyS) := Nat.mul_le_mul_right _ h1
      omega
  · have h2 : ¬ r2 ≤ qSplit - 1 := by omega
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have hsub : r1 - (qSplit - 1) ≤ r2 - (qSplit - 1) := by omega
    have h := Nat.mul_le_mul_right (75 + cyL) hsub
    omega

private theorem cyDirectStep_mono_nc {k q maxSwaps BuP BuD nc1 nc2 : Nat} (h : nc1 ≤ nc2) :
    cyDirectStep k q maxSwaps BuP BuD nc1 ≤ cyDirectStep k q maxSwaps BuP BuD nc2 := by
  have hnode : fpNodeUB nc1 ≤ fpNodeUB nc2 := fpNodeUB_mono h
  have hch : cyEn128Chernoff q (fpNodeUB nc1) ≤ cyEn128Chernoff q (fpNodeUB nc2) :=
    cyEn128Chernoff_mono (le_refl q) hnode
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max (by omega) (by omega)

private theorem cySDPass_mono_full {k1 k2 maxS1 maxS2 b1 qSplit m1 m2 BuP BuD s1 s2 l1 l2 ncP3 : Nat}
    (hk : k1 ≤ k2) (hms : maxS1 ≤ maxS2) (hm : m1 ≤ m2) (hs : s1 ≤ s2) (hl : l1 ≤ l2) :
    cySDPass k1 maxS1 b1 qSplit m1 BuP BuD s1 l1 ncP3 ≤
      cySDPass k2 maxS2 b1 qSplit m2 BuP BuD s2 l2 ncP3 := by
  unfold cySDPass
  have hloop1 : cyLoopSplit (maxS1 - 1 - b1) qSplit s1 l1 ≤
      cyLoopSplit (maxS2 - 1 - b1) qSplit s2 l2 := by
    refine (cyLoopSplit_mono_rem (r1 := maxS1 - 1 - b1) (r2 := maxS2 - 1 - b1)
      (qSplit := qSplit) (cyS := s1) (cyL := l1) (by omega)).trans ?_
    exact cyLoopSplit_mono_cy (rem := maxS2 - 1 - b1) (qSplit := qSplit) hs hl
  have hloop2 : cyLoopSplit (b1 - 1) qSplit s1 l1 ≤ cyLoopSplit (b1 - 1) qSplit s2 l2 :=
    cyLoopSplit_mono_cy (rem := b1 - 1) (qSplit := qSplit) hs hl
  have hdir1 := cyDirectStep_mono_q (k := k1) (maxSwaps := m1) (BuP := BuP) (BuD := BuD)
    (nc := ncP3) hms
  have hdir2 := cyDirectStep_mono_k (q := maxS2) (BuP := BuP) (BuD := BuD) (nc := ncP3) hk hm
  have hdir := hdir1.trans hdir2
  omega

private theorem cySDTail_mono_full {k1 k2 maxS1 maxS2 m1 m2 BuP BuD nc1 nc2 : Nat}
    (hk : k1 ≤ k2) (hms : maxS1 ≤ maxS2) (hm : m1 ≤ m2) (hnc : nc1 ≤ nc2) :
    cySDTail k1 maxS1 m1 BuP BuD nc1 ≤ cySDTail k2 maxS2 m2 BuP BuD nc2 := by
  unfold cySDTail cySDTrim
  have hdir1 := cyDirectStep_mono_q (k := k1) (maxSwaps := m1) (BuP := BuP) (BuD := BuD)
    (nc := nc1) hms
  have hdir2 := cyDirectStep_mono_nc (k := k1) (q := maxS2) (maxSwaps := m1) (BuP := BuP)
    (BuD := BuD) hnc
  have hdir3 := cyDirectStep_mono_k (q := maxS2) (BuP := BuP) (BuD := BuD) (nc := nc2) hk hm
  have hdir := (hdir1.trans hdir2).trans hdir3
  have htrim : maxS1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
      maxS2 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) :=
    Nat.mul_le_mul_right _ hms
  omega

private theorem cySDFrame_mono_full {k1 k2 maxS1 maxS2 b1 qSplit m1 m2 BuP BuD f1 f3
    s1 s2 l1 l2 ncP3 ncF1 ncF2 rep : Nat}
    (hk : k1 ≤ k2) (hms : maxS1 ≤ maxS2) (hm : m1 ≤ m2) (hs : s1 ≤ s2) (hl : l1 ≤ l2)
    (hnc : ncF1 ≤ ncF2) :
    cySDFrame k1 maxS1 b1 qSplit m1 BuP BuD f1 f3 s1 l1 ncP3 ncF1 rep ≤
      cySDFrame k2 maxS2 b1 qSplit m2 BuP BuD f1 f3 s2 l2 ncP3 ncF2 rep := by
  have hpass : cySDPass k1 maxS1 b1 qSplit m1 BuP BuD s1 l1 ncP3 ≤
      cySDPass k2 maxS2 b1 qSplit m2 BuP BuD s2 l2 ncP3 :=
    cySDPass_mono_full hk hms hm hs hl
  have htail : cySDTail k1 maxS1 m1 BuP BuD ncF1 ≤
      cySDTail k2 maxS2 m2 BuP BuD ncF2 :=
    cySDTail_mono_full hk hms hm hnc
  have hmul3 := Nat.mul_le_mul_left (f3 + 1) hpass
  unfold cySDFrame
  split_ifs
  · omega
  · have hmul1 := Nat.mul_le_mul_left (f1 + 1)
      (show 40 + (f3 + 1) * cySDPass k1 maxS1 b1 qSplit m1 BuP BuD s1 l1 ncP3 +
            cySDTail k1 maxS1 m1 BuP BuD ncF1 ≤
          40 + (f3 + 1) * cySDPass k2 maxS2 b1 qSplit m2 BuP BuD s2 l2 ncP3 +
            cySDTail k2 maxS2 m2 BuP BuD ncF2 by omega)
    omega

private theorem cySlideLvl2F_mono {k1 k2 maxS1 maxS2 m1 m2 BuP BuD f1 f3 nc31 nc32
    ncF1 ncF2 : Nat} (hk : k1 ≤ k2) (hms : maxS1 ≤ maxS2) (hm : m1 ≤ m2) (hnc : ncF1 ≤ ncF2) :
    cySlideLvl2F k1 maxS1 m1 BuP BuD f1 f3 nc31 nc32 ncF1 ≤
      cySlideLvl2F k2 maxS2 m2 BuP BuD f1 f3 nc31 nc32 ncF2 := by
  unfold cySlideLvl2F
  exact cySDFrame_mono_full hk hms hm
    (max_le_max (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm))
    (cySlideLvl1_mono hk hm) hnc

private theorem cyLvl0max_le_cyLvl1 {k m BuP BuD f1 f3 : Nat} :
    max (cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 0)
        (cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 0) ≤
      cySlideLvl1 k m BuP BuD f1 f3 nodeCapLLL31 nodeCapLLL32 := by
  have hnc : nodeCapLLL31 ≤ nodeCapLLL32 := by unfold nodeCapLLL31 nodeCapLLL32; decide
  have hd31_64 : cyDirectStep k 31 m BuP BuD nodeCapLLL31 ≤ cyDirectStep k 64 m BuP BuD nodeCapLLL32 :=
    (cyDirectStep_mono_q (k := k) (maxSwaps := m) (BuP := BuP) (BuD := BuD)
      (nc := nodeCapLLL31) (by decide : 31 ≤ 64)).trans
      (cyDirectStep_mono_nc (k := k) (q := 64) (maxSwaps := m) (BuP := BuP) (BuD := BuD) hnc)
  have hd32_64 : cyDirectStep k 32 m BuP BuD nodeCapLLL32 ≤ cyDirectStep k 64 m BuP BuD nodeCapLLL32 :=
    cyDirectStep_mono_q (k := k) (maxSwaps := m) (BuP := BuP) (BuD := BuD)
      (nc := nodeCapLLL32) (by decide : 32 ≤ 64)
  have hl0_31 : cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 0 =
      110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31 := by
    unfold cySlideLvl0 cyDirectRun; simp; omega
  have hl0_32 : cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 0 =
      110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32 := by
    unfold cySlideLvl0 cyDirectRun; simp; omega
  let cyS := cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 1
  let cyL := cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 1
  have hl1 : cySlideLvl1 k m BuP BuD f1 f3 nodeCapLLL31 nodeCapLLL32 =
      120 + (f1 + 1) * (40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
        cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32) := by
    unfold cySlideLvl1 cySDFrame
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, cyS, cyL]
  have hdpass : cyDirectStep k 64 m BuP BuD nodeCapLLL32 ≤
      cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 := by
    unfold cySDPass; omega
  have hinner : 40 + cyDirectStep k 64 m BuP BuD nodeCapLLL32 ≤
      40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
        cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32 := by
    have hge : cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 ≤
        (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 := by
      have := Nat.mul_le_mul_right (cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32) (show 1 ≤ f3 + 1 by omega)
      simpa using this
    omega
  have hmul : 40 + cyDirectStep k 64 m BuP BuD nodeCapLLL32 ≤
      (f1 + 1) * (40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
        cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32) := by
    have hge : 40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
        cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32 ≤
        (f1 + 1) * (40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
          cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32) := by
      have := Nat.mul_le_mul_right (40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
          cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32) (show 1 ≤ f1 + 1 by omega)
      simpa using this
    omega
  rw [hl0_31, hl0_32, hl1]
  set Y := (f1 + 1) * (40 + (f3 + 1) * cySDPass k 64 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
    cySDTail k 64 m BuP BuD FPSlideDualCerts32.nodeCap32) with hY
  have hmulY : 40 + cyDirectStep k 64 m BuP BuD nodeCapLLL32 ≤ Y := by
    simpa [hY] using hmul
  have hmax1 : max (110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31)
      (110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32) ≤
      110 + cyDirectStep k 64 m BuP BuD nodeCapLLL32 :=
    max_le (Nat.add_le_add_left hd31_64 110) (Nat.add_le_add_left hd32_64 110)
  have hstep : 110 + cyDirectStep k 64 m BuP BuD nodeCapLLL32 ≤ 120 + Y := by omega
  exact hmax1.trans hstep

private theorem cyLvl0max_le_cySDFrame {k m maxS BuP BuD f1 f3 : Nat} (hs : 33 ≤ maxS) :
    max (cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 0)
        (cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 0) ≤
      cySDFrame k maxS 32 31 m BuP BuD f1 f3
        (cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 1)
        (cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 1)
        nodeCapLLL32 FPSlideDualCerts32.nodeCap32 0 := by
  have hnc : nodeCapLLL31 ≤ nodeCapLLL32 := by unfold nodeCapLLL31 nodeCapLLL32; decide
  have hd31_max : cyDirectStep k 31 m BuP BuD nodeCapLLL31 ≤
      cyDirectStep k maxS m BuP BuD nodeCapLLL32 :=
    (cyDirectStep_mono_q (k := k) (maxSwaps := m) (BuP := BuP) (BuD := BuD)
      (nc := nodeCapLLL31) (by omega)).trans
      (cyDirectStep_mono_nc (k := k) (q := maxS) (maxSwaps := m) (BuP := BuP) (BuD := BuD) hnc)
  have hd32_max : cyDirectStep k 32 m BuP BuD nodeCapLLL32 ≤
      cyDirectStep k maxS m BuP BuD nodeCapLLL32 :=
    cyDirectStep_mono_q (k := k) (maxSwaps := m) (BuP := BuP) (BuD := BuD)
      (nc := nodeCapLLL32) (by omega)
  have hl0_31 : cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 0 =
      110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31 := by
    unfold cySlideLvl0 cyDirectRun; simp; omega
  have hl0_32 : cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 0 =
      110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32 := by
    unfold cySlideLvl0 cyDirectRun; simp; omega
  let cyS := cySlideLvl0 k 31 m BuP BuD f1 nodeCapLLL31 1
  let cyL := cySlideLvl0 k 32 m BuP BuD f1 nodeCapLLL32 1
  have hl1 : cySDFrame k maxS 32 31 m BuP BuD f1 f3 cyS cyL nodeCapLLL32
        FPSlideDualCerts32.nodeCap32 0 =
      120 + (f3 + 1) * cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
        cySDTail k maxS m BuP BuD FPSlideDualCerts32.nodeCap32 := by
    unfold cySDFrame
    simp only [↓reduceIte, cyS, cyL]
  have hdpass : cyDirectStep k maxS m BuP BuD nodeCapLLL32 ≤
      cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 := by
    unfold cySDPass; omega
  have hmax1 : max (110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31)
      (110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32) ≤
      110 + cyDirectStep k maxS m BuP BuD nodeCapLLL32 :=
    max_le (Nat.add_le_add_left hd31_max 110) (Nat.add_le_add_left hd32_max 110)
  have hmul := Nat.mul_le_mul_right (cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32)
    (show 1 ≤ f3 + 1 by omega)
  rw [hl0_31, hl0_32]
  change max (110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31)
        (110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32) ≤
      cySDFrame k maxS 32 31 m BuP BuD f1 f3 cyS cyL nodeCapLLL32
        FPSlideDualCerts32.nodeCap32 0
  rw [hl1]
  have hPle : cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 ≤
      (f3 + 1) * cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 := by
    simpa using hmul
  calc max (110 + cyDirectStep k 31 m BuP BuD nodeCapLLL31)
        (110 + cyDirectStep k 32 m BuP BuD nodeCapLLL32)
      ≤ 110 + cyDirectStep k maxS m BuP BuD nodeCapLLL32 := hmax1
    _ ≤ 110 + cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 :=
        Nat.add_le_add_left hdpass 110
    _ ≤ 120 + cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 :=
        Nat.add_le_add_right (by decide) _
    _ ≤ 120 + (f3 + 1) * cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 :=
        Nat.add_le_add_left hPle 120
    _ ≤ 120 + (f3 + 1) * cySDPass k maxS 32 31 m BuP BuD cyS cyL nodeCapLLL32 +
          cySDTail k maxS m BuP BuD FPSlideDualCerts32.nodeCap32 := Nat.le_add_right _ _

private theorem cySlideLvl1_le_cySlideLvl2F {k maxS m BuP BuD f1 f3 nc31 nc32 ncF : Nat} :
    cySlideLvl1 k m BuP BuD f1 f3 nc31 nc32 ≤
      cySlideLvl2F k maxS m BuP BuD f1 f3 nc31 nc32 ncF := by
  let cySm := max (cySlideLvl0 k 31 m BuP BuD f1 nc31 1)
                  (cySlideLvl0 k 32 m BuP BuD f1 nc32 1)
  let cyLg := cySlideLvl1 k m BuP BuD f1 f3 nc31 nc32
  have hpass : cySlideLvl1 k m BuP BuD f1 f3 nc31 nc32 ≤
      cySDPass k maxS 64 32 m BuP BuD cySm cyLg nodeCapP3_L2 := by
    unfold cySDPass; dsimp only [cySm, cyLg]; omega
  have hmul : cySlideLvl1 k m BuP BuD f1 f3 nc31 nc32 ≤
      (f3 + 1) * cySDPass k maxS 64 32 m BuP BuD cySm cyLg nodeCapP3_L2 := by
    have hge : cySDPass k maxS 64 32 m BuP BuD cySm cyLg nodeCapP3_L2 ≤
        (f3 + 1) * cySDPass k maxS 64 32 m BuP BuD cySm cyLg nodeCapP3_L2 := by
      have := Nat.mul_le_mul_right (cySDPass k maxS 64 32 m BuP BuD cySm cyLg nodeCapP3_L2)
        (show 1 ≤ f3 + 1 by omega)
      simpa using this
    exact hpass.trans hge
  unfold cySlideLvl2F cySDFrame
  simp only [↓reduceIte]
  dsimp only [cySm, cyLg] at hmul ⊢
  omega

private theorem cyStageBPos_mono {k1 k2 pos m1 m2 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hpos : pos < k1 - 1) :
    cyStageBPos k1 pos m1 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 ≤
      cyStageBPos k2 pos m2 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 := by
  have hw : min (pos + 64) k1 - pos ≤ min (pos + 64) k2 - pos := by omega
  have hw64 : min (pos + 64) k2 - pos ≤ 64 := by
    have hle := min_le_left (pos + 64) k2; omega
  have hw1_64 : min (pos + 64) k1 - pos ≤ 64 := le_trans hw hw64
  by_cases hA : min (pos + 64) k1 - pos ≤ 32
  · have hA64 : min (pos + 64) k1 - pos ≤ 64 := le_trans hA (by decide)
    by_cases hB : min (pos + 64) k2 - pos ≤ 32
    · have hB64 : min (pos + 64) k2 - pos ≤ 64 := le_trans hB (by decide)
      simp only [cyStageBPos, if_pos hA, if_pos hA64, if_pos hB, if_pos hB64]
      exact Nat.add_le_add_left
        (max_le_max
          (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 31) (m1 := m1) (m2 := m2)
            (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL31) (rep := 0) hk hm)
          (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 32) (m1 := m1) (m2 := m2)
            (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL32) (rep := 0) hk hm)) 48
    · have hB64 : min (pos + 64) k2 - pos ≤ 64 := hw64
      simp only [cyStageBPos, if_pos hA, if_pos hA64, if_neg hB, if_pos hB64]
      have hbase := max_le_max
        (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 31) (m1 := m1) (m2 := m2)
          (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL31) (rep := 0) hk hm)
        (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 32) (m1 := m1) (m2 := m2)
          (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL32) (rep := 0) hk hm)
      have hcross := cyLvl0max_le_cySDFrame (k := k2) (m := m2)
        (maxS := min (pos + 64) k2 - pos) (BuP := 67) (BuD := 13)
        (f1 := sdFuel1) (f3 := sdFuel3) (by omega)
      exact Nat.add_le_add_left (hbase.trans hcross) 48
  · have hA64 : min (pos + 64) k1 - pos ≤ 64 := hw1_64
    have hBnot32 : ¬ min (pos + 64) k2 - pos ≤ 32 := by omega
    have hB64 : min (pos + 64) k2 - pos ≤ 64 := hw64
    simp only [cyStageBPos, if_neg hA, if_pos hA64, if_neg hBnot32, if_pos hB64]
    exact Nat.add_le_add_left
      (cySDFrame_mono_full (k1 := k1) (k2 := k2)
        (maxS1 := min (pos + 64) k1 - pos) (maxS2 := min (pos + 64) k2 - pos)
        (b1 := 32) (qSplit := 31) (m1 := m1) (m2 := m2)
        (BuP := 67) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
        (s1 := cySlideLvl0 k1 31 m1 67 13 sdFuel1 nodeCapLLL31 1)
        (s2 := cySlideLvl0 k2 31 m2 67 13 sdFuel1 nodeCapLLL31 1)
        (l1 := cySlideLvl0 k1 32 m1 67 13 sdFuel1 nodeCapLLL32 1)
        (l2 := cySlideLvl0 k2 32 m2 67 13 sdFuel1 nodeCapLLL32 1)
        (ncP3 := nodeCapLLL32) (ncF1 := FPSlideDualCerts32.nodeCap32)
        (ncF2 := FPSlideDualCerts32.nodeCap32) (rep := 0)
        hk hw hm
        (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 31) (m1 := m1) (m2 := m2)
          (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL31) (rep := 1) hk hm)
        (cySlideLvl0_mono (k1 := k1) (k2 := k2) (q := 32) (m1 := m1) (m2 := m2)
          (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL32) (rep := 1) hk hm)
        le_rfl) 48

private def msTrack : Nat := 83 * (1160 * (128 * (128 - 1) / 2))

private def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

private theorem sum_range_eq_sumRange (n : Nat) (f : Nat → Nat) :
    (∑ i ∈ Finset.range n, f i) = sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rfl

private def cyStageBTourExact : Nat :=
  44 + sumRange (128 - 1) (fun pos =>
    cyStageBPos 128 pos msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32)

private theorem cyStageBTourExact_eq :
    cyStageBTour 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 =
      cyStageBTourExact := by
  unfold cyStageBTour cyStageBTourExact
  rw [sum_range_eq_sumRange]

private theorem cyFPLLL_T_eq :
    cyFPLLL 128 (2 * msTrack + 128) = 1816756493689422781 := by decide

private theorem cyDS_T_31_eq :
    cyDirectStep 128 31 msTrack 67 13 nodeCapLLL31 = 4212031807984001816756494362511566 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_32_eq :
    cyDirectStep 128 32 msTrack 67 13 nodeCapLLL32 = 221626603590392001816756494384151567 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_64_32_eq :
    cyDirectStep 128 64 msTrack 67 13 nodeCapLLL32 = 289304872552696001816756496717267452 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_64_nc32_eq :
    cyDirectStep 128 64 msTrack 67 13 FPSlideDualCerts32.nodeCap32 = 12327165044178691648479158017911167703483671 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_104_p3_eq :
    cyDirectStep 128 104 msTrack 67 13 nodeCapP3_L2 = 34492869811400000000000000000000000001816756506234419852 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_104_nc64_eq :
    cyDirectStep 128 104 msTrack 67 13 FPSlideDualCertsAll104.nodeCap64 = 2800533865430265908260026060180875991412106538319327382794303352272 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyL0_T_31_0_eq :
    cySlideLvl0 128 31 msTrack 67 13 sdFuel1 nodeCapLLL31 0 = 4212031807984001816756494362511676 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_31_eq]; decide

private theorem cyL0_T_32_0_eq :
    cySlideLvl0 128 32 msTrack 67 13 sdFuel1 nodeCapLLL32 0 = 221626603590392001816756494384151677 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_32_eq]; decide

private theorem cyL0_T_31_1_eq :
    cySlideLvl0 128 31 msTrack 67 13 sdFuel1 nodeCapLLL31 1 = 651285418309526280915972940803357077820 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_31_eq]; decide

private theorem cyL0_T_32_1_eq :
    cySlideLvl0 128 32 msTrack 67 13 sdFuel1 nodeCapLLL32 1 = 34269013580164363280915972944149442232445 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_32_eq]; decide

private theorem cyL1_T_eq :
    cySlideLvl1 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 = 10178761968399543698663436777189014594140387528944495 := by
  unfold cySlideLvl1 cySDFrame cySDPass cySDTail
  rw [cyL0_T_31_1_eq, cyL0_T_32_1_eq, cyDS_T_64_32_eq, cyDS_T_64_nc32_eq]
  decide

private theorem cyL1_0_T_eq :
    cySlideLvl1_0 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 = 65828695026027768463466042213025155014650849095 := by
  unfold cySlideLvl1_0 cySDFrame cySDPass cySDTail
  rw [cyL0_T_31_1_eq, cyL0_T_32_1_eq, cyDS_T_64_32_eq, cyDS_T_64_nc32_eq]
  decide

private theorem cyL2_T_eq :
    cySlideLvl2 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 = 2800550059329030806061270107976394914026014598284990473488727312926 := by
  unfold cySlideLvl2 cySDFrame cySDPass cySDTail
  rw [cyL0_T_31_1_eq, cyL0_T_32_1_eq, cyL1_T_eq, cyDS_T_104_p3_eq, cyDS_T_104_nc64_eq]
  decide

private def cySDMainTrackUpper : Nat :=
  cySDPrologue + cySDIn 128 1 + (6 + cyFPLLL 128 (2 * msTrack + 128)) +
  (16 + max (max (cySlideLvl0 128 31 msTrack 67 13 sdFuel1 nodeCapLLL31 0)
                 (cySlideLvl0 128 32 msTrack 67 13 sdFuel1 nodeCapLLL32 0))
            (cySlideLvl1_0 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32)) +
  cySDOut 128 1 + 5

private def cySDMainTrackExact : Nat :=
  cySDPrologue + cySDIn 128 1 + (6 + cyFPLLL 128 (2 * msTrack + 128)) +
  (84 + SD_TOURS1 * cyStageATour 128 msTrack 67 13 nodeCapLLL32
      + SD_TOURS2 * cyStageBTourExact) +
  cySDOut 128 1 + 5

private theorem cySDMainTrackUpper_le : cySDMainTrackUpper + 1 ≤ cycleBound := by
  unfold cySDMainTrackUpper
  rw [cyFPLLL_T_eq, cyL0_T_31_0_eq, cyL0_T_32_0_eq, cyL1_0_T_eq]
  decide

private theorem cySDMainTrackExact_le : cySDMainTrackExact + 1 ≤ cycleBound := by
  unfold cySDMainTrackExact cyStageATour cyStageBTourExact
  rw [cyFPLLL_T_eq, cyDS_T_32_eq]
  decide

private theorem cySDIn_mono {k1 k2 in1 in2 : Nat} (hk : k1 ≤ k2) (hi : in1 ≤ in2) :
    cySDIn k1 in1 ≤ cySDIn k2 in2 := by
  unfold cySDIn
  have hm : max in1 FP_L_B ≤ max in2 FP_L_B := max_le_max_right _ hi
  have h1 := Nat.mul_le_mul hk (show 30 + (7 + 9 * max in1 FP_L_B) ≤ 30 + (7 + 9 * max in2 FP_L_B) by omega)
  have h2 := Nat.mul_le_mul hk (show 15 + k1 * (30 + (7 + 9 * max in1 FP_L_B)) ≤
    15 + k2 * (30 + (7 + 9 * max in2 FP_L_B)) by omega)
  omega

private theorem cySDOut_mono {k1 k2 o1 o2 : Nat} (hk : k1 ≤ k2) (ho : o1 ≤ o2) :
    cySDOut k1 o1 ≤ cySDOut k2 o2 := by
  unfold cySDOut
  have hm : max FP_L_B o1 ≤ max FP_L_B o2 := max_le_max_left _ ho
  have h1 := Nat.mul_le_mul hk (show 28 + (7 + 9 * max FP_L_B o1) ≤ 28 + (7 + 9 * max FP_L_B o2) by omega)
  omega

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 128) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 + 1 ≤ cycleBound := by
  have hkN : k ≤ 128 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 1 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 128 * (128 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 83 * (1160 * (k * (k - 1) / 2)) ≤ msTrack := by unfold msTrack; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (83 * (1160 * (k * (k - 1) / 2))) + k ≤ 2 * msTrack + 128 by omega)
  have hl0a := cySlideLvl0_mono (q := 31) (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL31) (rep := 0) hkN hms
  have hl0b := cySlideLvl0_mono (q := 32) (BuP := 67) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL32) (rep := 0) hkN hms
  have hl1 := cySlideLvl1_0_mono (BuP := 67) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
    (nc31 := nodeCapLLL31) (nc32 := nodeCapLLL32) hkN hms
  have hl2 := cySlideLvl2_mono (BuP := 67) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
    (nc31 := nodeCapLLL31) (nc32 := nodeCapLLL32) hkN hms
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (83 * (1160 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 128 1 + (6 + cyFPLLL 128 (2 * msTrack + 128)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  by_cases hk64 : k ≤ 64
  · have hmid : (if k ≤ 32 then
          max (cySlideLvl0 k 31 (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 nodeCapLLL31 0)
              (cySlideLvl0 k 32 (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 nodeCapLLL32 0)
        else
          cySlideLvl1_0 k (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32) ≤
        max (max (cySlideLvl0 128 31 msTrack 67 13 sdFuel1 nodeCapLLL31 0)
                 (cySlideLvl0 128 32 msTrack 67 13 sdFuel1 nodeCapLLL32 0))
            (cySlideLvl1_0 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32) := by
      by_cases hk32 : k ≤ 32
      · simp only [if_pos hk32]
        exact (max_le_max hl0a hl0b).trans (le_max_left _ _)
      · simp only [if_neg hk32]
        exact hl1.trans (le_max_right _ _)
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 ≤ cySDMainTrackUpper := by
      unfold cySDMain cySDCore cySDMainTrackUpper
      rw [ite_eq_left hk64]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMainTrackUpper_le
  · have hkGt : 64 < k := by omega
    have hsA : cyStageATour k (83 * (1160 * (k * (k - 1) / 2))) 67 13 nodeCapLLL32 ≤
        cyStageATour 128 msTrack 67 13 nodeCapLLL32 := by
      unfold cyStageATour
      have hd := cyDirectStep_mono_k (q := 32) (BuP := 67) (BuD := 13) (nc := nodeCapLLL32) hkN hms
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hd 48)) 44
    have hsB : cyStageBTour k (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 ≤
        cyStageBTourExact := by
      have hle128 : cyStageBTour k (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 ≤
          cyStageBTour 128 msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 := by
        unfold cyStageBTour
        have hterm : (∑ pos ∈ Finset.range (k - 1),
              cyStageBPos k pos (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32) ≤
            (∑ pos ∈ Finset.range (k - 1),
              cyStageBPos 128 pos msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32) :=
          Finset.sum_le_sum fun pos hp =>
            cyStageBPos_mono hkN hms (Finset.mem_range.mp hp)
        have hsub : Finset.range (k - 1) ⊆ Finset.range (128 - 1) := by
          intro pos hp
          simp only [Finset.mem_range] at hp ⊢
          omega
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun pos => cyStageBPos 128 pos msTrack 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32)
          (fun _ _ _ => Nat.zero_le _)
        exact Nat.add_le_add_left (hterm.trans hsum) 44
      rw [cyStageBTourExact_eq] at hle128
      exact hle128
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 ≤ cySDMainTrackExact := by
      unfold cySDMain cySDCore cySDMainTrackExact
      rw [ite_eq_right hk64]
      exact Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add hpre
            (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left SD_TOURS1 hsA) 84)
              (Nat.mul_le_mul_left SD_TOURS2 hsB)))
          hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMainTrackExact_le

-- =====================================================================
-- 4. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

private theorem image_eq_gen : image = Gen.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_gen]
  refine ⟨by unfold SupportedDimension n; decide,
    by simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; decide, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hkN : k ≤ 128 := hkp.trans hpn
  have hk1024 : k ≤ 1024 := by omega
  obtain ⟨hvalid, dlay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkFPSlideDualLayout hk hkp hpn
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
  have hrows0_r0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits : riscvDimensionEntryBits p ≤ 48 := entryBits_le_max hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 48) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 48 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 48 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        have h' := Nat.cast_le (α := ℚ).mpr hmag.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 7 := by
      have : k ≤ 2 ^ 7 := by omega
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 48) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 96 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 103 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams1024.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 103 ≤ 311))
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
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
      have h2 := Int.ofNat_lt.mpr h1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h2
    exact decodeSigned_signedLimb hin_pos _ (abs_lt.mp hmag).1.le (abs_lt.mp hmag).2
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hlat_out, hk1_res, hsmall_res, hbig_res⟩ :=
    run_fpsd_core dlay fpParams1024 B0 hdet0 hrows0_M0
      (fun hk2 => hadamard_lllPhi_bound1024 B0 hdet0 hk2 hrows0_M0)
      (fun hk2 => mkSDCtrlArith1024 B0 hk2 hkN hkN hdet0 hrows0_r0)
      (s0 := s0)
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hhsv : HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) :=
    fpsd_hermiteShortVector_of_progBound (N := 128) hk hkN (by decide)
      (by unfold gammaDenominator; decide) (by unfold gammaNumerator gammaDenominator; norm_num)
      target_track basis hdet (by unfold fpParams1024; norm_num)
      hlat_out hk1_res hsmall_res
      (fun hgt => let ⟨R_lll, R_mid, h1, h2, _, _, h3, h4, h5⟩ := hbig_res hgt; ⟨R_lll, R_mid, h1, h2, h3, h4, h5⟩)
  have hout_fit : ∀ c : Fin k,
      -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ R_out ⟨0, dlay.hk1⟩ c ∧
      R_out ⟨0, dlay.hk1⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := fun c => by
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhsv.2.2 c
    have habs : |R_out ⟨0, dlay.hk1⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]
      have h' := Int.ofNat_lt.mpr hfits
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, r_out, hfetch, hx5, hx10, hout_f⟩ :=
    run_sd_out_and_halt dlay R_out hout_fit hpc_out hregs_out hst_out hB_out
  have hcy_eq :
      cySDCore k (inputLimbs p) (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 := by
    unfold cySDMain; exact (Nat.add_assoc _ _ _).symm
  have rMain := r_core.thenDo r_out
  have he83 : fpParams1024.e_half = 83 := rfl
  rw [he83, hcy_eq] at rMain
  have hcy := cySDMain_le_cycleBound hk hkp hpn
  have hhalt := rMain.halt_success (W := cycleBound) hcy hcy hfetch hx5 hx10
  refine ⟨hhalt.1, ?_, hhalt.2.2⟩
  change HermiteShortVector gammaNumerator gammaDenominator basis
    (riscvDimensionOutput p k gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
  rw [hhalt.2.1]
  have hout_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf = R_out ⟨0, hk⟩ := by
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
    exact congrArg (fun a => sf.getMem (BitVec.ofNat 64 a)) (by ring)
  rw [hout_eq]
  exact hhsv

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
