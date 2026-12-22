import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith1024

/-!
# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Hermite-SVP Solver (`dim-704`, `n ≤ 704`)

Certifies the identical 2,874-instruction RV64IM binary from `dim-1024` (`32aa1cfc`) tightened
to `n = 704` with deterministic (100%) worst-case guarantees:
- `W = 52492871983415935889200425067350743875103142694399815421825741861216829461942` (`≈ 2^254.86 < 2^256`),
- `S = 1517473984` bits (`1.5175 Gbits`, `180.90 MiB`),
- `gamma = 11669 / 1` across all `1 ≤ k ≤ p ≤ 704`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 704

def cycleBound : Nat := 52492871983415935889200425067350743875103142694399815421825741861216829461942

def spaceBound : Nat := 1517473984

def gammaNumerator : Nat := 11669

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-Specific Progressive Hermite Quality Bound (`n = 704`)
-- =====================================================================

private theorem c2_track :
    (1 - 1 / (bkzNGS 704 96 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 100000000 : Rat) : ℝ) := by
  have hN : bkzNGS 704 96 = 15 := by decide
  rw [hN]; unfold SD_TOURS2
  exact cT_cert_log (N := 15) (T := 280) (by decide) (rLog := 689 / 10000) (cT_hi := 1 / 100000000)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

private theorem target_track :
    ∀ k, 1 ≤ k → k ≤ 704 →
      progBkzHermiteBound gammaBarRatCE96_9919 (99 / 100) k 30 SD_TOURS1 96 SD_TOURS2 ≤
        (gammaNumerator : ℝ) / (gammaDenominator : ℝ) :=
  target_fpsd96_of_c2 (N := 704) (a := gammaNumerator) (b := gammaDenominator)
    (by decide) (by decide) (1 / 100000000) (9364664 / 1000000)
    (by unfold gammaDenominator; decide) (by unfold gammaNumerator gammaDenominator; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold gammaNumerator gammaDenominator gammaBarRatCE96_9919 gammaBarCENum96; norm_num)
    c2_track (by norm_num) (by norm_num)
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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 704) : riscvDimensionEntryBits p ≤ 192 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 176 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 704) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 4 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 704) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 4 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 11669 := by decide
  have hlog : (11669 : Nat).log2 = 13 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 11496 := by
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 704) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 704 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 704 * 704 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 704 * 703 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 704 * 704 * 4 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 704 * 4 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (11496 + 8 * (1 + 704 * 704 * 4) + 8 * (704 * 4)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 704 * 704 * FP_L_B + 704 * FP_L_BTMP +
      3 * 704 * FP_L_W + (704 * 703 / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 704 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 704 * 704 * FP_L_B + 704 * FP_L_BTMP +
        3 * 704 * FP_L_W + (704 * 703 / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (11496 + 8 * (1 + 704 * 704 * 4) + 8 * (704 * 4))) ≤ spaceBound := by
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
-- 3. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 704`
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

private theorem cyEuclidPrimal_mono_k {k1 k2 q Bu : Nat} (hk : k1 ≤ k2) :
    cyEuclidPrimal k1 q Bu ≤ cyEuclidPrimal k2 q Bu := by
  unfold cyEuclidPrimal cyEuclidPrimalStep
  have hm := max_le_max (cyDbRowAddmul_mono hk) (cyDbRowSwap_mono hk)
  have h1 := Nat.mul_le_mul_left (4 * Bu + 5) (show 50 + max (cyDbRowAddmul k1) (cyDbRowSwap k1) ≤
    50 + max (cyDbRowAddmul k2) (cyDbRowSwap k2) by omega)
  have h2 := Nat.mul_le_mul_left q (show 64 + (4 * Bu + 5) * (50 + max (cyDbRowAddmul k1) (cyDbRowSwap k1)) ≤
    64 + (4 * Bu + 5) * (50 + max (cyDbRowAddmul k2) (cyDbRowSwap k2)) by omega)
  omega

private theorem cyEuclidDual_mono_k {k1 k2 q Bu : Nat} (hk : k1 ≤ k2) :
    cyEuclidDual k1 q Bu ≤ cyEuclidDual k2 q Bu := by
  unfold cyEuclidDual cyEuclidDualRound cyEuclidDualRedStep
  have hs := cyDbRowSwap_mono hk
  have ha := cyDbRowAddmul_mono hk
  have h1 := Nat.mul_le_mul_left q (show 76 + cyDbRowAddmul k1 ≤ 76 + cyDbRowAddmul k2 by omega)
  have h2 := Nat.mul_le_mul_left Bu (show 60 + 15 * q + q * (76 + cyDbRowAddmul k1) ≤
    60 + 15 * q + q * (76 + cyDbRowAddmul k2) by omega)
  omega

private theorem cyDirectStep_mono_k {k1 k2 q m1 m2 BuP BuD nc : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyDirectStep k1 q m1 BuP BuD nc ≤ cyDirectStep k2 q m2 BuP BuD nc := by
  have hf := cyFPLLL_mono hk (show 2 * m1 + k1 ≤ 2 * m2 + k2 by omega)
  have hp : cyDirectStepPrimal k1 q m1 BuP nc ≤ cyDirectStepPrimal k2 q m2 BuP nc := by
    unfold cyDirectStepPrimal; have := cyEuclidPrimal_mono_k (q := q) (Bu := BuP) hk; omega
  have hd : cyDirectStepDual k1 q m1 BuD nc ≤ cyDirectStepDual k2 q m2 BuD nc := by
    unfold cyDirectStepDual; have := cyEuclidDual_mono_k (q := q) (Bu := BuD) hk; omega
  exact max_le_max hp hd

private theorem cySDFrame_mono {k1 k2 maxS m1 m2 BuP BuD f1 f3 c1 c2 ncP3 ncF rep : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hc : c1 ≤ c2) :
    cySDFrame k1 maxS m1 BuP BuD f1 f3 c1 ncP3 ncF rep ≤
      cySDFrame k2 maxS m2 BuP BuD f1 f3 c2 ncP3 ncF rep := by
  have hpass : cySDPass k1 maxS m1 BuP BuD c1 ncP3 ≤ cySDPass k2 maxS m2 BuP BuD c2 ncP3 := by
    unfold cySDPass
    have h1 := Nat.mul_le_mul_left maxS (show 70 + c1 ≤ 70 + c2 by omega)
    have h2 := cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncP3) hk hm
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
      (show 40 + (f3 + 1) * cySDPass k1 maxS m1 BuP BuD c1 ncP3 + cySDTail k1 maxS m1 BuP BuD ncF ≤
        40 + (f3 + 1) * cySDPass k2 maxS m2 BuP BuD c2 ncP3 + cySDTail k2 maxS m2 BuP BuD ncF by omega)
    omega

private theorem cySlideLvl0_mono {k1 k2 m1 m2 BuP BuD f1 nc30 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl0 k1 m1 BuP BuD f1 nc30 ≤ cySlideLvl0 k2 m2 BuP BuD f1 nc30 := by
  unfold cySlideLvl0 cyDirectRun
  have h1 := cyDirectStep_mono_k (q := 30) (BuP := BuP) (BuD := BuD) (nc := nc30) hk hm
  have h2 := Nat.mul_le_mul_left (f1 + 1) (show 35 + cyDirectStep k1 30 m1 BuP BuD nc30 ≤
    35 + cyDirectStep k2 30 m2 BuP BuD nc30 by omega)
  omega

private theorem cySlideLvl1_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc30 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1 k1 m1 BuP BuD f1 f3 nc30 ≤ cySlideLvl1 k2 m2 BuP BuD f1 f3 nc30 :=
  cySDFrame_mono hk hm (cySlideLvl0_mono hk hm)

private theorem cySlideLvl2_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc30 nc37 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl2 k1 m1 BuP BuD f1 f3 nc30 nc37 ≤ cySlideLvl2 k2 m2 BuP BuD f1 f3 nc30 nc37 :=
  cySDFrame_mono hk hm (max_le_max (cySlideLvl0_mono hk hm) (cySlideLvl1_mono hk hm))

private def cyStageBTourExact (k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 : Nat) : Nat :=
  44 + (k - 60) * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37)
     + 30 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc30)
     + 29 * (48 + cySlideLvl0 k maxSwaps BuP BuD fuel1 nc30)

private theorem cyStageBTour_eq_exact {k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 : Nat} (hk : 96 < k) :
    cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 =
      cyStageBTourExact k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 := by
  unfold cyStageBTour cyStageBTourExact
  rw [← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 60) (by omega : k - 60 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 60 ≤ k - 30) (by omega : k - 30 ≤ k - 1)]
  have hs2 : ∑ pos ∈ Finset.Ico 0 (k - 60),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 =
      (k - 60) * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37) := by
    calc _ = ∑ _pos ∈ Finset.Ico 0 (k - 60), (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have hlt := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 96) k - pos ≤ 30)),
                ite_eq_right (by omega : ¬(min (pos + 96) k - pos ≤ 60))]
      _ = (k - 60) * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc30 nc37) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  have hs1 : ∑ pos ∈ Finset.Ico (k - 60) (k - 30),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 =
      30 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc30) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 60) (k - 30), (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc30) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 96) k - pos ≤ 30)),
                ite_eq_left (by omega : min (pos + 96) k - pos ≤ 60)]
      _ = 30 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc30) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 30 - (k - 60) = 30 by omega, smul_eq_mul]
  have hs0 : ∑ pos ∈ Finset.Ico (k - 30) (k - 1),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc30 nc37 =
      29 * (48 + cySlideLvl0 k maxSwaps BuP BuD fuel1 nc30) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 30) (k - 1), (48 + cySlideLvl0 k maxSwaps BuP BuD fuel1 nc30) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_left (by omega : min (pos + 96) k - pos ≤ 30)]
      _ = 29 * (48 + cySlideLvl0 k maxSwaps BuP BuD fuel1 nc30) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 1 - (k - 30) = 29 by omega, smul_eq_mul]
  rw [hs2, hs1, hs0]; omega

private def cySDMain96Upper : Nat :=
  let k := 96
  let ms := 83 * (1160 * (k * (k - 1) / 2))
  cySDPrologue + cySDIn k 4 + (6 + cyFPLLL k (2 * ms + k)) +
  (16 + max (cySlideLvl0 k ms 62 13 sdFuel1 nodeCapLLL30)
            (max (cySlideLvl1 k ms 62 13 sdFuel1 sdFuel3 nodeCapLLL30)
                 (cySlideLvl2 k ms 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37))) +
  cySDOut k 4 + 5

private def cySDMainTrackExact : Nat :=
  let k := 704
  let ms := 83 * (1160 * (k * (k - 1) / 2))
  cySDPrologue + cySDIn k 4 + (6 + cyFPLLL k (2 * ms + k)) +
  (80 + SD_TOURS1 * cyStageATour k ms 62 13 nodeCapLLL30
      + SD_TOURS2 * cyStageBTourExact k ms 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37) +
  cySDOut k 4 + 5

private theorem cySDMain96Upper_le : cySDMain96Upper + 1 ≤ cycleBound := by decide

private theorem cySDMainTrackExact_le : cySDMainTrackExact + 1 ≤ cycleBound := by decide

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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 704) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 + 1 ≤ cycleBound := by
  have hkN : k ≤ 704 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 4 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 4 := (outputLimbs_bounds hpN).2
  by_cases hk96 : k ≤ 96
  · have htri : k * (k - 1) / 2 ≤ 96 * (96 - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hk96 (by omega))
    have hms : 83 * (1160 * (k * (k - 1) / 2)) ≤ 83 * (1160 * (96 * (96 - 1) / 2)) := by omega
    have hin := cySDIn_mono hk96 hin_le
    have hout := cySDOut_mono hk96 hout_le
    have hfplll := cyFPLLL_mono hk96 (show 2 * (83 * (1160 * (k * (k - 1) / 2))) + k ≤
      2 * (83 * (1160 * (96 * (96 - 1) / 2))) + 96 by omega)
    have hl0 := cySlideLvl0_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (nc30 := nodeCapLLL30) hk96 hms
    have hl1 := cySlideLvl1_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3) (nc30 := nodeCapLLL30) hk96 hms
    have hl2 := cySlideLvl2_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
      (nc30 := nodeCapLLL30) (nc37 := nodeCapLLL37) hk96 hms
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 ≤ cySDMain96Upper := by
      unfold cySDMain cySDCore cySDMain96Upper
      rw [ite_eq_left hk96]
      dsimp only
      split_ifs <;> omega
    exact (Nat.add_le_add_right hle 1).trans cySDMain96Upper_le
  · have hkGt : 96 < k := by omega
    have htri : k * (k - 1) / 2 ≤ 704 * (704 - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
    have hms : 83 * (1160 * (k * (k - 1) / 2)) ≤ 83 * (1160 * (704 * (704 - 1) / 2)) := by omega
    have hin := cySDIn_mono hkN hin_le
    have hout := cySDOut_mono hkN hout_le
    have hfplll := cyFPLLL_mono hkN (show 2 * (83 * (1160 * (k * (k - 1) / 2))) + k ≤
      2 * (83 * (1160 * (704 * (704 - 1) / 2))) + 704 by omega)
    have hsA : cyStageATour k (83 * (1160 * (k * (k - 1) / 2))) 62 13 nodeCapLLL30 ≤
        cyStageATour 704 (83 * (1160 * (704 * (704 - 1) / 2))) 62 13 nodeCapLLL30 := by
      unfold cyStageATour
      have hd := cyDirectStep_mono_k (q := 30) (BuP := 62) (BuD := 13) (nc := nodeCapLLL30) hkN hms
      have hm := Nat.mul_le_mul (show k - 1 ≤ 704 - 1 by omega)
        (show 46 + cyDirectStep k 30 (83 * (1160 * (k * (k - 1) / 2))) 62 13 nodeCapLLL30 ≤
          46 + cyDirectStep 704 30 (83 * (1160 * (704 * (704 - 1) / 2))) 62 13 nodeCapLLL30 by omega)
      omega
    have hsB : cyStageBTour k (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 ≤
        cyStageBTourExact 704 (83 * (1160 * (704 * (704 - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 := by
      rw [cyStageBTour_eq_exact hkGt]
      unfold cyStageBTourExact
      have hl0 := cySlideLvl0_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (nc30 := nodeCapLLL30) hkN hms
      have hl1 := cySlideLvl1_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3) (nc30 := nodeCapLLL30) hkN hms
      have hl2 := cySlideLvl2_mono (BuP := 62) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
        (nc30 := nodeCapLLL30) (nc37 := nodeCapLLL37) hkN hms
      have hm2 := Nat.mul_le_mul (show k - 60 ≤ 704 - 60 by omega)
        (show 48 + cySlideLvl2 k (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 ≤
          48 + cySlideLvl2 704 (83 * (1160 * (704 * (704 - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 by omega)
      omega
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 ≤ cySDMainTrackExact := by
      unfold cySDMain cySDCore cySDMainTrackExact
      rw [ite_eq_right hk96]
      dsimp only
      have hA_mul := Nat.mul_le_mul_left SD_TOURS1 hsA
      have hB_mul := Nat.mul_le_mul_left SD_TOURS2 hsB
      omega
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
  have hkN : k ≤ 704 := hkp.trans hpn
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
  have hrows0_r0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits : riscvDimensionEntryBits p ≤ 272 := (entryBits_le_max hpn).trans (by decide)
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 272) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 272 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 272 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        have h' := Nat.cast_le (α := ℚ).mpr hmag.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 10 := by
      have : k ≤ 2 ^ 10 := hk1024
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 272) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 544 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 554 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams1024.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 554 ≤ 1160))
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
      (fun hk2 => mkSDCtrlArith1024 B0 hk2 hk1024 hdet0 hrows0_r0)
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
    fpsd_hermiteShortVector_of_progBound hk hkN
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
      cySDCore k (inputLimbs p) (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 := by
    unfold cySDMain; omega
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
