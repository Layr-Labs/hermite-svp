import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith256

/-!
# Certified RV64IM Fixed-Point 3-Level Self-Dual `SlideDual-120` Hermite-SVP Solver (`dim-256`, `n ≤ 256`)

Certifies our 3,523-instruction RV64IM binary implementing 3-level Self-Dual `SlideDual-120`
(`28 → 56 → 90 → 120`, `SD_TOURS1 = 0`, `SD_TOURS2 = 7`, `P = 1152`-bit fixed-point Cholesky)
across ALL `1 ≤ k ≤ p ≤ 256` with 100% deterministic worst-case guarantees:
- `W = 231443875147760851571986278824070082736007512635795015383155144837927098807` (`≈ 2^247.03 < 2^256`),
- `S = 83837536` bits (`83.84 Mbits`, `9.994 MiB`),
- `gamma = 1863 / 100` (`18.63`) across all `1 ≤ k ≤ p ≤ 256`.
-/

set_option autoImplicit false

namespace HermiteSVP.RiscvChallenge256

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256

def cycleBound : Nat := 231443875147760851571986278824070082736007512635795015383155144837927098807

def spaceBound : Nat := 83837536

def gammaNumerator : Nat := 1863

def gammaDenominator : Nat := 100

-- =====================================================================
-- 1. Exact `getS` <-> `decodeSigned` Bridge, ABI Bounds & `FPSlideDualLayout`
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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 256) : riscvDimensionEntryBits p ≤ 80 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 64 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 256) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 2 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 256) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 19 := by decide
  have hlog : (19 : Nat).log2 = 4 := by decide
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 256) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 256 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 256 * 256 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 256 * (256 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 256 * 256 * 2 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 256 * 2 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (14092 + 8 * (1 + 256 * 256 * 2) + 8 * (256 * 2)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 256 * 256 * FP_L_B + 256 * FP_L_BTMP +
      3 * 256 * FP_L_W + (256 * (256 - 1) / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 256 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 256 * 256 * FP_L_B + 256 * FP_L_BTMP +
        3 * 256 * FP_L_W + (256 * (256 - 1) / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (14092 + 8 * (1 + 256 * 256 * 2) + 8 * (256 * 2))) ≤ spaceBound := by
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
    hinLB := by unfold FP_L_B; omega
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
-- 2. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 256`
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

private theorem cySlideLvl1_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc27 nc28 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1 k1 m1 BuP BuD f1 f3 nc27 nc28 ≤ cySlideLvl1 k2 m2 BuP BuD f1 f3 nc27 nc28 :=
  cySDFrame_mono hk hm (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm)

private theorem cySlideLvl2_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc27 nc28 rep : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl2 k1 m1 BuP BuD f1 f3 nc27 nc28 rep ≤ cySlideLvl2 k2 m2 BuP BuD f1 f3 nc27 nc28 rep :=
  cySDFrame_mono hk hm
    (max_le_max (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm))
    (cySlideLvl1_mono hk hm)

private theorem cySlideLvl3_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc27 nc28 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl3 k1 m1 BuP BuD f1 f3 nc27 nc28 ≤ cySlideLvl3 k2 m2 BuP BuD f1 f3 nc27 nc28 :=
  cySDFrame_mono hk hm
    (max_le_max (max_le_max (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm)) (cySlideLvl1_mono hk hm))
    (cySlideLvl2_mono hk hm)

private def cyStageBTourExact (k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 : Nat) : Nat :=
  72 + (k - 119) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28)
     + (k - 90) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28)
     + 34 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 0)
     + 28 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28)
     + 27 * (48 + max (cySlideLvl0 k 27 maxSwaps BuP BuD fuel1 nc27 0)
                      (cySlideLvl0 k 28 maxSwaps BuP BuD fuel1 nc28 0))

private theorem cyStageBTour_eq_exact {k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 : Nat} (hk : 120 < k) :
    cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 =
      cyStageBTourExact k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 := by
  unfold cyStageBTour cyStageBTourExact
  rw [← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 90) (by omega : k - 90 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 90 ≤ k - 56) (by omega : k - 56 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 56 ≤ k - 28) (by omega : k - 28 ≤ k - 1)]
  have hs3 : ∑ pos ∈ Finset.Ico 0 (k - 90),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 =
      (k - 90) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
    calc _ = ∑ _pos ∈ Finset.Ico 0 (k - 90), (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have hlt := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 28)),
                ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 56)),
                ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 90))]
      _ = (k - 90) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  have hs2 : ∑ pos ∈ Finset.Ico (k - 90) (k - 56),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 =
      34 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 0) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 90) (k - 56), (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 0) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 28)),
                ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 56)),
                ite_eq_left (by omega : min (pos + 120) k - pos ≤ 90)]
      _ = 34 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 0) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 56 - (k - 90) = 34 by omega, smul_eq_mul]
  have hs1 : ∑ pos ∈ Finset.Ico (k - 56) (k - 28),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 =
      28 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 56) (k - 28), (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 120) k - pos ≤ 28)),
                ite_eq_left (by omega : min (pos + 120) k - pos ≤ 56)]
      _ = 28 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc27 nc28) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 28 - (k - 56) = 28 by omega, smul_eq_mul]
  have hs0 : ∑ pos ∈ Finset.Ico (k - 28) (k - 1),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc27 nc28 =
      27 * (48 + max (cySlideLvl0 k 27 maxSwaps BuP BuD fuel1 nc27 0)
                     (cySlideLvl0 k 28 maxSwaps BuP BuD fuel1 nc28 0)) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 28) (k - 1),
            (48 + max (cySlideLvl0 k 27 maxSwaps BuP BuD fuel1 nc27 0)
                      (cySlideLvl0 k 28 maxSwaps BuP BuD fuel1 nc28 0)) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_left (by omega : min (pos + 120) k - pos ≤ 28)]
      _ = 27 * (48 + max (cySlideLvl0 k 27 maxSwaps BuP BuD fuel1 nc27 0)
                         (cySlideLvl0 k 28 maxSwaps BuP BuD fuel1 nc28 0)) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 1 - (k - 28) = 27 by omega, smul_eq_mul]
  rw [hs3, hs2, hs1, hs0]; omega

private def msTrack : Nat := 83 * (458 * (256 * (256 - 1) / 2))

private theorem cyFPLLL_T_eq :
    cyFPLLL 256 (2 * msTrack + 256) = 21498104744099384982 := by decide

private theorem cyDS_T_27_eq :
    cyDirectStep 256 27 msTrack 76 13 nodeCapLLL27 = 7977717965348396760518681046 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_28_eq :
    cyDirectStep 256 28 msTrack 76 13 nodeCapLLL28 = 229652309029390817308343231353 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_56_28_eq :
    cyDirectStep 256 56 msTrack 76 13 nodeCapLLL28 = 262358374887238156096562398480 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_56_nc28_eq :
    cyDirectStep 256 56 msTrack 76 13 FPSlideDualCerts28.nodeCap28 = 52478234198963865955798165037567180290 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_90_p3_eq :
    cyDirectStep 256 90 msTrack 76 13 nodeCapP3_L2 = 54163117008000000000000000000021498104764253364650 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_90_nc56_eq :
    cyDirectStep 256 90 msTrack 76 13 FPSlideDualCertsAll256.nodeCap56 = 1023976191585111264438001793130360054373758668021464926638 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_120_p3_eq :
    cyDirectStep 256 120 msTrack 76 13 nodeCapP3_L2 = 60446353968000000000000000000021498104791239074030 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyDS_T_120_nc90_eq :
    cyDirectStep 256 120 msTrack 76 13 FPSlideDualCertsAll256.nodeCap90 = 45764035535403864842984093529884914515884733632022676162969532798858855 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_T_eq]; decide

private theorem cyL0_T_27_0_eq :
    cySlideLvl0 256 27 msTrack 76 13 sdFuel1 nodeCapLLL27 0 = 7977717965348396760518681156 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_27_eq]; decide

private theorem cyL0_T_28_0_eq :
    cySlideLvl0 256 28 msTrack 76 13 sdFuel1 nodeCapLLL28 0 = 229652309029390817308343231463 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_28_eq]; decide

private theorem cyL0_T_27_1_eq :
    cySlideLvl0 256 27 msTrack 76 13 sdFuel1 nodeCapLLL27 1 = 5604067650528461530377755309077060 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_27_eq]; decide

private theorem cyL0_T_28_1_eq :
    cySlideLvl0 256 28 msTrack 76 13 sdFuel1 nodeCapLLL28 1 = 161322709262331020480505328040483815 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_T_28_eq]; decide

private theorem cyL1_T_eq :
    cySlideLvl1 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 = 1147885881823965812562426193993049435597650440900 := by
  unfold cySlideLvl1 cySDFrame cySDPass cySDTail
  rw [cyL0_T_27_1_eq, cyL0_T_28_1_eq, cyDS_T_56_28_eq, cyDS_T_56_nc28_eq]
  decide

private theorem cyL2_T_0_eq :
    cySlideLvl2 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 0 = 1222785798751382614333974694442758311924885361515521063853 := by
  unfold cySlideLvl2 cySDFrame cySDPass cySDTail
  rw [cyL0_T_27_1_eq, cyL0_T_28_1_eq, cyL1_T_eq, cyDS_T_90_p3_eq, cyDS_T_90_nc56_eq]
  decide

private theorem cyL2_T_1_eq :
    cySlideLvl2 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 1 = 858964226119889988178115533731732217586314595477000504063300565 := by
  unfold cySlideLvl2 cySDFrame cySDPass cySDTail
  rw [cyL0_T_27_1_eq, cyL0_T_28_1_eq, cyL1_T_eq, cyDS_T_90_p3_eq, cyDS_T_90_nc56_eq]
  decide

private theorem cyL3_T_eq :
    cySlideLvl3 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 = 109120167443545761692110302220355980081438439235971875552280599237837065 := by
  unfold cySlideLvl3 cySDFrame cySDPass cySDTail
  rw [cyL0_T_27_1_eq, cyL0_T_28_1_eq, cyL1_T_eq, cyL2_T_1_eq, cyDS_T_120_p3_eq, cyDS_T_120_nc90_eq]
  decide

private def cySDMainTrackUpper : Nat :=
  cySDPrologue + cySDIn 256 2 + (6 + cyFPLLL 256 (2 * msTrack + 256)) +
  (16 + max (max (cySlideLvl0 256 27 msTrack 76 13 sdFuel1 nodeCapLLL27 0)
                 (cySlideLvl0 256 28 msTrack 76 13 sdFuel1 nodeCapLLL28 0))
            (max (cySlideLvl1 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28)
                 (max (cySlideLvl2 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 0)
                      (cySlideLvl3 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28)))) +
  cySDOut 256 2 + 5

private def cySDMainTrackExact : Nat :=
  cySDPrologue + cySDIn 256 2 + (6 + cyFPLLL 256 (2 * msTrack + 256)) +
  (84 + SD_TOURS2 * cyStageBTourExact 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28) +
  cySDOut 256 2 + 5

private theorem cySDMainTrackUpper_le : cySDMainTrackUpper + 1 ≤ cycleBound := by
  unfold cySDMainTrackUpper
  rw [cyFPLLL_T_eq, cyL0_T_27_0_eq, cyL0_T_28_0_eq, cyL1_T_eq, cyL2_T_0_eq, cyL3_T_eq]
  decide

private theorem cySDMainTrackExact_le : cySDMainTrackExact + 1 ≤ cycleBound := by
  unfold cySDMainTrackExact cyStageBTourExact
  rw [cyFPLLL_T_eq, cyL0_T_27_0_eq, cyL0_T_28_0_eq, cyL1_T_eq, cyL2_T_0_eq, cyL3_T_eq]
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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 256) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 + 1 ≤ cycleBound := by
  have hkN : k ≤ 256 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 2 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 2 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 256 * (256 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 83 * (458 * (k * (k - 1) / 2)) ≤ msTrack := by unfold msTrack; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (83 * (458 * (k * (k - 1) / 2))) + k ≤ 2 * msTrack + 256 by omega)
  have hl0a := cySlideLvl0_mono (q := 27) (BuP := 76) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL27) (rep := 0) hkN hms
  have hl0b := cySlideLvl0_mono (q := 28) (BuP := 76) (BuD := 13) (f1 := sdFuel1) (nc := nodeCapLLL28) (rep := 0) hkN hms
  have hl1 := cySlideLvl1_mono (BuP := 76) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
    (nc27 := nodeCapLLL27) (nc28 := nodeCapLLL28) hkN hms
  have hl2 := cySlideLvl2_mono (BuP := 76) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
    (nc27 := nodeCapLLL27) (nc28 := nodeCapLLL28) (rep := 0) hkN hms
  have hl3 := cySlideLvl3_mono (BuP := 76) (BuD := 13) (f1 := sdFuel1) (f3 := sdFuel3)
    (nc27 := nodeCapLLL27) (nc28 := nodeCapLLL28) hkN hms
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (83 * (458 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 256 2 + (6 + cyFPLLL 256 (2 * msTrack + 256)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  by_cases hk120 : k ≤ 120
  · have hmid : (if k ≤ 28 then
          max (cySlideLvl0 k 27 (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 nodeCapLLL27 0)
              (cySlideLvl0 k 28 (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 nodeCapLLL28 0)
        else if k ≤ 56 then
          cySlideLvl1 k (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28
        else if k ≤ 90 then
          cySlideLvl2 k (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 0
        else
          cySlideLvl3 k (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28) ≤
        max (max (cySlideLvl0 256 27 msTrack 76 13 sdFuel1 nodeCapLLL27 0)
                 (cySlideLvl0 256 28 msTrack 76 13 sdFuel1 nodeCapLLL28 0))
            (max (cySlideLvl1 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28)
                 (max (cySlideLvl2 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 0)
                      (cySlideLvl3 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28))) := by
      split_ifs
      · exact (max_le_max hl0a hl0b).trans (le_max_left _ _)
      · exact (hl1.trans (le_max_left _ _)).trans (le_max_right _ _)
      · exact ((hl2.trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((hl3.trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 ≤ cySDMainTrackUpper := by
      unfold cySDMain cySDCore cySDMainTrackUpper
      rw [ite_eq_left hk120]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMainTrackUpper_le
  · have hkGt : 120 < k := by omega
    have hsB : cyStageBTour k (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 ≤
        cyStageBTourExact 256 msTrack 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 := by
      rw [cyStageBTour_eq_exact hkGt]
      unfold cyStageBTourExact
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hl3 48)) 72)
              (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hl3 48)))
            (Nat.mul_le_mul_left 34 (Nat.add_le_add_left hl2 48)))
          (Nat.mul_le_mul_left 28 (Nat.add_le_add_left hl1 48)))
        (Nat.mul_le_mul_left 27 (Nat.add_le_add_left (max_le_max hl0a hl0b) 48))
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 ≤ cySDMainTrackExact := by
      unfold cySDMain cySDCore cySDMainTrackExact
      rw [ite_eq_right hk120]
      exact Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add hpre (Nat.add_le_add_left (Nat.mul_le_mul_left SD_TOURS2 hsB) 84))
          hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMainTrackExact_le

-- =====================================================================
-- 3. Main Scored Certificate (`certificate` & `image_matches_artifact`)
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
  have hkN : k ≤ 256 := hkp.trans hpn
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
  have hrows0_r0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits : riscvDimensionEntryBits p ≤ 80 := entryBits_le_max hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 80) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 80 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 80 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        have h' := Nat.cast_le (α := ℚ).mpr hmag.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 8 := by
      have : k ≤ 2 ^ 8 := hkN
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 80) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 160 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 168 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams256.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 168 ≤ 458))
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
    run_fpsd_core dlay fpParams256 B0 (inputLimbs_bounds hpn).1 hdet0 hrows0_M0
      (fun hk2 => hadamard_lllPhi_bound256 B0 hdet0 hk2 hrows0_M0)
      (fun hk2 => mkSDCtrlArith256 B0 hk2 hkN hdet0 hrows0_r0)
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
    fpsd_hermiteShortVector_dim256 hk hkN basis hdet (by unfold fpParams256; norm_num)
      hlat_out hk1_res hsmall_res
      (fun hgt => let ⟨R_lll, h1, h2, _, h3, h4⟩ := hbig_res hgt; ⟨R_lll, h1, h2, h3, h4⟩)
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
    run_sd_out_and_halt dlay R_out (outputLimbs_bounds hpn).1 hout_fit hpc_out hregs_out hst_out hB_out
  have hcy_eq :
      cySDCore k (inputLimbs p) (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (458 * (k * (k - 1) / 2))) 76 13 sdFuel1 sdFuel3 nodeCapLLL27 nodeCapLLL28 := by
    unfold cySDMain; exact (Nat.add_assoc _ _ _).symm
  have rMain := r_core.thenDo r_out
  have he83 : fpParams256.e_half = 83 := rfl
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

end HermiteSVP.RiscvChallenge256
