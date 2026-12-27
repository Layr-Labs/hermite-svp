import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith64

/-!
# Certified RV64IM Fixed-Point 2-Level `SlideDual-64` Hermite-SVP Solver (`dim-63`, `n ≤ 63`)

Certifies a 3,523-instruction RV64IM Fixed-Point Cholesky 2-level `SlideDual` (`20 → 40 → 64`,
half-split Level-1 `b1 = s / 2`, compact `hasB = 0` `FP_DUAL_Q = 40` dual layout, shared `enum`
buffer) solver restricted to `1 ≤ k ≤ p ≤ 63` with `FP_P = 384`, `FP_L_B = 2`, `FP_L_BTMP = 5`,
`FP_L_MU = 7`, `FP_L_W = 14`, `FP_DELTA_NUM = 1973` (`alpha = 34/25`, `e_half = 52`), split
direct-step threshold (`524286/524287` at top-level `q > 40` vs `2022/2047` on recursive `q ≤ 40`),
`c = 7` pure-LLL Chernoff certificates, and clean-room degree-143 38-bin Joint Delsarte-Zubrilina
(`Joint-DZ`, `L = 11` antipodal Delsarte + degree-6 Taylor + `O(N log N)` Kronecker Slim SOS)
`d = 62` (`8368322 / 1000000`) and `d = 63` (`8479090 / 1000000`) certificates:
- `W = 71379632085378839689434101910693139364` (`≈ 7.138e37 < 2^126`),
- `S = 2531040` bits (`2.53 Mbits`, `308.96 KiB`),
- `gamma = 29118910 / 10000000` (`2.9118910`) across all `1 ≤ k ≤ p ≤ 63`.
-/

set_option autoImplicit false

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 63

def cycleBound : Nat := 71379632085378839689434101910693139364

def spaceBound : Nat := 2531040

def gammaNumerator : Nat := 29118910

def gammaDenominator : Nat := 10000000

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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 64) : riscvDimensionEntryBits p ≤ 32 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 16 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 64) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_max hp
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
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 3 := by decide
  have hlog : (3 : Nat).log2 = 1 := by decide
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 63) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hp64 : p ≤ 64 := hpN.trans (by decide)
  have hkN : k ≤ 63 := hkp.trans hpN
  have hinB := inputLimbs_bounds hp64
  have houtB := outputLimbs_bounds hp64
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 63 * 63 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 63 * (63 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 63 * 63 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 63 * 1 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (14092 + 8 * (1 + 63 * 63 * 1) + 8 * (63 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := fpLayoutWords k 1
  let scrWords := lllWords + sdExtraWords
  have hlll_le : lllWords ≤ fpLayoutWords 63 1 := by
    dsimp only [lllWords, fpLayoutWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W hkN
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (fpLayoutWords 63 1 + sdExtraWords) +
        (33 * 64 + 8 * (14092 + 8 * (1 + 63 * 63 * 1) + 8 * (63 * 1))) ≤ spaceBound := by
      unfold sdExtraWords sdDualFPWords fpEnumWords fpLayoutWords FP_DUAL_Q FP_MAX_Q
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound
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
    unfold sdExtraWords sdDualFPWords fpEnumWords FP_DUAL_Q FP_MAX_Q
    unfold fpLayoutWords FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hlll_le ⊢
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
  let lay : FPLayout regions k inL outL 1 := {
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := regions.scratch.1
    hk1 := hk1
    hkN := by unfold FP_N; omega
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hsb_ok := hsb_ok
    hsb_lt := by dsimp only [scrWords] at hscr_lt; omega
  }
  have hsbEnd_eq : lay.sbEnd = regions.scratch.1 + 8 * lllWords := lay.sbEnd_eq
  let ebGap := 52 + 2 * FP_MAX_Q + sdDualFPWords
  have henum_ok : BufOk regions (lay.sbEnd + 8 * ebGap) fpEnumWords true := by
    have h := hall_scr_ok.sub (off := lllWords + ebGap) (n := fpEnumWords)
      (by dsimp only [scrWords, ebGap]; unfold sdExtraWords; omega)
    rwa [show regions.scratch.1 + 8 * (lllWords + ebGap) = lay.sbEnd + 8 * ebGap by rw [hsbEnd_eq]; ring] at h
  have henum_lt : lay.sbEnd + 8 * ebGap + 8 * fpEnumWords < 2 ^ 64 := by
    rw [hsbEnd_eq]; dsimp only [scrWords, ebGap] at hscr_lt ⊢; unfold sdExtraWords at hscr_lt; omega
  let elay : EnumLayout regions k inL outL 1 := {
    lay with
    ebGap := ebGap
    henum_ok := henum_ok
    henum_lt := henum_lt
  }
  have hsd_ok : BufOk regions lay.sbEnd sdExtraWords true := by
    have h := hall_scr_ok.sub (off := lllWords) (n := sdExtraWords) (by dsimp only [scrWords]; omega)
    rwa [← hsbEnd_eq] at h
  have hsd_lt : lay.sbEnd + 8 * sdExtraWords < 2 ^ 63 := by
    rw [hsbEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  exact ⟨hvalid, ⟨{
    elay with
    hebGap_eq := rfl
    hin_ok := hin_ok
    hout_ok := hout_ok
    hin_sb := by dsimp only [elay, lay]; rw [hsb_eq]; omega
    hout_sb := by dsimp only [elay, lay]; rw [hout_base_eq, hsb_eq]
    hin_out := by dsimp only [elay, lay]; rw [hout_base_eq]; omega
    hsd_ok := hsd_ok
    hsd_lt := hsd_lt
  }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 2. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 64`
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

private theorem cyLoopSum_mem_le {rem q : Nat} {cyAt : Nat → Nat}
    (hq2 : 2 ≤ q) (hq : q ≤ rem + 1) : cyAt q ≤ cyLoopSum rem cyAt := by
  induction rem with
  | zero => omega
  | succ r ih =>
    simp only [cyLoopSum]
    by_cases hqr : q = r + 2
    · subst hqr; omega
    · have := ih (by omega); omega

private theorem cySDFrame_mono {k1 k2 maxS b1 m1 m2 BuP BuD f1 f3 ncP3 ncF rep : Nat} {cy1 cy2 : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hcy : ∀ q, cy1 q ≤ cy2 q) :
    cySDFrame k1 maxS b1 m1 BuP BuD f1 f3 cy1 ncP3 ncF rep ≤
      cySDFrame k2 maxS b1 m2 BuP BuD f1 f3 cy2 ncP3 ncF rep := by
  have hpass : cySDPass k1 maxS b1 m1 BuP BuD cy1 ncP3 ≤
      cySDPass k2 maxS b1 m2 BuP BuD cy2 ncP3 := by
    unfold cySDPass
    have h0 := hcy b1
    have h1 := cyLoopSum_mono_fn (rem := maxS - 1 - b1) (fun q _ _ => hcy q)
    have h2 := cyLoopSum_mono_fn (rem := b1 - 1) (fun q _ _ => hcy q)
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
      (show 40 + (f3 + 1) * cySDPass k1 maxS b1 m1 BuP BuD cy1 ncP3 + cySDTail k1 maxS m1 BuP BuD ncF ≤
        40 + (f3 + 1) * cySDPass k2 maxS b1 m2 BuP BuD cy2 ncP3 + cySDTail k2 maxS m2 BuP BuD ncF by omega)
    omega

private theorem cySDFrame_rep0_le_rep1 {k maxS b1 m BuP BuD f1 f3 ncP3 ncF : Nat} {cyAt : Nat → Nat} :
    cySDFrame k maxS b1 m BuP BuD f1 f3 cyAt ncP3 ncF 0 ≤
      cySDFrame k maxS b1 m BuP BuD f1 f3 cyAt ncP3 ncF 1 := by
  unfold cySDFrame
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hmul := Nat.le_mul_of_pos_left (40 + (f3 + 1) * cySDPass k maxS b1 m BuP BuD cyAt ncP3 +
    cySDTail k maxS m BuP BuD ncF) (show 0 < f1 + 1 by omega)
  omega

private theorem cySlideLvl0_mono {k1 k2 q1 q2 m1 m2 BuP BuD f1 nc rep : Nat}
    (hk : k1 ≤ k2) (hq : q1 ≤ q2) (hm : m1 ≤ m2) :
    cySlideLvl0 k1 q1 m1 BuP BuD f1 nc rep ≤ cySlideLvl0 k2 q2 m2 BuP BuD f1 nc rep := by
  unfold cySlideLvl0 cyDirectRun
  have h1 := (cyDirectStep_mono_k (q := q1) (BuP := BuP) (BuD := BuD) (nc := nc) hk hm).trans
    (cyDirectStep_mono_q (k := k2) (maxSwaps := m2) (BuP := BuP) (BuD := BuD) (nc := nc) hq)
  split_ifs
  · omega
  · have h2 := Nat.mul_le_mul_left (f1 + 1) (show 40 + cyDirectStep k1 q1 m1 BuP BuD nc ≤
      40 + cyDirectStep k2 q2 m2 BuP BuD nc by omega)
    omega

private theorem cySlideLvl0_rep0_le_rep1 {k q m BuP BuD f1 nc : Nat} :
    cySlideLvl0 k q m BuP BuD f1 nc 0 ≤ cySlideLvl0 k q m BuP BuD f1 nc 1 := by
  unfold cySlideLvl0 cyDirectRun
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hmul := Nat.le_mul_of_pos_left (40 + cyDirectStep k q m BuP BuD nc) (show 0 < f1 + 1 by omega)
  omega

private theorem cySlideLvl1At_mono {k1 k2 s m1 m2 BuP BuD f1 f3L1 : Nat} {ncAt : Nat → Nat} {rep : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1At k1 s m1 BuP BuD f1 f3L1 ncAt rep ≤ cySlideLvl1At k2 s m2 BuP BuD f1 f3L1 ncAt rep :=
  cySDFrame_mono hk hm (fun _ => cySlideLvl0_mono hk le_rfl hm)

private theorem cySlideLvl2_mono {k1 k2 m1 m2 BuP BuD f1 f3L1 f3L2 : Nat} {ncAt : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl2 k1 m1 BuP BuD f1 f3L1 f3L2 ncAt ≤ cySlideLvl2 k2 m2 BuP BuD f1 f3L1 f3L2 ncAt :=
  cySDFrame_mono hk hm (fun q => by
    split_ifs
    · exact cySlideLvl0_mono hk le_rfl hm
    · exact cySlideLvl1At_mono hk hm)

private def msTrack : Nat := 52 * (204 * (64 * (64 - 1) / 2))

private theorem cyAt2_le_cySlideLvl2 {q : Nat} (hq2 : 2 ≤ q) (hq40 : q ≤ 40) :
    (if q ≤ 20 then cySlideLvl0 64 q msTrack 44 13 sdFuel1_64 (nodeCapLLLAt q) 1
     else cySlideLvl1At 64 q msTrack 44 13 sdFuel1_64 sdFuel3_L1 nodeCapLLLAt 1) ≤
      cySlideLvl2 64 msTrack 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt := by
  let cyAt2 : Nat → Nat := fun q =>
    if q ≤ 20 then cySlideLvl0 64 q msTrack 44 13 sdFuel1_64 (nodeCapLLLAt q) 1
    else cySlideLvl1At 64 q msTrack 44 13 sdFuel1_64 sdFuel3_L1 nodeCapLLLAt 1
  have hmem : cyAt2 q ≤ cyLoopSum 39 cyAt2 := cyLoopSum_mem_le hq2 (by omega)
  have hpass : cyLoopSum 39 cyAt2 ≤ cySDPass 64 64 40 msTrack 44 13 cyAt2 (nodeCapLLLAt 25) := by
    unfold cySDPass; rw [show 40 - 1 = 39 by decide]; omega
  have hmul : cySDPass 64 64 40 msTrack 44 13 cyAt2 (nodeCapLLLAt 25) ≤
      (sdFuel3_L2 + 1) * cySDPass 64 64 40 msTrack 44 13 cyAt2 (nodeCapLLLAt 25) :=
    Nat.le_mul_of_pos_left _ (show 0 < sdFuel3_L2 + 1 by omega)
  have hfr : (sdFuel3_L2 + 1) * cySDPass 64 64 40 msTrack 44 13 cyAt2 (nodeCapLLLAt 25) ≤
      cySlideLvl2 64 msTrack 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt := by
    unfold cySlideLvl2 cySDFrame; simp only [↓reduceIte]; dsimp only [cyAt2]; omega
  exact ((hmem.trans hpass).trans hmul).trans hfr

private def cySDMainTrackUpper : Nat :=
  cySDPrologue + cySDIn 64 1 + (6 + cyFPLLL 64 (2 * msTrack + 64)) +
  (16 + cySlideLvl2 64 msTrack 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt) +
  cySDOut 64 1 + 5

private theorem cySDMainTrackUpper_le : cySDMainTrackUpper + 1 ≤ cycleBound := by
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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 64) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2
      nodeCapLLLAt + 1 ≤ cycleBound := by
  have hkN : k ≤ 64 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 1 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 64 * (64 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 52 * (204 * (k * (k - 1) / 2)) ≤ msTrack := by unfold msTrack; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (52 * (204 * (k * (k - 1) / 2))) + k ≤ 2 * msTrack + 64 by omega)
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (52 * (204 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 64 1 + (6 + cyFPLLL 64 (2 * msTrack + 64)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  have hmid : (if k ≤ 20 then
        cySlideLvl0 k k (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 (nodeCapLLLAt k) 0
      else if k ≤ 40 then
        cySlideLvl1At k k (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 nodeCapLLLAt 0
      else
        cySlideLvl2 k (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt) ≤
      cySlideLvl2 64 msTrack 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt := by
    split_ifs with hk20 hk40
    · by_cases hk_eq1 : k = 1
      · subst hk_eq1
        have hnc12 : nodeCapLLLAt 1 = nodeCapLLLAt 2 := rfl
        rw [hnc12]
        have h1 := cySlideLvl0_mono (q1 := 1) (q2 := 2) (BuP := 44) (BuD := 13) (f1 := sdFuel1_64)
          (nc := nodeCapLLLAt 2) (rep := 0) hkN (by decide) hms
        have h2 := cySlideLvl0_rep0_le_rep1 (k := 64) (q := 2) (m := msTrack) (BuP := 44) (BuD := 13)
          (f1 := sdFuel1_64) (nc := nodeCapLLLAt 2)
        have h3 := cyAt2_le_cySlideLvl2 (q := 2) (by decide) (by decide)
        simp only [show (2 : Nat) ≤ 20 by decide, ↓reduceIte] at h3
        exact (h1.trans h2).trans h3
      · have h1 := cySlideLvl0_mono (q1 := k) (q2 := k) (BuP := 44) (BuD := 13) (f1 := sdFuel1_64)
          (nc := nodeCapLLLAt k) (rep := 0) hkN le_rfl hms
        have h2 := cySlideLvl0_rep0_le_rep1 (k := 64) (q := k) (m := msTrack) (BuP := 44) (BuD := 13)
          (f1 := sdFuel1_64) (nc := nodeCapLLLAt k)
        have h3 := cyAt2_le_cySlideLvl2 (q := k) (by omega) (by omega)
        simp only [hk20, ↓reduceIte] at h3
        exact (h1.trans h2).trans h3
    · have h1 := cySlideLvl1At_mono (s := k) (BuP := 44) (BuD := 13) (f1 := sdFuel1_64) (f3L1 := sdFuel3_L1)
        (ncAt := nodeCapLLLAt) (rep := 0) hkN hms
      have h2 := cySDFrame_rep0_le_rep1 (k := 64) (maxS := k) (b1 := k / 2) (m := msTrack)
        (BuP := 44) (BuD := 13) (f1 := sdFuel1_64) (f3 := sdFuel3_L1)
        (cyAt := fun q => cySlideLvl0 64 q msTrack 44 13 sdFuel1_64 (nodeCapLLLAt q) 1)
        (ncP3 := nodeCapLLLAt (k / 2)) (ncF := FPSlideDualCertsL1.nodeCapL1At k)
      have h3 := cyAt2_le_cySlideLvl2 (q := k) (by omega) hk40
      simp only [hk20, ↓reduceIte] at h3
      exact (h1.trans h2).trans h3
    · exact cySlideLvl2_mono (BuP := 44) (BuD := 13) (f1 := sdFuel1_64) (f3L1 := sdFuel3_L1)
        (f3L2 := sdFuel3_L2) (ncAt := nodeCapLLLAt) hkN hms
  have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2
      nodeCapLLLAt ≤ cySDMainTrackUpper := by
    unfold cySDMain cySDCore cySDMainTrackUpper
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
  exact (Nat.add_le_add_right hle 1).trans cySDMainTrackUpper_le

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
  have hp64 : p ≤ 64 := hpn.trans (by decide)
  have hk63 : k ≤ 63 := hkp.trans hpn
  have hkN : k ≤ 64 := hk63.trans (by decide)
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
  have hrows0_r0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits : riscvDimensionEntryBits p ≤ 32 := entryBits_le_max hp64
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 32) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 32 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 32 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        have h' := Nat.cast_le (α := ℚ).mpr hmag.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 6 := by
      have : k ≤ 2 ^ 6 := hkN
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 32) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 64 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 70 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams64.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 70 ≤ 204))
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
    have hin_pos : 0 < inputLimbs p := (inputLimbs_bounds hp64).1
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
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hlat_out, _, hsmall_res⟩ :=
    run_fpsd_core dlay fpParams64 B0 hdet0 hrows0_M0 hkN
      (fun hk2 => hadamard_lllPhi_bound64 B0 hdet0 hk2 hrows0_M0)
      (fun hk2 => mkSDCtrlArith64 B0 hk2 hkN hdet0 hrows0_r0)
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
    fpsd_hermiteShortVector_dimN 63 (by decide) hk hk63
      (by unfold gammaDenominator; decide)
      (by unfold gammaNumerator gammaDenominator; norm_num)
      (by unfold gammaNumerator gammaDenominator gammaBarRatCE64; norm_num)
      (by unfold gammaNumerator gammaDenominator gammaBarRatCE64 gammaBarCENum64 gammaBarCENum; norm_num)
      basis hdet hlat_out hsmall_res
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
      cySDCore k (inputLimbs p) (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2
        nodeCapLLLAt +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (52 * (204 * (k * (k - 1) / 2))) 44 13 sdFuel1_64 sdFuel3_L1 sdFuel3_L2
        nodeCapLLLAt := by
    unfold cySDMain; exact (Nat.add_assoc _ _ _).symm
  have rMain := r_core.thenDo r_out
  have he52 : fpParams64.e_half = 52 := rfl
  rw [he52, hcy_eq] at rMain
  have hcy := cySDMain_le_cycleBound hk hkp hp64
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
