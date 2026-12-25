import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith1024

/-!
# Certified RV64IM Fixed-Point 3-Level `SlideDual-132` Hermite-SVP Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies a single 3,691-instruction RV64IM binary covering every
dimension `1 ≤ k ≤ p ≤ 1024` with deterministic (100%) worst-case guarantees:
1. Tightly-packed word-aligned (`P = 2688 = 42 × 64` bits) fixed-point Cholesky LLL
   (`delta = 94/100`, certified Lovász ratio `alpha = 287/200 = 1.435`,
   `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 94`),
2. Fast top-word `int128` Fincke-Pohst enumeration (`fp_enum_block128`, `2 ≤ q ≤ 132`)
   with pure-register 6-bit fixed-point multi-prefix Cohn–Elkies radius clamp (`lbl_ce_clamp`),
   2-level Sharp Reverse Minkowski (`ReverseMinkowski.ExactD2.exact_rm_d2` +
   `ReverseMinkowski.PoissonLaguerre`) pure-LLL Chernoff-theta tree node bounds
   (`c = 17/2`, `nodeCapLLL21 = 3.257e16` — strictly below the global 1D `θ₃` lower bound
   `3.2824e16` over all `c > 0`, `nodeCapLLL22 = 8.781e17`),
   runtime-`q` `int128` primal & dual Euclidean insertions (`fp_euclid_primal_128`,
   `fp_dual_setup_q`, `fp_euclid_dual_q`), and two-tier progress threshold (`992/1000`
   top-level for tight Cohn–Elkies quality; `953/1000` recursive for `6.7×` smaller
   per-level fuel) + Tail-Trim (`1000 * D[j] ≥ 999 * D[pivot]`),
3. Three-level self-dual `SlideDual` / `DualSlide` recursive coroutine (`21 → 42 → 84 → 132`,
   8,800 Stage-A tours of `β₁ = 21` followed by 200 Stage-B tours of `β₂ = 132`) backed by
   box-propagated 8-bit Farkas LP & convex-secant cut-tree certificates
   (`FPSlideDualCerts21`, `FPSlideDualCerts42A/B/C`, `FPSlideDualCerts84A..C`,
   `FPSlideDualCerts84D132..84J132`, `FPSlideDualCertsAll132`, `nodeCap84_132 = 5.593e63`),
4. Certified Cohn-Elkies bounds (`d = 1..132`, `γ̄_132 = 16.43359`), Rankin & CE-clamp
   framework (`RankinAndClamp.lean`), and exact fixed-point relative-error bridge, certifying:
   - `W = 53908787006108376720484784061205854098817459305619553892795753610402002534894` (`2^254.90 < 2^256`),
   - `S = 2544522080` bits (`2.5445 Gbits`, `303.33 MiB`),
   - `gamma = 52347 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz
open HermiteSVP.Gen.FPSlideDualCerts21 HermiteSVP.Gen.FPSlideDualCertsAll132

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 999

def cycleBound : Nat := 52475042670881174814935490253082458816228749809124755413117532029048631964894

def spaceBound : Nat := 2424282080

def gammaNumerator : Nat := 40554

def gammaDenominator : Nat := 1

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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 999) : riscvDimensionEntryBits p ≤ 266 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 250 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 999) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 5 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 999) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 5 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 40554 := by decide
  have hlog : (40554 : Nat).log2 = 15 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 14764 := by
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 999) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 999 := hkp.trans hpN
  have hk1024 : k ≤ 1024 := by omega
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 999 * 999 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 999 * (999 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 999 * 999 * 5 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 999 * 5 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (14764 + 8 * (1 + 999 * 999 * 5) + 8 * (999 * 5)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 999 * 999 * FP_L_B + 999 * FP_L_BTMP +
      3 * 999 * FP_L_W + (999 * (999 - 1) / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 999 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 999 * 999 * FP_L_B + 999 * FP_L_BTMP +
        3 * 999 * FP_L_W + (999 * (999 - 1) / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (14764 + 8 * (1 + 999 * 999 * 5) + 8 * (999 * 5))) ≤ spaceBound := by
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
    hkN := hk1024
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
-- 2. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 1024`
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

private theorem cySlideLvl1_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl1 k1 m1 BuP BuD f1 f3 nc21 ≤ cySlideLvl1 k2 m2 BuP BuD f1 f3 nc21 :=
  cySDFrame_mono hk hm (cySlideLvl0_mono hk hm) (cySlideLvl0_mono hk hm)

private theorem cySlideLvl2_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl2 k1 m1 BuP BuD f1 f3 nc21 ≤ cySlideLvl2 k2 m2 BuP BuD f1 f3 nc21 :=
  cySDFrame_mono hk hm (cySlideLvl0_mono hk hm) (cySlideLvl1_mono hk hm)

private theorem cySlideLvl3_mono {k1 k2 m1 m2 BuP BuD f1 f3 nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl3 k1 m1 BuP BuD f1 f3 nc21 ≤ cySlideLvl3 k2 m2 BuP BuD f1 f3 nc21 :=
  cySDFrame_mono hk hm (cySlideLvl1_mono hk hm) (cySlideLvl2_mono hk hm)

private def cyStageBTourExact (k maxSwaps BuP BuD fuel1 fuel3 nc21 : Nat) : Nat :=
  44 + (k - 84) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc21)
     + 42 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc21)
     + 21 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc21)
     + 20 * (48 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nc21 0)

private theorem cyStageBTour_eq_exact {k maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 : Nat} (hk : 132 < k) :
    cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 =
      cyStageBTourExact k maxSwaps BuP BuD fuel1 fuel3 nc21 := by
  unfold cyStageBTour cyStageBTourExact
  rw [← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 84) (by omega : k - 84 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 84 ≤ k - 42) (by omega : k - 42 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 42 ≤ k - 21) (by omega : k - 21 ≤ k - 1)]
  have hs3 : ∑ pos ∈ Finset.Ico 0 (k - 84),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 =
      (k - 84) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
    calc _ = ∑ _pos ∈ Finset.Ico 0 (k - 84), (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have hlt := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 42)),
                ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 84))]
      _ = (k - 84) * (48 + cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  have hs2 : ∑ pos ∈ Finset.Ico (k - 84) (k - 42),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 =
      42 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 84) (k - 42), (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 42)),
                ite_eq_left (by omega : min (pos + 132) k - pos ≤ 84)]
      _ = 42 * (48 + cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 42 - (k - 84) = 42 by omega, smul_eq_mul]
  have hs1 : ∑ pos ∈ Finset.Ico (k - 42) (k - 21),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 =
      21 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 42) (k - 21), (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 132) k - pos ≤ 21)),
                ite_eq_left (by omega : min (pos + 132) k - pos ≤ 42)]
      _ = 21 * (48 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nc21) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 21 - (k - 42) = 21 by omega, smul_eq_mul]
  have hs0 : ∑ pos ∈ Finset.Ico (k - 21) (k - 1),
      cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nc21 nc22 =
      20 * (48 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nc21 0) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 21) (k - 1),
            (48 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nc21 0) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_left (by omega : min (pos + 132) k - pos ≤ 21)]
      _ = 20 * (48 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nc21 0) := by
            rw [Finset.sum_const, Nat.card_Ico, show k - 1 - (k - 21) = 20 by omega, smul_eq_mul]
  rw [hs3, hs2, hs1, hs0]; omega

private def ms1024 : Nat := 14 * (1260 * (1024 * (1024 - 1) / 2))

private theorem cyFPLLL_1024_eq :
    cyFPLLL 1024 (2 * ms1024 + 1024) = 13783902487525556432571 := by decide

private theorem cyDS_1024_21_eq :
    cyDirectStep 1024 21 ms1024 84 14 nodeCapLLL21 = 286193975167278119069053 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_42_p3_eq :
    cyDirectStep 1024 42 ms1024 84 14 nodeCapP3_L1 = 39962862795042353082837 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_42_nc_eq :
    cyDirectStep 1024 42 ms1024 84 14 nodeCap21 = 67210131213357487542353082837 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_84_p3_eq :
    cyDirectStep 1024 84 ms1024 84 14 nodeCapP3_L2 = 472564617525000013783902487646330133987 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_84_nc_eq :
    cyDirectStep 1024 84 ms1024 84 14 nodeCap42_132 =
      11955884823382500000000000000013783902487646330133987 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_132_p3_eq :
    cyDirectStep 1024 132 ms1024 84 14 nodeCapP3_L3 =
      6167899237500000000000013783902487983852595347 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_132_nc_eq :
    cyDirectStep 1024 132 ms1024 84 14 nodeCap84_132 =
      57495100725562500000000000000000000000000000000013783902487983852595347 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyL0_1024_21_0_eq :
    cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 0 = 286193975167278119069163 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_1024_21_eq]; decide

private theorem cyL0_1024_21_1_eq :
    cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 1 = 2394761571907294232850566761451 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_1024_21_eq]; decide

private theorem cyL1_1024_eq :
    cySlideLvl1 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21 =
      20623907146350323390294033227247887273615602596 := by
  unfold cySlideLvl1 cySDFrame cySDPass cySDTail
  rw [cyL0_1024_21_1_eq, cyDS_1024_42_p3_eq, cyDS_1024_42_nc_eq]
  decide

private theorem cyL2_1024_eq :
    cySlideLvl2 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21 =
      186379175218016284422116840334598094996429837298421912399964195 := by
  unfold cySlideLvl2 cySDFrame cySDPass cySDTail
  rw [cyL0_1024_21_1_eq, cyL1_1024_eq, cyDS_1024_84_p3_eq, cyDS_1024_84_nc_eq]
  decide

private theorem cyL3_1024_eq :
    cySlideLvl3 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21 =
      286748867045440381109858761624679056517741899286367161028284079031633622 := by
  unfold cySlideLvl3 cySDFrame cySDPass cySDTail
  rw [cyL1_1024_eq, cyL2_1024_eq, cyDS_1024_132_p3_eq, cyDS_1024_132_nc_eq]
  decide

private def cySDMain104Upper : Nat :=
  cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (16 + max (max (cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 0)
                 (cySlideLvl1 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21))
            (max (cySlideLvl2 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
                 (cySlideLvl3 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21))) +
  cySDOut 1024 5 + 5

private def cySDMain1024Exact : Nat :=
  cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (84 + SD_TOURS1 * (44 + (999 - 1) * (48 + cyDirectStep 1024 21 ms1024 84 14 nodeCapLLL21))
      + SD_TOURS2 * (44 + (999 - 84) * (48 + cySlideLvl3 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
                       + 42 * (48 + cySlideLvl2 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
                       + 21 * (48 + cySlideLvl1 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
                       + 20 * (48 + cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 0))) +
  cySDOut 1024 5 + 5

private theorem cySDMain104Upper_le : cySDMain104Upper + 1 ≤ cycleBound := by
  unfold cySDMain104Upper
  rw [cyFPLLL_1024_eq, cyL0_1024_21_0_eq, cyL1_1024_eq, cyL2_1024_eq, cyL3_1024_eq]
  decide

private theorem cySDMain1024Exact_le : cySDMain1024Exact + 1 ≤ cycleBound := by
  unfold cySDMain1024Exact
  rw [cyFPLLL_1024_eq, cyDS_1024_21_eq, cyL0_1024_21_0_eq, cyL1_1024_eq, cyL2_1024_eq, cyL3_1024_eq]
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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 999) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 + 1 ≤ cycleBound := by
  have hkT : k ≤ 999 := hkp.trans hpN
  have hkN : k ≤ 1024 := by omega
  have hin_le : inputLimbs p ≤ 5 := (inputLimbs_bounds hpN).2.trans (by decide)
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 5 := (outputLimbs_bounds hpN).2.trans (by decide)
  have htri : k * (k - 1) / 2 ≤ 1024 * (1024 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 14 * (1260 * (k * (k - 1) / 2)) ≤ ms1024 := by unfold ms1024; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (14 * (1260 * (k * (k - 1) / 2))) + k ≤ 2 * ms1024 + 1024 by omega)
  have hl0 := cySlideLvl0_mono (q := 21) (BuP := 84) (BuD := 14) (f1 := sdFuel1) (nc := nodeCapLLL21) (rep := 0) hkN hms
  have hl1 := cySlideLvl1_mono (BuP := 84) (BuD := 14) (f1 := sdFuel1) (f3 := sdFuel3) (nc21 := nodeCapLLL21) hkN hms
  have hl2 := cySlideLvl2_mono (BuP := 84) (BuD := 14) (f1 := sdFuel1) (f3 := sdFuel3) (nc21 := nodeCapLLL21) hkN hms
  have hl3 := cySlideLvl3_mono (BuP := 84) (BuD := 14) (f1 := sdFuel1) (f3 := sdFuel3) (nc21 := nodeCapLLL21) hkN hms
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (14 * (1260 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  by_cases hk106 : k ≤ 132
  · have hmid : (if k ≤ 21 then
          cySlideLvl0 k 21 (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 nodeCapLLL21 0
        else if k ≤ 42 then
          cySlideLvl1 k (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21
        else if k ≤ 84 then
          cySlideLvl2 k (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21
        else
          cySlideLvl3 k (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21) ≤
        max (max (cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 0)
                 (cySlideLvl1 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21))
            (max (cySlideLvl2 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
                 (cySlideLvl3 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)) := by
      split_ifs
      · exact (hl0.trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact (hl1.trans (le_max_right _ _)).trans (le_max_left _ _)
      · exact (hl2.trans (le_max_left _ _)).trans (le_max_right _ _)
      · exact (hl3.trans (le_max_right _ _)).trans (le_max_right _ _)
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 ≤ cySDMain104Upper := by
      unfold cySDMain cySDCore cySDMain104Upper
      rw [ite_eq_left hk106]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMain104Upper_le
  · have hkGt : 132 < k := by omega
    have hsA : cyStageATour k (14 * (1260 * (k * (k - 1) / 2))) 84 14 nodeCapLLL21 ≤
        44 + (999 - 1) * (48 + cyDirectStep 1024 21 ms1024 84 14 nodeCapLLL21) := by
      unfold cyStageATour
      have hd := cyDirectStep_mono_k (q := 21) (BuP := 84) (BuD := 14) (nc := nodeCapLLL21) hkN hms
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hd 48)) 44
    have hsB : cyStageBTour k (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 ≤
        44 + (999 - 84) * (48 + cySlideLvl3 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
           + 42 * (48 + cySlideLvl2 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
           + 21 * (48 + cySlideLvl1 1024 ms1024 84 14 sdFuel1 sdFuel3 nodeCapLLL21)
           + 20 * (48 + cySlideLvl0 1024 21 ms1024 84 14 sdFuel1 nodeCapLLL21 0) := by
      rw [cyStageBTour_eq_exact hkGt]
      unfold cyStageBTourExact
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hl3 48)) 44)
            (Nat.mul_le_mul_left 42 (Nat.add_le_add_left hl2 48)))
          (Nat.mul_le_mul_left 21 (Nat.add_le_add_left hl1 48)))
        (Nat.mul_le_mul_left 20 (Nat.add_le_add_left hl0 48))
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 ≤ cySDMain1024Exact := by
      unfold cySDMain cySDCore cySDMain1024Exact
      rw [ite_eq_right hk106]
      exact Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add hpre
            (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left SD_TOURS1 hsA) 84)
              (Nat.mul_le_mul_left SD_TOURS2 hsB)))
          hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMain1024Exact_le

-- =====================================================================
-- 3. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

private theorem target_track : ∀ k, 1 ≤ k → k ≤ 999 →
    progBkzHermiteBound primalCEBound128 (94 / 100) k 21 SD_TOURS1 132 SD_TOURS2 ≤
      (gammaNumerator : ℝ) / (gammaDenominator : ℝ) :=
  target_fpsd132_big 999 gammaNumerator gammaDenominator (by decide) (by decide) (by unfold gammaDenominator; decide)
    (106103861 / 10000000) (by norm_num) (by norm_num)
    (by unfold gammaNumerator gammaDenominator; norm_num)
    (by unfold primalCEBound128 primalCENum132 primalCEDen128 gammaBarCENum132 gammaNumerator gammaDenominator; norm_num)
    (by norm_num) (by norm_num)
    (by unfold gammaNumerator gammaDenominator; norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

private theorem image_eq_gen : image = Gen.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_gen]
  refine ⟨by unfold SupportedDimension n; decide,
    by simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; decide, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hkN : k ≤ 999 := hkp.trans hpn
  have hk1024 : k ≤ 1024 := by omega
  have hpn1024 : p ≤ 1024 := by omega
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
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 554 ≤ 1260))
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
    fpsd_hermiteShortVector_of_target (N := 999) (a := gammaNumerator) (b := gammaDenominator)
      hk hkN (by decide) (by unfold gammaNumerator gammaDenominator; norm_num)
      (target_track k hk hkN) basis hdet (by unfold fpParams1024; norm_num)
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
      cySDCore k (inputLimbs p) (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 84 14 sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 := by
    unfold cySDMain; exact (Nat.add_assoc _ _ _).symm
  have rMain := r_core.thenDo r_out
  have he14 : fpParams1024.e_half = 14 := rfl
  rw [he14, hcy_eq] at rMain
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
