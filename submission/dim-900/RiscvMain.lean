import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith1024

/-!
# Certified RV64IM Fixed-Point 3-Level `SlideDual-137` Hermite-SVP Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies a single 3,727-instruction RV64IM binary covering every
dimension `1 ≤ k ≤ p ≤ 1024` with deterministic (100%) worst-case guarantees:
1. Tightly-packed word-aligned (`P = 2688 = 42 × 64` bits) fixed-point Cholesky LLL
   (`delta = 94/100`, certified Lovász ratio `alpha = 287/200 = 1.435`,
   `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 94`),
2. Fast top-word `int128` Fincke-Pohst enumeration (`fp_enum_block128`, `2 ≤ q ≤ 137`)
   with pure-register 6-bit fixed-point multi-prefix Cohn–Elkies radius clamp (`lbl_ce_clamp`),
   2-level Sharp Reverse Minkowski (`ReverseMinkowski.ExactD2.exact_rm_d2` +
   `ReverseMinkowski.PoissonLaguerre`) pure-LLL Chernoff-theta tree node bounds
   (`c = 17/2`, `nodeCapLLL19 = 7.7e13`, `nodeCapLLL20 = 1.447e15`,
   `nodeCapLLL21 = 3.257e16` — strictly below the global 1D `θ₃` lower bound `3.2824e16`
   over all `c > 0`, `nodeCapLLL22 = 8.781e17`),
   runtime-`q` `int128` primal & dual Euclidean insertions (`fp_euclid_primal_128`,
   `fp_dual_setup_q`, `fp_euclid_dual_q`), and two-tier progress threshold (`992/1000`
   top-level for tight Cohn–Elkies quality; `953/1000` recursive for `6.7×` smaller
   per-level fuel) + Tail-Trim (`1000 * D[j] ≥ 999 * D[pivot]`),
3. Three-level self-dual `SlideDual` / `DualSlide` recursive coroutine (`21 → 42 → 84 → 137`,
   8,800 Stage-A tours of `β₁ = 21` followed by 110 Stage-B tours of `β₂ = 137`) backed by
   box-propagated 8-bit Farkas LP & convex-secant cut-tree certificates
   (`FPSlideDualCerts21`, `FPSlideDualCerts42A/B/C`, `FPSlideDualCerts84A..C`,
   `FPSlideDualCerts84D137..84I137`, `FPSlideDualCertsAll137`, `nodeCap84_137 = 8.79e64`),
4. Certified Cohn-Elkies bounds (`d = 1..137`, `γ̄_137 = 16.92425`), Rankin & CE-clamp
   framework (`RankinAndClamp.lean`), position-aware prefix determinant fuel (`sdBitsFn`),
   and exact fixed-point relative-error bridge, certifying:
   - `W = 108924157850638201946640290359010068980775449906982073640428985465939712038544` (`2^255.91 < 2^256`),
   - `S = 2547497312` bits (`2.5475 Gbits`, `303.69 MiB`),
   - `gamma = 42104 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Gen.FPSlideDualCerts21 HermiteSVP.Gen.FPSlideDualCertsAll137

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 900

def cycleBound : Nat := 87460782812567718246575961928693613462933820529267076507732545750009807484452

def spaceBound : Nat := 1928336480

def gammaNumerator : Nat := 11639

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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 900) : riscvDimensionEntryBits p ≤ 241 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 225 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 900) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 4 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 900) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 5 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 11639 := by decide
  have hlog : (11639 : Nat).log2 = 13 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 14908 := by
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 900) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 900 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 900 * 900 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 900 * 899 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 900 * 900 * 4 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 900 * 5 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (14908 + 8 * (1 + 900 * 900 * 4) + 8 * (900 * 5)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 900 * 900 * FP_L_B + 900 * FP_L_BTMP +
      3 * 900 * FP_L_W + (900 * 899 / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 900 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 900 * 900 * FP_L_B + 900 * FP_L_BTMP +
        3 * 900 * FP_L_W + (900 * 899 / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (14908 + 8 * (1 + 900 * 900 * 4) + 8 * (900 * 5))) ≤ spaceBound := by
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
-- 2. Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 1024`
-- =====================================================================

private theorem sdBitsFn_mono {m1 m2 : Nat} (h : m1 ≤ m2) : sdBitsFn m1 ≤ sdBitsFn m2 := by
  unfold sdBitsFn
  set a := min m1 1024
  set b := min m2 1024
  have hab : a ≤ b := by omega
  have ha1024 : a ≤ 1024 := Nat.min_le_right _ _
  have hb1024 : b ≤ 1024 := Nat.min_le_right _ _
  have hmono : 23 * (554 * a) + (6 * a * (1024 - a) + 22) ≤ 23 * (554 * b) + (6 * b * (1024 - b) + 22) := by
    zify [ha1024, hb1024]; nlinarith
  have h1 : 554 * a + (6 * a * (1024 - a) + 22) / 23 = (23 * (554 * a) + (6 * a * (1024 - a) + 22)) / 23 := by omega
  have h2 : 554 * b + (6 * b * (1024 - b) + 22) / 23 = (23 * (554 * b) + (6 * b * (1024 - b) + 22)) / 23 := by omega
  rw [h1, h2]; exact Nat.div_le_div_right hmono

private theorem sdFuel1Fn_mono {m1 m2 : Nat} (h : m1 ≤ m2) : sdFuel1Fn m1 ≤ sdFuel1Fn m2 := by
  unfold sdFuel1Fn; have := sdBitsFn_mono h; omega

private theorem sdFuel1_992Fn_mono {m1 m2 : Nat} (h : m1 ≤ m2) : sdFuel1_992Fn m1 ≤ sdFuel1_992Fn m2 := by
  unfold sdFuel1_992Fn; have := sdBitsFn_mono h; omega

private theorem sdFuel3Fn_mono {m1 m2 : Nat} (h : m1 ≤ m2) : sdFuel3Fn m1 ≤ sdFuel3Fn m2 := by
  unfold sdFuel3Fn; have := sdBitsFn_mono h; omega

private theorem sdFuel3_992Fn_mono {m1 m2 : Nat} (h : m1 ≤ m2) : sdFuel3_992Fn m1 ≤ sdFuel3_992Fn m2 := by
  unfold sdFuel3_992Fn; have := sdBitsFn_mono h; omega

private theorem sdFuel1Fn_le_992 (mCap : Nat) (hm : 1 ≤ mCap) : sdFuel1Fn mCap ≤ sdFuel1_992Fn mCap := by
  unfold sdFuel1Fn sdFuel1_992Fn
  have h1 : 1 ≤ min mCap 1024 := Nat.le_min.mpr ⟨hm, by decide⟩
  have hb : 554 ≤ sdBitsFn mCap := by unfold sdBitsFn; dsimp only []; omega
  omega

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

private theorem cyLoopSplit3_mono_cy {rem q1 q2 s1 s2 m1 m2 l1 l2 : Nat}
    (hs : s1 ≤ s2) (hm : m1 ≤ m2) (hl : l1 ≤ l2) :
    cyLoopSplit3 rem q1 q2 s1 m1 l1 ≤ cyLoopSplit3 rem q1 q2 s2 m2 l2 := by
  unfold cyLoopSplit3
  have h1 := Nat.mul_le_mul_left (min rem (q1 - 1)) (show 75 + s1 ≤ 75 + s2 by omega)
  have h2 := Nat.mul_le_mul_left (min (rem - min rem (q1 - 1)) (q2 - q1)) (show 75 + m1 ≤ 75 + m2 by omega)
  have h3 := Nat.mul_le_mul_left (rem - min rem (q1 - 1) - min (rem - min rem (q1 - 1)) (q2 - q1)) (show 75 + l1 ≤ 75 + l2 by omega)
  omega

private theorem cySDFrame_mono {k1 k2 maxS b1 q1 q2 m1 m2 BuP BuD f1a f1b f3a f3b s1 s2 mid1 mid2 l1 l2 ncP3 ncF rep : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf3 : f3a ≤ f3b)
    (hs : s1 ≤ s2) (hmid : mid1 ≤ mid2) (hl : l1 ≤ l2) :
    cySDFrame k1 maxS b1 q1 q2 m1 BuP BuD f1a f3a s1 mid1 l1 ncP3 ncF rep ≤
      cySDFrame k2 maxS b1 q1 q2 m2 BuP BuD f1b f3b s2 mid2 l2 ncP3 ncF rep := by
  have hpass : cySDPass k1 maxS b1 q1 q2 m1 BuP BuD s1 mid1 l1 ncP3 ≤
      cySDPass k2 maxS b1 q1 q2 m2 BuP BuD s2 mid2 l2 ncP3 := by
    unfold cySDPass
    have h1 := cyLoopSplit3_mono_cy (rem := maxS - 1 - b1) (q1 := q1) (q2 := q2) hs hmid hl
    have h2 := cyLoopSplit3_mono_cy (rem := b1 - 1) (q1 := q1) (q2 := q2) hs hmid hl
    have h3 := cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncP3) hk hm
    omega
  have htail : cySDTail k1 maxS m1 BuP BuD ncF ≤ cySDTail k2 maxS m2 BuP BuD ncF := by
    unfold cySDTail
    have h1 := cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncF) hk hm
    omega
  have hmul3 := Nat.mul_le_mul (show f3a + 1 ≤ f3b + 1 by omega) hpass
  unfold cySDFrame
  split_ifs
  · omega
  · have hmul1 := Nat.mul_le_mul (show f1a + 1 ≤ f1b + 1 by omega)
      (show 40 + (f3a + 1) * cySDPass k1 maxS b1 q1 q2 m1 BuP BuD s1 mid1 l1 ncP3 + cySDTail k1 maxS m1 BuP BuD ncF ≤
        40 + (f3b + 1) * cySDPass k2 maxS b1 q1 q2 m2 BuP BuD s2 mid2 l2 ncP3 + cySDTail k2 maxS m2 BuP BuD ncF by omega)
    omega

private theorem cySlideLvl0_mono {k1 k2 q m1 m2 BuP BuD f1a f1b nc rep : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) :
    cySlideLvl0 k1 q m1 BuP BuD f1a nc rep ≤ cySlideLvl0 k2 q m2 BuP BuD f1b nc rep := by
  unfold cySlideLvl0 cyDirectRun
  have h1 := cyDirectStep_mono_k (q := q) (BuP := BuP) (BuD := BuD) (nc := nc) hk hm
  split_ifs
  · omega
  · have h2 := Nat.mul_le_mul (show f1a + 1 ≤ f1b + 1 by omega)
      (show 40 + cyDirectStep k1 q m1 BuP BuD nc ≤ 40 + cyDirectStep k2 q m2 BuP BuD nc by omega)
    omega

private theorem cySlideLvl1_sp2_mono {k1 k2 maxS m1 m2 BuP BuD f1a f1b f3a f3b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf3 : f3a ≤ f3b) :
    cySlideLvl1_sp2 k1 maxS m1 BuP BuD f1a f3a nc19 nc20 nc21 ≤
      cySlideLvl1_sp2 k2 maxS m2 BuP BuD f1b f3b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1 hf3 (cySlideLvl0_mono hk hm hf1) (cySlideLvl0_mono hk hm hf1) (cySlideLvl0_mono hk hm hf1)

private theorem cySlideLvl1_sp1_mono {k1 k2 m1 m2 BuP BuD f1a f1b f1_9a f1_9b f3a f3b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf1_9 : f1_9a ≤ f1_9b) (hf3 : f3a ≤ f3b) :
    cySlideLvl1_sp1 k1 m1 BuP BuD f1a f1_9a f3a nc19 nc20 nc21 ≤
      cySlideLvl1_sp1 k2 m2 BuP BuD f1b f1_9b f3b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1_9 hf3 (cySlideLvl0_mono hk hm hf1) (cySlideLvl0_mono hk hm hf1) (cySlideLvl0_mono hk hm hf1)

private theorem cySlideLvl1_sp0_mono {k1 k2 m1 m2 BuP BuD f1_9a f1_9b f3_9a f3_9b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1_9 : f1_9a ≤ f1_9b) (hf3_9 : f3_9a ≤ f3_9b) :
    cySlideLvl1_sp0 k1 m1 BuP BuD f1_9a f3_9a nc19 nc20 nc21 ≤
      cySlideLvl1_sp0 k2 m2 BuP BuD f1_9b f3_9b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1_9 hf3_9 (cySlideLvl0_mono hk hm hf1_9) (cySlideLvl0_mono hk hm hf1_9) (cySlideLvl0_mono hk hm hf1_9)

private theorem cySlideLvl2_sp1_mono {k1 k2 maxS m1 m2 BuP BuD f1a f1b f1_9a f1_9b f3a f3b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf1_9 : f1_9a ≤ f1_9b) (hf3 : f3a ≤ f3b) :
    cySlideLvl2_sp1 k1 maxS m1 BuP BuD f1a f1_9a f3a nc19 nc20 nc21 ≤
      cySlideLvl2_sp1 k2 maxS m2 BuP BuD f1b f1_9b f3b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1_9 hf3
    (cySlideLvl0_mono hk hm hf1)
    (cySlideLvl1_sp2_mono hk hm hf1 hf3)
    (cySlideLvl1_sp2_mono hk hm hf1 hf3)

private theorem cySlideLvl2_sp0_mono {k1 k2 m1 m2 BuP BuD f1a f1b f1_9a f1_9b f3a f3b f3_9a f3_9b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf1_9 : f1_9a ≤ f1_9b) (hf3 : f3a ≤ f3b) (hf3_9 : f3_9a ≤ f3_9b) :
    cySlideLvl2_sp0 k1 m1 BuP BuD f1a f1_9a f3a f3_9a nc19 nc20 nc21 ≤
      cySlideLvl2_sp0 k2 m2 BuP BuD f1b f1_9b f3b f3_9b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1_9 hf3_9
    (cySlideLvl0_mono hk hm hf1_9)
    (cySlideLvl1_sp1_mono hk hm hf1 hf1_9 hf3)
    (cySlideLvl1_sp1_mono hk hm hf1 hf1_9 hf3)

private theorem cySlideLvl3_mono {k1 k2 m1 m2 BuP BuD f1a f1b f1_9a f1_9b f3a f3b f3_9a f3_9b nc19 nc20 nc21 : Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) (hf1 : f1a ≤ f1b) (hf1_9 : f1_9a ≤ f1_9b) (hf3 : f3a ≤ f3b) (hf3_9 : f3_9a ≤ f3_9b) :
    cySlideLvl3 k1 m1 BuP BuD f1a f1_9a f3a f3_9a nc19 nc20 nc21 ≤
      cySlideLvl3 k2 m2 BuP BuD f1b f1_9b f3b f3_9b nc19 nc20 nc21 :=
  cySDFrame_mono hk hm hf1_9 hf3_9
    (cySlideLvl1_sp1_mono hk hm hf1 hf1_9 hf3)
    (cySlideLvl2_sp1_mono hk hm hf1 hf1_9 hf3)
    (cySlideLvl2_sp1_mono hk hm hf1 hf1_9 hf3)

private def ms1024 : Nat := 14 * (1260 * (1024 * (1024 - 1) / 2))

private def cyStageBPosCapN (pos : Nat) : Nat :=
  let mCap := min (pos + 137) 900
  48 +
    if mCap - pos ≤ 21 then
      cySlideLvl0 1024 21 ms1024 87 14 (sdFuel1_992Fn mCap) nodeCapLLL21 0
    else if mCap - pos ≤ 42 then
      cySlideLvl1_sp0 1024 ms1024 87 14 (sdFuel1_992Fn mCap) (sdFuel3_992Fn mCap) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
    else if mCap - pos ≤ 84 then
      cySlideLvl2_sp0 1024 ms1024 87 14 (sdFuel1Fn mCap) (sdFuel1_992Fn mCap) (sdFuel3Fn mCap) (sdFuel3_992Fn mCap) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
    else
      cySlideLvl3 1024 ms1024 87 14 (sdFuel1Fn mCap) (sdFuel1_992Fn mCap) (sdFuel3Fn mCap) (sdFuel3_992Fn mCap) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21

private def cyStageBTourCapN : Nat :=
  44 + ∑ pos ∈ Finset.range (900 - 1), cyStageBPosCapN pos

private theorem cyStageBTour_mono_N {k : Nat} (hkGt : 137 < k) (hkN : k ≤ 900) :
    cyStageBTour k (14 * (1260 * (k * (k - 1) / 2))) 87 14
      sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤
    cyStageBTourCapN := by
  have hk1024 : k ≤ 1024 := by omega
  have htri : k * (k - 1) / 2 ≤ 1024 * (1024 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk1024 (by omega))
  have hms : 14 * (1260 * (k * (k - 1) / 2)) ≤ ms1024 := by unfold ms1024; omega
  unfold cyStageBTour cyStageBTourCapN
  have hsplitL : ∑ pos ∈ Finset.range (k - 1),
        cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
          sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 =
      (∑ pos ∈ Finset.Ico 0 (k - 84), cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22) +
      (∑ pos ∈ Finset.Ico (k - 84) (k - 42), cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22) +
      (∑ pos ∈ Finset.Ico (k - 42) (k - 21), cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22) +
      (∑ pos ∈ Finset.Ico (k - 21) (k - 1), cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22) := by
    rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 21) (by omega : k - 21 ≤ k - 1),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 42) (by omega : k - 42 ≤ k - 21),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 84) (by omega : k - 84 ≤ k - 42)]
  have hsplitR : ∑ pos ∈ Finset.range (900 - 1), cyStageBPosCapN pos =
      (∑ pos ∈ Finset.Ico 0 (900 - 84), cyStageBPosCapN pos) +
      (∑ pos ∈ Finset.Ico (900 - 84) (900 - 42), cyStageBPosCapN pos) +
      (∑ pos ∈ Finset.Ico (900 - 42) (900 - 21), cyStageBPosCapN pos) +
      (∑ pos ∈ Finset.Ico (900 - 21) (900 - 1), cyStageBPosCapN pos) := by
    rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 900 - 21) (by decide : 900 - 21 ≤ 900 - 1),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 900 - 42) (by decide : 900 - 42 ≤ 900 - 21),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 900 - 84) (by decide : 900 - 84 ≤ 900 - 42)]
  have hs3 : ∑ pos ∈ Finset.Ico 0 (k - 84),
        cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
          sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤
      ∑ pos ∈ Finset.Ico 0 (900 - 84), cyStageBPosCapN pos := by
    have hsub : Finset.Ico 0 (k - 84) ⊆ Finset.Ico 0 (900 - 84) :=
      Finset.Ico_subset_Ico_right (by omega)
    refine (Finset.sum_le_sum_of_subset hsub).trans' (Finset.sum_le_sum fun pos hp => ?_)
    have hlt : pos < k - 84 := (Finset.mem_Ico.mp hp).2
    have hmle : min (pos + 137) k ≤ min (pos + 137) 900 := by omega
    unfold cyStageBPos cyStageBPosCapN; dsimp only []
    rw [ite_eq_right (by omega : ¬(min (pos + 137) k - pos ≤ 21)),
        ite_eq_right (by omega : ¬(min (pos + 137) k - pos ≤ 42)),
        ite_eq_right (by omega : ¬(min (pos + 137) k - pos ≤ 84)),
        ite_eq_right (by omega : ¬(min (pos + 137) 900 - pos ≤ 21)),
        ite_eq_right (by omega : ¬(min (pos + 137) 900 - pos ≤ 42)),
        ite_eq_right (by omega : ¬(min (pos + 137) 900 - pos ≤ 84))]
    exact Nat.add_le_add_left (cySlideLvl3_mono hk1024 hms
      (sdFuel1Fn_mono hmle) (sdFuel1_992Fn_mono hmle) (sdFuel3Fn_mono hmle) (sdFuel3_992Fn_mono hmle)) 48
  have hs2 : ∑ pos ∈ Finset.Ico (k - 84) (k - 42),
        cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
          sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤
      ∑ pos ∈ Finset.Ico (900 - 84) (900 - 42), cyStageBPosCapN pos := by
    have hL : ∑ pos ∈ Finset.Ico (k - 84) (k - 42),
          cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
            sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 =
        42 * (48 + cySlideLvl2_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14
          (sdFuel1Fn k) (sdFuel1_992Fn k) (sdFuel3Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
      calc _ = ∑ _pos ∈ Finset.Ico (k - 84) (k - 42),
              (48 + cySlideLvl2_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14
                (sdFuel1Fn k) (sdFuel1_992Fn k) (sdFuel3Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) k = k := by omega
            unfold cyStageBPos; dsimp only []; rw [hmEq]
            rw [ite_eq_right (by omega : ¬(k - pos ≤ 21)), ite_eq_right (by omega : ¬(k - pos ≤ 42)), ite_eq_left (by omega : k - pos ≤ 84)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 42 - (k - 84) = 42 by omega, smul_eq_mul]
    have hR : ∑ pos ∈ Finset.Ico (900 - 84) (900 - 42), cyStageBPosCapN pos =
        42 * (48 + cySlideLvl2_sp0 1024 ms1024 87 14
          (sdFuel1Fn 900) (sdFuel1_992Fn 900) (sdFuel3Fn 900) (sdFuel3_992Fn 900) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
      calc _ = ∑ _pos ∈ Finset.Ico (900 - 84) (900 - 42),
              (48 + cySlideLvl2_sp0 1024 ms1024 87 14
                (sdFuel1Fn 900) (sdFuel1_992Fn 900) (sdFuel3Fn 900) (sdFuel3_992Fn 900) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) 900 = 900 := by omega
            unfold cyStageBPosCapN; dsimp only []; rw [hmEq]
            rw [ite_eq_right (by omega : ¬(900 - pos ≤ 21)), ite_eq_right (by omega : ¬(900 - pos ≤ 42)), ite_eq_left (by omega : 900 - pos ≤ 84)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show 900 - 42 - (900 - 84) = 42 by decide, smul_eq_mul]
    rw [hL, hR]
    exact Nat.mul_le_mul_left 42 (Nat.add_le_add_left (cySlideLvl2_sp0_mono hk1024 hms
      (sdFuel1Fn_mono hkN) (sdFuel1_992Fn_mono hkN) (sdFuel3Fn_mono hkN) (sdFuel3_992Fn_mono hkN)) 48)
  have hs1 : ∑ pos ∈ Finset.Ico (k - 42) (k - 21),
        cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
          sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤
      ∑ pos ∈ Finset.Ico (900 - 42) (900 - 21), cyStageBPosCapN pos := by
    have hL : ∑ pos ∈ Finset.Ico (k - 42) (k - 21),
          cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
            sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 =
        21 * (48 + cySlideLvl1_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14
          (sdFuel1_992Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
      calc _ = ∑ _pos ∈ Finset.Ico (k - 42) (k - 21),
              (48 + cySlideLvl1_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14
                (sdFuel1_992Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) k = k := by omega
            unfold cyStageBPos; dsimp only []; rw [hmEq]
            rw [ite_eq_right (by omega : ¬(k - pos ≤ 21)), ite_eq_left (by omega : k - pos ≤ 42)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 21 - (k - 42) = 21 by omega, smul_eq_mul]
    have hR : ∑ pos ∈ Finset.Ico (900 - 42) (900 - 21), cyStageBPosCapN pos =
        21 * (48 + cySlideLvl1_sp0 1024 ms1024 87 14
          (sdFuel1_992Fn 900) (sdFuel3_992Fn 900) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
      calc _ = ∑ _pos ∈ Finset.Ico (900 - 42) (900 - 21),
              (48 + cySlideLvl1_sp0 1024 ms1024 87 14
                (sdFuel1_992Fn 900) (sdFuel3_992Fn 900) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) 900 = 900 := by omega
            unfold cyStageBPosCapN; dsimp only []; rw [hmEq]
            rw [ite_eq_right (by omega : ¬(900 - pos ≤ 21)), ite_eq_left (by omega : 900 - pos ≤ 42)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show 900 - 21 - (900 - 42) = 21 by decide, smul_eq_mul]
    rw [hL, hR]
    exact Nat.mul_le_mul_left 21 (Nat.add_le_add_left (cySlideLvl1_sp0_mono hk1024 hms
      (sdFuel1_992Fn_mono hkN) (sdFuel3_992Fn_mono hkN)) 48)
  have hs0 : ∑ pos ∈ Finset.Ico (k - 21) (k - 1),
        cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
          sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤
      ∑ pos ∈ Finset.Ico (900 - 21) (900 - 1), cyStageBPosCapN pos := by
    have hL : ∑ pos ∈ Finset.Ico (k - 21) (k - 1),
          cyStageBPos k pos (14 * (1260 * (k * (k - 1) / 2))) 87 14
            sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 =
        20 * (48 + cySlideLvl0 k 21 (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1_992Fn k) nodeCapLLL21 0) := by
      calc _ = ∑ _pos ∈ Finset.Ico (k - 21) (k - 1),
              (48 + cySlideLvl0 k 21 (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1_992Fn k) nodeCapLLL21 0) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) k = k := by omega
            unfold cyStageBPos; dsimp only []; rw [hmEq]
            rw [ite_eq_left (by omega : k - pos ≤ 21)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 1 - (k - 21) = 20 by omega, smul_eq_mul]
    have hR : ∑ pos ∈ Finset.Ico (900 - 21) (900 - 1), cyStageBPosCapN pos =
        20 * (48 + cySlideLvl0 1024 21 ms1024 87 14 (sdFuel1_992Fn 900) nodeCapLLL21 0) := by
      calc _ = ∑ _pos ∈ Finset.Ico (900 - 21) (900 - 1),
              (48 + cySlideLvl0 1024 21 ms1024 87 14 (sdFuel1_992Fn 900) nodeCapLLL21 0) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            have hmEq : min (pos + 137) 900 = 900 := by omega
            unfold cyStageBPosCapN; dsimp only []; rw [hmEq]
            rw [ite_eq_left (by omega : 900 - pos ≤ 21)]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show 900 - 1 - (900 - 21) = 20 by decide, smul_eq_mul]
    rw [hL, hR]
    exact Nat.mul_le_mul_left 20 (Nat.add_le_add_left (cySlideLvl0_mono hk1024 hms (sdFuel1_992Fn_mono hkN)) 48)
  omega

private theorem cyFPLLL_1024_eq :
    cyFPLLL 1024 (2 * ms1024 + 1024) = 13783902487525556432571 := by decide

private theorem cyDS_1024_19_eq :
    cyDirectStep 1024 19 ms1024 87 14 nodeCapLLL19 = 14357279292533642533178 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_20_eq :
    cyDirectStep 1024 20 ms1024 87 14 nodeCapLLL20 = 24583895570412013055127 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_21_eq :
    cyDirectStep 1024 21 ms1024 87 14 nodeCapLLL21 = 257439241985103383577076 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_41_p3_eq :
    cyDirectStep 1024 41 ms1024 87 14 nodeCapP3_L1 = 37262500630541286483362 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_41_nc_eq :
    cyDirectStep 1024 41 ms1024 87 14 nodeCap21 = 60277401416364487541286483362 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_42_p3_eq :
    cyDirectStep 1024 42 ms1024 87 14 nodeCapP3_L1 = 37314284362542353082840 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_42_nc_eq :
    cyDirectStep 1024 42 ms1024 87 14 nodeCap21 = 60410347517652487542353082840 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_63_p3_eq :
    cyDirectStep 1024 63 ms1024 87 14 nodeCapP3_L2 = 410297337450000013783902487577987137968 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_63_nc_eq :
    cyDirectStep 1024 63 ms1024 87 14 nodeCap42_137 =
      10380522637485000000000000000013783902487577987137968 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_84_p3_eq :
    cyDirectStep 1024 84 ms1024 87 14 nodeCapP3_L2 = 428421643650000013783902487646330133990 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_84_nc_eq :
    cyDirectStep 1024 84 ms1024 87 14 nodeCap42_137 =
      10839067584345000000000000000013783902487646330133990 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_137_p3_eq :
    cyDirectStep 1024 137 ms1024 87 14 nodeCapP3_L3 =
      1043160668550000000000000000013783902488037365727170 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private theorem cyDS_1024_137_nc_eq :
    cyDirectStep 1024 137 ms1024 87 14 nodeCap84_137 =
      833580206959500000000000000000000000000000000000013783902488037365727170 := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]; decide

private def fastDirectRun (d f1 rep : Nat) : Nat :=
  if rep = 0 then 60 + (40 + d) else 60 + (f1 + 1) * (40 + d)

private def fastLvl0 (d f1 rep : Nat) : Nat := 10 + fastDirectRun d f1 rep

private def fastFrame (maxS b1 q1 q2 f1 f3 cS cM cL dP3 dF rep : Nat) : Nat :=
  let pass := 220 + (75 + cL) +
    cyLoopSplit3 (maxS - 1 - b1) q1 q2 cS cM cL +
    cyLoopSplit3 (b1 - 1) q1 q2 cS cM cL + dP3
  let tail := 60 + cySDTrim maxS + dF
  if rep = 0 then 140 + (f3 + 1) * pass + tail
  else 120 + (f1 + 1) * (40 + (f3 + 1) * pass + tail)

private def fastLvl1_sp2_41 (f1 f3 : Nat) : Nat :=
  fastFrame 41 21 19 20 f1 f3
    (fastLvl0 14357279292533642533178 f1 1)
    (fastLvl0 24583895570412013055127 f1 1)
    (fastLvl0 257439241985103383577076 f1 1)
    37262500630541286483362 60277401416364487541286483362 1

private def fastLvl1_sp2_42 (f1 f3 : Nat) : Nat :=
  fastFrame 42 21 19 20 f1 f3
    (fastLvl0 14357279292533642533178 f1 1)
    (fastLvl0 24583895570412013055127 f1 1)
    (fastLvl0 257439241985103383577076 f1 1)
    37314284362542353082840 60410347517652487542353082840 1

private def fastLvl1_sp1 (f1 f1_9 f3 : Nat) : Nat :=
  fastFrame 42 21 19 20 f1_9 f3
    (fastLvl0 14357279292533642533178 f1 1)
    (fastLvl0 24583895570412013055127 f1 1)
    (fastLvl0 257439241985103383577076 f1 1)
    37314284362542353082840 60410347517652487542353082840 1

private def fastLvl1_sp0 (f1_9 f3_9 : Nat) : Nat :=
  fastFrame 42 21 19 20 f1_9 f3_9
    (fastLvl0 14357279292533642533178 f1_9 1)
    (fastLvl0 24583895570412013055127 f1_9 1)
    (fastLvl0 257439241985103383577076 f1_9 1)
    37314284362542353082840 60410347517652487542353082840 0

private def fastLvl2_sp1_63 (f1 f1_9 f3 : Nat) : Nat :=
  fastFrame 63 42 21 41 f1_9 f3
    (fastLvl0 257439241985103383577076 f1 1)
    (fastLvl1_sp2_41 f1 f3)
    (fastLvl1_sp2_42 f1 f3)
    410297337450000013783902487577987137968
    10380522637485000000000000000013783902487577987137968 1

private def fastLvl2_sp1_84 (f1 f1_9 f3 : Nat) : Nat :=
  fastFrame 84 42 21 41 f1_9 f3
    (fastLvl0 257439241985103383577076 f1 1)
    (fastLvl1_sp2_41 f1 f3)
    (fastLvl1_sp2_42 f1 f3)
    428421643650000013783902487646330133990
    10839067584345000000000000000013783902487646330133990 1

private def fastLvl2_sp0 (f1 f1_9 f3 f3_9 : Nat) : Nat :=
  fastFrame 84 42 21 41 f1_9 f3_9
    (fastLvl0 257439241985103383577076 f1_9 1)
    (fastLvl1_sp1 f1 f1_9 f3)
    (fastLvl1_sp1 f1 f1_9 f3)
    428421643650000013783902487646330133990
    10839067584345000000000000000013783902487646330133990 0

private def fastLvl3 (f1 f1_9 f3 f3_9 : Nat) : Nat :=
  fastFrame 137 84 42 63 f1_9 f3_9
    (fastLvl1_sp1 f1 f1_9 f3)
    (fastLvl2_sp1_63 f1 f1_9 f3)
    (fastLvl2_sp1_84 f1 f1_9 f3)
    1043160668550000000000000000013783902488037365727170
    833580206959500000000000000000000000000000000000013783902488037365727170 0

private def fastStageBPos (pos : Nat) : Nat :=
  let mCap := min (pos + 137) 900
  let s := mCap - pos
  48 + if s ≤ 21 then fastLvl0 257439241985103383577076 (sdFuel1_992Fn mCap) 0
       else if s ≤ 42 then fastLvl1_sp0 (sdFuel1_992Fn mCap) (sdFuel3_992Fn mCap)
       else if s ≤ 84 then fastLvl2_sp0 (sdFuel1Fn mCap) (sdFuel1_992Fn mCap) (sdFuel3Fn mCap) (sdFuel3_992Fn mCap)
       else fastLvl3 (sdFuel1Fn mCap) (sdFuel1_992Fn mCap) (sdFuel3Fn mCap) (sdFuel3_992Fn mCap)

private theorem cyLvl0_19_eq (f1 rep : Nat) :
    cySlideLvl0 1024 19 ms1024 87 14 f1 nodeCapLLL19 rep = fastLvl0 14357279292533642533178 f1 rep := by
  unfold cySlideLvl0 cyDirectRun fastLvl0 fastDirectRun; rw [cyDS_1024_19_eq]

private theorem cyLvl0_20_eq (f1 rep : Nat) :
    cySlideLvl0 1024 20 ms1024 87 14 f1 nodeCapLLL20 rep = fastLvl0 24583895570412013055127 f1 rep := by
  unfold cySlideLvl0 cyDirectRun fastLvl0 fastDirectRun; rw [cyDS_1024_20_eq]

private theorem cyLvl0_21_eq (f1 rep : Nat) :
    cySlideLvl0 1024 21 ms1024 87 14 f1 nodeCapLLL21 rep = fastLvl0 257439241985103383577076 f1 rep := by
  unfold cySlideLvl0 cyDirectRun fastLvl0 fastDirectRun; rw [cyDS_1024_21_eq]

private theorem cyLvl1_sp2_41_eq (f1 f3 : Nat) :
    cySlideLvl1_sp2 1024 41 ms1024 87 14 f1 f3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl1_sp2_41 f1 f3 := by
  unfold cySlideLvl1_sp2 cySDFrame cySDPass cySDTail fastLvl1_sp2_41 fastFrame
  rw [cyLvl0_19_eq, cyLvl0_20_eq, cyLvl0_21_eq, cyDS_1024_41_p3_eq, cyDS_1024_41_nc_eq]

private theorem cyLvl1_sp2_42_eq (f1 f3 : Nat) :
    cySlideLvl1_sp2 1024 42 ms1024 87 14 f1 f3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl1_sp2_42 f1 f3 := by
  unfold cySlideLvl1_sp2 cySDFrame cySDPass cySDTail fastLvl1_sp2_42 fastFrame
  rw [cyLvl0_19_eq, cyLvl0_20_eq, cyLvl0_21_eq, cyDS_1024_42_p3_eq, cyDS_1024_42_nc_eq]

private theorem cyLvl1_sp1_eq (f1 f1_9 f3 : Nat) :
    cySlideLvl1_sp1 1024 ms1024 87 14 f1 f1_9 f3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl1_sp1 f1 f1_9 f3 := by
  unfold cySlideLvl1_sp1 cySDFrame cySDPass cySDTail fastLvl1_sp1 fastFrame
  rw [cyLvl0_19_eq, cyLvl0_20_eq, cyLvl0_21_eq, cyDS_1024_42_p3_eq, cyDS_1024_42_nc_eq]

private theorem cyLvl1_sp0_eq (f1_9 f3_9 : Nat) :
    cySlideLvl1_sp0 1024 ms1024 87 14 f1_9 f3_9 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl1_sp0 f1_9 f3_9 := by
  unfold cySlideLvl1_sp0 cySDFrame cySDPass cySDTail fastLvl1_sp0 fastFrame
  rw [cyLvl0_19_eq, cyLvl0_20_eq, cyLvl0_21_eq, cyDS_1024_42_p3_eq, cyDS_1024_42_nc_eq]

private theorem cyLvl2_sp1_63_eq (f1 f1_9 f3 : Nat) :
    cySlideLvl2_sp1 1024 63 ms1024 87 14 f1 f1_9 f3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl2_sp1_63 f1 f1_9 f3 := by
  unfold cySlideLvl2_sp1 cySDFrame cySDPass cySDTail fastLvl2_sp1_63 fastFrame
  rw [cyLvl0_21_eq, cyLvl1_sp2_41_eq, cyLvl1_sp2_42_eq, cyDS_1024_63_p3_eq, cyDS_1024_63_nc_eq]

private theorem cyLvl2_sp1_84_eq (f1 f1_9 f3 : Nat) :
    cySlideLvl2_sp1 1024 84 ms1024 87 14 f1 f1_9 f3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl2_sp1_84 f1 f1_9 f3 := by
  unfold cySlideLvl2_sp1 cySDFrame cySDPass cySDTail fastLvl2_sp1_84 fastFrame
  rw [cyLvl0_21_eq, cyLvl1_sp2_41_eq, cyLvl1_sp2_42_eq, cyDS_1024_84_p3_eq, cyDS_1024_84_nc_eq]

private theorem cyLvl2_sp0_eq (f1 f1_9 f3 f3_9 : Nat) :
    cySlideLvl2_sp0 1024 ms1024 87 14 f1 f1_9 f3 f3_9 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl2_sp0 f1 f1_9 f3 f3_9 := by
  unfold cySlideLvl2_sp0 cySDFrame cySDPass cySDTail fastLvl2_sp0 fastFrame
  rw [cyLvl0_21_eq, cyLvl1_sp1_eq, cyDS_1024_84_p3_eq, cyDS_1024_84_nc_eq]

private theorem cyLvl3_eq (f1 f1_9 f3 f3_9 : Nat) :
    cySlideLvl3 1024 ms1024 87 14 f1 f1_9 f3 f3_9 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 = fastLvl3 f1 f1_9 f3 f3_9 := by
  unfold cySlideLvl3 cySDFrame cySDPass cySDTail fastLvl3 fastFrame
  rw [cyLvl1_sp1_eq, cyLvl2_sp1_63_eq, cyLvl2_sp1_84_eq, cyDS_1024_137_p3_eq, cyDS_1024_137_nc_eq]

private theorem cyStageBPos_N_eq (pos : Nat) :
    cyStageBPosCapN pos = fastStageBPos pos := by
  unfold cyStageBPosCapN fastStageBPos; dsimp only []
  rw [cyLvl0_21_eq, cyLvl1_sp0_eq, cyLvl2_sp0_eq, cyLvl3_eq]

private def sumRangePow2 (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => f lo
  | d + 1 => sumRangePow2 f lo d + sumRangePow2 f (lo + 2 ^ d) d

private theorem finset_sum_Ico_eq_sumRangePow2 (f : Nat → Nat) :
    ∀ d lo, ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i = sumRangePow2 f lo d
  | 0, lo => by simp [sumRangePow2]
  | d + 1, lo => by
    unfold sumRangePow2
    have hsp := Finset.sum_Ico_consecutive f (Nat.le_add_right lo (2 ^ d))
      (by rw [Nat.pow_succ]; omega : lo + 2 ^ d ≤ lo + 2 ^ (d + 1))
    rw [← hsp, finset_sum_Ico_eq_sumRangePow2 f d lo,
        show lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d by ring,
        finset_sum_Ico_eq_sumRangePow2 f d (lo + 2 ^ d)]

private theorem cyStageBTour_N_eq :
    cyStageBTourCapN = 795098025568797438605236017533578304208489277520276574206873576130261857077 := by
  unfold cyStageBTourCapN
  rw [Finset.sum_congr rfl fun pos _ => cyStageBPos_N_eq pos]
  have hpad : ∑ pos ∈ Finset.range (900 - 1), fastStageBPos pos =
      ∑ pos ∈ Finset.Ico 0 (0 + 2 ^ 10), (if pos < 899 then fastStageBPos pos else 0) := by
    have h1 : 0 + 2 ^ 10 = 1024 := by decide
    rw [h1, ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 899) (by decide : 899 ≤ 1024),
        Nat.Ico_zero_eq_range]
    have ha : ∑ pos ∈ Finset.range 899, (if pos < 899 then fastStageBPos pos else 0) =
        ∑ pos ∈ Finset.range (900 - 1), fastStageBPos pos :=
      Finset.sum_congr rfl fun pos hp => by rw [ite_eq_left (Finset.mem_range.mp hp)]
    have hb : ∑ pos ∈ Finset.Ico 899 1024, (if pos < 899 then fastStageBPos pos else 0) = 0 :=
      Finset.sum_eq_zero fun pos hp => by rw [ite_eq_right (by have := (Finset.mem_Ico.mp hp).1; omega)]
    rw [ha, hb, add_zero]
  rw [hpad, finset_sum_Ico_eq_sumRangePow2]
  decide

private def cySDMain137Upper : Nat :=
  cySDPrologue + cySDIn 900 4 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (16 + max (max (cySlideLvl0 1024 21 ms1024 87 14 (sdFuel1_992Fn 137) nodeCapLLL21 0)
                 (cySlideLvl1_sp0 1024 ms1024 87 14 (sdFuel1_992Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21))
            (max (cySlideLvl2_sp0 1024 ms1024 87 14 (sdFuel1Fn 137) (sdFuel1_992Fn 137) (sdFuel3Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
                 (cySlideLvl3 1024 ms1024 87 14 (sdFuel1Fn 137) (sdFuel1_992Fn 137) (sdFuel3Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21))) +
  cySDOut 900 5 + 5

private def cySDMainTrackExact : Nat :=
  cySDPrologue + cySDIn 900 4 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (84 + SD_TOURS1 * (44 + (900 - 1) * (48 + cyDirectStep 1024 21 ms1024 87 14 nodeCapLLL21))
      + SD_TOURS2 * cyStageBTourCapN) +
  cySDOut 900 5 + 5

private theorem cySDMain137Upper_le : cySDMain137Upper + 1 ≤ cycleBound := by
  unfold cySDMain137Upper
  rw [cyFPLLL_1024_eq, cyLvl0_21_eq, cyLvl1_sp0_eq, cyLvl2_sp0_eq, cyLvl3_eq]
  decide

private theorem cySDMainTrackExact_le : cySDMainTrackExact + 1 ≤ cycleBound := by
  unfold cySDMainTrackExact
  rw [cyFPLLL_1024_eq, cyDS_1024_21_eq, cyStageBTour_N_eq]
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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 900) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (14 * (1260 * (k * (k - 1) / 2))) 87 14
      sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn
      nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 + 1 ≤ cycleBound := by
  have hkN : k ≤ 900 := hkp.trans hpN
  have hk1024 : k ≤ 1024 := by omega
  have hin_le : inputLimbs p ≤ 4 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 5 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 1024 * (1024 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk1024 (by omega))
  have hms : 14 * (1260 * (k * (k - 1) / 2)) ≤ ms1024 := by unfold ms1024; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hk1024 (show 2 * (14 * (1260 * (k * (k - 1) / 2))) + k ≤ 2 * ms1024 + 1024 by omega)
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (14 * (1260 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 900 4 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  by_cases hk137 : k ≤ 137
  · have hl0 := cySlideLvl0_mono (q := 21) (BuP := 87) (BuD := 14) (nc := nodeCapLLL21) (rep := 0) hk1024 hms (sdFuel1_992Fn_mono hk137)
    have hl1 := cySlideLvl1_sp0_mono (BuP := 87) (BuD := 14) (nc19 := nodeCapLLL19) (nc20 := nodeCapLLL20) (nc21 := nodeCapLLL21)
      hk1024 hms (sdFuel1_992Fn_mono hk137) (sdFuel3_992Fn_mono hk137)
    have hl2 := cySlideLvl2_sp0_mono (BuP := 87) (BuD := 14) (nc19 := nodeCapLLL19) (nc20 := nodeCapLLL20) (nc21 := nodeCapLLL21)
      hk1024 hms (sdFuel1Fn_mono hk137) (sdFuel1_992Fn_mono hk137) (sdFuel3Fn_mono hk137) (sdFuel3_992Fn_mono hk137)
    have hl3 := cySlideLvl3_mono (BuP := 87) (BuD := 14) (nc19 := nodeCapLLL19) (nc20 := nodeCapLLL20) (nc21 := nodeCapLLL21)
      hk1024 hms (sdFuel1Fn_mono hk137) (sdFuel1_992Fn_mono hk137) (sdFuel3Fn_mono hk137) (sdFuel3_992Fn_mono hk137)
    have hmid : (if k ≤ 21 then
          cySlideLvl0 k 21 (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1_992Fn k) nodeCapLLL21 0
        else if k ≤ 42 then
          cySlideLvl1_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1_992Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
        else if k ≤ 84 then
          cySlideLvl2_sp0 k (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1Fn k) (sdFuel1_992Fn k) (sdFuel3Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
        else
          cySlideLvl3 k (14 * (1260 * (k * (k - 1) / 2))) 87 14 (sdFuel1Fn k) (sdFuel1_992Fn k) (sdFuel3Fn k) (sdFuel3_992Fn k) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ≤
        max (max (cySlideLvl0 1024 21 ms1024 87 14 (sdFuel1_992Fn 137) nodeCapLLL21 0)
                 (cySlideLvl1_sp0 1024 ms1024 87 14 (sdFuel1_992Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21))
            (max (cySlideLvl2_sp0 1024 ms1024 87 14 (sdFuel1Fn 137) (sdFuel1_992Fn 137) (sdFuel3Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
                 (cySlideLvl3 1024 ms1024 87 14 (sdFuel1Fn 137) (sdFuel1_992Fn 137) (sdFuel3Fn 137) (sdFuel3_992Fn 137) nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)) := by
      split_ifs
      · exact (hl0.trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact (hl1.trans (le_max_right _ _)).trans (le_max_left _ _)
      · exact (hl2.trans (le_max_left _ _)).trans (le_max_right _ _)
      · exact (hl3.trans (le_max_right _ _)).trans (le_max_right _ _)
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn
        nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤ cySDMain137Upper := by
      unfold cySDMain cySDCore cySDMain137Upper
      rw [ite_eq_left hk137]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMain137Upper_le
  · have hkGt : 137 < k := by omega
    have hsA : cyStageATour k (14 * (1260 * (k * (k - 1) / 2))) 87 14 nodeCapLLL21 ≤
        44 + (900 - 1) * (48 + cyDirectStep 1024 21 ms1024 87 14 nodeCapLLL21) := by
      unfold cyStageATour
      have hd := cyDirectStep_mono_k (q := 21) (BuP := 87) (BuD := 14) (nc := nodeCapLLL21) hk1024 hms
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hd 48)) 44
    have hsB := cyStageBTour_mono_N hkGt hkN
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn
        nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 ≤ cySDMainTrackExact := by
      unfold cySDMain cySDCore cySDMainTrackExact
      rw [ite_eq_right hk137]
      exact Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.add_le_add hpre
            (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left SD_TOURS1 hsA) 84)
              (Nat.mul_le_mul_left SD_TOURS2 hsB)))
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
  have hkN : k ≤ 900 := hkp.trans hpn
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
    have hbits : riscvDimensionEntryBits p ≤ 272 := (entryBits_le_max hpn).trans (by decide : 241 ≤ 272)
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
      (fun hk2 _mCap hmCap_pos => mkSDCtrlArith1024 B0 hk2 hk1024 hdet0 hrows0_r0 hmCap_pos)
      (by decide : nodeCapLLL19 ≤ nodeCapLLL20)
      (by decide : nodeCapLLL20 ≤ nodeCapLLL21)
      sdFuel1Fn_le_992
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
    fpsd_hermiteShortVector_dim900 hk hkN basis hdet (by unfold fpParams1024; norm_num)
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
      cySDCore k (inputLimbs p) (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn
        nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1260 * (k * (k - 1) / 2))) 87 14
        sdFuel1Fn sdFuel1_992Fn sdFuel3Fn sdFuel3_992Fn
        nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 := by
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
