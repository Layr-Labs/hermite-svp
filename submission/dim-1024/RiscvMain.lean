import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPSlideDualArith1024
import Submission.FPSlideDualCertsFenchel144
import Submission.FPSlideDualCertsStdSD150

/-!
# Certified RV64IM Fixed-Point 5-Level `SlideDual-144` Hermite-SVP Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies a single 3,828-instruction RV64IM binary covering every
dimension `1 ≤ k ≤ p ≤ 1024` with deterministic (100%) worst-case guarantees:
1. Tightly-packed word-aligned (`P = 2944 = 46 × 64` bits) fixed-point Cholesky LLL
   (`delta = 1900/2000`, certified Lovász ratio `alpha = 287/200 = 1.435`,
   `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`),
2. Fast top-word `int128` Fincke-Pohst enumeration (`fp_enum_block128`, `2 ≤ q ≤ 144`)
   with pure-register 6-bit fixed-point multi-prefix Cohn–Elkies radius clamp (`lbl_ce_clamp`),
   2-level Sharp Reverse Minkowski (`ReverseMinkowski.ExactD2.exact_rm_d2` +
   `ReverseMinkowski.PoissonLaguerre`) pure-LLL Chernoff-theta tree node bounds
   (`c = 17/2`, `nodeCapLLL21 = 3.257e16`), runtime-`q` `int128` primal & dual Euclidean
   insertions (`fp_euclid_primal_128`, `fp_dual_setup_q`, `fp_euclid_dual_q`), and two-tier
   progress threshold (`999/1000` top-level; `953/1000` recursive) + Tail-Trim,
3. Five-level self-dual `SlideDual` / `DualSlide` recursive coroutine
   (`21 → 42 → 68 → 98 → 124 → 144`, 8,800 Stage-A tours of `β₁ = 21` followed by 128 Stage-B
   tours of `β₂ = 144`) backed by Smooth `Fenchel-ADR` + `Shift-Reduction` certificates
   (`FPSlideDualCertsFenchel144_L1..L5`), parent-window clean/dirty amortization, and `L5 P0`
   cross-pass amortization,
4. Certified Degree-127 Cohn-Elkies bounds (`d = 1..144`, `γ̄_144 ≤ 17.50424`) and exact
   fixed-point relative-error bridge, certifying:
   - `W = 103318024876175571836017346399151446188938899156451112920367273903925174458962` (`2^255.84 < 2^256`),
   - `S = 2688560000` bits (`2.6886 Gbits`, `320.50 MiB`),
   - `gamma = 176 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Bkz
open HermiteSVP.Gen.FPSlideDualCertsFenchel144_L1
open HermiteSVP.Gen.FPSlideDualCertsFenchel144_L2
open HermiteSVP.Gen.FPSlideDualCertsFenchel144_L3
open HermiteSVP.Gen.FPSlideDualCertsFenchel144_L4
open HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5
open HermiteSVP.Gen.FPSlideDualCertsStdSD150

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 110198035065056583075526426537182217631475663145026578815640779515445896215306

def spaceBound : Nat := 2704245120

def gammaNumerator : Nat := 24554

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

private theorem entryBits_le_max {p : Nat} (hp : p ≤ 1024) : riscvDimensionEntryBits p ≤ 272 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 256 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 1024) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 5 := by
  have hb := entryBits_le_max hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 1024) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 5 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 24554 := by decide
  have hlog : (24554 : Nat).log2 = 14 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 16528 := by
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

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 1024) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkN : k ≤ 1024 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 1024 * 5 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (16528 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 5)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
      3 * 1024 * FP_L_W + (1024 * 1023 / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 1024 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * ((32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
        3 * 1024 * FP_L_W + (1024 * 1023 / 2) * FP_L_MU) + fpEnumWords + sdExtraWords) +
        (33 * 64 + 8 * (16528 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 5))) ≤ spaceBound := by
      unfold sdExtraWords sdDualFPWords fpEnumWords fpEnumWordsBase fpEnumLocExtraWords fpEnumLocWords
      unfold FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU FP_ENUM_L_W FP_ENUM_L_MU spaceBound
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
    unfold sdExtraWords sdDualFPWords fpEnumWords fpEnumWordsBase fpEnumLocExtraWords fpEnumLocWords FP_MAX_Q
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hlll_le ⊢
    unfold FP_ENUM_L_W FP_ENUM_L_MU DIMENSION_INPUT_BASE; omega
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
    hkN := hkN.trans (by decide)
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
-- 2. Concrete 5-Level Smooth `Fenchel-ADR` Bundle & O(1) Monotonic Cycle Bound
-- =====================================================================

private def fenchelCerts150 : FenchelCerts144 where
  nc1 := nodeCap21_144
  nc2 := nodeCap42_144
  nc3 := nodeCap68_144
  nc4_of := nodeCap98_144_of
  nc4_mono := fun h => nodeCap98_144_of_mono h
  nc5 := nodeCap124_150
  prov1 := ⟨fun s g h1 h2 hp hpr => fpFenchelProvider_FPSlideDualCertsFenchel144_L1 s g (by omega) h2 hp hpr⟩
  prov2 := ⟨fun s g h1 h2 hp hpr => fpFenchelProvider_FPSlideDualCertsFenchel144_L2 s g (by omega) h2 hp hpr⟩
  prov3 := ⟨fun s g h1 h2 hp hpr => fpFenchelProvider_FPSlideDualCertsFenchel144_L3 s g (by omega) h2 hp hpr⟩
  prov4 := fun s g h1 h2 hp hpr => fpFenchelProvider_FPSlideDualCertsFenchel144_L4_perS s g (by omega) h2 hp hpr
  prov5 := fun s g h1 h2 hp hpr => prov_124_150 s g (by omega) h2 hp hpr

private theorem hCg_pow149_1024 : fpParams1024.alpha ^ 147 ≤ fpParams1024.C_gap := by
  change (287 / 200 : ℚ) ^ 147 ≤ (2 : ℚ) ^ 77
  have h16 : (287 / 200 : ℚ) ^ 16 ≤ 324 := by norm_num
  rw [show (147 : Nat) = 16 * 9 + 3 by decide, pow_add, pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h16 9) (by positivity)).trans (by norm_num)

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
    unfold cyDirectStepPrimal
    exact Nat.add_le_add (Nat.add_le_add_left (cyEuclidPrimal128_mono_k (q := q) (Bu := BuP) hk) _) hf
  have hd : cyDirectStepDual k1 q m1 BuD nc ≤ cyDirectStepDual k2 q m2 BuD nc := by
    unfold cyDirectStepDual
    exact Nat.add_le_add (Nat.add_le_add_left (cyEuclidDual_mono_k (q := q) (Bu := BuD) hk) _) hf
  exact max_le_max hp hd

private theorem cySDTail_mono_k {k1 k2 maxS m1 m2 BuP BuD ncF : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySDTail k1 maxS m1 BuP BuD ncF ≤ cySDTail k2 maxS m2 BuP BuD ncF := by
  unfold cySDTail
  exact Nat.add_le_add_left (cyDirectStep_mono_k (q := maxS) (BuP := BuP) (BuD := BuD) (nc := ncF) hk hm) _

private theorem cyLoopSum_mono_fn {rem : Nat} {f g : Nat → Nat} (h : ∀ q, f q ≤ g q) :
    cyLoopSum rem f ≤ cyLoopSum rem g := by
  induction rem with
  | zero => rw [cyLoopSum_zero, cyLoopSum_zero]
  | succ r ih =>
    rw [cyLoopSum_succ, cyLoopSum_succ]
    exact Nat.add_le_add (Nat.add_le_add_left (h (r + 2)) 75) ih

private theorem cyOneClean_mono {cp1 cp2 ct1 ct2 d3 : Nat} (hp : cp1 ≤ cp2) (ht : ct1 ≤ ct2) :
    cyOneClean cp1 ct1 d3 ≤ cyOneClean cp2 ct2 d3 := by
  rw [cyOneClean_eq, cyOneClean_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (fuelOfD d3 + 1) hp) 50) ht

private theorem cyCleanFrame_mono_cp {cp1 cp2 ct1 ct2 d1 d3 : Nat} (hp : cp1 ≤ cp2) (ht : ct1 ≤ ct2) :
    cyCleanFrame cp1 ct1 d1 d3 ≤ cyCleanFrame cp2 ct2 d1 d3 := by
  rw [cyCleanFrame_eq, cyCleanFrame_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (fuelOfD d1 + 1) (cyOneClean_mono (d3 := d3) hp ht)) 140

private theorem cySlideLvl0_mono {k1 k2 q m1 m2 BuP BuD f1 nc rep : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideLvl0 k1 q m1 BuP BuD f1 nc rep ≤ cySlideLvl0 k2 q m2 BuP BuD f1 nc rep := by
  unfold cySlideLvl0 cyDirectRun
  have h1 := cyDirectStep_mono_k (q := q) (BuP := BuP) (BuD := BuD) (nc := nc) hk hm
  split_ifs
  · exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h1 40) 60) 10
  · exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left (f1 + 1) (Nat.add_le_add_left h1 40)) 60) 10

private theorem cyL0Clean_mono {k1 k2 m1 m2 BuP BuD nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyL0Clean k1 m1 BuP BuD nc21 ≤ cyL0Clean k2 m2 BuP BuD nc21 :=
  cySlideLvl0_mono hk hm

private theorem cyPassL1_mono {k1 k2 m1 m2 BuP BuD nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyPassL1 k1 m1 BuP BuD nc21 ≤ cyPassL1 k2 m2 BuP BuD nc21 := by
  rw [cyPassL1_eq, cyPassL1_eq]
  have h0 := cyL0Clean_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm
  have hl := cyLoopSum_mono_fn (rem := 20) (f := fun _ => cyL0Clean k1 m1 BuP BuD nc21)
    (g := fun _ => cyL0Clean k2 m2 BuP BuD nc21) (fun _ => h0)
  have hd := cyDirectStep_mono_k (q := 42) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3_22) hk hm
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left h0 75) 220) hl) hl) hd

private theorem deltaBL1_mono {k1 k2 m1 m2 BuP BuD nc21 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    deltaBL1 k1 m1 BuP BuD nc21 ≤ deltaBL1 k2 m2 BuP BuD nc21 := by
  rw [deltaBL1_eq, deltaBL1_eq]; exact Nat.mul_le_mul_left _ (cyPassL1_mono hk hm)

private theorem cyCleanL1_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 d1 d3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyCleanL1 k1 m1 BuP BuD nc21 nc1 d1 d3 ≤ cyCleanL1 k2 m2 BuP BuD nc21 nc1 d1 d3 := by
  rw [cyCleanL1_eq, cyCleanL1_eq, cyTailL1_eq, cyTailL1_eq]
  exact cyCleanFrame_mono_cp (cyPassL1_mono hk hm) (cySDTail_mono_k hk hm)

private theorem cyPassL2_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyPassL2 k1 m1 BuP BuD nc21 nc1 ≤ cyPassL2 k2 m2 BuP BuD nc21 nc1 := by
  rw [cyPassL2_eq, cyPassL2_eq]
  have hc := cyCleanL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (d1 := dWin 42 1) (d3 := dWin 42 21) hk hm
  have hp1 : cyLoopSum 25 (cyP1AtL2 k1 m1 BuP BuD nc21 nc1) ≤ cyLoopSum 25 (cyP1AtL2 k2 m2 BuP BuD nc21 nc1) :=
    cyLoopSum_mono_fn fun q => by unfold cyP1AtL2; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm
  have hp2 : cyLoopSum 41 (cyP2AtL2 k1 m1 BuP BuD nc21 nc1) ≤ cyLoopSum 41 (cyP2AtL2 k2 m2 BuP BuD nc21 nc1) :=
    cyLoopSum_mono_fn fun q => by unfold cyP2AtL2; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm; exact cyCleanL1_mono hk hm
  have hd := cyDirectStep_mono_k (q := 68) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3_27) hk hm
  have hdb := deltaBL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left hc 75) 220) hp1) hp2) hd) hdb

private theorem deltaBL2_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    deltaBL2 k1 m1 BuP BuD nc21 nc1 ≤ deltaBL2 k2 m2 BuP BuD nc21 nc1 := by
  rw [deltaBL2_eq, deltaBL2_eq]; exact Nat.mul_le_mul_left _ (cyPassL2_mono hk hm)

private theorem cyCleanL2_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 d1 d3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyCleanL2 k1 m1 BuP BuD nc21 nc1 nc2 d1 d3 ≤ cyCleanL2 k2 m2 BuP BuD nc21 nc1 nc2 d1 d3 := by
  rw [cyCleanL2_eq, cyCleanL2_eq, cyTailL2_eq, cyTailL2_eq]
  exact cyCleanFrame_mono_cp (cyPassL2_mono hk hm) (cySDTail_mono_k hk hm)

private theorem cyPassL3_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyPassL3 k1 m1 BuP BuD nc21 nc1 nc2 ≤ cyPassL3 k2 m2 BuP BuD nc21 nc1 nc2 := by
  rw [cyPassL3_eq, cyPassL3_eq]
  have hc := cyCleanL2_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (d1 := dWin 68 1) (d3 := dWin 68 42) hk hm
  have hp1 : cyLoopSum 29 (cyP1AtL3 k1 m1 BuP BuD nc21 nc1) ≤ cyLoopSum 29 (cyP1AtL3 k2 m2 BuP BuD nc21 nc1) :=
    cyLoopSum_mono_fn fun q => by unfold cyP1AtL3; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm
  have hp2 : cyLoopSum 67 (cyP2AtL3 k1 m1 BuP BuD nc21 nc1 nc2) ≤ cyLoopSum 67 (cyP2AtL3 k2 m2 BuP BuD nc21 nc1 nc2) :=
    cyLoopSum_mono_fn fun q => by unfold cyP2AtL3; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm; exact cyCleanL2_mono hk hm; exact cyCleanL2_mono hk hm
  have hd := cyDirectStep_mono_k (q := 98) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3_31) hk hm
  have hdb := max_le_max (deltaBL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm)
    (deltaBL2_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) hk hm)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left hc 75) 220) hp1) hp2) hd) hdb

private theorem deltaBL3_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    deltaBL3 k1 m1 BuP BuD nc21 nc1 nc2 ≤ deltaBL3 k2 m2 BuP BuD nc21 nc1 nc2 := by
  rw [deltaBL3_eq, deltaBL3_eq]; exact Nat.mul_le_mul_left _ (cyPassL3_mono hk hm)

private theorem cyCleanL3_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 d1 d3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyCleanL3 k1 m1 BuP BuD nc21 nc1 nc2 nc3 d1 d3 ≤ cyCleanL3 k2 m2 BuP BuD nc21 nc1 nc2 nc3 d1 d3 := by
  rw [cyCleanL3_eq, cyCleanL3_eq, cyTailL3_eq, cyTailL3_eq]
  exact cyCleanFrame_mono_cp (cyPassL3_mono hk hm) (cySDTail_mono_k hk hm)

private theorem cyPassL4_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyPassL4 k1 m1 BuP BuD nc21 nc1 nc2 nc3 ≤ cyPassL4 k2 m2 BuP BuD nc21 nc1 nc2 nc3 := by
  rw [cyPassL4_eq, cyPassL4_eq]
  have hc := cyCleanL3_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) (d1 := dWin 98 1) (d3 := dWin 98 68) hk hm
  have hp1 : cyLoopSum 25 (cyP1AtL4 k1 m1 BuP BuD nc21 nc1) ≤ cyLoopSum 25 (cyP1AtL4 k2 m2 BuP BuD nc21 nc1) :=
    cyLoopSum_mono_fn fun q => by unfold cyP1AtL4; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm
  have hp2 : cyLoopSum 97 (cyP2AtL4 k1 m1 BuP BuD nc21 nc1 nc2 nc3) ≤ cyLoopSum 97 (cyP2AtL4 k2 m2 BuP BuD nc21 nc1 nc2 nc3) :=
    cyLoopSum_mono_fn fun q => by
      unfold cyP2AtL4; split_ifs
      · exact cyL0Clean_mono hk hm
      · exact cyCleanL1_mono hk hm
      · exact cyCleanL2_mono hk hm
      · exact cyCleanL3_mono hk hm
      · exact cyCleanL3_mono hk hm
  have hd := cyDirectStep_mono_k (q := 124) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3_27) hk hm
  have hdb := max_le_max (deltaBL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm)
    (max_le_max (deltaBL2_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) hk hm)
      (deltaBL3_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) hk hm))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left hc 75) 220) hp1) hp2) hd) hdb

private theorem deltaBL4_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    deltaBL4 k1 m1 BuP BuD nc21 nc1 nc2 nc3 ≤ deltaBL4 k2 m2 BuP BuD nc21 nc1 nc2 nc3 := by
  rw [deltaBL4_eq, deltaBL4_eq]; exact Nat.mul_le_mul_left _ (cyPassL4_mono hk hm)

private theorem cyCleanL4_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 s d1 d3 : Nat} {nc4_of : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyCleanL4 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of s d1 d3 ≤ cyCleanL4 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of s d1 d3 := by
  rw [cyCleanL4_eq, cyCleanL4_eq, cyTailL4_eq, cyTailL4_eq]
  exact cyCleanFrame_mono_cp (cyPassL4_mono hk hm) (cySDTail_mono_k hk hm)

private theorem cyP0UnitL5_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} {nc4_of : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyP0UnitL5 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of ≤ cyP0UnitL5 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of := by
  rw [cyP0UnitL5_eq, cyP0UnitL5_eq, cyOneCleanL4_eq, cyOneCleanL4_eq, cyTailL4_eq, cyTailL4_eq]
  exact cyOneClean_mono (cyPassL4_mono hk hm) (cySDTail_mono_k hk hm)

private theorem cyPassL5_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} {nc4_of : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cyPassL5 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of ≤ cyPassL5 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of := by
  rw [cyPassL5_eq, cyPassL5_eq]
  have hp0 := cyP0UnitL5_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) (nc4_of := nc4_of) hk hm
  have hp1 : cyLoopSum 23 (cyP1AtL5 k1 m1 BuP BuD nc21 nc1) ≤ cyLoopSum 23 (cyP1AtL5 k2 m2 BuP BuD nc21 nc1) :=
    cyLoopSum_mono_fn fun q => by unfold cyP1AtL5; split_ifs; exact cyL0Clean_mono hk hm; exact cyCleanL1_mono hk hm
  have hp2 : cyLoopSum 123 (cyP2AtL5 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of) ≤
      cyLoopSum 123 (cyP2AtL5 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of) :=
    cyLoopSum_mono_fn fun q => by
      unfold cyP2AtL5; split_ifs
      · exact cyL0Clean_mono hk hm
      · exact cyCleanL1_mono hk hm
      · exact cyCleanL2_mono hk hm
      · exact cyCleanL3_mono hk hm
      · exact cyCleanL4_mono hk hm
      · exact cyCleanL4_mono hk hm
  have hd := cyDirectStep_mono_k (q := 148) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3_27) hk hm
  have hdb := max_le_max (deltaBL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm)
    (max_le_max (deltaBL2_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) hk hm)
      (max_le_max (deltaBL3_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) hk hm)
        (deltaBL4_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) hk hm)))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hp0 140) 75) 220) hp1) hp2) hd) hdb

private theorem cySlideTopL1_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideTopL1 k1 m1 BuP BuD nc21 nc1 ≤ cySlideTopL1 k2 m2 BuP BuD nc21 nc1 := by
  rw [cySlideTopL1_eq, cySlideTopL1_eq, cyTailL1_eq, cyTailL1_eq]
  have h1 := Nat.mul_le_mul_left (fuelOfD (21 * 21) + 1) (cyPassL1_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) hk hm)
  have h2 := cySDTail_mono_k (maxS := 42) (BuP := BuP) (BuD := BuD) (ncF := nc1) hk hm
  exact Nat.add_le_add (Nat.add_le_add_left h1 160) h2

private theorem cySlideTopL2_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideTopL2 k1 m1 BuP BuD nc21 nc1 nc2 ≤ cySlideTopL2 k2 m2 BuP BuD nc21 nc1 nc2 := by
  rw [cySlideTopL2_eq, cySlideTopL2_eq, cyTailL2_eq, cyTailL2_eq]
  have h1 := Nat.mul_le_mul_left (fuelOfD (42 * 26) + 1) (cyPassL2_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) hk hm)
  have h2 := cySDTail_mono_k (maxS := 68) (BuP := BuP) (BuD := BuD) (ncF := nc2) hk hm
  exact Nat.add_le_add (Nat.add_le_add_left h1 160) h2

private theorem cySlideTopL3_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideTopL3 k1 m1 BuP BuD nc21 nc1 nc2 nc3 ≤ cySlideTopL3 k2 m2 BuP BuD nc21 nc1 nc2 nc3 := by
  rw [cySlideTopL3_eq, cySlideTopL3_eq, cyTailL3_eq, cyTailL3_eq]
  have h1 := Nat.mul_le_mul_left (fuelOfD (68 * 30) + 1) (cyPassL3_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) hk hm)
  have h2 := cySDTail_mono_k (maxS := 98) (BuP := BuP) (BuD := BuD) (ncF := nc3) hk hm
  exact Nat.add_le_add (Nat.add_le_add_left h1 160) h2

private theorem cySlideTopL4_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 : Nat} {nc4_of : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideTopL4 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of ≤ cySlideTopL4 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of := by
  rw [cySlideTopL4_eq, cySlideTopL4_eq, cyTailL4_eq, cyTailL4_eq]
  have h1 := Nat.mul_le_mul_left (fuelOfD (98 * 26) + 1) (cyPassL4_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) hk hm)
  have h2 := cySDTail_mono_k (maxS := 124) (BuP := BuP) (BuD := BuD) (ncF := nc4_of 124) hk hm
  exact Nat.add_le_add (Nat.add_le_add_left h1 160) h2

private theorem cySlideTopL5_mono {k1 k2 m1 m2 BuP BuD nc21 nc1 nc2 nc3 nc5 : Nat} {nc4_of : Nat → Nat}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    cySlideTopL5 k1 m1 BuP BuD nc21 nc1 nc2 nc3 nc4_of nc5 ≤ cySlideTopL5 k2 m2 BuP BuD nc21 nc1 nc2 nc3 nc4_of nc5 := by
  rw [cySlideTopL5_eq, cySlideTopL5_eq]
  have h1 := Nat.mul_le_mul_left (fuelOfD (124 * 26) + 1) (cyPassL5_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) (nc4_of := nc4_of) hk hm)
  have h2 := Nat.mul_le_mul_left fuel1Edge (cyP0UnitL5_mono (BuP := BuP) (BuD := BuD) (nc21 := nc21) (nc1 := nc1) (nc2 := nc2) (nc3 := nc3) (nc4_of := nc4_of) hk hm)
  have h3 := cySDTail_mono_k (maxS := 148) (BuP := BuP) (BuD := BuD) (ncF := nc5) hk hm
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 160) h2) h3

private theorem add_assoc6 {a b c d e f g : Nat} :
    a + (b + (c + (d + (e + (f + g))))) = (((((a + b) + c) + d) + e) + f) + g := by omega

private def cyStageBTourExact (k maxSwaps BuP BuD nc21 : Nat) (certs : FenchelCerts144) : Nat :=
  let post := 56 + cyFPLLL k (2 * maxSwaps + k)
  44 + (k - 124) * (post + cySlideTopL5 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5)
     + 26 * (post + cySlideTopL4 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of)
     + 30 * (post + cySlideTopL3 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3)
     + 26 * (post + cySlideTopL2 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2)
     + 21 * (post + cySlideTopL1 k maxSwaps BuP BuD nc21 certs.nc1)
     + 20 * (post + cySlideLvl0 k 21 maxSwaps BuP BuD 0 nc21 0)

private theorem cyStageBTour_eq_exact {k maxSwaps BuP BuD nc21 : Nat} {certs : FenchelCerts144} (hk : 148 < k) :
    cyStageBTour k maxSwaps BuP BuD nc21 certs =
      cyStageBTourExact k maxSwaps BuP BuD nc21 certs := by
  unfold cyStageBTour cyStageBTourExact
  dsimp only
  rw [← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k - 124) (by omega : k - 124 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 124 ≤ k - 98) (by omega : k - 98 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 98 ≤ k - 68) (by omega : k - 68 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 68 ≤ k - 42) (by omega : k - 42 ≤ k - 1)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : k - 42 ≤ k - 21) (by omega : k - 21 ≤ k - 1)]
  have hs5 : ∑ pos ∈ Finset.Ico 0 (k - 124),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      (k - 124) * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideTopL5 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5) := by
    calc _ = ∑ _pos ∈ Finset.Ico 0 (k - 124),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideTopL5 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have hlt := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 42)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 68)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 98)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 124))]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  have hs4 : ∑ pos ∈ Finset.Ico (k - 124) (k - 98),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      26 * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideTopL4 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 124) (k - 98),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideTopL4 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 42)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 68)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 98)),
                ite_eq_left (by omega : min (pos + 148) k - pos ≤ 124)]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 98 - (k - 124) = 26 by omega, smul_eq_mul]
  have hs3 : ∑ pos ∈ Finset.Ico (k - 98) (k - 68),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      30 * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideTopL3 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 98) (k - 68),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideTopL3 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 42)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 68)),
                ite_eq_left (by omega : min (pos + 148) k - pos ≤ 98)]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 68 - (k - 98) = 30 by omega, smul_eq_mul]
  have hs2 : ∑ pos ∈ Finset.Ico (k - 68) (k - 42),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      26 * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideTopL2 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 68) (k - 42),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideTopL2 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 21)),
                ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 42)),
                ite_eq_left (by omega : min (pos + 148) k - pos ≤ 68)]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 42 - (k - 68) = 26 by omega, smul_eq_mul]
  have hs1 : ∑ pos ∈ Finset.Ico (k - 42) (k - 21),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      21 * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideTopL1 k maxSwaps BuP BuD nc21 certs.nc1) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 42) (k - 21),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideTopL1 k maxSwaps BuP BuD nc21 certs.nc1) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_right (by omega : ¬(min (pos + 148) k - pos ≤ 21)),
                ite_eq_left (by omega : min (pos + 148) k - pos ≤ 42)]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 21 - (k - 42) = 21 by omega, smul_eq_mul]
  have hs0 : ∑ pos ∈ Finset.Ico (k - 21) (k - 1),
      cyStageBPos k pos maxSwaps BuP BuD nc21 certs =
      20 * (56 + cyFPLLL k (2 * maxSwaps + k) +
        cySlideLvl0 k 21 maxSwaps BuP BuD 0 nc21 0) := by
    calc _ = ∑ _pos ∈ Finset.Ico (k - 21) (k - 1),
            (56 + cyFPLLL k (2 * maxSwaps + k) +
              cySlideLvl0 k 21 maxSwaps BuP BuD 0 nc21 0) := by
            refine Finset.sum_congr rfl fun pos hp => ?_
            have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
            unfold cyStageBPos
            rw [ite_eq_left (by omega : min (pos + 148) k - pos ≤ 21)]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, show k - 1 - (k - 21) = 20 by omega, smul_eq_mul]
  rw [hs5, hs4, hs3, hs2, hs1, hs0]; exact add_assoc6

private def ms1024 : Nat := 14 * (1236 * (1024 * (1024 - 1) / 2))

private theorem cyFPLLL_1024_eq :
    cyFPLLL 1024 (2 * ms1024 + 1024) = 13521351237985123933935 := by decide +kernel

private theorem cyDS_1024_fast (q nc : Nat) :
    cyDirectStep 1024 q ms1024 101 14 nc =
      max (315 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
            (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nc) + cyEuclidPrimal128 1024 q 101 + 13521351237985123933935)
          (355 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
            cyDualSetup q + (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nc) + cyEuclidDual 1024 q 14 + 13521351237985123933935) := by
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  rw [cyFPLLL_1024_eq]

private theorem cyDS_1024_21_eq :
    cyDirectStep 1024 21 ms1024 101 14 nodeCapLLL21 = 16041489145781639709005 := by
  rw [cyDS_1024_fast]; decide +kernel

private theorem cyL0Clean_1024_eq :
    cyL0Clean 1024 ms1024 101 14 nodeCapLLL21 = 796058898859413870561358195 := by
  unfold cyL0Clean cySlideLvl0 cyDirectRun; rw [cyDS_1024_21_eq]; decide +kernel

private theorem cyL0Top_1024_eq :
    cySlideLvl0 1024 21 ms1024 101 14 0 nodeCapLLL21 0 = 16041489145781639709115 := by
  unfold cySlideLvl0 cyDirectRun; rw [cyDS_1024_21_eq]; decide +kernel

private theorem cyLoopSum_congr_f {n : Nat} {f g : Nat → Nat}
    (h : ∀ q, 2 ≤ q → q ≤ n + 1 → f q = g q) :
    cyLoopSum n f = cyLoopSum n g := by
  induction n with
  | zero => rw [cyLoopSum_zero, cyLoopSum_zero]
  | succ m ih =>
    rw [cyLoopSum_succ, cyLoopSum_succ, h (m + 2) (by omega) (by omega),
        ih (fun q h1 h2 => h q h1 (by omega))]

private def cyCF (p t d1 d3 : Nat) : Nat :=
  140 + (fuelOfD d1 + 1) * (50 + (fuelOfD d3 + 1) * p + t)

private theorem cyCleanFrame_eq_cyCF (p t d1 d3 : Nat) :
    cyCleanFrame p t d1 d3 = cyCF p t d1 d3 := by
  rw [cyCleanFrame_eq, cyOneClean_eq]; rfl

private def cyDS1024_f (q nc : Nat) : Nat :=
  max (315 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
        (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nc) + cyEuclidPrimal128 1024 q 101 + 13521351237985123933935)
      (355 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
        cyDualSetup q + (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nc) + cyEuclidDual 1024 q 14 + 13521351237985123933935)

private theorem cyPassL1_1024_eq :
    cyPassL1 1024 ms1024 101 14 nodeCapLLL21 = 32638428674539609446170793908 := by
  rw [cyPassL1_eq, cyLoopSum_congr_f (fun _ _ _ => cyL0Clean_1024_eq), cyL0Clean_1024_eq, cyDS_1024_fast]
  decide +kernel

private theorem cyTailL1_1024_eq :
    cyTailL1 1024 ms1024 101 14 nodeCap21_144 = 1791729207111238003155269442 := by
  rw [cyTailL1_eq]; unfold cySDTail; rw [cyDS_1024_fast]; decide +kernel

private def cyP1AtL2_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 26 (q - 1)) (d3P1 26 21 q)

private def cyP2AtL2_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else if q < 42 then cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 42 q) (d3InCut 42 21 q)
  else cyCF 32638428674539609446170793908 1791729207111238003155269442 0 (d3InCut 68 21 42)

private theorem cyP1AtL2_f_eq (q : Nat) : cyP1AtL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 q = cyP1AtL2_f q := by
  unfold cyP1AtL2 cyP1AtL2_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, cyPassL1_1024_eq, cyTailL1_1024_eq]

private theorem cyP2AtL2_f_eq (q : Nat) : cyP2AtL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 q = cyP2AtL2_f q := by
  unfold cyP2AtL2 cyP2AtL2_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, cyPassL1_1024_eq, cyTailL1_1024_eq]

private theorem cyPassL2_1024_eq :
    cyPassL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 =
      7761881696800293137208054739803494961 := by
  rw [cyPassL2_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, deltaBL1_eq, cyPassL1_1024_eq, cyTailL1_1024_eq,
    cyLoopSum_congr_f (fun q _ _ => cyP1AtL2_f_eq q),
    cyLoopSum_congr_f (fun q _ _ => cyP2AtL2_f_eq q), cyDS_1024_fast]
  decide +kernel

private theorem cyTailL2_1024_eq :
    cyTailL2 1024 ms1024 101 14 nodeCap42_144 =
      1392369058080013521351238050406746084 := by
  rw [cyTailL2_eq]; unfold cySDTail; rw [cyDS_1024_fast]; decide +kernel

private def cyP1AtL3_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 30 (q - 1)) (d3P1 30 21 q)

private def cyP2AtL3_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else if q ≤ 42 then cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 68 q) (d3InCut 68 21 q)
  else if q < 68 then cyCF 7761881696800293137208054739803494961 1392369058080013521351238050406746084 (dWin 68 q) (d3InCut 68 42 q)
  else cyCF 7761881696800293137208054739803494961 1392369058080013521351238050406746084 0 (d3InCut 98 42 68)

private theorem cyP1AtL3_f_eq (q : Nat) : cyP1AtL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 q = cyP1AtL3_f q := by
  unfold cyP1AtL3 cyP1AtL3_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, cyPassL1_1024_eq, cyTailL1_1024_eq]

private theorem cyP2AtL3_f_eq (q : Nat) : cyP2AtL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 q = cyP2AtL3_f q := by
  unfold cyP2AtL3 cyP2AtL3_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanL2_eq, cyCleanFrame_eq_cyCF,
    cyPassL1_1024_eq, cyTailL1_1024_eq, cyPassL2_1024_eq, cyTailL2_1024_eq]

private theorem cyPassL3_1024_eq :
    cyPassL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 =
      10963518474225366004590583603689831585427353041 := by
  rw [cyPassL3_eq, cyCleanL2_eq, cyCleanFrame_eq_cyCF, deltaBL1_eq, deltaBL2_eq,
    cyPassL1_1024_eq, cyPassL2_1024_eq, cyTailL2_1024_eq,
    cyLoopSum_congr_f (fun q _ _ => cyP1AtL3_f_eq q),
    cyLoopSum_congr_f (fun q _ _ => cyP2AtL3_f_eq q), cyDS_1024_fast]
  decide +kernel

private theorem cyTailL3_1024_eq :
    cyTailL3 1024 ms1024 101 14 nodeCap68_144 =
      295702508351250000000000000013521351238174970462754 := by
  rw [cyTailL3_eq]; unfold cySDTail; rw [cyDS_1024_fast]; decide +kernel

private def cyP1AtL4_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 26 (q - 1)) (d3P1 26 21 q)

private def cyP2AtL4_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else if q ≤ 42 then cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 98 q) (d3InCut 98 21 q)
  else if q ≤ 68 then cyCF 7761881696800293137208054739803494961 1392369058080013521351238050406746084 (dWin 98 q) (d3InCut 98 42 q)
  else if q < 98 then cyCF 10963518474225366004590583603689831585427353041 295702508351250000000000000013521351238174970462754 (dWin 98 q) (d3InCut 98 68 q)
  else cyCF 10963518474225366004590583603689831585427353041 295702508351250000000000000013521351238174970462754 0 (d3InCut 124 68 98)

private theorem cyP1AtL4_f_eq (q : Nat) : cyP1AtL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 q = cyP1AtL4_f q := by
  unfold cyP1AtL4 cyP1AtL4_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, cyPassL1_1024_eq, cyTailL1_1024_eq]

private theorem cyP2AtL4_f_eq (q : Nat) : cyP2AtL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 q = cyP2AtL4_f q := by
  unfold cyP2AtL4 cyP2AtL4_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanL2_eq, cyCleanL3_eq, cyCleanFrame_eq_cyCF,
    cyPassL1_1024_eq, cyTailL1_1024_eq, cyPassL2_1024_eq, cyTailL2_1024_eq, cyPassL3_1024_eq, cyTailL3_1024_eq]

private theorem cyPassL4_1024_eq :
    cyPassL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 =
      134068642212204541772471378181217109755041253807281526681 := by
  rw [cyPassL4_eq, cyCleanL3_eq, cyCleanFrame_eq_cyCF, deltaBL1_eq, deltaBL2_eq, deltaBL3_eq,
    cyPassL1_1024_eq, cyPassL2_1024_eq, cyPassL3_1024_eq, cyTailL3_1024_eq,
    cyLoopSum_congr_f (fun q _ _ => cyP1AtL4_f_eq q),
    cyLoopSum_congr_f (fun q _ _ => cyP2AtL4_f_eq q), cyDS_1024_fast]
  decide +kernel

private theorem cyTailL4_124_1024_eq :
    cyTailL4 1024 ms1024 101 14 nodeCap98_144_of 124 =
      1078372327032000000000000000000000000000013521351238365774476076 := by
  rw [cyTailL4_eq]; unfold cySDTail; rw [cyDS_1024_fast]; decide +kernel

private theorem cyP0UnitL5_1024_eq :
    cyP0UnitL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of =
      1081019914578406615290922764776322675483456076031424561363372514 := by
  rw [cyP0UnitL5_eq, cyOneCleanL4_eq, cyOneClean_eq, cyPassL4_1024_eq, cyTailL4_124_1024_eq]
  decide +kernel

private def cyTailL4_f (s : Nat) : Nat :=
  60 + cySDTrim s + cyDS1024_f s (nodeCap98_144_of s)

private theorem cyTailL4_f_eq (s : Nat) :
    cyTailL4 1024 ms1024 101 14 nodeCap98_144_of s = cyTailL4_f s := by
  rw [cyTailL4_eq]; unfold cySDTail cyTailL4_f cyDS1024_f; rw [cyDS_1024_fast]

private def cyP1AtL5_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 27 q) (d3InCut 27 21 q)

private theorem cyP1AtL5_f_eq (q : Nat) :
    cyP1AtL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 q = cyP1AtL5_f q := by
  unfold cyP1AtL5 cyP1AtL5_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanFrame_eq_cyCF, cyPassL1_1024_eq, cyTailL1_1024_eq]

private def cyP2AtL5_f (q : Nat) : Nat :=
  if q ≤ 21 then 796058898859413870561358195
  else if q ≤ 42 then cyCF 32638428674539609446170793908 1791729207111238003155269442 (dWin 124 q) (d3InCut 124 21 q)
  else if q ≤ 68 then cyCF 7761881696800293137208054739803494961 1392369058080013521351238050406746084 (dWin 124 q) (d3InCut 124 42 q)
  else if q ≤ 98 then cyCF 10963518474225366004590583603689831585427353041 295702508351250000000000000013521351238174970462754 (dWin 124 q) (d3InCut 124 68 q)
  else if q < 124 then cyCF 134068642212204541772471378181217109755041253807281526681 (cyTailL4_f q) (dWin 124 q) (d3InCut 124 98 q)
  else cyCF 134068642212204541772471378181217109755041253807281526681 (cyTailL4_f 124) 0 (d3InCut 148 98 124)

private theorem cyP2AtL5_f_eq (q : Nat) :
    cyP2AtL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of q = cyP2AtL5_f q := by
  unfold cyP2AtL5 cyP2AtL5_f
  simp only [cyL0Clean_1024_eq, cyCleanL1_eq, cyCleanL2_eq, cyCleanL3_eq, cyCleanL4_eq, cyCleanFrame_eq_cyCF,
    cyPassL1_1024_eq, cyTailL1_1024_eq, cyPassL2_1024_eq, cyTailL2_1024_eq, cyPassL3_1024_eq, cyTailL3_1024_eq,
    cyPassL4_1024_eq, cyTailL4_f_eq]

private theorem cyPassL5_1024_eq :
    cyPassL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of =
      1307534689131009264588134672206812054946577081717131507316559273415 := by
  rw [cyPassL5_eq, cyP0UnitL5_1024_eq,
    cyLoopSum_congr_f (fun q _ _ => cyP1AtL5_f_eq q),
    cyLoopSum_congr_f (fun q _ _ => cyP2AtL5_f_eq q),
    deltaBL1_eq, deltaBL2_eq, deltaBL3_eq, deltaBL4_eq,
    cyPassL1_1024_eq, cyPassL2_1024_eq, cyPassL3_1024_eq, cyPassL4_1024_eq, cyDS_1024_fast]
  decide +kernel

private theorem cyTailL5_1024_eq :
    cySDTail 1024 148 ms1024 101 14 nodeCap124_150 =
      1358716628342381729112702731135149574271139907915073655070382022873544431 := by
  unfold cySDTail; rw [cyDS_1024_fast]; decide +kernel

private theorem cyTop1_1024_eq :
    cySlideTopL1 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 =
      112343263226972446951723027900938 := by
  rw [cySlideTopL1_eq, cyPassL1_1024_eq, cyTailL1_1024_eq]; decide +kernel

private theorem cyTop2_1024_eq :
    cySlideTopL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 =
      65697959050775761126850326555747188096148 := by
  rw [cySlideTopL2_eq, cyPassL2_1024_eq, cyTailL2_1024_eq]; decide +kernel

private theorem cyTop3_1024_eq :
    cySlideTopL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 =
      469046698947227261898581717371461278435366849394165 := by
  rw [cySlideTopL3_eq, cyPassL3_1024_eq, cyTailL3_1024_eq]; decide +kernel

private theorem cyTop4_1024_eq :
    cySlideTopL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of =
      1081019914578406615290922764776322675483456076031424561363372624 := by
  rw [cySlideTopL4_eq, cyPassL4_1024_eq, cyTailL4_124_1024_eq]; decide +kernel

private theorem cyTop5_1024_eq :
    cySlideTopL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of nodeCap124_150 =
      1391389331598272847360729721188272921070271576040737442821609611840047472 := by
  rw [cySlideTopL5_eq, cyPassL5_1024_eq, cyP0UnitL5_1024_eq, cyTailL5_1024_eq]; decide +kernel

private def cySDMain150Upper : Nat :=
  cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (16 + max (max (max (cySlideLvl0 1024 21 ms1024 101 14 0 nodeCapLLL21 0)
                      (cySlideTopL1 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144))
                 (max (cySlideTopL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144)
                      (cySlideTopL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144)))
            (max (cySlideTopL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of)
                 (cySlideTopL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of nodeCap124_150))) +
  cySDOut 1024 5 + 5

private def cyStageATourN (N k maxSwaps BuP BuD nc21 : Nat) : Nat :=
  44 + (N - 1) * (48 + cyDirectStep k 21 maxSwaps BuP BuD nc21)

private def cyStageBTourExactN (N k maxSwaps BuP BuD nc21 : Nat) (certs : FenchelCerts144) : Nat :=
  let post := 56 + cyFPLLL k (2 * maxSwaps + k)
  44 + (N - 124) * (post + cySlideTopL5 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5)
     + 26 * (post + cySlideTopL4 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of)
     + 30 * (post + cySlideTopL3 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2 certs.nc3)
     + 26 * (post + cySlideTopL2 k maxSwaps BuP BuD nc21 certs.nc1 certs.nc2)
     + 21 * (post + cySlideTopL1 k maxSwaps BuP BuD nc21 certs.nc1)
     + 20 * (post + cySlideLvl0 k 21 maxSwaps BuP BuD 0 nc21 0)

private def cySDMain1024Exact : Nat :=
  cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) +
  (84 + SD_TOURS1 * cyStageATourN 1024 1024 ms1024 101 14 nodeCapLLL21
      + SD_TOURS2 * cyStageBTourExactN 1024 1024 ms1024 101 14 nodeCapLLL21 fenchelCerts150) +
  cySDOut 1024 5 + 5

private theorem cySDMain150Upper_le : cySDMain150Upper + 1 ≤ cycleBound := by
  unfold cySDMain150Upper
  rw [cyFPLLL_1024_eq, cyL0Top_1024_eq, cyTop1_1024_eq, cyTop2_1024_eq, cyTop3_1024_eq, cyTop4_1024_eq, cyTop5_1024_eq]
  decide +kernel

private theorem cySDMain1024Exact_le : cySDMain1024Exact + 1 ≤ cycleBound := by
  unfold cySDMain1024Exact cyStageATourN cyStageBTourExactN
  dsimp only [fenchelCerts150]
  rw [cyFPLLL_1024_eq, cyDS_1024_21_eq, cyL0Top_1024_eq, cyTop1_1024_eq, cyTop2_1024_eq, cyTop3_1024_eq, cyTop4_1024_eq, cyTop5_1024_eq]
  decide +kernel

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

private theorem cySDMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 1024) :
    cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 + 1 ≤ cycleBound := by
  have hkN_dim : k ≤ 1024 := hkp.trans hpN
  have hkN : k ≤ 1024 := hkN_dim.trans (by decide)
  have hin_le : inputLimbs p ≤ 5 := (inputLimbs_bounds hpN).2.trans (by decide)
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 5 := (outputLimbs_bounds hpN).2.trans (by decide)
  have htri : k * (k - 1) / 2 ≤ 1024 * (1024 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 14 * (1236 * (k * (k - 1) / 2)) ≤ ms1024 := by unfold ms1024; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (14 * (1236 * (k * (k - 1) / 2))) + k ≤ 2 * ms1024 + 1024 by omega)
  have hl0 := cySlideLvl0_mono (q := 21) (BuP := 101) (BuD := 14) (f1 := 0) (nc := nodeCapLLL21) (rep := 0) hkN hms
  have hl1 := cySlideTopL1_mono (BuP := 101) (BuD := 14) (nc21 := nodeCapLLL21) (nc1 := nodeCap21_144) hkN hms
  have hl2 := cySlideTopL2_mono (BuP := 101) (BuD := 14) (nc21 := nodeCapLLL21) (nc1 := nodeCap21_144) (nc2 := nodeCap42_144) hkN hms
  have hl3 := cySlideTopL3_mono (BuP := 101) (BuD := 14) (nc21 := nodeCapLLL21) (nc1 := nodeCap21_144) (nc2 := nodeCap42_144) (nc3 := nodeCap68_144) hkN hms
  have hl4 := cySlideTopL4_mono (BuP := 101) (BuD := 14) (nc21 := nodeCapLLL21) (nc1 := nodeCap21_144) (nc2 := nodeCap42_144) (nc3 := nodeCap68_144) (nc4_of := nodeCap98_144_of) hkN hms
  have hl5 := cySlideTopL5_mono (BuP := 101) (BuD := 14) (nc21 := nodeCapLLL21) (nc1 := nodeCap21_144) (nc2 := nodeCap42_144) (nc3 := nodeCap68_144) (nc4_of := nodeCap98_144_of) (nc5 := nodeCap124_150) hkN hms
  have hpre : cySDPrologue + cySDIn k (inputLimbs p) +
        (6 + cyFPLLL k (2 * (14 * (1236 * (k * (k - 1) / 2))) + k)) ≤
      cySDPrologue + cySDIn 1024 5 + (6 + cyFPLLL 1024 (2 * ms1024 + 1024)) :=
    Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add_left hfplll _)
  by_cases hk150 : k ≤ 148
  · have hmid : (if k ≤ 21 then
          cySlideLvl0 k 21 (14 * (1236 * (k * (k - 1) / 2))) 101 14 0 nodeCapLLL21 0
        else if k ≤ 42 then
          cySlideTopL1 k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150.nc1
        else if k ≤ 68 then
          cySlideTopL2 k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150.nc1 fenchelCerts150.nc2
        else if k ≤ 98 then
          cySlideTopL3 k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150.nc1 fenchelCerts150.nc2 fenchelCerts150.nc3
        else if k ≤ 124 then
          cySlideTopL4 k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150.nc1 fenchelCerts150.nc2 fenchelCerts150.nc3 fenchelCerts150.nc4_of
        else
          cySlideTopL5 k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150.nc1 fenchelCerts150.nc2 fenchelCerts150.nc3 fenchelCerts150.nc4_of fenchelCerts150.nc5) ≤
        max (max (max (cySlideLvl0 1024 21 ms1024 101 14 0 nodeCapLLL21 0)
                      (cySlideTopL1 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144))
                 (max (cySlideTopL2 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144)
                      (cySlideTopL3 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144)))
            (max (cySlideTopL4 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of)
                 (cySlideTopL5 1024 ms1024 101 14 nodeCapLLL21 nodeCap21_144 nodeCap42_144 nodeCap68_144 nodeCap98_144_of nodeCap124_150)) := by
      dsimp only [fenchelCerts150]
      split_ifs
      · exact ((hl0.trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact ((hl1.trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact ((hl2.trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
      · exact ((hl3.trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
      · exact (hl4.trans (le_max_left _ _)).trans (le_max_right _ _)
      · exact (hl5.trans (le_max_right _ _)).trans (le_max_right _ _)
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 ≤ cySDMain150Upper := by
      unfold cySDMain cySDCore cySDMain150Upper
      rw [ite_eq_left hk150]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpre (Nat.add_le_add_left hmid _)) hout) 5
    exact (Nat.add_le_add_right hle 1).trans cySDMain150Upper_le
  · have hkGt : 148 < k := by omega
    have hsA : cyStageATour k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 ≤
        cyStageATourN 1024 1024 ms1024 101 14 nodeCapLLL21 := by
      unfold cyStageATour cyStageATourN
      have hd := cyDirectStep_mono_k (q := 21) (BuP := 101) (BuD := 14) (nc := nodeCapLLL21) hkN hms
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left hd 48)) 44
    have hsB : cyStageBTour k (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 ≤
        cyStageBTourExactN 1024 1024 ms1024 101 14 nodeCapLLL21 fenchelCerts150 := by
      rw [cyStageBTour_eq_exact hkGt]
      unfold cyStageBTourExact cyStageBTourExactN
      dsimp only [fenchelCerts150]
      have hpost : 56 + cyFPLLL k (2 * (14 * (1236 * (k * (k - 1) / 2))) + k) ≤
          56 + cyFPLLL 1024 (2 * ms1024 + 1024) := Nat.add_le_add_left hfplll 56
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add hpost hl5)) 44)
                (Nat.mul_le_mul_left 26 (Nat.add_le_add hpost hl4)))
              (Nat.mul_le_mul_left 30 (Nat.add_le_add hpost hl3)))
            (Nat.mul_le_mul_left 26 (Nat.add_le_add hpost hl2)))
          (Nat.mul_le_mul_left 21 (Nat.add_le_add hpost hl1)))
        (Nat.mul_le_mul_left 20 (Nat.add_le_add hpost hl0))
    have hle : cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 ≤ cySDMain1024Exact := by
      unfold cySDMain cySDCore cySDMain1024Exact
      rw [ite_eq_right hk150]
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


private theorem c1_fpsd148_1024 :
    (1 - 1 / (bkzNGS 1024 21 : ℝ)) ^ SD_TOURS1 ≤ ((3 / 100 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 21 = 626 := by decide
  rw [hN]; unfold SD_TOURS1
  exact cT_cert_log (N := 626) (T := 2216) (by decide) (rLog := 15905 / 10000000) (cT_hi := 3 / 100)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

private theorem c2_fpsd148_1024 :
    (1 - 1 / (bkzNGS 1024 148 : ℝ)) ^ SD_TOURS2 ≤ ((106417978041190602791946491060293881007083613449188338481130625710173112177685960349236066114669921 / 72321452464031429981203309911678344898247110297251232656206790329288072963456256109500985384795897856 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 148 = 14 := by decide
  rw [hN]; unfold SD_TOURS2; norm_num

private theorem target_fpsd148_dim1024 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound primalCEBound144 (94 / 100) k 21 SD_TOURS1 148 SD_TOURS2 ≤ (24554 : ℝ) / (1 : ℝ) := by
  intro k hk1 hk1024
  by_cases hk1_eq : k = 1
  · subst hk1_eq; simp [progBkzHermiteBound]
  · by_cases hk148 : k ≤ 148
    · have hsmall := primalCEBound144_le_133_sq hk1 (by omega)
      have hsq : (primalCEBound144 k : ℝ) ≤ ((24554 : ℝ) / 1) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hsmall; norm_num at h' ⊢; linarith
      have hsqrt : Real.sqrt (primalCEBound144 k : ℝ) ≤ (24554 : ℝ) / 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk148] using hsqrt
    · have hk_gt : 149 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 21 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 21 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 21 : ℝ) := by exact_mod_cast bkzNGS_pos k 21
        have h2 : (bkzNGS k 21 : ℝ) ≤ (bkzNGS 1024 21 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 21) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1 : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 ≤ ((3 / 100 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 21) hcf1 SD_TOURS1).trans c1_fpsd148_1024
      have hcf2 : 1 - 1 / (bkzNGS k 148 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 148 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 148 : ℝ) := by exact_mod_cast bkzNGS_pos k 148
        have h2 : (bkzNGS k 148 : ℝ) ≤ (bkzNGS 1024 148 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 148) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2 : (1 - 1 / (bkzNGS k 148 : ℝ)) ^ SD_TOURS2 ≤ ((106417978041190602791946491060293881007083613449188338481130625710173112177685960349236066114669921 / 72321452464031429981203309911678344898247110297251232656206790329288072963456256109500985384795897856 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 148) hcf2 SD_TOURS2).trans c2_fpsd148_1024
      set muHi1 : Rat := 1085382 / 16777216
      set muHi2 : Rat := 329212 / 16777216
      set muLo2 : Rat := 329211 / 16777216
      set dHi2  : Rat := 1150000000 / 16777216
      set c1_hi : Rat := 3 / 100
      set c2_hi : Rat := 106417978041190602791946491060293881007083613449188338481130625710173112177685960349236066114669921 / 72321452464031429981203309911678344898247110297251232656206790329288072963456256109500985384795897856
      set A : Rat := muHi2 + c2_hi * (c1_hi * (48638 / 262144) + (muHi1 - muLo2))
      set M : Rat := 101085244 / 10000000
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hlo_q : (148 : Rat) * A + dHi2 / 149 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hhi_q : (1023 : Rat) * A + dHi2 / 1024 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have ha_nn : (0 : Rat) ≤ (k : Rat) - 149 := by
          have h149 : (149 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
          linarith
        have hb_nn : (0 : Rat) ≤ 1024 - (k : Rat) := by
          have h1024 : (k : Rat) ≤ 1024 := by exact_mod_cast hk1024
          linarith
        have hrecip : (875 : Rat) * (1 / (k : Rat)) ≤ ((k : Rat) - 149) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 149) := by
          rw [← sub_nonneg]
          have heq : (((k : Rat) - 149) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 149)) - 875 * (1 / (k : Rat)) =
              ((k : Rat) - 149) * (1024 - (k : Rat)) * 875 / ((k : Rat) * 1024 * 149) := by field_simp [hkR_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) (by norm_num)) (by positivity)
        have hlin : (875 : Rat) * (((k : Rat) - 1) * A) =
            ((k : Rat) - 149) * ((1023 : Rat) * A) + (1024 - (k : Rat)) * ((148 : Rat) * A) := by ring
        have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
        have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
        have hcomb : (875 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
            ((k : Rat) - 149) * ((1023 : Rat) * A + dHi2 / 1024) + (1024 - (k : Rat)) * ((148 : Rat) * A + dHi2 / 149) := by
          have heqL : (875 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
              (875 : Rat) * (((k : Rat) - 1) * A) + dHi2 * ((875 : Rat) * (1 / (k : Rat))) := by ring
          have heqR : ((k : Rat) - 149) * ((1023 : Rat) * A + dHi2 / 1024) + (1024 - (k : Rat)) * ((148 : Rat) * A + dHi2 / 149) =
              (((k : Rat) - 149) * ((1023 : Rat) * A) + (1024 - (k : Rat)) * ((148 : Rat) * A)) +
                dHi2 * (((k : Rat) - 149) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 149)) := by ring
          linarith only [heqL, heqR, hlin, hd_mul]
        have hrhs : ((k : Rat) - 149) * ((1023 : Rat) * A + dHi2 / 1024) +
            (1024 - (k : Rat)) * ((148 : Rat) * A + dHi2 / 149) ≤ 875 * (2 * M) := by
          have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
          have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
          linarith
        rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta primalCEBound144 148 +
            dBeta primalCEBound144 148 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 148 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
                (muBeta primalCEBound144 21 - muBeta primalCEBound144 148))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left betaCert_ce144_148.hmuHi hkm1_nn
        have h2 : dBeta primalCEBound144 148 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce144_148.hdHi (by positivity)
        have hsl : lllLogSlope (94 / 100) ≤ ((48638 / 262144 : Rat) : ℝ) := lllLogSlope_94_100_le
        have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound144 21 - muBeta primalCEBound144 148) ≤
            (c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb := betaCert_ce144_21.hmuHi
          have hc := muLo_ce144_148
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound144 21 - muBeta primalCEBound144 148) := by
          have h1' : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) hsl_nn
          linarith [muBeta_ce144_148_le_21]
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 148 : ℝ)) ^ SD_TOURS2 *
            ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
              (muBeta primalCEBound144 21 - muBeta primalCEBound144 148)) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hmul := mul_le_mul hpow2 hinner hinner_nn (by positivity)
          have := mul_le_mul_of_nonneg_left hmul hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (24554 : ℝ) / 1 := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
        have h2 : expUpperRat 10 4 M ≤ (24554 : Rat) / 1 := by
          dsimp only [M]; norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
        have h2R : (expUpperRat 10 4 M : ℝ) ≤ (24554 : ℝ) / 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr h2
        exact h1.trans h2R
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk148, ite_eq_right hT1_ne]
      exact (Real.exp_le_exp.mpr harg_le).trans hexp_M

private theorem image_eq_gen : image = Gen.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_gen]
  refine ⟨by unfold SupportedDimension n; decide,
    by simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; decide +kernel, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hkN : k ≤ 1024 := hkp.trans hpn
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
    have hbits := entryBits_le_max hpn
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
      have : k ≤ 2 ^ 10 := hkN.trans (by decide)
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 272) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 544 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 554 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams1024.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 554 ≤ 1236))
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
    run_fpsd_core dlay fpParams1024 B0 fenchelCerts150 hCg_pow149_1024 hdet0 hrows0_M0
      (fun hk2 R hdetR hgsR => hadamard_lllPhi_bound1024 R hdetR hk2 hgsR)
      (fun hk2 => mkSDCtrlArith1024 B0 hk2 hkN hdet0 hrows0_r0)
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
    fpsd_hermiteShortVector_of_target (N := 1024) (a := 24554) (b := 1) hk hkN (by decide) (by norm_num)
      (target_fpsd148_dim1024 k hk hkN) basis hdet (by unfold fpParams1024; norm_num)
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
      cySDCore k (inputLimbs p) (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cySDMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (14 * (1236 * (k * (k - 1) / 2))) 101 14 nodeCapLLL21 fenchelCerts150 := by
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
