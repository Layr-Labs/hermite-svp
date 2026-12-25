import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPAepsMain

/-!
# Certified RV64IM Compact 256-bit Fixed-Point `FP-AEPS25` Solver (`dim-64`, `n ≤ 64`, `reuse-io`)

Certifies a 3,287-instruction RV64IM Compact 256-bit Fixed-Point Cholesky + Primal/Dual AEPS25
Recursive Schedule Engine (`FP-AEPS25`) with in-place `reuse-io` (`dlay.sb = DIMENSION_INPUT_BASE`),
`FP_P = 256`, `FP_MAX_Q = 24`, `FP_L_B = 2`, `FP_L_BTMP = 4`, `FP_L_MU = 5`, `FP_L_W = 11`,
`5,536`-byte packed primal+dual DP-tree schedule table (`692` 64-bit words, 4 ops/word, `k = 41..64`),
pure-LLL Chernoff certificates (`c = 7` for `q = 2..20`, `c = 9` for `q = 21..24`), and exact
`d = 2..24` Hermite upper bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`,
`ZubrilinaDataA`/`B` `d = 5..7, 9..16`, `CohnElkiesData1728` `d = 17, 18, 21, 22`, and
high-degree Cohn–Elkies SOS certificates `Ce19`, `Ce20`, `Ce23`, `Ce24` achieving `√γ_24 ≤ 2.0003`):
- `W = 68381789573061862274556751` (`≈ 6.838e25`, `2^85.814`),
- `S = 1826848` bits (`1.827 Mbits`, `223.00 KiB`),
- `gamma = 676 / 100` (`6.76`) across all `1 ≤ k ≤ p ≤ 64`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz
open HermiteSVP.MonotoneAeps HermiteSVP.AepsDim64Schedules

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 68381789573061862274556751

def spaceBound : Nat := 1826848

def gammaNumerator : Nat := 676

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
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 7 := by decide
  have hlog : (7 : Nat).log2 = 2 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 18684 := by
  simp [Riscv.Image.byteSize, Gen.image_code_len, Gen.codeLen, Gen.image_data_len, Gen.dataLen]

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

private theorem permits_rw_contig {regions : MemoryRegions} {addr : Nat}
    (hout_eq : regions.output.1 = regions.input.1 + regions.input.2)
    (hscr_eq : regions.scratch.1 = regions.output.1 + regions.output.2)
    (hmod_addr : addr % 8 = 0) (hmod_out : regions.output.1 % 8 = 0)
    (hmod_scr : regions.scratch.1 % 8 = 0)
    (h1 : regions.input.1 ≤ addr) (h2 : addr + 8 ≤ regions.scratch.1 + regions.scratch.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  by_cases h_in : addr + 8 ≤ regions.output.1
  · exact permits_input h1 (by omega) w
  · by_cases h_out : addr + 8 ≤ regions.scratch.1
    · exact permits_output (by omega) (by omega) w
    · exact permits_scratch (by omega) h2 w

private theorem permits_data_read {regions : MemoryRegions} {addr : Nat}
    (h1 : Riscv.dataBase Gen.image ≤ addr) (h2 : addr + 8 ≤ Riscv.dataBase Gen.image + Gen.image.data.length) :
    regions.permits Gen.image addr 8 false = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem data_initial {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp64 : p ≤ 64) :
    ∀ idx < 692,
      rdW (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
        (Riscv.dataBase Gen.image + 8 * idx) = Gen.image.dataWord (8 * idx) := by
  intro idx hidx
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hinB := inputLimbs_bounds hp64
  have hk_sq : k * k ≤ 64 * 64 := Nat.mul_le_mul hk64 hk64
  have hlt_addr : Riscv.dataBase Gen.image + 8 * idx < 2 ^ 64 := by
    rw [Gen.dataBase_eq]; omega
  have hnot_in : ¬(DIMENSION_INPUT_BASE ≤ Riscv.dataBase Gen.image + 8 * idx ∧
      Riscv.dataBase Gen.image + 8 * idx < riscvDimensionOutputBase p k) := by
    rw [Gen.dataBase_eq]; unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
    have : k * k * inputLimbs p ≤ 64 * 64 * 1 := Nat.mul_le_mul hk_sq hinB.2
    omega
  unfold rdW riscvDimensionInitial
  simp only [MachineState.getMem, MachineState.setReg,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_addr,
    hnot_in, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left]

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 64) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    BufOk regions (Riscv.dataBase Gen.image) 692 false ∧
    ∃ dlay : FPSlideDualLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = DIMENSION_INPUT_BASE := by
  intro regions inL outL
  have hkN : k ≤ 64 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 64 * 64 := Nat.mul_le_mul hkN hkN
  have htri : k * (k - 1) / 2 ≤ 64 * (64 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hin_words : k * k * inL ≤ 64 * 64 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 64 * 1 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed_eq : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator =
      33 * 64 + 8 * (18684 + 8 * (1 + k * k * inL) + 8 * (k * outL)) := by
    unfold fixedSpaceBits WORD_BITS; rw [hbyte, hin_eq, hout_eq]
  have hfixed_le : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤ spaceBound := by
    rw [hfixed_eq]; unfold spaceBound; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + sdExtraWords
  have hlll_le : lllWords ≤ 32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
      3 * 64 * FP_L_W + (64 * (64 - 1) / 2) * FP_L_MU := by
    dsimp only [lllWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 64 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_le : scrWords ≤ 26176 := by
    have hnum : (32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
        3 * 64 * FP_L_W + (64 * (64 - 1) / 2) * FP_L_MU) + fpEnumWords + sdExtraWords ≤ 26176 := by
      unfold sdExtraWords sdDualFPWords fpEnumWords FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU
      decide
    dsimp only [scrWords]; omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, hfixed_le, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE
      dsimp only
      rw [Gen.dataBase_eq, hin_eq, hout_eq, hfixed_eq]; unfold spaceBound; omega
  have hdata_ok : BufOk regions (Riscv.dataBase Gen.image) 692 false := by
    refine ⟨by rw [Gen.dataBase_eq]; decide,
      by rw [Gen.dataBase_eq]; unfold MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_data_read
      (by omega)
      (by rw [Gen.image_data_len]; unfold Gen.dataLen; omega)
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscr_base_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hscr_end_eq : regions.scratch.1 + regions.scratch.2 = DIMENSION_INPUT_BASE + 8 * 26176 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq, hfixed_eq]
    unfold spaceBound; omega
  have hscr_lt : DIMENSION_INPUT_BASE + 8 * scrWords < 2 ^ 63 := by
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
  have hall_contig_ok : BufOk regions DIMENSION_INPUT_BASE scrWords true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide,
      by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_rw_contig
      (by simp [regions, dimensionRegions, riscvDimensionOutputBase])
      (by simp [regions, dimensionRegions, riscvDimensionOutputBase])
      (by unfold DIMENSION_INPUT_BASE; omega)
      (by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE; omega)
      (by rw [hscr_base_eq]; unfold DIMENSION_INPUT_BASE; omega)
      (by simp [regions, dimensionRegions])
      (by rw [hscr_end_eq]; omega) true
  have hsb_ok : BufOk regions DIMENSION_INPUT_BASE lllWords true :=
    hall_contig_ok.sub (off := 0) (n := lllWords) (by dsimp only [scrWords]; omega)
  let lay : FPLayout regions k inL outL := {
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := DIMENSION_INPUT_BASE
    hk1 := hk1
    hkN := by unfold FP_N; omega
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hsb_ok := hsb_ok
    hsb_lt := by dsimp only [scrWords] at hscr_lt; omega
  }
  have hsbEnd_eq : lay.sbEnd = DIMENSION_INPUT_BASE + 8 * lllWords := by
    simpa only [lay, lllWords] using lay.sbEnd_eq
  have henum_ok : BufOk regions lay.sbEnd fpEnumWords true := by
    have h := hall_contig_ok.sub (off := lllWords) (n := fpEnumWords) (by dsimp only [scrWords]; omega)
    rwa [← hsbEnd_eq] at h
  have henum_lt : lay.sbEnd + 8 * fpEnumWords < 2 ^ 64 := by
    rw [hsbEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  let elay : EnumLayout regions k inL outL := {
    lay with
    henum_ok := henum_ok
    henum_lt := henum_lt
  }
  have henumEnd_eq : elay.enumEnd = DIMENSION_INPUT_BASE + 8 * (lllWords + fpEnumWords) := by
    have h1 := elay.enumEnd_eq
    have h2 : elay.eb = DIMENSION_INPUT_BASE + 8 * lllWords := hsbEnd_eq
    rw [h1, h2]; ring
  have hsd_ok : BufOk regions elay.enumEnd sdExtraWords true := by
    have h := hall_contig_ok.sub (off := lllWords + fpEnumWords) (n := sdExtraWords) (by dsimp only [scrWords]; omega)
    rwa [← henumEnd_eq] at h
  have hsd_lt : elay.enumEnd + 8 * sdExtraWords < 2 ^ 63 := by
    rw [henumEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  have hmuBase_eq : lay.muBase = DIMENSION_INPUT_BASE + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B +
      k * FP_L_BTMP + 3 * k * FP_L_W) := by
    simp only [lay, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring
  have hbtmpBase_eq : lay.btmpBase = DIMENSION_INPUT_BASE + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B) := by
    simp only [lay, FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring
  have hmu_copy_ok : BufOk regions lay.muBase (k * k * inL) true := by
    have hbig : 64 * 64 * 1 ≤ fpEnumWords + sdExtraWords := by
      unfold sdExtraWords sdDualFPWords fpEnumWords FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU; decide
    have h := hall_contig_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W)
      (n := k * k * inL) (by dsimp only [scrWords, lllWords]; omega)
    rwa [← hmuBase_eq] at h
  have hk_le_sq : k ≤ k * k := Nat.le_mul_of_pos_left k hk1
  have hkk_in : k * k * inL ≤ k * k := by
    have := Nat.mul_le_mul_left (k * k) hinB.2; simpa using this
  have hk_out : k * outL ≤ k := by
    have := Nat.mul_le_mul_left k houtB.2; simpa using this
  exact ⟨hvalid, hdata_ok, ⟨{
    elay with
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_eq_in := rfl
    hin_end_lt_mu := by
      change DIMENSION_INPUT_BASE + 8 + 8 * (k * k * inL) ≤ lay.muBase
      rw [hmuBase_eq]; unfold FP_L_W FP_L_B FP_L_BTMP; omega
    hmu_copy_ok := hmu_copy_ok
    hout_end_lt_btmp := by
      change regions.output.1 + 8 * (k * outL) ≤ lay.btmpBase
      rw [hout_base_eq, hbtmpBase_eq]; unfold FP_L_W FP_L_B; omega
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

private theorem cySDIn_mono {k1 k2 in1 in2 : Nat} (hk : k1 ≤ k2) (hi : in1 ≤ in2) :
    cySDIn k1 in1 ≤ cySDIn k2 in2 := by
  unfold cySDIn
  have hcp : k1 * k1 * in1 ≤ k2 * k2 * in2 := Nat.mul_le_mul (Nat.mul_le_mul hk hk) hi
  have hm : max in1 FP_L_B ≤ max in2 FP_L_B := max_le_max_right _ hi
  have h1 := Nat.mul_le_mul hk (show 30 + (7 + 9 * max in1 FP_L_B) ≤ 30 + (7 + 9 * max in2 FP_L_B) by omega)
  have h2 := Nat.mul_le_mul hk (show 15 + k1 * (30 + (7 + 9 * max in1 FP_L_B)) ≤
    15 + k2 * (30 + (7 + 9 * max in2 FP_L_B)) by omega)
  omega

private theorem cySDOut_mono {k1 k2 o1 o2 : Nat} (hk : k1 ≤ k2) (ho : o1 ≤ o2) :
    cySDOut k1 o1 ≤ cySDOut k2 o2 := by
  unfold cySDOut
  have hcp : k1 * FP_L_B ≤ k2 * FP_L_B := Nat.mul_le_mul_right FP_L_B hk
  have hm : max FP_L_B o1 ≤ max FP_L_B o2 := max_le_max_left _ ho
  have h1 := Nat.mul_le_mul hk (show 24 + (7 + 9 * max FP_L_B o1) ≤ 24 + (7 + 9 * max FP_L_B o2) by omega)
  omega

private def msTrack64 : Nat := 83 * (178 * (64 * (64 - 1) / 2))

private theorem cyFPLLL_64_eq :
    cyFPLLL 64 (2 * msTrack64 + 64) = 8981497256974500 := by decide

private def cyDS64 : Nat → Nat
  | 1  => 62386016078733267715725
  | 2  => 8981497658360536
  | 3  => 8981497875677906
  | 4  => 8981498127398694
  | 5  => 8981498460935521
  | 6  => 8981498980373765
  | 7  => 8981499932665596
  | 8  => 8981501973397542
  | 9  => 8981507050754651
  | 10 => 8981521626806175
  | 11 => 8981569720994479
  | 12 => 8981751958702450
  | 13 => 8982545856966897
  | 14 => 8986529111553712
  | 15 => 9009585703094567
  | 16 => 9163772514707058
  | 17 => 10356369869547625
  | 18 => 21035150547155599
  | 19 => 131809158223273047
  | 20 => 1463752312346207464
  | 21 => 19108593598509147665
  | 22 => 269532467067277163837
  | 23 => 4420751418658754458498
  | _  => 84279351475329798807788

private theorem cyDirectStep_64_le (q : Nat) (hq1 : 1 ≤ q) (hq24 : q ≤ 24) :
    cyDirectStep 64 q msTrack64 21 13 (nodeCapLLL q) ≤ cyDS64 q := by
  interval_cases q <;> (unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual cyDS64; rw [cyFPLLL_64_eq]; decide)

private def cyOpsUpper64 (ops : List SvpOp) : Nat :=
  ops.foldr (fun op acc => (45 + cyDS64 (op.c - op.a)) + acc) 25

private theorem cyAepsOps_le_upper {k ms : Nat} (hk : k ≤ 64) (hms : ms ≤ msTrack64) :
    ∀ ops : List SvpOp, (∀ op ∈ ops, 1 ≤ op.c - op.a ∧ op.c - op.a ≤ 24) →
      cyAepsOps k ms 21 13 nodeCapLLL ops ≤ cyOpsUpper64 ops
  | [], _ => le_rfl
  | op :: ops, hall => by
    have hop := hall op (by simp)
    have hstep : cyAepsStep k ms 21 13 nodeCapLLL op ≤ 45 + cyDS64 (op.c - op.a) := by
      unfold cyAepsStep
      exact Nat.add_le_add_left ((cyDirectStep_mono_k hk hms).trans (cyDirectStep_64_le _ hop.1 hop.2)) 45
    exact Nat.add_le_add hstep (cyAepsOps_le_upper hk hms ops fun x hx => hall x (by simp [hx]))

private theorem cyOpsUpper64_all :
    (List.range 24).all (fun i => decide (cyOpsUpper64 (schedOps (41 + i)) ≤ 68381789564080365017310226)) = true := by
  decide

private theorem cyOpsUpper64_le {k : Nat} (hk41 : 41 ≤ k) (hk64 : k ≤ 64) :
    cyOpsUpper64 (schedOps k) ≤ 68381789564080365017310226 := by
  have h := List.all_eq_true.mp cyOpsUpper64_all (k - 41) (List.mem_range.mpr (by omega))
  rw [show 41 + (k - 41) = k by omega] at h
  exact of_decide_eq_true h

private theorem cyFPAepsMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 64) :
    cyFPAepsMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (178 * (k * (k - 1) / 2))) 21 13 nodeCapLLL + 1 ≤ cycleBound := by
  have hkN : k ≤ 64 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 1 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 64 * (64 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 83 * (178 * (k * (k - 1) / 2)) ≤ msTrack64 := by unfold msTrack64; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (83 * (178 * (k * (k - 1) / 2))) + k ≤ 2 * msTrack64 + 64 by omega)
  have hmid : (if k < 41 then
        25 + cyDirectStep k (min k 24) (83 * (178 * (k * (k - 1) / 2))) 21 13 (nodeCapLLL (min k 24))
      else
        40 + cyAepsOps k (83 * (178 * (k * (k - 1) / 2))) 21 13 nodeCapLLL (schedOps k)) ≤
      40 + 68381789564080365017310226 := by
    by_cases hk41 : k < 41
    · simp only [hk41, ↓reduceIte]
      have hds := (cyDirectStep_mono_k (q := min k 24) (BuP := 21) (BuD := 13) (nc := nodeCapLLL (min k 24)) hkN hms).trans
        (cyDirectStep_64_le (min k 24) (by omega) (Nat.min_le_right k 24))
      have hds_ub : cyDS64 (min k 24) ≤ 84279351475329798807788 := by
        unfold cyDS64; split <;> omega
      omega
    · simp only [hk41, ↓reduceIte]
      have hchk := checkSchedK_true (by omega : 41 ≤ k) hkN
      unfold checkSchedK at hchk
      simp only [Bool.and_eq_true] at hchk
      have hops_ok : ∀ op ∈ schedOps k, 1 ≤ op.c - op.a ∧ op.c - op.a ≤ 24 := fun op hop => by
        have h := List.all_eq_true.mp hchk.1.2 op hop
        simp only [decide_eq_true_eq] at h
        omega
      have hops_le := (cyAepsOps_le_upper hkN hms (schedOps k) hops_ok).trans
        (cyOpsUpper64_le (by omega) hkN)
      omega
  have htop : cySDPrologue + cySDIn 64 1 + (6 + cyFPLLL 64 (2 * msTrack64 + 64)) +
      (40 + 68381789564080365017310226) + cySDOut 64 1 + 5 + 1 ≤ cycleBound := by
    rw [cyFPLLL_64_eq]; decide
  unfold cyFPAepsMain cyFPAepsCore
  omega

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
  have hk64 : k ≤ 64 := hkp.trans hpn
  obtain ⟨hvalid, hdata_ok, dlay, hinBase_eq, houtBase_eq, _hsb_eq⟩ := mkFPSlideDualLayout hk hkp hpn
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
    have hbits : riscvDimensionEntryBits p ≤ 32 := entryBits_le_max hpn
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
      have : k ≤ 2 ^ 6 := hk64
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 32) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 64 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 70 := by rw [← pow_add]
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams64.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 70 ≤ 178))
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
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hlat_out, hbd_out⟩ :=
    run_fpaeps_core dlay fpParams64 B0 hdet0 hrows0_M0 hk64
      (fun hk2 => hadamard_lllPhi_bound64 B0 hdet0 hk2 hrows0_M0)
      (fun hk2 => mkSDCtrlArith64 B0 hk2 hk64 hdet0 hrows0_r0)
      hdata_ok
      (s0 := s0)
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
      (data_initial basis hkp hpn)
  have hhsv : HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) :=
    hermiteShortVector_of_bD_one_le hk basis hdet hlat_out ((676 : ℝ) / 100) (by norm_num) hbd_out
      (by unfold gammaNumerator gammaDenominator; norm_num)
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
      cyFPAepsCore k (inputLimbs p) (83 * (178 * (k * (k - 1) / 2))) 21 13 nodeCapLLL +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cyFPAepsMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (178 * (k * (k - 1) / 2))) 21 13 nodeCapLLL := by
    unfold cyFPAepsMain; exact (Nat.add_assoc _ _ _).symm
  have rMain := r_core.thenDo r_out
  have he83 : fpParams64.e_half = 83 := rfl
  rw [he83, hcy_eq] at rMain
  have hcy := cyFPAepsMain_le_cycleBound hk hkp hpn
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
