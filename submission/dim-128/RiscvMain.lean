import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPAepsMain

/-!
# Certified RV64IM Compact 576-bit Fixed-Point `FP-AEPS25` Solver (`dim-128`, `n ≤ 128`)

Certifies a 3,271-instruction RV64IM Compact 576-bit Fixed-Point Cholesky + Primal/Dual AEPS25
Recursive Schedule Engine (`FP-AEPS25`) with `FP_P = 576`, `FP_MAX_Q = 28`, `FP_L_B = 2`,
`FP_L_BTMP = 6`, `FP_L_MU = 10`, `FP_L_W = 17`, `55,680`-byte packed primal+dual DP-tree schedule
table (`6,960` 64-bit words, 4 ops/word with 7-bit `c - 1` encoding, `k = 69..128`), hybrid
`c = 7` (`q ≤ 20`) + `c = 11` (`21 ≤ q ≤ 28`) pure-LLL Chernoff certificates, and exact
`d = 2..28` Hermite upper bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`,
`ZubrilinaDataA`/`B` `d = 5..7, 9..16`, `CohnElkiesData1728` `d = 17..28`):
- `W = 168701378352882077356427538344407` (`≈ 1.687e32`, `2^107.06`),
- `S = 10039904` bits (`10.040 Mbits`, `1.226 MiB`),
- `gamma = 4500 / 100` (`45.00`) across all `1 ≤ k ≤ p ≤ 128`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.Bkz
open HermiteSVP.MonotoneAeps HermiteSVP.AepsDim128Schedules

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 128

def cycleBound : Nat := 168701378352882077356427538344407

def spaceBound : Nat := 10039904

def gammaNumerator : Nat := 4500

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
    outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 45 := by decide
  have hlog : (45 : Nat).log2 = 5 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 68764 := by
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

private theorem permits_data_read {regions : MemoryRegions} {addr : Nat}
    (h1 : Riscv.dataBase Gen.image ≤ addr) (h2 : addr + 8 ≤ Riscv.dataBase Gen.image + Gen.image.data.length) :
    regions.permits Gen.image addr 8 false = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem data_initial {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp128 : p ≤ 128) :
    ∀ idx < 6960,
      rdW (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
        (Riscv.dataBase Gen.image + 8 * idx) = Gen.image.dataWord (8 * idx) := by
  intro idx hidx
  have hk128 : k ≤ 128 := hkp.trans hp128
  have hinB := inputLimbs_bounds hp128
  have hk_sq : k * k ≤ 128 * 128 := Nat.mul_le_mul hk128 hk128
  have hlt_addr : Riscv.dataBase Gen.image + 8 * idx < 2 ^ 64 := by
    rw [Gen.dataBase_eq]; omega
  have hnot_in : ¬(DIMENSION_INPUT_BASE ≤ Riscv.dataBase Gen.image + 8 * idx ∧
      Riscv.dataBase Gen.image + 8 * idx < riscvDimensionOutputBase p k) := by
    rw [Gen.dataBase_eq]; unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
    have : k * k * inputLimbs p ≤ 128 * 128 * 1 := Nat.mul_le_mul hk_sq hinB.2
    omega
  unfold rdW riscvDimensionInitial
  simp only [MachineState.getMem, MachineState.setReg,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_addr,
    hnot_in, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left]

private theorem mkFPSlideDualLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 128) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    BufOk regions (Riscv.dataBase Gen.image) 6960 false ∧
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
  have hout_words : k * outL ≤ 128 * 2 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (68764 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 2)) := by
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
        (33 * 64 + 8 * (68764 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 2))) ≤ spaceBound := by
      unfold sdExtraWords sdDualFPWords fpEnumWords FP_MAX_Q FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound
      decide
    dsimp only [scrWords]; omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold spaceBound; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE spaceBound
      dsimp only
      rw [Gen.dataBase_eq, hin_eq, hout_eq]; omega
  have hdata_ok : BufOk regions (Riscv.dataBase Gen.image) 6960 false := by
    refine ⟨by rw [Gen.dataBase_eq]; decide,
      by rw [Gen.dataBase_eq]; unfold MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_data_read
      (by omega)
      (by rw [Gen.image_data_len]; unfold Gen.dataLen; omega)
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
    hsb_ok := hsb_ok
    hsb_lt := by dsimp only [scrWords] at hscr_lt; omega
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
  exact ⟨hvalid, hdata_ok, ⟨{
    elay with
    hin_ok := hin_ok
    hout_ok := hout_ok
    hin_sb := by dsimp only [elay, lay]; rw [hsb_eq]; omega
    hout_sb := by dsimp only [elay, lay]; rw [hout_base_eq, hsb_eq]
    hin_out := by dsimp only [elay, lay]; rw [hout_base_eq]; omega
    hsd_ok := hsd_ok
    hsd_lt := hsd_lt
  }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 2. O(1) Exact Monotonic Cycle Bound Check for All `1 ≤ k ≤ 128`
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

private def msTrack128 : Nat := 83 * (241 * (128 * (128 - 1) / 2))

private theorem cyFPLLL_128_eq :
    cyFPLLL 128 (2 * msTrack128 + 128) = 280467532136401664 := by decide

private def cyDS128 : Nat → Nat
  | 1  => 53473843185062223780510440953
  | 2  => 280467532926376636
  | 3  => 280467533348860936
  | 4  => 280467533835195394
  | 5  => 280467534477070957
  | 6  => 280467535474698943
  | 7  => 280467537301345846
  | 8  => 280467541209946383
  | 9  => 280467550914407923
  | 10 => 280467578701667101
  | 11 => 280467670119036943
  | 12 => 280468015450543323
  | 13 => 280469515138024009
  | 14 => 280477015993752700
  | 15 => 280520298709651183
  | 16 => 280808853679808878
  | 17 => 283033983671762377
  | 18 => 302898749878473354
  | 19 => 508355765930985655
  | 20 => 2971624350374755600
  | 21 => 54334218098146635193
  | 22 => 688288042983128409031
  | 23 => 10179476643764513824537
  | 24 => 175058464775504228612932
  | 25 => 3499483632580776493225229
  | 26 => 81316139385978121298924485
  | 27 => 2196357830482554210429664872
  | _  => 68957737518891073070611015190

private theorem cyDirectStep_128_le (q : Nat) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) :
    cyDirectStep 128 q msTrack128 23 13 (nodeCapLLL q) ≤ cyDS128 q := by
  interval_cases q <;> (unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual cyDS128; rw [cyFPLLL_128_eq]; decide)

private def cyOpsUpper128 (ops : List SvpOp) : Nat :=
  ops.foldr (fun op acc => (46 + cyDS128 (op.c - op.a)) + acc) 25

private theorem cyAepsOps_le_upper {k ms : Nat} (hk : k ≤ 128) (hms : ms ≤ msTrack128) :
    ∀ ops : List SvpOp, (∀ op ∈ ops, 1 ≤ op.c - op.a ∧ op.c - op.a ≤ 28) →
      cyAepsOps k ms 23 13 nodeCapLLL ops ≤ cyOpsUpper128 ops
  | [], _ => le_rfl
  | op :: ops, hall => by
    have hop := hall op (by simp)
    have hstep : cyAepsStep k ms 23 13 nodeCapLLL op ≤ 46 + cyDS128 (op.c - op.a) := by
      unfold cyAepsStep
      exact Nat.add_le_add_left ((cyDirectStep_mono_k hk hms).trans (cyDirectStep_128_le _ hop.1 hop.2)) 46
    exact Nat.add_le_add hstep (cyAepsOps_le_upper hk hms ops fun x hx => hall x (by simp [hx]))

private def treeCyUpper128 : AepsTree → Nat
  | .id _ => 0
  | .lll _ _ => 0
  | .svp n => 46 + cyDS128 n
  | .dual _ _ t => treeCyUpper128 t
  | .left _ _ _ t1 t2 => treeCyUpper128 t1 + treeCyUpper128 t2
  | .right _ _ _ t1 t2 => treeCyUpper128 t1 + treeCyUpper128 t2

private theorem cyOpsUpper128_append (l1 l2 : List SvpOp) :
    cyOpsUpper128 (l1 ++ l2) + 25 = cyOpsUpper128 l1 + cyOpsUpper128 l2 := by
  induction l1 with
  | nil => simp [cyOpsUpper128]; omega
  | cons op tl ih => simp only [List.cons_append, cyOpsUpper128, List.foldr_cons] at ih ⊢; omega

private theorem cyOpsUpper128_compile :
    ∀ (t : AepsTree) (isDual : Bool) (a c : Nat),
      t.WF → a + t.dim = c →
      cyOpsUpper128 (stripLLL (compile isDual a c t)) = treeCyUpper128 t + 25 := by
  intro t
  induction t with
  | id n => intro _ _ _ _ _; simp [compile, stripLLL, cyOpsUpper128, treeCyUpper128]
  | lll n r => intro _ _ _ _ _; simp [compile, stripLLL, cyOpsUpper128, treeCyUpper128]
  | svp n =>
    intro isDual a c _ hdim
    simp only [AepsTree.dim] at hdim
    cases isDual <;> simp [compile, stripLLL, cyOpsUpper128, treeCyUpper128, show c - a = n by omega]
  | dual n r t ih =>
    intro isDual a c hwf hdim
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    exact ih (!isDual) a c hwf.2.2.2.2 (by rw [hwf.2.2.1]; exact hdim)
  | left n p r t1 t2 ih1 ih2 =>
    intro isDual a c hwf hdim
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    obtain ⟨_, _, _, hd1, _, hd2, _, hwf1, hwf2⟩ := hwf
    cases isDual
    · simp only [compile, Bool.not_false, ↓reduceIte, stripLLL_append]
      have h := cyOpsUpper128_append (stripLLL (compile false a c t1)) (stripLLL (compile false a (a + p) t2))
      rw [ih1 false a c hwf1 (by rw [hd1]; exact hdim), ih2 false a (a + p) hwf2 (by rw [hd2])] at h
      simp only [treeCyUpper128]; omega
    · simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stripLLL_append]
      have h := cyOpsUpper128_append (stripLLL (compile true a c t1)) (stripLLL (compile true (c - p) c t2))
      rw [ih1 true a c hwf1 (by rw [hd1]; exact hdim), ih2 true (c - p) c hwf2 (by rw [hd2]; omega)] at h
      simp only [treeCyUpper128]; omega
  | right n p r t1 t2 ih1 ih2 =>
    intro isDual a c hwf hdim
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    obtain ⟨_, _, _, hd1, _, hd2, _, hwf1, hwf2⟩ := hwf
    cases isDual
    · simp only [compile, Bool.not_false, ↓reduceIte, stripLLL_append]
      have h := cyOpsUpper128_append (stripLLL (compile false a c t1)) (stripLLL (compile false (a + p) c t2))
      rw [ih1 false a c hwf1 (by rw [hd1]; exact hdim), ih2 false (a + p) c hwf2 (by rw [hd2]; omega)] at h
      simp only [treeCyUpper128]; omega
    · simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stripLLL_append]
      have h := cyOpsUpper128_append (stripLLL (compile true a c t1)) (stripLLL (compile true a (c - p) t2))
      rw [ih1 true a c hwf1 (by rw [hd1]; exact hdim), ih2 true a (c - p) hwf2 (by rw [hd2]; omega)] at h
      simp only [treeCyUpper128]; omega

private theorem treeCyUpper128_all :
    (List.range 60).all (fun i => decide (treeCyUpper128 (schedTree (69 + i)) + 25 ≤ 168701378352881796888895401032476)) = true := by
  decide

private theorem cyOpsUpper128_le {k : Nat} (hk69 : 69 ≤ k) (hk128 : k ≤ 128) :
    cyOpsUpper128 (schedOps k) ≤ 168701378352881796888895401032476 := by
  have hchk := checkSchedK_true hk69 hk128
  unfold checkSchedK checkTreeAt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hwf := AepsTree.wf_of_wfBool hchk.1.1.1.1.1.1.1.1
  have hdim := hchk.1.1.1.1.1.1.1.2
  have heq : cyOpsUpper128 (schedOps k) = treeCyUpper128 (schedTree k) + 25 := by
    unfold schedOps
    exact cyOpsUpper128_compile (schedTree k) false 0 k hwf (by omega)
  rw [heq]
  have h := List.all_eq_true.mp treeCyUpper128_all (k - 69) (List.mem_range.mpr (by omega))
  rw [show 69 + (k - 69) = k by omega] at h
  exact of_decide_eq_true h

private theorem cyFPAepsMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 128) :
    cyFPAepsMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (241 * (k * (k - 1) / 2))) 23 13 nodeCapLLL + 1 ≤ cycleBound := by
  have hkN : k ≤ 128 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 1 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 2 := (outputLimbs_bounds hpN).2
  have htri : k * (k - 1) / 2 ≤ 128 * (128 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hms : 83 * (241 * (k * (k - 1) / 2)) ≤ msTrack128 := by unfold msTrack128; omega
  have hin := cySDIn_mono hkN hin_le
  have hout := cySDOut_mono hkN hout_le
  have hfplll := cyFPLLL_mono hkN (show 2 * (83 * (241 * (k * (k - 1) / 2))) + k ≤ 2 * msTrack128 + 128 by omega)
  have hmid : (if k < 69 then
        25 + cyDirectStep k (min k 28) (83 * (241 * (k * (k - 1) / 2))) 23 13 (nodeCapLLL (min k 28))
      else
        40 + cyAepsOps k (83 * (241 * (k * (k - 1) / 2))) 23 13 nodeCapLLL (schedOps k)) ≤
      40 + 168701378352881796888895401032476 := by
    by_cases hk69 : k < 69
    · simp only [hk69, ↓reduceIte]
      have hds := (cyDirectStep_mono_k (q := min k 28) (BuP := 23) (BuD := 13) (nc := nodeCapLLL (min k 28)) hkN hms).trans
        (cyDirectStep_128_le (min k 28) (by omega) (Nat.min_le_right k 28))
      have hds_ub : cyDS128 (min k 28) ≤ 68957737518891073070611015190 := by
        unfold cyDS128; split <;> omega
      omega
    · simp only [hk69, ↓reduceIte]
      have hchk := checkSchedK_true (by omega : 69 ≤ k) hkN
      unfold checkSchedK checkTreeAt at hchk
      simp only [Bool.and_eq_true] at hchk
      have hops_ok : ∀ op ∈ schedOps k, 1 ≤ op.c - op.a ∧ op.c - op.a ≤ 28 := fun op hop => by
        have h := List.all_eq_true.mp hchk.1.2 op hop
        simp only [decide_eq_true_eq] at h
        omega
      have hops_le := (cyAepsOps_le_upper hkN hms (schedOps k) hops_ok).trans
        (cyOpsUpper128_le (by omega) hkN)
      omega
  have htop : cySDPrologue + cySDIn 128 1 + (6 + cyFPLLL 128 (2 * msTrack128 + 128)) +
      (40 + 168701378352881796888895401032476) + cySDOut 128 2 + 5 + 1 ≤ cycleBound := by
    rw [cyFPLLL_128_eq]; decide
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
  have hk128 : k ≤ 128 := hkp.trans hpn
  obtain ⟨hvalid, hdata_ok, dlay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkFPSlideDualLayout hk hkp hpn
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
  have hrows0_M0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams64.M_sq_0 := fun r hr =>
    (hrows0_r0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide : 103 ≤ 241))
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
    run_fpaeps_core dlay fpParams64 B0 hdet0 hrows0_M0 hk128
      (fun hk2 => hadamard_lllPhi_bound64 B0 hdet0 hk2 hrows0_M0)
      (fun hk2 => mkSDCtrlArith64 B0 hk2 hk128 hdet0 hrows0_r0)
      hdata_ok
      (s0 := s0)
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
      (data_initial basis hkp hpn)
  have hhsv : HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) :=
    hermiteShortVector_of_bD_one_le hk basis hdet hlat_out ((4500 : ℝ) / 100) (by norm_num) hbd_out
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
      cyFPAepsCore k (inputLimbs p) (83 * (241 * (k * (k - 1) / 2))) 23 13 nodeCapLLL +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cyFPAepsMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (241 * (k * (k - 1) / 2))) 23 13 nodeCapLLL := by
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
