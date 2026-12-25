import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.FPParams16

/-!
# Certified RV64IM Fixed-Point Cholesky LLL Hermite-SVP Solver (`dim-31`, `n ≤ 31`)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 31

def cycleBound : Nat := 1890336210536447

def spaceBound : Nat := 83837536

def gammaNumerator : Nat := 957

def gammaDenominator : Nat := 100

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
-- 2. Hadamard Potential Bound, Exact LLL Hermite Factor & Cycle Bound
-- =====================================================================

private theorem inputLimbs_eq_one {p : Nat} (hp : p ≤ 31) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS SIGN_BIT_COUNT WORD_BITS
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp : p ≤ 31) :
    outputLimbs p gammaNumerator gammaDenominator = 1 := by
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS gammaNumerator gammaDenominator
  interval_cases p <;> decide

private theorem entryBits_le {p : Nat} (hp : p ≤ 31) : riscvDimensionEntryBits p ≤ 24 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  interval_cases p <;> decide

private theorem rowSqQ_le_pow {p k : Nat} (hpn : p ≤ 31) (hkn : k ≤ 31)
    (basis : Basis k) (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    let B0 : Fin k → Fin k → Int := fun r u => basis u r
    ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 53 := by
  intro B0 r hr
  have heb := entryBits_le hpn
  have h1 : ∀ u : Fin k, (B0 ⟨r, hr⟩ u : ℚ) ^ 2 ≤ (2 : ℚ) ^ 48 := fun u => by
    have hnat : (basis u ⟨r, hr⟩).natAbs < 2 ^ 24 :=
      (hfit u ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) heb)
    have hint : |basis u ⟨r, hr⟩| < (2 : Int) ^ 24 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hnat
    have hq : (B0 ⟨r, hr⟩ u : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 24) ^ 2 := by
      have habs : |(B0 ⟨r, hr⟩ u : ℚ)| ≤ (2 : ℚ) ^ 24 := by
        have := le_of_lt hint; exact_mod_cast this
      nlinarith [sq_abs (B0 ⟨r, hr⟩ u : ℚ), abs_nonneg (B0 ⟨r, hr⟩ u : ℚ)]
    simpa [← pow_mul] using hq
  calc rowSqQ B0 r hr
      = ∑ u : Fin k, (B0 ⟨r, hr⟩ u : ℚ) ^ 2 := by
        unfold rowSqQ gramMat; simp [Int.cast_sum, sq]
    _ ≤ ∑ _u : Fin k, (2 : ℚ) ^ 48 := Finset.sum_le_sum fun u _ => h1 u
    _ = (k : ℚ) * (2 : ℚ) ^ 48 := by simp
    _ ≤ (2 : ℚ) ^ 5 * (2 : ℚ) ^ 48 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 2 ^ 5 by omega)) (by positivity)
    _ = (2 : ℚ) ^ 53 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 53 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem pow_half_2479_83_lt : 2 * 2479 ^ 83 < 2500 ^ 83 := by decide

private theorem prod_le_prod_nn {ι α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [DecidableEq ι] (s : Finset ι) (f g : ι → α)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    have ihs := ih hfs (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hle_a ihs hps (le_trans hfa hle_a)

private theorem hadamard_lllPhi_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 53) :
    (fpParams256.d_swap_num : Int) ^ (83 * (53 * (k * (k - 1) / 2))) * lllPhi (gramMat B0) <
      (fpParams256.d_swap_den : Int) ^ (83 * (53 * (k * (k - 1) / 2))) := by
  let e : Nat := 53 * (k * (k - 1) / 2)
  have he_pos : 1 ≤ e := by
    dsimp only [e]
    have h1 : 2 ≤ k * (k - 1) := by
      have : 1 ≤ k - 1 := by omega
      exact Nat.mul_le_mul hk2 this
    omega
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ e := by
    have hbd : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 53) ^ m := fun m hm => by
      induction m with
      | zero => rw [bD_zero]; simp
      | succ m ih =>
        have hm' : m < k := by omega
        have hpos_m : (0 : ℚ) < (bD (gramMat B0) m : ℚ) := by exact_mod_cast bD_gram_pos B0 hdet0 (by omega)
        have hgs : gsSqQ B0 m hm' = (bD (gramMat B0) (m + 1) : ℚ) / (bD (gramMat B0) m : ℚ) :=
          gsSqQ_eq_bD_div B0 hdet0 hm'
        have hgs_pos_m : (0 : ℚ) < gsSqQ B0 m hm' := by
          rw [hgs]; exact div_pos (Int.cast_pos.mpr (bD_gram_pos B0 hdet0 (by omega))) hpos_m
        have hgs_le_row : gsSqQ B0 m hm' ≤ rowSqQ B0 m hm' := by
          have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B0 hm' hm'
          have hdiag : gsR B0 m m hm' hm' = gsSqQ B0 m hm' := gsR_self B0 hdet0 hm'
          rw [hdiag] at hcs
          nlinarith
        have hle_row : gsSqQ B0 m hm' ≤ (2 : ℚ) ^ 53 :=
          hgs_le_row.trans (hrows m hm')
        rw [hgs, div_le_iff₀ hpos_m] at hle_row
        calc (bD (gramMat B0) (m + 1) : ℚ)
            ≤ (2 : ℚ) ^ 53 * (bD (gramMat B0) m : ℚ) := hle_row
          _ ≤ (2 : ℚ) ^ 53 * ((2 : ℚ) ^ 53) ^ m :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
          _ = ((2 : ℚ) ^ 53) ^ (m + 1) := by ring
    unfold lllPhi
    push_cast
    calc (∏ i ∈ Finset.Ico 1 k, (bD (gramMat B0) i : ℚ))
        ≤ ∏ i ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 53) ^ i :=
          prod_le_prod_nn _ _ _
            (fun i hi => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := Finset.mem_Ico.mp hi; omega)).le)
            (fun i hi => hbd i (by have := Finset.mem_Ico.mp hi; omega))
      _ = ((2 : ℚ) ^ 53) ^ (∑ i ∈ Finset.Ico 1 k, i) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℚ) ^ e := by
          rw [← pow_mul]
          congr 1
          have hsum : ∑ i ∈ Finset.Ico 1 k, i = k * (k - 1) / 2 := by
            have h1 : ∑ i ∈ Finset.Ico 1 k, i = ∑ i ∈ Finset.range k, i := by
              rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (f := fun i => i) (by omega : 0 ≤ 1) (by omega : 1 ≤ k)]
              simp
            rw [h1, Finset.sum_range_id]
          dsimp only [e]; rw [hsum]
  have hlt_q : ((2479 : ℚ) ^ (83 * e)) * (lllPhi (gramMat B0) : ℚ) < (2500 : ℚ) ^ (83 * e) := by
    have hstep : (2479 : ℚ) ^ 83 * 2 < (2500 : ℚ) ^ 83 := by
      have := pow_half_2479_83_lt
      exact_mod_cast (by omega : 2479 ^ 83 * 2 < 2500 ^ 83)
    have hpow : ((2479 : ℚ) ^ 83 * 2) ^ e < ((2500 : ℚ) ^ 83) ^ e :=
      pow_lt_pow_left₀ hstep (by positivity) (by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
    calc (2479 : ℚ) ^ (83 * e) * (lllPhi (gramMat B0) : ℚ)
        ≤ (2479 : ℚ) ^ (83 * e) * (2 : ℚ) ^ e :=
          mul_le_mul_of_nonneg_left hphi_le (by positivity)
      _ < (2500 : ℚ) ^ (83 * e) := hpow
  change ((2479 : Int) ^ (83 * e)) * lllPhi (gramMat B0) < (2500 : Int) ^ (83 * e)
  exact_mod_cast hlt_q

private theorem cyFPLLLMain_le_cycleBound {p k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p) (hpn : p ≤ 31) :
    cyFPLLLMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (83 * (53 * (k * (k - 1) / 2))) + 1 ≤ cycleBound := by
  rw [inputLimbs_eq_one hpn, outputLimbs_eq_one hpn]
  have hkn : k ≤ 31 := by omega
  interval_cases k <;> decide

private theorem lll_hermiteShortVector {k : Nat} (hk : 1 ≤ k) (hkn : k ≤ 31)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    {R_out : Fin k → Fin k → Int}
    (hlat : SameRowLat R_out (fun r u => basis u r))
    (hk1_res : k = 1 → R_out = (fun r u => basis u r))
    (hlll : 2 ≤ k → ∃ MU D, FPCholeskyInv R_out MU D k FP_P (50 / 37)) :
    HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) := by
  let B0 : Fin k → Fin k → Int := fun r u => basis u r
  have hdet_eq : (Matrix.of B0).det = basis.det := by
    have : Matrix.of B0 = basis.transpose := by ext i j; rfl
    rw [this, Matrix.det_transpose]
  have hdet0 : (Matrix.of B0).det ≠ 0 := by rw [hdet_eq]; exact hdet
  have hdet_abs_eq : |(Matrix.of R_out).det| = |basis.det| := by
    rw [← hdet_eq]
    have hmul1 : ∃ U : Matrix (Fin k) (Fin k) Int, Matrix.of R_out = U * Matrix.of B0 := by
      choose c hc using hlat.2
      refine ⟨Matrix.of c, ?_⟩
      ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hc i j
    have hmul2 : ∃ V : Matrix (Fin k) (Fin k) Int, Matrix.of B0 = V * Matrix.of R_out := by
      choose c hc using hlat.1
      refine ⟨Matrix.of c, ?_⟩
      ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hc i j
    obtain ⟨U, hU⟩ := hmul1
    obtain ⟨V, hV⟩ := hmul2
    have hd1 : (Matrix.of R_out).det = U.det * (Matrix.of B0).det := by rw [hU, Matrix.det_mul]
    have hd2 : (Matrix.of B0).det = V.det * (Matrix.of R_out).det := by rw [hV, Matrix.det_mul]
    have huv : U.det * V.det = 1 := by
      have h : (U.det * V.det - 1) * (Matrix.of B0).det = 0 := by
        calc (U.det * V.det - 1) * (Matrix.of B0).det
            = V.det * (U.det * (Matrix.of B0).det) - (Matrix.of B0).det := by ring
          _ = V.det * (Matrix.of R_out).det - (Matrix.of B0).det := by rw [← hd1]
          _ = 0 := by rw [← hd2, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hdet0)
    have hu_abs : |U.det| = 1 :=
      Int.eq_one_of_mul_eq_one_right (abs_nonneg U.det) (by rw [← abs_mul, huv]; simp)
    rw [hd1, abs_mul, hu_abs, one_mul]
  have hdetR : (Matrix.of R_out).det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs_eq; exact hdet (abs_eq_zero.mp hdet_abs_eq.symm)
  have hinL : InLattice basis (R_out ⟨0, hk⟩) := by
    obtain ⟨c, hc⟩ := hlat.2 ⟨0, hk⟩
    refine ⟨c, fun i => ?_⟩
    simpa [B0, mul_comm] using hc i
  have hgs_pos : ∀ r (hr : r < k), (0 : ℚ) < gsSqQ R_out r hr := fun r hr => by
    rw [gsSqQ_eq_bD_div R_out hdetR hr]
    exact div_pos (Int.cast_pos.mpr (bD_gram_pos R_out hdetR (by omega)))
                  (Int.cast_pos.mpr (bD_gram_pos R_out hdetR (by omega)))
  have hne0 : R_out ⟨0, hk⟩ ≠ 0 := by
    intro h0
    have hsq0 : rowSqQ R_out 0 hk = 0 := by
      unfold rowSqQ gramMat; simp [h0]
    have hpos : 0 < rowSqQ R_out 0 hk := by
      have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ R_out hk hk
      have hdiag : gsR R_out 0 0 hk hk = gsSqQ R_out 0 hk := gsR_self R_out hdetR hk
      rw [hdiag] at hcs
      have hp := hgs_pos 0 hk
      nlinarith
    linarith
  refine ⟨hne0, hinL, ?_⟩
  unfold HermiteLengthBound
  have hdet_pos : (0 : ℝ) < (|basis.det| : ℝ) := by
    exact_mod_cast abs_pos.mpr hdet
  by_cases hk2 : 2 ≤ k
  · obtain ⟨MU, D, hinv⟩ := hlll hk2
    have hgs0 : (squaredNorm (R_out ⟨0, hk⟩) : ℝ) = (gsSqQ R_out 0 hk : ℝ) := by
      have h1 : gsSqQ R_out 0 hk = (squaredNorm (R_out ⟨0, hk⟩) : ℚ) := by
        rw [gsSqQ_eq_bD_div R_out hdetR hk, bD_zero, Int.cast_one, div_one]
        have hb1 : bD (gramMat R_out) 1 = squaredNorm (R_out ⟨0, hk⟩) := by
          unfold bD squaredNorm gramMat
          simp [hk, sq]
        rw [hb1]
      have h1R : ((gsSqQ R_out 0 hk : ℚ) : ℝ) = ((squaredNorm (R_out ⟨0, hk⟩) : Int) : ℝ) := by
        exact_mod_cast h1
      simpa using h1R.symm
    have hprod_gs : (|basis.det| : ℝ) ^ 2 = ∏ i : Fin k, (gsSqQ R_out i.val i.isLt : ℝ) := by
      have hdet_gram : (gramMat R_out).det = (Matrix.of R_out).det ^ 2 := by
        have hgm : gramMat R_out = Matrix.of R_out * (Matrix.of R_out).transpose := by
          ext i j; simp [gramMat, Matrix.mul_apply]
        rw [hgm, Matrix.det_mul, Matrix.det_transpose, sq]
      have h1 : bD (gramMat R_out) k = (Matrix.of R_out).det ^ 2 := by
        rw [bD_self, hdet_gram]
      have h2 := bD_eq_prod_gsSqQ R_out hdetR (le_refl k)
      have hdet_sq : (|basis.det| : ℝ) ^ 2 = ((Matrix.of R_out).det : ℝ) ^ 2 := by
        have h3 : (|basis.det| : ℝ) = (|(Matrix.of R_out).det| : ℝ) := by exact_mod_cast hdet_abs_eq.symm
        rw [h3, sq_abs]
      rw [hdet_sq]
      have h4 : ((bD (gramMat R_out) k : Int) : ℝ) = ((Matrix.of R_out).det : ℝ) ^ 2 := by exact_mod_cast h1
      rw [← h4]
      have h2R : ((bD (gramMat R_out) k : ℚ) : ℝ) = ((∏ l : Fin k, gsSqQ R_out l.val l.isLt : ℚ) : ℝ) := by
        exact_mod_cast h2
      simpa [Rat.cast_prod] using h2R
    have hstep : ∀ i (hi : i < k), (gsSqQ R_out 0 hk : ℝ) ≤ ((50 / 37 : ℝ) ^ i) * (gsSqQ R_out i hi : ℝ) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hlov := hinv.hlov i (by omega)
        have hlovR : (gsSqQ R_out i (by omega) : ℝ) ≤ (50 / 37 : ℝ) * (gsSqQ R_out (i + 1) hi : ℝ) := by
          have : ((gsSqQ R_out i (by omega) : ℚ) : ℝ) ≤ (((50 / 37 : ℚ) * gsSqQ R_out (i + 1) hi : ℚ) : ℝ) := by
            exact_mod_cast hlov
          simpa using this
        calc (gsSqQ R_out 0 hk : ℝ)
            ≤ (50 / 37 : ℝ) ^ i * (gsSqQ R_out i (by omega) : ℝ) := ih (by omega)
          _ ≤ (50 / 37 : ℝ) ^ i * ((50 / 37 : ℝ) * (gsSqQ R_out (i + 1) hi : ℝ)) :=
              mul_le_mul_of_nonneg_left hlovR (by positivity)
          _ = (50 / 37 : ℝ) ^ (i + 1) * (gsSqQ R_out (i + 1) hi : ℝ) := by rw [pow_succ]; ring
    have hpow_k : (gsSqQ R_out 0 hk : ℝ) ^ k ≤ ((50 / 37 : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2 := by
      rw [hprod_gs]
      calc (gsSqQ R_out 0 hk : ℝ) ^ k
          = ∏ _i : Fin k, (gsSqQ R_out 0 hk : ℝ) := by simp
        _ ≤ ∏ i : Fin k, ((50 / 37 : ℝ) ^ i.val * (gsSqQ R_out i.val i.isLt : ℝ)) :=
            prod_le_prod_nn _ _ _
              (fun _ _ => by exact_mod_cast (hgs_pos 0 hk).le)
              (fun i _ => hstep i.val i.isLt)
        _ = (∏ i : Fin k, (50 / 37 : ℝ) ^ i.val) * (∏ i : Fin k, (gsSqQ R_out i.val i.isLt : ℝ)) :=
            Finset.prod_mul_distrib
        _ = (50 / 37 : ℝ) ^ (k * (k - 1) / 2) * (∏ i : Fin k, (gsSqQ R_out i.val i.isLt : ℝ)) := by
            congr 1
            rw [Finset.prod_pow_eq_pow_sum]
            congr 1
            rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    have hgamma_pow : (50 / 37 : ℝ) ^ (k * (k - 1) / 2) ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ (2 * k) := by
      unfold gammaNumerator gammaDenominator
      have h1 : (50 / 37 : ℚ) ^ (31 - 1) ≤ (957 / 100 : ℚ) ^ 4 := by norm_num
      have h2 : (50 / 37 : ℚ) ^ (k - 1) ≤ (957 / 100 : ℚ) ^ 4 :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans h1
      have h3 : ((50 / 37 : ℚ) ^ (k - 1)) ^ k ≤ ((957 / 100 : ℚ) ^ 4) ^ k :=
        pow_le_pow_left₀ (by positivity) h2 k
      have heven : k * (k - 1) / 2 * 2 = (k - 1) * k := by
        have : k * (k - 1) / 2 * 2 ≤ (k - 1) * k := by rw [Nat.mul_comm (k - 1) k]; exact Nat.div_mul_le_self _ 2
        interval_cases k <;> decide
      have hq : (50 / 37 : ℚ) ^ (k * (k - 1) / 2) ≤ (957 / 100 : ℚ) ^ (2 * k) := by
        refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
        rw [← pow_mul, ← pow_mul, heven, show 2 * k * 2 = 4 * k by omega]
        simpa [← pow_mul] using h3
      have hR : (((50 / 37 : ℚ) ^ (k * (k - 1) / 2) : ℚ) : ℝ) ≤ (((957 / 100 : ℚ) ^ (2 * k) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa using hR
    have hsq_pow : (squaredNorm (R_out ⟨0, hk⟩) : ℝ) ^ k ≤
        (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2) ^ k * (|basis.det| : ℝ) ^ 2 := by
      rw [hgs0, ← pow_mul]
      exact hpow_k.trans (mul_le_mul_of_nonneg_right hgamma_pow (by positivity))
    have hrhs_nn : 0 ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      unfold gammaNumerator gammaDenominator; positivity
    have hsq_le : (squaredNorm (R_out ⟨0, hk⟩) : ℝ) ≤
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hr2_nn : 0 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 :=
        sq_nonneg _
      have hr2_pow : (((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) ^ k =
          (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2) ^ k * (|basis.det| : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow]
        congr 1
        rw [← Real.rpow_natCast (((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) k,
            ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
            ← Real.rpow_mul hdet_pos.le, ← Real.rpow_mul hdet_pos.le]
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        rw [show (k : ℝ)⁻¹ * (2 : Nat) * (k : Nat) = (2 : Nat) by field_simp [hk_ne]]
        exact Real.rpow_natCast _ 2
      rw [← hr2_pow] at hsq_pow
      exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hr2_nn hsq_pow
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hrhs_nn)
  · have hk1 : k = 1 := by omega
    subst hk1
    have hR := hk1_res rfl
    rw [hR]
    simp only [squaredNorm, Fin.sum_univ_one, Matrix.det_fin_one]
    have h00 : (⟨0, hk⟩ : Fin 1) = 0 := rfl
    rw [h00, show ((basis 0 0 ^ 2 : Int) : ℝ) = ((basis 0 0 : ℝ)) ^ 2 by push_cast; ring,
        Real.sqrt_sq_eq_abs, Nat.cast_one, inv_one, Real.rpow_one]
    have h1 : (1 : ℝ) ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
      unfold gammaNumerator gammaDenominator; norm_num
    nlinarith [abs_nonneg (basis 0 0 : ℝ)]

-- =====================================================================
-- 3. Main Certificate
-- =====================================================================

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by unfold image; decide,
    by unfold cycleBound MAX_CYCLES; decide,
    by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hkn : k ≤ 31 := by omega
  obtain ⟨hvalid, ⟨dlay, hinBase_eq, houtBase_eq, hsb_eq⟩⟩ := mkFPSlideDualLayout hk hkp (by omega : p ≤ 256)
  refine ⟨hvalid, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis ⟨hdet, hfit⟩
  let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  let B0 : Fin k → Fin k → Int := fun r u => basis u r
  have hdet_eq : (Matrix.of B0).det = basis.det := by
    have : Matrix.of B0 = basis.transpose := by ext i j; rfl
    rw [this, Matrix.det_transpose]
  have hdet0 : (Matrix.of B0).det ≠ 0 := by rw [hdet_eq]; exact hdet
  have hrows_rb : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 53 :=
    rowSqQ_le_pow hpn hkn basis hfit
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams256.M_sq_0 := fun r hr =>
    (hrows_rb r hr).trans (by change (2 : ℚ) ^ 53 ≤ (2 : ℚ) ^ 458; exact pow_le_pow_right₀ (by norm_num) (by decide))
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro r u hr hu
    rw [getS_eq_decodeSigned]
    have hin1 := inputLimbs_eq_one hpn
    have hword : ∀ j, j < inputLimbs p →
        rdW s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * j) =
          signedLimb (basis ⟨u, hu⟩ ⟨r, hr⟩) j := fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      unfold rdW s0 riscvDimensionInitial
      simp only [MachineState.getMem, MachineState.setReg, hinBase_eq]
      have haddr : DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * 0 < 2 ^ 64 := by
        unfold DIMENSION_INPUT_BASE; rw [hin1]; nlinarith
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
      have hlo : DIMENSION_INPUT_BASE ≤ DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * 0 := by omega
      have hhi : DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * 0 < riscvDimensionOutputBase p k := by
        unfold riscvDimensionOutputBase inputBytes
        have : k * u + r < k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        rw [hin1] at *; omega
      rw [if_pos ⟨hlo, hhi⟩]
      have hidx : (DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * 0 - DIMENSION_INPUT_BASE) / 8 =
          (k * u + r) * inputLimbs p + 1 := by omega
      rw [hidx]
      simp only [dimensionInputWord, hin1, mul_one, Nat.div_one, Nat.mod_one]
      have hdiv : (k * u + r) / k = u := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      have hmod : (k * u + r) % k = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hdiv, hmod, hu, hr, and_self, dite_true]
    have hdec_eq : decodeSigned (inputLimbs p) (fun j => rdW s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * j)) =
        decodeSigned (inputLimbs p) (signedLimb (basis ⟨u, hu⟩ ⟨r, hr⟩)) := by
      have h0 := hword 0 (by omega)
      rw [hinBase_eq] at h0 ⊢
      rw [hin1]
      simp only [decodeSigned, mul_one]
      rw [hin1] at h0
      simpa [mul_one] using congrArg BitVec.toInt h0
    rw [hdec_eq]
    have hmag : |basis ⟨u, hu⟩ ⟨r, hr⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
      rw [← Int.natCast_natAbs, hin1]
      have h1 : (basis ⟨u, hu⟩ ⟨r, hr⟩).natAbs < 2 ^ 63 :=
        (hfit ⟨u, hu⟩ ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) (by have := entryBits_le hpn; omega))
      exact_mod_cast h1
    exact decodeSigned_signedLimb (by rw [hin1]; decide) _ (abs_lt.mp hmag).1.le (abs_lt.mp hmag).2
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hlat_out, hk1_res, hlll_res⟩ :=
    run_fplll_core dlay fpParams256 B0 (maxSwaps := 83 * (53 * (k * (k - 1) / 2)))
      (by rw [inputLimbs_eq_one hpn]) hdet0 hrows0
      (fun hk2 => hadamard_lllPhi_bound B0 hdet0 hk2 hrows_rb)
      (s0 := s0) rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hhsv : HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) :=
    lll_hermiteShortVector hk hkn basis hdet hlat_out hk1_res hlll_res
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
    run_sd_out_and_halt dlay R_out (by rw [outputLimbs_eq_one hpn]) hout_fit hpc_out hregs_out hst_out hB_out
  have rMain := r_core.thenDo r_out
  have hcy_eq :
      cyFPLLLCore k (inputLimbs p) (83 * (53 * (k * (k - 1) / 2))) +
        (cySDOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cyFPLLLMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (83 * (53 * (k * (k - 1) / 2))) := by
    unfold cyFPLLLMain; exact (Nat.add_assoc _ _ _).symm
  rw [hcy_eq] at rMain
  have hcy := cyFPLLLMain_le_cycleBound hk hkp hpn
  have hhalt := rMain.halt_success (W := cycleBound) (by omega) hcy hfetch hx5 hx10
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
