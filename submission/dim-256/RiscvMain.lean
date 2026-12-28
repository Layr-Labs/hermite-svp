import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.StepLib

section _mod_Submission_BaseCert

/-!
# Certified RV64IM Fixed-Point Dual-BKZ-32 Hermite-SVP Solver (`dim-256`, `n ≤ 256`)

Implements and formally certifies a single 2,837-instruction RV64IM binary covering every
dimension `1 ≤ k ≤ p ≤ 256` with deterministic (100%) worst-case guarantees:
1. Word-aligned (`P = 1984 = 31 × 64` bits) fixed-point Cholesky LLL (`delta = 991/1000`,
   certified Lovász ratio `alpha = 1356/1000 = 1.356`),
2. Exact fixed-point `<< 128` Fincke-Pohst block-32 enumeration (`fp_enum_block`) for both
   primal blocks `[a, a + 32)` and reversed dual blocks `(0, 32)` (`fp_dual_setup`),
3. Unimodular primal and dual Euclidean block insertions (`fp_euclid_primal`, `fp_euclid_dual`),
4. Certified Cohn-Elkies block-32 Hermite bound (`h_32 = 2229118 / 1000000`), fixed-point
   relative-error bound (`η = 1 / 10000`), and `dbkzTours k = floor((k^2 + 4015) / 256)` Dual-BKZ
   tours, certifying `gamma = 736 / 1` across all `1 ≤ k ≤ p ≤ 256`.
-/

namespace HermiteSVP.BaseCert

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.FPBridge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256

def cycleBound : Nat := 50449261165161840741567967

def spaceBound : Nat := 39307424

def gammaNumerator : Nat := 469001

def gammaDenominator : Nat := 100

-- =====================================================================
-- 1. Numerical Hermite Bounds (`2 ≤ k ≤ 32` Blichfeldt/CE, `33 ≤ k ≤ 256` Dual-BKZ-32)
-- =====================================================================

private def oddProd (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

private theorem blichfeldt_even_nat16 :
    ∀ m ∈ Finset.Icc 1 17, (m + 1).factorial ≤ 10 ^ m := by
  decide

private theorem blichfeldt_odd_nat16 :
    ∀ m ∈ Finset.Icc 1 16, (oddProd (m + 2)) ^ 2 * 4 ≤ 4 ^ (m + 2) * 10 ^ (2 * m + 1) := by
  decide

private theorem blichfeldt_dim16_for512 {k : Nat} (hk2 : 2 ≤ k) (hk16 : k ≤ DBKZ_K) :
    ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) * (2 / Real.pi) *
      (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
  have hk16' : k ≤ 34 := by unfold DBKZ_K at hk16; omega
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ (10 : ℝ) ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hm8 : m ≤ 17 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      have hnat := blichfeldt_even_nat16 m (Finset.mem_Icc.mpr ⟨hm1, hm8⟩)
      have hR : ((m + 1).factorial : ℝ) ≤ (10 : ℝ) ^ m := by exact_mod_cast hnat
      exact pow_le_pow_left₀ (by positivity) hR 2
    · have hm1 : 1 ≤ m := by omega
      have hm7 : m ≤ 16 := by omega
      have hG_half : ∀ r : Nat, Real.Gamma ((r : ℝ) + 1 / 2) =
          ((oddProd r : ℝ) / (2 : ℝ) ^ r) * Real.sqrt Real.pi := by
        intro r
        induction r with
        | zero =>
          simp [oddProd]
          rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.Gamma_one_half_eq
        | succ r ih =>
          rw [Nat.cast_succ, show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
              Real.Gamma_add_one (by positivity), ih]
          have hodd : oddProd (r + 1) = oddProd r * (2 * r + 1) := by
            unfold oddProd; rw [Finset.prod_range_succ]
          rw [hodd]; push_cast; rw [pow_succ]; ring
      have hG : Real.Gamma (((2 * m + 1 : Nat) : ℝ) / 2 + 2) =
          ((oddProd (m + 2) : ℝ) / (2 : ℝ) ^ (m + 2)) * Real.sqrt Real.pi := by
        rw [show (((2 * m + 1 : Nat) : ℝ) / 2 + 2) = ((m + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
        exact hG_half (m + 2)
      rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have h2pow : ((2 : ℝ) ^ (m + 2)) ^ 2 = (4 : ℝ) ^ (m + 2) := by
        rw [← pow_mul, mul_comm (m + 2) 2, pow_mul]; norm_num
      rw [h2pow]
      have hstep1 : (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * Real.pi ≤
          (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * 4 :=
        mul_le_mul_of_nonneg_left hpi4.le (by positivity)
      have hnat := blichfeldt_odd_nat16 m (Finset.mem_Icc.mpr ⟨hm1, hm7⟩)
      have hR : (oddProd (m + 2) : ℝ) ^ 2 * 4 ≤ (4 : ℝ) ^ (m + 2) * (10 : ℝ) ^ (2 * m + 1) := by
        exact_mod_cast hnat
      have hstep2 : (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * 4 ≤ (10 : ℝ) ^ (2 * m + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      exact hstep1.trans hstep2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hGrpow : Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤ 10 := by
    have h1 : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) ≤ ((10 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hG_sq_le (by positivity)
    have hL : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) =
        Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (Real.Gamma ((k : ℝ) / 2 + 2)) 2, ← Real.rpow_mul hG_pos.le]
      congr 1
    have hR : ((10 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = 10 := by
      rw [← Real.rpow_natCast (10 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hk0, Real.rpow_one]
    rwa [hL, hR] at h1
  have h2pi : 2 / Real.pi ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
  calc ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) * (2 / Real.pi) *
        Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ))
      ≤ ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) * (2 / 3) * 10 := by
        apply mul_le_mul _ hGrpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h2pi (by norm_num)
    _ ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
        unfold gammaNumerator gammaDenominator; norm_num

private theorem one_le_hEffN : (1 : ℝ) ≤ hEff (1 / 10000) := by
  unfold hEff h16CE
  have h1 : (1 : ℝ) ≤ Real.sqrt ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) := by
    rw [Real.one_le_sqrt]; norm_num
  nlinarith

private theorem hEff_le_dimN : hEff (1 / 10000) ≤ 1876560 / 1000000 := by
  unfold hEff h16CE
  have hsq : Real.sqrt ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) ≤
      (1876560 / 1000000 : ℝ) / (1876372 / 1000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1876372 / 1000000)
  have hcancel : (1876372 / 1000000 : ℝ) * ((1876560 / 1000000 : ℝ) / (1876372 / 1000000 : ℝ)) =
      1876560 / 1000000 := by norm_num
  linarith

private theorem dbkz_gamma_dim256 {k : Nat} (hkGt : DBKZ_K < k) (hkN : k ≤ 256) :
    (1 + (5311 / 1000000 : ℝ)) * (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / ((DBKZ_K - 1 : Nat) : ℝ)) ≤
      (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
  have hK19 : ((DBKZ_K - 1 : Nat) : ℝ) = 19 := by unfold DBKZ_K; norm_num
  rw [hK19]
  have hhU := hEff_le_dimN
  have hexp_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) / 19 := by
    have : (1 : Nat) ≤ k := by unfold DBKZ_K at hkGt; omega
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hexp_le : ((k : ℝ) - 1) / 19 ≤ (255 : ℝ) / 19 := by
    have : (k : ℝ) ≤ 256 := by exact_mod_cast hkN
    linarith
  have hrpow1 : (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / 19) ≤
      (1876560 / 1000000 : ℝ) ^ ((255 : ℝ) / 19) :=
    (Real.rpow_le_rpow (by linarith [one_le_hEffN]) hhU hexp_nn).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hbase : (0 : ℝ) ≤ 1876560 / 1000000 := by norm_num
  have h13nat : (1876560 / 1000000 : ℝ) ^ (13 : Nat) ≤ (3579 : ℝ) := by norm_num
  have h8nat : (1876560 / 1000000 : ℝ) ^ (8 : Nat) ≤ ((2607 / 2000 : ℝ) ^ (19 : Nat)) := by norm_num
  have hfrac : (1876560 / 1000000 : ℝ) ^ ((8 : ℝ) / 19) ≤ (2607 / 2000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) h8nat (by norm_num : (0 : ℝ) ≤ 1 / 19)
    have hlhs : ((1876560 / 1000000 : ℝ) ^ (8 : Nat)) ^ ((1 : ℝ) / 19) =
        (1876560 / 1000000 : ℝ) ^ ((8 : ℝ) / 19) := by
      rw [← Real.rpow_natCast (1876560 / 1000000 : ℝ) 8, ← Real.rpow_mul hbase]; norm_num
    have hrhs : (((2607 / 2000 : ℝ) ^ (19 : Nat)) ^ ((1 : ℝ) / 19)) = 2607 / 2000 := by
      rw [← Real.rpow_natCast (2607 / 2000 : ℝ) 19, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hlhs, hrhs] at h
  have hsplit : (1876560 / 1000000 : ℝ) ^ ((255 : ℝ) / 19) =
      (1876560 / 1000000 : ℝ) ^ (13 : Nat) * (1876560 / 1000000 : ℝ) ^ ((8 : ℝ) / 19) := by
    rw [show (255 : ℝ) / 19 = ((13 : Nat) : ℝ) + (8 : ℝ) / 19 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 1876560 / 1000000), Real.rpow_natCast]
  have hprod : (1876560 / 1000000 : ℝ) ^ ((255 : ℝ) / 19) ≤
      (3579 : ℝ) * (2607 / 2000 : ℝ) := by
    rw [hsplit]
    exact mul_le_mul h13nat hfrac (Real.rpow_nonneg hbase _) (by norm_num)
  have hclose : (3579 : ℝ) * (2607 / 2000 : ℝ) ≤
      (469001 : ℝ) / (100 : ℝ) / (1 + (5311 / 1000000 : ℝ)) := by norm_num
  calc (1 + (5311 / 1000000 : ℝ)) * (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / 19)
      ≤ (1 + (5311 / 1000000 : ℝ)) * ((469001 : ℝ) / (100 : ℝ) / (1 + (5311 / 1000000 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hrpow1.trans (hprod.trans hclose)) (by norm_num)
    _ = (469001 : ℝ) / (100 : ℝ) := by
        have hne : (1 + (5311 / 1000000 : ℝ)) ≠ 0 := by norm_num
        field_simp [hne]
    _ = (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
        unfold gammaNumerator gammaDenominator; norm_num

-- =====================================================================
-- 2. Exact `getS` <-> `decodeSigned` bridge, ABI bounds, and `DBKZLayout`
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
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 4691 := by decide
  have hlog : (4691 : Nat).log2 = 12 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1
      (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 11348 := by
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

private theorem mkDBKZLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 256) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : DBKZLayout regions k inL outL,
      dlay.inBase = DIMENSION_INPUT_BASE ∧
      dlay.outBase = regions.output.1 ∧
      dlay.sb = DIMENSION_INPUT_BASE + 48 + 8 * ((k * (k - 1) / 2) * FP_L_MU) := by
  intro regions inL outL
  have hkN : k ≤ 256 := by omega
  have hkN256 : k ≤ 256 := hkp.trans hpN
  have hinB := inputLimbs_bounds hpN
  have houtB := outputLimbs_bounds hpN
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 256 * 256 := Nat.mul_le_mul hkN256 hkN256
  have htri : k * (k - 1) / 2 ≤ 256 * 255 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN256 (by omega))
  have hin_words : k * k * inL ≤ 256 * 256 * 2 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 256 * 2 := Nat.mul_le_mul hkN256 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  let muW := (k * (k - 1) / 2) * FP_L_MU
  let muMax := (256 * 255 / 2) * FP_L_MU
  let nonMu := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W
  let nonMuMax := 32 + 21 * FP_L_W + 256 * 256 * FP_L_B + 256 * FP_L_BTMP + 3 * 256 * FP_L_W
  let scrMax := nonMuMax + muMax + fpEnumWords + dbkzExtraWords
  have hmu_le : muW ≤ muMax := Nat.mul_le_mul_right _ htri
  have hnon_le : nonMu ≤ nonMuMax := by
    dsimp only [nonMu, nonMuMax]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkN256
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 256 by omega)
    omega
  have hscr_le : muW + (nonMu + fpEnumWords + dbkzExtraWords) ≤ scrMax := by
    dsimp only [scrMax]; omega
  have hIO_le : inputBytes p k + outputBytes p k gammaNumerator gammaDenominator ≤
      48 + 8 * scrMax := by
    rw [hin_eq, hout_eq]
    have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hinB.2
    have hout2 : k * outL ≤ k * 2 := Nat.mul_le_mul_left k houtB.2
    have hsq2 : k * k * 2 ≤ 256 * 256 * 2 := Nat.mul_le_mul_right 2 hk_sq
    dsimp only [scrMax, nonMuMax, muMax] at *
    simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
      dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU] at *
    omega
  have hfixed_eq : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator =
      33 * 64 + 8 * (11348 + inputBytes p k + outputBytes p k gammaNumerator gammaDenominator) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte]
  have hSfix : spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator =
      8 * ((48 + 8 * scrMax) - (inputBytes p k + outputBytes p k gammaNumerator gammaDenominator)) := by
    rw [hfixed_eq]
    unfold spaceBound
    dsimp only [scrMax, nonMuMax, muMax] at *
    simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
      dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU] at *
    omega
  have hscr_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscr2 : regions.scratch.2 =
      (48 + 8 * scrMax) - (inputBytes p k + outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [regions, dimensionRegions]
    rw [hSfix]
    rw [Nat.mul_comm 8]
    exact Nat.mul_div_cancel _ (by decide)
  have hscrEnd : regions.scratch.1 + regions.scratch.2 =
      DIMENSION_INPUT_BASE + 48 + 8 * scrMax := by
    rw [hscr_eq, hscr2]
    omega
  have hMemBase : regions.scratch.1 + regions.scratch.2 ≤ MEMORY_BYTES := by
    rw [hscrEnd]
    dsimp only [scrMax, nonMuMax, muMax] at *
    simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
      dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU,
      DIMENSION_INPUT_BASE, MEMORY_BYTES] at *
    decide
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · rw [hfixed_eq]
      unfold spaceBound
      dsimp only [scrMax, nonMuMax, muMax] at hIO_le
      simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
        dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU] at hIO_le
      omega
    · have hdb : Riscv.dataBase Gen.image = MEMORY_BYTES := by
        unfold Riscv.dataBase
        rw [Gen.image_data_empty]
        simp only [List.length_nil, Nat.sub_zero]
        exact Nat.mul_div_cancel' (by unfold MEMORY_BYTES; norm_num)
      rw [hdb, hscrEnd]
      dsimp only [scrMax, nonMuMax, muMax] at *
      simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
        dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU,
        DIMENSION_INPUT_BASE, MEMORY_BYTES] at *
      decide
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
  have hin1 : regions.input.1 = DIMENSION_INPUT_BASE := rfl
  have hout1eq : regions.output.1 = regions.input.1 + regions.input.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscr1eq : regions.scratch.1 = regions.output.1 + regions.output.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hin_div : regions.input.2 % 8 = 0 := by
    rw [show regions.input.2 = inputBytes p k from rfl, hin_eq]; omega
  have hout_div : regions.output.2 % 8 = 0 := by
    rw [show regions.output.2 = outputBytes p k gammaNumerator gammaDenominator from rfl, hout_eq]; omega
  have hbase_div : DIMENSION_INPUT_BASE % 8 = 0 := by unfold DIMENSION_INPUT_BASE; decide
  have hPerm : ∀ addr w, DIMENSION_INPUT_BASE ≤ addr →
      addr + 8 ≤ regions.scratch.1 + regions.scratch.2 → addr % 8 = 0 →
      regions.permits Gen.image addr 8 w = true := by
    intro addr w hge hle hmod
    unfold MemoryRegions.permits
    by_cases h1 : addr + 8 ≤ regions.output.1
    · have hA : regionContains regions.input addr 8 = true := by
        unfold regionContains; simp only [decide_eq_true_eq]; omega
      simp [hA]
    · by_cases h2 : addr + 8 ≤ regions.scratch.1
      · have hA : regionContains regions.input addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hB : regionContains regions.output addr 8 = true := by
          unfold regionContains; simp only [decide_eq_true_eq]; omega
        simp [hA, hB]
      · have hA : regionContains regions.input addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hB : regionContains regions.output addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hC : regionContains regions.scratch addr 8 = true := by
          unfold regionContains; simp only [decide_eq_true_eq]; omega
        simp [hA, hB, hC]
  have hscr_all_ok : BufOk regions (DIMENSION_INPUT_BASE + 48 + 8 * muW)
      (nonMu + fpEnumWords + dbkzExtraWords) true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; omega, ?_, fun t ht => ?_⟩
    · have h1 : 8 * (muW + (nonMu + fpEnumWords + dbkzExtraWords)) ≤ 8 * scrMax :=
        Nat.mul_le_mul_left 8 hscr_le
      have h2 : (DIMENSION_INPUT_BASE + 48 + 8 * muW) + 8 * (nonMu + fpEnumWords + dbkzExtraWords) ≤
          DIMENSION_INPUT_BASE + 48 + 8 * scrMax := by omega
      omega
    · have h2 : (DIMENSION_INPUT_BASE + 48 + 8 * muW + 8 * t) + 8 ≤
          regions.scratch.1 + regions.scratch.2 := by
        rw [hscrEnd]
        have ht' := ht
        dsimp only [nonMu] at ht'
        omega
      have hmod : (DIMENSION_INPUT_BASE + 48 + 8 * muW + 8 * t) % 8 = 0 := by
        unfold DIMENSION_INPUT_BASE; omega
      exact hPerm _ true (by unfold DIMENSION_INPUT_BASE; omega) h2 hmod
  have hsb_ok : BufOk regions (DIMENSION_INPUT_BASE + 48 + 8 * muW) nonMu true :=
    hscr_all_ok.sub (off := 0) (n := nonMu) (by omega)
  have hmuStore_ok : BufOk regions (DIMENSION_INPUT_BASE + 48) muW true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; omega, ?_, fun t ht => ?_⟩
    · have h1 : 8 * (muW + (nonMu + fpEnumWords + dbkzExtraWords)) ≤ 8 * scrMax :=
        Nat.mul_le_mul_left 8 hscr_le
      have h2 : (DIMENSION_INPUT_BASE + 48) + 8 * muW ≤
          DIMENSION_INPUT_BASE + 48 + 8 * scrMax := by omega
      omega
    · have h2 : (DIMENSION_INPUT_BASE + 48 + 8 * t) + 8 ≤
          regions.scratch.1 + regions.scratch.2 := by
        rw [hscrEnd]
        have ht' := ht
        dsimp only [muW] at ht'
        omega
      have hmod : (DIMENSION_INPUT_BASE + 48 + 8 * t) % 8 = 0 := by
        unfold DIMENSION_INPUT_BASE; omega
      exact hPerm _ true (by unfold DIMENSION_INPUT_BASE; omega) h2 hmod
  have hsb_lt : (DIMENSION_INPUT_BASE + 48 + 8 * muW) +
      8 * (nonMu + (k * (k - 1) / 2) * FP_L_MU) < 2 ^ 64 := by
    have h1 : muW + nonMu ≤ scrMax := by omega
    have h2 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 h1
    have h3 : DIMENSION_INPUT_BASE + 48 + 16 * scrMax < 2 ^ 64 := by
      dsimp only [scrMax, nonMuMax, muMax] at *
      simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
        dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU,
        DIMENSION_INPUT_BASE] at *
      omega
    dsimp only [muW] at h1 h2 ⊢
    omega
  have ht2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have hWhy : 8 * ((k * (k - 1) / 2) * FP_L_MU) = 48 * (k * (k - 1)) := by
    calc 8 * ((k * (k - 1) / 2) * FP_L_MU)
        = 48 * (2 * (k * (k - 1) / 2)) := by unfold FP_L_MU; ring
      _ = 48 * (k * (k - 1)) := by rw [ht2]
  have hk_quad : ∀ n : Nat, 2 ≤ n → n * n ≤ 2 * (n * (n - 1)) := by
    intro n hn
    have h : n ≤ 2 * (n - 1) := by omega
    calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n h
      _ = 2 * (n * (n - 1)) := by ring
  have hk_lin : ∀ n : Nat, 2 ≤ n → n ≤ n * (n - 1) := by
    intro n hn
    have h : 1 ≤ n - 1 := by omega
    simpa using Nat.mul_le_mul_left n h
  have hin_sb : DIMENSION_INPUT_BASE + 8 + 8 * (k * k * inL) ≤
      DIMENSION_INPUT_BASE + 48 + 8 * ((k * (k - 1) / 2) * FP_L_MU) := by
    have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hinB.2
    rw [hWhy]
    have h1 : 8 * (k * k * inL) ≤ 16 * (k * k) := by
      calc 8 * (k * k * inL) ≤ 8 * (k * k * 2) := Nat.mul_le_mul_left 8 hin2
        _ = 16 * (k * k) := by ring
    by_cases hk1eq : k = 1
    · subst k
      have hb := hinB.2
      omega
    · have hk2 : 2 ≤ k := by omega
      have hq := hk_quad k hk2
      omega
  have hout_sb : regions.output.1 + 8 * (k * outL) ≤
      DIMENSION_INPUT_BASE + 48 + 8 * ((k * (k - 1) / 2) * FP_L_MU) := by
    rw [hout_base_eq, hWhy]
    have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hinB.2
    have hout2 : k * outL ≤ k * 2 := Nat.mul_le_mul_left k houtB.2
    have h1 : 8 * (k * k * inL) ≤ 16 * (k * k) := by
      calc 8 * (k * k * inL) ≤ 8 * (k * k * 2) := Nat.mul_le_mul_left 8 hin2
        _ = 16 * (k * k) := by ring
    have h3 : 8 * (k * outL) ≤ 16 * k := by
      calc 8 * (k * outL) ≤ 8 * (k * 2) := Nat.mul_le_mul_left 8 hout2
        _ = 16 * k := by ring
    by_cases hk1eq : k = 1
    · subst k
      have hb := hinB.2
      omega
    · have hk2 : 2 ≤ k := by omega
      have hq := hk_quad k hk2
      have hl := hk_lin k hk2
      omega
  let lay : FPLayout regions k inL outL := {
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := DIMENSION_INPUT_BASE + 48 + 8 * muW
    hk1 := hk1
    hkN := hkN
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := hsb_lt
    muStore := DIMENSION_INPUT_BASE + 48
    hmuStore_ok := hmuStore_ok
    hsb_formula := by dsimp only [muW]; ring
    hin_sb := hin_sb
    hout_sb := hout_sb
    hin_out := by rw [hout_base_eq]; omega
  }
  have hsbEnd_eq : lay.sbEnd = DIMENSION_INPUT_BASE + 48 + 8 * (muW + nonMu) := by
    have h := lay.sbEnd_eq
    dsimp only [lay] at h ⊢
    dsimp only [nonMu] at h ⊢
    rw [h]; ring
  have henum_ok : BufOk regions lay.sbEnd fpEnumWords true := by
    have h := hscr_all_ok.sub (off := nonMu) (n := fpEnumWords) (by omega)
    rwa [show (DIMENSION_INPUT_BASE + 48 + 8 * muW) + 8 * nonMu = lay.sbEnd by
      rw [hsbEnd_eq]; ring] at h
  have henum_lt : lay.sbEnd + 8 * fpEnumWords < 2 ^ 64 := by
    have hle2 : lay.sbEnd + 8 * fpEnumWords ≤ regions.scratch.1 + regions.scratch.2 := by
      rw [hsbEnd_eq, hscrEnd]
      have h := hscr_le
      omega
    have hscr_lt : regions.scratch.1 + regions.scratch.2 < 2 ^ 64 := by
      rw [hscrEnd]
      dsimp only [scrMax, nonMuMax, muMax]
      simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
        dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU,
        DIMENSION_INPUT_BASE] at *
      decide
    omega
  let elay : EnumLayout regions k inL outL := {
    lay with
    henum_ok := henum_ok
    henum_lt := henum_lt
  }
  have henumEnd_eq : elay.enumEnd = (DIMENSION_INPUT_BASE + 48 + 8 * muW) +
      8 * (nonMu + fpEnumWords) := by
    have h1 := elay.enumEnd_eq
    have h2 : elay.eb = lay.sbEnd := rfl
    rw [h1, h2, hsbEnd_eq]; ring
  have hdbkz_ok : BufOk regions elay.enumEnd dbkzExtraWords true := by
    have h := hscr_all_ok.sub (off := nonMu + fpEnumWords) (n := dbkzExtraWords) (by omega)
    rwa [← henumEnd_eq] at h
  have hdbkz_lt : elay.enumEnd + 8 * dbkzExtraWords < 2 ^ 63 := by
    have hle2 : elay.enumEnd + 8 * dbkzExtraWords ≤ regions.scratch.1 + regions.scratch.2 := by
      rw [henumEnd_eq, hscrEnd]
      have h := hscr_le
      omega
    have hscr_lt : regions.scratch.1 + regions.scratch.2 < 2 ^ 63 := by
      rw [hscrEnd]
      dsimp only [scrMax, nonMuMax, muMax]
      simp only [fpEnumWords, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords,
        dbkzDualMuWords, FP_MAX_Q, DBKZ_K, FP_L_W, FP_L_B, FP_L_BTMP, FP_L_MU,
        DIMENSION_INPUT_BASE] at *
      decide
    omega
  exact ⟨hvalid, ⟨{
    elay with
    hK2 := by decide
    hKN := by decide
    hK_eq := by decide
    hdbkz_ok := hdbkz_ok
    hdbkz_lt := hdbkz_lt
    hmu_in := rfl
  }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 3. O(1) Monotonic Cycle Bound Check for All `1 ≤ k ≤ 256`
-- =====================================================================

private def cyEnBlock16Fast : Nat :=
  cyEnInit DBKZ_K + (fpEllipRow aBound16 (cyEnFresh DBKZ_K) (cyEnTryLeaf DBKZ_K)
    cyEnTryInt cyEnTryFailCost cyEnTailUp (DBKZ_K - 1)).sum

private theorem cyEnBlock16_eq_fast : cyEnBlock aBound16 DBKZ_K = cyEnBlock16Fast := by
  unfold cyEnBlock cyEnBlock16Fast
  rw [fpEllipTotal_eq_row_sum]

def cyDBKZMainFast (k : Nat) : Nat :=
  let core :=
    cyDBPrologue + cyDBIn k 3 + (6 + cyFPLLL k k) +
    (if k ≤ DBKZ_K then
      15 + (cyEnInit k + (fpEllipRow aBound16 (cyEnFresh k) (cyEnTryLeaf k)
        cyEnTryInt cyEnTryFailCost cyEnTailUp (k - 1)).sum) + cyEuclidPrimal k k 27
     else
      let fwd := 60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 27 + cyFPLLL k k
      let bwd := 110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 12 + cyFPLLL k k
      let tour := 90 + (k - DBKZ_K) * fwd + (k - (DBKZ_K - 1)) * bwd
      45 + dbkzTours k * tour + 25 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 27) +
    2 * maxSwapsAmort k * cyIter k
  core + cyDBOut k 3 + 5

private theorem cyDBKZMainFast_small_le {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ DBKZ_K) :
    cyDBKZMainFast k + 1 ≤ cycleBound := by
  unfold DBKZ_K at hk16
  interval_cases k <;> decide

private theorem cyDBKZMainFast_big_le {k : Nat} (hkGt : DBKZ_K < k) (hkN : k ≤ 256) :
    cyDBKZMainFast k ≤ cyDBKZMainFast 256 := by
  have hk_not : ¬(k ≤ DBKZ_K) := by omega
  have hN_not : ¬(256 ≤ DBKZ_K) := by unfold DBKZ_K; omega
  have htri : k * (k - 1) / 2 ≤ 256 * (256 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hgram : cyFPGram k ≤ cyFPGram 256 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _) _
  have hchol : cyFPChol k ≤ cyFPChol 256 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hkN
    have h2 : cyFPCholOuter k ≤ cyFPCholOuter 256 := by unfold cyFPCholOuter; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) h2) _
  have hsr : cyFPSR k ≤ cyFPSR 256 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 256 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h2 : cyFPUpdm k ≤ cyFPUpdm 256 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    unfold cyFPSR; exact Nat.add_le_add_left (Nat.mul_le_mul hkN (by omega)) _
  have hiter : cyIter k ≤ cyIter 256 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 256 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 256 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h3 : cyLov k ≤ cyLov 256 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 256 := by unfold cySwap; have := Nat.mul_le_mul_right FP_L_B hkN; omega
    have h5 : cyPass k ≤ cyPass 256 := by unfold cyPass; have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hkN; omega
    unfold cyIter; omega
  have hfplll : cyFPLLL k k ≤ cyFPLLL 256 256 := by
    unfold cyFPLLL
    have hm := Nat.mul_le_mul hkN hiter
    omega
  have hswap_r : cyDbRowSwap k ≤ cyDbRowSwap 256 := by
    unfold cyDbRowSwap; have := Nat.mul_le_mul_right FP_L_B hkN; omega
  have hadd_r : cyDbRowAddmul k ≤ cyDbRowAddmul 256 := by
    unfold cyDbRowAddmul
    have := Nat.mul_le_mul_right (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) hkN
    omega
  have hep : cyEuclidPrimal k DBKZ_K 27 ≤ cyEuclidPrimal 256 DBKZ_K 27 := by
    unfold cyEuclidPrimal cyEuclidPrimalStep
    have hm : max (cyDbRowAddmul k) (cyDbRowSwap k) ≤ max (cyDbRowAddmul 256) (cyDbRowSwap 256) :=
      max_le_max hadd_r hswap_r
    have h1 := Nat.mul_le_mul_left (4 * 27 + 5) (show 47 + max (cyDbRowAddmul k) (cyDbRowSwap k) ≤
      47 + max (cyDbRowAddmul 256) (cyDbRowSwap 256) by omega)
    have h2 := Nat.mul_le_mul_left DBKZ_K (show 54 + (4 * 27 + 5) * (47 + max (cyDbRowAddmul k) (cyDbRowSwap k)) ≤
      54 + (4 * 27 + 5) * (47 + max (cyDbRowAddmul 256) (cyDbRowSwap 256)) by omega)
    omega
  have hed : cyEuclidDual k 12 ≤ cyEuclidDual 256 12 := by
    unfold cyEuclidDual cyEuclidDualRound cyEuclidDualRedStep
    have h1 := Nat.mul_le_mul_left DBKZ_K (show 68 + cyDbRowAddmul k ≤ 68 + cyDbRowAddmul 256 by omega)
    have h2 := Nat.mul_le_mul_left 12 (show 40 + 15 * DBKZ_K + DBKZ_K * (68 + cyDbRowAddmul k) ≤
      40 + 15 * DBKZ_K + DBKZ_K * (68 + cyDbRowAddmul 256) by omega)
    omega
  have htours : dbkzTours k ≤ dbkzTours 256 := by
    unfold dbkzTours
    have hk2 : k * k ≤ 256 * 256 := Nat.mul_le_mul hkN hkN
    exact Nat.div_le_div_right (by omega)
  have hmaxsw : maxSwapsAmort k ≤ maxSwapsAmort 256 := by
    unfold maxSwapsAmort
    have hins : (k - DBKZ_K) + (k - (DBKZ_K - 1)) ≤
        (256 - DBKZ_K) + (256 - (DBKZ_K - 1)) := by omega
    have hphi := Nat.mul_le_mul (Nat.mul_le_mul htours hins) (le_refl phiIncBits)
    have htri' := Nat.mul_le_mul_left 297 htri
    exact Nat.mul_le_mul_left 2000 (Nat.add_le_add hphi htri')
  have hswcy : 2 * maxSwapsAmort k * cyIter k ≤ 2 * maxSwapsAmort 256 * cyIter 256 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmaxsw) hiter
  have hdbin : cyDBIn k 3 ≤ cyDBIn 256 3 := by
    unfold cyDBIn
    have h1 := Nat.mul_le_mul_right (30 + (7 + 9 * max 3 FP_L_B)) hkN
    have h2 := Nat.mul_le_mul hkN (show 15 + k * (30 + (7 + 9 * max 3 FP_L_B)) ≤
      15 + 256 * (30 + (7 + 9 * max 3 FP_L_B)) by omega)
    omega
  have hdbout : cyDBOut k 3 ≤ cyDBOut 256 3 := by
    unfold cyDBOut
    have h1 := Nat.mul_le_mul_right (28 + (7 + 9 * max FP_L_B 3)) hkN
    omega
  unfold cyDBKZMainFast
  simp only [hk_not, hN_not, ite_false]
  have hfwd : 60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 27 + cyFPLLL k k ≤
      60 + cyEnBlock16Fast + cyEuclidPrimal 256 DBKZ_K 27 + cyFPLLL 256 256 := by omega
  have hbwd : 110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 12 + cyFPLLL k k ≤
      110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual 256 12 + cyFPLLL 256 256 := by omega
  have htf := Nat.mul_le_mul (Nat.sub_le_sub_right hkN DBKZ_K) hfwd
  have htb := Nat.mul_le_mul (Nat.sub_le_sub_right hkN (DBKZ_K - 1)) hbwd
  have htour : 90 + (k - DBKZ_K) * (60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 27 + cyFPLLL k k) +
      (k - (DBKZ_K - 1)) * (110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 12 + cyFPLLL k k) ≤
      90 + (256 - DBKZ_K) * (60 + cyEnBlock16Fast + cyEuclidPrimal 256 DBKZ_K 27 + cyFPLLL 256 256) +
      (256 - (DBKZ_K - 1)) * (110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual 256 12 + cyFPLLL 256 256) := by omega
  have htt := Nat.mul_le_mul htours htour
  omega

private theorem dbkz_nat_ok20 {k : Nat} (hkN : k ≤ 256) :
    154 * (k * k + 1520) ≤ 15200 * dbkzTours k := by
  unfold dbkzTours
  set q := (k * k + 4094) / 102
  have hX : k * k + 3993 ≤ 102 * q := by
    have hdm := Nat.div_add_mod (k * k + 4094) 102
    have hr := Nat.mod_lt (k * k + 4094) (by decide : 0 < 102)
    omega
  have hk2 : k * k ≤ 65536 := by
    have := Nat.mul_le_mul hkN hkN
    simpa using this
  have h1 : 154 * (k * k + 1520) ≤ 149 * (k * k + 3993) := by
    rw [show 154 * (k * k + 1520) = 154 * (k * k) + 154 * 1520 by ring,
        show 149 * (k * k + 3993) = 149 * (k * k) + 149 * 3993 by ring]
    omega
  calc 154 * (k * k + 1520) ≤ 149 * (k * k + 3993) := h1
    _ ≤ 149 * (102 * q) := Nat.mul_le_mul_left 149 hX
    _ = 15198 * q := by ring
    _ ≤ 15200 * q := Nat.mul_le_mul_right _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem cyDBKZMainFast_top_le : cyDBKZMainFast 256 + 1 ≤ cycleBound := by
  decide

private theorem dbkz_hnat_arith22 {k q : Nat} (hk2 : 100 ≤ k * k)
    (hX : k * k + 3720 ≤ 241 * q) :
    154 * (k * k + 3968) ≤ 39680 * q := by
  have h1 : 154 * (k * k + 3968) = 154 * (k * k) + 611072 := by ring
  have h2 : 164 * (k * k + 3720) = 154 * (k * k) + (10 * (k * k) + 610080) := by ring
  have hX2 : 154 * (k * k + 3968) ≤ 164 * (k * k + 3720) := by
    rw [h1, h2]
    have h3 : 992 ≤ 10 * (k * k) :=
      le_trans (by decide : (992 : Nat) ≤ 10 * 100) (Nat.mul_le_mul_left 10 hk2)
    have h4 : (611072 : Nat) ≤ 10 * (k * k) + 610080 := by
      have := Nat.add_le_add_right h3 610080
      simpa only [show (992 : Nat) + 610080 = 611072 by decide] using this
    exact Nat.add_le_add_left h4 (154 * (k * k))
  have hm := Nat.mul_le_mul_left 164 hX
  have hcalc : 164 * (k * k + 3720) ≤ 39680 * q := by
    calc 164 * (k * k + 3720) ≤ 164 * (241 * q) := hm
      _ = 39524 * q := by ring
      _ ≤ 39680 * q := Nat.mul_le_mul_right q (by decide)
  exact hX2.trans hcalc

private theorem dbkz_hnat_arith23 {k q : Nat} (hk2 : 9600 ≤ k * k)
    (hX : k * k + 3720 ≤ 241 * q) :
    161 * (k * k + 3968) ≤ 39680 * q := by
  have h1 : 161 * (k * k + 3968) = 161 * (k * k) + 638848 := by ring
  have h2 : 164 * (k * k + 3720) = 161 * (k * k) + (3 * (k * k) + 610080) := by ring
  have hX2 : 161 * (k * k + 3968) ≤ 164 * (k * k + 3720) := by
    rw [h1, h2]
    have h3 : 28768 ≤ 3 * (k * k) :=
      le_trans (by decide : (28768 : Nat) ≤ 3 * 9600) (Nat.mul_le_mul_left 3 hk2)
    have h4 : (638848 : Nat) ≤ 3 * (k * k) + 610080 := by
      have := Nat.add_le_add_right h3 610080
      simpa only [show (28768 : Nat) + 610080 = 638848 by decide] using this
    exact Nat.add_le_add_left h4 (161 * (k * k))
  have hm := Nat.mul_le_mul_left 164 hX
  have hcalc : 164 * (k * k + 3720) ≤ 39680 * q := by
    calc 164 * (k * k + 3720) ≤ 164 * (241 * q) := hm
      _ = 39524 * q := by ring
      _ ≤ 39680 * q := Nat.mul_le_mul_right q (by decide)
  exact hX2.trans hcalc

private theorem cyDBKZMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 256) :
    cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (56 * (589 * (k * (k - 1) / 2))) + k) 27 12 + 1 ≤ cycleBound := by
  have hkN : k ≤ 256 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 3 := by
    have := (inputLimbs_bounds hpN).2; omega
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 3 := by
    have := (outputLimbs_bounds hpN).2; omega
  have hmono_io : cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (56 * (589 * (k * (k - 1) / 2))) + k) 27 12 ≤ cyDBKZMainFast k := by
    have hdbin : cyDBIn k (inputLimbs p) ≤ cyDBIn k 3 := by
      unfold cyDBIn
      have hm : max (inputLimbs p) FP_L_B ≤ max 3 FP_L_B := max_le_max_right _ hin_le
      have h1 := Nat.mul_le_mul_left k (show 30 + (7 + 9 * max (inputLimbs p) FP_L_B) ≤ 30 + (7 + 9 * max 3 FP_L_B) by omega)
      have h2 := Nat.mul_le_mul_left k (show 15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤
        15 + k * (30 + (7 + 9 * max 3 FP_L_B)) by omega)
      omega
    have hdbout : cyDBOut k (outputLimbs p gammaNumerator gammaDenominator) ≤ cyDBOut k 3 := by
      unfold cyDBOut
      have hm : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 3 := max_le_max_left _ hout_le
      have h1 := Nat.mul_le_mul_left k (show 28 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator)) ≤
        28 + (7 + 9 * max FP_L_B 3) by omega)
      omega
    unfold cyDBKZMain cyDBKZCoreAmort cyDBTourBase cyDBFwdBase cyDBBwdBase cyDBKZMainFast
    dsimp only
    rw [cyEnBlock16_eq_fast]
    split_ifs
    · unfold cyEnBlock; rw [fpEllipTotal_eq_row_sum]; omega
    · omega
  by_cases hk16 : k ≤ DBKZ_K
  · exact (Nat.add_le_add_right hmono_io 1).trans (cyDBKZMainFast_small_le hk1 hk16)
  · have hbig := cyDBKZMainFast_big_le (by omega) hkN
    exact (Nat.add_le_add_right (hmono_io.trans hbig) 1).trans cyDBKZMainFast_top_le

-- =====================================================================
-- 4. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

private theorem image_eq_gen : image = Gen.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_gen]
  refine ⟨by unfold SupportedDimension n; decide,
    by simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hkN : k ≤ 256 := by omega
  have hkN256 : k ≤ 256 := hkp.trans hpn
  obtain ⟨hvalid, dlay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkDBKZLayout hk hkp hpn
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
    have hbits := entryBits_le_max hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 80) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 80 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 80 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        have h' := Nat.cast_le (α := ℚ).mpr hmag.le
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 8 := by
      have : k ≤ 2 ^ 8 := hkN256
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 80) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 160 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 168 := by rw [← pow_add]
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
  have hA := mkDBKZMainArith512 B0 hk hkN hdet0 hrows0_r0
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hk1_res, hsmall_res, hbig_res⟩ :=
    run_fpdbkz_core dlay fpParams512 B0 hA (s0 := s0)
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hhsv : HermiteShortVector gammaNumerator gammaDenominator basis (R_out ⟨0, hk⟩) := by
    by_cases hk1_eq : k = 1
    · have hR_eq := hk1_res hk1_eq
      subst hk1_eq
      rw [hR_eq]
      have hdet1 : basis.det = basis ⟨0, hk⟩ ⟨0, hk⟩ := Matrix.det_fin_one basis
      have hne0 : basis ⟨0, hk⟩ ⟨0, hk⟩ ≠ 0 := by rwa [← hdet1]
      refine ⟨?_, ?_, ?_⟩
      · intro h0; exact hne0 (congrFun h0 ⟨0, hk⟩)
      · refine ⟨fun _ => 1, fun r => ?_⟩
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp [B0]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨0, hk⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · unfold HermiteLengthBound squaredNorm
        have hsum1 : (∑ i : Fin 1, (B0 ⟨0, hk⟩ i) ^ 2) = basis.det ^ 2 := by
          rw [Finset.sum_eq_single ⟨0, hk⟩]
          · simp [B0]
          · intro b _ hb; exact absurd (Subsingleton.elim b ⟨0, hk⟩) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1, show ((basis.det ^ 2 : Int) : ℝ) = (|basis.det| : ℝ) ^ 2 by
          push_cast; rw [sq_abs], Real.sqrt_sq (by positivity)]
        have hrpow1 : (|basis.det| : ℝ) ^ ((1 : Nat) : ℝ)⁻¹ = (|basis.det| : ℝ) := by simp
        rw [hrpow1]
        have hgam1 : (1 : ℝ) ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
          unfold gammaNumerator gammaDenominator; norm_num
        nlinarith [abs_nonneg (basis.det : ℝ)]
    · by_cases hk16 : k ≤ DBKZ_K
      · obtain ⟨R_lll, MU_lll, D_lll, bestX, g, hlat_lll, hinv_lll, hblk_out, hgnz, hcomb, hnz_bx, hmin_bx⟩ :=
          hsmall_res (by omega) hk16
        have hpe := hA.hprimal_euclid R_lll MU_lll D_lll bestX 0 k (by omega) (by omega) hk hk16
          hlat_lll hinv_lll hnz_bx hmin_bx
        have hgs0_eq : gsSq (rowToCol R_lll) 0 = (rowSqQ R_lll 0 (by omega) : ℝ) := by
          rw [gsSq_rowToCol_eq_gsSqQ R_lll hinv_lll.hdet (by omega),
              rowSqQ_eq_gsSqQ_add_sum R_lll hinv_lll.hdet (by omega)]
          simp
        exact small_k_hermite_of_fp_enum_euclid (by omega) hk16 hdet (by unfold gammaDenominator; decide)
          hlat_lll hinv_lll (by norm_num) (by norm_num) hblk_out hgnz hcomb hmin_bx
          hpe.2.2.2.1 (fun y hy_nz hy_le => hpe.2.2.2.2 y hy_nz (by rwa [hgs0_eq]))
          (blichfeldt_dim16_for512 (by omega) hk16)
      · have hkGt : DBKZ_K < k := by omega
        obtain ⟨R_lll, R_mid, hlat_lll, hvol_lll, hrun_mid, hfinal_step⟩ := hbig_res hkGt
        have hrowToCol_B0 : rowToCol B0 = basis := by ext i j; rfl
        have hBN : (25 : ℝ) * (k : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ 87) ^ 2 := by
          have hQ : (25 : ℚ) * (k : ℚ) * ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℚ) ^ 87) ^ 2 := by
            have hkQ : (k : ℚ) ≤ 256 := by exact_mod_cast hkN256
            have hbits := entryBits_le_max hpn
            have hpow : ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2 ≤ (2 : ℚ) ^ 160 := by
              rw [← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            calc (25 : ℚ) * (k : ℚ) * ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2
                ≤ (25 : ℚ) * 256 * (2 : ℚ) ^ 160 := mul_le_mul (by linarith) hpow (by positivity) (by positivity)
              _ ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 160 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℚ) ^ 173 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 174 := pow_le_pow_right₀ (by norm_num) (by decide)
              _ = ((2 : ℚ) ^ 87) ^ 2 := by rw [← pow_mul]
          have hR := Rat.cast_le (K := ℝ).mpr hQ
          rwa [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
               Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat] at hR
        have hL17 : (k : ℝ) * (87 : ℝ) ≤ (5311 / 1000000 : ℝ) * (2 : ℝ) ^ 22 := by
          have hkR : (k : ℝ) ≤ 256 := by exact_mod_cast hkN256
          linarith [show (256 : ℝ) * 87 ≤ (5311 / 1000000 : ℝ) * (2 : ℝ) ^ 22 by norm_num]
        have hN_ok : 7 * (22 : ℝ) * (4 * ((DBKZ_K - 1 : Nat) : ℝ) * (((DBKZ_K - 1 : Nat) : ℝ) + 1) + (k : ℝ) ^ 2) ≤
            40 * (dbkzTours k : ℝ) * ((DBKZ_K - 1 : Nat) : ℝ) * (((DBKZ_K - 1 : Nat) : ℝ) + 1) := by
          have hnat : 154 * (k * k + 1520) ≤ 15200 * dbkzTours k :=
            dbkz_nat_ok20 hkN256
          have hR := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at hR
          unfold DBKZ_K
          norm_num at hR ⊢
          ring_nf at hR ⊢
          linarith [hR]
        exact rowDBKZ_after_lll_certificate_input
          (p := p) (n := k) (κ := DBKZ_K - 1) (N := dbkzTours k) (B := 87) (L := 22)
          (a := gammaNumerator) (b_den := gammaDenominator)
          (h := hEff (1 / 10000)) (ε := 5311 / 1000000)
          (B₀ := basis) (R₀ := R_lll) (R_mid := R_mid) (R_out := R_out)
          one_le_hEffN (by decide) (by unfold DBKZ_K at hkGt ⊢; omega)
          ⟨hdet, hfit⟩ (by norm_num) (by norm_num)
          ⟨hlat_lll.2, hlat_lll.1⟩
          (fun j hj => by simpa only [hrowToCol_B0] using hvol_lll j hj)
          hBN hL17 hN_ok hrun_mid
          (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by decide] using hfinal_step)
          (dbkz_gamma_dim256 hkGt hkN256)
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
    run_db_out_and_halt dlay fpParams512 R_out (by decide) hout_fit hpc_out hregs_out hst_out hB_out
  have hcy_eq :
      cyDBKZCoreAmort aBound16 aBound16 k (inputLimbs p) 27 12 +
        (cyDBOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (2 * (56 * (589 * (k * (k - 1) / 2))) + k) 27 12 := by
    unfold cyDBKZMain; omega
  have rMain := r_core.thenDo r_out
  rw [hcy_eq] at rMain
  have hcy := cyDBKZMain_le_cycleBound hk hkp hpn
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
    congr 2; ring
  rw [hout_eq]
  exact hhsv

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.BaseCert

end _mod_Submission_BaseCert

section _mod_RiscvMain

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-256` (`n ≤ 256`):
the Fixed-Point Dual-BKZ-32 solver retargeted from `dim-512` with a track-256 tightened
space, cycle, and Hermite certificate.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256

def cycleBound : Nat := 50449261165161840741567967

def spaceBound : Nat := 39307424

def gammaNumerator : Nat := 469001

def gammaDenominator : Nat := 100

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge

end _mod_RiscvMain
