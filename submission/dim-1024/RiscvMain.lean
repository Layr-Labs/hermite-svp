import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.StepLib

/-!
# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies a single 2,837-instruction RV64IM binary covering every
dimension `1 ≤ k ≤ p ≤ 1024` with deterministic (100%) worst-case guarantees:
1. Word-aligned (`P = 4096 = 64 × 64` bits) fixed-point Cholesky LLL (`delta = 998/1000`,
   certified Lovász ratio `alpha = 1341/1000 = 1.341`),
2. Exact fixed-point `<< 128` Fincke-Pohst block-16 enumeration (`fp_enum_block`) for both
   primal blocks `[a, a + 16)` and reversed dual blocks `(0, 16)` (`fp_dual_setup`),
3. Unimodular primal and dual Euclidean block insertions (`fp_euclid_primal`, `fp_euclid_dual`),
4. Certified Cohn-Elkies block-16 Hermite bound (`h_16 = 1740117 / 1000000`), fixed-point
   relative-error bound (`η = 1 / 10000`), and `dbkzTours k = ceil(40 * k^2 / 225)` Dual-BKZ
   tours, certifying `gamma = 34000000000000000 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Classical
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.FPBridge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 52500000000000000000000000000000

def spaceBound : Nat := 3140808480

def gammaNumerator : Nat := 34000000000000000

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Numerical Hermite Bounds (`2 ≤ k ≤ 16` Blichfeldt, `17 ≤ k ≤ 1024` Dual-BKZ-16)
-- =====================================================================

private def oddProd (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

private theorem blichfeldt_even_nat16 :
    ∀ m ∈ Finset.Icc 1 8, (m + 1).factorial ≤ 10 ^ m := by
  decide

private theorem blichfeldt_odd_nat16 :
    ∀ m ∈ Finset.Icc 1 7, (oddProd (m + 2)) ^ 2 * 4 ≤ 4 ^ (m + 2) * 10 ^ (2 * m + 1) := by
  decide

private theorem blichfeldt_dim16_for1024 {k : Nat} (hk2 : 2 ≤ k) (hk16 : k ≤ DBKZ_K) :
    ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) * (2 / Real.pi) *
      (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
  have hk16' : k ≤ 16 := hk16
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ (10 : ℝ) ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hm8 : m ≤ 8 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      have hnat := blichfeldt_even_nat16 m (Finset.mem_Icc.mpr ⟨hm1, hm8⟩)
      have hR : ((m + 1).factorial : ℝ) ≤ (10 : ℝ) ^ m := by exact_mod_cast hnat
      exact pow_le_pow_left₀ (by positivity) hR 2
    · have hm1 : 1 ≤ m := by omega
      have hm7 : m ≤ 7 := by omega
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

private theorem hEff_le_dimN : hEff (1 / 10000) ≤ 17403 / 10000 := by
  unfold hEff h16CE
  have hsq : Real.sqrt ((1 + (1 / 10000 : ℝ)) / (1 - (1 / 10000 : ℝ))) ≤
      (17403 / 10000 : ℝ) / (1740117 / 1000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1740117 / 1000000)
  have hcancel : (1740117 / 1000000 : ℝ) * ((17403 / 10000 : ℝ) / (1740117 / 1000000 : ℝ)) =
      17403 / 10000 := by norm_num
  linarith

private theorem dbkz_gamma_dim1024 {k : Nat} (hkGt : DBKZ_K < k) (hkN : k ≤ 1024) :
    (1 + (7 / 25 : ℝ)) * (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / ((DBKZ_K - 1 : Nat) : ℝ)) ≤
      (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
  have hK15 : ((DBKZ_K - 1 : Nat) : ℝ) = 15 := by unfold DBKZ_K; norm_num
  rw [hK15]
  have hh1 := one_le_hEffN
  have hhU := hEff_le_dimN
  have hexp_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) / 15 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by unfold DBKZ_K at hkGt; omega)
    linarith
  have hexp_le : ((k : ℝ) - 1) / 15 ≤ (68 : ℝ) + (1 : ℝ) / 5 := by
    have : (k : ℝ) ≤ 1024 := by exact_mod_cast hkN
    linarith
  have hrpow1 : (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / 15) ≤ (17403 / 10000 : ℝ) ^ ((68 : ℝ) + (1 : ℝ) / 5) :=
    (Real.rpow_le_rpow (by linarith) hhU hexp_nn).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hsplit : (17403 / 10000 : ℝ) ^ ((68 : ℝ) + (1 : ℝ) / 5) =
      (17403 / 10000 : ℝ) ^ (68 : Nat) * (17403 / 10000 : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Real.rpow_add (by norm_num), show (68 : ℝ) = ((68 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  have h17 : (17403 / 10000 : ℝ) ^ (17 : Nat) ≤ 12330 := by norm_num
  have h68 : (17403 / 10000 : ℝ) ^ (68 : Nat) ≤ (12330 : ℝ) ^ (4 : Nat) := by
    rw [show (68 : Nat) = 17 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h17 4
  have h1_5 : (17403 / 10000 : ℝ) ^ ((1 : ℝ) / 5) ≤ 11172 / 10000 := by
    have h5 : ((17403 / 10000 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : Nat) ≤ (11172 / 10000 : ℝ) ^ (5 : Nat) := by
      rw [← Real.rpow_natCast ((17403 / 10000 : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num),
          show ((1 : ℝ) / 5) * (5 : Nat) = 1 by norm_num, Real.rpow_one]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 5 ≠ 0)).mp h5
  have hprod : (17403 / 10000 : ℝ) ^ ((68 : ℝ) + (1 : ℝ) / 5) ≤ (12330 : ℝ) ^ (4 : Nat) * (11172 / 10000 : ℝ) := by
    rw [hsplit]; exact mul_le_mul h68 h1_5 (by positivity) (by positivity)
  calc (1 + (7 / 25 : ℝ)) * (hEff (1 / 10000)) ^ (((k : ℝ) - 1) / 15)
      ≤ (1 + (7 / 25 : ℝ)) * ((12330 : ℝ) ^ (4 : Nat) * (11172 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hrpow1.trans hprod) (by norm_num)
    _ ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by unfold gammaNumerator gammaDenominator; norm_num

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
    outputLimbs p gammaNumerator gammaDenominator ≤ 6 := by
  have hb := entryBits_le_max hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 34000000000000000 := by decide
  have hlog : (34000000000000000 : Nat).log2 = 54 := by decide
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

private theorem mkDBKZLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 1024) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ dlay : DBKZLayout regions k inL outL,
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
  have hout_words : k * outL ≤ 1024 * 6 := Nat.mul_le_mul hkN houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (11348 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 6)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let lllWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  let scrWords := lllWords + fpEnumWords + dbkzExtraWords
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
        3 * 1024 * FP_L_W + (1024 * 1023 / 2) * FP_L_MU) + fpEnumWords + dbkzExtraWords) +
        (33 * 64 + 8 * (11348 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 6))) ≤ spaceBound := by
      unfold dbkzExtraWords dbkzDualFPWords fpEnumWords FP_MAX_Q DBKZ_K FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound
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
    unfold dbkzExtraWords dbkzDualFPWords fpEnumWords FP_MAX_Q DBKZ_K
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
    hkN := hkN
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
  have hdbkz_ok : BufOk regions elay.enumEnd dbkzExtraWords true := by
    have h := hall_scr_ok.sub (off := lllWords + fpEnumWords) (n := dbkzExtraWords) (by dsimp only [scrWords]; omega)
    rwa [← henumEnd_eq] at h
  have hdbkz_lt : elay.enumEnd + 8 * dbkzExtraWords < 2 ^ 63 := by
    rw [henumEnd_eq]; dsimp only [scrWords] at hscr_lt; omega
  exact ⟨hvalid, ⟨{
    elay with
    hK2 := by decide
    hKN := by decide
    hK_eq := by decide
    hdbkz_ok := hdbkz_ok
    hdbkz_lt := hdbkz_lt
  }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 3. O(1) Monotonic Cycle Bound Check for All `1 ≤ k ≤ 1024`
-- =====================================================================

private def cyEnBlock16Fast : Nat :=
  cyEnInit DBKZ_K + (fpEllipRow aBound16 (cyEnFresh DBKZ_K) (cyEnTryLeaf DBKZ_K)
    cyEnTryInt cyEnTryFailCost cyEnTailUp (DBKZ_K - 1)).sum

private theorem cyEnBlock16_eq_fast : cyEnBlock aBound16 DBKZ_K = cyEnBlock16Fast := by
  unfold cyEnBlock cyEnBlock16Fast
  rw [fpEllipTotal_eq_row_sum]

def cyDBKZMainFast (k : Nat) : Nat :=
  let iters := 2 * (693 * (1072 * (k * (k - 1) / 2))) + k
  let core :=
    cyDBPrologue + cyDBIn k 5 + (6 + cyFPLLL k iters) +
    (if k ≤ DBKZ_K then
      15 + (cyEnInit k + (fpEllipRow aBound16 (cyEnFresh k) (cyEnTryLeaf k)
        cyEnTryInt cyEnTryFailCost cyEnTailUp (k - 1)).sum) + cyEuclidPrimal k k 15
     else
      let fwd := 60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 15 + cyFPLLL k iters
      let bwd := 110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 9 + cyFPLLL k iters
      let tour := 90 + (k - DBKZ_K) * fwd + (k - (DBKZ_K - 1)) * bwd
      45 + dbkzTours k * tour + 25 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 15)
  core + cyDBOut k 6 + 5

private theorem cyDBKZMainFast_small_le {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ DBKZ_K) :
    cyDBKZMainFast k + 1 ≤ cycleBound := by
  unfold DBKZ_K at hk16
  interval_cases k <;> decide

private theorem cyDBKZMainFast_big_le {k : Nat} (hkGt : DBKZ_K < k) (hkN : k ≤ 1024) :
    cyDBKZMainFast k ≤ cyDBKZMainFast 1024 := by
  have hk_not : ¬(k ≤ DBKZ_K) := by omega
  have hN_not : ¬(1024 ≤ DBKZ_K) := by unfold DBKZ_K; omega
  have htri : k * (k - 1) / 2 ≤ 1024 * (1024 - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkN (by omega))
  have hIters : 2 * (693 * (1072 * (k * (k - 1) / 2))) + k ≤
      2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024 := by omega
  have hgram : cyFPGram k ≤ cyFPGram 1024 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _) _
  have hchol : cyFPChol k ≤ cyFPChol 1024 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hkN
    have h2 : cyFPCholOuter k ≤ cyFPCholOuter 1024 := by unfold cyFPCholOuter; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) h2) _
  have hsr : cyFPSR k ≤ cyFPSR 1024 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 1024 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h2 : cyFPUpdm k ≤ cyFPUpdm 1024 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    unfold cyFPSR; exact Nat.add_le_add_left (Nat.mul_le_mul hkN (by omega)) _
  have hiter : cyIter k ≤ cyIter 1024 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 1024 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 1024 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkN) _
    have h3 : cyLov k ≤ cyLov 1024 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 1024 := by unfold cySwap; have := Nat.mul_le_mul_right FP_L_B hkN; omega
    have h5 : cyPass k ≤ cyPass 1024 := by unfold cyPass; have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hkN; omega
    unfold cyIter; omega
  have hfplll : cyFPLLL k (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) ≤
      cyFPLLL 1024 (2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024) := by
    unfold cyFPLLL
    have hm := Nat.mul_le_mul hIters hiter
    omega
  have hswap_r : cyDbRowSwap k ≤ cyDbRowSwap 1024 := by
    unfold cyDbRowSwap; have := Nat.mul_le_mul_right FP_L_B hkN; omega
  have hadd_r : cyDbRowAddmul k ≤ cyDbRowAddmul 1024 := by
    unfold cyDbRowAddmul
    have := Nat.mul_le_mul_right (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) hkN
    omega
  have hep : cyEuclidPrimal k DBKZ_K 15 ≤ cyEuclidPrimal 1024 DBKZ_K 15 := by
    unfold cyEuclidPrimal cyEuclidPrimalStep
    have hm : max (cyDbRowAddmul k) (cyDbRowSwap k) ≤ max (cyDbRowAddmul 1024) (cyDbRowSwap 1024) :=
      max_le_max hadd_r hswap_r
    have h1 := Nat.mul_le_mul_left (4 * 15 + 5) (show 47 + max (cyDbRowAddmul k) (cyDbRowSwap k) ≤
      47 + max (cyDbRowAddmul 1024) (cyDbRowSwap 1024) by omega)
    have h2 := Nat.mul_le_mul_left DBKZ_K (show 54 + (4 * 15 + 5) * (47 + max (cyDbRowAddmul k) (cyDbRowSwap k)) ≤
      54 + (4 * 15 + 5) * (47 + max (cyDbRowAddmul 1024) (cyDbRowSwap 1024)) by omega)
    omega
  have hed : cyEuclidDual k 9 ≤ cyEuclidDual 1024 9 := by
    unfold cyEuclidDual cyEuclidDualRound cyEuclidDualRedStep
    have h1 := Nat.mul_le_mul_left DBKZ_K (show 68 + cyDbRowAddmul k ≤ 68 + cyDbRowAddmul 1024 by omega)
    have h2 := Nat.mul_le_mul_left 9 (show 40 + 15 * DBKZ_K + DBKZ_K * (68 + cyDbRowAddmul k) ≤
      40 + 15 * DBKZ_K + DBKZ_K * (68 + cyDbRowAddmul 1024) by omega)
    omega
  have htours : dbkzTours k ≤ dbkzTours 1024 := by
    unfold dbkzTours
    have hk2 : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hkN hkN
    have hm := Nat.mul_le_mul_right (2 * DBKZ_L_EXP) hk2
    exact Nat.div_le_div_right (by omega)
  have hdbin : cyDBIn k 5 ≤ cyDBIn 1024 5 := by
    unfold cyDBIn
    have h1 := Nat.mul_le_mul_right (30 + (7 + 9 * max 5 FP_L_B)) hkN
    have h2 := Nat.mul_le_mul hkN (show 15 + k * (30 + (7 + 9 * max 5 FP_L_B)) ≤
      15 + 1024 * (30 + (7 + 9 * max 5 FP_L_B)) by omega)
    omega
  have hdbout : cyDBOut k 6 ≤ cyDBOut 1024 6 := by
    unfold cyDBOut
    have h1 := Nat.mul_le_mul_right (28 + (7 + 9 * max FP_L_B 6)) hkN
    omega
  unfold cyDBKZMainFast
  simp only [hk_not, hN_not, ite_false]
  have hfwd : 60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 15 + cyFPLLL k (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) ≤
      60 + cyEnBlock16Fast + cyEuclidPrimal 1024 DBKZ_K 15 + cyFPLLL 1024 (2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024) := by omega
  have hbwd : 110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 9 + cyFPLLL k (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) ≤
      110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual 1024 9 + cyFPLLL 1024 (2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024) := by omega
  have htf := Nat.mul_le_mul (Nat.sub_le_sub_right hkN DBKZ_K) hfwd
  have htb := Nat.mul_le_mul (Nat.sub_le_sub_right hkN (DBKZ_K - 1)) hbwd
  have htour : 90 + (k - DBKZ_K) * (60 + cyEnBlock16Fast + cyEuclidPrimal k DBKZ_K 15 + cyFPLLL k (2 * (693 * (1072 * (k * (k - 1) / 2))) + k)) +
      (k - (DBKZ_K - 1)) * (110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual k 9 + cyFPLLL k (2 * (693 * (1072 * (k * (k - 1) / 2))) + k)) ≤
      90 + (1024 - DBKZ_K) * (60 + cyEnBlock16Fast + cyEuclidPrimal 1024 DBKZ_K 15 + cyFPLLL 1024 (2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024)) +
      (1024 - (DBKZ_K - 1)) * (110 + cyDualSetup + cyEnBlock16Fast + cyEuclidDual 1024 9 + cyFPLLL 1024 (2 * (693 * (1072 * (1024 * (1024 - 1) / 2))) + 1024)) := by omega
  have htt := Nat.mul_le_mul htours htour
  omega

private theorem cyDBKZMainFast_top_le : cyDBKZMainFast 1024 + 1 ≤ cycleBound := by
  decide

private theorem cyDBKZMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpN : p ≤ 1024) :
    cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) 15 9 + 1 ≤ cycleBound := by
  have hkN : k ≤ 1024 := hkp.trans hpN
  have hin_le : inputLimbs p ≤ 5 := (inputLimbs_bounds hpN).2
  have hout_le : outputLimbs p gammaNumerator gammaDenominator ≤ 6 := (outputLimbs_bounds hpN).2
  have hmono_io : cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) 15 9 ≤ cyDBKZMainFast k := by
    have hdbin : cyDBIn k (inputLimbs p) ≤ cyDBIn k 5 := by
      unfold cyDBIn
      have hm : max (inputLimbs p) FP_L_B ≤ max 5 FP_L_B := max_le_max_right _ hin_le
      have h1 := Nat.mul_le_mul_left k (show 30 + (7 + 9 * max (inputLimbs p) FP_L_B) ≤ 30 + (7 + 9 * max 5 FP_L_B) by omega)
      have h2 := Nat.mul_le_mul_left k (show 15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤
        15 + k * (30 + (7 + 9 * max 5 FP_L_B)) by omega)
      omega
    have hdbout : cyDBOut k (outputLimbs p gammaNumerator gammaDenominator) ≤ cyDBOut k 6 := by
      unfold cyDBOut
      have hm : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 6 := max_le_max_left _ hout_le
      have h1 := Nat.mul_le_mul_left k (show 28 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator)) ≤
        28 + (7 + 9 * max FP_L_B 6) by omega)
      omega
    unfold cyDBKZMain cyDBKZCore cyDBTour cyDBFwdStep cyDBBwdStep cyDBKZMainFast
    dsimp only
    rw [cyEnBlock16_eq_fast]
    split_ifs
    · unfold cyEnBlock; rw [fpEllipTotal_eq_row_sum]; omega
    · omega
  by_cases hk16 : k ≤ DBKZ_K
  · exact (Nat.add_le_add_right hmono_io 1).trans (cyDBKZMainFast_small_le hk1 hk16)
  · have hbig := cyDBKZMainFast_big_le (by omega) hkN
    exact (Nat.add_le_add_right (hmono_io.trans hbig) 1).trans cyDBKZMainFast_top_le

/-- Sharpened real-analytic Dual-BKZ tour-count certificate for the concrete parameters
`κ = 15`, `ε = 7 / 25`, `5 b ≤ 2^280`, `17 ≤ k ≤ 1024`, and `dbkzTours k = ⌈12 k² / 225⌉`. -/
private theorem sharp_tours_bound1024 {p k : Nat} (hk17 : 17 ≤ k) (hkN : k ≤ 1024)
    (hBN : (25 : ℝ) * (k : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ 280) ^ 2) :
    Real.log ((k : ℝ) * Real.log (5 * (Real.sqrt k * (2 : ℝ) ^ riscvDimensionEntryBits p)) /
      Real.log (1 + 7 / 25)) ≤
      (dbkzTours k : ℝ) * (4 * (((DBKZ_K - 1 : Nat) : ℝ) + 1) * ((DBKZ_K - 1 : Nat) : ℝ) /
        ((k : ℝ) ^ 2 + 4 * (((DBKZ_K - 1 : Nat) : ℝ) + 1) * ((DBKZ_K - 1 : Nat) : ℝ))) := by
  have hKval : ((DBKZ_K - 1 : Nat) : ℝ) = 15 := by unfold DBKZ_K; norm_num
  rw [hKval]
  have hb1 : (1 : ℝ) ≤ Real.sqrt k * (2 : ℝ) ^ riscvDimensionEntryBits p := by
    have h1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ riscvDimensionEntryBits p := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set b : ℝ := Real.sqrt k * (2 : ℝ) ^ riscvDimensionEntryBits p with hbdef
  have h5b_le : 5 * b ≤ (2 : ℝ) ^ 280 := by
    have hsq : (5 * b) ^ 2 = 25 * (k : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 := by
      rw [hbdef, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    have hsq2 : (5 * b) ^ 2 ≤ ((2 : ℝ) ^ 280) ^ 2 := by rw [hsq]; exact hBN
    have hs := Real.sqrt_le_sqrt hsq2
    have h5nn : 0 ≤ 5 * b := by linarith [hb1]
    have h2nn : 0 ≤ (2 : ℝ) ^ 280 := by positivity
    rw [Real.sqrt_sq h5nn, Real.sqrt_sq h2nn] at hs
    exact hs
  have hlog5b_pos : 0 < Real.log (5 * b) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by
    have hexp710 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
      have h1 : (7 / 500 : ℝ) + 1 ≤ Real.exp (7 / 500) := Real.add_one_le_exp (7 / 500)
      have h1' : (1 + 7 / 500 : ℝ) ≤ Real.exp (7 / 500) := by linarith [h1]
      have h2 : (1 + 7 / 500 : ℝ) ^ 50 ≤ (Real.exp (7 / 500)) ^ 50 :=
        pow_le_pow_left₀ (by norm_num) h1' 50
      have h3 : (2 : ℝ) ≤ (1 + 7 / 500 : ℝ) ^ 50 := by norm_num
      have h4 : (Real.exp (7 / 500)) ^ 50 = Real.exp (7 / 10) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hexp710
    rwa [Real.log_exp] at hlog
  have hlog5b_le : Real.log (5 * b) ≤ 196 := by
    have hlog := Real.log_le_log (by positivity) h5b_le
    rw [Real.log_pow] at hlog
    have h280 : ((280 : Nat) : ℝ) = 280 := by norm_num
    rw [h280] at hlog
    have hmul : (280 : ℝ) * Real.log 2 ≤ (280 : ℝ) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2_le (by norm_num)
    linarith [hlog, hmul]
  have hlog1_ge : (7 / 32 : ℝ) ≤ Real.log (1 + 7 / 25) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (25 : ℝ) / 32 by norm_num)
    have heq : (1 + 7 / 25 : ℝ) = ((25 : ℝ) / 32)⁻¹ := by norm_num
    rw [heq, Real.log_inv]
    linarith
  have hlog1_pos : 0 < Real.log (1 + 7 / 25) := by linarith
  have harg_pos : 0 < (k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25) := by positivity
  have hratio : (k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25) ≤ (k : ℝ) * 896 := by
    rw [div_le_iff₀ hlog1_pos]
    have h1 : (k : ℝ) * Real.log (5 * b) ≤ (k : ℝ) * 196 :=
      mul_le_mul_of_nonneg_left hlog5b_le (Nat.cast_nonneg k)
    have h2 : (k : ℝ) * 896 * (7 / 32) = (k : ℝ) * 196 := by ring
    have h3 : (k : ℝ) * 896 * (7 / 32) ≤ (k : ℝ) * 896 * Real.log (1 + 7 / 25) :=
      mul_le_mul_of_nonneg_left hlog1_ge (by positivity)
    linarith
  have hexp1_ge : (2704 / 1000 : ℝ) ≤ Real.exp 1 := by
    have h1 : (1 / 100 : ℝ) + 1 ≤ Real.exp (1 / 100) := Real.add_one_le_exp (1 / 100)
    have h1' : (1 + 1 / 100 : ℝ) ≤ Real.exp (1 / 100) := by linarith [h1]
    have h2 : (1 + 1 / 100 : ℝ) ^ 100 ≤ (Real.exp (1 / 100)) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) h1' 100
    have h3 : (2704 / 1000 : ℝ) ≤ (1 + 1 / 100 : ℝ) ^ 100 := by norm_num
    have h4 : (Real.exp (1 / 100)) ^ 100 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp09 : (245 / 100 : ℝ) ≤ Real.exp (9 / 10) := by
    have h1 : (9 / 2000 : ℝ) + 1 ≤ Real.exp (9 / 2000) := Real.add_one_le_exp (9 / 2000)
    have h1' : (1 + 9 / 2000 : ℝ) ≤ Real.exp (9 / 2000) := by linarith [h1]
    have h2 : (1 + 9 / 2000 : ℝ) ^ 200 ≤ (Real.exp (9 / 2000)) ^ 200 :=
      pow_le_pow_left₀ (by norm_num) h1' 200
    have h3 : (245 / 100 : ℝ) ≤ (1 + 9 / 2000 : ℝ) ^ 200 := by norm_num
    have h4 : (Real.exp (9 / 2000)) ^ 200 = Real.exp (9 / 10) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp99 : (18816 : ℝ) ≤ Real.exp (99 / 10) := by
    have h2 : (2704 / 1000 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) hexp1_ge 9
    have h4 : (Real.exp 1) ^ 9 = Real.exp 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hprod : (2704 / 1000 : ℝ) ^ 9 * (245 / 100) ≤ Real.exp 9 * Real.exp (9 / 10) := by
      rw [← h4]
      exact mul_le_mul h2 hexp09 (by norm_num) (by positivity)
    have hnum : (18816 : ℝ) ≤ (2704 / 1000 : ℝ) ^ 9 * (245 / 100) := by norm_num
    have heq : Real.exp 9 * Real.exp (9 / 10) = Real.exp (99 / 10) := by
      rw [← Real.exp_add]; norm_num
    rw [heq] at hprod
    linarith
  have hexp14 : (917504 : ℝ) ≤ Real.exp 14 := by
    have h2 : (2704 / 1000 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 :=
      pow_le_pow_left₀ (by norm_num) hexp1_ge 14
    have h3 : (917504 : ℝ) ≤ (2704 / 1000 : ℝ) ^ 14 := by norm_num
    have h4 : (Real.exp 1) ^ 14 = Real.exp 14 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hNnat : k * k * 10 ≤ 225 * dbkzTours k := by
    have hdef : dbkzTours k = (k * k * 10 + 224) / 225 := by
      unfold dbkzTours DBKZ_K DBKZ_L_EXP
      norm_num
    rw [hdef]
    generalize k * k * 10 = m
    have hdiv := Nat.div_add_mod (m + 224) 225
    have hmod := Nat.mod_lt (m + 224) (by decide : 0 < 225)
    omega
  have hNreal : (10 : ℝ) * (k : ℝ) ^ 2 / 225 ≤ (dbkzTours k : ℝ) := by
    have h : ((k * k * 10 : Nat) : ℝ) ≤ ((225 * dbkzTours k : Nat) : ℝ) := by exact_mod_cast hNnat
    push_cast at h
    have h' : (10 : ℝ) * (k : ℝ) ^ 2 ≤ 225 * (dbkzTours k : ℝ) := by
      have heq : (10 : ℝ) * (k : ℝ) ^ 2 = 10 * ((k : ℝ) * (k : ℝ)) := by ring
      rw [heq]; linarith [h]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 225)).mpr (by linarith [h'])
  have hlower : (128 / 3 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 960) ≤
      (dbkzTours k : ℝ) * (4 * ((15 : ℝ) + 1) * (15 : ℝ) /
        ((k : ℝ) ^ 2 + 4 * ((15 : ℝ) + 1) * (15 : ℝ))) := by
    have h1 : (128 / 3 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 960) =
        ((10 : ℝ) * (k : ℝ) ^ 2 / 225) *
          (4 * ((15 : ℝ) + 1) * (15 : ℝ) /
            ((k : ℝ) ^ 2 + 4 * ((15 : ℝ) + 1) * (15 : ℝ))) := by
      field_simp
      ring
    rw [h1]
    have hdenpos : 0 < (k : ℝ) ^ 2 + 4 * ((15 : ℝ) + 1) * (15 : ℝ) := by
      have hkk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hfac_nn : 0 ≤ 4 * ((15 : ℝ) + 1) * (15 : ℝ) /
        ((k : ℝ) ^ 2 + 4 * ((15 : ℝ) + 1) * (15 : ℝ)) :=
      div_nonneg (by norm_num) hdenpos.le
    exact mul_le_mul_of_nonneg_right hNreal hfac_nn
  by_cases hk17eq : k = 17
  · subst k
    have hdb17 : dbkzTours 17 = 13 := by unfold dbkzTours DBKZ_K DBKZ_L_EXP; norm_num
    have harg_le : (17 : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25) ≤ 18816 := by
      have h1 : (17 : ℝ) * 896 ≤ 18816 := by norm_num
      exact hratio.trans h1
    have hlog_le99 : Real.log ((17 : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25)) ≤ 99 / 10 := by
      have hmono := Real.log_le_log harg_pos harg_le
      have h188 := Real.log_le_log (by norm_num : (0 : ℝ) < 18816) hexp99
      rw [Real.log_exp] at h188
      linarith
    have hlow99 : (99 / 10 : ℝ) ≤ (dbkzTours 17 : ℝ) * (4 * ((15 : ℝ) + 1) * (15 : ℝ) /
        ((17 : ℝ) ^ 2 + 4 * ((15 : ℝ) + 1) * (15 : ℝ))) := by
      rw [hdb17]; norm_num
    exact hlog_le99.trans hlow99
  · by_cases hk21 : k ≤ 21
    · have hk18 : 18 ≤ k := by omega
      have harg_le : (k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25) ≤ 18816 := by
        have hkR : (k : ℝ) ≤ 21 := by exact_mod_cast hk21
        have h1 : (k : ℝ) * 896 ≤ 18816 := by linarith
        exact hratio.trans h1
      have hlog_le99 : Real.log ((k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25)) ≤ 99 / 10 := by
        have hmono := Real.log_le_log harg_pos harg_le
        have h188 := Real.log_le_log (by norm_num : (0 : ℝ) < 18816) hexp99
        rw [Real.log_exp] at h188
        linarith
      have hlow99 : (99 / 10 : ℝ) ≤ (128 / 3 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 960) := by
        have hksq : (324 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hk18R : (18 : ℝ) ≤ k := by exact_mod_cast hk18
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18) hk18R 2
          have h18 : ((18 : ℝ)) ^ 2 = 324 := by norm_num
          rwa [h18] at h
        have hden : 0 < (k : ℝ) ^ 2 + 960 := by
          have hkk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
          linarith
        rw [le_div_iff₀ hden]
        linarith
      exact hlog_le99.trans (hlow99.trans hlower)
    · have hk22 : 22 ≤ k := by omega
      have harg_le : (k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25) ≤ 917504 := by
        have hkR : (k : ℝ) ≤ 1024 := by exact_mod_cast hkN
        have h1 : (k : ℝ) * 896 ≤ 917504 := by linarith
        exact hratio.trans h1
      have hlog_le14 : Real.log ((k : ℝ) * Real.log (5 * b) / Real.log (1 + 7 / 25)) ≤ 14 := by
        have hmono := Real.log_le_log harg_pos harg_le
        have h917 := Real.log_le_log (by norm_num : (0 : ℝ) < 917504) hexp14
        rw [Real.log_exp] at h917
        linarith
      have hlow14 : (14 : ℝ) ≤ (128 / 3 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 960) := by
        have hksq : (484 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hk22R : (22 : ℝ) ≤ k := by exact_mod_cast hk22
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 22) hk22R 2
          have h22 : ((22 : ℝ)) ^ 2 = 484 := by norm_num
          rwa [h22] at h
        have hden : 0 < (k : ℝ) ^ 2 + 960 := by
          have hkk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
          linarith
        rw [le_div_iff₀ hden]
        linarith
      exact hlog_le14.trans (hlow14.trans hlower)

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
  have hkN : k ≤ 1024 := hkp.trans hpn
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
      have : k ≤ 2 ^ 10 := hkN
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 272) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 544 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 554 := by rw [← pow_add]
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
  have hA := mkDBKZMainArith1024 B0 hk hkN hdet0 hrows0_r0
  obtain ⟨s_out, R_out, r_core, hpc_out, hregs_out, hst_out, hB_out, hk1_res, hsmall_res, hbig_res⟩ :=
    run_fpdbkz_core dlay fpParams1024 B0 hA (s0 := s0)
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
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
          (blichfeldt_dim16_for1024 (by omega) hk16)
      · have hkGt : DBKZ_K < k := by omega
        obtain ⟨R_lll, R_mid, hlat_lll, hvol_lll, hrun_mid, hfinal_step⟩ := hbig_res hkGt
        have hrowToCol_B0 : rowToCol B0 = basis := by ext i j; rfl
        have hBN : (25 : ℝ) * (k : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ 280) ^ 2 := by
          have hQ : (25 : ℚ) * (k : ℚ) * ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℚ) ^ 280) ^ 2 := by
            have hkQ : (k : ℚ) ≤ 1024 := by exact_mod_cast hkN
            have hbits := entryBits_le_max hpn
            have hpow : ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2 ≤ (2 : ℚ) ^ 544 := by
              rw [← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            calc (25 : ℚ) * (k : ℚ) * ((2 : ℚ) ^ riscvDimensionEntryBits p) ^ 2
                ≤ (25 : ℚ) * 1024 * (2 : ℚ) ^ 544 := mul_le_mul (by linarith) hpow (by positivity) (by positivity)
              _ ≤ (2 : ℚ) ^ 15 * (2 : ℚ) ^ 544 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℚ) ^ 559 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 560 := pow_le_pow_right₀ (by norm_num) (by decide)
              _ = ((2 : ℚ) ^ 280) ^ 2 := by rw [← pow_mul]
          have hR := Rat.cast_le (K := ℝ).mpr hQ
          rwa [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
               Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat] at hR
        have hN_sharp : Real.log ((k : ℝ) * Real.log (5 * (Real.sqrt k * (2 : ℝ) ^ riscvDimensionEntryBits p)) /
              Real.log (1 + 7 / 25)) ≤
            (dbkzTours k : ℝ) * (4 * (((DBKZ_K - 1 : Nat) : ℝ) + 1) * ((DBKZ_K - 1 : Nat) : ℝ) /
              ((k : ℝ) ^ 2 + 4 * (((DBKZ_K - 1 : Nat) : ℝ) + 1) * ((DBKZ_K - 1 : Nat) : ℝ))) :=
          sharp_tours_bound1024 (by unfold DBKZ_K at hkGt; omega) hkN hBN
        exact rowDBKZ_after_lll_certificate_input
          (p := p) (n := k) (κ := DBKZ_K - 1) (N := dbkzTours k)
          (a := gammaNumerator) (b_den := gammaDenominator)
          (h := hEff (1 / 10000)) (ε := 7 / 25)
          (B₀ := basis) (R₀ := R_lll) (R_mid := R_mid) (R_out := R_out)
          one_le_hEffN (by decide) (by unfold DBKZ_K at hkGt ⊢; omega)
          ⟨hdet, hfit⟩ (by norm_num) (by norm_num)
          ⟨hlat_lll.2, hlat_lll.1⟩
          (fun j hj => by simpa only [hrowToCol_B0] using hvol_lll j hj)
          hN_sharp hrun_mid
          (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by decide] using hfinal_step)
          (dbkz_gamma_dim1024 hkGt hkN)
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
    run_db_out_and_halt dlay fpParams1024 R_out (by decide) hout_fit hpc_out hregs_out hst_out hB_out
  have hcy_eq :
      cyDBKZCore aBound16 aBound16 k (inputLimbs p) (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) 15 9 +
        (cyDBOut k (outputLimbs p gammaNumerator gammaDenominator) + 5) =
      cyDBKZMain aBound16 aBound16 k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
        (2 * (693 * (1072 * (k * (k - 1) / 2))) + k) 15 9 := by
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
    exact congrArg (fun a => sf.getMem (BitVec.ofNat 64 a)) (by ring)
  rw [hout_eq]
  exact hhsv

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
