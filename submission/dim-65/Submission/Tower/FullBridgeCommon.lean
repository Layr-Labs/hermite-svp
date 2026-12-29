import Submission.Tower.TrialLoopModel
import Submission.Step0.Step0Bundle
import Submission.Step0.FPTSq65

/-!
# Shared Mathematical & Lattice Helpers for `FullStep0Bridge` / `FullStep1Bridge` (`FullBridgeCommon`)

Provides the clean, reusable pure-math lemmas shared across Step 0 and Step 1:
1. Input-basis determinant & Hadamard bounds (`det2m < 2^72`, `rowSqS ≤ 65 * 2^66`).
2. `InRowLat` / `SameRowLat` → `HermiteSVP.InLattice` & `bD_gramMat_pos` (`1 ≤ bD (gramMat B) m`).
3. Exact `LLLMathParams` instantiations for BOTH Step 0 (`sh2 = 0, trackPsi = 0`) and
   Step 1 (`sh2 = 2 * s_p, trackPsi = 1`, `G = fun _ => 1`).
4. Soundness bridges `hermite_of_sqNorm_le_TSq`, `step1Outcome2_hermite`, and
   `step3VerifiedVec_hermite`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai

-- =====================================================================
-- Section 1: Input Basis Bounds & `SameRowLat` ↔ `InLattice`
-- =====================================================================

/-- Transpose `basis` into row-major `B_init r c = basis c r` (matching `fpLoadInput_spec`). -/
def basisRows {k : Nat} (basis : Basis k) : Fin k → Fin k → Int :=
  fun r c => basis c r

theorem basisRows_det {k : Nat} (basis : Basis k) :
    (Matrix.of (basisRows basis)).det = basis.det := by
  have heq : Matrix.of (basisRows basis) = basis.transpose := by
    ext r c; rfl
  rw [heq, Matrix.det_transpose]

private theorem gsSqQ_pos_of_det {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (j : Nat) (hj : j < k) :
    0 < gsSqQ B j hj :=
  (bStar_props B hdet j hj).2.1

theorem inLattice_of_inRowLat_basisRows {k : Nat} {basis : Basis k} {v : Fin k → Int}
    (h : InRowLat (basisRows basis) v) : InLattice basis v := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => ?_⟩
  rw [hc i]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [basisRows]
  ring

theorem inLattice_of_sameRowLat_row {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    (hS : SameRowLat B (basisRows basis)) (r : Fin k) :
    InLattice basis (B r) :=
  inLattice_of_inRowLat_basisRows (hS.2 r)

theorem int_abs_det_ge_one {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) :
    (1 : ℝ) ≤ |((Matrix.of B).det : ℝ)| := by
  have h1 : (1 : Int) ≤ |(Matrix.of B).det| := Int.one_le_abs hdet
  exact_mod_cast h1

/-- Every positive integer leading minor of `gramMat B` is `≥ 1` when `det B ≠ 0`. -/
theorem bD_gramMat_ge_one {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm : m ≤ k) :
    1 ≤ bD (gramMat B) m := by
  have hprod : (bD (gramMat B) m : ℚ) = ∏ l : Fin m, gsSqQ B l.val (by omega) :=
    bD_eq_prod_gsSqQ B hdet hm
  have hposQ : (0 : ℚ) < (bD (gramMat B) m : ℚ) := by
    rw [hprod]
    exact Finset.prod_pos fun l _ => gsSqQ_pos_of_det B hdet l.val (by omega)
  have hposZ : (0 : Int) < bD (gramMat B) m := by exact_mod_cast hposQ
  omega

/-- Product of `gsSqQ` over `[0, m)` is `≥ 1` (in `ℝ`) for any full-rank integer matrix `B`. -/
theorem prod_gsSq_ge_one {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm : m ≤ k) :
    (1 : ℝ) ≤ ∏ i : Fin m, (gsSqQ B i.val (by omega) : ℝ) := by
  have h1 : (1 : Int) ≤ bD (gramMat B) m := bD_gramMat_ge_one hdet hm
  have hprod : (bD (gramMat B) m : ℚ) = ∏ l : Fin m, gsSqQ B l.val (by omega) :=
    bD_eq_prod_gsSqQ B hdet hm
  have hQ : (1 : ℚ) ≤ ∏ l : Fin m, gsSqQ B l.val (by omega) := by
    rw [← hprod]; exact_mod_cast h1
  have hR : (1 : ℝ) ≤ ∏ l : Fin m, (gsSqQ B l.val (by omega) : ℝ) := by
    simpa only [Rat.cast_prod, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hQ
  exact hR

/-- Safe non-dependent `gsSq` accessor (`gsSqR B i = (gsSqQ B i hi : ℝ)` for `i < k`, else `1`). -/
noncomputable def gsSqR {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) : ℝ :=
  if hi : i < k then (gsSqQ B i hi : ℝ) else 1

theorem gsSqR_pos {k : Nat} {B : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0) (i : Nat) :
    0 < gsSqR B i := by
  unfold gsSqR
  split_ifs with hi
  · exact_mod_cast gsSqQ_pos_of_det B hdet i hi
  · norm_num

theorem prod_gsSqR_ge_one {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm : m ≤ k) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.range m, gsSqR B i := by
  have h1 := prod_gsSq_ge_one hdet hm
  have heq : ∏ i ∈ Finset.range m, gsSqR B i = ∏ i : Fin m, (gsSqQ B i.val (by omega) : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold gsSqR
    simp only [show i.val < k by omega, dite_true]
  rwa [heq]

theorem prod_gsSqR_self_eq_det_sq {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) :
    ∏ i ∈ Finset.range k, gsSqR B i = |((Matrix.of B).det : ℝ)| ^ 2 := by
  have hprod : (bD (gramMat B) k : ℚ) = ∏ l : Fin k, gsSqQ B l.val l.isLt :=
    bD_eq_prod_gsSqQ B hdet le_rfl
  have hself : bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
    unfold bD
    have heq : (Matrix.of fun (a b : Fin k) => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        gramMat B := by ext a b; rfl
    rw [dite_eq_left le_rfl, heq]
    have hgm : gramMat B = Matrix.of B * (Matrix.of B).transpose := by
      ext i j; simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [hgm, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hself] at hprod
  have hR : ∏ i ∈ Finset.range k, gsSqR B i = ∏ l : Fin k, (gsSqQ B l.val l.isLt : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun l _ => ?_
    unfold gsSqR; simp only [l.isLt, dite_true]
  rw [hR]
  have hQ : (∏ l : Fin k, gsSqQ B l.val l.isLt : ℚ) = ((Matrix.of B).det ^ 2 : ℚ) := by
    simpa only [Int.cast_pow] using hprod.symm
  have hR2 : (∏ l : Fin k, (gsSqQ B l.val l.isLt : ℝ)) = (((Matrix.of B).det : ℝ) ^ 2) := by
    simpa only [Rat.cast_prod, Rat.cast_pow, Rat.cast_intCast] using congrArg (Rat.cast (K := ℝ)) hQ
  rw [hR2, sq_abs]

/-- Input entry magnitude bound across all `p ≤ 65`: `|basisRows basis r c| < 2^33`. -/
theorem basisRows_entry_lt {p k : Nat} {basis : Basis k}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis)
    (r c : Fin k) :
    (basisRows basis r c).natAbs < 2 ^ 33 := by
  have hfit := hIn.2 c r
  have hbits := (entryBits_bounds (by omega) hp).2
  exact lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) hbits)

/-- Every row of `basisRows basis` has squared norm `≤ 65 * 2^66` (`1 ≤ k ≤ p ≤ 65`). -/
theorem basisRows_rowSq_le {p k : Nat} {basis : Basis k}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis)
    (r : Nat) (hr : r < k) :
    rowSqS (basisRows basis) r hr 0 ≤ (65 : ℚ) * (2 : ℚ) ^ 66 := by
  unfold rowSqS
  rw [rowSqQ_eq_sum]
  simp only [pow_zero, div_one]
  calc ∑ c : Fin k, ((basisRows basis ⟨r, hr⟩ c : Int) : ℚ) ^ 2
      ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 33) ^ 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hlt : (basisRows basis ⟨r, hr⟩ c).natAbs < 2 ^ 33 :=
          basisRows_entry_lt hk hkp hp hIn ⟨r, hr⟩ c
        have habs : |((basisRows basis ⟨r, hr⟩ c : Int) : ℚ)| ≤ (2 : ℚ) ^ 33 := by
          have hz : |(basisRows basis ⟨r, hr⟩ c : Int)| ≤ (2 : Int) ^ 33 := by
            have := Int.ofNat_le.mpr hlt.le
            simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using this
          exact_mod_cast hz
        rw [← sq_abs ((basisRows basis ⟨r, hr⟩ c : Int) : ℚ)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (k : ℚ) * (2 : ℚ) ^ 66 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
    _ ≤ (65 : ℚ) * (2 : ℚ) ^ 66 := by
        have hk65 : (k : ℚ) ≤ 65 := by exact_mod_cast (by omega : k ≤ 65)
        exact mul_le_mul_of_nonneg_right hk65 (by positivity)

/-- Every GSO norm squared of `basisRows basis` is `≤ 65 * 2^66`. -/
theorem basisRows_gsSqQ_le {p k : Nat} {basis : Basis k}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis)
    (l : Nat) (hl : l < k) :
    gsSqQ (basisRows basis) l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66 := by
  have hdet : (Matrix.of (basisRows basis)).det ≠ 0 := by
    rw [basisRows_det]; exact hIn.1
  have hrow := rowSqQ_eq_gsSqQ_add_sum (basisRows basis) hdet (a := l) hl
  have hnn : (0 : ℚ) ≤ ∑ j : Fin l, gsMuQ (basisRows basis) l j.val hl (by omega) ^ 2 *
      gsSqQ (basisRows basis) j.val (by omega) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (gsSqQ_pos_of_det _ hdet _ _).le
  have hle : gsSqQ (basisRows basis) l hl ≤ rowSqS (basisRows basis) l hl 0 := by
    unfold rowSqS; simp only [pow_zero, div_one]; linarith
  exact hle.trans (basisRows_rowSq_le hk hkp hp hIn l hl)

/-- Hadamard upper bound: `det2m(B_prefix) ≤ 65 * 2^66 < 2^73` (and `1.0001 * det2m < 2^73`, so
`detSqFp32 < 2^105`!) for ANY prefix of `basisRows basis` (or any matrix with GSO norms `≤ 65 * 2^66`). -/
theorem det2m_le_65_mul_two_pow_66_of_gsSq_le {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66) :
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hprod_le : ∏ i ∈ Finset.range m, gsSqR B i ≤ ((65 : ℝ) * (2 : ℝ) ^ 66) ^ m := by
    calc ∏ i ∈ Finset.range m, gsSqR B i
        ≤ ∏ _i ∈ Finset.range m, ((65 : ℝ) * (2 : ℝ) ^ 66) := by
          refine Finset.prod_le_prod₀ (fun i _ => (gsSqR_pos hdet i).le) fun i hi => ?_
          have hik : i < k := by have := Finset.mem_range.mp hi; omega
          unfold gsSqR; simp only [hik, dite_true]
          exact_mod_cast hgs i hik
      _ = ((65 : ℝ) * (2 : ℝ) ^ 66) ^ m := by rw [Finset.prod_const, Finset.card_range]
  have hr := Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ => (gsSqR_pos hdet i).le) hprod_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
  have hr_rhs : (((65 : ℝ) * (2 : ℝ) ^ 66) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = (65 : ℝ) * (2 : ℝ) ^ 66 := by
    rw [← Real.rpow_natCast ((65 : ℝ) * (2 : ℝ) ^ 66) m, ← Real.rpow_mul (by positivity),
        show (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one]
  rwa [hr_rhs] at hr

theorem det2m_lt_two_pow_73_of_gsSq_le {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66) :
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) < (2 : ℝ) ^ 73 := by
  have hr := det2m_le_65_mul_two_pow_66_of_gsSq_le hdet hm1 hmk hgs
  have h65 : (65 : ℝ) * (2 : ℝ) ^ 66 < (2 : ℝ) ^ 73 := by
    have : (65 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
    calc (65 : ℝ) * (2 : ℝ) ^ 66 < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 66 :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ = (2 : ℝ) ^ 73 := by rw [← pow_add]
  exact lt_of_le_of_lt hr h65

-- =====================================================================
-- Section 2: Certified `LLLMathParams` Instances (Step 0 & Step 1)
-- =====================================================================

private theorem hP_unred_const :
    (7000 : ℚ) * 1 * 1 * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 60 ≤ (2 : ℚ) ^ 384 := by
  have h10 : (10 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 217 := by
    have h3 : (10 : ℚ) ^ 3 ≤ (2 : ℚ) ^ 10 := by norm_num
    have h21 : ((10 : ℚ) ^ 3) ^ 21 ≤ ((2 : ℚ) ^ 10) ^ 21 := pow_le_pow_left₀ (by positivity) h3 21
    have h2 : (10 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 7 := by norm_num
    calc (10 : ℚ) ^ 65 = (10 : ℚ) ^ 63 * (10 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 210 * (2 : ℚ) ^ 7 :=
        mul_le_mul (by simpa only [← pow_mul] using h21) h2 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 217 := by rw [← pow_add]
  have h7000 : (7000 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
  have htot : (7000 : ℚ) * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 60 ≤ (2 : ℚ) ^ 290 := by
    calc (7000 : ℚ) * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 60
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 217 * (2 : ℚ) ^ 60 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h7000 h10 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 290 := by rw [← pow_add, ← pow_add]
  simpa only [mul_one] using htot.trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by decide : 290 ≤ 384))

/-- Concrete `LLLMathParams` for **Step 0** (`lo = 0, sh2 = 0, trackPsi = 0, G = fun _ => 1`). -/
theorem step0_lllMathParams {k m hi : Nat} {B_init : Fin k → Fin k → Int}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hhi_m : hi ≤ m) (hm_k : m ≤ k) :
    LLLMathParams m 0 hi 0 0 0 B_init ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 60) 1 0 (fun _ => 1) := by
  refine {
    hk1 := hk1, hk65 := hk65, hlo_hi := Nat.zero_le hi, hhi_m := hhi_m, hm_k := hm_k
    hsh2 := by decide, htp := by decide, htp_lo := fun h => absurd rfl h
    hM_nn := by positivity
    hM_S1 := by simp only [pow_zero, div_one]; norm_num
    hM_190 := by norm_num
    hS1_ge := by norm_num
    hS1_le := by norm_num
    hGsq_ge := le_rfl, hGsq_le := by norm_num, hGsq_sq := by norm_num
    hG_const := fun _ _ => rfl
    hP_unred := by
      have h1 : (10 : ℚ) ^ k ≤ (10 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)).trans hP_unred_const
    hS1_sr := by
      have h1 : (48 / 25 : ℚ) ^ k ≤ (48 / 25 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      have h2 : (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60 ≤ (2 : ℚ) ^ 190 := by
        have hbase : (48 / 25 : ℚ) ≤ (2 : ℚ) := by norm_num
        have h65 : (48 / 25 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 65 := pow_le_pow_left₀ (by positivity) hbase 65
        have h3 : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
        calc (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60
            ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60 := by
              rw [mul_one, mul_one]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h65 (by positivity) (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ 127 := by rw [mul_one, ← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 190 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)) (by positivity)).trans h2
    hlo_gap := fun h => absurd h (Nat.not_lt_zero _)
    hsh2_0 := fun _ => rfl
  }

/-- Concrete `LLLMathParams` for **Step 1** (`lo = 0, hi = m, sh2 = 2 * sp, trackPsi = 1, G = fun _ => 1`,
`M_sq = 65 * 2^(2 * sp + 76) ≤ 2^361`, `S1 = 2^60`). -/
theorem step1_lllMathParams {k m sp p : Nat} {B_init : Fin k → Fin k → Int}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hm_k : m ≤ k) (hsp : sp ≤ 139) :
    LLLMathParams m 0 m (2 * sp) 1 p B_init
      ((65 : ℚ) * (2 : ℚ) ^ (2 * sp + 76)) ((2 : ℚ) ^ 60) 1 0 (fun _ => 1) := by
  refine {
    hk1 := hk1, hk65 := hk65, hlo_hi := Nat.zero_le m, hhi_m := le_rfl, hm_k := hm_k
    hsh2 := by omega, htp := le_rfl, htp_lo := fun _ => rfl
    hM_nn := by positivity
    hM_S1 := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * sp) := by positivity
      calc (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ (2 * sp + 76)) / (2 : ℚ) ^ (2 * sp)
          = (65 : ℚ) * 65 * (2 : ℚ) ^ 76 * ((2 : ℚ) ^ (2 * sp) / (2 : ℚ) ^ (2 * sp)) := by
            rw [pow_add]; ring
        _ = (65 : ℚ) * 65 * (2 : ℚ) ^ 76 := by rw [div_self hpos.ne', mul_one]
        _ ≤ ((2 : ℚ) ^ 60) ^ 2 := by norm_num
    hM_190 := by
      have hpow : (2 : ℚ) ^ (2 * sp + 76) ≤ (2 : ℚ) ^ 354 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      have h65 : (65 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
      have h2 : (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ 354) ≤ ((2 : ℚ) ^ 190) ^ 2 := by
        calc (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ 354)
            ≤ (2 : ℚ) ^ 7 * ((2 : ℚ) ^ 7 * (2 : ℚ) ^ 354) :=
              mul_le_mul h65 (mul_le_mul_of_nonneg_right h65 (by positivity)) (by positivity) (by positivity)
          _ = (2 : ℚ) ^ 368 := by rw [← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 380 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ = ((2 : ℚ) ^ 190) ^ 2 := by rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by norm_num)).trans h2
    hS1_ge := by norm_num, hS1_le := by norm_num
    hGsq_ge := le_rfl, hGsq_le := by norm_num, hGsq_sq := by norm_num
    hG_const := fun _ _ => rfl
    hP_unred := by
      have h1 : (10 : ℚ) ^ k ≤ (10 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)).trans hP_unred_const
    hS1_sr := by
      have h1 : (48 / 25 : ℚ) ^ k ≤ (48 / 25 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      have h2 : (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60 ≤ (2 : ℚ) ^ 190 := by
        have hbase : (48 / 25 : ℚ) ≤ (2 : ℚ) := by norm_num
        have h65 : (48 / 25 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 65 := pow_le_pow_left₀ (by positivity) hbase 65
        have h3 : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
        calc (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60
            ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * 1 * (2 : ℚ) ^ 60 := by
              rw [mul_one, mul_one]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h65 (by positivity) (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ 127 := by rw [mul_one, ← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 190 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)) (by positivity)).trans h2
    hlo_gap := fun h => absurd h (Nat.not_lt_zero _)
    hsh2_0 := fun h => absurd (by decide : (1 : Nat) ≠ 0) (fun hn => hn h)
  }

-- =====================================================================
-- Section 3: `HermiteShortVector` Soundness Bridges
-- =====================================================================

/-- Any nonzero lattice vector with squared norm `≤ certifiedTSq m 384 D` on a prefix whose
geometric-mean determinant is `≤ |det basis|^{1/k}` satisfies `HermiteShortVector`. -/
theorem hermite_of_sqNorm_le_TSq {k m : Nat} {basis : Basis k} {v : Vector k}
    {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (_hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hpref_le : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)))
    (hnz : v ≠ 0) (hlat : InLattice basis v)
    (hsq : (∑ i : Fin k, (v i).natAbs ^ 2) ≤ certifiedTSq m 384 D) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis v := by
  refine ⟨hnz, hlat, ?_⟩
  unfold HermiteLengthBound
  have hsq_eq : (squaredNorm v : ℝ) = ((∑ i : Fin k, (v i).natAbs ^ 2 : Nat) : ℝ) := by
    unfold squaredNorm
    rw [Int.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_pow, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hT := certifiedTSq_le_gamma_sq (m := m) (P := 384) hm1 hη0 hη1 hr hdet_ge1 hD_pos hD_hi
  have hle_R : ((∑ i : Fin k, (v i).natAbs ^ 2 : Nat) : ℝ) ≤ (certifiedTSq m 384 D : ℝ) := by
    exact_mod_cast hsq
  have hgam_nn : (0 : ℝ) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by positivity
  have hdet_nn : (0 : ℝ) ≤ |(basis.det : ℝ)| := abs_nonneg _
  have hrhs_sq : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹)) ^ 2 =
      ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_nn]
    congr 2; push_cast; ring
  have hchain : (squaredNorm v : ℝ) ≤
      ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [hsq_eq, hrhs_sq]
    exact hle_R.trans (hT.trans (mul_le_mul_of_nonneg_left hpref_le (sq_nonneg _)))
  calc Real.sqrt (squaredNorm v : ℝ)
      ≤ Real.sqrt (((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹)) ^ 2) :=
        Real.sqrt_le_sqrt hchain
    _ = (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹) :=
        Real.sqrt_sq (mul_nonneg hgam_nn (Real.rpow_nonneg hdet_nn _))

/-- Exact `Step3VerifiedVec → HermiteShortVector` bridge (canceling `p > 0` to prove `InLattice`). -/
theorem step3VerifiedVec_hermite {_p k m : Nat} {basis : Basis k} {B_act : Fin k → Fin k → Int}
    {s0 : State} {sb : Nat} {w : Fin m → Int} {v : Fin k → BitVec 64}
    {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hpPos : 0 < getU s0 (sb + OFF_P_LIMBS) 4)
    (hB_lat : SameRowLat B_act (basisRows basis))
    (hPB0 : ∀ j (hj : j < m) i (hi : i < k),
      getS s0 (sb + OFF_PB0 + 32 * i + j * (32 * k)) 4 =
        (getU s0 (sb + OFF_P_LIMBS) 4 : Int) * B_act ⟨j, by omega⟩ ⟨i, hi⟩)
    (hTsq : (rdW s0 (sb + OFF_T_SQ)).toNat + (rdW s0 (sb + OFF_T_SQ + 8)).toNat * 2 ^ 64 =
      certifiedTSq m 384 D)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hpref_le : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)))
    (hver : Step3VerifiedVec s0 sb k m w v) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt) := by
  obtain ⟨_, _, hcoord, ⟨i0, hi0⟩, hsq⟩ := hver
  set pv : Int := (getU s0 (sb + OFF_P_LIMBS) 4 : Int)
  have hpv_ne : pv ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpPos)
  have hnz : (fun i : Fin k => (v i).toInt) ≠ 0 := fun h0 => by
    have h1 : (v i0).toInt = 0 := congrFun h0 i0
    exact hi0 (BitVec.eq_of_toInt_eq (by simpa only [BitVec.toInt_zero] using h1))
  have hrow : InRowLat B_act (fun i => (v i).toInt) := by
    refine ⟨fun j => if hj : j.val < m then w ⟨j.val, hj⟩ else 0, fun i => ?_⟩
    have hc := hcoord i
    have hsum : ∑ j : Fin m, getS s0 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 * w j =
        pv * ∑ j : Fin k, (if hj : j.val < m then w ⟨j.val, hj⟩ else 0) * B_act j i := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin m, getS s0 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 * w j
          = ∑ j : Fin m, pv * (w j * B_act ⟨j.val, by omega⟩ i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPB0 j.val j.isLt i.val i.isLt]; ring
        _ = ∑ j : Fin k, pv * ((if hj : j.val < m then w ⟨j.val, hj⟩ else 0) * B_act j i) := by
            let f : Fin k → Int := fun j => pv * ((if hj : j.val < m then w ⟨j.val, hj⟩ else 0) * B_act j i)
            let g : Fin m → Fin k := fun j => ⟨j.val, by omega⟩
            have h1 : ∑ j : Fin m, pv * (w j * B_act (g j) i) = ∑ j : Fin m, f (g j) :=
              Finset.sum_congr rfl fun j _ => by dsimp only [f, g]; simp only [j.isLt, dite_true, Fin.eta]
            have h2 : ∑ j ∈ Finset.univ.image g, f j = ∑ j : Fin m, f (g j) :=
              Finset.sum_image fun _ _ _ _ hab => Fin.ext (by exact congrArg (fun x : Fin k => x.val) hab)
            have h3 : ∑ j ∈ Finset.univ.image g, f j = ∑ j : Fin k, f j :=
              Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
                simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
                have hnm : ¬j.val < m := fun hlt => hj ⟨j.val, hlt⟩ (Fin.ext rfl)
                dsimp only [f]; simp only [hnm, dite_false, zero_mul, mul_zero]
            exact h1.trans (h2.symm.trans h3)
    rw [hsum] at hc
    exact mul_left_cancel₀ hpv_ne hc
  have hlat : InLattice basis (fun i => (v i).toInt) := by
    obtain ⟨c, hc⟩ := hrow
    have hrows : ∀ j : Fin k, InLattice basis (B_act j) := inLattice_of_sameRowLat_row hB_lat
    choose coeff hcoeff using hrows
    refine ⟨fun t => ∑ j : Fin k, c j * coeff j t, fun i => ?_⟩
    rw [hc i]
    calc ∑ j : Fin k, c j * B_act j i
        = ∑ j : Fin k, c j * ∑ t : Fin k, basis i t * coeff j t := by
          refine Finset.sum_congr rfl fun j _ => by rw [hcoeff j i]
      _ = ∑ j : Fin k, ∑ t : Fin k, basis i t * (c j * coeff j t) := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, basis i t * (c j * coeff j t) := Finset.sum_comm
      _ = ∑ t : Fin k, basis i t * ∑ j : Fin k, c j * coeff j t := by
          refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  rw [hTsq] at hsq
  exact hermite_of_sqNorm_le_TSq hk1 hm1 hη0 hη1 hr hdet_ge1 hD_pos hD_hi hpref_le hnz hlat hsq

end Submission.Tower
