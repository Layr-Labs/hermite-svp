import Submission.StepLib
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace HermiteSVP.Dim2Mod

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option maxHeartbeats 1000000

def image : Image := ⟨[
  0x00853303#32, 0x01053383#32, 0x01853403#32, 0x02053483#32, 0x029306b3#32, 0x02740733#32,
  0x40e686b3#32, 0x06068063#32, 0x0006d463#32, 0x40d006b3#32, 0x00040737#32, 0x04d74863#32,
  0x02d36333#32, 0x00630733#32, 0x00e6d663#32, 0x40d30333#32, 0x0100006f#32, 0x00d70733#32,
  0x00075463#32, 0x00d30333#32, 0x02d46433#32, 0x00840733#32, 0x00e6d663#32, 0x40d40433#32,
  0x0100006f#32, 0x00d70733#32, 0x00075463#32, 0x00d40433#32, 0x00836733#32, 0x00071463#32,
  0x00068313#32, 0x0065b023#32, 0x0085b423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
], []⟩

def W_CLAIM : Nat := 39
def S_CLAIM : Nat := 3712
def GAMMA_NUM : Nat := 362039
def GAMMA_DEN : Nat := 1000

/-! ## Centered-Mod & Hermite Short Vector Math -/

theorem hermiteLengthBound_of_pow_rat {k a b : Nat} (hk : 0 < k) (hb : 0 < b) (B : Basis k) (v : Vector k)
    (hpow : (squaredNorm v) ^ k * ((b : Int) ^ (2 * k)) ≤ ((a : Int) ^ (2 * k)) * B.det ^ 2) :
    HermiteLengthBound a b B v := by
  unfold HermiteLengthBound
  have hsn_nn : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun i _ => sq_nonneg (v i) : (0 : Int) ≤ squaredNorm v)
  have hdet_nn : (0 : ℝ) ≤ |(B.det : ℝ)| := abs_nonneg _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hrhs_nn : (0 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_r : ((squaredNorm v : ℝ)) ^ k * ((b : ℝ) ^ (2 * k)) ≤ ((a : ℝ) ^ (2 * k)) * (B.det : ℝ) ^ 2 := by
    exact_mod_cast hpow
  have hdet_eq : (B.det : ℝ) ^ 2 = ((|(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k)) := by
    rw [← sq_abs, ← Real.rpow_natCast (|(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) (2 * k),
        ← Real.rpow_mul hdet_nn]
    have hexp : (k : ℝ)⁻¹ * ((2 * k : Nat) : ℝ) = 2 := by push_cast; field_simp
    rw [hexp, Real.rpow_two]
  have hdiv : ((squaredNorm v : ℝ)) ^ k ≤ (((a : ℝ) / (b : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    rw [mul_pow, div_pow, ← hdet_eq]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb_pos (2 * k))]
    exact hpow_r
  have hsq : ((squaredNorm v : ℝ)) ^ k ≤ ((((a : ℝ) / (b : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ 2) ^ k := by
    rwa [← pow_mul]
  exact le_of_pow_le_pow_left₀ (by omega) (sq_nonneg _) hsq

theorem centered_rem_spec (x A : Int) (hA : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    (∃ q : Int, r = x - q * A) ∧ 2 * |r| ≤ A ∧ -(262144 : Int) ≤ r ∧ r ≤ 262144 ∧ (r = 0 ↔ A ∣ x) := by
  dsimp only
  have hdiv : x.tdiv A * A + x.tmod A = x := by have h := Int.mul_tdiv_add_tmod x A; linarith
  have ⟨hlt2, hlt1⟩ := tmod_bounds (x := x) hA
  split_ifs with h1 h2
  · refine ⟨⟨x.tdiv A, by omega⟩, by rcases abs_cases (x.tmod A) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega, by omega, by omega, ?_⟩
    constructor
    · intro hr; exact ⟨x.tdiv A, by linarith⟩
    · intro ⟨q, hq⟩; have : A ∣ x.tmod A := ⟨q - x.tdiv A, by linarith⟩
      rcases this with ⟨c, hc⟩; have : c = 0 := by nlinarith
      rw [hc, this]; ring
  · refine ⟨⟨x.tdiv A - 1, by linarith⟩, by rcases abs_cases (x.tmod A + A) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega, by omega, by omega, ?_⟩
    constructor
    · intro hr; omega
    · intro ⟨q, hq⟩; have : A ∣ x.tmod A := ⟨q - x.tdiv A, by linarith⟩
      rcases this with ⟨c, hc⟩; have : c = 0 := by nlinarith
      have hz : x.tmod A = 0 := by rw [hc, this]; ring
      omega
  · refine ⟨⟨x.tdiv A + 1, by linarith⟩, by rcases abs_cases (x.tmod A - A) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega, by omega, by omega, ?_⟩
    constructor
    · intro hr; omega
    · intro ⟨q, hq⟩; have : A ∣ x.tmod A := ⟨q - x.tdiv A, by linarith⟩
      rcases this with ⟨c, hc⟩; have : c = 0 := by nlinarith
      have hz : x.tmod A = 0 := by rw [hc, this]; ring
      omega

theorem inLattice_mod_det2 (B : Basis 2) (q0 q1 : Int) :
    InLattice B (fun i : Fin 2 => if i.val = 0 then B 0 0 - q0 * |B.det| else B 1 0 - q1 * |B.det|) := by
  let sgn : Int := if 0 ≤ B.det then 1 else -1
  have hsgn : |B.det| = sgn * B.det := by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (by omega)]; ring
  refine ⟨fun j => (if j = 0 then 1 else 0) - sgn * (q0 * B.adjugate j 0 + q1 * B.adjugate j 1), fun i => ?_⟩
  have h0 := congrFun (congrFun (Matrix.mul_adjugate B) i) 0
  have h1 := congrFun (congrFun (Matrix.mul_adjugate B) i) 1
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h0 h1 ⊢
  fin_cases i <;> simp at h0 h1 ⊢
  · rw [hsgn]; linear_combination sgn * q0 * h0 + sgn * q1 * h1
  · rw [hsgn]; linear_combination sgn * q0 * h0 + sgn * q1 * h1

theorem inLattice_absDet_e0 (B : Basis 2) :
    InLattice B (fun i : Fin 2 => if i.val = 0 then |B.det| else 0) := by
  let sgn : Int := if 0 ≤ B.det then 1 else -1
  have hsgn : |B.det| = sgn * B.det := by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (by omega)]; ring
  refine ⟨fun j => sgn * B.adjugate j 0, fun i => ?_⟩
  have h0 := congrFun (congrFun (Matrix.mul_adjugate B) i) 0
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h0 ⊢
  fin_cases i <;> simp at h0 ⊢
  · rw [hsgn]; linear_combination -sgn * h0
  · linear_combination -sgn * h0

theorem col0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (fun i => B i ⟨0, hk⟩) :=
  ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => by simp [mul_ite]⟩

theorem col0_ne_zero {k : Nat} (hk : 0 < k) (B : Basis k) (hdet : B.det ≠ 0) :
    (fun i => B i ⟨0, hk⟩) ≠ 0 :=
  fun hz => hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hz i))

theorem k1_short (B : Basis 1) (hdet : B.det ≠ 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B,
    hermiteLengthBound_of_pow_rat (by omega) (by decide) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 1 => B i ⟨0, by omega⟩) = B 0 0 ^ 2 := by simp [squaredNorm]
  have hd : B.det = B 0 0 := Matrix.det_fin_one B
  rw [hsn, hd, pow_one]; unfold GAMMA_NUM GAMMA_DEN; push_cast; nlinarith [sq_nonneg (B 0 0)]

theorem k2_largeDet_short (B : Basis 2) (hdet : B.det ≠ 0)
    (ha : -(131071 : Int) ≤ B 0 0 ∧ B 0 0 ≤ 131071)
    (hb : -(131071 : Int) ≤ B 1 0 ∧ B 1 0 ≤ 131071)
    (hlarge : 262145 ≤ |B.det|) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B,
    hermiteLengthBound_of_pow_rat (by omega) (by decide) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 2 => B i 0) = B 0 0 ^ 2 + B 1 0 ^ 2 := by
    simp [squaredNorm, Fin.sum_univ_two]
  have hsn_le : squaredNorm (fun i : Fin 2 => B i 0) ≤ 2 * (131071 : Int) ^ 2 := by rw [hsn]; nlinarith
  have hsn_nn : (0 : Int) ≤ squaredNorm (fun i : Fin 2 => B i 0) := by rw [hsn]; positivity
  have hsn2 : (squaredNorm (fun i : Fin 2 => B i 0)) ^ 2 ≤ (2 * (131071 : Int) ^ 2) ^ 2 := pow_le_pow_left₀ hsn_nn hsn_le 2
  have hdet2 : (262145 : Int) ^ 2 ≤ B.det ^ 2 := by rw [← sq_abs B.det]; exact pow_le_pow_left₀ (by norm_num) hlarge 2
  change (squaredNorm (fun i : Fin 2 => B i 0)) ^ 2 * _ ≤ _
  unfold GAMMA_NUM GAMMA_DEN; push_cast; nlinarith

theorem k2_mod_short (B : Basis 2) (r0 r1 q0 q1 : Int)
    (hr0 : r0 = B 0 0 - q0 * |B.det|) (hr1 : r1 = B 1 0 - q1 * |B.det|)
    (hb0 : 2 * |r0| ≤ |B.det|) (hb1 : 2 * |r1| ≤ |B.det|)
    (hsmall : |B.det| ≤ 262144) (hnz : r0 ≠ 0 ∨ r1 ≠ 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i : Fin 2 => if i.val = 0 then r0 else r1) := by
  refine ⟨?_, ?_, hermiteLengthBound_of_pow_rat (by omega) (by decide) B _ ?_⟩
  · intro hz; have h0 := congrFun hz 0; have h1 := congrFun hz 1; simp at h0 h1
    exact hnz.elim (fun h => h h0) (fun h => h h1)
  · simpa [hr0, hr1] using inLattice_mod_det2 B q0 q1
  · have hsn : squaredNorm (fun i : Fin 2 => if i.val = 0 then r0 else r1) = r0 ^ 2 + r1 ^ 2 := by
      simp [squaredNorm, Fin.sum_univ_two]
    have h4r0 : 4 * r0 ^ 2 ≤ B.det ^ 2 := by have := pow_le_pow_left₀ (by positivity) hb0 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h4r1 : 4 * r1 ^ 2 ≤ B.det ^ 2 := by have := pow_le_pow_left₀ (by positivity) hb1 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h2sn : 2 * squaredNorm (fun i : Fin 2 => if i.val = 0 then r0 else r1) ≤ B.det ^ 2 := by rw [hsn]; linarith
    have hsn_nn : (0 : Int) ≤ squaredNorm (fun i : Fin 2 => if i.val = 0 then r0 else r1) := by rw [hsn]; positivity
    have h4sn2 : 4 * (squaredNorm (fun i : Fin 2 => if i.val = 0 then r0 else r1)) ^ 2 ≤ (B.det ^ 2) ^ 2 := by nlinarith
    have hd2 : B.det ^ 2 ≤ 262144 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    unfold GAMMA_NUM GAMMA_DEN; push_cast; nlinarith [sq_nonneg B.det]

theorem k2_rescue_short (B : Basis 2) (hdet : B.det ≠ 0)
    (ha : -(131071 : Int) ≤ B 0 0 ∧ B 0 0 ≤ 131071)
    (hb : -(131071 : Int) ≤ B 1 0 ∧ B 1 0 ≤ 131071)
    (hdiv0 : |B.det| ∣ B 0 0) (hdiv1 : |B.det| ∣ B 1 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i : Fin 2 => if i.val = 0 then |B.det| else 0) := by
  have hAle : |B.det| ≤ 131071 := by
    rcases hdiv0 with ⟨c0, hc0⟩; rcases hdiv1 with ⟨c1, hc1⟩
    have hApos : 0 < |B.det| := abs_pos.mpr hdet
    by_cases h0 : c0 ≠ 0
    · have hc : 1 ≤ |c0| := by rcases abs_cases c0 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hmul : |B.det| ≤ abs (|B.det| * c0) := by rw [abs_mul, abs_abs]; nlinarith
      rw [← hc0] at hmul
      exact hmul.trans (abs_le.mpr ha)
    · push_neg at h0
      have h1 : c1 ≠ 0 := by
        intro h1; apply col0_ne_zero (by omega) B hdet; funext i; fin_cases i
        · simp [hc0, h0]
        · simp [hc1, h1]
      have hc : 1 ≤ |c1| := by rcases abs_cases c1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hmul : |B.det| ≤ abs (|B.det| * c1) := by rw [abs_mul, abs_abs]; nlinarith
      rw [← hc1] at hmul
      exact hmul.trans (abs_le.mpr hb)
  refine ⟨?_, inLattice_absDet_e0 B, hermiteLengthBound_of_pow_rat (by omega) (by decide) B _ ?_⟩
  · intro hz; have h0 := congrFun hz 0; simp at h0; exact hdet h0
  · have hsn : squaredNorm (fun i : Fin 2 => if i.val = 0 then |B.det| else 0) = B.det ^ 2 := by
      simp [squaredNorm, Fin.sum_univ_two, sq_abs]
    rw [hsn]
    have hd2 : B.det ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAle 2
    unfold GAMMA_NUM GAMMA_DEN; push_cast; nlinarith [sq_nonneg B.det]

/-! ## Memory Layout & Permission Lemmas -/

theorem inputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) : inputLimbs p = 1 := by
  interval_cases p <;> decide

theorem outputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
  interval_cases p <;> decide

theorem entries_bound {p k : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) {B : Basis k}
    (input : RiscvDimensionInput p B) (i j : Fin k) :
    -(131071 : Int) ≤ B i j ∧ B i j ≤ 131071 := by
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> decide
  have hlt := input.2 i j; rw [hbits] at hlt
  have habs : (B i j).natAbs ≤ 131071 := by omega
  omega

theorem initial_entry {p k : Nat} (hp0 : 0 < p) (hk : k ≤ p) (hp2 : p ≤ 2)
    (B : Basis k) (i j : Fin k) :
    (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1))) =
    BitVec.ofInt 64 (B i j) := by
  have iw := inputLimbs_eq_one hp0 hp2
  have h := dimensionInitial_limb (by omega : p ≤ 1024) hk image B S_CLAIM GAMMA_NUM GAMMA_DEN i j 0 (by omega)
  simpa only [iw, Nat.mul_one, Nat.add_zero, signedLimb] using h

theorem initial_mem_ge_out {p k : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (B : Basis k) (off : Nat) (hge : 8 * (1 + k * k) ≤ off) (hlt : off < 1000) :
    (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + off)) = 0#64 := by
  have iw := inputLimbs_eq_one hp0 hp2
  have haddr_lt : DIMENSION_INPUT_BASE + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  have hdb : dataBase image = 2 ^ 64 := by rfl
  have hob : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  change (if _ then _ else if _ then _ else 0#64) = 0#64
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt, hob, hdb]
  rw [if_neg (by omega), if_neg (by omega)]

theorem permits_any_k1 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) (off : Nat)
    (hcases : off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32) (store : Bool) :
    (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + off)).toNat 8 store = true := by
  have iw := inputLimbs_eq_one hp0 hp2; have ow := outputLimbs_eq_one hp0 hp2
  have hlt : DIMENSION_INPUT_BASE + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hfix : fixedSpaceBits p 1 image GAMMA_NUM GAMMA_DEN = 3456 := by
    simp [fixedSpaceBits, inputBytes, outputBytes, iw, ow, Image.byteSize, image, WORD_BITS]
  rcases hcases with rfl | rfl | rfl | rfl
  · have h : regionContains (DIMENSION_INPUT_BASE, inputBytes p 1) (DIMENSION_INPUT_BASE + 8) 8 = true := by
      simp [regionContains, inputBytes, iw]
    simp [MemoryRegions.permits, dimensionRegions, h]
  · have h : regionContains (riscvDimensionOutputBase p 1, outputBytes p 1 GAMMA_NUM GAMMA_DEN) (DIMENSION_INPUT_BASE + 16) 8 = true := by
      simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
    simp [MemoryRegions.permits, dimensionRegions, h]
  · have h : regionContains (riscvDimensionOutputBase p 1 + outputBytes p 1 GAMMA_NUM GAMMA_DEN,
        (S_CLAIM - fixedSpaceBits p 1 image GAMMA_NUM GAMMA_DEN) / 8) (DIMENSION_INPUT_BASE + 24) 8 = true := by
      simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, hfix, S_CLAIM]
    simp [MemoryRegions.permits, dimensionRegions, h]
  · have h : regionContains (riscvDimensionOutputBase p 1 + outputBytes p 1 GAMMA_NUM GAMMA_DEN,
        (S_CLAIM - fixedSpaceBits p 1 image GAMMA_NUM GAMMA_DEN) / 8) (DIMENSION_INPUT_BASE + 32) 8 = true := by
      simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, hfix, S_CLAIM]
    simp [MemoryRegions.permits, dimensionRegions, h]

theorem permits_in_k2 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) (off : Nat) (h1 : 8 ≤ off) (h2 : off + 8 ≤ 40) :
    (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + off)).toNat 8 false = true := by
  have iw := inputLimbs_eq_one hp0 hp2
  have hlt : DIMENSION_INPUT_BASE + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h : regionContains (DIMENSION_INPUT_BASE, inputBytes p 2) (DIMENSION_INPUT_BASE + off) 8 = true := by
    simp [regionContains, inputBytes, iw]; omega
  simp [MemoryRegions.permits, dimensionRegions, h]

theorem permits_out_k2 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) (off : Nat) (h2 : off + 8 ≤ 16) :
    (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40 + off)).toNat 8 true = true := by
  have iw := inputLimbs_eq_one hp0 hp2; have ow := outputLimbs_eq_one hp0 hp2
  have hlt : DIMENSION_INPUT_BASE + 40 + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h : regionContains (riscvDimensionOutputBase p 2, outputBytes p 2 GAMMA_NUM GAMMA_DEN) (DIMENSION_INPUT_BASE + 40 + off) 8 = true := by
    simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
  simp [MemoryRegions.permits, dimensionRegions, h]

theorem accessValid_word {addr : Nat} (h1 : addr + 8 ≤ MEMORY_BYTES) (h2 : addr % 8 = 0) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at h1; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  simp [accessValid, rangeValid, hnat, h1, h2]

/-! ## Execution Proofs: EMIT tails, Centered-Mod Blocks, k = 1, k = 2 -/

theorem emit_tail_k1 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) (B : Basis 1)
    {steps cyc : Nat} {rf : RF} {m : Word → Word}
    (h : Reaches (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 31 steps cyc rf m)
    (h11 : rf.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))
    (hfuel : steps + 5 ≤ W_CLAIM) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) = rf.r6 ∧
      res.cycles = cyc + 5 := by
  have h1 := step_SD (rs1 := .x11) (rs2 := .x6) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))
    h (by decide) rfl
    (by change rf.r11 + 0#64 = _; rw [h11, BitVec.add_zero])
    (permits_any_k1 hp0 hp2 16 (by omega) true)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have h2 := step_SD (rs1 := .x11) (rs2 := .x8) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24))
    h1 (by decide) rfl
    (by change rf.r11 + 8#64 = _; rw [h11, ← BitVec.ofNat_add])
    (permits_any_k1 hp0 hp2 24 (by omega) true)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have h3 := step_ADDI (rd := .x5) (rs1 := .x0) (imm := 1#12) (v := 1#64) h2 (by decide) rfl rfl
  have h4 := step_ADDI (rd := .x10) (rs1 := .x0) (imm := 0#12) (v := 0#64) h3 (by decide) rfl rfl
  obtain ⟨hex, hmem, hcyc⟩ := halt_ECALL h4 (by decide) rfl rfl rfl (by omega)
  have hne : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24) := by
    unfold DIMENSION_INPUT_BASE; decide
  refine ⟨hex, ?_, hcyc⟩
  rw [hmem]; simp [hne]; rfl

theorem emit_tail_k2 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) (B : Basis 2)
    {steps cyc : Nat} {rf : RF} {m : Word → Word}
    (h : Reaches (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 31 steps cyc rf m)
    (h11 : rf.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40))
    (hfuel : steps + 5 ≤ W_CLAIM) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40)) = rf.r6 ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48)) = rf.r8 ∧
      res.cycles = cyc + 5 := by
  have h1 := step_SD (rs1 := .x11) (rs2 := .x6) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40))
    h (by decide) rfl
    (by change rf.r11 + 0#64 = _; rw [h11, BitVec.add_zero])
    (by simpa using permits_out_k2 hp0 hp2 0 (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have h2 := step_SD (rs1 := .x11) (rs2 := .x8) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48))
    h1 (by decide) rfl
    (by change rf.r11 + 8#64 = _; rw [h11, ← BitVec.ofNat_add])
    (by simpa [Nat.add_assoc] using permits_out_k2 hp0 hp2 8 (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have h3 := step_ADDI (rd := .x5) (rs1 := .x0) (imm := 1#12) (v := 1#64) h2 (by decide) rfl rfl
  have h4 := step_ADDI (rd := .x10) (rs1 := .x0) (imm := 0#12) (v := 0#64) h3 (by decide) rfl rfl
  obtain ⟨hex, hmem, hcyc⟩ := halt_ECALL h4 (by decide) rfl rfl rfl (by omega)
  have hne : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48) := by
    unfold DIMENSION_INPUT_BASE; decide
  refine ⟨hex, ?_, ?_, hcyc⟩
  · rw [hmem]; simp [hne]; rfl
  · rw [hmem]; simp; rfl

theorem centered_block_r0 {regions s0 steps cyc rf m} {x A : Int}
    (h : Reaches regions image s0 12 steps cyc rf m)
    (hx : rf.r6 = BitVec.ofInt 64 x) (hA : rf.r13 = BitVec.ofInt 64 A)
    (hx_b : -(131071 : Int) ≤ x ∧ x ≤ 131071) (hA_pos : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    ∃ steps' cyc' rf', steps' ≤ steps + 6 ∧ cyc' ≤ cyc + 9 ∧ (r = 0 → cyc' ≤ cyc + 8) ∧
      rf'.r6 = BitVec.ofInt 64 r ∧ rf'.r8 = rf.r8 ∧ rf'.r11 = rf.r11 ∧ rf'.r13 = rf.r13 ∧
      Reaches regions image s0 20 steps' cyc' rf' m := by
  dsimp only
  set r0 := x.tmod A
  have ⟨hr0_2, hr0_1⟩ := tmod_bounds (x := x) hA_pos
  have h12 := step_REM (rd := .x6) (rs1 := .x6) (rs2 := .x13) (v := BitVec.ofInt 64 r0)
    h (by decide) rfl (by change rv64_rem rf.r6 rf.r13 = _; rw [hx, hA]; exact rv64_rem_ofInt (by omega) (by omega) hA_pos (by omega))
  have h13 := step_ADD (rd := .x14) (rs1 := .x6) (rs2 := .x6) (v := BitVec.ofInt 64 (2 * r0))
    h12 (by decide) rfl (by change BitVec.ofInt 64 r0 + BitVec.ofInt 64 r0 = _; rw [ofInt_add]; congr 1; ring)
  by_cases h1 : A ≥ 2 * r0
  · rw [if_pos h1]
    have hge1 : ¬ (BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h14 := step_BGE_taken (rs1 := .x13) (rs2 := .x14) (target := 17)
      h13 (by decide) rfl (by change ¬ (BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true); rw [hA]; exact hge1) (by decide)
    have h17 := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x13) (v := BitVec.ofInt 64 (2 * r0 + A))
      h14 (by decide) rfl (by change BitVec.ofInt 64 (2 * r0) + rf.r13 = _; rw [hA, ofInt_add])
    by_cases h2 : 2 * r0 + A ≥ 0
    · rw [if_pos h2]
      have hge2 : ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h18 := step_BGE_taken (rs1 := .x14) (rs2 := .x0) (target := 20)
        h17 (by decide) rfl hge2 (by decide)
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h18⟩ <;> first | omega | (intro _; omega) | rfl
    · rw [if_neg h2]
      have hlt2 : BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h18 := step_BGE_not_taken (rs1 := .x14) (rs2 := .x0) h17 (by decide) rfl hlt2
      have h19 := step_ADD (rd := .x6) (rs1 := .x6) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 + A))
        h18 (by decide) rfl (by change BitVec.ofInt 64 r0 + rf.r13 = _; rw [hA, ofInt_add])
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h19⟩ <;> first | omega | (intro hz; omega) | rfl
  · rw [if_neg h1]
    have hlt1 : BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h14 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x14)
      h13 (by decide) rfl (by change BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true; rw [hA]; exact hlt1)
    have h15 := step_SUB (rd := .x6) (rs1 := .x6) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 - A))
      h14 (by decide) rfl (by change BitVec.ofInt 64 r0 - rf.r13 = _; rw [hA, ofInt_sub])
    have h16 := step_JAL_x0 (target := 20) h15 (by decide) rfl (by decide)
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h16⟩ <;> first | omega | (intro _; omega) | rfl

theorem centered_block_r1 {regions s0 steps cyc rf m} {x A : Int}
    (h : Reaches regions image s0 20 steps cyc rf m)
    (hx : rf.r8 = BitVec.ofInt 64 x) (hA : rf.r13 = BitVec.ofInt 64 A)
    (hx_b : -(131071 : Int) ≤ x ∧ x ≤ 131071) (hA_pos : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    ∃ steps' cyc' rf', steps' ≤ steps + 6 ∧ cyc' ≤ cyc + 9 ∧ (r = 0 → cyc' ≤ cyc + 8) ∧
      rf'.r6 = rf.r6 ∧ rf'.r8 = BitVec.ofInt 64 r ∧ rf'.r11 = rf.r11 ∧ rf'.r13 = rf.r13 ∧
      Reaches regions image s0 28 steps' cyc' rf' m := by
  dsimp only
  set r0 := x.tmod A
  have ⟨hr0_2, hr0_1⟩ := tmod_bounds (x := x) hA_pos
  have h20 := step_REM (rd := .x8) (rs1 := .x8) (rs2 := .x13) (v := BitVec.ofInt 64 r0)
    h (by decide) rfl (by change rv64_rem rf.r8 rf.r13 = _; rw [hx, hA]; exact rv64_rem_ofInt (by omega) (by omega) hA_pos (by omega))
  have h21 := step_ADD (rd := .x14) (rs1 := .x8) (rs2 := .x8) (v := BitVec.ofInt 64 (2 * r0))
    h20 (by decide) rfl (by change BitVec.ofInt 64 r0 + BitVec.ofInt 64 r0 = _; rw [ofInt_add]; congr 1; ring)
  by_cases h1 : A ≥ 2 * r0
  · rw [if_pos h1]
    have hge1 : ¬ (BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h22 := step_BGE_taken (rs1 := .x13) (rs2 := .x14) (target := 25)
      h21 (by decide) rfl (by change ¬ (BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true); rw [hA]; exact hge1) (by decide)
    have h25 := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x13) (v := BitVec.ofInt 64 (2 * r0 + A))
      h22 (by decide) rfl (by change BitVec.ofInt 64 (2 * r0) + rf.r13 = _; rw [hA, ofInt_add])
    by_cases h2 : 2 * r0 + A ≥ 0
    · rw [if_pos h2]
      have hge2 : ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h26 := step_BGE_taken (rs1 := .x14) (rs2 := .x0) (target := 28)
        h25 (by decide) rfl hge2 (by decide)
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h26⟩ <;> first | omega | (intro _; omega) | rfl
    · rw [if_neg h2]
      have hlt2 : BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h26 := step_BGE_not_taken (rs1 := .x14) (rs2 := .x0) h25 (by decide) rfl hlt2
      have h27 := step_ADD (rd := .x8) (rs1 := .x8) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 + A))
        h26 (by decide) rfl (by change BitVec.ofInt 64 r0 + rf.r13 = _; rw [hA, ofInt_add])
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h27⟩ <;> first | omega | (intro hz; omega) | rfl
  · rw [if_neg h1]
    have hlt1 : BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h22 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x14)
      h21 (by decide) rfl (by change BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true; rw [hA]; exact hlt1)
    have h23 := step_SUB (rd := .x8) (rs1 := .x8) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 - A))
      h22 (by decide) rfl (by change BitVec.ofInt 64 r0 - rf.r13 = _; rw [hA, ofInt_sub])
    have h24 := step_JAL_x0 (target := 28) h23 (by decide) rfl (by decide)
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h24⟩ <;> first | omega | (intro _; omega) | rfl

theorem run_k1 {p : Nat} (hp0 : 0 < p) (hkp : 1 ≤ p) (hp2 : p ≤ 2) (B : Basis 1) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp2; have ow := outputLimbs_eq_one hp0 hp2
  have h10_eq : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have h0 : Reaches reg image s0 0 0 0 (RF.ofState s0) s0.getMem := reaches_init reg image s0 rfl
  have h1 := step_LD (rd := .x6) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (v := BitVec.ofInt 64 (B 0 0)) h0 (by decide) rfl
    (by change s0.getReg .x10 + 8#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_any_k1 hp0 hp2 8 (by omega) false)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp2 B 0 0)
  have h2 := step_LD (rd := .x7) (rs1 := .x10) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))
    (v := 0#64) h1 (by decide) rfl
    (by change s0.getReg .x10 + 16#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_any_k1 hp0 hp2 16 (by omega) false)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_mem_ge_out hp0 hp2 B 16 (by omega) (by omega))
  have h3 := step_LD (rd := .x8) (rs1 := .x10) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24))
    (v := 0#64) h2 (by decide) rfl
    (by change s0.getReg .x10 + 24#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_any_k1 hp0 hp2 24 (by omega) false)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_mem_ge_out hp0 hp2 B 24 (by omega) (by omega))
  have h4 := step_LD (rd := .x9) (rs1 := .x10) (off := 32#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32))
    (v := 0#64) h3 (by decide) rfl
    (by change s0.getReg .x10 + 32#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_any_k1 hp0 hp2 32 (by omega) false)
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_mem_ge_out hp0 hp2 B 32 (by omega) (by omega))
  have h5 := step_MUL (rd := .x13) (rs1 := .x6) (rs2 := .x9) (v := 0#64) h4 (by decide) rfl
    (by change BitVec.ofInt 64 (B 0 0) * 0#64 = 0#64; simp)
  have h6 := step_MUL (rd := .x14) (rs1 := .x8) (rs2 := .x7) (v := 0#64) h5 (by decide) rfl rfl
  have h7 := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x14) (v := 0#64) h6 (by decide) rfl (by change 0#64 - 0#64 = 0#64; rfl)
  have h8 := step_BEQ_taken (rs1 := .x13) (rs2 := .x0) (target := 31) h7 (by decide) rfl rfl (by decide)
  obtain ⟨hex, hm0, hcyc⟩ := emit_tail_k1 hp0 hp2 B h8 h11_eq (by decide)
  refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
  have hout : riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = fun i => B i ⟨0, by omega⟩ := by
    funext i; fin_cases i
    have hb := entries_bound hp0 hp2 input 0 0
    simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw]
    change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))).toInt = B 0 0
    rw [hm0]; exact toInt_ofInt_small (by omega) (by omega)
  rw [hout]; exact k1_short B input.1

theorem run_k2 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp2 : p ≤ 2) (B : Basis 2) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp2; have ow := outputLimbs_eq_one hp0 hp2
  have h10_eq : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have ha := entries_bound hp0 hp2 input 0 0
  have hc := entries_bound hp0 hp2 input 0 1
  have hb := entries_bound hp0 hp2 input 1 0
  have hd := entries_bound hp0 hp2 input 1 1
  have hdet_eq : B.det = B 0 0 * B 1 1 - B 1 0 * B 0 1 := by rw [Matrix.det_fin_two]; ring
  have hdet_b : -(2 ^ 36 : Int) ≤ B.det ∧ B.det ≤ 2 ^ 36 := by rw [hdet_eq]; constructor <;> nlinarith
  have habs_b : |B.det| ≤ 2 ^ 36 := abs_le.mpr hdet_b
  have h0 : Reaches reg image s0 0 0 0 (RF.ofState s0) s0.getMem := reaches_init reg image s0 rfl
  have h1 := step_LD (rd := .x6) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (v := BitVec.ofInt 64 (B 0 0)) h0 (by decide) rfl
    (by change s0.getReg .x10 + 8#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in_k2 hp0 hp2 8 (by omega) (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp2 B 0 0)
  have h2 := step_LD (rd := .x7) (rs1 := .x10) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))
    (v := BitVec.ofInt 64 (B 0 1)) h1 (by decide) rfl
    (by change s0.getReg .x10 + 16#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in_k2 hp0 hp2 16 (by omega) (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp2 B 0 1)
  have h3 := step_LD (rd := .x8) (rs1 := .x10) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24))
    (v := BitVec.ofInt 64 (B 1 0)) h2 (by decide) rfl
    (by change s0.getReg .x10 + 24#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in_k2 hp0 hp2 24 (by omega) (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp2 B 1 0)
  have h4 := step_LD (rd := .x9) (rs1 := .x10) (off := 32#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32))
    (v := BitVec.ofInt 64 (B 1 1)) h3 (by decide) rfl
    (by change s0.getReg .x10 + 32#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in_k2 hp0 hp2 32 (by omega) (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp2 B 1 1)
  have h5 := step_MUL (rd := .x13) (rs1 := .x6) (rs2 := .x9) (v := BitVec.ofInt 64 (B 0 0 * B 1 1))
    h4 (by decide) rfl (ofInt_mul (B 0 0) (B 1 1))
  have h6 := step_MUL (rd := .x14) (rs1 := .x8) (rs2 := .x7) (v := BitVec.ofInt 64 (B 1 0 * B 0 1))
    h5 (by decide) rfl (ofInt_mul (B 1 0) (B 0 1))
  have h7 := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofInt 64 B.det)
    h6 (by decide) rfl (by rw [hdet_eq]; exact ofInt_sub _ _)
  have hdet_ne0 : BitVec.ofInt 64 B.det ≠ 0#64 := fun h => input.1 ((ofInt_eq_zero_iff (by omega) (by omega)).mp h)
  have h8 := step_BEQ_not_taken (rs1 := .x13) (rs2 := .x0) h7 (by decide) rfl hdet_ne0
  have h10_ex : ∃ steps cyc rf10, steps ≤ 10 ∧ cyc ≤ 12 ∧
      rf10.r6 = BitVec.ofInt 64 (B 0 0) ∧ rf10.r8 = BitVec.ofInt 64 (B 1 0) ∧
      rf10.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) ∧ rf10.r13 = BitVec.ofInt 64 |B.det| ∧
      Reaches reg image s0 10 steps cyc rf10 s0.getMem := by
    by_cases hpos : 0 ≤ B.det
    · have hge : ¬ (BitVec.slt (BitVec.ofInt 64 B.det) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 B.det) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h9 := step_BGE_taken (rs1 := .x13) (rs2 := .x0) (target := 10) h8 (by decide) rfl hge (by decide)
      exact ⟨9, 11, _, by omega, by omega, rfl, rfl, h11_eq, by rw [abs_of_nonneg hpos]; rfl, h9⟩
    · have hlt : BitVec.slt (BitVec.ofInt 64 B.det) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 B.det) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h9 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x0) h8 (by decide) rfl hlt
      have h10 := step_SUB (rd := .x13) (rs1 := .x0) (rs2 := .x13) (v := BitVec.ofInt 64 |B.det|)
        h9 (by decide) rfl (by change BitVec.ofInt 64 0 - BitVec.ofInt 64 B.det = _; rw [ofInt_sub, abs_of_neg (by omega)]; congr 1; omega)
      exact ⟨10, 12, _, by omega, by omega, rfl, rfl, h11_eq, rfl, h10⟩
  obtain ⟨st10, cy10, rf10, hst10, hcy10, hr6_10, hr8_10, hr11_10, hr13_10, h10⟩ := h10_ex
  have h11 := step_LUI (rd := .x14) (imm := 64#20) (v := BitVec.ofInt 64 262144) h10 (by decide) rfl (by decide)
  have decode2 : ∀ (s : State) (v0 v1 : Int),
      -(2 ^ 62 : Int) ≤ v0 → v0 ≤ 2 ^ 62 → -(2 ^ 62 : Int) ≤ v1 → v1 ≤ 2 ^ 62 →
      s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40)) = BitVec.ofInt 64 v0 →
      s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48)) = BitVec.ofInt 64 v1 →
      riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN s = fun i : Fin 2 => if i.val = 0 then v0 else v1 := by
    intro s v0 v1 hv0l hv0h hv1l hv1h hm0 hm1
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, ↓reduceIte]
      change (s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40))).toInt = v0
      rw [hm0]; exact toInt_ofInt_small hv0l hv0h
    · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      change (s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48))).toInt = v1
      rw [hm1]; exact toInt_ofInt_small hv1l hv1h
  by_cases hlarge : 262144 < |B.det|
  · have hlt : BitVec.slt (BitVec.ofInt 64 262144) (BitVec.ofInt 64 |B.det|) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; exact hlarge
    have h12 := step_BLT_taken (rs1 := .x14) (rs2 := .x13) (target := 31) h11 (by decide) rfl
      (by change BitVec.slt (BitVec.ofInt 64 262144) rf10.r13 = true; rw [hr13_10]; exact hlt) (by decide)
    obtain ⟨hex, hm0, hm1, hcyc⟩ := emit_tail_k2 hp0 hp2 B h12 hr11_10 (by unfold W_CLAIM; omega)
    refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    rw [decode2 _ (B 0 0) (B 1 0) (by omega) (by omega) (by omega) (by omega) (hm0.trans hr6_10) (hm1.trans hr8_10)]
    have hfun : (fun i : Fin 2 => if i.val = 0 then B 0 0 else B 1 0) = (fun i => B i ⟨0, by omega⟩) := by
      funext i; fin_cases i <;> rfl
    rw [hfun]; exact k2_largeDet_short B input.1 ha hb (by omega)
  · have hsmall : |B.det| ≤ 262144 := by omega
    have hApos : 0 < |B.det| := abs_pos.mpr input.1
    have hge : ¬ (BitVec.slt (BitVec.ofInt 64 262144) (BitVec.ofInt 64 |B.det|) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h12 := step_BLT_not_taken (rs1 := .x14) (rs2 := .x13) h11 (by decide) rfl
      (by change ¬ (BitVec.slt (BitVec.ofInt 64 262144) rf10.r13 = true); rw [hr13_10]; exact hge)
    obtain ⟨st20, cy20, rf20, hst20, hcy20, hcy20_z, hr6_20, hr8_20, hr11_20, hr13_20, h20⟩ :=
      centered_block_r0 h12 hr6_10 hr13_10 ha hApos hsmall
    obtain ⟨st28, cy28, rf28, hst28, hcy28, hcy28_z, hr6_28, hr8_28, hr11_28, hr13_28, h28⟩ :=
      centered_block_r1 h20 (hr8_20.trans hr8_10) (hr13_20.trans hr13_10) hb hApos hsmall
    set r0 := if |B.det| ≥ 2 * ((B 0 0).tmod |B.det|) then
        (if 2 * ((B 0 0).tmod |B.det|) + |B.det| ≥ 0 then (B 0 0).tmod |B.det| else (B 0 0).tmod |B.det| + |B.det|)
      else (B 0 0).tmod |B.det| - |B.det|
    set r1 := if |B.det| ≥ 2 * ((B 1 0).tmod |B.det|) then
        (if 2 * ((B 1 0).tmod |B.det|) + |B.det| ≥ 0 then (B 1 0).tmod |B.det| else (B 1 0).tmod |B.det| + |B.det|)
      else (B 1 0).tmod |B.det| - |B.det|
    obtain ⟨⟨q0, hq0⟩, hb0, hr0_lo, hr0_hi, hdiv0⟩ := centered_rem_spec (B 0 0) |B.det| hApos hsmall
    obtain ⟨⟨q1, hq1⟩, hb1, hr1_lo, hr1_hi, hdiv1⟩ := centered_rem_spec (B 1 0) |B.det| hApos hsmall
    have hr6_28' : rf28.r6 = BitVec.ofInt 64 r0 := hr6_28.trans hr6_20
    have hr11_28' : rf28.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) := hr11_28.trans (hr11_20.trans hr11_10)
    have hr13_28' : rf28.r13 = BitVec.ofInt 64 |B.det| := hr13_28.trans (hr13_20.trans hr13_10)
    have h29 := step_OR (rd := .x14) (rs1 := .x6) (rs2 := .x8) (v := (BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1))
      h28 (by decide) rfl (by change (rf28.r6 ||| rf28.r8) = _; rw [hr6_28', hr8_28])
    by_cases hnz : r0 ≠ 0 ∨ r1 ≠ 0
    · have hor_ne : (BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) ≠ 0#64 := by
        intro h; obtain ⟨hz0, hz1⟩ := (or_eq_zero_iff _ _).mp h
        exact hnz.elim (fun h => h ((ofInt_eq_zero_iff (by omega) (by omega)).mp hz0))
                       (fun h => h ((ofInt_eq_zero_iff (by omega) (by omega)).mp hz1))
      have h31 := step_BNE_taken (rs1 := .x14) (rs2 := .x0) (target := 31) h29 (by decide) rfl hor_ne (by decide)
      obtain ⟨hex, hm0, hm1, hcyc⟩ := emit_tail_k2 hp0 hp2 B h31 hr11_28' (by unfold W_CLAIM; omega)
      refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
      rw [decode2 _ r0 r1 (by omega) (by omega) (by omega) (by omega) (hm0.trans hr6_28') (hm1.trans hr8_28)]
      exact k2_mod_short B r0 r1 q0 q1 hq0 hq1 hb0 hb1 hsmall hnz
    · push_neg at hnz; obtain ⟨hz0, hz1⟩ := hnz
      have hor_eq : (BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) = 0#64 := by rw [hz0, hz1]; rfl
      have h30 := step_BNE_not_taken (rs1 := .x14) (rs2 := .x0) h29 (by decide) rfl hor_eq
      have h31 := step_ADDI (rd := .x6) (rs1 := .x13) (imm := 0#12) (v := BitVec.ofInt 64 |B.det|) h30 (by decide) rfl
        (by change rf28.r13 + 0#64 = _; rw [hr13_28', BitVec.add_zero])
      obtain ⟨hex, hm0, hm1, hcyc⟩ := emit_tail_k2 hp0 hp2 B h31 hr11_28' (by unfold W_CLAIM; omega)
      have _ := hcy20_z hz0; have _ := hcy28_z hz1
      refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
      rw [decode2 _ |B.det| 0 (by omega) (by omega) (by omega) (by omega) hm0 (by rw [hm1]; change rf28.r8 = _; rw [hr8_28, hz1])]
      exact k2_rescue_short B input.1 ha hb (hdiv0.mp hz0) (hdiv1.mp hz1)

end HermiteSVP.Dim2Mod
