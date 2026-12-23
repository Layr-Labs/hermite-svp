import Submission.StepLib
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace HermiteSVP.Dim3Mod

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option maxHeartbeats 2000000

def image : Image := ⟨[
  0xffd60093#32, 0x0e009c63#32, 0x00853083#32, 0x01053103#32, 0x01853183#32, 0x02053203#32,
  0x02853283#32, 0x03053303#32, 0x03853383#32, 0x04053403#32, 0x04853483#32, 0x029286b3#32,
  0x02830f33#32, 0x41e686b3#32, 0x02d086b3#32, 0x02920f33#32, 0x02730fb3#32, 0x41ff0f33#32,
  0x03e10f33#32, 0x41e686b3#32, 0x02820f33#32, 0x02728fb3#32, 0x41ff0f33#32, 0x03e18f33#32,
  0x01e686b3#32, 0x0006d463#32, 0x40d006b3#32, 0x00040737#32, 0x06d74a63#32, 0x02d0e0b3#32,
  0x00108733#32, 0x00e6d663#32, 0x40d080b3#32, 0x0100006f#32, 0x00d70733#32, 0x00075463#32,
  0x00d080b3#32, 0x02d26233#32, 0x00420733#32, 0x00e6d663#32, 0x40d20233#32, 0x0100006f#32,
  0x00d70733#32, 0x00075463#32, 0x00d20233#32, 0x02d3e3b3#32, 0x00738733#32, 0x00e6d663#32,
  0x40d383b3#32, 0x0100006f#32, 0x00d70733#32, 0x00075463#32, 0x00d383b3#32, 0x0040e733#32,
  0x00776733#32, 0x00071463#32, 0x00068093#32, 0x0075b823#32, 0x0045b423#32, 0x0015b023#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32, 0xffe60093#32, 0x04009063#32, 0x00853083#32,
  0x01053103#32, 0x01853203#32, 0x02053283#32, 0x025086b3#32, 0x02220733#32, 0x40e686b3#32,
  0x00040737#32, 0x00e68f33#32, 0x00171713#32, 0x01e77663#32, 0x0045b423#32, 0xfb9ff06f#32,
  0x00068093#32, 0xfb1ff06f#32, 0x00853083#32, 0xfa9ff06f#32
], []⟩

def W_CLAIM : Nat := 74
def S_CLAIM : Nat := 5568
def GAMMA_NUM : Nat := 3548
def GAMMA_DEN : Nat := 1

/-! ## Centered-Mod & Hermite Short Vector Math -/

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

theorem hermiteLengthBound_of_pow {k a : Nat} (hk : 0 < k) (B : Basis k) (v : Vector k)
    (hpow : (squaredNorm v) ^ k ≤ ((a : Int) ^ (2 * k)) * B.det ^ 2) :
    HermiteLengthBound a 1 B v := by
  unfold HermiteLengthBound
  simp only [Nat.cast_one, div_one]
  have hsn_nn : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun i _ => sq_nonneg (v i) : (0 : Int) ≤ squaredNorm v)
  have hdet_nn : (0 : ℝ) ≤ |(B.det : ℝ)| := abs_nonneg _
  have hrhs_nn : (0 : ℝ) ≤ (a : ℝ) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_r : ((squaredNorm v : ℝ)) ^ k ≤ ((a : ℝ) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    calc
      ((squaredNorm v : ℝ)) ^ k ≤ ((a : ℝ) ^ (2 * k)) * (B.det : ℝ) ^ 2 := by exact_mod_cast hpow
      _ = ((a : ℝ) ^ (2 * k)) * (|(B.det : ℝ)| ^ 2) := by rw [sq_abs]
      _ = ((a : ℝ) ^ (2 * k)) * ((|(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k)) := by
            congr 1
            rw [← Real.rpow_natCast (|(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) (2 * k), ← Real.rpow_mul hdet_nn]
            have hexp : (k : ℝ)⁻¹ * ((2 * k : Nat) : ℝ) = 2 := by push_cast; field_simp
            rw [hexp, Real.rpow_two]
      _ = ((a : ℝ) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by rw [mul_pow]
  have hsq : ((squaredNorm v : ℝ)) ^ k ≤ (((a : ℝ) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ 2) ^ k := by rwa [← pow_mul]
  exact le_of_pow_le_pow_left₀ (by omega) (sq_nonneg _) hsq

theorem col0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) : InLattice B (fun i => B i ⟨0, hk⟩) :=
  ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => by simp [mul_ite]⟩

theorem col0_ne_zero {k : Nat} (hk : 0 < k) (B : Basis k) (hdet : B.det ≠ 0) : (fun i => B i ⟨0, hk⟩) ≠ 0 :=
  fun hz => hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hz i))

theorem det_e0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (fun i => if i.val = 0 then B.det else 0) := by
  refine ⟨fun j => B.adjugate j ⟨0, hk⟩, fun i => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate B) i) ⟨0, hk⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h.symm

theorem inLattice_mod_det3 (B : Basis 3) (q0 q1 q2 : Int) :
    InLattice B (fun i : Fin 3 => if i.val = 0 then B 0 0 - q0 * |B.det|
      else if i.val = 1 then B 1 0 - q1 * |B.det| else B 2 0 - q2 * |B.det|) := by
  let sgn : Int := if 0 ≤ B.det then 1 else -1
  have hsgn : |B.det| = sgn * B.det := by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (by omega)]; ring
  refine ⟨fun j => (if j = 0 then 1 else 0) - sgn * (q0 * B.adjugate j 0 + q1 * B.adjugate j 1 + q2 * B.adjugate j 2), fun i => ?_⟩
  have h0 := congrFun (congrFun (Matrix.mul_adjugate B) i) 0
  have h1 := congrFun (congrFun (Matrix.mul_adjugate B) i) 1
  have h2 := congrFun (congrFun (Matrix.mul_adjugate B) i) 2
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at h0 h1 h2 ⊢
  fin_cases i <;> simp at h0 h1 h2 ⊢
  · rw [hsgn]; linear_combination sgn * q0 * h0 + sgn * q1 * h1 + sgn * q2 * h2
  · rw [hsgn]; linear_combination sgn * q0 * h0 + sgn * q1 * h1 + sgn * q2 * h2
  · rw [hsgn]; linear_combination sgn * q0 * h0 + sgn * q1 * h1 + sgn * q2 * h2

theorem inLattice_absDet_e0_3 (B : Basis 3) :
    InLattice B (fun i : Fin 3 => if i.val = 0 then |B.det| else 0) := by
  let sgn : Int := if 0 ≤ B.det then 1 else -1
  have hsgn : |B.det| = sgn * B.det := by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (by omega)]; ring
  refine ⟨fun j => sgn * B.adjugate j 0, fun i => ?_⟩
  have h0 := congrFun (congrFun (Matrix.mul_adjugate B) i) 0
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at h0 ⊢
  fin_cases i <;> simp at h0 ⊢
  · rw [hsgn]; linear_combination -sgn * h0
  · linear_combination -sgn * h0
  · linear_combination -sgn * h0

theorem k1_short (B : Basis 1) (hdet : B.det ≠ 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 1 => B i ⟨0, by omega⟩) = B 0 0 ^ 2 := by simp [squaredNorm]
  have hd : B.det = B 0 0 := Matrix.det_fin_one B
  rw [hsn, hd, pow_one]; unfold GAMMA_NUM; push_cast; nlinarith [sq_nonneg (B 0 0)]

theorem k2_det_short (B : Basis 2) (hdet : B.det ≠ 0) (hsmall : |B.det| ≤ 262144) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i : Fin 2 => if i.val = 0 then B.det else 0) := by
  refine ⟨?_, det_e0_inLattice (by omega) B, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  · intro hz; have h0 := congrFun hz 0; simp at h0; exact hdet h0
  · have hsn : squaredNorm (fun i : Fin 2 => if i.val = 0 then B.det else 0) = B.det ^ 2 := by simp [squaredNorm, Fin.sum_univ_two]
    rw [hsn]; have hd2 : B.det ^ 2 ≤ 262144 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    unfold GAMMA_NUM; push_cast; nlinarith [sq_nonneg B.det]

theorem k2_col_short (B : Basis 2) (hdet : B.det ≠ 0)
    (ha : -(131071 : Int) ≤ B 0 0 ∧ B 0 0 ≤ 131071) (hb : -(131071 : Int) ≤ B 1 0 ∧ B 1 0 ≤ 131071)
    (hlarge : 262145 ≤ |B.det|) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 2 => B i 0) = B 0 0 ^ 2 + B 1 0 ^ 2 := by simp [squaredNorm, Fin.sum_univ_two]
  have hsn_le : squaredNorm (fun i : Fin 2 => B i 0) ≤ 2 * (131071 : Int) ^ 2 := by rw [hsn]; nlinarith
  have hsn_nn : (0 : Int) ≤ squaredNorm (fun i : Fin 2 => B i 0) := by rw [hsn]; positivity
  have hsn2 : (squaredNorm (fun i : Fin 2 => B i 0)) ^ 2 ≤ (2 * (131071 : Int) ^ 2) ^ 2 := pow_le_pow_left₀ hsn_nn hsn_le 2
  have hdet2 : (262145 : Int) ^ 2 ≤ B.det ^ 2 := by rw [← sq_abs B.det]; exact pow_le_pow_left₀ (by norm_num) hlarge 2
  change (squaredNorm (fun i : Fin 2 => B i 0)) ^ 2 ≤ _
  unfold GAMMA_NUM; push_cast; nlinarith

theorem k3_largeDet_short (B : Basis 3) (hdet : B.det ≠ 0)
    (h0 : -(131071 : Int) ≤ B 0 0 ∧ B 0 0 ≤ 131071)
    (h1 : -(131071 : Int) ≤ B 1 0 ∧ B 1 0 ≤ 131071)
    (h2 : -(131071 : Int) ≤ B 2 0 ∧ B 2 0 ≤ 131071)
    (hlarge : 262145 ≤ |B.det|) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 3 => B i ⟨0, by omega⟩) = B 0 0 ^ 2 + B 1 0 ^ 2 + B 2 0 ^ 2 := by simp [squaredNorm, Fin.sum_univ_three]
  have hsn_le : squaredNorm (fun i : Fin 3 => B i ⟨0, by omega⟩) ≤ 3 * (131071 : Int) ^ 2 := by rw [hsn]; nlinarith
  have hsn_nn : (0 : Int) ≤ squaredNorm (fun i : Fin 3 => B i ⟨0, by omega⟩) := by rw [hsn]; positivity
  have hdet2 : (262145 : Int) ^ 2 ≤ B.det ^ 2 := by rw [← sq_abs B.det]; exact pow_le_pow_left₀ (by norm_num) hlarge 2
  have hp1 : (squaredNorm (fun i : Fin 3 => B i ⟨0, by omega⟩)) ^ 3 ≤ (3 * (131071 : Int) ^ 2) ^ 3 := pow_le_pow_left₀ hsn_nn hsn_le 3
  have hp2 : ((GAMMA_NUM : Int) ^ 6) * (262145 : Int) ^ 2 ≤ ((GAMMA_NUM : Int) ^ 6) * B.det ^ 2 := mul_le_mul_of_nonneg_left hdet2 (by positivity)
  refine hp1.trans (le_trans ?_ hp2)
  unfold GAMMA_NUM; norm_num

theorem k3_mod_short (B : Basis 3) (r0 r1 r2 q0 q1 q2 : Int)
    (hr0 : r0 = B 0 0 - q0 * |B.det|) (hr1 : r1 = B 1 0 - q1 * |B.det|) (hr2 : r2 = B 2 0 - q2 * |B.det|)
    (hb0 : 2 * |r0| ≤ |B.det|) (hb1 : 2 * |r1| ≤ |B.det|) (hb2 : 2 * |r2| ≤ |B.det|)
    (hsmall : |B.det| ≤ 262144) (hnz : r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B
      (fun i : Fin 3 => if i.val = 0 then r0 else if i.val = 1 then r1 else r2) := by
  refine ⟨?_, ?_, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  · intro hz; have h0 := congrFun hz 0; have h1 := congrFun hz 1; have h2 := congrFun hz 2
    simp at h0 h1 h2; rcases hnz with h | h | h <;> contradiction
  · simpa [hr0, hr1, hr2] using inLattice_mod_det3 B q0 q1 q2
  · have hsn : squaredNorm (fun i : Fin 3 => if i.val = 0 then r0 else if i.val = 1 then r1 else r2) =
        r0 ^ 2 + r1 ^ 2 + r2 ^ 2 := by simp [squaredNorm, Fin.sum_univ_three]
    have h4r0 : 4 * r0 ^ 2 ≤ B.det ^ 2 := by have := pow_le_pow_left₀ (by positivity) hb0 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h4r1 : 4 * r1 ^ 2 ≤ B.det ^ 2 := by have := pow_le_pow_left₀ (by positivity) hb1 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h4r2 : 4 * r2 ^ 2 ≤ B.det ^ 2 := by have := pow_le_pow_left₀ (by positivity) hb2 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h4sn : 4 * squaredNorm (fun i : Fin 3 => if i.val = 0 then r0 else if i.val = 1 then r1 else r2) ≤ 3 * B.det ^ 2 := by rw [hsn]; linarith
    have hsn_nn : (0 : Int) ≤ squaredNorm (fun i : Fin 3 => if i.val = 0 then r0 else if i.val = 1 then r1 else r2) := by rw [hsn]; positivity
    have h64 : 64 * (squaredNorm (fun i : Fin 3 => if i.val = 0 then r0 else if i.val = 1 then r1 else r2)) ^ 3 ≤ 27 * (B.det ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) h4sn 3; linarith
    have hd2 : B.det ^ 2 ≤ 262144 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    have hd4 : (B.det ^ 2) ^ 2 ≤ (262144 ^ 2 : Int) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hd2 2
    have hcube : (B.det ^ 2) ^ 3 = (B.det ^ 2) ^ 2 * B.det ^ 2 := by ring
    have h64b : 27 * (B.det ^ 2) ^ 3 ≤ 64 * ((GAMMA_NUM : Int) ^ 6) * B.det ^ 2 := by
      rw [hcube]
      have : 27 * (B.det ^ 2) ^ 2 ≤ 64 * ((GAMMA_NUM : Int) ^ 6) := by
        refine (mul_le_mul_of_nonneg_left hd4 (by norm_num)).trans ?_; unfold GAMMA_NUM; norm_num
      nlinarith [sq_nonneg B.det]
    change _ ≤ ((GAMMA_NUM : Int) ^ 6) * B.det ^ 2
    linarith

theorem k3_rescue_short (B : Basis 3) (hdet : B.det ≠ 0)
    (h0 : -(131071 : Int) ≤ B 0 0 ∧ B 0 0 ≤ 131071)
    (h1 : -(131071 : Int) ≤ B 1 0 ∧ B 1 0 ≤ 131071)
    (h2 : -(131071 : Int) ≤ B 2 0 ∧ B 2 0 ≤ 131071)
    (hd0 : |B.det| ∣ B 0 0) (hd1 : |B.det| ∣ B 1 0) (hd2 : |B.det| ∣ B 2 0) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i : Fin 3 => if i.val = 0 then |B.det| else 0) := by
  have hAle : |B.det| ≤ 131071 := by
    rcases hd0 with ⟨c0, hc0⟩; rcases hd1 with ⟨c1, hc1⟩; rcases hd2 with ⟨c2, hc2⟩
    have hApos : 0 < |B.det| := abs_pos.mpr hdet
    by_cases hnz0 : c0 ≠ 0
    · have hc : 1 ≤ |c0| := by rcases abs_cases c0 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hmul : |B.det| ≤ abs (|B.det| * c0) := by rw [abs_mul, abs_abs]; nlinarith
      rw [← hc0] at hmul
      exact hmul.trans (abs_le.mpr h0)
    · push_neg at hnz0
      by_cases hnz1 : c1 ≠ 0
      · have hc : 1 ≤ |c1| := by rcases abs_cases c1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hmul : |B.det| ≤ abs (|B.det| * c1) := by rw [abs_mul, abs_abs]; nlinarith
        rw [← hc1] at hmul
        exact hmul.trans (abs_le.mpr h1)
      · push_neg at hnz1
        have hnz2 : c2 ≠ 0 := by
          intro hnz2; apply col0_ne_zero (by omega) B hdet; funext i; fin_cases i
          · simp [hc0, hnz0]
          · simp [hc1, hnz1]
          · simp [hc2, hnz2]
        have hc : 1 ≤ |c2| := by rcases abs_cases c2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hmul : |B.det| ≤ abs (|B.det| * c2) := by rw [abs_mul, abs_abs]; nlinarith
        rw [← hc2] at hmul
        exact hmul.trans (abs_le.mpr h2)
  refine ⟨?_, inLattice_absDet_e0_3 B, hermiteLengthBound_of_pow (by omega) B _ ?_⟩
  · intro hz; have hz0 := congrFun hz 0; simp at hz0; exact hdet hz0
  · have hsn : squaredNorm (fun i : Fin 3 => if i.val = 0 then |B.det| else 0) = B.det ^ 2 := by simp [squaredNorm, Fin.sum_univ_three, sq_abs]
    rw [hsn]
    have hd2' : B.det ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAle 2
    have hd4 : (B.det ^ 2) ^ 2 ≤ (131071 ^ 2 : Int) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hd2' 2
    have hcube : (B.det ^ 2) ^ 3 = (B.det ^ 2) ^ 2 * B.det ^ 2 := by ring
    rw [hcube]
    have hbound : (B.det ^ 2) ^ 2 ≤ (GAMMA_NUM : Int) ^ 6 := by refine hd4.trans ?_; unfold GAMMA_NUM; norm_num
    exact mul_le_mul_of_nonneg_right hbound (sq_nonneg B.det)

/-! ## Memory Layout & Permission Lemmas -/

theorem inputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) : inputLimbs p = 1 := by interval_cases p <;> decide
theorem outputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by interval_cases p <;> decide

theorem entries_bound {p k : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) {B : Basis k}
    (input : RiscvDimensionInput p B) (i j : Fin k) : -(131071 : Int) ≤ B i j ∧ B i j ≤ 131071 := by
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> decide
  have hlt := input.2 i j; rw [hbits] at hlt
  have habs : (B i j).natAbs ≤ 131071 := by omega
  omega

theorem initial_entry {p k : Nat} (hp0 : 0 < p) (hk : k ≤ p) (hp3 : p ≤ 3)
    (B : Basis k) (i j : Fin k) :
    (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1))) = BitVec.ofInt 64 (B i j) := by
  have iw := inputLimbs_eq_one hp0 hp3
  have h := dimensionInitial_limb (by omega : p ≤ 1024) hk image B S_CLAIM GAMMA_NUM GAMMA_DEN i j 0 (by omega)
  simpa only [iw, Nat.mul_one, Nat.add_zero, signedLimb] using h

theorem initial_output_zero {p k : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) (B : Basis k) (i : Fin k) (hk3 : k ≤ 3 := by omega) :
    (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * i.val)) = 0#64 := by
  have iw := inputLimbs_eq_one hp0 hp3; have hi := i.isLt
  have haddr_lt : DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * i.val < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; nlinarith
  have hdb : dataBase image = 2 ^ 64 := by rfl
  have hob : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by simp [riscvDimensionOutputBase, inputBytes, iw]
  change (if _ then _ else if _ then _ else 0#64) = 0#64
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt, hob, hdb]; rw [if_neg (by omega), if_neg (by omega)]

theorem permits_in {p k : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) (off : Nat)
    (h1 : 8 ≤ off) (h2 : off + 8 ≤ 8 * (1 + k * k)) (hk3 : k ≤ 3 := by omega) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + off)).toNat 8 false = true := by
  have iw := inputLimbs_eq_one hp0 hp3
  have hlt : DIMENSION_INPUT_BASE + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; nlinarith
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (DIMENSION_INPUT_BASE + off) 8 = true := by simp [regionContains, inputBytes, iw]; omega
  simp [MemoryRegions.permits, dimensionRegions, h]

theorem permits_out {p k : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) (off : Nat)
    (h2 : off + 8 ≤ 8 * k) (hk3 : k ≤ 3 := by omega) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + off)).toNat 8 true = true := by
  have iw := inputLimbs_eq_one hp0 hp3; have ow := outputLimbs_eq_one hp0 hp3
  have hlt : DIMENSION_INPUT_BASE + 8 * (1 + k * k) + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; nlinarith
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h : regionContains (riscvDimensionOutputBase p k, outputBytes p k GAMMA_NUM GAMMA_DEN)
      (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + off) 8 = true := by
    simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
  simp [MemoryRegions.permits, dimensionRegions, h]

theorem accessValid_word {addr : Nat} (h1 : addr + 8 ≤ MEMORY_BYTES) (h2 : addr % 8 = 0) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at h1; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  simp [accessValid, rangeValid, hnat, h1, h2]

/-! ## Execution Proofs: EMIT1/EMIT3 tails, Centered-Mod Blocks, k=1, k=2, k=3 -/

theorem emit1_halt {p k : Nat} (hp0 : 0 < p) (hk : 0 < k) (hkp : k ≤ p) (hp3 : p ≤ 3)
    (B : Basis k) {steps cyc : Nat} {rf : RF} {m : Word → Word}
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 59 steps cyc rf m)
    (h11 : rf.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k)))
    (hfuel : steps + 4 ≤ W_CLAIM) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      (∀ a, res.state.getMem a = if a = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k)) then rf.r1 else m a) ∧
      res.cycles = cyc + 4 := by
  have h1 := step_SD (rs1 := .x11) (rs2 := .x1) (off := 0#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k)))
    h (by decide) rfl
    (by change rf.r11 + 0#64 = _; rw [h11, BitVec.add_zero])
    (by simpa using permits_out hp0 hp3 0 (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; nlinarith) (by unfold DIMENSION_INPUT_BASE; omega))
  have h2 := step_ADDI (rd := .x5) (rs1 := .x0) (imm := 1#12) (v := 1#64) h1 (by decide) rfl rfl
  have h3 := step_ADDI (rd := .x10) (rs1 := .x0) (imm := 0#12) (v := 0#64) h2 (by decide) rfl rfl
  exact halt_ECALL h3 (by decide) rfl rfl rfl (by omega)

theorem emit3_halt {p : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) (h3p : 3 ≤ p) (B : Basis 3)
    {steps cyc : Nat} {rf : RF} {m : Word → Word}
    (h : Reaches (dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 57 steps cyc rf m)
    (h11 : rf.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80))
    (hfuel : steps + 6 ≤ W_CLAIM) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80)) = rf.r1 ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88)) = rf.r4 ∧
      res.state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96)) = rf.r7 ∧
      res.cycles = cyc + 6 := by
  have h1 := step_SD (rs1 := .x11) (rs2 := .x7) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96))
    h (by decide) rfl (by change rf.r11 + 16#64 = _; rw [h11, ← BitVec.ofNat_add])
    (by simpa [Nat.add_assoc] using permits_out (k := 3) hp0 hp3 16 (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  have h2 := step_SD (rs1 := .x11) (rs2 := .x4) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88))
    h1 (by decide) rfl (by change rf.r11 + 8#64 = _; rw [h11, ← BitVec.ofNat_add])
    (by simpa [Nat.add_assoc] using permits_out (k := 3) hp0 hp3 8 (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
  obtain ⟨hex, hmem, hcyc⟩ := emit1_halt hp0 (by omega) h3p hp3 B h2 h11 (by omega)
  have hne01 : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88) := by unfold DIMENSION_INPUT_BASE; decide
  have hne02 : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96) := by unfold DIMENSION_INPUT_BASE; decide
  have hne12 : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96) := by unfold DIMENSION_INPUT_BASE; decide
  refine ⟨hex, ?_, ?_, ?_, by omega⟩
  · rw [hmem]; simp
  · rw [hmem]; simp [hne01.symm]; rfl
  · rw [hmem]; simp [hne02.symm, hne12.symm]; rfl

theorem centered_block_r0 {regions s0 steps cyc rf m} {x A : Int}
    (h : Reaches regions image s0 29 steps cyc rf m)
    (hx : rf.r1 = BitVec.ofInt 64 x) (hA : rf.r13 = BitVec.ofInt 64 A)
    (hx_b : -(131071 : Int) ≤ x ∧ x ≤ 131071) (hA_pos : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    ∃ steps' cyc' rf', steps' ≤ steps + 6 ∧ cyc' ≤ cyc + 9 ∧ (r = 0 → cyc' ≤ cyc + 8) ∧
      rf'.r1 = BitVec.ofInt 64 r ∧ rf'.r4 = rf.r4 ∧ rf'.r7 = rf.r7 ∧ rf'.r11 = rf.r11 ∧ rf'.r13 = rf.r13 ∧
      Reaches regions image s0 37 steps' cyc' rf' m := by
  dsimp only
  set r0 := x.tmod A
  have ⟨hr0_2, hr0_1⟩ := tmod_bounds (x := x) hA_pos
  have h0 := step_REM (rd := .x1) (rs1 := .x1) (rs2 := .x13) (v := BitVec.ofInt 64 r0)
    h (by decide) rfl (by change rv64_rem rf.r1 rf.r13 = _; rw [hx, hA]; exact rv64_rem_ofInt (by omega) (by omega) hA_pos (by omega))
  have h1 := step_ADD (rd := .x14) (rs1 := .x1) (rs2 := .x1) (v := BitVec.ofInt 64 (2 * r0))
    h0 (by decide) rfl (by change BitVec.ofInt 64 r0 + BitVec.ofInt 64 r0 = _; rw [ofInt_add]; congr 1; ring)
  by_cases c1 : A ≥ 2 * r0
  · rw [if_pos c1]
    have hge1 : ¬ (BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_taken (rs1 := .x13) (rs2 := .x14) (target := 34)
      h1 (by decide) rfl (by change ¬ (BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true); rw [hA]; exact hge1) (by decide)
    have h5 := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x13) (v := BitVec.ofInt 64 (2 * r0 + A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 (2 * r0) + rf.r13 = _; rw [hA, ofInt_add])
    by_cases c2 : 2 * r0 + A ≥ 0
    · rw [if_pos c2]
      have hge2 : ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_taken (rs1 := .x14) (rs2 := .x0) (target := 37) h5 (by decide) rfl hge2 (by decide)
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6⟩ <;> first | omega | (intro _; omega) | rfl
    · rw [if_neg c2]
      have hlt2 : BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_not_taken (rs1 := .x14) (rs2 := .x0) h5 (by decide) rfl hlt2
      have h7 := step_ADD (rd := .x1) (rs1 := .x1) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 + A))
        h6 (by decide) rfl (by change BitVec.ofInt 64 r0 + rf.r13 = _; rw [hA, ofInt_add])
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩ <;> first | omega | (intro hz; omega) | rfl
  · rw [if_neg c1]
    have hlt1 : BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x14)
      h1 (by decide) rfl (by change BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true; rw [hA]; exact hlt1)
    have h3 := step_SUB (rd := .x1) (rs1 := .x1) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 - A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 r0 - rf.r13 = _; rw [hA, ofInt_sub])
    have h4 := step_JAL_x0 (target := 37) h3 (by decide) rfl (by decide)
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4⟩ <;> first | omega | (intro _; omega) | rfl

theorem centered_block_r1 {regions s0 steps cyc rf m} {x A : Int}
    (h : Reaches regions image s0 37 steps cyc rf m)
    (hx : rf.r4 = BitVec.ofInt 64 x) (hA : rf.r13 = BitVec.ofInt 64 A)
    (hx_b : -(131071 : Int) ≤ x ∧ x ≤ 131071) (hA_pos : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    ∃ steps' cyc' rf', steps' ≤ steps + 6 ∧ cyc' ≤ cyc + 9 ∧ (r = 0 → cyc' ≤ cyc + 8) ∧
      rf'.r4 = BitVec.ofInt 64 r ∧ rf'.r1 = rf.r1 ∧ rf'.r7 = rf.r7 ∧ rf'.r11 = rf.r11 ∧ rf'.r13 = rf.r13 ∧
      Reaches regions image s0 45 steps' cyc' rf' m := by
  dsimp only
  set r0 := x.tmod A
  have ⟨hr0_2, hr0_1⟩ := tmod_bounds (x := x) hA_pos
  have h0 := step_REM (rd := .x4) (rs1 := .x4) (rs2 := .x13) (v := BitVec.ofInt 64 r0)
    h (by decide) rfl (by change rv64_rem rf.r4 rf.r13 = _; rw [hx, hA]; exact rv64_rem_ofInt (by omega) (by omega) hA_pos (by omega))
  have h1 := step_ADD (rd := .x14) (rs1 := .x4) (rs2 := .x4) (v := BitVec.ofInt 64 (2 * r0))
    h0 (by decide) rfl (by change BitVec.ofInt 64 r0 + BitVec.ofInt 64 r0 = _; rw [ofInt_add]; congr 1; ring)
  by_cases c1 : A ≥ 2 * r0
  · rw [if_pos c1]
    have hge1 : ¬ (BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_taken (rs1 := .x13) (rs2 := .x14) (target := 42)
      h1 (by decide) rfl (by change ¬ (BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true); rw [hA]; exact hge1) (by decide)
    have h5 := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x13) (v := BitVec.ofInt 64 (2 * r0 + A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 (2 * r0) + rf.r13 = _; rw [hA, ofInt_add])
    by_cases c2 : 2 * r0 + A ≥ 0
    · rw [if_pos c2]
      have hge2 : ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_taken (rs1 := .x14) (rs2 := .x0) (target := 45) h5 (by decide) rfl hge2 (by decide)
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6⟩ <;> first | omega | (intro _; omega) | rfl
    · rw [if_neg c2]
      have hlt2 : BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_not_taken (rs1 := .x14) (rs2 := .x0) h5 (by decide) rfl hlt2
      have h7 := step_ADD (rd := .x4) (rs1 := .x4) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 + A))
        h6 (by decide) rfl (by change BitVec.ofInt 64 r0 + rf.r13 = _; rw [hA, ofInt_add])
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩ <;> first | omega | (intro hz; omega) | rfl
  · rw [if_neg c1]
    have hlt1 : BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x14)
      h1 (by decide) rfl (by change BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true; rw [hA]; exact hlt1)
    have h3 := step_SUB (rd := .x4) (rs1 := .x4) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 - A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 r0 - rf.r13 = _; rw [hA, ofInt_sub])
    have h4 := step_JAL_x0 (target := 45) h3 (by decide) rfl (by decide)
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4⟩ <;> first | omega | (intro _; omega) | rfl

theorem centered_block_r2 {regions s0 steps cyc rf m} {x A : Int}
    (h : Reaches regions image s0 45 steps cyc rf m)
    (hx : rf.r7 = BitVec.ofInt 64 x) (hA : rf.r13 = BitVec.ofInt 64 A)
    (hx_b : -(131071 : Int) ≤ x ∧ x ≤ 131071) (hA_pos : 0 < A) (hA_hi : A ≤ 262144) :
    let r0 := x.tmod A
    let r := if A ≥ 2 * r0 then (if 2 * r0 + A ≥ 0 then r0 else r0 + A) else r0 - A
    ∃ steps' cyc' rf', steps' ≤ steps + 6 ∧ cyc' ≤ cyc + 9 ∧ (r = 0 → cyc' ≤ cyc + 8) ∧
      rf'.r7 = BitVec.ofInt 64 r ∧ rf'.r1 = rf.r1 ∧ rf'.r4 = rf.r4 ∧ rf'.r11 = rf.r11 ∧ rf'.r13 = rf.r13 ∧
      Reaches regions image s0 53 steps' cyc' rf' m := by
  dsimp only
  set r0 := x.tmod A
  have ⟨hr0_2, hr0_1⟩ := tmod_bounds (x := x) hA_pos
  have h0 := step_REM (rd := .x7) (rs1 := .x7) (rs2 := .x13) (v := BitVec.ofInt 64 r0)
    h (by decide) rfl (by change rv64_rem rf.r7 rf.r13 = _; rw [hx, hA]; exact rv64_rem_ofInt (by omega) (by omega) hA_pos (by omega))
  have h1 := step_ADD (rd := .x14) (rs1 := .x7) (rs2 := .x7) (v := BitVec.ofInt 64 (2 * r0))
    h0 (by decide) rfl (by change BitVec.ofInt 64 r0 + BitVec.ofInt 64 r0 = _; rw [ofInt_add]; congr 1; ring)
  by_cases c1 : A ≥ 2 * r0
  · rw [if_pos c1]
    have hge1 : ¬ (BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_taken (rs1 := .x13) (rs2 := .x14) (target := 50)
      h1 (by decide) rfl (by change ¬ (BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true); rw [hA]; exact hge1) (by decide)
    have h5 := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x13) (v := BitVec.ofInt 64 (2 * r0 + A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 (2 * r0) + rf.r13 = _; rw [hA, ofInt_add])
    by_cases c2 : 2 * r0 + A ≥ 0
    · rw [if_pos c2]
      have hge2 : ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_taken (rs1 := .x14) (rs2 := .x0) (target := 53) h5 (by decide) rfl hge2 (by decide)
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6⟩ <;> first | omega | (intro _; omega) | rfl
    · rw [if_neg c2]
      have hlt2 : BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 (2 * r0 + A)) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h6 := step_BGE_not_taken (rs1 := .x14) (rs2 := .x0) h5 (by decide) rfl hlt2
      have h7 := step_ADD (rd := .x7) (rs1 := .x7) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 + A))
        h6 (by decide) rfl (by change BitVec.ofInt 64 r0 + rf.r13 = _; rw [hA, ofInt_add])
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩ <;> first | omega | (intro hz; omega) | rfl
  · rw [if_neg c1]
    have hlt1 : BitVec.slt (BitVec.ofInt 64 A) (BitVec.ofInt 64 (2 * r0)) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h2 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x14)
      h1 (by decide) rfl (by change BitVec.slt rf.r13 (BitVec.ofInt 64 (2 * r0)) = true; rw [hA]; exact hlt1)
    have h3 := step_SUB (rd := .x7) (rs1 := .x7) (rs2 := .x13) (v := BitVec.ofInt 64 (r0 - A))
      h2 (by decide) rfl (by change BitVec.ofInt 64 r0 - rf.r13 = _; rw [hA, ofInt_sub])
    have h4 := step_JAL_x0 (target := 53) h3 (by decide) rfl (by decide)
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4⟩ <;> first | omega | (intro _; omega) | rfl

theorem run_k1 {p : Nat} (hp0 : 0 < p) (hkp : 1 ≤ p) (hp3 : p ≤ 3) (B : Basis 1) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp3; have ow := outputLimbs_eq_one hp0 hp3
  have h10_eq : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have h12_eq : s0.getReg .x12 = 1#64 := rfl
  have h0 : Reaches reg image s0 0 0 0 (RF.ofState s0) s0.getMem := reaches_init reg image s0 rfl
  have h1 := step_ADDI (rd := .x1) (rs1 := .x12) (v := (-2#64)) h0 (by decide) rfl (by change s0.getReg .x12 + _ = _; rw [h12_eq]; decide)
  have h2 := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (target := 63) h1 (by decide) rfl (by change (-2#64) ≠ 0#64; decide) (by decide)
  have h3 := step_ADDI (rd := .x1) (rs1 := .x12) (v := (-1#64)) h2 (by decide) rfl (by change s0.getReg .x12 + _ = _; rw [h12_eq]; decide)
  have h4 := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (target := 80) h3 (by decide) rfl (by change (-1#64) ≠ 0#64; decide) (by decide)
  have h5 := step_LD (rd := .x1) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (v := BitVec.ofInt 64 (B 0 0)) h4 (by decide) rfl (by change s0.getReg .x10 + 8#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in (k := 1) hp0 hp3 8 (by omega) (by omega))
    (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    (initial_entry hp0 hkp hp3 B 0 0)
  have h6 := step_JAL_x0 (target := 59) h5 (by decide) rfl (by decide)
  obtain ⟨hex, hmem, hcyc⟩ := emit1_halt hp0 (by omega) hkp hp3 B h6 h11_eq (by decide)
  refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
  have hout : riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = fun i => B i ⟨0, by omega⟩ := by
    funext i; fin_cases i
    have hb := entries_bound hp0 hp3 input 0 0
    simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw]
    change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))).toInt = B 0 0
    rw [hmem]; simp; exact toInt_ofInt_small (by omega) (by omega)
  rw [hout]; exact k1_short B input.1

theorem run_k2 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp3 : p ≤ 3) (B : Basis 2) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp3; have ow := outputLimbs_eq_one hp0 hp3
  have h10_eq : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have h12_eq : s0.getReg .x12 = 2#64 := rfl
  have ha := entries_bound hp0 hp3 input 0 0; have hc := entries_bound hp0 hp3 input 0 1
  have hb := entries_bound hp0 hp3 input 1 0; have hd := entries_bound hp0 hp3 input 1 1
  have hdet_eq : B.det = B 0 0 * B 1 1 - B 1 0 * B 0 1 := by rw [Matrix.det_fin_two]; ring
  have hdet_b : -(2 ^ 36 : Int) ≤ B.det ∧ B.det ≤ 2 ^ 36 := by rw [hdet_eq]; constructor <;> nlinarith
  have h0 : Reaches reg image s0 0 0 0 (RF.ofState s0) s0.getMem := reaches_init reg image s0 rfl
  have h1 := step_ADDI (rd := .x1) (rs1 := .x12) (v := (-1#64)) h0 (by decide) rfl (by change s0.getReg .x12 + _ = _; rw [h12_eq]; decide)
  have h2 := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (target := 63) h1 (by decide) rfl (by change (-1#64) ≠ 0#64; decide) (by decide)
  have h3 := step_ADDI (rd := .x1) (rs1 := .x12) (v := 0#64) h2 (by decide) rfl (by change s0.getReg .x12 + _ = _; rw [h12_eq]; decide)
  have h4 := step_BNE_not_taken (rs1 := .x1) (rs2 := .x0) h3 (by decide) rfl rfl
  have h5 := step_LD (rd := .x1) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (v := BitVec.ofInt 64 (B 0 0)) h4 (by decide) rfl (by change s0.getReg .x10 + 8#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in (k := 2) hp0 hp3 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 0 0)
  have h6 := step_LD (rd := .x2) (rs1 := .x10) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16))
    (v := BitVec.ofInt 64 (B 0 1)) h5 (by decide) rfl (by change s0.getReg .x10 + 16#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in (k := 2) hp0 hp3 16 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 0 1)
  have h7 := step_LD (rd := .x4) (rs1 := .x10) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24))
    (v := BitVec.ofInt 64 (B 1 0)) h6 (by decide) rfl (by change s0.getReg .x10 + 24#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in (k := 2) hp0 hp3 24 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 1 0)
  have h8 := step_LD (rd := .x5) (rs1 := .x10) (off := 32#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32))
    (v := BitVec.ofInt 64 (B 1 1)) h7 (by decide) rfl (by change s0.getReg .x10 + 32#64 = _; rw [h10_eq, ← BitVec.ofNat_add])
    (permits_in (k := 2) hp0 hp3 32 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 1 1)
  have h9 := step_MUL (rd := .x13) (rs1 := .x1) (rs2 := .x5) (v := BitVec.ofInt 64 (B 0 0 * B 1 1)) h8 (by decide) rfl (ofInt_mul _ _)
  have h10 := step_MUL (rd := .x14) (rs1 := .x4) (rs2 := .x2) (v := BitVec.ofInt 64 (B 1 0 * B 0 1)) h9 (by decide) rfl (ofInt_mul _ _)
  have h11 := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofInt 64 B.det) h10 (by decide) rfl (by rw [hdet_eq]; exact ofInt_sub _ _)
  have h12 := step_LUI (rd := .x14) (imm := 64#20) (v := 262144#64) h11 (by decide) rfl (by decide)
  have h13 := step_ADD (rd := .x30) (rs1 := .x13) (rs2 := .x14) (v := BitVec.ofInt 64 B.det + 262144#64) h12 (by decide) rfl rfl
  have h14 := step_SLLI (rd := .x14) (rs1 := .x14) (shamt := 1#6) (v := 524288#64) h13 (by decide) rfl rfl
  have hdet_toInt : (BitVec.ofInt 64 B.det).toInt = B.det := toInt_ofInt_small (by omega) (by omega)
  have hne01 : BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40) ≠ BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48) := by unfold DIMENSION_INPUT_BASE; decide
  by_cases hcond : ¬ BitVec.ult (524288#64) (BitVec.ofInt 64 B.det + 262144#64)
  · have h15 := step_BGEU_taken (rs1 := .x14) (rs2 := .x30) (target := 78) h14 (by decide) rfl hcond (by decide)
    have h16 := step_ADDI (rd := .x1) (rs1 := .x13) (imm := 0#12) (v := BitVec.ofInt 64 B.det) h15 (by decide) rfl (BitVec.add_zero _)
    have h17 := step_JAL_x0 (target := 59) h16 (by decide) rfl (by decide)
    obtain ⟨hex, hmem, hcyc⟩ := emit1_halt hp0 (by omega) hkp hp3 B h17 h11_eq (by decide)
    refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hsmall : |B.det| ≤ 262144 := by rw [← hdet_toInt]; exact (threshold_bgeu_iff _).mp hcond
    have hout : riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state =
        fun i : Fin 2 => if i.val = 0 then B.det else 0 := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, ↓reduceIte]
        change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40))).toInt = B.det
        rw [hmem]; simp; exact hdet_toInt
      · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48))).toInt = 0
        rw [hmem, if_neg hne01.symm]
        change ((riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem _).toInt = 0
        rw [show DIMENSION_INPUT_BASE + 48 = DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2) + 8 * (1 : Fin 2).val from rfl, initial_output_zero hp0 hp3 B 1]; rfl
    rw [hout]; exact k2_det_short B input.1 hsmall
  · have hlt : BitVec.ult (524288#64) (BitVec.ofInt 64 B.det + 262144#64) := by simpa using hcond
    have h15 := step_BGEU_not_taken (rs1 := .x14) (rs2 := .x30) h14 (by decide) rfl hlt
    have h16 := step_SD (rs1 := .x11) (rs2 := .x4) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48))
      h15 (by decide) rfl (by change s0.getReg .x11 + 8#64 = _; rw [h11_eq, ← BitVec.ofNat_add])
      (by simpa [Nat.add_assoc] using permits_out (k := 2) hp0 hp3 8 (by omega))
      (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    have h17 := step_JAL_x0 (target := 59) h16 (by decide) rfl (by decide)
    obtain ⟨hex, hmem, hcyc⟩ := emit1_halt hp0 (by omega) hkp hp3 B h17 h11_eq (by decide)
    refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hlarge : 262145 ≤ |B.det| := by have hns : ¬ |B.det| ≤ 262144 := fun hle => hcond ((threshold_bgeu_iff _).mpr (by rwa [hdet_toInt])); omega
    have hout : riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = fun i => B i ⟨0, by omega⟩ := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw]
        change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40))).toInt = B 0 0
        rw [hmem]; simp; exact toInt_ofInt_small (by omega) (by omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw]
        change ((execute image W_CLAIM s0 (some reg)).state.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48))).toInt = B 1 0
        rw [hmem]; simp [hne01.symm]; exact toInt_ofInt_small (by omega) (by omega)
    rw [hout]; exact k2_col_short B input.1 ha hb hlarge

theorem run_k3 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp3 : p ≤ 3) (B : Basis 3) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 3 GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp3; have ow := outputLimbs_eq_one hp0 hp3
  have h10_eq : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 3) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have h12_eq : s0.getReg .x12 = 3#64 := rfl
  have hb00 := entries_bound hp0 hp3 input 0 0; have hb01 := entries_bound hp0 hp3 input 0 1; have hb02 := entries_bound hp0 hp3 input 0 2
  have hb10 := entries_bound hp0 hp3 input 1 0; have hb11 := entries_bound hp0 hp3 input 1 1; have hb12 := entries_bound hp0 hp3 input 1 2
  have hb20 := entries_bound hp0 hp3 input 2 0; have hb21 := entries_bound hp0 hp3 input 2 1; have hb22 := entries_bound hp0 hp3 input 2 2
  have hdet_eq : B.det =
      B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
      B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by rw [Matrix.det_fin_three]; ring
  have hdet_b : -(2 ^ 55 : Int) ≤ B.det ∧ B.det ≤ 2 ^ 55 := by
    have m1 : -(2 ^ 35 : Int) ≤ B 1 1 * B 2 2 - B 1 2 * B 2 1 ∧ B 1 1 * B 2 2 - B 1 2 * B 2 1 ≤ 2 ^ 35 := by constructor <;> nlinarith
    have m2 : -(2 ^ 35 : Int) ≤ B 1 0 * B 2 2 - B 1 2 * B 2 0 ∧ B 1 0 * B 2 2 - B 1 2 * B 2 0 ≤ 2 ^ 35 := by constructor <;> nlinarith
    have m3 : -(2 ^ 35 : Int) ≤ B 1 0 * B 2 1 - B 1 1 * B 2 0 ∧ B 1 0 * B 2 1 - B 1 1 * B 2 0 ≤ 2 ^ 35 := by constructor <;> nlinarith
    rw [hdet_eq]; constructor <;> nlinarith
  have habs_b : |B.det| ≤ 2 ^ 55 := abs_le.mpr hdet_b
  have h0 : Reaches reg image s0 0 0 0 (RF.ofState s0) s0.getMem := reaches_init reg image s0 rfl
  have h1 := step_ADDI (rd := .x1) (rs1 := .x12) (v := 0#64) h0 (by decide) rfl (by change s0.getReg .x12 + _ = _; rw [h12_eq]; decide)
  have h2 := step_BNE_not_taken (rs1 := .x1) (rs2 := .x0) h1 (by decide) rfl rfl
  have h3 := step_LD (rd := .x1) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) (v := BitVec.ofInt 64 (B 0 0)) h2 (by decide) rfl (by change s0.getReg .x10 + 8#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 0 0)
  have h4 := step_LD (rd := .x2) (rs1 := .x10) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) (v := BitVec.ofInt 64 (B 0 1)) h3 (by decide) rfl (by change s0.getReg .x10 + 16#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 16 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 0 1)
  have h5 := step_LD (rd := .x3) (rs1 := .x10) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) (v := BitVec.ofInt 64 (B 0 2)) h4 (by decide) rfl (by change s0.getReg .x10 + 24#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 24 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 0 2)
  have h6 := step_LD (rd := .x4) (rs1 := .x10) (off := 32#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) (v := BitVec.ofInt 64 (B 1 0)) h5 (by decide) rfl (by change s0.getReg .x10 + 32#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 32 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 1 0)
  have h7 := step_LD (rd := .x5) (rs1 := .x10) (off := 40#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40)) (v := BitVec.ofInt 64 (B 1 1)) h6 (by decide) rfl (by change s0.getReg .x10 + 40#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 40 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 1 1)
  have h8 := step_LD (rd := .x6) (rs1 := .x10) (off := 48#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48)) (v := BitVec.ofInt 64 (B 1 2)) h7 (by decide) rfl (by change s0.getReg .x10 + 48#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 48 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 1 2)
  have h9 := step_LD (rd := .x7) (rs1 := .x10) (off := 56#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 56)) (v := BitVec.ofInt 64 (B 2 0)) h8 (by decide) rfl (by change s0.getReg .x10 + 56#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 56 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 2 0)
  have h10 := step_LD (rd := .x8) (rs1 := .x10) (off := 64#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 64)) (v := BitVec.ofInt 64 (B 2 1)) h9 (by decide) rfl (by change s0.getReg .x10 + 64#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 64 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 2 1)
  have h11 := step_LD (rd := .x9) (rs1 := .x10) (off := 72#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 72)) (v := BitVec.ofInt 64 (B 2 2)) h10 (by decide) rfl (by change s0.getReg .x10 + 72#64 = _; rw [h10_eq, ← BitVec.ofNat_add]) (permits_in (k := 3) hp0 hp3 72 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (initial_entry hp0 hkp hp3 B 2 2)
  have h12 := step_MUL (rd := .x13) (rs1 := .x5) (rs2 := .x9) (v := BitVec.ofInt 64 (B 1 1 * B 2 2)) h11 (by decide) rfl (ofInt_mul _ _)
  have h13 := step_MUL (rd := .x30) (rs1 := .x6) (rs2 := .x8) (v := BitVec.ofInt 64 (B 1 2 * B 2 1)) h12 (by decide) rfl (ofInt_mul _ _)
  have h14 := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := BitVec.ofInt 64 (B 1 1 * B 2 2 - B 1 2 * B 2 1)) h13 (by decide) rfl (ofInt_sub _ _)
  have h15 := step_MUL (rd := .x13) (rs1 := .x1) (rs2 := .x13) (v := BitVec.ofInt 64 (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1))) h14 (by decide) rfl (ofInt_mul _ _)
  have h16 := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x9) (v := BitVec.ofInt 64 (B 1 0 * B 2 2)) h15 (by decide) rfl (ofInt_mul _ _)
  have h17 := step_MUL (rd := .x31) (rs1 := .x6) (rs2 := .x7) (v := BitVec.ofInt 64 (B 1 2 * B 2 0)) h16 (by decide) rfl (ofInt_mul _ _)
  have h18 := step_SUB (rd := .x30) (rs1 := .x30) (rs2 := .x31) (v := BitVec.ofInt 64 (B 1 0 * B 2 2 - B 1 2 * B 2 0)) h17 (by decide) rfl (ofInt_sub _ _)
  have h19 := step_MUL (rd := .x30) (rs1 := .x2) (rs2 := .x30) (v := BitVec.ofInt 64 (B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0))) h18 (by decide) rfl (ofInt_mul _ _)
  have h20 := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := BitVec.ofInt 64 (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) - B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0))) h19 (by decide) rfl (ofInt_sub _ _)
  have h21 := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x8) (v := BitVec.ofInt 64 (B 1 0 * B 2 1)) h20 (by decide) rfl (ofInt_mul _ _)
  have h22 := step_MUL (rd := .x31) (rs1 := .x5) (rs2 := .x7) (v := BitVec.ofInt 64 (B 1 1 * B 2 0)) h21 (by decide) rfl (ofInt_mul _ _)
  have h23 := step_SUB (rd := .x30) (rs1 := .x30) (rs2 := .x31) (v := BitVec.ofInt 64 (B 1 0 * B 2 1 - B 1 1 * B 2 0)) h22 (by decide) rfl (ofInt_sub _ _)
  have h24 := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x30) (v := BitVec.ofInt 64 (B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0))) h23 (by decide) rfl (ofInt_mul _ _)
  have h25 := step_ADD (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := BitVec.ofInt 64 B.det) h24 (by decide) rfl (by rw [hdet_eq]; exact ofInt_add _ _)
  have h27_ex : ∃ st cy rf27, st ≤ 27 ∧ cy ≤ 36 ∧
      rf27.r1 = BitVec.ofInt 64 (B 0 0) ∧ rf27.r4 = BitVec.ofInt 64 (B 1 0) ∧ rf27.r7 = BitVec.ofInt 64 (B 2 0) ∧
      rf27.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80) ∧ rf27.r13 = BitVec.ofInt 64 |B.det| ∧
      Reaches reg image s0 27 st cy rf27 s0.getMem := by
    by_cases hpos : 0 ≤ B.det
    · have hge : ¬ (BitVec.slt (BitVec.ofInt 64 B.det) 0#64 = true) := by
        change ¬ (BitVec.slt (BitVec.ofInt 64 B.det) (BitVec.ofInt 64 0) = true)
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h26 := step_BGE_taken (rs1 := .x13) (rs2 := .x0) (target := 27) h25 (by decide) rfl hge (by decide)
      exact ⟨26, 35, _, by omega, by omega, rfl, rfl, rfl, h11_eq, by rw [abs_of_nonneg hpos]; rfl, h26⟩
    · have hlt : BitVec.slt (BitVec.ofInt 64 B.det) 0#64 = true := by
        change BitVec.slt (BitVec.ofInt 64 B.det) (BitVec.ofInt 64 0) = true
        rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      have h26 := step_BGE_not_taken (rs1 := .x13) (rs2 := .x0) h25 (by decide) rfl hlt
      have h27 := step_SUB (rd := .x13) (rs1 := .x0) (rs2 := .x13) (v := BitVec.ofInt 64 |B.det|)
        h26 (by decide) rfl (by change BitVec.ofInt 64 0 - BitVec.ofInt 64 B.det = _; rw [ofInt_sub, abs_of_neg (by omega)]; congr 1; omega)
      exact ⟨27, 36, _, by omega, by omega, rfl, rfl, rfl, h11_eq, rfl, h27⟩
  obtain ⟨st27, cy27, rf27, hst27, hcy27, hr1_27, hr4_27, hr7_27, hr11_27, hr13_27, h27⟩ := h27_ex
  have h28 := step_LUI (rd := .x14) (imm := 64#20) (v := BitVec.ofInt 64 262144) h27 (by decide) rfl (by decide)
  have decode3 : ∀ (s : State) (v0 v1 v2 : Int),
      -(2 ^ 62 : Int) ≤ v0 → v0 ≤ 2 ^ 62 → -(2 ^ 62 : Int) ≤ v1 → v1 ≤ 2 ^ 62 → -(2 ^ 62 : Int) ≤ v2 → v2 ≤ 2 ^ 62 →
      s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80)) = BitVec.ofInt 64 v0 →
      s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88)) = BitVec.ofInt 64 v1 →
      s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96)) = BitVec.ofInt 64 v2 →
      riscvDimensionOutput p 3 GAMMA_NUM GAMMA_DEN s =
        fun i : Fin 3 => if i.val = 0 then v0 else if i.val = 1 then v1 else v2 := by
    intro s v0 v1 v2 h0l h0h h1l h1h h2l h2h hm0 hm1 hm2
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, ↓reduceIte]
      change (s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80))).toInt = v0; rw [hm0]; exact toInt_ofInt_small h0l h0h
    · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      change (s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88))).toInt = v1; rw [hm1]; exact toInt_ofInt_small h1l h1h
    · simp only [riscvDimensionOutput, ow, decodeSigned, riscvDimensionOutputBase, inputBytes, iw, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      change (s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96))).toInt = v2; rw [hm2]; exact toInt_ofInt_small h2l h2h
  by_cases hlarge : 262144 < |B.det|
  · have hlt : BitVec.slt (BitVec.ofInt 64 262144) (BitVec.ofInt 64 |B.det|) = true := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; exact hlarge
    have h29 := step_BLT_taken (rs1 := .x14) (rs2 := .x13) (target := 57) h28 (by decide) rfl
      (by change BitVec.slt (BitVec.ofInt 64 262144) rf27.r13 = true; rw [hr13_27]; exact hlt) (by decide)
    obtain ⟨hex, hm0, hm1, hm2, hcyc⟩ := emit3_halt hp0 hp3 hkp B h29 hr11_27 (by unfold W_CLAIM; omega)
    refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    rw [decode3 _ (B 0 0) (B 1 0) (B 2 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hm0.trans hr1_27) (hm1.trans hr4_27) (hm2.trans hr7_27)]
    have hfun : (fun i : Fin 3 => if i.val = 0 then B 0 0 else if i.val = 1 then B 1 0 else B 2 0) = (fun i => B i ⟨0, by omega⟩) := by
      funext i; fin_cases i <;> rfl
    rw [hfun]; exact k3_largeDet_short B input.1 hb00 hb10 hb20 (by omega)
  · have hsmall : |B.det| ≤ 262144 := by omega
    have hApos : 0 < |B.det| := abs_pos.mpr input.1
    have hge : ¬ (BitVec.slt (BitVec.ofInt 64 262144) (BitVec.ofInt 64 |B.det|) = true) := by
      rw [slt_ofInt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have h29 := step_BLT_not_taken (rs1 := .x14) (rs2 := .x13) h28 (by decide) rfl
      (by change ¬ (BitVec.slt (BitVec.ofInt 64 262144) rf27.r13 = true); rw [hr13_27]; exact hge)
    obtain ⟨st37, cy37, rf37, hst37, hcy37, hcy37z, hr1_37, hr4_37, hr7_37, hr11_37, hr13_37, h37⟩ :=
      centered_block_r0 h29 hr1_27 hr13_27 hb00 hApos hsmall
    obtain ⟨st45, cy45, rf45, hst45, hcy45, hcy45z, hr4_45, hr1_45, hr7_45, hr11_45, hr13_45, h45⟩ :=
      centered_block_r1 h37 (hr4_37.trans hr4_27) (hr13_37.trans hr13_27) hb10 hApos hsmall
    obtain ⟨st53, cy53, rf53, hst53, hcy53, hcy53z, hr7_53, hr1_53, hr4_53, hr11_53, hr13_53, h53⟩ :=
      centered_block_r2 h45 (hr7_45.trans (hr7_37.trans hr7_27)) (hr13_45.trans (hr13_37.trans hr13_27)) hb20 hApos hsmall
    set r0 := if |B.det| ≥ 2 * ((B 0 0).tmod |B.det|) then
        (if 2 * ((B 0 0).tmod |B.det|) + |B.det| ≥ 0 then (B 0 0).tmod |B.det| else (B 0 0).tmod |B.det| + |B.det|)
      else (B 0 0).tmod |B.det| - |B.det|
    set r1 := if |B.det| ≥ 2 * ((B 1 0).tmod |B.det|) then
        (if 2 * ((B 1 0).tmod |B.det|) + |B.det| ≥ 0 then (B 1 0).tmod |B.det| else (B 1 0).tmod |B.det| + |B.det|)
      else (B 1 0).tmod |B.det| - |B.det|
    set r2 := if |B.det| ≥ 2 * ((B 2 0).tmod |B.det|) then
        (if 2 * ((B 2 0).tmod |B.det|) + |B.det| ≥ 0 then (B 2 0).tmod |B.det| else (B 2 0).tmod |B.det| + |B.det|)
      else (B 2 0).tmod |B.det| - |B.det|
    obtain ⟨⟨q0, hq0⟩, hb0, hr0_lo, hr0_hi, hdiv0⟩ := centered_rem_spec (B 0 0) |B.det| hApos hsmall
    obtain ⟨⟨q1, hq1⟩, hb1, hr1_lo, hr1_hi, hdiv1⟩ := centered_rem_spec (B 1 0) |B.det| hApos hsmall
    obtain ⟨⟨q2, hq2⟩, hb2, hr2_lo, hr2_hi, hdiv2⟩ := centered_rem_spec (B 2 0) |B.det| hApos hsmall
    have hr1_53' : rf53.r1 = BitVec.ofInt 64 r0 := hr1_53.trans (hr1_45.trans hr1_37)
    have hr4_53' : rf53.r4 = BitVec.ofInt 64 r1 := hr4_53.trans hr4_45
    have hr11_53' : rf53.r11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80) := hr11_53.trans (hr11_45.trans (hr11_37.trans hr11_27))
    have hr13_53' : rf53.r13 = BitVec.ofInt 64 |B.det| := hr13_53.trans (hr13_45.trans (hr13_37.trans hr13_27))
    have h54 := step_OR (rd := .x14) (rs1 := .x1) (rs2 := .x4) (v := (BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1))
      h53 (by decide) rfl (by change (rf53.r1 ||| rf53.r4) = _; rw [hr1_53', hr4_53'])
    have h55 := step_OR (rd := .x14) (rs1 := .x14) (rs2 := .x7) (v := ((BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) ||| BitVec.ofInt 64 r2))
      h54 (by decide) rfl (by change ((BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) ||| rf53.r7) = _; rw [hr7_53])
    by_cases hnz : r0 ≠ 0 ∨ r1 ≠ 0 ∨ r2 ≠ 0
    · have hor_ne : ((BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) ||| BitVec.ofInt 64 r2) ≠ 0#64 := by
        intro h; obtain ⟨h01, hz2⟩ := (or_eq_zero_iff _ _).mp h; obtain ⟨hz0, hz1⟩ := (or_eq_zero_iff _ _).mp h01
        rcases hnz with h | h | h
        · exact h ((ofInt_eq_zero_iff (by omega) (by omega)).mp hz0)
        · exact h ((ofInt_eq_zero_iff (by omega) (by omega)).mp hz1)
        · exact h ((ofInt_eq_zero_iff (by omega) (by omega)).mp hz2)
      have h57 := step_BNE_taken (rs1 := .x14) (rs2 := .x0) (target := 57) h55 (by decide) rfl hor_ne (by decide)
      obtain ⟨hex, hm0, hm1, hm2, hcyc⟩ := emit3_halt hp0 hp3 hkp B h57 hr11_53' (by unfold W_CLAIM; omega)
      refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
      rw [decode3 _ r0 r1 r2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hm0.trans hr1_53') (hm1.trans hr4_53') (hm2.trans hr7_53)]
      exact k3_mod_short B r0 r1 r2 q0 q1 q2 hq0 hq1 hq2 hb0 hb1 hb2 hsmall hnz
    · push_neg at hnz; obtain ⟨hz0, hz1, hz2⟩ := hnz
      have hor_eq : ((BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) ||| BitVec.ofInt 64 r2) = 0#64 := by rw [hz0, hz1, hz2]; rfl
      have h56 := step_BNE_not_taken (rs1 := .x14) (rs2 := .x0) h55 (by decide) rfl hor_eq
      have h57 := step_ADDI (rd := .x1) (rs1 := .x13) (imm := 0#12) (v := BitVec.ofInt 64 |B.det|) h56 (by decide) rfl
        (by change rf53.r13 + 0#64 = _; rw [hr13_53', BitVec.add_zero])
      obtain ⟨hex, hm0, hm1, hm2, hcyc⟩ := emit3_halt hp0 hp3 hkp B h57 hr11_53' (by unfold W_CLAIM; omega)
      have _ := hcy37z hz0; have _ := hcy45z hz1; have _ := hcy53z hz2
      refine ⟨hex, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
      rw [decode3 _ |B.det| 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hm0
          (by rw [hm1]; change rf53.r4 = _; rw [hr4_53', hz1]) (by rw [hm2]; change rf53.r7 = _; rw [hr7_53, hz2])]
      have hfun : (fun i : Fin 3 => if i.val = 0 then |B.det| else if i.val = 1 then 0 else 0) =
          (fun i : Fin 3 => if i.val = 0 then |B.det| else 0) := by funext i; fin_cases i <;> rfl
      rw [hfun]; exact k3_rescue_short B input.1 hb00 hb10 hb20 (hdiv0.mp hz0) (hdiv1.mp hz1) (hdiv2.mp hz2)

end HermiteSVP.Dim3Mod
