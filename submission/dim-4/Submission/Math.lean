import Challenge
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace HermiteSVP.Dim4

theorem col0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (fun i => B i ⟨0, hk⟩) :=
  ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => by simp [mul_ite]⟩

theorem col0_ne_zero {k : Nat} (hk : 0 < k) (B : Basis k) (hdet : B.det ≠ 0) :
    (fun i => B i ⟨0, hk⟩) ≠ 0 :=
  fun hz => hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hz i))

theorem det_e0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (fun i => if i.val = 0 then B.det else 0) := by
  refine ⟨fun j => B.adjugate j ⟨0, hk⟩, fun i => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate B) i) ⟨0, hk⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h.symm

theorem det_e0_ne_zero {k : Nat} (hk : 0 < k) (B : Basis k) (hdet : B.det ≠ 0) :
    (fun i : Fin k => if i.val = 0 then B.det else 0) ≠ 0 := by
  intro hz; have h0 := congrFun hz ⟨0, hk⟩; simp at h0; exact hdet h0

theorem squaredNorm_det_e0 {k : Nat} (hk : 0 < k) (B : Basis k) :
    squaredNorm (fun i : Fin k => if i.val = 0 then B.det else 0) = B.det ^ 2 := by
  unfold squaredNorm
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro i _ hne; have : i.val ≠ 0 := fun hv => hne (Fin.ext hv); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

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

theorem smallDet_short {k : Nat} (hk : 0 < k) (hk4 : k ≤ 4) (B : Basis k)
    (hdet : B.det ≠ 0) (hsmall : |B.det| ≤ 262144) :
    HermiteShortVector 115853 10 B (fun i => if i.val = 0 then B.det else 0) := by
  refine ⟨det_e0_ne_zero hk B hdet, det_e0_inLattice hk B, hermiteLengthBound_of_pow_rat hk (by decide) B _ ?_⟩
  rw [squaredNorm_det_e0 hk B]
  have h1 : B.det ^ 2 ≤ 262144 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  have hpos : (0 : Int) ≤ B.det ^ 2 := sq_nonneg _
  have hstep : (B.det ^ 2) ^ k * ((10 : Int) ^ (2 * k)) = ((B.det ^ 2) ^ (k - 1) * ((10 : Int) ^ (2 * k))) * B.det ^ 2 := by
    have : (B.det ^ 2) ^ k = (B.det ^ 2) ^ (k - 1) * B.det ^ 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [this]; ring
  push_cast
  rw [hstep]
  apply mul_le_mul_of_nonneg_right _ hpos
  have hle : (B.det ^ 2) ^ (k - 1) ≤ (262144 ^ 2 : Int) ^ (k - 1) := pow_le_pow_left₀ hpos h1 (k - 1)
  have hle2 : (B.det ^ 2) ^ (k - 1) * ((10 : Int) ^ (2 * k)) ≤ (262144 ^ 2 : Int) ^ (k - 1) * ((10 : Int) ^ (2 * k)) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  refine hle2.trans ?_
  interval_cases k <;> norm_num

theorem largeDet_short {k p : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4) (B : Basis k)
    (input : RiscvDimensionInput p B) (hlarge : 262145 ≤ |B.det|) :
    HermiteShortVector 115853 10 B (fun i => B i ⟨0, hk⟩) := by
  refine ⟨col0_ne_zero hk B input.1, col0_inLattice hk B, hermiteLengthBound_of_pow_rat hk (by decide) B _ ?_⟩
  have hp0 : 0 < p := by omega
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> decide
  have hentry (i : Fin k) : (B i ⟨0, hk⟩) ^ 2 ≤ (131071 : Int) ^ 2 := by
    have hlt := input.2 i ⟨0, hk⟩; rw [hbits] at hlt
    have habs : (B i ⟨0, hk⟩).natAbs ≤ 131071 := by omega
    have hi : |B i ⟨0, hk⟩| ≤ (131071 : Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast habs
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hsn : squaredNorm (fun i => B i ⟨0, hk⟩) ≤ (k : Int) * (131071 : Int) ^ 2 := by
    calc squaredNorm (fun i => B i ⟨0, hk⟩) ≤ ∑ _ : Fin k, (131071 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hentry i
      _ = (k : Int) * (131071 : Int) ^ 2 := by simp
  have hsn_nn : (0 : Int) ≤ squaredNorm (fun i => B i ⟨0, hk⟩) := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdet2 : (262145 : Int) ^ 2 ≤ B.det ^ 2 := by rw [← sq_abs B.det]; exact pow_le_pow_left₀ (by norm_num) hlarge 2
  have h1 : (squaredNorm (fun i => B i ⟨0, hk⟩)) ^ k * ((10 : Int) ^ (2 * k)) ≤ ((k : Int) * (131071 : Int) ^ 2) ^ k * ((10 : Int) ^ (2 * k)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsn_nn hsn k) (by positivity)
  have h2 : ((115853 : Int) ^ (2 * k)) * (262145 : Int) ^ 2 ≤ ((115853 : Int) ^ (2 * k)) * B.det ^ 2 :=
    mul_le_mul_of_nonneg_left hdet2 (by positivity)
  refine h1.trans (le_trans ?_ h2)
  have hk4 : k ≤ 4 := by omega
  interval_cases k <;> norm_num

theorem k1_short (B : Basis 1) (hdet : B.det ≠ 0) :
    HermiteShortVector 115853 10 B (fun i => B i ⟨0, by omega⟩) := by
  refine ⟨col0_ne_zero (by omega) B hdet, col0_inLattice (by omega) B, hermiteLengthBound_of_pow_rat (by omega) (by decide) B _ ?_⟩
  have hsn : squaredNorm (fun i : Fin 1 => B i ⟨0, by omega⟩) = B 0 0 ^ 2 := by simp [squaredNorm]
  have hd : B.det = B 0 0 := Matrix.det_fin_one B
  rw [hsn, hd, pow_one]; norm_num; nlinarith [sq_nonneg (B 0 0)]

theorem det_eq_fin2 (B : Basis 2) :
    B.det = B 0 0 * B 1 1 - B 1 0 * B 0 1 := by
  rw [Matrix.det_fin_two]; ring

theorem det_eq_fin3 (B : Basis 3) :
    B.det =
      B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
      B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
  rw [Matrix.det_fin_three]; ring

theorem det_eq_fin4_row0 (B : Basis 4) :
    let q01 := B 2 0 * B 3 1 - B 2 1 * B 3 0
    let q02 := B 2 0 * B 3 2 - B 2 2 * B 3 0
    let q03 := B 2 0 * B 3 3 - B 2 3 * B 3 0
    let q12 := B 2 1 * B 3 2 - B 2 2 * B 3 1
    let q13 := B 2 1 * B 3 3 - B 2 3 * B 3 1
    let q23 := B 2 2 * B 3 3 - B 2 3 * B 3 2
    B.det =
      B 0 0 * (B 1 1 * q23 - B 1 2 * q13 + B 1 3 * q12) +
      B 0 1 * (B 1 2 * q03 - B 1 0 * q23 - B 1 3 * q02) +
      B 0 2 * (B 1 0 * q13 - B 1 1 * q03 + B 1 3 * q01) +
      B 0 3 * (B 1 1 * q02 - B 1 0 * q12 - B 1 2 * q01) := by
  dsimp only
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.submatrix_apply, Matrix.det_fin_three]
  dsimp [Fin.succAbove]
  ring

end HermiteSVP.Dim4
