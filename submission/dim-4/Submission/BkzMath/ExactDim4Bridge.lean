import Mathlib.Analysis.Real.Pi.Bounds
import Submission.Blichfeldt1914
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.VoronoiExact34

/-!
# Exact Korkine–Zolotarev Hermite Short-Vector Bridge (`1 ≤ k ≤ 4`)

For any `k ∈ [1, 4]` and any full-rank integer lattice basis `B : Basis k`, yields a nonzero
lattice vector `w ∈ L(B)` with `‖w‖² ≤ (a / b)² * |det B|^(2/k)` whenever `(2 : ℝ) ≤ (a / b)^4`
(i.e. `a / b ≥ γ_4 = 2^(1/4) = 1.1892071150027210667...`):
- `k ∈ {1, 2}`: Blichfeldt (1914), bounded by `13 / 10 = 1.3 < √2`,
- `k = 3`: exact Voronoi `A_3` proof `exactHermite_3` (`γ_3² ≤ 2^(1/3) < √2`),
- `k = 4`: exact Voronoi `D_4 + A_4` proof `exactHermite_4` (`γ_4² ≤ 4^(1/4) = √2`, Korkine–Zolotarev 1872!).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ExactDim4Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge
open HermiteSVP.Bkz.VoronoiExact34

private theorem blichfeldt_le2 {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((13 : ℝ) / 10) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  interval_cases k
  · have hG : Real.Gamma ((1 : ℝ) / 2 + 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (1 : ℝ) / 2 + 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
      ring
    rw [show ((1 : Nat) : ℝ) = 1 by norm_num, hG, show (2 : ℝ) / 1 = (2 : Nat) by norm_num,
        Real.rpow_natCast, mul_pow, Real.sq_sqrt hpi_pos.le]
    have : 2 / Real.pi * ((3 / 4 : ℝ) ^ 2 * Real.pi) = 9 / 8 := by field_simp [hpi_pos.ne']; ring
    rw [this]; norm_num
  · have hG : Real.Gamma ((2 : ℝ) / 2 + 2) = 2 := by
      rw [show (2 : ℝ) / 2 + 2 = ((2 : Nat) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((2 : Nat) : ℝ) = 2 by norm_num, hG, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    linarith

private theorem exists_short_sq_of_blich2 {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((13 : ℝ) / 10) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  let A : Matrix (Fin k) (Fin k) ℝ := B.map (Int.cast : Int → ℝ)
  have hmap : A.det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  have hdetA : A.det ≠ 0 := by rw [hmap]; exact Int.cast_ne_zero.mpr hB
  obtain ⟨c, hc_ne, hblich⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 A hdetA
  let w : Vector k := fun r => ∑ j : Fin k, B r j * c j
  have hw_in : InLattice B w := ⟨c, fun _ => rfl⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hmul0 : A.mulVec (fun j => (c j : ℝ)) = 0 := by
      funext r
      have hr : ∑ j : Fin k, B r j * c j = 0 := congrFun hw0 r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have : (∑ j : Fin k, (B r j : ℝ) * (c j : ℝ)) = ((∑ j : Fin k, B r j * c j : Int) : ℝ) := by
        push_cast; rfl
      rw [this, hr, Int.cast_zero]
    let Alin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
      Matrix.toLin' A |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
    have hc0 : (fun j : Fin k => (c j : ℝ)) = 0 := Alin.injective (by change A.mulVec _ = Alin 0; rw [hmul0, map_zero])
    exact hc_ne (funext fun j => Int.cast_eq_zero.mp (congrFun hc0 j))
  have hsq_cast : (squaredNorm w : ℝ) = ∑ i : Fin k, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    unfold squaredNorm w; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A, Matrix.mulVec, dotProduct]
  have hdet_eq : |A.det| = (|B.det| : ℝ) := by rw [hmap, ← Int.cast_abs]
  rw [hdet_eq] at hblich
  refine ⟨w, hw_ne, hw_in, hsq_cast.le.trans (hblich.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (blichfeldt_le2 hk1 hk2) (by positivity)

private theorem rpow_le_of_pow2_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt; push Not at hlt
  have hstrict : y ^ 2 < x ^ 2 := pow_lt_pow_left₀ hlt hy (by decide : 2 ≠ 0)
  linarith

private theorem rpow_le_of_pow6_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 6 ≤ y ^ 6) : x ≤ y := by
  by_contra hlt; push Not at hlt
  have hstrict : y ^ 6 < x ^ 6 := pow_lt_pow_left₀ hlt hy (by decide : 6 ≠ 0)
  linarith

theorem exists_short_sq_exact4_of_le {a b k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpow4 : (2 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 4)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hab2_nn : (0 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := sq_nonneg _
  have hab4 : (2 : ℝ) ≤ (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 := by
    rw [← pow_mul]; norm_num; exact hpow4
  by_cases hk2 : k ≤ 2
  · obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_blich2 hk1 hk2 hB
    have h13_le : ((13 : ℝ) / 10) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      refine rpow_le_of_pow2_le (by norm_num) hab2_nn ?_
      exact (by norm_num : ((13 : ℝ) / 10) ^ 2 ≤ 2).trans hab4
    exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h13_le (by positivity))⟩
  · by_cases hk3 : k = 3
    · subst hk3
      obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular (by decide) hB exactHermite_3
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        refine rpow_le_of_pow6_le (by positivity) hab2_nn ?_
        have hlhs : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (6 : Nat) = 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (1 : ℝ) / 3 * (6 : Nat) = (2 : Nat) by norm_num, Real.rpow_natCast]
          norm_num
        have hrhs : (8 : ℝ) ≤ (((a : ℝ) / (b : ℝ)) ^ 2) ^ 6 := by
          have : (2 : ℝ) ^ 3 ≤ ((((a : ℝ) / (b : ℝ)) ^ 2) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hab4 3
          rw [← pow_mul] at this
          norm_num at this ⊢; exact this
        linarith
      exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h2_le (by positivity))⟩
    · have hk_eq : k = 4 := by omega
      subst hk_eq
      obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular (by decide) hB exactHermite_4
      have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        refine rpow_le_of_pow2_le (by positivity) hab2_nn ?_
        have hlhs : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : Nat) = 2 := by
          have hsq : (((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : Nat)) ^ (2 : Nat) = (2 : ℝ) ^ (2 : Nat) := by
            rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show (1 : ℝ) / 4 * ((2 * 2 : Nat) : ℝ) = (1 : Nat) by norm_num, Real.rpow_natCast]
            norm_num
          nlinarith [sq_nonneg (((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : Nat) - 2),
            pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((1 : ℝ) / 4)) 2]
        linarith
      exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h4_le (by positivity))⟩

end HermiteSVP.Bkz.ExactDim4Bridge
