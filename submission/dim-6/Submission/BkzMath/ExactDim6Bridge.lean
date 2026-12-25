import Mathlib.Analysis.Real.Pi.Bounds
import Submission.Blichfeldt1914
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.VoronoiExact45
import Submission.BkzMath.VoronoiExact6

/-!
# Exact Barnes–Korkine–Zolotarev Hermite Short-Vector Bridge (`1 ≤ k ≤ 6`)

For any `k ∈ [1, 6]` and any full-rank integer lattice basis `B : Basis k`, yields a nonzero
lattice vector `w ∈ L(B)` with `‖w‖² ≤ (a / b)² * |det B|^(2/k)` whenever `(64 / 3 : ℝ) ≤ (a / b)^12`
(i.e. `a / b ≥ γ_6 = (64 / 3)^(1/12) = 1.290490742047849284...`):
- `k ∈ {1, 2, 3}`: Blichfeldt (1914), bounded by `143 / 100 = 1.43 < (64/3)^(1/6) = 1.665366...`,
- `k = 4`: exact Voronoi proof `exactHermite_4` (`γ_4² ≤ 4^(1/4) = √2 < (64/3)^(1/6)`),
- `k = 5`: exact Voronoi proof `exactHermite_5` (`γ_5² ≤ 8^(1/5) ≈ 1.5157 < (64/3)^(1/6)`),
- `k = 6`: exact Voronoi proof `exactHermite_6` (`γ_6² ≤ (64/3)^(1/6)`, Barnes 1957!).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ExactDim6Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge
open HermiteSVP.Bkz.VoronoiExact45
open HermiteSVP.Bkz.VoronoiExact6

private theorem blichfeldt_le3 {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((143 : ℝ) / 100) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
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
  · have hG : Real.Gamma ((3 : ℝ) / 2 + 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 + 2 = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
      ring
    have hsqrt_le : Real.sqrt Real.pi ≤ (1.773 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [show (3.141593 : ℝ) ≤ (1.773 : ℝ) ^ 2 by norm_num]⟩
    have hG_le : Real.Gamma ((3 : ℝ) / 2 + 2) ≤ (3.33 : ℝ) := by rw [hG]; linarith
    have hG_nn : 0 ≤ Real.Gamma ((3 : ℝ) / 2 + 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
    have hpow_le : Real.Gamma ((3 : ℝ) / 2 + 2) ^ ((2 : ℝ) / 3) ≤ (2.24 : ℝ) := by
      have h1 : Real.Gamma ((3 : ℝ) / 2 + 2) ^ ((2 : ℝ) / 3) ≤ (3.33 : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hG_nn hG_le (by norm_num)
      have h2 : (3.33 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2.24 : ℝ) := by
        have h3 : ((3.33 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : Nat) ≤ (2.24 : ℝ) ^ (3 : Nat) := by
          rw [← Real.rpow_natCast ((3.33 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
              show (2 : ℝ) / 3 * (3 : Nat) = (2 : Nat) by norm_num, Real.rpow_natCast]
          norm_num
        nlinarith [sq_nonneg ((3.33 : ℝ) ^ ((2 : ℝ) / 3) - 2.24),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3.33) ((2 : ℝ) / 3)]
      exact h1.trans h2
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    rw [show ((3 : Nat) : ℝ) = 3 by norm_num]
    calc 2 / Real.pi * Real.Gamma (3 / 2 + 2) ^ ((2 : ℝ) / 3)
        ≤ (2 / 3.141592) * 2.24 := mul_le_mul h1 hpow_le (Real.rpow_nonneg hG_nn _) (by norm_num)
      _ ≤ 143 / 100 := by norm_num

private theorem exists_short_sq_of_blich3 {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((143 : ℝ) / 100) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_right (blichfeldt_le3 hk1 hk3) (by positivity)

private theorem rpow_le_of_pow6_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 6 ≤ y ^ 6) : x ≤ y := by
  by_contra hlt; push Not at hlt
  have hstrict : y ^ 6 < x ^ 6 := pow_lt_pow_left₀ hlt hy (by decide : 6 ≠ 0)
  linarith

theorem exists_short_sq_exact6_of_le {a b k : Nat} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hpow12 : ((64 : ℝ) / 3) ≤ ((a : ℝ) / (b : ℝ)) ^ 12)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hab2_nn : (0 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := sq_nonneg _
  have hab12 : ((64 : ℝ) / 3) ≤ (((a : ℝ) / (b : ℝ)) ^ 2) ^ 6 := by
    rw [← pow_mul]; norm_num; exact hpow12
  have h64_3_le : ((64 : ℝ) / 3) ^ ((1 : ℝ) / 6) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
    refine rpow_le_of_pow6_le (by positivity) hab2_nn ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (1 : ℝ) / 6 * (6 : Nat) = 1 by norm_num, Real.rpow_one]
    exact hab12
  by_cases hk3 : k ≤ 3
  · obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_blich3 hk1 hk3 hB
    have h143_le : ((143 : ℝ) / 100) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      refine rpow_le_of_pow6_le (by norm_num) hab2_nn ?_
      exact (by norm_num : ((143 : ℝ) / 100) ^ 6 ≤ (64 : ℝ) / 3).trans hab12
    exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h143_le (by positivity))⟩
  · by_cases hk4 : k = 4
    · subst hk4
      obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular (by decide) hB exactHermite_4
      have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        refine rpow_le_of_pow6_le (by positivity) hab2_nn ?_
        have h46 : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 6 ≤ ((64 : ℝ) / 3) := by
          have hpow4 : (((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 6) ^ 4 ≤ ((64 : ℝ) / 3) ^ 4 := by
            rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (1 : ℝ) / 4 * ((6 * 4 : Nat) : ℝ) = (6 : Nat) by norm_num, Real.rpow_natCast]
            norm_num
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ (64 : ℝ) / 3) (by decide : 4 ≠ 0)
          linarith
        exact h46.trans hab12
      exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h4_le (by positivity))⟩
    · by_cases hk5 : k = 5
      · subst hk5
        obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular (by decide) hB exactHermite_5
        have h5_le : (8 : ℝ) ^ ((1 : ℝ) / 5) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
          refine rpow_le_of_pow6_le (by positivity) hab2_nn ?_
          have h56 : ((8 : ℝ) ^ ((1 : ℝ) / 5)) ^ 6 ≤ ((64 : ℝ) / 3) := by
            have hpow5 : (((8 : ℝ) ^ ((1 : ℝ) / 5)) ^ 6) ^ 5 ≤ ((64 : ℝ) / 3) ^ 5 := by
              rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show (1 : ℝ) / 5 * ((6 * 5 : Nat) : ℝ) = (6 : Nat) by norm_num, Real.rpow_natCast]
              norm_num
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ (64 : ℝ) / 3) (by decide : 5 ≠ 0)
            linarith
          exact h56.trans hab12
        exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h5_le (by positivity))⟩
      · have hk_eq : k = 6 := by omega
        subst hk_eq
        obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular (by decide) hB exactHermite_6
        exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right h64_3_le (by positivity))⟩

end HermiteSVP.Bkz.ExactDim6Bridge
