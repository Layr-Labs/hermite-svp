import Submission.Blichfeldt1914
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.ThreePointData7

/-!
# Unified Three-Point SDP + Blichfeldt Hermite Short-Vector Bridge (`1 ≤ k ≤ 7`)

For any `k ∈ [1, 7]` and any full-rank integer lattice basis `B : Basis k`, yields a nonzero
lattice vector `w ∈ L(B)` with `‖w‖² ≤ (threePtSqNum7 k / 1000000) * |det B|^(2/k)`:
- `k ∈ {1..6}`: Blichfeldt (1914), bounded by `1837000 / 1000000 = 1.837`,
- `k = 7`: clean-room Cohn–de Laat–Salmon (`arXiv:2206.15373`, Theorem 1.4) three-point
  lattice-packing SDP certificate (`1856766 / 1000000`, `γ₇ ≤ 1.362633`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ThreePt7Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge
open HermiteSVP.Bkz.ThreePointData7

def threePtSqNum7 : Nat → Nat
  | 1 => 1837000 | 2 => 1837000 | 3 => 1837000 | 4 => 1837000 | 5 => 1837000 | 6 => 1837000
  | 7 => 1856766
  | _ => 0

theorem threePtSqNum7_mono {k N : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 7) :
    threePtSqNum7 k ≤ threePtSqNum7 N := by
  have hk7 : k ≤ 7 := hkN.trans hN
  interval_cases N <;> interval_cases k <;> decide

private theorem blichfeldt_le6 {k : Nat} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((1837000 : ℝ) / 1000000) := by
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
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 3 ≠ 0); linarith
      exact h1.trans h2
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    rw [show ((3 : Nat) : ℝ) = 3 by norm_num]
    calc 2 / Real.pi * Real.Gamma (3 / 2 + 2) ^ ((2 : ℝ) / 3)
        ≤ (2 / 3.141592) * 2.24 := mul_le_mul h1 hpow_le (Real.rpow_nonneg hG_nn _) (by norm_num)
      _ ≤ 1837000 / 1000000 := by norm_num
  · have hG : Real.Gamma ((4 : ℝ) / 2 + 2) = 6 := by
      rw [show (4 : ℝ) / 2 + 2 = ((3 : Nat) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((4 : Nat) : ℝ) = 4 by norm_num, hG, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hsq6 : Real.sqrt 6 ≤ (2.4495 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    calc 2 / Real.pi * Real.sqrt 6
        ≤ (2 / 3.141592) * 2.4495 := mul_le_mul h1 hsq6 (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 1837000 / 1000000 := by norm_num
  · have hG : Real.Gamma ((5 : ℝ) / 2 + 2) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
      rw [show (5 : ℝ) / 2 + 2 = (7 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
      ring
    have hsqrt_le : Real.sqrt Real.pi ≤ (1.773 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [show (3.141593 : ℝ) ≤ (1.773 : ℝ) ^ 2 by norm_num]⟩
    have hG_le : Real.Gamma ((5 : ℝ) / 2 + 2) ≤ (11.64 : ℝ) := by rw [hG]; linarith
    have hG_nn : 0 ≤ Real.Gamma ((5 : ℝ) / 2 + 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
    have hpow_le : Real.Gamma ((5 : ℝ) / 2 + 2) ^ ((2 : ℝ) / 5) ≤ (2.67 : ℝ) := by
      have h1 : Real.Gamma ((5 : ℝ) / 2 + 2) ^ ((2 : ℝ) / 5) ≤ (11.64 : ℝ) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow hG_nn hG_le (by norm_num)
      have h2 : (11.64 : ℝ) ^ ((2 : ℝ) / 5) ≤ (2.67 : ℝ) := by
        have h3 : ((11.64 : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : Nat) ≤ (2.67 : ℝ) ^ (5 : Nat) := by
          rw [← Real.rpow_natCast ((11.64 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
              show (2 : ℝ) / 5 * (5 : Nat) = (2 : Nat) by norm_num, Real.rpow_natCast]
          norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 5 ≠ 0); linarith
      exact h1.trans h2
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    rw [show ((5 : Nat) : ℝ) = 5 by norm_num]
    calc 2 / Real.pi * Real.Gamma (5 / 2 + 2) ^ ((2 : ℝ) / 5)
        ≤ (2 / 3.141592) * 2.67 := mul_le_mul h1 hpow_le (Real.rpow_nonneg hG_nn _) (by norm_num)
      _ ≤ 1837000 / 1000000 := by norm_num
  · have hG : Real.Gamma ((6 : ℝ) / 2 + 2) = 24 := by
      rw [show (6 : ℝ) / 2 + 2 = ((4 : Nat) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((6 : Nat) : ℝ) = 6 by norm_num, hG, show (2 : ℝ) / 6 = 1 / 3 by norm_num]
    have hpow_le : (24 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2.885 : ℝ) := by
      have h3 : ((24 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : Nat) ≤ (2.885 : ℝ) ^ (3 : Nat) := by
        rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
            show (1 : ℝ) / 3 * (3 : Nat) = 1 by norm_num, Real.rpow_one]
        norm_num
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 3 ≠ 0); linarith
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    calc 2 / Real.pi * (24 : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (2 / 3.141592) * 2.885 := mul_le_mul h1 hpow_le (by positivity) (by norm_num)
      _ ≤ 1837000 / 1000000 := by norm_num

private theorem exists_short_sq_of_blich6 {k : Nat} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((1837000 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_right (blichfeldt_le6 hk1 hk6) (by positivity)

theorem exists_short_sq_threept_of_le {N a b k : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 7)
    (hsq : (threePtSqNum7 N : ℝ) / 1000000 ≤ ((a : ℝ) / (b : ℝ)) ^ 2)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hk7 : k ≤ 7 := hkN.trans hN
  have hbase : ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((threePtSqNum7 k : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    by_cases hk6 : k ≤ 6
    · have hnum : threePtSqNum7 k = 1837000 := by interval_cases k <;> decide
      rw [hnum]; exact exists_short_sq_of_blich6 hk1 hk6 hB
    · have hk_eq : k = 7 := by omega
      subst hk_eq
      simpa [threePtSqNum7] using exists_short_sq_of_upperTriangular (by decide) hB threePtBound_7
  obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := hbase
  have hmono : (threePtSqNum7 k : ℝ) / 1000000 ≤ (threePtSqNum7 N : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (threePtSqNum7_mono hk1 hkN hN)) (by norm_num)
  exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right (hmono.trans hsq) (by positivity))⟩

end HermiteSVP.Bkz.ThreePt7Bridge
