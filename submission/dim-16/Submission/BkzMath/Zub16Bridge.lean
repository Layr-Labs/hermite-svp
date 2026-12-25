import Submission.Blichfeldt1914
import Submission.AnthropicLattice.CohnElkiesCerts
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.ZubrilinaDataA
import Submission.BkzMath.ZubrilinaDataB
import Submission.BkzMath.ZubrilinaData16High

/-!
# Unified Zubrilina (2026) + Blichfeldt + CE(8) Hermite Short-Vector Bridge (`1 ≤ k ≤ 16`)

For any `k ∈ [1, 16]` and any full-rank integer lattice basis `B : Basis k`, yields a nonzero
lattice vector `w ∈ L(B)` with `‖w‖² ≤ (zubSqBoundNum k / 1000000) * |det B|^(2/k)`:
- `k ∈ {1, 2, 3, 4}`: Blichfeldt (1914), bounded by `1565000 / 1000000 = 1.565`,
- `k ∈ {5, 6, 7}`: clean-room Zubrilina Theorem 1 (`arXiv:2610.35830`) SOS certificates,
- `k = 8`: kernel-verified Cohn–Elkies `d = 8` (`(1414475/1000000)^2 ≤ 2000740 / 1000000`),
- `k ∈ {9, ..., 16}`: clean-room Zubrilina Theorem 1 (`arXiv:2610.35830`) SOS certificates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.Zub16Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge
open HermiteSVP.Bkz.ZubrilinaDataA
open HermiteSVP.Bkz.ZubrilinaDataB

/-- Squared Hermite-constant numerator over `10^6` for `1 ≤ k ≤ 16` (strictly monotone for `k ≥ 4`). -/
def zubSqNum16 : Nat → Nat
  | 1 => 1565000 | 2 => 1565000 | 3 => 1565000 | 4 => 1565000
  | 5 => 1575240 | 6 => 1719770 | 7 => 1863390 | 8 => 2000740
  | 9 => 2114410 | 10 => 2221470 | 11 => 2330570 | 12 => 2442410
  | 13 => 2558010 | 14 => 2675820 | 15 => 2797000 | 16 => 2919870
  | _ => 0

theorem zubSqNum16_mono {k N : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 16) :
    zubSqNum16 k ≤ zubSqNum16 N := by
  have hk16 : k ≤ 16 := hkN.trans hN
  interval_cases N <;> interval_cases k <;> decide

private theorem blichfeldt_le4 {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((1565000 : ℝ) / 1000000) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  interval_cases k
  · -- k = 1: (2/pi) * Gamma(5/2)^2 = (2/pi) * (3/4 * sqrt(pi))^2 = 9/8 = 1.125
    have hG : Real.Gamma ((1 : ℝ) / 2 + 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (1 : ℝ) / 2 + 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
      ring
    rw [show ((1 : Nat) : ℝ) = 1 by norm_num, hG, show (2 : ℝ) / 1 = (2 : Nat) by norm_num,
        Real.rpow_natCast, mul_pow, Real.sq_sqrt hpi_pos.le]
    have : 2 / Real.pi * ((3 / 4 : ℝ) ^ 2 * Real.pi) = 9 / 8 := by field_simp [hpi_pos.ne']; ring
    rw [this]; norm_num
  · -- k = 2: (2/pi) * Gamma(3)^1 = 4/pi <= 4/3.141592 <= 1.274
    have hG : Real.Gamma ((2 : ℝ) / 2 + 2) = 2 := by
      rw [show (2 : ℝ) / 2 + 2 = ((2 : Nat) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((2 : Nat) : ℝ) = 2 by norm_num, hG, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    linarith
  · -- k = 3: (2/pi) * Gamma(7/2)^(2/3); Gamma(7/2) = 15/8 * sqrt(pi) <= 3.33, 3.33^2 = 11.0889 <= 2.24^3 = 11.239424
    have hG : Real.Gamma ((3 : ℝ) / 2 + 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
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
      _ ≤ 1565000 / 1000000 := by norm_num
  · -- k = 4: (2/pi) * Gamma(4)^(1/2) = (2/pi) * sqrt(6) <= (2/3.141592) * 2.45 = 1.5597 <= 1.565
    have hG : Real.Gamma ((4 : ℝ) / 2 + 2) = 6 := by
      rw [show (4 : ℝ) / 2 + 2 = ((3 : Nat) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((4 : Nat) : ℝ) = 4 by norm_num, hG, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hsq6 : Real.sqrt 6 ≤ (2.45 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    calc 2 / Real.pi * Real.sqrt 6
        ≤ (2 / 3.141592) * 2.45 := mul_le_mul h1 hsq6 (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 1565000 / 1000000 := by norm_num

private theorem exists_short_sq_of_blich4 {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((1565000 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_right (blichfeldt_le4 hk1 hk4) (by positivity)

private theorem lift_zub {d : Nat} (hd : 0 < d) {num : Nat} {B : Basis d} (hB : B.det ≠ 0)
    (hUT : ∀ (R : _root_.Matrix (Fin d) (Fin d) ℝ),
      R.IsUpperTriangular → (∀ i : Fin d, 0 < R i i) →
      ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((num : ℝ) / (100000 : ℝ)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ))) :
    ∃ w : Vector d, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ (((num * 10 : Nat) : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_of_upperTriangular hd hB hUT
  refine ⟨w, hw_ne, hw_in, hw_sq.trans ?_⟩
  have hcoeff : ((num : ℝ) / (100000 : ℝ)) = (((num * 10 : Nat) : ℝ) / 1000000) := by push_cast; ring
  rw [hcoeff]

/-- Exact short-vector existence for every `1 ≤ k ≤ 16` with squared multiplier `zubSqNum16 k / 10^6`. -/
theorem exists_short_sq_zub16 {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((zubSqNum16 k : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  by_cases hk4 : k ≤ 4
  · have hnum : zubSqNum16 k = 1565000 := by interval_cases k <;> decide
    rw [hnum]; exact exists_short_sq_of_blich4 hk1 hk4 hB
  · have hk5 : 5 ≤ k := by omega
    interval_cases k
    · have h := lift_zub (by decide) hB zubBound_5; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_6; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_7; simpa [zubSqNum16] using h
    · obtain ⟨w, hw_ne, hw_in, hw_sq⟩ :=
        HermiteSVP.AnthropicLattice.CohnElkies.exists_short_sq_dim8_tight hB
      refine ⟨w, hw_ne, hw_in, hw_sq.trans ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold zubSqNum16; norm_num
    · have h := lift_zub (by decide) hB zubBound_9; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_10; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_11; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_12; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_13; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_14; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB zubBound_15; simpa [zubSqNum16] using h
    · have h := lift_zub (by decide) hB HermiteSVP.Bkz.ZubrilinaData16High.zubBound_16; simpa [zubSqNum16] using h

/-- Unified `HermiteLengthBound` for any `1 ≤ k ≤ N ≤ 16` whenever `zubSqNum16 N / 10^6 ≤ (a / b)^2`. -/
theorem exists_short_sq_zub_of_le {N a b k : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 16)
    (hsq : (zubSqNum16 N : ℝ) / 1000000 ≤ ((a : ℝ) / (b : ℝ)) ^ 2)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_zub16 hk1 (hkN.trans hN) hB
  have hmono : (zubSqNum16 k : ℝ) / 1000000 ≤ (zubSqNum16 N : ℝ) / 1000000 := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (zubSqNum16_mono hk1 hkN hN)) (by norm_num)
  exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right (hmono.trans hsq) (by positivity))⟩

end HermiteSVP.Bkz.Zub16Bridge
