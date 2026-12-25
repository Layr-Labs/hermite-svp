import Submission.Blichfeldt1914
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.ZubData16
import Submission.BkzMath.ZubData17_20
import Submission.BkzMath.ZubData21_23
import Submission.BkzMath.Ce24
import Submission.BkzMath.ZubData25_28
import Submission.BkzMath.ZubData29_31

/-!
# Unified Zubrilina (2026) + Blichfeldt + CE(24) Hermite Short-Vector Bridge (`1 ≤ k ≤ 31`)

For any `1 ≤ k ≤ N ≤ 31` (`N ≥ 17`) and any full-rank integer lattice basis `B : Basis k`,
yields a nonzero lattice vector `w ∈ L(B)` with `‖w‖² ≤ (zubSqNum31 N / 10^6) * |det B|^(2/k)`:
- `1 ≤ k ≤ 15`: Blichfeldt (1914) certified `≤ 3.050 < 3.05914 = zubSqNum31 17 / 10^6`,
- `k = 16`: clean-room Zubrilina `d = 16` (`2.92178`),
- `17 ≤ k ≤ 23`: clean-room Zubrilina Theorem 1 (`arXiv:2610.35830`) SOS certificates,
- `k = 24`: clean-room degree-39 Cohn–Elkies `d = 24` (`4.00109`),
- `25 ≤ k ≤ 31`: clean-room Zubrilina Theorem 1 (`arXiv:2610.35830`) SOS certificates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.Zub31Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge

/-- Squared Hermite-constant numerator over `10^6` for `1 ≤ k ≤ 31`. -/
def zubSqNum31 : Nat → Nat
  | 1 => 3050000
  | 2 => 3050000
  | 3 => 3050000
  | 4 => 3050000
  | 5 => 3050000
  | 6 => 3050000
  | 7 => 3050000
  | 8 => 3050000
  | 9 => 3050000
  | 10 => 3050000
  | 11 => 3050000
  | 12 => 3050000
  | 13 => 3050000
  | 14 => 3050000
  | 15 => 3050000
  | 16 => 2921780
  | 17 => 3059140
  | 18 => 3190590
  | 19 => 3325680
  | 20 => 3466650
  | 21 => 3606340
  | 22 => 3746170
  | 23 => 3877470
  | 24 => 4001090
  | 25 => 4114660
  | 26 => 4223710
  | 27 => 4332890
  | 28 => 4446780
  | 29 => 4556830
  | 30 => 4668870
  | 31 => 4783140
  | _ => 0

theorem zubSqNum31_le_of_le {k N : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN17 : 17 ≤ N) (hN31 : N ≤ 31) :
    zubSqNum31 k ≤ zubSqNum31 N := by
  have hk31 : k ≤ 31 := hkN.trans hN31
  interval_cases N <;> interval_cases k <;> decide

private def oddProd31 (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

private theorem blichfeldt_even_nat15 :
    ∀ m ∈ Finset.Icc 1 7, (m + 1).factorial * 1000000 ^ m ≤ 4790000 ^ m := by
  decide

private theorem blichfeldt_odd_nat15 :
    ∀ m ∈ Finset.range 8,
      (oddProd31 (m + 2)) ^ 2 * 3141593 * 1000000 ^ (2 * m + 1) ≤
        4 ^ (m + 2) * 1000000 * 4790000 ^ (2 * m + 1) := by
  decide

private theorem blichfeldt_le15 {k : Nat} (hk1 : 1 ≤ k) (hk15 : k ≤ 15) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((3050000 : ℝ) / 1000000) := by
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  set C : ℝ := 4790000 / 1000000
  have hC_pos : 0 < C := by positivity
  have hC_le : C ≤ (Real.pi / 2) * ((3050000 : ℝ) / 1000000) := by
    have h1 : (4790000 / 1000000 : ℝ) ≤ (3.141592 / 2 : ℝ) * ((3050000 : ℝ) / 1000000) := by norm_num
    nlinarith
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ C ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hm7 : m ≤ 7 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      have hnat := blichfeldt_even_nat15 m (Finset.mem_Icc.mpr ⟨hm1, hm7⟩)
      have hR : ((m + 1).factorial : ℝ) * (1000000 : ℝ) ^ m ≤ (4790000 : ℝ) ^ m := by exact_mod_cast hnat
      have hle : ((m + 1).factorial : ℝ) ≤ C ^ m := by
        dsimp only [C]; rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ) ^ m)]; exact hR
      exact pow_le_pow_left₀ (by positivity) hle 2
    · have hm8 : m < 8 := by omega
      have hG_half : ∀ r : Nat, Real.Gamma ((r : ℝ) + 1 / 2) =
          ((oddProd31 r : ℝ) / (2 : ℝ) ^ r) * Real.sqrt Real.pi := by
        intro r
        induction r with
        | zero =>
          simp [oddProd31]
          rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.Gamma_one_half_eq
        | succ r ih =>
          rw [Nat.cast_succ, show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
              Real.Gamma_add_one (by positivity), ih]
          have hodd : oddProd31 (r + 1) = oddProd31 r * (2 * r + 1) := by
            unfold oddProd31; rw [Finset.prod_range_succ]
          rw [hodd]; push_cast; rw [pow_succ]; ring
      have hG : Real.Gamma (((2 * m + 1 : Nat) : ℝ) / 2 + 2) =
          ((oddProd31 (m + 2) : ℝ) / (2 : ℝ) ^ (m + 2)) * Real.sqrt Real.pi := by
        rw [show (((2 * m + 1 : Nat) : ℝ) / 2 + 2) = ((m + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
        exact hG_half (m + 2)
      rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have h2pow : ((2 : ℝ) ^ (m + 2)) ^ 2 = (4 : ℝ) ^ (m + 2) := by
        rw [← pow_mul, mul_comm (m + 2) 2, pow_mul]; norm_num
      rw [h2pow]
      have hstep1 : (oddProd31 (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * Real.pi ≤
          (oddProd31 (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnat := blichfeldt_odd_nat15 m (Finset.mem_range.mpr hm8)
      have hR : (oddProd31 (m + 2) : ℝ) ^ 2 * 3141593 * (1000000 : ℝ) ^ (2 * m + 1) ≤
          (4 : ℝ) ^ (m + 2) * 1000000 * (4790000 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hnat
      have hstep2 : (oddProd31 (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) ≤
          C ^ (2 * m + 1) := by
        dsimp only [C]
        rw [div_pow, show (oddProd31 (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) =
            ((oddProd31 (m + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (m + 2) * 1000000) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_comm ((4790000 : ℝ) ^ (2 * m + 1))]
        exact hR
      exact hstep1.trans hstep2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hGrpow : Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤ C := by
    have h1 : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) ≤ (C ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hG_sq_le (by positivity)
    have hL : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) =
        Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (Real.Gamma ((k : ℝ) / 2 + 2)) 2, ← Real.rpow_mul hG_pos.le]
      congr 1
    have hR : (C ^ k) ^ ((k : ℝ)⁻¹) = C := by
      rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC_pos.le, mul_inv_cancel₀ hk0, Real.rpow_one]
    rwa [hL, hR] at h1
  have hmul : (2 / Real.pi) * Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤ (2 / Real.pi) * C :=
    mul_le_mul_of_nonneg_left hGrpow (by positivity)
  have h2C : (2 / Real.pi) * C ≤ ((3050000 : ℝ) / 1000000) := by
    have h2 : (2 / Real.pi) * C ≤ (2 / Real.pi) * ((Real.pi / 2) * ((3050000 : ℝ) / 1000000)) :=
      mul_le_mul_of_nonneg_left hC_le (by positivity)
    have hsimp : (2 / Real.pi) * ((Real.pi / 2) * ((3050000 : ℝ) / 1000000)) = ((3050000 : ℝ) / 1000000) := by
      field_simp [hpi_pos.ne']
    linarith
  exact hmul.trans h2C

private theorem exists_short_sq_of_blich15 {k : Nat} (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((3050000 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_right (blichfeldt_le15 hk1 hk15) (by positivity)

private theorem lift_zub31 {d : Nat} (hd : 0 < d) {num : Nat} {B : Basis d} (hB : B.det ≠ 0)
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

theorem exists_short_sq_zub31 {k : Nat} (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((zubSqNum31 k : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  by_cases hk15 : k ≤ 15
  · have hnum : zubSqNum31 k = 3050000 := by interval_cases k <;> decide
    rw [hnum]; exact exists_short_sq_of_blich15 hk1 hk15 hB
  · have hk16 : 16 ≤ k := by omega
    interval_cases k
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData16.zubBound_16; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData17_20.zubBound_17; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData17_20.zubBound_18; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData17_20.zubBound_19; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData17_20.zubBound_20; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData21_23.zubBound_21; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData21_23.zubBound_22; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData21_23.zubBound_23; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.Ce24.ceBound_24; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData25_28.zubBound_25; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData25_28.zubBound_26; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData25_28.zubBound_27; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData25_28.zubBound_28; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData29_31.zubBound_29; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData29_31.zubBound_30; simpa [zubSqNum31] using h
    · have h := lift_zub31 (by decide) hB HermiteSVP.Bkz.ZubData29_31.zubBound_31; simpa [zubSqNum31] using h

theorem exists_short_sq_zub31_of_le {N a b k : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hN17 : 17 ≤ N) (hN31 : N ≤ 31)
    (hsq : (zubSqNum31 N : ℝ) / 1000000 ≤ ((a : ℝ) / (b : ℝ)) ^ 2)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_zub31 hk1 (hkN.trans hN31) hB
  have hmono : (zubSqNum31 k : ℝ) / 1000000 ≤ (zubSqNum31 N : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (zubSqNum31_le_of_le hk1 hkN hN17 hN31)) (by norm_num)
  exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right (hmono.trans hsq) (by positivity))⟩

end HermiteSVP.Bkz.Zub31Bridge
