import Submission.Blichfeldt1914
import Submission.BkzMath.BasisQRBridge
import Submission.BkzMath.ZubData14
import Submission.BkzMath.ZubData15

/-! Unified Blichfeldt (`1 ≤ k ≤ 13`) + pure-`Nat` Zubrilina (`k = 14, 15`)
    Hermite Short-Vector Bridge (`1 ≤ k ≤ 15`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.Zub16Bridge

open scoped BigOperators
open HermiteSVP.Bkz.BasisQRBridge

/-- Squared Hermite-constant numerator over `10^6` for `1 ≤ k ≤ 15`. -/
def zubSqNum16 : Nat → Nat
  | 1 => 2775665 | 2 => 2775665 | 3 => 2775665 | 4 => 2775665
  | 5 => 2775665 | 6 => 2775665 | 7 => 2775665 | 8 => 2775665
  | 9 => 2775665 | 10 => 2775665 | 11 => 2775665 | 12 => 2775665
  | 13 => 2775665 | 14 => 2775665 | 15 => 2791032 | 16 => 2775665
  | _ => 0

theorem zubSqNum16_mono {k N : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 15) :
    zubSqNum16 k ≤ zubSqNum16 N := by
  have hkMax : k ≤ 15 := hkN.trans hN
  interval_cases N <;> interval_cases k <;> decide

private def oddProd (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

private theorem blichfeldt_even_nat :
    ∀ m ∈ Finset.Icc 1 6, (m + 1).factorial * 1000000 ^ m ≤ 4360000 ^ m := by
  decide

private theorem blichfeldt_odd_nat :
    ∀ m ∈ Finset.range 7,
      (oddProd (m + 2)) ^ 2 * 3141593 * 1000000 ^ (2 * m + 1) ≤
        4 ^ (m + 2) * 1000000 * 4360000 ^ (2 * m + 1) := by
  decide

private theorem blichfeldt_le {k : Nat} (hk1 : 1 ≤ k) (hkb : k ≤ 13) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((2775665 : ℝ) / 1000000) := by
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  set C : ℝ := 4360000 / 1000000
  have hC_pos : 0 < C := by positivity
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ C ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hme : m ≤ 6 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      have hnat := blichfeldt_even_nat m (Finset.mem_Icc.mpr ⟨hm1, hme⟩)
      have hR : ((m + 1).factorial : ℝ) * (1000000 : ℝ) ^ m ≤ (4360000 : ℝ) ^ m := by exact_mod_cast hnat
      have hle : ((m + 1).factorial : ℝ) ≤ C ^ m := by
        dsimp only [C]; rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ) ^ m)]; exact hR
      exact pow_le_pow_left₀ (by positivity) hle 2
    · have hmo : m < 7 := by omega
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
          (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnat := blichfeldt_odd_nat m (Finset.mem_range.mpr hmo)
      have hR : (oddProd (m + 2) : ℝ) ^ 2 * 3141593 * (1000000 : ℝ) ^ (2 * m + 1) ≤
          (4 : ℝ) ^ (m + 2) * 1000000 * (4360000 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hnat
      have hstep2 : (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) ≤
          C ^ (2 * m + 1) := by
        dsimp only [C]
        rw [div_pow, show (oddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) =
            ((oddProd (m + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (m + 2) * 1000000) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_comm ((4360000 : ℝ) ^ (2 * m + 1))]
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
  have h1 : (2 / Real.pi) ≤ 2 / (3.141592 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi6.le
  calc (2 / Real.pi) * Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ))
      ≤ (2 / (3.141592 : ℝ)) * C := mul_le_mul h1 hGrpow (by positivity) (by norm_num)
    _ ≤ (2775665 : ℝ) / 1000000 := by dsimp only [C]; norm_num

private theorem exists_short_sq_of_blich {k : Nat} (hk1 : 1 ≤ k) (hkb : k ≤ 13)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((2775665 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_right (blichfeldt_le hk1 hkb) (by positivity)

/-- Exact short-vector existence for every `1 ≤ k ≤ 15` with squared multiplier `zubSqNum16 k / 10^6`. -/
theorem exists_short_sq_zub16 {k : Nat} (hk1 : 1 ≤ k) (hkMax : k ≤ 15)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((zubSqNum16 k : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  by_cases hkd : k = 15
  · subst hkd
    have h := exists_short_sq_of_upperTriangular (by decide) hB HermiteSVP.Bkz.ZubData15.zubBound_15
    simpa [zubSqNum16] using h
  by_cases hkd1 : k = 14
  · subst hkd1
    obtain ⟨w, hw_ne, hw_in, hw_sq⟩ :=
      exists_short_sq_of_upperTriangular (by decide) hB HermiteSVP.Bkz.ZubData14.zubBound_14
    refine ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    unfold zubSqNum16; norm_num
  have hkb : k ≤ 13 := by omega
  have hnum : zubSqNum16 k = 2775665 := by interval_cases k <;> decide
  rw [hnum]
  exact exists_short_sq_of_blich hk1 hkb hB

/-- Unified `HermiteLengthBound` for any `1 ≤ k ≤ N ≤ 15` whenever `zubSqNum16 N / 10^6 ≤ (a / b)^2`. -/
theorem exists_short_sq_zub_of_le {N a b k : Nat} (hk1 : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 15)
    (hsq : (zubSqNum16 N : ℝ) / 1000000 ≤ ((a : ℝ) / (b : ℝ)) ^ 2)
    {B : Basis k} (hB : B.det ≠ 0) :
    ∃ w : Vector k, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  obtain ⟨w, hw_ne, hw_in, hw_sq⟩ := exists_short_sq_zub16 hk1 (hkN.trans hN) hB
  have hmono : (zubSqNum16 k : ℝ) / 1000000 ≤ (zubSqNum16 N : ℝ) / 1000000 := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (zubSqNum16_mono hk1 hkN hN)) (by norm_num)
  exact ⟨w, hw_ne, hw_in, hw_sq.trans (mul_le_mul_of_nonneg_right (hmono.trans hsq) (by positivity))⟩

end HermiteSVP.Bkz.Zub16Bridge
