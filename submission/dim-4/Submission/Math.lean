import Challenge

namespace HermiteSVP.RiscvChallenge

def detAxis {k : Nat} (hk : 0 < k) (basis : Basis k) : Vector k := fun i =>
  if i = ⟨0, hk⟩ then basis.det else 0

theorem detAxis_inLattice {k : Nat} (hk : 0 < k) (basis : Basis k) :
    InLattice basis (detAxis hk basis) := by
  let first : Fin k := ⟨0, hk⟩
  let e : Vector k := fun j => if j = first then 1 else 0
  refine ⟨basis.adjugate.mulVec e, fun i => ?_⟩
  symm
  change basis.mulVec (basis.adjugate.mulVec e) i = detAxis hk basis i
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [detAxis, first, e, Pi.smul_apply]

theorem squaredNorm_detAxis {k : Nat} (hk : 0 < k) (basis : Basis k) :
    squaredNorm (detAxis hk basis) = basis.det ^ 2 := by
  classical
  let first : Fin k := ⟨0, hk⟩
  unfold squaredNorm detAxis
  rw [Finset.sum_eq_single first]
  · simp [first]
  · intro i _ hi
    simp [first, hi]
  · simp

theorem small_det_power {k : Nat} (hk : 0 < k) (hkle : k ≤ 4) (d : ℝ)
    (hd0 : 0 ≤ d) (hd : d ≤ 262141) :
    d ≤ 11586 * d ^ ((k : ℝ)⁻¹) := by
  apply (pow_le_pow_iff_left₀ hd0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hd0 _))
    (by omega : k ≠ 0)).mp
  simp only [mul_pow]
  rw [Real.rpow_inv_natCast_pow hd0 (by omega : k ≠ 0)]
  have dp : d ^ (k - 1) ≤ (262141 : ℝ) ^ (k - 1) := pow_le_pow_left₀ hd0 hd _
  have numeric : (262141 : ℝ) ^ (k - 1) ≤ 11586 ^ k := by
    interval_cases k <;> norm_num
  calc
    d ^ k = d ^ (k - 1) * d := by rw [← pow_succ]; congr 1 <;> omega
    _ ≤ 11586 ^ k * d := mul_le_mul_of_nonneg_right (dp.trans numeric) hd0

theorem detAxis_short {k : Nat} (hk : 0 < k) (hkle : k ≤ 4)
    (basis : Basis k) (detne : basis.det ≠ 0) (detbound : basis.det.natAbs ≤ 262141) :
    HermiteShortVector 11586 1 basis (detAxis hk basis) := by
  refine ⟨?_, detAxis_inLattice hk basis, ?_⟩
  · intro hz
    have eq := congrFun hz ⟨0, hk⟩
    simp [detAxis, detne] at eq
  · rw [HermiteLengthBound, squaredNorm_detAxis hk]
    norm_num only [Nat.cast_ofNat, div_one]
    rw [show ((basis.det ^ 2 : Int) : ℝ) = (basis.det : ℝ) ^ 2 by norm_num]
    rw [Real.sqrt_sq_eq_abs, ← Int.cast_abs]
    have hd : ((|basis.det| : Int) : ℝ) ≤ 262141 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast detbound
    have hd0 : 0 ≤ ((|basis.det| : Int) : ℝ) := by exact_mod_cast (abs_nonneg basis.det)
    exact small_det_power hk hkle ((|basis.det| : Int) : ℝ) hd0 hd

theorem firstColumn_norm_bound {p k : Nat} (hk : 0 < k) (hkle : k ≤ 4) (hp : p ≤ 4)
    (basis : Basis k) (entries : EntriesFit (riscvDimensionEntryBits p) basis) :
    squaredNorm (fun i => basis i ⟨0, hk⟩) ≤ 262142 ^ 2 := by
  have bits : riscvDimensionEntryBits p ≤ 17 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have hc : p ⌈/⌉ 4 ≤ 1 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  have entry (i : Fin k) : basis i ⟨0, hk⟩ ^ 2 ≤ (131071 : Int) ^ 2 := by
    have he := entries i ⟨0, hk⟩
    have hp2 : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) bits
    have ha : (basis i ⟨0, hk⟩).natAbs ≤ 131071 := by omega
    have hi : |basis i ⟨0, hk⟩| ≤ (131071 : Int) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  calc
    squaredNorm (fun i => basis i ⟨0, hk⟩) ≤ ∑ _ : Fin k, (131071 : Int) ^ 2 :=
      Finset.sum_le_sum fun i _ => entry i
    _ = (k : Int) * 131071 ^ 2 := by simp
    _ ≤ 4 * 131071 ^ 2 := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) (by positivity)
    _ = 262142 ^ 2 := by norm_num

theorem large_det_power {k : Nat} (hk : 0 < k) (hkle : k ≤ 4) (d : ℝ)
    (hd0 : 0 ≤ d) (hd : 262142 ≤ d) :
    262142 ≤ 11586 * d ^ ((k : ℝ)⁻¹) := by
  have left0 : (0 : ℝ) ≤ 262142 := by norm_num
  apply (pow_le_pow_iff_left₀ left0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hd0 _))
    (by omega : k ≠ 0)).mp
  rw [mul_pow (11586 : ℝ), Real.rpow_inv_natCast_pow hd0 (by omega : k ≠ 0)]
  have numeric : (262142 : ℝ) ^ k ≤ 11586 ^ k * 262142 := by
    interval_cases k <;> norm_num
  exact numeric.trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem firstColumn_short_large {p k : Nat} (hk : 0 < k) (hkle : k ≤ 4) (hp : p ≤ 4)
    (basis : Basis k) (input : RiscvDimensionInput p basis) (detbound : 262142 ≤ basis.det.natAbs) :
    HermiteShortVector 11586 1 basis (fun i => basis i ⟨0, hk⟩) := by
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    exact input.1 (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hz i))
  · exact ⟨fun j => if j = first then 1 else 0, fun i => by simp [column, first, mul_ite]⟩
  · have hnorm := firstColumn_norm_bound hk hkle hp basis input.2
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 262142 := by
      apply Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have hci : (262142 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast detbound
    have detreal : (262142 : ℝ) ≤ |(basis.det : ℝ)| := by simpa only [Int.cast_abs] using hci
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (large_det_power hk hkle |(basis.det : ℝ)| (abs_nonneg _) detreal)

end HermiteSVP.RiscvChallenge
