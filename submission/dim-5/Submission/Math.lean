import Challenge

namespace HermiteSVP.RiscvChallenge

/-- The Cramer vector `det(B)e₀`. -/
def detAxis {k : Nat} (hk : 0 < k) (basis : Basis k) : Vector k := fun i =>
  if i = ⟨0, hk⟩ then basis.det else 0

/-- Cramer's rule exhibits the determinant axis vector in the column lattice. -/
theorem detAxis_inLattice {k : Nat} (hk : 0 < k) (basis : Basis k) :
    InLattice basis (detAxis hk basis) := by
  let first : Fin k := ⟨0, hk⟩
  let e : Vector k := fun j => if j = first then 1 else 0
  refine ⟨basis.adjugate.mulVec e, fun i => ?_⟩
  symm
  change basis.mulVec (basis.adjugate.mulVec e) i = detAxis hk basis i
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [detAxis, first, e, Pi.smul_apply]

/-- Squared norm of the determinant axis vector. -/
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

/-- Power form of the small-determinant estimate used by the selector. -/
theorem small_det_power {k : Nat} (hk : 0 < k) (hkle : k ≤ 5) (d : ℝ)
    (hd0 : 0 ≤ d) (hd : d ≤ 586170) :
    d ≤ 41158 * d ^ ((k : ℝ)⁻¹) := by
  apply (pow_le_pow_iff_left₀ hd0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hd0 _))
    (by omega : k ≠ 0)).mp
  simp only [mul_pow]
  rw [Real.rpow_inv_natCast_pow hd0 (by omega : k ≠ 0)]
  have small (m : Nat) (hm : m ≤ 4) (hmk : m < k) : d ^ m ≤ 41158 ^ k := by
    have hp : d ^ m ≤ (586170 : ℝ) ^ m := pow_le_pow_left₀ hd0 hd m
    have hn : (586170 : ℝ) ^ m ≤ 41158 ^ k := by
      interval_cases k <;> interval_cases m <;> norm_num
    exact hp.trans hn
  have hs := small (k - 1) (by omega) (by omega)
  calc
    d ^ k = d ^ (k - 1) * d := by rw [← pow_succ]; congr 1 <;> omega
    _ ≤ 41158 ^ k * d := mul_le_mul_of_nonneg_right hs hd0

/-- The determinant axis meets the claimed bound whenever `|det B| ≤ 586170`. -/
theorem detAxis_short {k : Nat} (hk : 0 < k) (hkle : k ≤ 5)
    (basis : Basis k) (detne : basis.det ≠ 0) (detbound : basis.det.natAbs ≤ 586170) :
    HermiteShortVector 41158 1 basis (detAxis hk basis) := by
  refine ⟨?_, detAxis_inLattice hk basis, ?_⟩
  · intro hz
    have eq := congrFun hz ⟨0, hk⟩
    simp [detAxis, detne] at eq
  · rw [HermiteLengthBound, squaredNorm_detAxis hk]
    norm_num only [Nat.cast_ofNat, div_one]
    rw [show ((basis.det ^ 2 : Int) : ℝ) = (basis.det : ℝ) ^ 2 by norm_num]
    rw [Real.sqrt_sq_eq_abs, ← Int.cast_abs]
    have hd : ((|basis.det| : Int) : ℝ) ≤ 586170 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast detbound
    have hd0 : 0 ≤ ((|basis.det| : Int) : ℝ) := by exact_mod_cast (abs_nonneg basis.det)
    exact small_det_power hk hkle ((|basis.det| : Int) : ℝ) hd0 hd

/-- Integer squared-norm bound for the first column, uniform through cutoff five. -/
theorem firstColumn_norm_bound {p k : Nat} (hk : 0 < k) (hkle : k ≤ 5) (hp : p ≤ 5)
    (basis : Basis k) (entries : EntriesFit (riscvDimensionEntryBits p) basis) :
    squaredNorm (fun i => basis i ⟨0, hk⟩) ≤ 5 * 262143 ^ 2 := by
  have bits : riscvDimensionEntryBits p ≤ 18 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have ceil : p ⌈/⌉ 4 ≤ 2 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  have entry (i : Fin k) : basis i ⟨0, hk⟩ ^ 2 ≤ (262143 : Int) ^ 2 := by
    have he := entries i ⟨0, hk⟩
    have ha : (basis i ⟨0, hk⟩).natAbs ≤ 262143 := by
      have : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) bits
      omega
    have hi : |basis i ⟨0, hk⟩| ≤ (262143 : Int) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  calc
    squaredNorm (fun i => basis i ⟨0, hk⟩) ≤ ∑ _ : Fin k, (262143 : Int) ^ 2 :=
      Finset.sum_le_sum fun i _ => entry i
    _ = (k : Int) * 262143 ^ 2 := by simp
    _ ≤ 5 * 262143 ^ 2 := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) (by positivity)

/-- Power form of the large-determinant first-column estimate. -/
theorem large_det_power {k : Nat} (hk : 0 < k) (hkle : k ≤ 5) (d : ℝ)
    (hd0 : 0 ≤ d) (hd : 586171 ≤ d) :
    Real.sqrt 5 * 262143 ≤ 41158 * d ^ ((k : ℝ)⁻¹) := by
  have left0 : 0 ≤ Real.sqrt 5 * 262143 := mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
  apply (pow_le_pow_iff_left₀ left0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hd0 _))
    (by omega : k ≠ 0)).mp
  rw [mul_pow (41158 : ℝ), Real.rpow_inv_natCast_pow hd0 (by omega : k ≠ 0)]
  have dp : (586171 : ℝ) ≤ d ^ 1 := by simpa using hd
  have sqrt_upper : Real.sqrt 5 ≤ (22361 : ℝ) / 10000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  have numeric : ((Real.sqrt 5 * 262143) ^ k) ≤ 41158 ^ k * 586171 := by
    calc
      ((Real.sqrt 5 * 262143) ^ k) ≤ (((22361 : ℝ) / 10000) * 262143) ^ k :=
        pow_le_pow_left₀ left0 (mul_le_mul_of_nonneg_right sqrt_upper (by norm_num)) k
      _ ≤ 41158 ^ k * 586171 := by interval_cases k <;> norm_num
  calc
    (Real.sqrt 5 * 262143) ^ k ≤ 41158 ^ k * 586171 := numeric
    _ ≤ 41158 ^ k * d := mul_le_mul_of_nonneg_left hd (by positivity)

/-- The first column meets the claimed bound whenever `586171 ≤ |det B|`. -/
theorem firstColumn_short_large {p k : Nat} (hk : 0 < k) (hkle : k ≤ 5) (hp : p ≤ 5)
    (basis : Basis k) (input : RiscvDimensionInput p basis) (detbound : 586171 ≤ basis.det.natAbs) :
    HermiteShortVector 41158 1 basis (fun i => basis i ⟨0, hk⟩) := by
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    exact input.1 (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hz i))
  · exact ⟨fun j => if j = first then 1 else 0, fun i => by simp [column, first, mul_ite]⟩
  · have hnorm := firstColumn_norm_bound hk hkle hp basis input.2
    have hnorm5 : squaredNorm column ≤ (Real.sqrt 5 * 262143 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      exact_mod_cast hnorm
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ Real.sqrt 5 * 262143 := by
      apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (by norm_num), hnorm5⟩)
    have hci : (586171 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast detbound
    have detreal : (586171 : ℝ) ≤ |(basis.det : ℝ)| := by simpa only [Int.cast_abs] using hci
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (large_det_power hk hkle |(basis.det : ℝ)| (abs_nonneg _) detreal)

end HermiteSVP.RiscvChallenge
