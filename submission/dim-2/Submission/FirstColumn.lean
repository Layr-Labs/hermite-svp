import Challenge

namespace HermiteSVP.RiscvChallenge

def gammaNumerator : Nat := 7458831603707380

def gammaDenominator : Nat := 14568197195671

def columnMaxSq : Nat := 131071 ^ 2 + 131070 ^ 2

abbrev small (z : Int) := (BitVec.ofInt 64 z + 131072#64) >>> 18 = 0#64

theorem small_iff (z : Int) (h : |z| ≤ 34359738368) :
    small z ↔ -131072 ≤ z ∧ z < 131072 := by
  have hb := abs_le.mp h
  unfold small
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  norm_num
  omega

theorem entries2 (B : Basis 2) (input : RiscvDimensionInput 2 B) (i j : Fin 2) :
    |B i j| ≤ 131072 := by
  have h := input.2 i j
  change (B i j).natAbs < 131072 at h
  rw [← Int.natCast_natAbs]; omega

theorem detFits (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    |B.det| ≤ 34359738368 := by
  rw [Matrix.det_fin_two]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have prod (a b c d : Fin 2) : |B a b| * |B c d| ≤ 131072 * 131072 :=
    mul_le_mul (entries2 B input a b) (entries2 B input c d) (abs_nonneg _) (by decide)
  exact add_le_add (prod _ _ _ _) (prod _ _ _ _)

def result2 (B : Basis 2) : Vector 2 :=
  if small B.det then ![B.det, 0] else fun i => B i 0

private theorem entry_sq_le {z : ℤ} {m : ℕ} (h : z.natAbs ≤ m) :
    z ^ 2 ≤ (m : ℤ) ^ 2 := by
  rw [← sq_abs, Int.abs_eq_natAbs]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

/-- The column branch has absolute determinant at least 131072. If both
entries reach the maximum magnitude, the absolute determinant must be a
multiple of 131071 and is therefore at least 262142. -/
theorem large_column_bound (B : Basis 2) (fit : EntriesFit 17 B)
    (large : 131072 ≤ |B.det|) :
    squaredNorm (fun i => B i 0) * 131072 ≤ (columnMaxSq : ℤ) * |B.det| := by
  have x : (B 0 0).natAbs ≤ 131071 := by have := fit 0 0; omega
  have y : (B 1 0).natAbs ≤ 131071 := by have := fit 1 0; omega
  rw [squaredNorm, Fin.sum_univ_two]
  by_cases hx : (B 0 0).natAbs ≤ 131070
  · have h := add_le_add (entry_sq_le hx) (entry_sq_le y)
    norm_num [columnMaxSq] at h ⊢
    omega
  by_cases hy : (B 1 0).natAbs ≤ 131070
  · have h := add_le_add (entry_sq_le x) (entry_sq_le hy)
    norm_num [columnMaxSq] at h ⊢
    omega
  have factor (z : ℤ) (hz : z.natAbs = 131071) : (131071 : ℤ) ∣ z := by
    simpa [hz] using (Int.natAbs_dvd_self (a := z))
  have divides : (131071 : ℤ) ∣ |B.det| := by
    rw [dvd_abs, Matrix.det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_left (factor (B 0 0) (by omega)) _)
      (dvd_mul_of_dvd_right (factor (B 1 0) (by omega)) _)
  have next := Int.le_of_dvd (show 0 < |B.det| - 131071 by omega)
    (dvd_sub divides (dvd_refl _))
  have h := add_le_add (entry_sq_le x) (entry_sq_le y)
  norm_num [columnMaxSq] at h ⊢
  omega

private theorem length_of_scaled_sq (B : Basis 2) (v : Vector 2)
    (h : squaredNorm v * 131072 ≤ (columnMaxSq : ℤ) * |B.det|) :
    HermiteLengthBound gammaNumerator gammaDenominator B v := by
  have bound : (squaredNorm v : ℝ) ≤ (columnMaxSq : ℝ) / 131072 * |(B.det : ℝ)| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact_mod_cast h
  have clears : (columnMaxSq : ℝ) / 131072 ≤ ((gammaNumerator : ℝ) / gammaDenominator) ^ 2 := by
    norm_num [columnMaxSq, gammaNumerator, gammaDenominator]
  unfold HermiteLengthBound
  norm_num only [Nat.cast_ofNat, ← Real.sqrt_eq_rpow, one_div]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  exact bound.trans (mul_le_mul_of_nonneg_right clears (abs_nonneg _))

theorem result2_short (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    HermiteShortVector gammaNumerator gammaDenominator B (result2 B) := by
  have hd := input.1
  have test := small_iff B.det (detFits B input)
  unfold result2
  split
  next e =>
    refine ⟨fun h => hd (congrFun h 0), ?_, length_of_scaled_sq B _ ?_⟩
    · refine ⟨![B 1 1, -B 1 0], ?_⟩
      intro i
      fin_cases i <;> simp [Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    · have he := test.mp e
      have ha : |B.det| ≤ 131072 := abs_le.mpr (by omega)
      simp [squaredNorm, Fin.sum_univ_two]
      rw [← sq_abs, sq, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num [columnMaxSq]; omega) (abs_nonneg _)
  next e =>
    refine ⟨fun h => hd (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h i)), ?_,
      length_of_scaled_sq B _ (large_column_bound B input.2 ?_)⟩
    · refine ⟨![1, 0], ?_⟩
      intro i
      simp [Fin.sum_univ_two]
    · have he := mt test.mpr e
      rcases le_total 0 B.det with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega

theorem one_short (B : Basis 1) (hd : B.det ≠ 0) :
    HermiteShortVector gammaNumerator gammaDenominator B (fun i => B i 0) := by
  refine ⟨fun h => hd (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h i)), ?_, ?_⟩
  · exact ⟨fun _ => 1, by intro i; simp⟩
  · simp [HermiteLengthBound, squaredNorm, Real.sqrt_sq_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num [gammaNumerator, gammaDenominator])

end HermiteSVP.RiscvChallenge
