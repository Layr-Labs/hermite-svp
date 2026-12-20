import Challenge

namespace HermiteSVP.RiscvChallenge

/-- If one coordinate falls short of the magnitude cap, this many squared
units suffice even when all other coordinates are as large as possible. -/
def columnMaxSq (n m : ℕ) := (n - 1) * m ^ 2 + (m - 1) ^ 2

private theorem sq_le {z : ℤ} {m : ℕ} (h : z.natAbs ≤ m) : z ^ 2 ≤ (m : ℤ) ^ 2 := by
  rw [← sq_abs, Int.abs_eq_natAbs]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

private theorem norm_bound {k m : ℕ} (v : Vector k) (s : Finset (Fin k))
    (fit : ∀ i, (v i).natAbs ≤ m) :
    ∑ i ∈ s, v i ^ 2 ≤ (s.card : ℤ) * (m : ℤ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ s, (m : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => sq_le (fit i)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

private theorem one_smaller {n k m : ℕ} (le : k ≤ n) (v : Vector k)
    (fit : ∀ i, (v i).natAbs ≤ m) (j : Fin k) (strict : (v j).natAbs < m) :
    squaredNorm v ≤ (columnMaxSq n m : ℤ) := by
  have rest := norm_bound v (Finset.univ.erase j) fit
  have card : (Finset.univ.erase j).card ≤ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have weaken := mul_le_mul_of_nonneg_right
    (show ((Finset.univ.erase j).card : ℤ) ≤ ((n - 1 : ℕ) : ℤ) by exact_mod_cast card)
    (sq_nonneg (m : ℤ))
  unfold squaredNorm columnMaxSq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  push_cast
  exact add_le_add (rest.trans weaken) (sq_le (show (v j).natAbs ≤ m - 1 by omega))

/-- Factoring a common integer from one column factors it from the determinant. -/
private theorem full_column_factor {k m : ℕ} (B : Basis k) (col : Fin k)
    (eq : ∀ i, (B i col).natAbs = m) : (m : ℤ) ∣ B.det := by
  have divides (i : Fin k) : (m : ℤ) ∣ B i col := by
    rw [← eq i]
    exact Int.natAbs_dvd_self
  choose v hv using divides
  have factor : (fun i => B i col) = (m : ℤ) • v := by
    funext i
    exact hv i
  have same := Matrix.updateCol_eq_self B col
  rw [factor] at same
  exact ⟨(B.updateCol col v).det, by
    calc
      B.det = (B.updateCol col ((m : ℤ) • v)).det := congrArg Matrix.det same.symm
      _ = _ := Matrix.det_updateCol_smul B col (m : ℤ) v⟩

/-- On these small cutoffs the entry cap exceeds 2^n. Saturating every
coordinate forces the determinant root to be at least two. -/
theorem firstColumn_length {n k m : ℕ} (hk : 0 < k) (le : k ≤ n)
    (large : 2 ^ n ≤ m) (coarse : n * m ^ 2 ≤ 4 * columnMaxSq n m)
    (B : Basis k) (full : B.det ≠ 0) (fit : ∀ i, (B i ⟨0, hk⟩).natAbs ≤ m) :
    Real.sqrt (squaredNorm (fun i => B i ⟨0, hk⟩) : ℝ) ≤
      Real.sqrt (columnMaxSq n m) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := by
  let v : Vector k := fun i => B i ⟨0, hk⟩
  have pos := abs_pos.mpr full
  by_cases someSmall : ∃ i, (v i).natAbs < m
  · obtain ⟨j, hj⟩ := someSmall
    have bound := one_smaller le v fit j hj
    have one : (1 : ℝ) ≤ |(B.det : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show 1 ≤ |B.det| by omega)
    exact (Real.sqrt_le_sqrt (by exact_mod_cast bound :
      (squaredNorm v : ℝ) ≤ (columnMaxSq n m : ℝ))).trans
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_rpow one (by positivity)))
  · have eq (i : Fin k) : (B i ⟨0, hk⟩).natAbs = m :=
      le_antisymm (fit i) (not_lt.mp fun h => someSmall ⟨i, h⟩)
    have dvd := full_column_factor B ⟨0, hk⟩ eq
    have factor := Int.le_of_dvd pos ((dvd_abs _ _).mpr dvd)
    have root : (2 : ℝ) ≤ |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := by
      apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (abs_nonneg _) (by positivity)).mpr
      rw [Real.rpow_natCast, ← Int.cast_abs]
      have h : (2 : ℕ) ^ k ≤ m := (Nat.pow_le_pow_right (by decide) le).trans large
      exact_mod_cast (le_trans (show (2 : ℤ) ^ k ≤ (m : ℤ) by exact_mod_cast h) factor)
    have sum := norm_bound v Finset.univ fit
    rw [Finset.card_univ, Fintype.card_fin] at sum
    have h : k * m ^ 2 ≤ 4 * columnMaxSq n m :=
      (Nat.mul_le_mul_right _ le).trans coarse
    have sum' : (squaredNorm v : ℝ) ≤ 4 * (columnMaxSq n m : ℝ) := by
      have hh : (k : ℤ) * (m : ℤ) ^ 2 ≤ 4 * (columnMaxSq n m : ℤ) := by exact_mod_cast h
      exact_mod_cast sum.trans hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg _))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [sum']

theorem firstColumn_short {p k n m a b : ℕ} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ n)
    (B : Basis k) (input : RiscvDimensionInput p B)
    (cap : 2 ^ riscvDimensionEntryBits n = m + 1)
    (large : 2 ^ n ≤ m) (coarse : n * m ^ 2 ≤ 4 * columnMaxSq n m)
    (hb : 0 < b) (clears : columnMaxSq n m * b ^ 2 ≤ a ^ 2) :
    HermiteShortVector a b B (fun i => B i ⟨0, hk⟩) := by
  let first : Fin k := ⟨0, hk⟩
  obtain ⟨full, entries⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact full (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have bits : riscvDimensionEntryBits p ≤ riscvDimensionEntryBits n := by
      unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR
      simp only [Nat.ceilDiv_eq_add_pred_div]
      omega
    have fit (i : Fin k) : (B i first).natAbs ≤ m := by
      have h := (entries i first).trans_le (Nat.pow_le_pow_right (by decide) bits)
      rw [cap] at h
      exact Nat.le_of_lt_succ h
    have gamma : Real.sqrt (columnMaxSq n m) ≤ (a : ℝ) / b := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast clears
    exact (firstColumn_length hk (hkp.trans hpn) large coarse B full fit).trans
      (mul_le_mul_of_nonneg_right gamma (by positivity))

end HermiteSVP.RiscvChallenge
