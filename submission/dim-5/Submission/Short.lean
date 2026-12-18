import Submission.Arithmetic

namespace HermiteSVP.Cramer

/-- Compare integer powers before extracting the positive real root. -/
private theorem length {k : Nat} {B : Basis k} {v : Vector k} (hk : k ≠ 0)
    (L : ℤ) (pos : 0 ≤ L) (norm : squaredNorm v ≤ L ^ 2)
    (scale : L ^ k ≤ 42084 ^ k * |B.det|) : HermiteLengthBound 42084 1 B v := by
  have root : Real.sqrt (squaredNorm v : ℝ) ≤ (L : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast pos, by exact_mod_cast norm⟩
  unfold HermiteLengthBound
  norm_num only [Nat.cast_ofNat, div_one]
  apply root.trans
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  rw [mul_pow, Real.rpow_inv_natCast_pow (abs_nonneg _) hk]
  exact_mod_cast scale

/-- In the large determinant case the common bound 2^19 on the norm
suffices through dimension four. -/
private theorem column {k : Nat} {B : Basis k} (first : Fin k)
    (h : EntriesFit 18 B) (dim : k ≤ 4) (nz : B.det ≠ 0)
    (scale : (524288 : ℤ) ^ k ≤ 42084 ^ k * |B.det|) :
    HermiteShortVector 42084 1 B (fun i => B i first) := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    exact nz (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun zero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [mul_ite]
  · apply length (Fin.pos first).ne' 524288 (by decide) _ scale
    calc
      _ ≤ ∑ _ : Fin k, (262144 : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (entry h i first) _
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        omega

private theorem axis {k : Nat} {B : Basis k} (first : Fin k) (nz : B.det ≠ 0)
    (scale : |B.det| ^ k ≤ 42084 ^ k * |B.det|) :
    HermiteShortVector 42084 1 B (fun i => if i = first then B.det else 0) := by
  refine ⟨fun zero => nz (by simpa using congrFun zero first), ?_, ?_⟩
  · refine ⟨fun j => B.adjugate j first, fun i => ?_⟩
    change _ = (B * B.adjugate) i first
    rw [Matrix.mul_adjugate]
    simp [Matrix.one_apply]
  apply length (Fin.pos first).ne' |B.det| (abs_nonneg _) _ scale
  simp [squaredNorm, ite_pow, sq_abs]

theorem short1 (B : Basis 1) (nz : B.det ≠ 0) :
    HermiteShortVector 42084 1 B (fun i => B i 0) := by
  have eq : (fun i : Fin 1 => B i 0) = (fun i => if i = 0 then B.det else 0) := by
    funext i
    fin_cases i
    simp
  rw [eq]
  refine axis 0 nz ?_
  · simpa only [pow_one] using
      (le_mul_of_one_le_left (abs_nonneg B.det) (by decide : (1 : ℤ) ≤ 42084))

theorem small2 (B : Basis 2) (nz : B.det ≠ 0) (test : Small B.det 262144) :
    HermiteShortVector 42084 1 B (fun i => if i = 0 then B.det else 0) := by
  refine axis 0 nz ?_
  · have h : |B.det| ≤ 42084 ^ 2 := by rw [abs_le]; unfold Small at test; omega
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem small3 (B : Basis 3) (nz : B.det ≠ 0) (test : Small B.det 524288) :
    HermiteShortVector 42084 1 B (fun i => if i = 0 then B.det else 0) := by
  refine axis 0 nz ?_
  · have h : |B.det| ≤ 524288 := by rw [abs_le]; unfold Small at test; omega
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by decide)) (abs_nonneg _)

theorem small4 (B : Basis 4) (nz : B.det ≠ 0) (test : Small B.det 524288) :
    HermiteShortVector 42084 1 B (fun i => if i = 0 then B.det else 0) := by
  refine axis 0 nz ?_
  · have h : |B.det| ≤ 524288 := by rw [abs_le]; unfold Small at test; omega
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) h 3).trans (by decide)) (abs_nonneg _)

theorem large2 (B : Basis 2) (nz : B.det ≠ 0) (h : EntriesFit 18 B)
    (test : ¬ Small B.det 262144) : HermiteShortVector 42084 1 B (fun i => B i 0) := by
  apply column 0 h (by decide) nz
  have hd : 262144 ≤ |B.det| := by rw [le_abs]; unfold Small at test; omega
  omega

theorem large3 (B : Basis 3) (nz : B.det ≠ 0) (h : EntriesFit 18 B)
    (test : ¬ Small B.det 524288) : HermiteShortVector 42084 1 B (fun i => B i 0) := by
  apply column 0 h (by decide) nz
  have hd : 524288 ≤ |B.det| := by rw [le_abs]; unfold Small at test; omega
  omega

theorem large4 (B : Basis 4) (nz : B.det ≠ 0) (h : EntriesFit 18 B)
    (test : ¬ Small B.det 524288) : HermiteShortVector 42084 1 B (fun i => B i 0) := by
  apply column 0 h (by decide) nz
  have hd : 524288 ≤ |B.det| := by rw [le_abs]; unfold Small at test; omega
  omega

theorem small5 (B : Basis 5) (nz : B.det ≠ 0) (test : Small B.det 524288) :
    HermiteShortVector 42084 1 B (fun i => if i = 0 then B.det else 0) := by
  refine axis 0 nz ?_
  have h : |B.det| ≤ 524288 := by rw [abs_le]; unfold Small at test; omega
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) h 4).trans (by decide)) (abs_nonneg _)

/-- Rounding the upper bound on the Euclidean norm up to the next integer
still leaves enough room for the fifth power comparison. -/
theorem large5 (B : Basis 5) (nz : B.det ≠ 0) (h : EntriesFit 18 B)
    (test : ¬ Small B.det 524288) : HermiteShortVector 42084 1 B (fun i => B i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    exact nz (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun zero i))
  · refine ⟨fun j => if j = 0 then 1 else 0, fun i => ?_⟩
    simp [mul_ite]
  · apply length (by decide) 586172 (by decide)
    · calc
        _ ≤ ∑ _ : Fin 5, (262144 : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (entry h i 0) _
        _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; decide
    · have hd : 524288 ≤ |B.det| := by rw [le_abs]; unfold Small at test; omega
      omega

end HermiteSVP.Cramer

