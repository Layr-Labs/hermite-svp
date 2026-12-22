import Submission.Short

/-!
# The integer blend bridge at cutoff two

The emitted program computes the determinant `d = det B` and then selects, with a single
branchless blend, either the lattice vector `(d, 0)` (when `k = 2` and `|d| ≤ 185362`) or the
first basis column `b₁`.  `blendFlag` is the integer selector it materialises, and
`blend_short` discharges the three hypotheses of `balanced_short` for the blended vector.
-/

namespace HermiteSVP.RiscvChallenge

/-- The integer blend: `d` is the determinant; when `k = 2` and `|d| ≤ 185362`
the program returns `(d, 0)`, otherwise it returns the first basis column. -/
def blendFlag (d : Int) (k : Nat) : Int :=
  if (-185363 < d ∧ d < 185363) ∧ k = 2 then 1 else 0

/-- At every admitted precision below cutoff two the encoding reserves `17` magnitude bits. -/
theorem entryBits_eq {p : Nat} (hp0 : 0 < p) (hp : p ≤ 2) :
    riscvDimensionEntryBits p = 17 := by
  interval_cases p <;> decide

/-- Hence every admitted basis entry has magnitude at most `2^17 - 1 = 131071`. -/
theorem entry_abs_le {p k : Nat} (hp0 : 0 < p) (hp : p ≤ 2) (basis : Basis k)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (i j : Fin k) :
    |basis i j| ≤ 131071 := by
  have h := hfit i j
  rw [entryBits_eq hp0 hp] at h
  norm_num at h
  have h2 : (basis i j).natAbs ≤ 131071 := by omega
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

/-- `a ^ 2 = |a| * |a|` over `ℤ`. -/
theorem sq_eq_abs_mul_abs (a : Int) : a ^ 2 = |a| * |a| := by
  rw [abs_mul_abs_self, pow_two]

theorem blend_short {p k : Nat} (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (basis : Basis k) (hdet0 : basis.det ≠ 0)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis)
    (v : Vector k)
    (hv : ∀ i : Fin k, v i =
      basis i ⟨0, pos⟩ +
        blendFlag basis.det k * ((if i.val = 0 then basis.det else 0) - basis i ⟨0, pos⟩)) :
    HermiteShortVector 4305369 10000 basis v := by
  have hp0 : 0 < p := lt_of_lt_of_le pos hkp
  have hk2 : k ≤ 2 := le_trans hkp hp
  by_cases hflag : (-185363 < basis.det ∧ basis.det < 185363) ∧ k = 2
  · -- Selected branch: the program returns `(d, 0)`.
    obtain ⟨⟨hd1, hd2⟩, rfl⟩ := hflag
    have hfl : blendFlag basis.det 2 = 1 := by
      unfold blendFlag
      exact ite_eq_left ⟨⟨hd1, hd2⟩, rfl⟩
    have key : ∀ i : Fin 2, v i = (if i.val = 0 then basis.det else 0) := by
      intro i
      rw [hv i, hfl]
      ring
    have hv0 : v 0 = basis.det := by simpa using key 0
    have hv1 : v 1 = 0 := by simpa using key 1
    -- nonzero
    have hvne : v ≠ 0 := by
      intro h
      apply hdet0
      rw [← hv0, h]
      simp
    -- in the lattice, with coefficients `(b₁₁, -b₁₀)`
    have hlat : InLattice basis v := by
      refine ⟨![basis 1 1, -(basis 1 0)], Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          hv0, Matrix.det_fin_two]
        ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv1]
        ring
    -- the integer length invariant
    have habs : |basis.det| ≤ 185362 := by
      rw [abs_le]
      omega
    have hsn : squaredNorm v = basis.det ^ 2 := by
      simp only [squaredNorm, Fin.sum_univ_two, hv0, hv1]
      ring
    have hnorm : squaredNorm v ≤ 185362 * |basis.det| := by
      rw [hsn, sq_eq_abs_mul_abs]
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    exact balanced_short pos le_rfl basis hdet0 v hvne hlat hnorm
  · -- Fallback branch: the program returns the first basis column.
    have hfl : blendFlag basis.det k = 0 := by
      unfold blendFlag
      exact ite_eq_right hflag
    have hvcol : v = col0 pos basis := by
      funext i
      rw [hv i, hfl]
      simp [col0]
    have hvi : ∀ i : Fin k, v i = basis i ⟨0, pos⟩ := by
      intro i
      rw [hvcol]
      rfl
    have hvne : v ≠ 0 := by
      rw [hvcol]; exact col0_ne_zero pos basis hdet0
    have hlat : InLattice basis v := by
      rw [hvcol]; exact col0_inLattice pos basis
    refine balanced_short pos hk2 basis hdet0 v hvne hlat ?_
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · -- `k = 1`: the column is the single entry, which is also the determinant.
      have e := entry_abs_le hp0 hp basis hfit 0 ⟨0, pos⟩
      have hz : (⟨0, pos⟩ : Fin 1) = 0 := Subsingleton.elim _ _
      have hd : basis.det = basis 0 ⟨0, pos⟩ := by
        rw [Matrix.det_fin_one, hz]
      have hsn : squaredNorm v = basis 0 ⟨0, pos⟩ ^ 2 := by
        simp only [squaredNorm, Fin.sum_univ_one, hvi]
      rw [hsn, hd, sq_eq_abs_mul_abs]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · -- `k = 2` with `|d| ≥ 185363`: the column is short because the entries are small.
      have e0 := entry_abs_le hp0 hp basis hfit 0 ⟨0, pos⟩
      have e1 := entry_abs_le hp0 hp basis hfit 1 ⟨0, pos⟩
      have hnot : ¬(-185363 < basis.det ∧ basis.det < 185363) := fun h => hflag ⟨h, rfl⟩
      have hdabs : (185363 : Int) ≤ |basis.det| := by
        rcases abs_cases basis.det with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
      have s0 : basis 0 ⟨0, pos⟩ ^ 2 ≤ 131071 ^ 2 := by
        rw [sq_eq_abs_mul_abs]
        nlinarith [abs_nonneg (basis 0 ⟨0, pos⟩)]
      have s1 : basis 1 ⟨0, pos⟩ ^ 2 ≤ 131071 ^ 2 := by
        rw [sq_eq_abs_mul_abs]
        nlinarith [abs_nonneg (basis 1 ⟨0, pos⟩)]
      have hsn : squaredNorm v = basis 0 ⟨0, pos⟩ ^ 2 + basis 1 ⟨0, pos⟩ ^ 2 := by
        simp only [squaredNorm, Fin.sum_univ_two, hvi]
      rw [hsn]
      nlinarith [s0, s1, hdabs]

end HermiteSVP.RiscvChallenge

#print axioms HermiteSVP.RiscvChallenge.blend_short
