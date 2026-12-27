import Submission.DualBlockNorm
import Submission.CohnElkies

/-!
# Bridge from `CohnElkies.GaussianHermiteCert` to `DualBlockNorm.HermiteWindow`

Proves `hermiteWindow_of_cohnElkies`: any valid `GaussianHermiteCert (c - a) num den`
(`a < c`, `0 < num`, `0 < den`) immediately discharges `DualBlockNorm.HermiteWindow a c (num / den)`
by constructing the real lower-triangular Cholesky matrix
`M j s = if s ≤ j then √(ω (a + j)) * T (a + s) (a + j) else 0`
and applying `CohnElkies.exists_short_vector_of_cert`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.HermiteWindowBridge

open HermiteSVP.DualBlockNorm HermiteSVP.CohnElkies

/-- Any valid pure-Gaussian Cohn–Elkies certificate in dimension `c - a` discharges
`DualBlockNorm.HermiteWindow a c ((num : ℝ) / (den : ℝ))`. -/
theorem hermiteWindow_of_cohnElkies {a c num den : ℕ} (hac : a < c)
    (hnum : 0 < num) (hden : 0 < den)
    (cert : GaussianHermiteCert (c - a) num den) :
    HermiteWindow a c ((num : ℝ) / (den : ℝ)) := by
  intro ω T hω hT
  let m : ℕ := c - a
  have hm : 1 ≤ m := by omega
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j s =>
    if s.val ≤ j.val then Real.sqrt (ω (a + j.val) : ℝ) * (T (a + s.val) (a + j.val) : ℝ) else 0
  have hM_low : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hnot : ¬ j.val ≤ i.val := not_le.mpr hij'
    simp only [M, Matrix.of_apply, if_neg hnot]
  have hM_diag : ∀ j : Fin m, M j j = Real.sqrt (ω (a + j.val) : ℝ) := by
    intro j
    have hjmem : a + j.val ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp only [M, Matrix.of_apply, le_refl, if_true, hT (a + j.val) hjmem, Rat.cast_one, mul_one]
  have hM_det : M.det = ∏ j : Fin m, Real.sqrt (ω (a + j.val) : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M hM_low]
    exact Finset.prod_congr rfl fun j _ => hM_diag j
  have hω_pos : ∀ j : Fin m, (0 : ℝ) < (ω (a + j.val) : ℝ) := fun j => by
    have hjmem : a + j.val ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact_mod_cast hω (a + j.val) hjmem
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hω_pos j)
  have hM_det_ne : M.det ≠ 0 := hM_det_pos.ne'
  obtain ⟨cv, hcv_ne, hcv_le⟩ := exists_short_vector_of_cert hm hnum hden cert M hM_det_ne
  let y : ℕ → ℤ := fun t => if h : a ≤ t ∧ t < c then cv ⟨t - a, by omega⟩ else 0
  have hy_ne : ∃ t ∈ Finset.Ico a c, y t ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hcv_ne
    refine ⟨a + s.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcond : a ≤ a + s.val ∧ a + s.val < c := ⟨by omega, by omega⟩
    have hsub : (⟨a + s.val - a, by omega⟩ : Fin m) = s := Fin.ext (Nat.add_sub_cancel_left a s.val)
    simp only [y, dif_pos hcond, hsub]
    exact hs
  refine ⟨y, hy_ne, ?_⟩
  have hprod_eq : |M.det| ^ 2 = ∏ j ∈ Finset.Ico a c, (ω j : ℝ) := by
    rw [abs_of_pos hM_det_pos, hM_det, ← Finset.prod_pow]
    have hsq : ∏ j : Fin m, Real.sqrt (ω (a + j.val) : ℝ) ^ 2 =
        ∏ j : Fin m, (ω (a + j.val) : ℝ) :=
      Finset.prod_congr rfl fun j _ => Real.sq_sqrt (hω_pos j).le
    rw [hsq, Fin.prod_univ_eq_prod_range (fun j => (ω (a + j) : ℝ)) m]
    exact (Finset.prod_Ico_eq_prod_range (fun j => (ω j : ℝ)) a c).symm
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (m : ℝ)) =
      (∏ j ∈ Finset.Ico a c, (ω j : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    have heq : (2 : ℝ) / (m : ℝ) = (2 : ℝ) * ((1 : ℝ) / (m : ℝ)) := by ring
    rw [heq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, hprod_eq]
  have hnorm_eq : vecSqNorm (M.mulVec fun s => (cv s : ℝ)) =
      ∑ j ∈ Finset.Ico a c,
        (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2 := by
    unfold vecSqNorm
    rw [Finset.sum_Ico_eq_sum_range (fun j =>
          (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2) a c,
        ← Fin.sum_univ_eq_sum_range (fun j =>
          (ω (a + j) : ℝ) * (∑ s ∈ Finset.Ico a (a + j + 1), (T s (a + j) : ℝ) * (y s : ℝ)) ^ 2) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ s : Fin m, M j s * (cv s : ℝ) =
        Real.sqrt (ω (a + j.val) : ℝ) *
          ∑ s ∈ Finset.Ico a (a + j.val + 1), (T s (a + j.val) : ℝ) * (y s : ℝ) := by
      have h1 : ∑ s : Fin m, M j s * (cv s : ℝ) =
          Real.sqrt (ω (a + j.val) : ℝ) *
            ∑ s : Fin m, (if s.val ≤ j.val then (T (a + s.val) (a + j.val) : ℝ) * (cv s : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [M, Matrix.of_apply]
        by_cases hle : s.val ≤ j.val
        · rw [if_pos hle, if_pos hle]; ring
        · rw [if_neg hle, if_neg hle]; ring
      rw [h1]
      congr 1
      have h2 : ∑ s : Fin m,
            (if s.val ≤ j.val then (T (a + s.val) (a + j.val) : ℝ) * (cv s : ℝ) else 0) =
          ∑ s ∈ Finset.range m,
            (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range _ m]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hle : s.val ≤ j.val
        · have hcond : a ≤ a + s.val ∧ a + s.val < c := ⟨by omega, by omega⟩
          have hsub : (⟨a + s.val - a, by omega⟩ : Fin m) = s := Fin.ext (Nat.add_sub_cancel_left a s.val)
          simp only [if_pos hle, y, dif_pos hcond, hsub]
        · simp only [if_neg hle]
      have h3 : ∑ s ∈ Finset.range m,
            (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) =
          ∑ s ∈ Finset.range (j.val + 1), (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) := by
        symm
        calc ∑ s ∈ Finset.range (j.val + 1), (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ)
            = ∑ s ∈ Finset.range (j.val + 1),
                (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) :=
              Finset.sum_congr rfl fun s hs => by
                have hle : s ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                rw [if_pos hle]
          _ = ∑ s ∈ Finset.range m,
                (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) := by
              apply Finset.sum_subset
              · intro s hs
                simp only [Finset.mem_range] at hs ⊢
                omega
              · intro s _ hs'
                simp only [Finset.mem_range] at hs'
                rw [if_neg (by omega)]
      rw [h2, h3, Finset.sum_Ico_eq_sum_range _ a (a + j.val + 1)]
      have hsub : a + j.val + 1 - a = j.val + 1 := by omega
      rw [hsub]
    change (∑ s : Fin m, M j s * (cv s : ℝ)) ^ 2 = _
    rw [hinner, mul_pow, Real.sq_sqrt (hω_pos j).le]
  rw [← hnorm_eq, ← hdet_rpow]
  exact hcv_le

end HermiteSVP.HermiteWindowBridge
