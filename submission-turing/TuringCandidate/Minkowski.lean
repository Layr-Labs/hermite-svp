import Challenge
import TuringCandidate.Defs

/-!
# Existence of a short lattice vector (Minkowski)

`exists_shortVector`: every full-rank integer basis has a nonzero lattice vector
meeting the challenge's length bound. This is Minkowski's convex body theorem
applied to the cube `{x | ∀ i, |x i| ≤ |det B| ^ (1 / n)}`.
-/

namespace HermiteSVP.Candidate

open Matrix MeasureTheory Module

/-- Minkowski for a cube: a nonzero integer vector `z` with every coordinate of
`B *ᵥ z` at most `r` in absolute value, where `r ^ n = |det B|`. -/
theorem exists_small_mulVec {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : B.det ≠ 0) (r : ℝ) (hr : 0 ≤ r) (hrn : r ^ n = |(B.det : ℝ)|) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |((B *ᵥ z) i : ℝ)| ≤ r := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Matrix (Fin n) (Fin n) ℝ := B.map (fun x => (x : ℝ)) with hA
  have hAdet : A.det = (B.det : ℝ) := (Int.cast_det B).symm
  have hAunit : IsUnit A.det := by
    rw [hAdet]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLinearEquiv' A (A.invertibleOfIsUnitDet hAunit)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map e
  have hb : ∀ j, b j = A.col j := by
    intro j
    show Matrix.toLin' A (Pi.basisFun ℝ (Fin n) j) = _
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  have hvol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |(B.det : ℝ)| := by
    rw [ZSpan.volume_fundamentalDomain, ← hAdet, ← Matrix.det_transpose]
    congr 3
    ext i j
    simp [hb]
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have hball : volume (Metric.closedBall (0 : Fin n → ℝ) r) = ENNReal.ofReal ((2 * r) ^ n) := by
    rw [Real.volume_pi_closedBall 0 hr]
    simp
  have hle : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) ≤
      volume (Metric.closedBall (0 : Fin n → ℝ) r) := by
    rw [hvol, hball, Module.finrank_fin_fun, mul_pow, hrn, mul_comm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  obtain ⟨⟨x, hx⟩, h_nz, h_mem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      h_fund (s := Metric.closedBall 0 r) (fun x hx => by simpa using hx) (convex_closedBall 0 r)
      (isCompact_closedBall 0 r) hle
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  have hx_eq : ∑ i, c i • b i = fun i => ((B *ᵥ c) i : ℝ) := by
    funext i
    simp [hb, Matrix.mulVec, dotProduct, hA, mul_comm]
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    apply h_nz
    simp
  · intro i
    simp only [mem_closedBall_zero_iff] at h_mem
    rw [pi_norm_le_iff_of_nonneg hr] at h_mem
    have := h_mem i
    rw [hx_eq] at this
    simpa [Real.norm_eq_abs] using this

theorem exists_shortVector {n : ℕ} (hn : 0 < n) (B : HermiteSVP.Basis n) (hdet : B.det ≠ 0) :
    ∃ v : HermiteSVP.Vector n, HermiteSVP.ShortVector B v := by
  set r : ℝ := |(B.det : ℝ)| ^ ((n : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
  have hrn : r ^ n = |(B.det : ℝ)| := Real.rpow_inv_natCast_pow (abs_nonneg _) hn.ne'
  obtain ⟨z, hz, hbd⟩ := exists_small_mulVec hn B hdet r hr0 hrn
  refine ⟨B *ᵥ z, ?_, ⟨z, fun i => rfl⟩, ?_⟩
  · intro h0
    exact hz (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  · unfold LengthBound squaredNorm
    have h1 : ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 ≤ n * r ^ 2 := by
      calc ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd i) 2
        _ = n * r ^ 2 := by simp
    have h0 : (0 : ℝ) ≤ ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e : (((∑ i, (B *ᵥ z) i ^ 2 : ℤ)) : ℝ) = ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 := by
      push_cast
      rfl
    have h2 : (((∑ i, (B *ᵥ z) i ^ 2 : ℤ)) : ℝ) ^ n ≤ (n : ℝ) ^ n * (B.det : ℝ) ^ 2 := by
      rw [e]
      calc (∑ i, ((B *ᵥ z) i : ℝ) ^ 2) ^ n ≤ (n * r ^ 2) ^ n := pow_le_pow_left₀ h0 h1 n
        _ = n ^ n * (r ^ n) ^ 2 := by ring
        _ = n ^ n * (B.det : ℝ) ^ 2 := by rw [hrn, sq_abs]
    exact_mod_cast h2

-- #print axioms exists_shortVector

end HermiteSVP.Candidate
