import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Sharp coprime-corner bound on the first column for `n ≤ 42` and `p ≤ 42`.
Write `M = 2^27 - 1` for the largest admissible entry magnitude. Either `n = 42`
and all `42` coordinates have magnitude exactly `M`, in which case `M ∣ det B` by
cofactor expansion along column `0` and hence `|det B|^(1/42) ≥ 3/2`; or some
coordinate is at most `M - 1`, giving `‖col_0‖² ≤ 756604725855518765`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 42)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 68719476736000000000000 1000000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 27 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have hcoord (i : Fin n) : (column i).natAbs ≤ 134217727 := by
    have h := (entries i first).trans_le hpow
    change (column i).natAbs < 2 ^ 27 at h
    omega
  have hsq (i : Fin n) : column i ^ 2 ≤ (134217727 : Int) ^ 2 := by
    have hi : |column i| ≤ (134217727 : Int) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hcoord i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    by_cases hall : n = 42 ∧ ∀ i : Fin n, (column i).natAbs = 134217727
    · -- Every entry of column 0 is ±M, so M divides every cofactor term of det B.
      have hdvd_col (i : Fin n) : (134217727 : Int) ∣ basis i first := by
        have h1 : |basis i first| = 134217727 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hall.2 i
        rcases (abs_eq (by decide : (0 : Int) ≤ 134217727)).mp h1 with hpos | hneg
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
      have hdvd_det : (134217727 : Int) ∣ basis.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        have hprod : (134217727 : Int) ∣ ∏ i : Fin n, basis (σ i) i :=
          dvd_trans (hdvd_col (σ first)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ first))
        obtain ⟨m, hm⟩ := hprod
        refine ⟨Equiv.Perm.sign σ • m, ?_⟩
        rw [hm, mul_smul_comm]
      obtain ⟨q, hq⟩ := hdvd_det
      have hqne : q ≠ 0 := by intro h; apply determinant; simp [hq, h]
      have hdet_ge : (134217727 : Int) ≤ |basis.det| := by
        rw [hq, abs_mul, abs_of_nonneg (by decide : (0 : Int) ≤ 134217727)]
        have h1 : (1 : Int) ≤ |q| := Int.one_le_abs hqne
        nlinarith
      have hdet_r : ((3 : ℝ) / (2 : ℝ)) ^ (42 : ℝ) ≤ |(basis.det : ℝ)| := by
        have h1 : (134217727 : ℝ) ≤ |(basis.det : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hdet_ge
        have h3 : ((3 : ℝ) / (2 : ℝ)) ^ (42 : ℝ)
            = ((3 : ℝ) / (2 : ℝ)) ^ (42 : ℕ) := by
          rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h3]
        have h2 : ((3 : ℝ) / (2 : ℝ)) ^ (42 : ℕ) ≤ (134217727 : ℝ) := by norm_num
        exact h2.trans h1
      have hroot : (3 : ℝ) / (2 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        have hcast : (n : ℝ) = (42 : ℝ) := by exact_mod_cast hall.1
        rw [hcast]
        calc ((3 : ℝ) / (2 : ℝ))
            = (((3 : ℝ) / (2 : ℝ)) ^ (42 : ℝ)) ^ ((42 : ℝ)⁻¹) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ |(basis.det : ℝ)| ^ ((42 : ℝ)⁻¹) :=
                Real.rpow_le_rpow (by positivity) hdet_r (by positivity)
      have hnorm : squaredNorm column ≤ 42 * (134217727 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin n, (134217727 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
        _ = (n : Int) * (134217727 : Int) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 42 * (134217727 : Int) ^ 2 := by
            have : (n : Int) ≤ 42 := by exact_mod_cast (show n ≤ 42 by omega)
            nlinarith
      have hlen : Real.sqrt (squaredNorm column : ℝ) ≤
          (68719476736000000000000 : ℝ) / (1000000000000 : ℝ) * ((3 : ℝ) / (2 : ℝ)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (42 : ℝ) * (134217727 : ℝ) ^ 2 := by exact_mod_cast hnorm
        linarith [show (42 : ℝ) * (134217727 : ℝ) ^ 2 ≤
          ((68719476736000000000000 : ℝ) / (1000000000000 : ℝ) * ((3 : ℝ) / (2 : ℝ))) ^ 2 by norm_num]
      exact hlen.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    · -- Some coordinate is strictly smaller, so the sharp squared-norm bound holds.
      have hnorm : squaredNorm column ≤ 756604725855518765 := by
        by_cases hnfull : n = 42
        · have hex : ∃ i₀ : Fin n, (column i₀).natAbs ≤ 134217726 := by
            by_contra h
            push_neg at h
            exact hall ⟨hnfull, fun i => by have := hcoord i; have := h i; omega⟩
          obtain ⟨i₀, hi₀⟩ := hex
          have hsq₀ : column i₀ ^ 2 ≤ (134217726 : Int) ^ 2 := by
            have hi : |column i₀| ≤ (134217726 : Int) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hi₀
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi _
          have hrest : ∑ i ∈ Finset.univ.erase i₀, column i ^ 2 ≤ (41 : Int) * (134217727 : Int) ^ 2 := calc
            ∑ i ∈ Finset.univ.erase i₀, column i ^ 2
                ≤ ∑ _ ∈ Finset.univ.erase i₀, (134217727 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = ((Finset.univ.erase i₀).card : Int) * (134217727 : Int) ^ 2 := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ = (41 : Int) * (134217727 : Int) ^ 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
                omega
          unfold squaredNorm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          omega
        · calc squaredNorm column
              ≤ ∑ _ : Fin n, (134217727 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = (n : Int) * (134217727 : Int) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (41 : Int) * (134217727 : Int) ^ 2 := by
                have : (n : Int) ≤ 41 := by exact_mod_cast (show n ≤ 41 by omega)
                nlinarith
            _ ≤ 756604725855518765 := by omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (68719476736000000000000 : ℝ) / (1000000000000 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (756604725855518765 : ℝ) := by exact_mod_cast hnorm
        linarith [show (756604725855518765 : ℝ) ≤ ((68719476736000000000000 : ℝ) / (1000000000000 : ℝ)) ^ 2 by norm_num]
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
      have step := mul_le_mul_of_nonneg_left detRoot
        (show (0 : ℝ) ≤ (68719476736000000000000 : ℝ) / (1000000000000 : ℝ) by positivity)
      rw [mul_one] at step
      exact length.trans step

end HermiteSVP.RiscvChallenge
