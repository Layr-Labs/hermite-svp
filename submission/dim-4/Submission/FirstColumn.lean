import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Exact rational upper bound matching the binary64 ceiling of `√(3·131071² + 131070²)`. -/
def sharpGammaNum : Nat := 91623434939
def sharpGammaDen : Nat := 349519

private theorem det_dvd_of_col0_dvd {k : Nat} (hk : 0 < k) (d : Int) (B : Basis k)
    (hd : ∀ i : Fin k, d ∣ B i ⟨0, hk⟩) : d ∣ B.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ (fun i => B (σ i) i) hmem]
  exact dvd_mul_of_dvd_left (hd (σ ⟨0, hk⟩)) _

/-- Sharp determinant-relative length bound for column 0 across `1 ≤ k ≤ p ≤ 4`.
Every basis entry has magnitude `≤ 131071 = 2^17 - 1`. If `k = 4` and all four
entries of column 0 achieve `|B_{i,0}| = 131071`, then `131071 ∣ det B` so
`|det B|^(1/4) ≥ 131071^(1/4) ≥ 16`, giving `‖col₀‖₂ / |det B|^(1/4) ≤ 2·131071/16`.
Otherwise `‖col₀‖₂² ≤ 3·131071² + 131070² = 68718166023 ≤ (sharpGammaNum / sharpGammaDen)²`. -/
theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector sharpGammaNum sharpGammaDen basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [width] at entries
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have hnat_le (i : Fin k) : (column i).natAbs ≤ 131071 := by
      have habs := entries i first
      change (column i).natAbs < 131072 at habs
      omega
    have hsq_le (i : Fin k) : column i ^ 2 ≤ (131071 : Int) ^ 2 := by
      have hi : |column i| ≤ (131071 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hnat_le i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot1 : (1 : ℝ) ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) :=
      Real.one_le_rpow det1 (by positivity)
    have hgamma_pos : (0 : ℝ) ≤ (sharpGammaNum : ℝ) / (sharpGammaDen : ℝ) := by
      unfold sharpGammaNum sharpGammaDen; positivity
    unfold HermiteLengthBound
    by_cases hcase : k = 4 ∧ ∀ i : Fin k, (column i).natAbs = 131071
    · rcases hcase with ⟨rfl, hall⟩
      have hdvd : (131071 : Int) ∣ basis.det := by
        apply det_dvd_of_col0_dvd hk 131071 basis
        intro i
        have hi := hall i
        rw [← Int.natAbs_dvd_natAbs]
        exact ⟨1, by simpa [column, first] using hi⟩
      have hdet_ge : (65536 : ℝ) ≤ |(basis.det : ℝ)| := by
        have hnat : 131071 ∣ basis.det.natAbs := Int.natCast_dvd.mp hdvd
        have hpos : 0 < basis.det.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr determinant)
        have hle : 131071 ≤ basis.det.natAbs := Nat.le_of_dvd hpos hnat
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast (by omega : 65536 ≤ basis.det.natAbs)
      have hdet_root : (16 : ℝ) ≤ |(basis.det : ℝ)| ^ ((4 : ℝ)⁻¹) := by
        have h16 : (16 : ℝ) = (65536 : ℝ) ^ ((4 : ℝ)⁻¹) := by
          have : (65536 : ℝ) = (16 : ℝ) ^ (4 : Nat) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h16]
        exact Real.rpow_le_rpow (by norm_num) hdet_ge (by norm_num)
      have hnorm : squaredNorm column ≤ (262142 : Int) ^ 2 := by
        have hsum : squaredNorm column ≤ ∑ _ : Fin 4, (131071 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq_le i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        omega
      have hsqrt : Real.sqrt (squaredNorm column : ℝ) ≤ 262142 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
      have hcmp : (262142 : ℝ) ≤ (sharpGammaNum : ℝ) / (sharpGammaDen : ℝ) * 16 := by
        unfold sharpGammaNum sharpGammaDen; norm_num
      exact hsqrt.trans (hcmp.trans (mul_le_mul_of_nonneg_left hdet_root hgamma_pos))
    · have hnorm : squaredNorm column ≤ 68718166023 := by
        by_cases hk4 : k = 4
        · subst hk4
          have hex : ∃ i : Fin 4, (column i).natAbs ≤ 131070 := by
            by_contra hall
            push Not at hall
            exact hcase ⟨rfl, fun i => by have := hnat_le i; have := hall i; omega⟩
          obtain ⟨i0, hi0⟩ := hex
          have hsq0 : column i0 ^ 2 ≤ (131070 : Int) ^ 2 := by
            have hi : |column i0| ≤ (131070 : Int) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hi0
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi _
          have hsplit : squaredNorm column = column i0 ^ 2 + ∑ i ∈ Finset.univ.erase i0, column i ^ 2 := by
            unfold squaredNorm
            exact (Finset.add_sum_erase Finset.univ (fun i => column i ^ 2) (Finset.mem_univ i0)).symm
          have hrest : ∑ i ∈ Finset.univ.erase i0, column i ^ 2 ≤ ∑ _ ∈ Finset.univ.erase i0, (131071 : Int) ^ 2 :=
            Finset.sum_le_sum fun i _ => hsq_le i
          have hcard : (Finset.univ.erase i0).card = 3 := by simp
          simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
          omega
        · have hk3 : k ≤ 3 := by omega
          have hsum : squaredNorm column ≤ ∑ _ : Fin k, (131071 : Int) ^ 2 :=
            Finset.sum_le_sum fun i _ => hsq_le i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hk3_int : (k : Int) ≤ 3 := by exact_mod_cast hk3
          nlinarith
      have hsqrt : Real.sqrt (squaredNorm column : ℝ) ≤ (sharpGammaNum : ℝ) / (sharpGammaDen : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨hgamma_pos, ?_⟩
        have hcast : (squaredNorm column : ℝ) ≤ (68718166023 : ℝ) := by exact_mod_cast hnorm
        have hrat : (68718166023 : ℝ) ≤ ((sharpGammaNum : ℝ) / (sharpGammaDen : ℝ)) ^ 2 := by
          unfold sharpGammaNum sharpGammaDen; norm_num
        exact hcast.trans hrat
      exact hsqrt.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot1 hgamma_pos)

end HermiteSVP.RiscvChallenge
