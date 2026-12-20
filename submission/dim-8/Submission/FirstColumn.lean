import Challenge

namespace HermiteSVP.RiscvChallenge

def gammaNum : Nat := 76834448291
def gammaDen : Nat := 103627

private theorem det_dvd_of_col_dvd {k : Nat} (B : Basis k) (j0 : Fin k) (m : Int)
    (hdvd : ∀ i : Fin k, m ∣ B i j0) : m ∣ B.det := by
  choose q hq using hdvd
  have hB : B = B.updateCol j0 (m • q) := by
    ext i j
    by_cases hj : j = j0
    · subst hj
      simp [Matrix.updateCol_self, hq i]
    · simp [Matrix.updateCol_ne hj]
  rw [hB, Matrix.det_updateCol_smul]
  exact dvd_mul_right m _

/-- Tight first-column Hermite bound through cutoff 8.
Every entry satisfies `|B_{i0}| ≤ M = 2^18 - 1 = 262143`.
Either some entry of column 0 has magnitude `≤ M - 1`, giving
`‖col_0‖₂² ≤ 7·M² + (M - 1)² = 549751095307`, or every entry has magnitude `M`,
in which case `M ∣ det B` so `|det B| ≥ M ≥ 2^k` and `|det B|^(1/k) ≥ 2`. -/
theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector gammaNum gammaDen basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 18 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have hM : ∀ i j, (basis i j).natAbs ≤ 262143 := by
    intro i j
    have hlt := entries i j
    have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hbits
    omega
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    have hdenPos : (0 : ℝ) < (gammaDen : ℝ) := by unfold gammaDen; positivity
    have hgammaPos : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by unfold gammaNum gammaDen; positivity
    by_cases hstrict : ∃ i0 : Fin k, (column i0).natAbs ≤ 262142
    · obtain ⟨i0, hi0⟩ := hstrict
      have hsq : ∀ i : Fin k, column i ^ 2 ≤ if i = i0 then (262142 : Int) ^ 2 else (262143 : Int) ^ 2 := by
        intro i
        split_ifs with h
        · subst h
          have hi : |column i| ≤ (262142 : Int) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hi0
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _
        · have hi : |column i| ≤ (262143 : Int) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hM i first
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _
      have hsum : squaredNorm column ≤ 549751095307 := by
        calc squaredNorm column
            ≤ ∑ i : Fin k, (if i = i0 then (262142 : Int) ^ 2 else (262143 : Int) ^ 2) :=
              Finset.sum_le_sum fun i _ => hsq i
          _ = (262142 : Int) ^ 2 + ((k : Int) - 1) * (262143 : Int) ^ 2 := by
              have hsplit := Finset.add_sum_erase Finset.univ
                (fun i : Fin k => if i = i0 then (262142 : Int) ^ 2 else (262143 : Int) ^ 2)
                (Finset.mem_univ i0)
              simp only [ite_true] at hsplit
              have herase : ∑ i ∈ Finset.univ.erase i0,
                  (if i = i0 then (262142 : Int) ^ 2 else (262143 : Int) ^ 2) =
                  ∑ _ ∈ Finset.univ.erase i0, (262143 : Int) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [if_neg (Finset.ne_of_mem_erase hi)]
              have hconst : ∑ _ ∈ Finset.univ.erase i0, (262143 : Int) ^ 2 =
                  ((k : Int) - 1) * (262143 : Int) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
                rw [hk1]
              linarith
          _ ≤ 549751095307 := by
              have hk8 : (k : Int) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
              nlinarith
      have hsqrt : Real.sqrt (squaredNorm column : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨hgammaPos, ?_⟩
        rw [div_pow, le_div_iff₀ (pow_pos hdenPos 2)]
        have hcast : (squaredNorm column : ℝ) ≤ (549751095307 : ℝ) := by exact_mod_cast hsum
        have hnum : (549751095307 : ℝ) * (gammaDen : ℝ) ^ 2 ≤ (gammaNum : ℝ) ^ 2 := by
          unfold gammaNum gammaDen; norm_num
        nlinarith
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot : 1 ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) :=
        Real.one_le_rpow det1 (by positivity)
      exact hsqrt.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot hgammaPos)
    · push Not at hstrict
      have hall : ∀ i : Fin k, (basis i first).natAbs = 262143 := by
        intro i
        have h1 := hM i first
        have h2 : 262142 < (basis i first).natAbs := hstrict i
        omega
      have hdvdCol : ∀ i : Fin k, (262143 : Int) ∣ basis i first := by
        intro i
        have hi := hall i
        rcases Int.natAbs_eq (basis i first) with hpos | hneg
        · exact ⟨1, by rw [hpos, hi]; norm_num⟩
        · exact ⟨-1, by rw [hneg, hi]; norm_num⟩
      have hdvdDet : (262143 : Int) ∣ basis.det := det_dvd_of_col_dvd basis first 262143 hdvdCol
      have hdetGe : (262143 : Nat) ≤ basis.det.natAbs := by
        obtain ⟨q, hq⟩ := hdvdDet
        have hq0 : q ≠ 0 := by intro h; simp [h] at hq; exact determinant hq
        have hq1 : 1 ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq0)
        have hmul : basis.det.natAbs = 262143 * q.natAbs := by
          rw [hq, Int.natAbs_mul]; rfl
        nlinarith
      have h2pow : (2 : ℝ) ^ k ≤ |(basis.det : ℝ)| := by
        have hnat : 2 ^ k ≤ basis.det.natAbs := by
          have hk8 : k ≤ 8 := by omega
          have h28 : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
          omega
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hnat
      have hdetRoot2 : (2 : ℝ) ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) := by
        have h := Real.rpow_le_rpow (by positivity) h2pow (show (0 : ℝ) ≤ (k : ℝ)⁻¹ by positivity)
        rwa [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at h
      have hsum : squaredNorm column ≤ 8 * (262143 : Int) ^ 2 := by
        have hsq : ∀ i : Fin k, column i ^ 2 = (262143 : Int) ^ 2 := by
          intro i
          rw [← sq_abs, ← Int.natCast_natAbs, hall i]
          norm_num
        simp only [squaredNorm, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk8 : (k : Int) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
        nlinarith
      have hsqrt : Real.sqrt (squaredNorm column : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) * 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hcast : (squaredNorm column : ℝ) ≤ (8 * (262143 : ℝ) ^ 2) := by exact_mod_cast hsum
        have hbound : (8 * (262143 : ℝ) ^ 2) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ) * 2) ^ 2 := by
          unfold gammaNum gammaDen; norm_num
        linarith
      exact hsqrt.trans (mul_le_mul_of_nonneg_left hdetRoot2 hgammaPos)

end HermiteSVP.RiscvChallenge
