import Challenge

namespace HermiteSVP.RiscvChallenge

private def N_DIM : Nat := 64
private def A_NUM : Nat := 68719476736
private def B_DEN : Nat := 1
private def Q_VAL : Nat := 16
private def B_MAX : Nat := 32
private def M_VAL : Nat := 4294967295

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 64)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 68719476736 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hkn : k ≤ N_DIM := hkp.trans hpn
  have hbits : riscvDimensionEntryBits p ≤ B_MAX := by
    have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ Q_VAL :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2
        (by unfold BASIS_DIMENSION_DIVISOR Q_VAL; omega)
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS B_MAX Q_VAL at *
    omega
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have hpow : 2 ^ B_MAX = M_VAL + 1 := by unfold B_MAX M_VAL; norm_num
    have hentry_sq (i : Fin k) : column i ^ 2 ≤ (M_VAL : Int) ^ 2 := by
      have habs : (column i).natAbs < 2 ^ B_MAX :=
        (entries i first).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hbits)
      rw [hpow] at habs
      have hle : (column i).natAbs ≤ M_VAL := by omega
      have hi : |column i| ≤ (M_VAL : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hnorm : squaredNorm column ≤ (A_NUM : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ (k : Int) * (M_VAL : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (M_VAL : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => hentry_sq i
        _ = (k : Int) * (M_VAL : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hkInt : (k : Int) ≤ (N_DIM : Int) := by exact_mod_cast hkn
      have hmul : (k : Int) * (M_VAL : Int) ^ 2 ≤ (N_DIM : Int) * (M_VAL : Int) ^ 2 :=
        mul_le_mul_of_nonneg_right hkInt (by positivity)
      have htop : (N_DIM : Int) * (M_VAL : Int) ^ 2 ≤ (A_NUM : Int) ^ 2 := by
        unfold N_DIM M_VAL A_NUM; norm_num
      linarith
    have hnormR : (squaredNorm column : ℝ) ≤ ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 2 := by
      have h1 : (squaredNorm column : ℝ) ≤ ((A_NUM : ℝ)) ^ 2 := by exact_mod_cast hnorm
      have h2 : ((A_NUM : ℝ)) ^ 2 ≤ ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 2 := by
        unfold A_NUM B_DEN; norm_num
      exact h1.trans h2
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (A_NUM : ℝ) / (B_DEN : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by unfold A_NUM B_DEN; positivity, hnormR⟩
    have det1 : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot : (1 : ℝ) ≤ (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹) :=
      Real.one_le_rpow det1 (by positivity)
    change HermiteLengthBound A_NUM B_DEN basis column
    unfold HermiteLengthBound
    exact length.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left detRoot (by unfold A_NUM B_DEN; positivity))

end HermiteSVP.RiscvChallenge
