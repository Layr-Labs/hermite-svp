import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 34359738360 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hn hpn
  have width : riscvDimensionEntryBits p ≤ 32 :=
    (by decide : ∀ q : Fin 65, 0 < q.val → riscvDimensionEntryBits q.val ≤ 32) ⟨p, by omega⟩ hp0
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (4294967295 : Int) ^ 2 := by
      have habs : (column i).natAbs < 4294967296 :=
        Nat.lt_of_lt_of_le (entries i first) (Nat.pow_le_pow_right (by decide) width)
      have hle : (column i).natAbs ≤ 4294967295 := by omega
      have hi : |column i| ≤ (4294967295 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 1180591620167655489600 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (4294967295 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
        omega
    have hsq : (squaredNorm column : ℝ) ≤ ((34359738360 : ℝ) / (1 : ℝ)) ^ 2 := by
      have h1 : (squaredNorm column : ℝ) ≤ 1180591620167655489600 := by exact_mod_cast hnorm
      linarith [show (1180591620167655489600 : ℝ) ≤ ((34359738360 : ℝ) / (1 : ℝ)) ^ 2 by norm_num]
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (34359738360 : ℝ) / (1 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    have hmul : ((34359738360 : ℝ) / (1 : ℝ)) * 1 ≤ ((34359738360 : ℝ) / (1 : ℝ)) * |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left detRoot (by positivity)
    linarith

end HermiteSVP.RiscvChallenge
