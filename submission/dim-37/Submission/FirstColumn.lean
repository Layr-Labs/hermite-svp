import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 37)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 408207277307316574253 1000000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hn hpn
  have width : riscvDimensionEntryBits p ≤ 26 :=
    (by decide : ∀ q : Fin 38, 0 < q.val → riscvDimensionEntryBits q.val ≤ 26) ⟨p, by omega⟩ hp0
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (67108863 : Int) ^ 2 := by
      have habs : (column i).natAbs < 67108864 :=
        Nat.lt_of_lt_of_le (entries i first) (Nat.pow_le_pow_right (by decide) width)
      have hle : (column i).natAbs ≤ 67108863 := by omega
      have hi : |column i| ≤ (67108863 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 166633181246652453 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (67108863 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 37 := by exact_mod_cast (show n ≤ 37 by omega)
        omega
    have hsq : (squaredNorm column : ℝ) ≤ ((408207277307316574253 : ℝ) / (1000000000000 : ℝ)) ^ 2 := by
      have h1 : (squaredNorm column : ℝ) ≤ 166633181246652453 := by exact_mod_cast hnorm
      linarith [show (166633181246652453 : ℝ) ≤ ((408207277307316574253 : ℝ) / (1000000000000 : ℝ)) ^ 2 by norm_num]
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (408207277307316574253 : ℝ) / (1000000000000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    have hmul : ((408207277307316574253 : ℝ) / (1000000000000 : ℝ)) * 1 ≤ ((408207277307316574253 : ℝ) / (1000000000000 : ℝ)) * |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left detRoot (by positivity)
    linarith

end HermiteSVP.RiscvChallenge
