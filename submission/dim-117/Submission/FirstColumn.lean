import Challenge

namespace HermiteSVP.RiscvChallenge

private theorem ceilDiv_mono_left {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : x ⌈/⌉ d ≤ y ⌈/⌉ d :=
  (ceilDiv_le_iff_le_mul hd).2 (h.trans ((gc_mul_ceilDiv hd).le_u_l y))

private theorem entryBits_mono {p N : Nat} (h : p ≤ N) :
    riscvDimensionEntryBits p ≤ riscvDimensionEntryBits N := by
  unfold riscvDimensionEntryBits
  have := ceilDiv_mono_left (by decide : 0 < BASIS_DIMENSION_DIVISOR) h
  omega

/-- Symbolic short-vector guarantee for the first basis column on any `(p, k)` with `1 ≤ k ≤ p ≤ N`,
using the exact entry ceiling `M = 2 ^ b(N) - 1` from strict `< 2 ^ b(p)` magnitude bounds. -/
theorem firstColumn_short {N p k a b : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N)
    (hb : 0 < b)
    (hgamma : b ^ 2 * (N * (2 ^ riscvDimensionEntryBits N - 1) ^ 2) ≤ a ^ 2)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector a b basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · let M : Nat := 2 ^ riscvDimensionEntryBits N - 1
    have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ riscvDimensionEntryBits N :=
      Nat.pow_le_pow_right (by decide) (entryBits_mono hpN)
    have hpos : 1 ≤ 2 ^ riscvDimensionEntryBits N := Nat.one_le_two_pow
    have entry (i : Fin k) : column i ^ 2 ≤ (M : Int) ^ 2 := by
      have habs : (column i).natAbs < 2 ^ riscvDimensionEntryBits p := entries i first
      have hle : (column i).natAbs ≤ M := by dsimp [M]; omega
      have hi : |column i| ≤ (M : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hnorm : squaredNorm column ≤ ((N * M ^ 2 : Nat) : Int) := by
      calc
        squaredNorm column ≤ ∑ _ : Fin k, (M : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
        _ = (k : Int) * (M : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (N : Int) * (M : Int) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkp.trans hpN) (sq_nonneg _)
        _ = ((N * M ^ 2 : Nat) : Int) := by push_cast; rfl
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hgammaR : (b : ℝ) ^ 2 * ((N * M ^ 2 : Nat) : ℝ) ≤ (a : ℝ) ^ 2 := by
      exact_mod_cast hgamma
    have hsqR : (squaredNorm column : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      have h1 : (squaredNorm column : ℝ) ≤ ((N * M ^ 2 : Nat) : ℝ) := by exact_mod_cast hnorm
      have h2 : ((N * M ^ 2 : Nat) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (pow_pos hbR 2), mul_comm]
        exact hgammaR
      exact h1.trans h2
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsqR⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by positivity))

end HermiteSVP.RiscvChallenge
