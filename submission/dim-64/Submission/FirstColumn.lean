import Challenge

namespace HermiteSVP.RiscvChallenge

/-!
# The first basis column is short enough for `2251799813152769 / 65536`

Through cutoff 64 every eligible entry has magnitude at most `M = 2 ^ 32 - 1`, so the first
column has squared norm at most `64 * M ^ 2` and length at most `8 * M = 34359738360`.
The submitted ratio is `34359738360 - 8191 / 65536`, slightly *below* that worst case, so the
bound needs the determinant.

Two cases.

* If some coordinate misses the maximum (or the dimension is below 64) the squared norm drops
  to at most `64 * M ^ 2 - 2 * M + 1`, whose square root is already below the ratio, and
  `|det B| ^ (1/k) ≥ 1` because the determinant is a nonzero integer.
* Otherwise every coordinate is `±M`, so the first column is `M • w` with `w` a sign vector and
  `M ∣ det B`. A nonzero multiple of `M` has absolute value at least `M ≥ 2`, and `x ^ k ≥ 2`
  with `k ≤ 64` forces `x ≥ 1.01` (because `1.01 ^ 64 < 2`). Then
  `8 * M ≤ (2251799813152769 / 65536) * 1.01`.
-/

open scoped BigOperators

theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 2251799813152769 65536 basis (fun i => basis i ⟨0, hn⟩) := by
  classical
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p ≤ 32 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  set first : Fin n := ⟨0, hn⟩ with hfirst
  set column : Vector n := fun i => basis i first with hcolumn
  -- Every coordinate of the first column is bounded by `2 ^ 32 - 1`.
  have bound : ∀ i : Fin n, |column i| ≤ (4294967295 : Int) := by
    intro i
    have habs := entries i first
    have hle : (column i).natAbs < 4294967296 :=
      habs.trans_le (by
        calc 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) width
          _ = 4294967296 := by norm_num)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show (column i).natAbs ≤ 4294967295 by omega)
  have square_bound : ∀ i : Fin n, column i ^ 2 ≤ (4294967295 : Int) ^ 2 := by
    intro i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
  -- The determinant is a nonzero integer, so its root is at least one.
  have detOne : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
    have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
  have rootOne : (1 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow detOne (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [hcolumn, hfirst, mul_ite]
  · unfold HermiteLengthBound
    by_cases allMax : ∀ i : Fin n, |column i| = (4294967295 : Int)
    · -- Every coordinate is `±M`, so `M` divides the determinant.
      have hsmul : (fun j => basis j first)
          = (4294967295 : Int) • (fun i : Fin n => basis i first / 4294967295) := by
        funext i
        have hi : |basis i first| = (4294967295 : Int) := allMax i
        rcases (abs_eq (by norm_num : (0 : Int) ≤ 4294967295)).mp hi with h | h <;>
          simp [Pi.smul_apply, h]
      have hdet : basis.det
          = 4294967295 * (basis.updateCol first (fun i : Fin n => basis i first / 4294967295)).det := by
        conv_lhs => rw [← Matrix.updateCol_eq_self basis first, hsmul]
        exact Matrix.det_updateCol_smul basis first _ _
      have hdvd : (4294967295 : Int) ∣ basis.det := ⟨_, hdet⟩
      have hge : (2 : Int) ≤ |basis.det| := by
        have hd : (4294967295 : Int) ∣ |basis.det| := (dvd_abs _ _).mpr hdvd
        have hpos : 0 < |basis.det| := abs_pos.mpr determinant
        have := Int.le_of_dvd hpos hd
        omega
      have hD2 : (2 : ℝ) ≤ |(basis.det : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hge
      -- `x ^ n ≥ 2` and `n ≤ 64` force `x ≥ 1.01`.
      have hroot : (101 / 100 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        refine le_of_pow_le_pow_left₀ (n := n) (by omega) (Real.rpow_nonneg (abs_nonneg _) _) ?_
        rw [Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)]
        calc (101 / 100 : ℝ) ^ n ≤ (101 / 100 : ℝ) ^ 64 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ 2 := by norm_num
          _ ≤ _ := hD2
      -- The worst-case length is `8 * M`.
      have hnorm : squaredNorm column ≤ (34359738360 : Int) ^ 2 := by
        have hsum : squaredNorm column ≤ ∑ _ : Fin n, (4294967295 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => square_bound i
        refine hsum.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
        nlinarith [h]
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ 34359738360 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
      refine length.trans ?_
      have step : (34359738360 : ℝ)
          ≤ ((2251799813152769 : ℕ) : ℝ) / ((65536 : ℕ) : ℝ) * (101 / 100) := by
        norm_num
      refine step.trans ?_
      refine mul_le_mul_of_nonneg_left hroot ?_
      positivity
    · -- Some coordinate misses the maximum, so the squared norm has slack.
      obtain ⟨i0, hi0⟩ := not_forall.mp allMax
      have hsmall : |column i0| ≤ (4294967294 : Int) := by
        have := bound i0; omega
      have hsplit : squaredNorm column
          = column i0 ^ 2 + ∑ j ∈ Finset.univ.erase i0, column j ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j => column j ^ 2) (Finset.mem_univ i0)).symm
      have hrest : ∑ j ∈ Finset.univ.erase i0, column j ^ 2
          ≤ (Finset.univ.erase i0).card • ((4294967295 : Int) ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ (fun j _ => square_bound j)
      have hcard : (Finset.univ.erase i0).card ≤ 63 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0)]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      have hcardCast : ((Finset.univ.erase i0).card : Int) ≤ 63 := by exact_mod_cast hcard
      have hhead : column i0 ^ 2 ≤ (4294967294 : Int) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
      have hnorm : squaredNorm column ≤ (1180591620159065555011 : Int) := by
        rw [hsplit]
        have := hrest
        rw [nsmul_eq_mul] at this
        nlinarith [hcardCast, this, hhead]
      have length : Real.sqrt (squaredNorm column : ℝ)
          ≤ ((2251799813152769 : ℕ) : ℝ) / ((65536 : ℕ) : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have : ((squaredNorm column : Int) : ℝ) ≤ ((1180591620159065555011 : Int) : ℝ) := by
          exact_mod_cast hnorm
        refine this.trans ?_
        norm_num
      refine length.trans ?_
      calc ((2251799813152769 : ℕ) : ℝ) / ((65536 : ℕ) : ℝ)
          = ((2251799813152769 : ℕ) : ℝ) / ((65536 : ℕ) : ℝ) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left rootOne (by positivity)

end HermiteSVP.RiscvChallenge
