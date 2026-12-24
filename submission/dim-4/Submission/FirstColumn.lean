import Challenge

namespace HermiteSVP.RiscvChallenge

open Finset

/-- Sharp coprime-corner Hermite bound for the first-column copy at cutoff 4.

Entries satisfy `|B i j| <= E := 131071`.  Two cases:

* some entry of column 0 has `|B i 0| <= E - 1 = 131070`, hence
  `||b_1||^2 <= (4-1) * E^2 + (E-1)^2 = 68718166023` and `|det B| >= 1`;
* every entry of column 0 has `|B i 0| = E`, hence `E | det B` by the column-0
  cofactor expansion (`Matrix.adjugate_mul`), so `|det B| >= E >= 19^4` and
  `|det B|^(1/k) >= 19`, while `||b_1||^2 = k*E^2 <= 68718428164 <= 262142^2`.

Both branches fit `gamma = 2621415000014306/10000000000`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 4)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 2621415000014306 10000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 17 := by interval_cases p <;> decide
  have ebound : ∀ i j, (basis i j).natAbs < 131072 := by
    intro i j
    have h := entries i j
    have hmono : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 17 :=
      Nat.pow_le_pow_right (by norm_num) hbits
    have hpow : (2 : Nat) ^ 17 = 131072 := by norm_num
    omega
  have hnle : n ≤ 4 := le_trans hpn hp
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have habs : ∀ i, |column i| ≤ (131071 : Int) := by
    intro i
    have h : (basis i first).natAbs < 131072 := ebound i first
    have h2 : (column i).natAbs ≤ 131071 := by
      show (basis i first).natAbs ≤ 131071
      omega
    rw [← Int.natCast_natAbs]
    exact_mod_cast h2
  have hsq : ∀ i, column i ^ 2 ≤ (131071 : Int) ^ 2 := by
    intro i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs i) 2
  have det1 : 1 ≤ |(basis.det : ℝ)| := by
    have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
  have detRoot : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    by_cases hsmall : ∃ i, |column i| ≤ (131070 : Int)
    · obtain ⟨i0, hi0⟩ := hsmall
      have hmem : i0 ∈ (univ : Finset (Fin n)) := mem_univ i0
      have hsplit : column i0 ^ 2 + ∑ x ∈ univ.erase i0, column x ^ 2 = squaredNorm column := by
        simpa [squaredNorm] using
          Finset.add_sum_erase (univ : Finset (Fin n)) (fun i => column i ^ 2) hmem
      have h1 : column i0 ^ 2 ≤ (131070 : Int) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi0 2
      have hcard : ((univ : Finset (Fin n)).erase i0).card ≤ 4 - 1 := by
        have h := Finset.card_erase_of_mem hmem
        simp only [card_univ, Fintype.card_fin] at h
        omega
      have h2 : ∑ x ∈ univ.erase i0, column x ^ 2 ≤ (3 : Int) * (131071 : Int) ^ 2 := by
        refine le_trans (Finset.sum_le_card_nsmul _ _ ((131071 : Int) ^ 2) (fun x _ => hsq x)) ?_
        rw [nsmul_eq_mul]
        have hc : ((((univ : Finset (Fin n)).erase i0).card : Int)) ≤ (3 : Int) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      have hnorm : squaredNorm column ≤ (68718166023 : Int) := by
        rw [← hsplit]
        have : (131070 : Int) ^ 2 + (3 : Int) * (131071 : Int) ^ 2 = (68718166023 : Int) := by norm_num
        omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (2621415000014306 : ℝ) / (10000000000 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hcast : ((squaredNorm column : Int) : ℝ) ≤ (68718166023 : ℝ) := by exact_mod_cast hnorm
        refine hcast.trans ?_
        rw [div_pow, le_div_iff₀ (by norm_num)]
        norm_num
      refine length.trans ?_
      push_cast
      nth_rewrite 1 [← mul_one ((2621415000014306 : ℝ) / (10000000000 : ℝ))]
      exact mul_le_mul_of_nonneg_left (by push_cast at detRoot ⊢; exact detRoot) (by norm_num)
    · push_neg at hsmall
      have hall : ∀ i, column i = (131071 : Int) ∨ column i = -(131071 : Int) := by
        intro i
        have h1 := habs i
        have h2 := hsmall i
        have : |column i| = (131071 : Int) := by omega
        exact abs_eq (by norm_num) |>.mp this
      have hdvd : (131071 : Int) ∣ basis.det := by
        have hexp : ∑ k, (Matrix.adjugate basis) first k * basis k first = basis.det := by
          have h := congrFun (congrFun (Matrix.adjugate_mul basis) first) first
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        rw [← hexp]
        refine Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left ?_ _)
        rcases hall k with h | h
        · exact ⟨1, by simpa using h⟩
        · exact ⟨-1, by simpa using h⟩
      have hdetge : (131071 : Int) ≤ |basis.det| :=
        Int.le_of_dvd (abs_pos.mpr determinant) ((dvd_abs _ _).mpr hdvd)
      have hnorm : squaredNorm column ≤ (262142 : Int) ^ 2 := by
        have hle : squaredNorm column ≤ ∑ _ : Fin n, (131071 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
        have hconst : ∑ _ : Fin n, (131071 : Int) ^ 2 = (n : Int) * (131071 : Int) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hn5 : (n : Int) ≤ (4 : Int) := by exact_mod_cast hnle
        have : (n : Int) * (131071 : Int) ^ 2 ≤ (4 : Int) * (131071 : Int) ^ 2 :=
          mul_le_mul_of_nonneg_right hn5 (by positivity)
        have hfin : (4 : Int) * (131071 : Int) ^ 2 ≤ (262142 : Int) ^ 2 := by norm_num
        rw [hconst] at hle
        omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (262142 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        exact_mod_cast hnorm
      have hdetgeR : ((131071 : ℝ)) ≤ ((|basis.det| : Int) : ℝ) := by exact_mod_cast hdetge
      have hbase : ((19 : ℝ) ^ (4 : ℕ)) ≤ ((|basis.det| : Int) : ℝ) := by
        refine le_trans ?_ hdetgeR
        norm_num
      have hdge : (1 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
        refine le_trans ?_ hdetgeR
        norm_num
      have hc : (((19 : ℝ) ^ (4 : ℕ))) ^ ((((4 : ℕ)) : ℝ))⁻¹ = (19 : ℝ) :=
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      have hstep : (19 : ℝ) ≤ ((|basis.det| : Int) : ℝ) ^ ((((4 : ℕ)) : ℝ))⁻¹ := by
        rw [← hc]
        exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have hn1 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn
      have hn5 : ((n : ℕ) : ℝ) ≤ (((4 : ℕ)) : ℝ) := by exact_mod_cast hnle
      have hexp : ((((4 : ℕ)) : ℝ))⁻¹ ≤ ((n : ℝ))⁻¹ := by
        first
          | (rw [inv_le_inv₀ (by positivity) hn1]; exact hn5)
          | exact inv_le_inv_of_le hn1 hn5
          | gcongr
      have hroot : (19 : ℝ) ≤ ((|basis.det| : Int) : ℝ) ^ ((n : ℝ)⁻¹) :=
        hstep.trans (Real.rpow_le_rpow_of_exponent_le hdge hexp)
      have hgam : (262142 : ℝ) ≤ (2621415000014306 : ℝ) / (10000000000 : ℝ) * (19 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
        norm_num
      refine length.trans ?_
      push_cast
      refine hgam.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      push_cast at hroot ⊢
      exact hroot

end HermiteSVP.RiscvChallenge
