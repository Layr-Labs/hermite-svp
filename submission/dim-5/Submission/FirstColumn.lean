import Challenge

namespace HermiteSVP.RiscvChallenge

open Finset

/-- Sharp coprime-corner Hermite bound for the first-column copy at cutoff 5.

Entries satisfy `|B i j| <= E := 262143`.  Two cases:

* some entry of column 0 has `|B i 0| <= E - 1 = 262142`, hence
  `||b_1||^2 <= (5-1) * E^2 + (E-1)^2 = 343594237960` and `|det B| >= 1`;
* every entry of column 0 has `|B i 0| = E`, hence `E | det B` by the column-0
  cofactor expansion (`Matrix.adjugate_mul`), so `|det B| >= E >= 12^5` and
  `|det B|^(1/k) >= 12`, while `||b_1||^2 = k*E^2 <= 343594762245 <= 586170^2`.

Both branches fit `gamma = 5861691206128143/10000000000`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 5)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 5861691206128143 10000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 18 := by interval_cases p <;> decide
  have ebound : ∀ i j, (basis i j).natAbs < 262144 := by
    intro i j
    have h := entries i j
    have hmono : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) hbits
    have hpow : (2 : Nat) ^ 18 = 262144 := by norm_num
    omega
  have hnle : n ≤ 5 := le_trans hpn hp
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have habs : ∀ i, |column i| ≤ (262143 : Int) := by
    intro i
    have h : (basis i first).natAbs < 262144 := ebound i first
    have h2 : (column i).natAbs ≤ 262143 := by
      show (basis i first).natAbs ≤ 262143
      omega
    rw [← Int.natCast_natAbs]
    exact_mod_cast h2
  have hsq : ∀ i, column i ^ 2 ≤ (262143 : Int) ^ 2 := by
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
    by_cases hsmall : ∃ i, |column i| ≤ (262142 : Int)
    · obtain ⟨i0, hi0⟩ := hsmall
      have hmem : i0 ∈ (univ : Finset (Fin n)) := mem_univ i0
      have hsplit : column i0 ^ 2 + ∑ x ∈ univ.erase i0, column x ^ 2 = squaredNorm column := by
        simpa [squaredNorm] using
          Finset.add_sum_erase (univ : Finset (Fin n)) (fun i => column i ^ 2) hmem
      have h1 : column i0 ^ 2 ≤ (262142 : Int) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi0 2
      have hcard : ((univ : Finset (Fin n)).erase i0).card ≤ 5 - 1 := by
        have h := Finset.card_erase_of_mem hmem
        simp only [card_univ, Fintype.card_fin] at h
        omega
      have h2 : ∑ x ∈ univ.erase i0, column x ^ 2 ≤ (4 : Int) * (262143 : Int) ^ 2 := by
        refine le_trans (Finset.sum_le_card_nsmul _ _ ((262143 : Int) ^ 2) (fun x _ => hsq x)) ?_
        rw [nsmul_eq_mul]
        have hc : ((((univ : Finset (Fin n)).erase i0).card : Int)) ≤ (4 : Int) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      have hnorm : squaredNorm column ≤ (343594237960 : Int) := by
        rw [← hsplit]
        have : (262142 : Int) ^ 2 + (4 : Int) * (262143 : Int) ^ 2 = (343594237960 : Int) := by norm_num
        omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (5861691206128143 : ℝ) / (10000000000 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hcast : ((squaredNorm column : Int) : ℝ) ≤ (343594237960 : ℝ) := by exact_mod_cast hnorm
        refine hcast.trans ?_
        rw [div_pow, le_div_iff₀ (by norm_num)]
        norm_num
      refine length.trans ?_
      push_cast
      nth_rewrite 1 [← mul_one ((5861691206128143 : ℝ) / (10000000000 : ℝ))]
      exact mul_le_mul_of_nonneg_left (by push_cast at detRoot ⊢; exact detRoot) (by norm_num)
    · push_neg at hsmall
      have hall : ∀ i, column i = (262143 : Int) ∨ column i = -(262143 : Int) := by
        intro i
        have h1 := habs i
        have h2 := hsmall i
        have : |column i| = (262143 : Int) := by omega
        exact abs_eq (by norm_num) |>.mp this
      have hdvd : (262143 : Int) ∣ basis.det := by
        have hexp : ∑ k, (Matrix.adjugate basis) first k * basis k first = basis.det := by
          have h := congrFun (congrFun (Matrix.adjugate_mul basis) first) first
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        rw [← hexp]
        refine Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left ?_ _)
        rcases hall k with h | h
        · exact ⟨1, by simpa using h⟩
        · exact ⟨-1, by simpa using h⟩
      have hdetge : (262143 : Int) ≤ |basis.det| :=
        Int.le_of_dvd (abs_pos.mpr determinant) ((dvd_abs _ _).mpr hdvd)
      have hnorm : squaredNorm column ≤ (586170 : Int) ^ 2 := by
        have hle : squaredNorm column ≤ ∑ _ : Fin n, (262143 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
        have hconst : ∑ _ : Fin n, (262143 : Int) ^ 2 = (n : Int) * (262143 : Int) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hn5 : (n : Int) ≤ (5 : Int) := by exact_mod_cast hnle
        have : (n : Int) * (262143 : Int) ^ 2 ≤ (5 : Int) * (262143 : Int) ^ 2 :=
          mul_le_mul_of_nonneg_right hn5 (by positivity)
        have hfin : (5 : Int) * (262143 : Int) ^ 2 ≤ (586170 : Int) ^ 2 := by norm_num
        rw [hconst] at hle
        omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (586170 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        exact_mod_cast hnorm
      have hdetgeR : ((262143 : ℝ)) ≤ ((|basis.det| : Int) : ℝ) := by exact_mod_cast hdetge
      have hbase : ((12 : ℝ) ^ (5 : ℕ)) ≤ ((|basis.det| : Int) : ℝ) := by
        refine le_trans ?_ hdetgeR
        norm_num
      have hdge : (1 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
        refine le_trans ?_ hdetgeR
        norm_num
      have hc : (((12 : ℝ) ^ (5 : ℕ))) ^ ((((5 : ℕ)) : ℝ))⁻¹ = (12 : ℝ) :=
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      have hstep : (12 : ℝ) ≤ ((|basis.det| : Int) : ℝ) ^ ((((5 : ℕ)) : ℝ))⁻¹ := by
        rw [← hc]
        exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have hn1 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn
      have hn5 : ((n : ℕ) : ℝ) ≤ (((5 : ℕ)) : ℝ) := by exact_mod_cast hnle
      have hexp : ((((5 : ℕ)) : ℝ))⁻¹ ≤ ((n : ℝ))⁻¹ := by
        first
          | (rw [inv_le_inv₀ (by positivity) hn1]; exact hn5)
          | exact inv_le_inv_of_le hn1 hn5
          | gcongr
      have hroot : (12 : ℝ) ≤ ((|basis.det| : Int) : ℝ) ^ ((n : ℝ)⁻¹) :=
        hstep.trans (Real.rpow_le_rpow_of_exponent_le hdge hexp)
      have hgam : (586170 : ℝ) ≤ (5861691206128143 : ℝ) / (10000000000 : ℝ) * (12 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
        norm_num
      refine length.trans ?_
      push_cast
      refine hgam.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      push_cast at hroot ⊢
      exact hroot

end HermiteSVP.RiscvChallenge
