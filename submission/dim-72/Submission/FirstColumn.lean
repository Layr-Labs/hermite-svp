import Challenge

namespace HermiteSVP.RiscvChallenge

private def N_DIM : Nat := 72
private def A_NUM : Nat := 2388394377056211
private def B_DEN : Nat := 16384
private def Q_VAL : Nat := 18
private def B_MAX : Nat := 34
private def M_VAL : Nat := 17179869183
private def S_BEZ : Int := 21250649170405142560843

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 72)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 2388394377056211 16384 basis (fun i => basis i ⟨0, hk⟩) := by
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
    have hentry_nat (i : Fin k) : (column i).natAbs ≤ M_VAL := by
      have habs : (column i).natAbs < 2 ^ B_MAX :=
        (entries i first).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hbits)
      rw [hpow] at habs
      omega
    have hentry_sq (i : Fin k) : column i ^ 2 ≤ (M_VAL : Int) ^ 2 := by
      have hi : |column i| ≤ (M_VAL : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hentry_nat i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have bound_of_bez (hnorm : squaredNorm column ≤ S_BEZ) :
        HermiteLengthBound A_NUM B_DEN basis column := by
      have hnormR : (squaredNorm column : ℝ) ≤ ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 2 := by
        have h1 : (squaredNorm column : ℝ) ≤ (S_BEZ : ℝ) := by exact_mod_cast hnorm
        have h2 : (S_BEZ : ℝ) ≤ ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 2 := by
          unfold S_BEZ A_NUM B_DEN; norm_num
        exact h1.trans h2
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (A_NUM : ℝ) / (B_DEN : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by unfold A_NUM B_DEN; positivity, hnormR⟩
      have det1 : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs :=
          Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot : (1 : ℝ) ≤ (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹) :=
        Real.one_le_rpow det1 (by positivity)
      unfold HermiteLengthBound
      exact length.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left detRoot (by unfold A_NUM B_DEN; positivity))
    change HermiteLengthBound A_NUM B_DEN basis column
    by_cases hklt : k < N_DIM
    · apply bound_of_bez
      have hsum : squaredNorm column ≤ (k : Int) * (M_VAL : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (M_VAL : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => hentry_sq i
        _ = (k : Int) * (M_VAL : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hkInt : (k : Int) ≤ ((N_DIM - 1 : Nat) : Int) := by
        exact_mod_cast (show k ≤ N_DIM - 1 by unfold N_DIM at *; omega)
      have hmul : (k : Int) * (M_VAL : Int) ^ 2 ≤ ((N_DIM - 1 : Nat) : Int) * (M_VAL : Int) ^ 2 :=
        mul_le_mul_of_nonneg_right hkInt (by positivity)
      have htop : ((N_DIM - 1 : Nat) : Int) * (M_VAL : Int) ^ 2 ≤ S_BEZ := by
        unfold N_DIM M_VAL S_BEZ; norm_num
      linarith
    · have hkN : k = N_DIM := by unfold N_DIM at *; omega
      by_cases hex : ∃ i₀ : Fin k, (column i₀).natAbs < M_VAL
      · obtain ⟨i₀, hi₀⟩ := hex
        apply bound_of_bez
        have hi₀_sq : column i₀ ^ 2 ≤ ((M_VAL - 1 : Nat) : Int) ^ 2 := by
          have hle : (column i₀).natAbs ≤ M_VAL - 1 := by unfold M_VAL at *; omega
          have hi : |column i₀| ≤ ((M_VAL - 1 : Nat) : Int) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hle
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        unfold squaredNorm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have herase : ∑ i ∈ Finset.univ.erase i₀, column i ^ 2 ≤
            ((N_DIM - 1 : Nat) : Int) * (M_VAL : Int) ^ 2 := calc
          ∑ i ∈ Finset.univ.erase i₀, column i ^ 2
              ≤ ∑ _ ∈ Finset.univ.erase i₀, (M_VAL : Int) ^ 2 :=
                Finset.sum_le_sum fun i _ => hentry_sq i
          _ = ((Finset.univ.erase i₀).card : Int) * (M_VAL : Int) ^ 2 := by
                simp only [Finset.sum_const, nsmul_eq_mul]
          _ = ((N_DIM - 1 : Nat) : Int) * (M_VAL : Int) ^ 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                  Fintype.card_fin, hkN]
        have hcomb : ((M_VAL - 1 : Nat) : Int) ^ 2 +
            ((N_DIM - 1 : Nat) : Int) * (M_VAL : Int) ^ 2 ≤ S_BEZ := by
          unfold M_VAL N_DIM S_BEZ; norm_num
        linarith
      · have hex' (i : Fin k) : M_VAL ≤ (column i).natAbs := Nat.not_lt.mp fun h => hex ⟨i, h⟩
        have hdvd_col (i : Fin k) : (M_VAL : Int) ∣ column i := by
          have heq : (column i).natAbs = M_VAL := Nat.le_antisymm (hentry_nat i) (hex' i)
          rcases Int.natAbs_eq (column i) with h | h
          · rw [heq] at h; exact ⟨1, by linarith⟩
          · rw [heq] at h; exact ⟨-1, by linarith⟩
        have hdvd_det : (M_VAL : Int) ∣ basis.det := by
          rw [Matrix.det_apply']
          apply Finset.dvd_sum
          intro σ _
          apply dvd_mul_of_dvd_right
          exact dvd_trans (hdvd_col (σ first)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ first))
        have hM_le_det : (M_VAL : ℝ) ≤ |(basis.det : ℝ)| := by
          obtain ⟨q, hq⟩ := hdvd_det
          have hq0 : q ≠ 0 := by intro h0; apply determinant; rw [hq, h0, mul_zero]
          have hq1 : 1 ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq0)
          have hdnat : M_VAL ≤ basis.det.natAbs := by
            rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_right M_VAL hq1
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast hdnat
        let d : ℝ := |(basis.det : ℝ)|
        let D : ℝ := d ^ ((N_DIM : ℝ)⁻¹)
        have hd0 : 0 ≤ d := abs_nonneg _
        have hNne : N_DIM ≠ 0 := by unfold N_DIM; decide
        have hpowN : (2 : ℝ) ^ N_DIM ≤ (D ^ 4) ^ N_DIM := by
          have h1 : (2 : ℝ) ^ N_DIM ≤ (M_VAL : ℝ) ^ 4 := by
            unfold N_DIM M_VAL; norm_num
          have h2 : (M_VAL : ℝ) ^ 4 ≤ d ^ 4 :=
            pow_le_pow_left₀ (by unfold M_VAL; positivity) hM_le_det 4
          have h3 : (D ^ 4) ^ N_DIM = d ^ 4 := by
            calc (D ^ 4) ^ N_DIM = (D ^ N_DIM) ^ 4 := by ring
              _ = d ^ 4 := by rw [Real.rpow_inv_natCast_pow hd0 hNne]
          linarith
        have h2_le_D4 : (2 : ℝ) ≤ D ^ 4 := by
          have hr := Real.rpow_le_rpow (by positivity) hpowN
            (by positivity : (0 : ℝ) ≤ (N_DIM : ℝ)⁻¹)
          simpa only [Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 2) hNne,
            Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ D ^ 4) hNne] using hr
        have hnormN : (squaredNorm column : ℝ) ≤ (N_DIM : ℝ) * (M_VAL : ℝ) ^ 2 := by
          have hsum : squaredNorm column ≤ (N_DIM : Int) * (M_VAL : Int) ^ 2 := calc
            squaredNorm column ≤ ∑ _ : Fin k, (M_VAL : Int) ^ 2 :=
              Finset.sum_le_sum fun i _ => hentry_sq i
            _ = (k : Int) * (M_VAL : Int) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (N_DIM : Int) * (M_VAL : Int) ^ 2 := by rw [hkN]
          exact_mod_cast hsum
        let R : ℝ := (A_NUM : ℝ) / (B_DEN : ℝ) * D
        have hR0 : 0 ≤ R := by dsimp [R]; unfold A_NUM B_DEN; positivity
        have hR4 : ((N_DIM : ℝ) * (M_VAL : ℝ) ^ 2) ^ 2 ≤ (R ^ 2) ^ 2 := by
          have hnum : ((N_DIM : ℝ) * (M_VAL : ℝ) ^ 2) ^ 2 ≤ ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 4 * 2 := by
            unfold N_DIM M_VAL A_NUM B_DEN; norm_num
          have hmul : ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 4 * 2 ≤
              ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 4 * D ^ 4 :=
            mul_le_mul_of_nonneg_left h2_le_D4 (by unfold A_NUM B_DEN; positivity)
          have hring : (R ^ 2) ^ 2 = ((A_NUM : ℝ) / (B_DEN : ℝ)) ^ 4 * D ^ 4 := by
            dsimp [R]; ring
          linarith
        have hR2 : (N_DIM : ℝ) * (M_VAL : ℝ) ^ 2 ≤ R ^ 2 := by
          by_contra! hlt
          have := pow_lt_pow_left₀ hlt (by positivity : (0 : ℝ) ≤ R ^ 2) (by decide : 2 ≠ 0)
          linarith
        unfold HermiteLengthBound
        have hDeq : (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹) = D := congrArg (fun m : Nat => d ^ ((m : ℝ)⁻¹)) hkN
        rw [hDeq]
        exact Real.sqrt_le_iff.mpr ⟨hR0, hnormN.trans hR2⟩

end HermiteSVP.RiscvChallenge
