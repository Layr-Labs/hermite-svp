import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Maximum entry magnitude `2 ^ b(N) - 1` admitted at cutoff `N`. -/
def maxEntry (N : Nat) : Nat := 2 ^ riscvDimensionEntryBits N - 1

/-- Universal squared-norm threshold `(N - 1) * M^2 + (M - 1)^2` for the first column. -/
def firstColSqBound (N : Nat) : Nat :=
  let M := maxEntry N
  (N - 1) * M ^ 2 + (M - 1) ^ 2

private theorem riscvDimensionEntryBits_mono {p N : Nat} (hpN : p ≤ N) :
    riscvDimensionEntryBits p ≤ riscvDimensionEntryBits N := by
  unfold riscvDimensionEntryBits
  have hN : N ≤ BASIS_DIMENSION_DIVISOR * (N ⌈/⌉ BASIS_DIMENSION_DIVISOR) :=
    (gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l N
  have hp : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ N ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2 (by omega)
  omega

private theorem bmax_bounds {N : Nat} (hN : 2 ≤ N) :
    17 ≤ riscvDimensionEntryBits N ∧ N ≤ 4 * (riscvDimensionEntryBits N - 1) := by
  have hdiv : N ≤ BASIS_DIMENSION_DIVISOR * (N ⌈/⌉ BASIS_DIMENSION_DIVISOR) :=
    (gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l N
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS at *
  omega

private theorem maxEntry_bounds {N : Nat} (hN : 2 ≤ N) :
    131071 ≤ maxEntry N ∧
      2 ^ (riscvDimensionEntryBits N - 1) ≤ maxEntry N ∧
      maxEntry N + 1 = 2 ^ riscvDimensionEntryBits N := by
  have hB := (bmax_bounds hN).1
  unfold maxEntry
  have hpow17 : 2 ^ 17 ≤ 2 ^ riscvDimensionEntryBits N :=
    Nat.pow_le_pow_right (by decide) hB
  have hsplit : 2 ^ riscvDimensionEntryBits N = 2 ^ (riscvDimensionEntryBits N - 1) * 2 := by
    conv_lhs => rw [show riscvDimensionEntryBits N = (riscvDimensionEntryBits N - 1) + 1 by omega]
    exact pow_succ 2 _
  have hone : 1 ≤ 2 ^ (riscvDimensionEntryBits N - 1) := Nat.one_le_two_pow
  omega

private theorem dvd_det_of_first_col_dvd {k : Nat} (hk : 0 < k) (basis : Basis k) (d : Int)
    (hd : ∀ i : Fin k, d ∣ basis i ⟨0, hk⟩) : d ∣ basis.det := by
  let first : Fin k := ⟨0, hk⟩
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  have hprod : d ∣ ∏ j : Fin k, basis (σ j) j :=
    dvd_trans (hd (σ first))
      (Finset.dvd_prod_of_mem (fun j : Fin k => basis (σ j) j) (Finset.mem_univ first))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · simpa only [hσ, one_smul] using hprod
  · rw [hσ, Units.neg_smul, one_smul]
    exact dvd_neg.mpr hprod

private theorem length_of_sq_le {k a b : Nat} {basis : Basis k} {v : Vector k}
    (ha : 0 < a) (hb : 0 < b) (hdet : basis.det ≠ 0) {S : Nat}
    (hab : b ^ 2 * S ≤ a ^ 2) (hnorm : squaredNorm v ≤ (S : Int)) :
    HermiteLengthBound a b basis v := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hS_ab : (S : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hbR 2), mul_comm]
    exact_mod_cast hab
  have hnormR : (squaredNorm v : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 :=
    (show (squaredNorm v : ℝ) ≤ (S : ℝ) by exact_mod_cast hnorm).trans hS_ab
  have hsqrt : Real.sqrt (squaredNorm v : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hnormR⟩
  have det1 : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
    have dint : 1 ≤ basis.det.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast dint
  have detRoot : (1 : ℝ) ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) :=
    Real.one_le_rpow det1 (by positivity)
  unfold HermiteLengthBound
  exact hsqrt.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left detRoot (show (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) by positivity))

private theorem firstColumn_short_aux {N k a b M : Nat}
    (hN2 : 2 ≤ N) (hk : 0 < k) (hkN_le : k ≤ N)
    (ha : 0 < a) (hb : 0 < b)
    (hM13 : 131071 ≤ M) (h2N_M4 : 2 ^ N ≤ M ^ 4)
    (hab : b ^ 2 * ((N - 1) * M ^ 2 + (M - 1) ^ 2) ≤ a ^ 2)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (hv_nat : ∀ i : Fin k, (basis i ⟨0, hk⟩).natAbs ≤ M) :
    HermiteShortVector a b basis (fun i => basis i ⟨0, hk⟩) := by
  let first : Fin k := ⟨0, hk⟩
  let v : Vector k := fun i => basis i first
  let S : Nat := (N - 1) * M ^ 2 + (M - 1) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have hv_sq (i : Fin k) : v i ^ 2 ≤ (M : Int) ^ 2 := by
      have hi : |v i| ≤ (M : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hv_nat i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    by_cases hkN : k < N
    · have hsum : squaredNorm v ≤ (k : Int) * (M : Int) ^ 2 := by
        calc
          squaredNorm v ≤ ∑ _ : Fin k, (M : Int) ^ 2 :=
            Finset.sum_le_sum fun i _ => hv_sq i
          _ = (k : Int) * (M : Int) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_le : (k : Int) ≤ ((N - 1 : Nat) : Int) := by
        exact_mod_cast (show k ≤ N - 1 by omega)
      have hnorm : squaredNorm v ≤ (S : Int) := by
        dsimp only [S]
        push_cast
        nlinarith [sq_nonneg ((M - 1 : Nat) : Int), sq_nonneg (M : Int)]
      exact length_of_sq_le ha hb hdet hab hnorm
    · have hk_eq : k = N := by omega
      have hkR : (k : ℝ) = (N : ℝ) := by exact_mod_cast hk_eq
      by_cases hex : ∃ i₀ : Fin k, (v i₀).natAbs ≤ M - 1
      · obtain ⟨i₀, hi₀⟩ := hex
        have hi₀_sq : v i₀ ^ 2 ≤ ((M - 1 : Nat) : Int) ^ 2 := by
          have hi : |v i₀| ≤ ((M - 1 : Nat) : Int) := by
            rw [← Int.natCast_natAbs]
            exact_mod_cast hi₀
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        have herase : squaredNorm v = v i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 := by
          unfold squaredNorm
          exact (Finset.add_sum_erase Finset.univ (fun i : Fin k => v i ^ 2) (Finset.mem_univ i₀)).symm
        have hrest : ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 ≤
            ((N - 1 : Nat) : Int) * (M : Int) ^ 2 := by
          calc
            ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 ≤
                ∑ _ ∈ Finset.univ.erase i₀, (M : Int) ^ 2 :=
              Finset.sum_le_sum fun i _ => hv_sq i
            _ = ((N - 1 : Nat) : Int) * (M : Int) ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, hk_eq, nsmul_eq_mul]
        have hnorm : squaredNorm v ≤ (S : Int) := by
          dsimp only [S]
          push_cast
          linarith
        exact length_of_sq_le ha hb hdet hab hnorm
      · have hv_eq (i : Fin k) : (v i).natAbs = M := by
          have h1 : (v i).natAbs ≤ M := hv_nat i
          by_contra hne
          exact hex ⟨i, by omega⟩
        have hdvd_col (i : Fin k) : (M : Int) ∣ v i := by
          rcases Int.natAbs_eq (v i) with h | h
          · exact ⟨1, by rw [h, hv_eq i, mul_one]⟩
          · exact ⟨-1, by rw [h, hv_eq i, mul_neg_one]⟩
        have hdvd_det : (M : Int) ∣ basis.det :=
          dvd_det_of_first_col_dvd hk basis (M : Int) hdvd_col
        have hM_le_det : M ≤ basis.det.natAbs := by
          obtain ⟨c, hc⟩ := hdvd_det
          have hnat : basis.det.natAbs = M * c.natAbs := by
            rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
          have hpos : 0 < basis.det.natAbs := Int.natAbs_pos.mpr hdet
          have hc_pos : 1 ≤ c.natAbs := by
            by_contra hc0
            have h0 : c.natAbs = 0 := by omega
            rw [h0, Nat.mul_zero] at hnat
            omega
          calc
            M = M * 1 := (Nat.mul_one _).symm
            _ ≤ M * c.natAbs := Nat.mul_le_mul_left _ hc_pos
            _ = basis.det.natAbs := hnat.symm
        have h2N_le_det4 : 2 ^ N ≤ basis.det.natAbs ^ 4 :=
          h2N_M4.trans (Nat.pow_le_pow_left hM_le_det 4)
        have hdet_abs_eq : (basis.det.natAbs : ℝ) = |(basis.det : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have h2_le_root4 : (2 : ℝ) ≤ (|(basis.det : ℝ)| ^ ((N : ℝ)⁻¹)) ^ 4 := by
          have hpowR : (2 : ℝ) ^ N ≤ |(basis.det : ℝ)| ^ 4 := by
            rw [← hdet_abs_eq]
            exact_mod_cast h2N_le_det4
          have hr := Real.rpow_le_rpow (by positivity) hpowR (show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity)
          have hlhs : ((2 : ℝ) ^ N) ^ ((N : ℝ)⁻¹) = (2 : ℝ) :=
            Real.pow_rpow_inv_natCast (by norm_num) (by omega)
          have hdet_nn : (0 : ℝ) ≤ |(basis.det : ℝ)| := abs_nonneg _
          have hrhs : (|(basis.det : ℝ)| ^ 4) ^ ((N : ℝ)⁻¹) =
              (|(basis.det : ℝ)| ^ ((N : ℝ)⁻¹)) ^ 4 := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 4,
              ← Real.rpow_mul hdet_nn, ← Real.rpow_mul hdet_nn, mul_comm]
          rwa [hlhs, hrhs] at hr
        have hnorm_N : (squaredNorm v : ℝ) ≤ (N : ℝ) * (M : ℝ) ^ 2 := by
          have hsum : squaredNorm v ≤ (k : Int) * (M : Int) ^ 2 := by
            calc
              squaredNorm v ≤ ∑ _ : Fin k, (M : Int) ^ 2 :=
                Finset.sum_le_sum fun i _ => hv_sq i
              _ = (k : Int) * (M : Int) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsumR : (squaredNorm v : ℝ) ≤ (k : ℝ) * (M : ℝ) ^ 2 := by exact_mod_cast hsum
          rwa [hkR] at hsumR
        have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        have hS_ab : (S : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
          rw [div_pow, le_div_iff₀ (pow_pos hbR 2), mul_comm]
          exact_mod_cast hab
        have hpoly : ((N : ℝ) * (M : ℝ) ^ 2) ^ 2 ≤ 2 * (S : ℝ) ^ 2 := by
          have hN_R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have hM_R : (131071 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM13
          have hSR : (S : ℝ) = ((N : ℝ) - 1) * (M : ℝ) ^ 2 + ((M : ℝ) - 1) ^ 2 := by
            dsimp only [S]
            have hN1 : ((N - 1 : Nat) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hM1 : ((M - 1 : Nat) : ℝ) = (M : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            push_cast [hN1, hM1]
            rfl
          have hlin : 3 * ((N : ℝ) * (M : ℝ) ^ 2) ≤ 4 * (S : ℝ) := by
            rw [hSR]
            have hNm2 : 0 ≤ ((N : ℝ) - 2) * (M : ℝ) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            nlinarith
          have hnn : 0 ≤ (N : ℝ) * (M : ℝ) ^ 2 := by positivity
          nlinarith
        have hab4 : (S : ℝ) ^ 2 ≤ (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 := by
          have hS_nn : (0 : ℝ) ≤ (S : ℝ) := by positivity
          nlinarith
        let rhs : ℝ := (a : ℝ) / (b : ℝ) * |(basis.det : ℝ)| ^ ((N : ℝ)⁻¹)
        have hrhs_nn : 0 ≤ rhs := by dsimp [rhs]; positivity
        have h4 : ((N : ℝ) * (M : ℝ) ^ 2) ^ 2 ≤ (rhs ^ 2) ^ 2 := by
          have hrhs4 : (rhs ^ 2) ^ 2 =
              (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 * (|(basis.det : ℝ)| ^ ((N : ℝ)⁻¹)) ^ 4 := by
            dsimp [rhs]
            ring
          rw [hrhs4]
          have hab4_nn : 0 ≤ (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 := by positivity
          have hmul : 2 * (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 ≤
              (((a : ℝ) / (b : ℝ)) ^ 2) ^ 2 * (|(basis.det : ℝ)| ^ ((N : ℝ)⁻¹)) ^ 4 := by
            nlinarith
          nlinarith
        have h2 : (N : ℝ) * (M : ℝ) ^ 2 ≤ rhs ^ 2 := by
          have hnn1 : 0 ≤ (N : ℝ) * (M : ℝ) ^ 2 := by positivity
          have hnn2 : 0 ≤ rhs ^ 2 := sq_nonneg rhs
          nlinarith
        unfold HermiteLengthBound
        rw [hkR]
        exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hnorm_N.trans h2⟩

/-- Universal first-column Hermite-SVP bound using entry discreteness and determinant divisibility. -/
theorem firstColumn_short {N p k a b : Nat}
    (hN2 : 2 ≤ N) (hk : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N)
    (ha : 0 < a) (hb : 0 < b)
    (hab : b ^ 2 * firstColSqBound N ≤ a ^ 2)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector a b basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  obtain ⟨hM13, hMhalf, _⟩ := maxEntry_bounds hN2
  have hBmono : riscvDimensionEntryBits p ≤ riscvDimensionEntryBits N :=
    riscvDimensionEntryBits_mono hpN
  have hv_nat (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ maxEntry N := by
    have hlt := (hentries i ⟨0, hk⟩).trans_le (Nat.pow_le_pow_right (by decide) hBmono)
    have hMsucc := (maxEntry_bounds hN2).2.2
    omega
  have h2N_M4 : 2 ^ N ≤ (maxEntry N) ^ 4 := by
    have hN_le : N ≤ 4 * (riscvDimensionEntryBits N - 1) := (bmax_bounds hN2).2
    calc
      2 ^ N ≤ 2 ^ (4 * (riscvDimensionEntryBits N - 1)) :=
        Nat.pow_le_pow_right (by decide) hN_le
      _ = (2 ^ (riscvDimensionEntryBits N - 1)) ^ 4 := by
        rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (maxEntry N) ^ 4 := Nat.pow_le_pow_left hMhalf 4
  exact firstColumn_short_aux hN2 hk (hkp.trans hpN) ha hb hM13 h2N_M4 hab basis hdet hv_nat

end HermiteSVP.RiscvChallenge
