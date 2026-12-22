import Challenge

namespace HermiteSVP.RiscvChallenge

private theorem ceilDiv_mono_left {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : x ⌈/⌉ d ≤ y ⌈/⌉ d :=
  (ceilDiv_le_iff_le_mul hd).2 (h.trans ((gc_mul_ceilDiv hd).le_u_l y))

private theorem entryBits_mono {p N : Nat} (h : p ≤ N) :
    riscvDimensionEntryBits p ≤ riscvDimensionEntryBits N := by
  unfold riscvDimensionEntryBits
  have := ceilDiv_mono_left (by decide : 0 < BASIS_DIMENSION_DIVISOR) h
  omega

/-- Sharp short-vector guarantee for the first basis column on any `(p, k)` with
`1 ≤ k ≤ p ≤ N` and `N ≥ 13`. Write `M = 2 ^ riscvDimensionEntryBits N - 1`
for the largest admissible entry magnitude and assume the coprime-corner
inequality `b² (N M² - 2M + 1) ≤ a²` together with `(6/5)^N ≤ M` (in the
equivalent integer form `6^N ≤ M * 5^N`).

If `k = N` and all `N` coordinates have magnitude exactly `M`, then `M ∣ det B`
by cofactor expansion along the first column, so `|det B|^(1/N) ≥ (6/5)` and
`‖col₀‖ = √N · M ≤ (a/b)·M^(1/N)`. Otherwise some coordinate is at most
`M - 1` (or `k < N`), so `‖col₀‖² ≤ N M² - 2M + 1 ≤ (a/b)²` and the usual
`|det B| ≥ 1` factor finishes. -/
theorem firstColumn_short {N p k a b : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N)
    (hb : 0 < b) (hN : 13 ≤ N)
    (hM : 6 ^ N ≤ (2 ^ riscvDimensionEntryBits N - 1) * 5 ^ N)
    (hgamma : b ^ 2 * (N * (2 ^ riscvDimensionEntryBits N - 1) ^ 2
        - 2 * (2 ^ riscvDimensionEntryBits N - 1) + 1) ≤ a ^ 2)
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
    have hexp : 1 ≤ riscvDimensionEntryBits N := by
      unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    have hpos2 : 2 ≤ 2 ^ riscvDimensionEntryBits N := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      simpa using this
    have hMpos : 1 ≤ M := by dsimp [M]; omega
    have entry (i : Fin k) : column i ^ 2 ≤ (M : Int) ^ 2 := by
      have habs : (column i).natAbs < 2 ^ riscvDimensionEntryBits p := entries i first
      have hle : (column i).natAbs ≤ M := by dsimp [M]; omega
      have hi : |column i| ≤ (M : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    -- Cast the natural-number corner bound to the reals/int.
    have hsub2 : 2 * M ≤ N * M ^ 2 := by
      have hMle : M ≤ M ^ 2 := by
        rw [sq]
        exact Nat.le_mul_of_pos_right M hMpos
      have hNM : 13 * M ^ 2 ≤ N * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) hN
      have h1 : 2 * M ≤ 13 * M := Nat.mul_le_mul_right M (by omega : 2 ≤ 13)
      have h2 : 13 * M ≤ 13 * M ^ 2 := Nat.mul_le_mul_left 13 hMle
      omega
    have hsub_cast_int : ((N * M ^ 2 - 2 * M + 1 : Nat) : Int) =
        (N : Int) * (M : Int) ^ 2 - 2 * (M : Int) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hsub2]
      push_cast
      rfl
    have hsub_cast : ((N * M ^ 2 - 2 * M + 1 : Nat) : ℝ) =
        (N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hsub2]
      push_cast
      rfl
    have hgammaR : (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1)
        ≤ (a : ℝ) ^ 2 := by
      have hcast : ((b ^ 2 * (N * M ^ 2 - 2 * M + 1) : Nat) : ℝ) ≤ (a : ℝ) ^ 2 := by
        exact_mod_cast hgamma
      rw [Nat.cast_mul, Nat.cast_pow, hsub_cast] at hcast
      exact hcast
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    unfold HermiteLengthBound
    by_cases hall : k = N ∧ ∀ i : Fin k, (column i).natAbs = M
    · -- All `k = N` entries have magnitude `M`, so `M ∣ det B`.
      have hdvd_col (i : Fin k) : (M : Int) ∣ basis i first := by
        have h1 : |basis i first| = (M : Int) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hall.2 i
        rcases (abs_eq (Int.natCast_nonneg M)).mp h1 with hpos' | hneg'
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
      have hdvd_det : (M : Int) ∣ basis.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        have hprod : (M : Int) ∣ ∏ i : Fin k, basis (σ i) i :=
          dvd_trans (hdvd_col (σ first)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ first))
        obtain ⟨m, hm⟩ := hprod
        refine ⟨Equiv.Perm.sign σ • m, ?_⟩
        rw [hm, mul_smul_comm]
      obtain ⟨q, hq⟩ := hdvd_det
      have hqne : q ≠ 0 := by
        intro h
        exact determinant (by rw [hq, h, mul_zero])
      have hdet_ge : (M : Int) ≤ |basis.det| := by
        rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
        have h1 : (1 : Int) ≤ |q| := Int.one_le_abs hqne
        exact le_mul_of_one_le_right (Int.natCast_nonneg M) h1
      -- `(6/5)^N ≤ M ≤ |det|`.
      have hreal : ((6 : ℝ) / 5) ^ N ≤ |(basis.det : ℝ)| := by
        have h1 : (M : ℝ) ≤ |(basis.det : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast hdet_ge
        have h2 : ((6 : ℝ) / 5) ^ N ≤ (M : ℝ) := by
          have hmr : (((6 : Nat) ^ N : Nat) : ℝ) ≤ ((M * 5 ^ N : Nat) : ℝ) := by
            exact_mod_cast hM
          push_cast at hmr
          rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ N)]
          exact hmr
        exact h2.trans h1
      have hroot : ((6 : ℝ) / 5) ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) := by
        have hkR : (k : ℝ) = (N : ℝ) := by exact_mod_cast hall.1
        have hcN : ((6 : ℝ) / 5) ^ (N : ℝ) = ((6 : ℝ) / 5) ^ N := by
          rw [show (N : ℝ) = ((N : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc ((6 : ℝ) / 5) = (((6 : ℝ) / 5) ^ (N : ℝ)) ^ ((N : ℝ)⁻¹) := by
              rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (6 : ℝ) / 5)]
              have hNne : (N : ℝ) ≠ 0 := by positivity
              rw [mul_inv_cancel₀ hNne, Real.rpow_one]
          _ ≤ |(basis.det : ℝ)| ^ ((N : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) (by rwa [hcN]) (by positivity)
          _ = |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) := by rw [hkR]
      -- The sharp corner inequality implies `√N·M ≤ (a/b)·(6/5)`.
      have hscalar : (N : ℝ) * (M : ℝ) ^ 2 ≤
          ((6 : ℝ) / 5) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1) := by
        have hN13 : (13 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
        have hMleM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
          have hnonneg : (0 : ℝ) ≤ (M : ℝ) := by linarith
          have h := mul_le_mul_of_nonneg_right hM1 hnonneg
          rw [one_mul] at h
          rw [sq]
          exact h
        have h143 : (143 : ℝ) * (M : ℝ) ≤ 11 * (N : ℝ) * (M : ℝ) ^ 2 := by
          have hN' : (143 : ℝ) ≤ 11 * (N : ℝ) := by linarith
          have hstep : (143 : ℝ) * (M : ℝ) ≤ 143 * (M : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hMleM2 (by norm_num)
          have hstep2 : (143 : ℝ) * (M : ℝ) ^ 2 ≤ 11 * (N : ℝ) * (M : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hN' (sq_nonneg (M : ℝ))
            linarith
          exact hstep.trans hstep2
        have h72 : (72 : ℝ) * (M : ℝ) - 36 ≤ 143 * (M : ℝ) := by linarith
        have hlin : (72 : ℝ) * (M : ℝ) - 36 ≤ 11 * (N : ℝ) * (M : ℝ) ^ 2 :=
          h72.trans h143
        linarith [hlin]
      have hnorm : squaredNorm column ≤ ((N * M ^ 2 : Nat) : Int) := by
        calc squaredNorm column ≤ ∑ _ : Fin k, (M : Int) ^ 2 :=
              Finset.sum_le_sum fun i _ => entry i
          _ = (k : Int) * (M : Int) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (N : Int) * (M : Int) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ N from by omega))
                (sq_nonneg _)
          _ = ((N * M ^ 2 : Nat) : Int) := by push_cast; rfl
      have hsqR : (squaredNorm column : ℝ) ≤
          ((a : ℝ) / (b : ℝ) * ((6 : ℝ) / 5)) ^ 2 := by
        have h1 : (squaredNorm column : ℝ) ≤ (N : ℝ) * (M : ℝ) ^ 2 := by
          have := hnorm
          have hcast : (squaredNorm column : ℝ) ≤ ((N * M ^ 2 : Nat) : ℝ) := by
            exact_mod_cast hnorm
          push_cast at hcast
          exact hcast
        have hb2pos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
        have step1 : (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2) ≤
            ((6 : ℝ) / 5) ^ 2 * ((b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1)) := by
          calc (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2)
              ≤ (b : ℝ) ^ 2 * (((6 : ℝ) / 5) ^ 2 *
                  ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)
            _ = ((6 : ℝ) / 5) ^ 2 * ((b : ℝ) ^ 2 *
                  ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1)) := by ring
        have step2 : ((6 : ℝ) / 5) ^ 2 * ((b : ℝ) ^ 2 *
            ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1)) ≤
            ((6 : ℝ) / 5) ^ 2 * (a : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hgammaR (by norm_num)
        have hfinal : (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2) ≤
            ((6 : ℝ) / 5) ^ 2 * (a : ℝ) ^ 2 := step1.trans step2
        have hmul : (b : ℝ) ^ 2 * (squaredNorm column : ℝ) ≤
            (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        rw [show ((a : ℝ) / (b : ℝ) * ((6 : ℝ) / 5)) ^ 2 =
            (a : ℝ) ^ 2 * ((6 : ℝ) / 5) ^ 2 / (b : ℝ) ^ 2 by field_simp]
        rw [le_div_iff₀ hb2pos]
        calc (squaredNorm column : ℝ) * (b : ℝ) ^ 2
            = (b : ℝ) ^ 2 * (squaredNorm column : ℝ) := by ring
          _ ≤ (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2) := hmul
          _ ≤ ((6 : ℝ) / 5) ^ 2 * (a : ℝ) ^ 2 := hfinal
          _ = (a : ℝ) ^ 2 * ((6 : ℝ) / 5) ^ 2 := by ring
      have length : Real.sqrt (squaredNorm column : ℝ) ≤
          (a : ℝ) / (b : ℝ) * ((6 : ℝ) / 5) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsqR⟩
      exact length.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    · -- Some coordinate is below `M` (or `k < N`), so the sharp squared-norm bound holds.
      have hbound : squaredNorm column ≤ ((N * M ^ 2 - 2 * M + 1 : Nat) : Int) := by
        rw [hsub_cast_int]
        by_cases hkfull : k = N
        · have hex : ∃ i₀ : Fin k, (column i₀).natAbs ≤ M - 1 := by
            by_contra h
            push Not at h
            apply hall
            refine ⟨hkfull, fun i => ?_⟩
            have hle : (column i).natAbs ≤ M := by
              have habs : (column i).natAbs < 2 ^ riscvDimensionEntryBits p := entries i first
              dsimp [M]
              omega
            have hlt := h i
            omega
          obtain ⟨i₀, hi₀⟩ := hex
          have hsq₀ : column i₀ ^ 2 ≤ ((M : Int) - 1) ^ 2 := by
            have hi : |column i₀| ≤ ((M : Int) - 1) := by
              have hcast : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by
                rw [Nat.cast_sub hMpos, Nat.cast_one]
              rw [← hcast, ← Int.natCast_natAbs]
              exact_mod_cast hi₀
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
          have hrest : ∑ i ∈ Finset.univ.erase i₀, column i ^ 2 ≤
              ((N : Int) - 1) * (M : Int) ^ 2 := by
            calc ∑ i ∈ Finset.univ.erase i₀, column i ^ 2
                ≤ ∑ _ ∈ Finset.univ.erase i₀, (M : Int) ^ 2 :=
                  Finset.sum_le_sum fun i _ => entry i
              _ = ((Finset.univ.erase i₀).card : Int) * (M : Int) ^ 2 := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
              _ = ((k - 1 : Nat) : Int) * (M : Int) ^ 2 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                    Fintype.card_fin]
              _ = ((N : Int) - 1) * (M : Int) ^ 2 := by
                  have hk1 : k - 1 = N - 1 := by omega
                  rw [hk1]
                  have hNcast : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
                  rw [hNcast]
          unfold squaredNorm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have heq : ((M : Int) - 1) ^ 2 + ((N : Int) - 1) * (M : Int) ^ 2 =
              (N : Int) * (M : Int) ^ 2 - 2 * (M : Int) + 1 := by ring
          linarith [hsq₀, hrest]
        · have hklt : (k : Int) ≤ (N : Int) - 1 := by
            have hkNat : k ≤ N - 1 := by omega
            have hNcast : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [← hNcast]
            exact_mod_cast hkNat
          have hsum : squaredNorm column ≤ (k : Int) * (M : Int) ^ 2 := by
            calc squaredNorm column ≤ ∑ _ : Fin k, (M : Int) ^ 2 :=
                  Finset.sum_le_sum fun i _ => entry i
              _ = (k : Int) * (M : Int) ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hstep : (k : Int) * (M : Int) ^ 2 ≤ (N : Int) * (M : Int) ^ 2 - 2 * (M : Int) + 1 := by
            have h1 : (k : Int) * (M : Int) ^ 2 ≤ ((N : Int) - 1) * (M : Int) ^ 2 :=
              mul_le_mul_of_nonneg_right hklt (sq_nonneg _)
            have hsqM : (0 : Int) ≤ ((M : Int) - 1) ^ 2 := sq_nonneg _
            have heq : (N : Int) * (M : Int) ^ 2 - 2 * (M : Int) + 1 =
                ((N : Int) - 1) * (M : Int) ^ 2 + ((M : Int) - 1) ^ 2 := by ring
            rw [heq]
            linarith
          exact hsum.trans hstep
      have h1 : (squaredNorm column : ℝ) ≤ (N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1 := by
        have hcast : (squaredNorm column : ℝ) ≤ ((N * M ^ 2 - 2 * M + 1 : Nat) : ℝ) := by
          exact_mod_cast hbound
        rwa [hsub_cast] at hcast
      have hsqR : (squaredNorm column : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) ^ 2)]
        have hmul : (b : ℝ) ^ 2 * (squaredNorm column : ℝ) ≤
            (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        calc (squaredNorm column : ℝ) * (b : ℝ) ^ 2
            = (b : ℝ) ^ 2 * (squaredNorm column : ℝ) := by ring
          _ ≤ (b : ℝ) ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2 - 2 * (M : ℝ) + 1) := hmul
          _ ≤ (a : ℝ) ^ 2 := hgammaR
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsqR⟩
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs :=
          Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast dint
      have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
      have := mul_le_mul_of_nonneg_left detRoot (by positivity : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ))
      rw [mul_one] at this
      exact length.trans this

end HermiteSVP.RiscvChallenge
