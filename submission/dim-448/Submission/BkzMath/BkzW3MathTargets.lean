import Submission.Bkz.BkzW3MathBridge

/-!
# Wave-3 Certified Quality Library (`gammaBarRatCE96_99`, 18 Tracks `dim-64..1024`)

Kernel-verified `BetaCertCE96_99` certificates (`β ∈ {28, 32, 83, 88, 89, 90}`),
anti-monotonicity lemmas, and all 18 progressive Gauss–Seidel / Exact-SVP quality theorems
`target_w3_dim{64..1024}` using `CohnElkiesBounds96` (`d = 1..96`).
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.W3MathTargets

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W3MathBridge

/-! ## Section 1: Fast Computable `Rat` Exp Evaluators (for instant `decide`!) -/

private def expLower8NatNum (num den : Nat) : Nat :=
  5040 * den ^ 7 + 5040 * num * den ^ 6 + 2520 * num ^ 2 * den ^ 5 + 840 * num ^ 3 * den ^ 4 +
    210 * num ^ 4 * den ^ 3 + 42 * num ^ 5 * den ^ 2 + 7 * num ^ 6 * den + num ^ 7

private def expLower8NatDen (den : Nat) : Nat := 5040 * den ^ 7

private theorem expLower8Nat_eq (num den : Nat) (hd : 0 < den) :
    ((expLower8NatNum num den : Rat) / (expLower8NatDen den : Rat)) =
      expLowerRat 8 ((num : Rat) / (den : Rat)) := by
  have hdQ : (den : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  unfold expLower8NatNum expLower8NatDen expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  field_simp [hdQ]
  ring

private def dBeta96NatCheck (muLoNum dHiNum s : Nat) : Bool :=
  if 2 ≤ s then
    let num := (s - 1) * s * muLoNum + 512 * dHiNum
    let den := 4 * s * 16777216
    decide (gammaBarCENum96 s * (expLower8NatDen den) ^ 4 ≤ 99000 * (expLower8NatNum num den) ^ 4)
  else true

/-! ## Section 2: `BetaCertCE96_99` & Master `progBkzHermiteBound_ce96_99` Theorems -/

structure BetaCertCE96_99 (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatCE96_99 β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatCE96_99 β ≤ (dHi : ℝ)

theorem gammaBarRatCE96_99_pos_rat (s : Nat) (h1 : 1 ≤ s) (h96 : s ≤ 96) :
    0 < gammaBarRatCE96_99 s := by
  have h := gammaBarRatCE96_99_ge_one h1 h96; linarith

private theorem dBeta_ce96_99_of_nat_check {β muLoNum dHiNum : Nat} (hβ : 2 ≤ β) (h96 : β ≤ 96)
    (hmuLo : (((muLoNum : Rat) / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 β)
    (hall : (List.range (β + 1)).all (dBeta96NatCheck muLoNum dHiNum) = true) :
    dBeta gammaBarRatCE96_99 β ≤ (((dHiNum : Rat) / 32768 : Rat) : ℝ) := by
  refine dBeta_le_of_cert_scaled gammaBarRatCE96_99 hβ (by positivity) (by positivity) hmuLo 8 2
    (fun s hs1 hs2 => gammaBarRatCE96_99_pos_rat s (by omega) (by omega)) (fun s hs1 hs2 => ?_)
  have hchk := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
  unfold dBeta96NatCheck at hchk
  simp only [hs1, ↓reduceIte] at hchk
  have hnat := of_decide_eq_true hchk
  let num := (s - 1) * s * muLoNum + 512 * dHiNum
  let den := 4 * s * 16777216
  have hden_pos : 0 < den := by dsimp only [den]; omega
  have hsQ : (s : Rat) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have harg : (((s - 1 : Nat) : Rat) * ((muLoNum : Rat) / 16777216) + ((dHiNum : Rat) / 32768) / (s : Rat)) / ((2 ^ 2 : Nat) : Rat) =
      ((num : Rat) / (den : Rat)) := by
    dsimp only [num, den]; push_cast; field_simp [hsQ]; ring
  unfold expLowerScaled
  rw [harg, ← expLower8Nat_eq num den hden_pos, div_pow]
  have hgb_eq : gammaBarRatCE96_99 s = (gammaBarCENum96 s : Rat) / 99000 := by
    unfold gammaBarRatCE96_99 gammaBarRatCE96; ring
  rw [hgb_eq, show (2 ^ 2 : Nat) = 4 by decide]
  have hden4 : (0 : Rat) < (expLower8NatDen den : Rat) ^ 4 := by
    unfold expLower8NatDen; positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 99000) hden4, mul_comm _ (99000 : Rat)]
  exact_mod_cast hnat

theorem progBkzHermiteBound_ce96_99_svp_le_rat
    {n β₁ : Nat} (hn : 2 ≤ n) (h96 : n ≤ 96)
    {gammaNum gammaDen : Nat} (hden : 0 < gammaDen)
    (hsmall : gammaBarRatCE96_99 n ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2) :
    ∀ k, 1 ≤ k → k ≤ n →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k β₁ 0 n 1 ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  have hrat_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have h1 : (1 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) := by
      have hgb1 := gammaBarRatCE96_99_ge_one (by omega) h96
      have hsq : (1 : Rat) ^ 2 ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := by simpa using hgb1.trans hsmall
      nlinarith [show (0 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) by positivity]
    have h1R : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1; simpa using h'
    simpa [progBkzHermiteBound] using h1R
  · have hmono : gammaBarRatCE96_99 k ≤ gammaBarRatCE96_99 n := gammaBarRatCE96_99_mono (by omega) hkn h96
    have hsq : (gammaBarRatCE96_99 k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
    have hsqrt : Real.sqrt (gammaBarRatCE96_99 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hrat_nn, hsq⟩
    simpa [progBkzHermiteBound, hk1_eq, hkn] using hsqrt

theorem progBkzHermiteBound_ce96_99_two_le_rat
    {n β₁ T₁ β₂ T₂ gammaNum gammaDen : Nat}
    (hn : β₂ < n) (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    {muHi1 dHi1 muHi2 dHi2 muLo2 : Rat}
    (hcert1 : BetaCertCE96_99 β₁ muHi1 dHi1)
    (hcert2 : BetaCertCE96_99 β₂ muHi2 dHi2)
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatCE96_99 β₂)
    (hmu_lo2_le_hi1 : muLo2 ≤ muHi1)
    {c1_hi : Rat} (hc1_nn : 0 ≤ c1_hi)
    (hc1 : (1 - 1 / (bkzNGS n β₁ : ℝ)) ^ T₁ ≤ (c1_hi : ℝ))
    {c2_hi : Rat} (_hc2_nn : 0 ≤ c2_hi)
    (hc2 : (1 - 1 / (bkzNGS n β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ))
    (q : Nat) (M : Rat)
    (_hgamma_pos : 0 < gammaNum)
    (hsmall : gammaBarRatCE96_99 β₂ ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hM_nn : 0 ≤ M)
    (hM_end : (((n - 1 : Nat) : Rat) * muHi2 + dHi2 / (n : Rat) +
        ((n - 1 : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_lo : (((β₂ : Nat) : Rat) * muHi2 + dHi2 / ((β₂ + 1 : Nat) : Rat) +
        ((β₂ : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_le : M ≤ ((2 ^ q : Nat) : Rat))
    (hexp : expUpperRat 10 q M ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k β₁ T₁ β₂ T₂ ≤
        (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  have hrat_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have h1 : (1 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) := by
      have hgb1 := gammaBarRatCE96_99_ge_one (by omega) hβ96
      have hsq : (1 : Rat) ^ 2 ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := by simpa using hgb1.trans hsmall
      nlinarith [show (0 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) by positivity]
    have h1R : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1; simpa using h'
    simpa [progBkzHermiteBound] using h1R
  · by_cases hkβ : k ≤ β₂
    · have hmono : gammaBarRatCE96_99 k ≤ gammaBarRatCE96_99 β₂ := gammaBarRatCE96_99_mono (by omega) hkβ hβ96
      have hsq : (gammaBarRatCE96_99 k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (gammaBarRatCE96_99 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hrat_nn, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hkβ] using hsqrt
    · have hk_gt : β₂ + 1 ≤ k := by omega
      have hcf_le1 : 1 - 1 / (bkzNGS k β₁ : ℝ) ≤ 1 - 1 / (bkzNGS n β₁ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k β₁ : ℝ) := by exact_mod_cast bkzNGS_pos k β₁
        have h2 : (bkzNGS k β₁ : ℝ) ≤ (bkzNGS n β₁ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₁) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1_le : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ ≤ (c1_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₁) hcf_le1 T₁).trans hc1
      have hcf_le2 : 1 - 1 / (bkzNGS k β₂ : ℝ) ≤ 1 - 1 / (bkzNGS n β₂ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k β₂ : ℝ) := by exact_mod_cast bkzNGS_pos k β₂
        have h2 : (bkzNGS k β₂ : ℝ) ≤ (bkzNGS n β₂ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₂) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2_le : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₂) hcf_le2 T₂).trans hc2
      set A : Rat := muHi2 + c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hd_nn : (0 : Rat) ≤ dHi2 := hcert2.hdHi_nn
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have hlo_pos : (0 : Rat) < ((β₂ + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < β₂ + 1)
        have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hnm1 : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hlo_q : (((β₂ + 1 : Nat) : Rat) - 1) * A + dHi2 / ((β₂ + 1 : Nat) : Rat) ≤ 2 * M := by
          have : (((β₂ + 1 : Nat) : Rat) - 1) = (β₂ : Rat) := by push_cast; ring
          rw [this]; dsimp only [A]; linarith
        have hhi_q : ((n : Rat) - 1) * A + dHi2 / (n : Rat) ≤ 2 * M := by
          rw [← hnm1]; dsimp only [A]; linarith
        have hlo_k : ((β₂ + 1 : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
        have hk_n : (k : Rat) ≤ (n : Rat) := by exact_mod_cast hkn
        have hlo_n : ((β₂ + 1 : Nat) : Rat) ≤ (n : Rat) := hlo_k.trans hk_n
        have hinv_conv :
            (((n : Rat) - (k : Rat)) * (dHi2 / ((β₂ + 1 : Nat) : Rat)) +
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (n : Rat))) ≥
            ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (k : Rat)) := by
          have h1 : (0 : Rat) ≤ ((n : Rat) - (k : Rat)) * ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * dHi2 *
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) := by
            have := mul_nonneg (sub_nonneg.mpr hk_n) (sub_nonneg.mpr hlo_k)
            exact mul_nonneg (mul_nonneg this hd_nn) (sub_nonneg.mpr hlo_n)
          have hdiff :
              (((n : Rat) - (k : Rat)) * (dHi2 / ((β₂ + 1 : Nat) : Rat)) +
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (n : Rat))) -
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (k : Rat)) =
              ((n : Rat) - (k : Rat)) * ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * dHi2 *
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) /
                (((β₂ + 1 : Nat) : Rat) * (n : Rat) * (k : Rat)) := by
            field_simp [hlo_pos.ne', hn_pos.ne', hkR_pos.ne']; ring
          have hden_pos : (0 : Rat) < ((β₂ + 1 : Nat) : Rat) * (n : Rat) * (k : Rat) := by positivity
          linarith [div_nonneg h1 hden_pos.le]
        by_cases hlen0 : (n : Rat) = ((β₂ + 1 : Nat) : Rat)
        · have hk_eq : (k : Rat) = (n : Rat) := le_antisymm hk_n (hlen0 ▸ hlo_k)
          rw [hkm1, hk_eq]; linarith
        · have hlen_pos : (0 : Rat) < (n : Rat) - ((β₂ + 1 : Nat) : Rat) :=
            lt_of_le_of_ne (sub_nonneg.mpr hlo_n) (Ne.symm (sub_ne_zero.mpr hlen0))
          have hw1 : (0 : Rat) ≤ (n : Rat) - (k : Rat) := sub_nonneg.mpr hk_n
          have hw2 : (0 : Rat) ≤ (k : Rat) - ((β₂ + 1 : Nat) : Rat) := sub_nonneg.mpr hlo_k
          have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlo_q hw1) (mul_le_mul_of_nonneg_left hhi_q hw2)
          have hlin : ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A) +
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A) =
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A) := by ring
          have hrhs_s : ((n : Rat) - (k : Rat)) * (2 * M) + ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) =
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by ring
          have hmul_le : ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by linarith
          have hfinal := le_of_mul_le_mul_left hmul_le hlen_pos
          rw [hkm1]; linarith
      have hslope_le : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
        unfold lllLogSlope
        have h50 : (1 : ℝ) / (((99 / 100 : Rat) : ℝ) - 1 / 4) = (50 / 37 : ℝ) := by norm_num
        rw [h50]
        have hexp_ge : ((50 / 37 : Rat) : ℝ) ≤ Real.exp (((39467 / 131072 : Rat) : ℝ)) := by
          have h1 : (50 / 37 : Rat) ≤ expLowerScaled 6 2 (39467 / 131072) := by
            norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]
          exact (by exact_mod_cast h1 : ((50 / 37 : Rat) : ℝ) ≤ (expLowerScaled 6 2 (39467 / 131072) : ℝ)).trans
            (expLowerScaled_le_exp (by norm_num) 6 2)
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (50 / 37 : ℝ)) (by simpa using hexp_ge)
        rw [Real.log_exp] at hlog
        push_cast at hlog ⊢; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have h1 := exp_le_expUpperRat hM_nn 10 q (by omega) hM_le
        have h2 : (expUpperRat 10 q M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hexp; simpa using h'
        exact h1.trans h2
      have harg_le :
          (((k : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ + dBeta gammaBarRatCE96_99 β₂ / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) / 2 ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
        have hpow1_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ := pow_nonneg (gsContractionFactor_nonneg k β₁) T₁
        have hpow2_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
        have hc1R_nn : (0 : ℝ) ≤ (c1_hi : ℝ) := by exact_mod_cast hc1_nn
        have hprod1 : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) ≤
            (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) :=
          (mul_le_mul_of_nonneg_left hslope_le hpow1_nn).trans (mul_le_mul_of_nonneg_right hpow1_le (by norm_num))
        have hdiff_mu : muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂ ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
          linarith [hcert1.hmuHi, hmuLo2]
        have hbr_nn : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have h1 : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
          have h2 : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := mul_nonneg hc1R_nn (by norm_num)
          linarith
        have hprod2 :
            (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂)) ≤
            (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) :=
          (mul_le_mul_of_nonneg_left (by linarith) hpow2_nn).trans (mul_le_mul_of_nonneg_right hpow2_le hbr_nn)
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hmu2 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
        have hd2 := div_le_div_of_nonneg_right hcert2.hdHi hk_pos.le
        have hkm1_prod := mul_le_mul_of_nonneg_left hprod2 hkm1_nn
        linarith
      by_cases hT1_0 : T₁ = 0
      · subst hT1_0
        have harg0 :
            (((k : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ + dBeta gammaBarRatCE96_99 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2 ≤ (M : ℝ) := by
          have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
          have hpow2_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
          have h1_le_c1 : (1 : ℝ) ≤ (c1_hi : ℝ) := by simpa using hc1
          have hbr_nn : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
            have h1 : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
            have h2 : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := mul_nonneg (by exact_mod_cast hc1_nn) (by norm_num)
            linarith
          have hdiff_nn : (0 : ℝ) ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
            have h1 : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
            linarith
          have hslope_le2 : lllLogSlope (99 / 100) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
            have : lllLogSlope (99 / 100) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := by nlinarith
            linarith
          have hprod2 :
              (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100) ≤
              (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) :=
            (mul_le_mul_of_nonneg_left hslope_le2 hpow2_nn).trans (mul_le_mul_of_nonneg_right hpow2_le hbr_nn)
          have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
            have h' := (Rat.cast_le (K := ℝ)).mpr hconv
            have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
            simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
          have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
            dsimp only [A]; push_cast; ring
          rw [hAR] at hconvR
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hmu2 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
          have hd2 := div_le_div_of_nonneg_right hcert2.hdHi hk_pos.le
          have hkm1_prod := mul_le_mul_of_nonneg_left hprod2 hkm1_nn
          linarith
        simpa [progBkzHermiteBound, hk1_eq, hkβ] using (Real.exp_le_exp.mpr harg0).trans hexp_M
      · simpa [progBkzHermiteBound, hk1_eq, hkβ, hT1_0] using (Real.exp_le_exp.mpr harg_le).trans hexp_M

/-! ## Section 3: Certified `muLo`, `muHi`, `BetaCertCE96_99`, & Anti-Monotonicity -/

theorem muLo_ce96_99_28 : ((939356 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 28 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 28 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_28 : muBeta gammaBarRatCE96_99 28 ≤ ((29355 / 524288 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 28 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_28 : BetaCertCE96_99 28 (29355 / 524288 : Rat) (146328 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_28,
    dBeta_ce96_99_of_nat_check (β := 28) (muLoNum := 939356) (dHiNum := 146328) (by omega) (by omega) muLo_ce96_99_28 (by decide)⟩

theorem muLo_ce96_99_32 : ((872038 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 32 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 32 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_32 : muBeta gammaBarRatCE96_99 32 ≤ ((436021 / 8388608 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 32 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_32 : BetaCertCE96_99 32 (436021 / 8388608 : Rat) (185352 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_32,
    dBeta_ce96_99_of_nat_check (β := 32) (muLoNum := 872038) (dHiNum := 185352) (by omega) (by omega) muLo_ce96_99_32 (by decide)⟩

theorem muLo_ce96_99_64 : ((579198 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 64 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 64 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_64 : muBeta gammaBarRatCE96_99 64 ≤ ((289601 / 8388608 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 64 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce96_99_72 : ((537290 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 72 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 72 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_72 : muBeta gammaBarRatCE96_99 72 ≤ ((268647 / 8388608 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 72 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce96_99_80 : ((502782 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 80 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 80 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_80 : muBeta gammaBarRatCE96_99 80 ≤ ((251393 / 8388608 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 80 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce96_99_83 : ((490087 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 83 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 83 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_83 : muBeta gammaBarRatCE96_99 83 ≤ ((490091 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 83 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_83 : BetaCertCE96_99 83 (490091 / 16777216 : Rat) (884181 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_83,
    dBeta_ce96_99_of_nat_check (β := 83) (muLoNum := 490087) (dHiNum := 884181) (by omega) (by omega) muLo_ce96_99_83 (by decide)⟩

theorem muLo_ce96_99_88 : ((471901 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 88 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 88 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_88 : muBeta gammaBarRatCE96_99 88 ≤ ((471905 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 88 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_88 : BetaCertCE96_99 88 (471905 / 16777216 : Rat) (965244 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_88,
    dBeta_ce96_99_of_nat_check (β := 88) (muLoNum := 471901) (dHiNum := 965244) (by omega) (by omega) muLo_ce96_99_88 (by decide)⟩

theorem muLo_ce96_99_89 : ((468681 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 89 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 89 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_89 : muBeta gammaBarRatCE96_99 89 ≤ ((468685 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 89 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_89 : BetaCertCE96_99 89 (468685 / 16777216 : Rat) (980036 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_89,
    dBeta_ce96_99_of_nat_check (β := 89) (muLoNum := 468681) (dHiNum := 980036) (by omega) (by omega) muLo_ce96_99_89 (by decide)⟩

theorem muLo_ce96_99_90 : ((465350 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 90 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 90 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muHi_ce96_99_90 : muBeta gammaBarRatCE96_99 90 ≤ ((232677 / 8388608 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega)
    (gammaBarRatCE96_99_pos_rat 90 (by omega) (by omega)) (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE96_99_90 : BetaCertCE96_99 90 (232677 / 8388608 : Rat) (996581 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_90,
    dBeta_ce96_99_of_nat_check (β := 90) (muLoNum := 465350) (dHiNum := 996581) (by omega) (by omega) muLo_ce96_99_90 (by decide)⟩

theorem muBeta_ce96_99_83_le_28 :
    muBeta gammaBarRatCE96_99 83 ≤ muBeta gammaBarRatCE96_99 28 := by
  have h1 := muHi_ce96_99_83
  have h2 := muLo_ce96_99_28
  have h3 : (490091 / 16777216 : Rat) ≤ (939356 / 16777216 : Rat) := by norm_num
  have h3R : ((490091 / 16777216 : Rat) : ℝ) ≤ ((939356 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_88_le_32 :
    muBeta gammaBarRatCE96_99 88 ≤ muBeta gammaBarRatCE96_99 32 := by
  have h1 := muHi_ce96_99_88
  have h2 := muLo_ce96_99_32
  have h3 : (471905 / 16777216 : Rat) ≤ (872038 / 16777216 : Rat) := by norm_num
  have h3R : ((471905 / 16777216 : Rat) : ℝ) ≤ ((872038 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_89_le_32 :
    muBeta gammaBarRatCE96_99 89 ≤ muBeta gammaBarRatCE96_99 32 := by
  have h1 := muHi_ce96_99_89
  have h2 := muLo_ce96_99_32
  have h3 : (468685 / 16777216 : Rat) ≤ (872038 / 16777216 : Rat) := by norm_num
  have h3R : ((468685 / 16777216 : Rat) : ℝ) ≤ ((872038 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_90_le_32 :
    muBeta gammaBarRatCE96_99 90 ≤ muBeta gammaBarRatCE96_99 32 := by
  have h1 := muHi_ce96_99_90
  have h2 := muLo_ce96_99_32
  have h3 : (232677 / 8388608 : Rat) ≤ (872038 / 16777216 : Rat) := by norm_num
  have h3R : ((232677 / 8388608 : Rat) : ℝ) ≤ ((872038 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_64_le_32 :
    muBeta gammaBarRatCE96_99 64 ≤ muBeta gammaBarRatCE96_99 32 := by
  have h1 := muHi_ce96_99_64
  have h2 := muLo_ce96_99_32
  have h3 : (289601 / 8388608 : Rat) ≤ (872038 / 16777216 : Rat) := by norm_num
  have h3R : ((289601 / 8388608 : Rat) : ℝ) ≤ ((872038 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_72_le_28 :
    muBeta gammaBarRatCE96_99 72 ≤ muBeta gammaBarRatCE96_99 28 := by
  have h1 := muHi_ce96_99_72
  have h2 := muLo_ce96_99_28
  have h3 : (268647 / 8388608 : Rat) ≤ (939356 / 16777216 : Rat) := by norm_num
  have h3R : ((268647 / 8388608 : Rat) : ℝ) ≤ ((939356 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_80_le_28 :
    muBeta gammaBarRatCE96_99 80 ≤ muBeta gammaBarRatCE96_99 28 := by
  have h1 := muHi_ce96_99_80
  have h2 := muLo_ce96_99_28
  have h3 : (251393 / 8388608 : Rat) ≤ (939356 / 16777216 : Rat) := by norm_num
  have h3R : ((251393 / 8388608 : Rat) : ℝ) ≤ ((939356 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

theorem muBeta_ce96_99_90_le_28 :
    muBeta gammaBarRatCE96_99 90 ≤ muBeta gammaBarRatCE96_99 28 := by
  have h1 := muHi_ce96_99_90
  have h2 := muLo_ce96_99_28
  have h3 : (232677 / 8388608 : Rat) ≤ (939356 / 16777216 : Rat) := by norm_num
  have h3R : ((232677 / 8388608 : Rat) : ℝ) ≤ ((939356 / 16777216 : Rat) : ℝ) := by exact_mod_cast h3
  linarith

/-! ## Section 4: All 18 Wave-3 Quality Target Theorems (`dim-64..1024`) -/

theorem target_w3_dim1024 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 7656 83 1500 ≤ (3125131 : ℝ) / 1 := by
  have hN1 : bkzNGS 1024 28 = 348 := by decide
  have hN2 : bkzNGS 1024 83 = 40 := by decide
  have hc1 : (1 - 1 / (348 : ℝ)) ^ 7656 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 348) (T := 7656) (by omega) (rLog := 47 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (40 : ℝ)) ^ 1500 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 40) (T := 1500) (by omega) (rLog := 3317 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 1024) (β₁ := 28) (T₁ := 7656) (β₂ := 83) (T₂ := 1500)
      (gammaNum := 3125131) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_83 muLo_ce96_99_83 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (490045 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim896 :
    ∀ k, 1 ≤ k → k ≤ 896 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 5874 83 2500 ≤ (482778 : ℝ) / 1 := by
  have hN1 : bkzNGS 896 28 = 267 := by decide
  have hN2 : bkzNGS 896 83 = 31 := by decide
  have hc1 : (1 - 1 / (267 : ℝ)) ^ 5874 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 267) (T := 5874) (by omega) (rLog := 245 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (31 : ℝ)) ^ 2500 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 31) (T := 2500) (by omega) (rLog := 537 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 7
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 896) (β₁ := 28) (T₁ := 5874) (β₂ := 83) (T₂ := 2500)
      (gammaNum := 482778) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_83 muLo_ce96_99_83 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (428845 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim768 :
    ∀ k, 1 ≤ k → k ≤ 768 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 4334 83 3000 ≤ (74629 : ℝ) / 1 := by
  have hN1 : bkzNGS 768 28 = 197 := by decide
  have hN2 : bkzNGS 768 83 = 23 := by decide
  have hc1 : (1 - 1 / (197 : ℝ)) ^ 4334 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 197) (T := 4334) (by omega) (rLog := 333 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (23 : ℝ)) ^ 3000 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 23) (T := 3000) (by omega) (rLog := 5825 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 7
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 768) (β₁ := 28) (T₁ := 4334) (β₂ := 83) (T₂ := 3000)
      (gammaNum := 74629) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_83 muLo_ce96_99_83 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (183833 / 16384 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim640 :
    ∀ k, 1 ≤ k → k ≤ 640 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 3014 83 3000 ≤ (11548 : ℝ) / 1 := by
  have hN1 : bkzNGS 640 28 = 137 := by decide
  have hN2 : bkzNGS 640 83 = 17 := by decide
  have hc1 : (1 - 1 / (137 : ℝ)) ^ 3014 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 137) (T := 3014) (by omega) (rLog := 959 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (17 : ℝ)) ^ 3000 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 17) (T := 3000) (by omega) (rLog := 7945 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 8
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 640) (β₁ := 28) (T₁ := 3014) (β₂ := 83) (T₂ := 3000)
      (gammaNum := 11548) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_83 muLo_ce96_99_83 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (613039 / 65536 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim512 :
    ∀ k, 1 ≤ k → k ≤ 512 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 1936 83 2000 ≤ (1790 : ℝ) / 1 := by
  have hN1 : bkzNGS 512 28 = 88 := by decide
  have hN2 : bkzNGS 512 83 = 11 := by decide
  have hc1 : (1 - 1 / (88 : ℝ)) ^ 1936 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 88) (T := 1936) (by omega) (rLog := 187 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (11 : ℝ)) ^ 2000 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 11) (T := 2000) (by omega) (rLog := 12491 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 8
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 512) (β₁ := 28) (T₁ := 1936) (β₂ := 83) (T₂ := 2000)
      (gammaNum := 1790) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_83 muLo_ce96_99_83 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      3 (245431 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim1024_b90 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 7656 90 470 ≤ (1472518 : ℝ) / 1 := by
  have hN1 : bkzNGS 1024 28 = 348 := by decide
  have hN2 : bkzNGS 1024 90 = 34 := by decide
  have hc1 : (1 - 1 / (348 : ℝ)) ^ 7656 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 348) (T := 7656) (by omega) (rLog := 47 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (34 : ℝ)) ^ 470 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 34) (T := 470) (by omega) (rLog := 3912 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 1024) (β₁ := 28) (T₁ := 7656) (β₂ := 90) (T₂ := 470)
      (gammaNum := 1472518) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (465387 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim896_b90 :
    ∀ k, 1 ≤ k → k ≤ 896 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 5874 90 370 ≤ (250050 : ℝ) / 1 := by
  have hN1 : bkzNGS 896 28 = 267 := by decide
  have hN2 : bkzNGS 896 90 = 27 := by decide
  have hc1 : (1 - 1 / (267 : ℝ)) ^ 5874 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 267) (T := 5874) (by omega) (rLog := 245 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (27 : ℝ)) ^ 370 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 27) (T := 370) (by omega) (rLog := 4946 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 896) (β₁ := 28) (T₁ := 5874) (β₂ := 90) (T₂ := 370)
      (gammaNum := 250050) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (407287 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim768_b90 :
    ∀ k, 1 ≤ k → k ≤ 768 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 4334 90 275 ≤ (42493 : ℝ) / 1 := by
  have hN1 : bkzNGS 768 28 = 197 := by decide
  have hN2 : bkzNGS 768 90 = 20 := by decide
  have hc1 : (1 - 1 / (197 : ℝ)) ^ 4334 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 197) (T := 4334) (by omega) (rLog := 333 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (20 : ℝ)) ^ 275 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 20) (T := 275) (by omega) (rLog := 6723 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 768) (β₁ := 28) (T₁ := 4334) (β₂ := 90) (T₂ := 275)
      (gammaNum := 42493) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (349211 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim640_b90 :
    ∀ k, 1 ≤ k → k ≤ 640 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 3014 90 190 ≤ (7229 : ℝ) / 1 := by
  have hN1 : bkzNGS 640 28 = 137 := by decide
  have hN2 : bkzNGS 640 90 = 14 := by decide
  have hc1 : (1 - 1 / (137 : ℝ)) ^ 3014 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 137) (T := 3014) (by omega) (rLog := 959 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (14 : ℝ)) ^ 190 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 14) (T := 190) (by omega) (rLog := 9713 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 640) (β₁ := 28) (T₁ := 3014) (β₂ := 90) (T₂ := 190)
      (gammaNum := 7229) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      4 (291171 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim512_b90 :
    ∀ k, 1 ≤ k → k ≤ 512 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 1936 90 135 ≤ (1233 : ℝ) / 1 := by
  have hN1 : bkzNGS 512 28 = 88 := by decide
  have hN2 : bkzNGS 512 90 = 10 := by decide
  have hc1 : (1 - 1 / (88 : ℝ)) ^ 1936 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 88) (T := 1936) (by omega) (rLog := 187 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (10 : ℝ)) ^ 135 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 10) (T := 135) (by omega) (rLog := 13809 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 512) (β₁ := 28) (T₁ := 1936) (β₂ := 90) (T₂ := 135)
      (gammaNum := 1233) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      3 (233197 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim448_b90 :
    ∀ k, 1 ≤ k → k ≤ 448 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 957 90 106 ≤ (50943 : ℝ) / 100 := by
  have hN1 : bkzNGS 448 28 = 68 := by decide
  have hN2 : bkzNGS 448 90 = 8 := by decide
  have hc1 : (1 - 1 / (68 : ℝ)) ^ 957 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 68) (T := 957) (by omega) (rLog := 1939 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (8 : ℝ)) ^ 106 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 8) (T := 106) (by omega) (rLog := 17500 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 448) (β₁ := 28) (T₁ := 957) (β₂ := 90) (T₂ := 106)
      (gammaNum := 50943) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_28 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      3 (204252 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim400 :
    ∀ k, 1 ≤ k → k ≤ 400 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 924 88 50 ≤ (28443 : ℝ) / 100 := by
  have hN1 : bkzNGS 400 32 = 42 := by decide
  have hN2 : bkzNGS 400 88 = 7 := by decide
  have hc1 : (1 - 1 / (42 : ℝ)) ^ 924 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 42) (T := 924) (by omega) (rLog := 3157 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (7 : ℝ)) ^ 50 ≤ ((237 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 7) (T := 50) (by omega) (rLog := 20203 / 131072) (cT_hi := 237 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 400) (β₁ := 32) (T₁ := 924) (β₂ := 88) (T₂ := 50)
      (gammaNum := 28443) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_88 muLo_ce96_99_88 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 237 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
      3 (370309 / 65536 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim320 :
    ∀ k, 1 ≤ k → k ≤ 320 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 594 88 180 ≤ (9299 : ℝ) / 100 := by
  have hN1 : bkzNGS 320 32 = 27 := by decide
  have hN2 : bkzNGS 320 88 = 5 := by decide
  have hc1 : (1 - 1 / (27 : ℝ)) ^ 594 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 27) (T := 594) (by omega) (rLog := 4945 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (5 : ℝ)) ^ 180 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 5) (T := 180) (by omega) (rLog := 14623 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 6
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 320) (β₁ := 32) (T₁ := 594) (β₂ := 88) (T₂ := 180)
      (gammaNum := 9299) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_88 muLo_ce96_99_88 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      3 (74259 / 16384 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim256 :
    ∀ k, 1 ≤ k → k ≤ 256 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 396 89 40 ≤ (3735 : ℝ) / 100 := by
  have hN1 : bkzNGS 256 32 = 18 := by decide
  have hN2 : bkzNGS 256 89 = 4 := by decide
  have hc1 : (1 - 1 / (18 : ℝ)) ^ 396 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 18) (T := 396) (by omega) (rLog := 3745 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (4 : ℝ)) ^ 40 ≤ ((11 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 40) (by omega) (rLog := 18853 / 65536) (cT_hi := 11 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 256) (β₁ := 32) (T₁ := 396) (β₂ := 89) (T₂ := 40)
      (gammaNum := 3735) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_89 muLo_ce96_99_89 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 11 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      2 (118629 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim224 :
    ∀ k, 1 ≤ k → k ≤ 224 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 308 89 75 ≤ (2409 : ℝ) / 100 := by
  have hN1 : bkzNGS 224 32 = 14 := by decide
  have hN2 : bkzNGS 224 89 = 3 := by decide
  have hc1 : (1 - 1 / (14 : ℝ)) ^ 308 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 14) (T := 308) (by omega) (rLog := 607 / 8192) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 75 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 75) (by omega) (rLog := 6643 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 224) (β₁ := 32) (T₁ := 308) (β₂ := 89) (T₂ := 75)
      (gammaNum := 2409) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_89 muLo_ce96_99_89 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      2 (104255 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim208 :
    ∀ k, 1 ≤ k → k ≤ 208 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 264 89 93 ≤ (1937 : ℝ) / 100 := by
  have hN1 : bkzNGS 208 32 = 12 := by decide
  have hN2 : bkzNGS 208 89 = 3 := by decide
  have hc1 : (1 - 1 / (12 : ℝ)) ^ 264 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 12) (T := 264) (by omega) (rLog := 11403 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 93 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 93) (by omega) (rLog := 6643 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 208) (β₁ := 32) (T₁ := 264) (β₂ := 89) (T₂ := 93)
      (gammaNum := 1937) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_89 muLo_ce96_99_89 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      2 (24275 / 8192 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim192 :
    ∀ k, 1 ≤ k → k ≤ 192 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 242 89 118 ≤ (1558 : ℝ) / 100 := by
  have hN1 : bkzNGS 192 32 = 11 := by decide
  have hN2 : bkzNGS 192 89 = 3 := by decide
  have hc1 : (1 - 1 / (11 : ℝ)) ^ 242 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 11) (T := 242) (by omega) (rLog := 12491 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 118 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 118) (by omega) (rLog := 6643 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 6
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 192) (β₁ := 32) (T₁ := 242) (β₂ := 89) (T₂ := 118)
      (gammaNum := 1558) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_89 muLo_ce96_99_89 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      2 (89973 / 32768 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim160 :
    ∀ k, 1 ≤ k → k ≤ 160 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 176 90 23 ≤ (998 : ℝ) / 100 := by
  have hN1 : bkzNGS 160 32 = 8 := by decide
  have hN2 : bkzNGS 160 90 = 2 := by decide
  have hc1 : (1 - 1 / (8 : ℝ)) ^ 176 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 8) (T := 176) (by omega) (rLog := 17501 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (2 : ℝ)) ^ 23 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 2) (T := 23) (by omega) (rLog := 90851 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 160) (β₁ := 32) (T₁ := 176) (β₂ := 90) (T₂ := 23)
      (gammaNum := 998) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      2 (150743 / 65536 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim128 :
    ∀ k, 1 ≤ k → k ≤ 128 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 132 90 54 ≤ (656 : ℝ) / 100 := by
  have hN1 : bkzNGS 128 32 = 6 := by decide
  have hN2 : bkzNGS 128 90 = 2 := by decide
  have hc1 : (1 - 1 / (6 : ℝ)) ^ 132 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 6) (T := 132) (by omega) (rLog := 2987 / 16384) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (2 : ℝ)) ^ 54 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 2) (T := 54) (by omega) (rLog := 90851 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 128) (β₁ := 32) (T₁ := 132) (β₂ := 90) (T₂ := 54)
      (gammaNum := 656) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      1 (7701 / 4096 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim96 :
    ∀ k, 1 ≤ k → k ≤ 96 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 88 90 160 ≤ (4376 : ℝ) / 1000 := by
  have hN1 : bkzNGS 96 32 = 4 := by decide
  have hN2 : bkzNGS 96 90 = 2 := by decide
  have hc1 : (1 - 1 / (4 : ℝ)) ^ 88 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 88) (by omega) (rLog := 18853 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 5
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (2 : ℝ)) ^ 160 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 2) (T := 160) (by omega) (rLog := 90851 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 7
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_two_le_rat (n := 96) (β₁ := 32) (T₁ := 88) (β₂ := 90) (T₂ := 160)
      (gammaNum := 4376) (gammaDen := 1000) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE96_99_32 betaCertCE96_99_90 muLo_ce96_99_90 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      1 (96727 / 65536 : Rat) (by omega)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w3_dim88 :
    ∀ k, 1 ≤ k → k ≤ 88 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 0 88 1 ≤ (3400 : ℝ) / 1000 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_svp_le_rat (n := 88) (β₁ := 32) (by omega) (by omega)
      (gammaNum := 3400) (gammaDen := 1000) (by decide)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])

theorem target_w3_dim80 :
    ∀ k, 1 ≤ k → k ≤ 80 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 0 80 1 ≤ (3267 : ℝ) / 1000 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_svp_le_rat (n := 80) (β₁ := 28) (by omega) (by omega)
      (gammaNum := 3267) (gammaDen := 1000) (by decide)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])

theorem target_w3_dim72 :
    ∀ k, 1 ≤ k → k ≤ 72 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 28 0 72 1 ≤ (3118 : ℝ) / 1000 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_svp_le_rat (n := 72) (β₁ := 28) (by omega) (by omega)
      (gammaNum := 3118) (gammaDen := 1000) (by decide)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])

theorem target_w3_dim64 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) k 32 0 64 1 ≤ (2967 : ℝ) / 1000 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce96_99_svp_le_rat (n := 64) (β₁ := 32) (by omega) (by omega)
      (gammaNum := 2967) (gammaDen := 1000) (by decide)
      (by norm_num [gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum])

end HermiteSVP.Bkz.W3MathTargets
