import Submission.Step0.FPArith65

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Submission.Step0

open scoped BigOperators
open Real

-- =====================================================================
-- Section 5: `B9` Certified `FPCholesky` `T_sq` (`root2Pow` & `exp2Frac32`)
-- =====================================================================

/-- Iterated integer square root table `root2Pow j ≈ ⌊2^63 · 2^{2^{-j}}⌋` (`j = 0..30`). -/
def root2Pow : Nat → Nat
  | 0 => 2 ^ 64
  | j + 1 => Nat.sqrt (root2Pow j * 2 ^ 63)

/-- 100% pure algebraic upper bound: `(root2Pow j / B63) ^ (2^j) ≤ 2` for ALL `j`! -/
theorem root2Pow_pow_le_two (j : Nat) :
    ((root2Pow j : ℝ) / (B63 : ℝ)) ^ (2 ^ j) ≤ 2 := by
  induction j with
  | zero =>
    unfold root2Pow
    have h64 : ((2 ^ 64 : Nat) : ℝ) = 2 * (B63 : ℝ) := by
      have h' : ((2 ^ 64 : Nat) : ℝ) = ((2 * B63 : Nat) : ℝ) := congrArg Nat.cast (by unfold B63; rw [Nat.pow_succ, Nat.mul_comm])
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
    rw [Nat.pow_zero, pow_one, h64, mul_div_cancel_right₀ _ B63_pos_R.ne']
  | succ j ih =>
    have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
    have hsq_nat : root2Pow (j + 1) * root2Pow (j + 1) ≤ root2Pow j * B63 :=
      Nat.sqrt_le (root2Pow j * 2 ^ 63)
    have hsq_R : ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) ^ 2 ≤ (root2Pow j : ℝ) / (B63 : ℝ) := by
      have hR : ((root2Pow (j + 1) * root2Pow (j + 1) : Nat) : ℝ) ≤ ((root2Pow j * B63 : Nat) : ℝ) :=
        Nat.cast_le.mpr hsq_nat
      rw [Nat.cast_mul, Nat.cast_mul] at hR
      rw [div_pow, div_le_div_iff₀ (pow_pos h2_63_pos 2) h2_63_pos]
      calc (root2Pow (j + 1) : ℝ) ^ 2 * (B63 : ℝ)
          = ((root2Pow (j + 1) : ℝ) * (root2Pow (j + 1) : ℝ)) * (B63 : ℝ) := by ring
        _ ≤ ((root2Pow j : ℝ) * (B63 : ℝ)) * (B63 : ℝ) :=
            mul_le_mul_of_nonneg_right hR h2_63_pos.le
        _ = (root2Pow j : ℝ) * (B63 : ℝ) ^ 2 := by ring
    calc ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) ^ (2 ^ (j + 1))
        = (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) ^ 2) ^ (2 ^ j) := by
            rw [← pow_mul, Nat.pow_succ, mul_comm]
      _ ≤ ((root2Pow j : ℝ) / (B63 : ℝ)) ^ (2 ^ j) :=
            pow_le_pow_left₀ (sq_nonneg _) hsq_R (2 ^ j)
      _ ≤ 2 := ih

theorem root2Pow_le_rpow (j : Nat) :
    (root2Pow j : ℝ) / (B63 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) := by
  have h1 := Real.rpow_le_rpow (by positivity) (root2Pow_pow_le_two j)
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ j)
  rw [← Real.rpow_natCast _ (2 ^ j), ← Real.rpow_mul (by positivity)] at h1
  have hexp : ((2 ^ j : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) = 1 := by
    push_cast; field_simp
  rwa [hexp, Real.rpow_one] at h1

/-- Fractional `2^{F / 2^32}` certified lower bound using top 30 bits (`j = 1..30`) of `F < 2^32`. -/
def exp2Frac32Loop (F : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc1 := exp2Frac32Loop F j acc
    if (F / 2 ^ (32 - (j + 1))) % 2 = 1 then
      (acc1 * root2Pow (j + 1)) / 2 ^ 63
    else acc1

def exp2Frac32 (F : Nat) : Nat :=
  exp2Frac32Loop F 30 (2 ^ 63)

/-- Exact certified lower bound: `(exp2Frac32 F : ℝ) / B63 ≤ 2 ^ (F / 2^32)` (ZERO `Real.exp`!). -/
theorem exp2Frac32_le_rpow (F : Nat) :
    (exp2Frac32 F : ℝ) / (B63 : ℝ) ≤ (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) := by
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  suffices h : ∀ k ≤ 30,
      ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / (B63 : ℝ)) ≤
        (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) by
    have h30 := h 30 le_rfl
    have hdiv : ((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30 ≤ (F : ℝ) / (2 : ℝ) ^ 32 := by
      have hnat : (F / 4) * 4 ≤ F := Nat.div_mul_le_self F 4
      have hR : (((F / 4) * 4 : Nat) : ℝ) ≤ (F : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR
      rw [div_le_div_iff₀ (two_pow_pos_R 30) (two_pow_pos_R 32)]
      calc ((F / 2 ^ (32 - 30) : Nat) : ℝ) * (2 : ℝ) ^ 32
          = ((F / 4 : Nat) : ℝ) * 4 * (2 : ℝ) ^ 30 := by
              rw [show (32 - 30 : Nat) = 2 by decide, show (2 ^ 2 : Nat) = 4 by decide,
                  show (32 : Nat) = 2 + 30 by decide, pow_add]; norm_num; ring
        _ ≤ (F : ℝ) * (2 : ℝ) ^ 30 := mul_le_mul_of_nonneg_right hR (pow_nonneg (by norm_num) 30)
    exact h30.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv)
  intro k hk
  induction k with
  | zero =>
    unfold exp2Frac32Loop
    have hnn : (0 : ℝ) ≤ ((F / 2 ^ (32 - 0) : Nat) : ℝ) / (2 : ℝ) ^ 0 := by positivity
    calc ((2 ^ 63 : Nat) : ℝ) / (B63 : ℝ) = 1 := by
            rw [← B63_eq, div_self h2_63_pos.ne']
      _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (((F / 2 ^ (32 - 0) : Nat) : ℝ) / (2 : ℝ) ^ 0) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hnn
  | succ k ih =>
    unfold exp2Frac32Loop
    dsimp only
    have ihk := ih (by omega)
    have hq : F / 2 ^ (32 - (k + 1)) = 2 * (F / 2 ^ (32 - k)) + (F / 2 ^ (32 - (k + 1))) % 2 := by
      have h2 : 2 ^ (32 - k) = 2 ^ (32 - (k + 1)) * 2 := by
        rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ]
      rw [h2, ← Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (F / 2 ^ (32 - (k + 1))) 2
      omega
    split_ifs with hbit
    · have hmul_div : (((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1)) / 2 ^ 63 : Nat) : ℝ) / (B63 : ℝ) ≤
          ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / (B63 : ℝ)) * ((root2Pow (k + 1) : ℝ) / (B63 : ℝ)) := by
        have hnat := Nat.div_mul_le_self (exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1)) B63
        have hR : (((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1) / B63) * B63 : Nat) : ℝ) ≤
            ((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1) : Nat) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_mul, Nat.cast_mul] at hR
        rw [← B63_eq] at hR ⊢
        rw [div_mul_div_comm, div_le_div_iff₀ h2_63_pos (mul_pos h2_63_pos h2_63_pos)]
        nlinarith [h2_63_pos]
      have hmul_le : ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / (B63 : ℝ)) * ((root2Pow (k + 1) : ℝ) / (B63 : ℝ)) ≤
          (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) :=
        mul_le_mul ihk (root2Pow_le_rpow (k + 1)) (div_nonneg (Nat.cast_nonneg _) h2_63_pos.le) (by positivity)
      refine (hmul_div.trans hmul_le).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) = 2 * ((F / 2 ^ (32 - k) : Nat) : ℝ) + 1 := by
        rw [hq, hbit]; push_cast; ring
      rw [hqR, pow_succ]
      field_simp
    · have hbit0 : (F / 2 ^ (32 - (k + 1))) % 2 = 0 := by omega
      have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) = 2 * ((F / 2 ^ (32 - k) : Nat) : ℝ) := by
        rw [hq, hbit0, Nat.add_zero]; push_cast; ring
      refine ihk.trans_eq ?_
      congr 1
      rw [hqR, pow_succ]
      field_simp

/-- Certified integer squared-norm threshold `T_sq` computed directly from `FPCholesky` diagonals `D[0..m-1]`
(scale `2^P`) via `log2Fp32` + `exp2Frac32` (ZERO `65 × 65` Bareiss determinant, ZERO false positives,
and exact `T_sq = 8` fallback on unimodular `|det| = 1` lattices where `γ^2 = 8.70978...`). -/
def certifiedTSq (m P : Nat) (D : Nat → Nat) : Nat :=
  let S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
  let avg := S / m
  if avg < P * 2 ^ 32 + 1 then 8
  else
    let adj := avg - P * 2 ^ 32 - 1
    let E := adj / 2 ^ 32
    let F := adj % 2 ^ 32
    ((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E) / (GAMMA_DEN * GAMMA_DEN * 2 ^ 63)

/-- **`B9` Certified `T_sq` Soundness Theorem (ZERO False Positives, incl. `|det| = 1`!):**
Whenever `D i / 2^P ≤ (1 + η) * r_sq i` with `η ≤ 2^{-36}`, `m ≥ 1`, and `1 ≤ ∏ r_sq` (which holds
for every full-rank integer lattice basis since `det(B B^T) ∈ ℤ_{≥ 1}`):
`(certifiedTSq m P D : ℝ) ≤ (GAMMA_NUM / GAMMA_DEN)^2 * (∏_{i < m} r_sq i)^(1/m)`.
Hence ANY nonzero lattice vector `v` with `‖v‖^2 ≤ certifiedTSq m P D` satisfies
`HermiteLengthBound GAMMA_NUM GAMMA_DEN` unconditionally! -/
theorem certifiedTSq_le_gamma_sq {m P : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ P ≤ (1 + η) * r_sq i) :
    (certifiedTSq m P D : ℝ) ≤
      ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) := by
  unfold certifiedTSq
  dsimp only
  set S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
  set avg := S / m
  split_ifs with hsmall
  · have h8_le : (8 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
      unfold GAMMA_NUM GAMMA_DEN; norm_num
    have hr_ge1 : (1 : ℝ) ≤ (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.one_le_rpow hdet_ge1 (by positivity)
    have hgam_nn : (0 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := sq_nonneg _
    simpa only [Nat.cast_ofNat] using h8_le.trans (le_mul_of_one_le_right hgam_nn hr_ge1)
  · set adj := avg - P * 2 ^ 32 - 1
    set E := adj / 2 ^ 32
    set F := adj % 2 ^ 32
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
    have h1p_pos : (0 : ℝ) < 1 + η := by linarith
    have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
    have h2_32_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := two_pow_pos_R 32
    have hdiv_le : (((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E /
        (GAMMA_DEN * GAMMA_DEN * 2 ^ 63) : Nat) : ℝ) ≤
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
          ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E := by
      have hnat := Nat.div_mul_le_self ((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E)
        (GAMMA_DEN * GAMMA_DEN * B63)
      have hR : ((((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E /
          (GAMMA_DEN * GAMMA_DEN * B63)) * (GAMMA_DEN * GAMMA_DEN * B63) : Nat) : ℝ) ≤
          (((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E : Nat) : ℝ) := Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
      have hgd_pos : (0 : ℝ) < (GAMMA_DEN : ℝ) := by unfold GAMMA_DEN; positivity
      have hden_pos : (0 : ℝ) < (GAMMA_DEN : ℝ) * (GAMMA_DEN : ℝ) * (B63 : ℝ) :=
        mul_pos (mul_pos hgd_pos hgd_pos) h2_63_pos
      rw [← B63_eq]
      refine le_of_mul_le_mul_right ?_ hden_pos
      calc _ ≤ ((GAMMA_NUM : ℝ) * (GAMMA_NUM : ℝ)) * (exp2Frac32 F : ℝ) * (2 : ℝ) ^ E := hR
        _ = ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
              ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E *
              ((GAMMA_DEN : ℝ) * (GAMMA_DEN : ℝ) * (B63 : ℝ)) := by
              field_simp [hgd_pos.ne', h2_63_pos.ne']
    have hexp_F : ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E ≤
        (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) := by
      have h1 := mul_le_mul_of_nonneg_right (exp2Frac32_le_rpow F) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) E)
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast 2 E, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hdm : adj = 2 ^ 32 * E + F := (Nat.div_add_mod adj (2 ^ 32)).symm
      have hdmR : (adj : ℝ) = (2 : ℝ) ^ 32 * (E : ℝ) + (F : ℝ) := by
        have h' : (adj : ℝ) = ((2 ^ 32 * E + F : Nat) : ℝ) := congrArg Nat.cast hdm
        rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
      rw [hdmR]; field_simp [h2_32_pos.ne']; ring
    have hadj_le : (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) ≤
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) := by
      have hprod_D := (prod_log2Fp32_bounds (n := m) hD_pos).1
      have hprod_r : ∏ i ∈ Finset.range m, (D i : ℝ) ≤
          ((1 + η) * (2 : ℝ) ^ P) ^ m * ∏ i ∈ Finset.range m, r_sq i := by
        have hconst : ((1 + η) * (2 : ℝ) ^ P) ^ m = ∏ _i ∈ Finset.range m, ((1 + η) * (2 : ℝ) ^ P) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine prod_range_le_prod_range (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
        have := (div_le_iff₀ h2P_pos).mp (hD_hi i hi)
        nlinarith
      have hroot := Real.rpow_le_rpow (by positivity) (hprod_D.trans hprod_r)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le),
          ← Real.rpow_natCast ((1 + η) * (2 : ℝ) ^ P) m,
          ← Real.rpow_mul (by positivity)] at hroot
      have hmc : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
      rw [hmc, Real.rpow_one] at hroot
      have h1p_le : (1 + η) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) := by
        have h1m_le1 : 1 - η ≤ 1 := by linarith
        have h1m_pos : 0 < 1 - η := by
          have : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 2 := by norm_num
          linarith
        have h1 : 1 + η ≤ (1 + η) / (1 - η) := by
          rw [le_div_iff₀ h1m_pos]; nlinarith
        exact h1.trans (one_add_div_one_sub_le_rpow32 hη0 hη1)
      have hpow_le : (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) * ((1 + η) * (2 : ℝ) ^ P) ≤
          (2 : ℝ) ^ (((S : ℝ) / (2 : ℝ) ^ 32) * ((1 : ℝ) / (m : ℝ))) := by
        have hmul1 : (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) * ((1 + η) * (2 : ℝ) ^ P) ≤
            (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) * ((2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1p_le (by positivity)) (by positivity)
        refine hmul1.trans ?_
        rw [← Real.rpow_natCast 2 P, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have havg_mul : avg * m ≤ S := Nat.div_mul_le_self S m
        have havg_R : (avg : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast havg_mul
        have havg_eq : (adj : ℝ) + 1 + (P : ℝ) * (2 : ℝ) ^ 32 = (avg : ℝ) := by
          have hnat : adj + 1 + P * 2 ^ 32 = avg := by omega
          have h' : ((adj + 1 + P * 2 ^ 32 : Nat) : ℝ) = (avg : ℝ) := congrArg Nat.cast hnat
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h'
        rw [show (adj : ℝ) / (2 : ℝ) ^ 32 + (1 / (2 : ℝ) ^ 32 + (P : ℝ)) =
            ((adj : ℝ) + 1 + (P : ℝ) * (2 : ℝ) ^ 32) / (2 : ℝ) ^ 32 by field_simp [h2_32_pos.ne']; ring,
            havg_eq]
        have havg_div : (avg : ℝ) ≤ (S : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ hm_pos]; exact havg_R
        rw [show (S : ℝ) / (2 : ℝ) ^ 32 * (1 / (m : ℝ)) = ((S : ℝ) * (1 / (m : ℝ))) / (2 : ℝ) ^ 32 by ring]
        exact div_le_div_of_nonneg_right havg_div h2_32_pos.le
      have hcomb := hpow_le.trans hroot
      exact le_of_mul_le_mul_right (by linarith) (mul_pos h1p_pos h2P_pos)
    calc (((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E /
            (GAMMA_DEN * GAMMA_DEN * 2 ^ 63) : Nat) : ℝ)
        ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
            (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) := by linarith [hdiv_le]
      _ ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * (2 : ℝ) ^ ((adj : ℝ) / (2 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_left hexp_F (sq_nonneg _)
      _ ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
            (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hadj_le (sq_nonneg _)

private theorem root2Pow_ge_B63 (j : Nat) : B63 ≤ root2Pow j := by
  induction j with
  | zero => unfold root2Pow B63; decide
  | succ j ih =>
    unfold root2Pow; rw [← B63_eq]
    exact Nat.le_sqrt.mpr (Nat.mul_le_mul_right B63 ih)

private theorem root2Pow_rpow_le (j : Nat) :
    (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ j) ≤
      ((root2Pow j : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 2 := by
  set c : ℝ := 1 + (1 : ℝ) / (B63 : ℝ)
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hc_ge1 : (1 : ℝ) ≤ c := le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le)
  have hpow : (2 : ℝ) ≤ (((root2Pow j : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ j) := by
    induction j with
    | zero =>
      unfold root2Pow
      have h64 : ((2 ^ 64 : Nat) : ℝ) = 2 * (B63 : ℝ) := by
        have h' : ((2 ^ 64 : Nat) : ℝ) = ((2 * B63 : Nat) : ℝ) :=
          congrArg Nat.cast (by unfold B63; rw [Nat.pow_succ, Nat.mul_comm])
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
      rw [Nat.pow_zero, pow_one, h64, mul_div_cancel_right₀ _ h2_63_pos.ne']
      have hc2 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc_ge1
      nlinarith
    | succ j ih =>
      have hlt_nat : root2Pow j * B63 < (root2Pow (j + 1) + 1) * (root2Pow (j + 1) + 1) := by
        have h := Nat.lt_succ_sqrt (root2Pow j * 2 ^ 63)
        simpa only [root2Pow, B63_eq, sq] using h
      have hlt_R : (root2Pow j : ℝ) / (B63 : ℝ) ≤ (((root2Pow (j + 1) : ℝ) + 1) / (B63 : ℝ)) ^ 2 := by
        have hR : ((root2Pow j * B63 : Nat) : ℝ) ≤ (((root2Pow (j + 1) + 1) * (root2Pow (j + 1) + 1) : Nat) : ℝ) :=
          Nat.cast_le.mpr hlt_nat.le
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
        rw [div_pow, div_le_div_iff₀ h2_63_pos (pow_pos h2_63_pos 2)]
        nlinarith [h2_63_pos]
      have hr_ge1 : (1 : ℝ) ≤ (root2Pow (j + 1) : ℝ) / (B63 : ℝ) := by
        rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr (root2Pow_ge_B63 (j + 1))
      have hlin : ((root2Pow (j + 1) : ℝ) + 1) / (B63 : ℝ) ≤ ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c := by
        dsimp only [c]; rw [add_div, mul_add, mul_one, mul_one_div]
        have h1 : (1 : ℝ) / (B63 : ℝ) ≤ ((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) / (B63 : ℝ) :=
          div_le_div_of_nonneg_right hr_ge1 h2_63_pos.le
        linarith
      have hstep : (root2Pow j : ℝ) / (B63 : ℝ) * c ^ 2 ≤
          (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlin 2
        have hsq2 : (root2Pow j : ℝ) / (B63 : ℝ) ≤ (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c) ^ 2 :=
          hlt_R.trans hsq
        have hmul := mul_le_mul_of_nonneg_right hsq2 (sq_nonneg c)
        refine hmul.trans_eq ?_; ring
      calc (2 : ℝ) ≤ (((root2Pow j : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ j) := ih
        _ ≤ ((((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ 2) ^ (2 ^ j) :=
            pow_le_pow_left₀ (by positivity) hstep (2 ^ j)
        _ = (((root2Pow (j + 1) : ℝ) / (B63 : ℝ)) * c ^ 2) ^ (2 ^ (j + 1)) := by
            rw [← pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ j)]
  have h1 := Real.rpow_le_rpow (by norm_num) hpow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ j)
  rw [← Real.rpow_natCast _ (2 ^ j), ← Real.rpow_mul (by positivity)] at h1
  have hexp : ((2 ^ j : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) = 1 := by push_cast; field_simp
  rwa [hexp, Real.rpow_one] at h1

private theorem exp2Frac32Loop_ge_B63 (F k : Nat) : B63 ≤ exp2Frac32Loop F k (2 ^ 63) := by
  induction k with
  | zero => unfold exp2Frac32Loop B63; exact le_rfl
  | succ k ih =>
    unfold exp2Frac32Loop; dsimp only
    split_ifs
    · rw [← B63_eq]
      exact (Nat.le_div_iff_mul_le (by unfold B63; exact Nat.pow_pos (by decide))).mpr
        (Nat.mul_le_mul ih (root2Pow_ge_B63 (k + 1)))
    · exact ih

private theorem rpow_le_exp2Frac32 {F : Nat} (hF : F < 2 ^ 32) :
    (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) ≤
      ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) := by
  set c : ℝ := 1 + (1 : ℝ) / (B63 : ℝ)
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hc_ge1 : (1 : ℝ) ≤ c := le_add_of_nonneg_right (div_nonneg zero_le_one h2_63_pos.le)
  have hloop : ∀ k ≤ 30,
      (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) ≤
        ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / (B63 : ℝ)) * c ^ (3 * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold exp2Frac32Loop
      rw [Nat.sub_zero, Nat.div_eq_of_lt hF, Nat.cast_zero, zero_div, Real.rpow_zero,
          ← B63_eq, div_self h2_63_pos.ne', Nat.mul_zero, pow_zero, mul_one]
    | succ k ih =>
      intro hk
      unfold exp2Frac32Loop; dsimp only
      have ihk := ih (by omega)
      have hq : F / 2 ^ (32 - (k + 1)) = 2 * (F / 2 ^ (32 - k)) + (F / 2 ^ (32 - (k + 1))) % 2 := by
        have h2 : 2 ^ (32 - k) = 2 ^ (32 - (k + 1)) * 2 := by
          rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ]
        rw [h2, ← Nat.div_div_eq_div_mul]; have := Nat.div_add_mod (F / 2 ^ (32 - (k + 1))) 2; omega
      split_ifs with hbit
      · have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1) =
            ((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k + (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [hq, hbit, pow_succ]; push_cast; field_simp
        rw [hqR, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_le_mul ihk (root2Pow_rpow_le (k + 1)) (by positivity) (by positivity)
        set acc := exp2Frac32Loop F k (2 ^ 63)
        set r := root2Pow (k + 1)
        set acc' := (acc * r) / 2 ^ 63
        have hlt_nat : acc * r < (acc' + 1) * B63 := by
          have hBpos : 0 < B63 := by unfold B63; exact Nat.pow_pos (by decide)
          have hdm := Nat.div_add_mod (acc * r) B63
          have hml := Nat.mod_lt (acc * r) hBpos
          rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; dsimp only [acc']; rw [← B63_eq]; omega
        have hge_B : B63 ≤ acc' := by
          dsimp only [acc']; rw [← B63_eq]
          exact (Nat.le_div_iff_mul_le (by unfold B63; exact Nat.pow_pos (by decide))).mpr
            (Nat.mul_le_mul (exp2Frac32Loop_ge_B63 F k) (root2Pow_ge_B63 (k + 1)))
        have hacc'_ge1 : (1 : ℝ) ≤ (acc' : ℝ) / (B63 : ℝ) := by
          rw [one_le_div h2_63_pos]; exact Nat.cast_le.mpr hge_B
        have hdiv_step : ((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ)) ≤ ((acc' : ℝ) / (B63 : ℝ)) * c := by
          have hR : ((acc * r : Nat) : ℝ) ≤ (((acc' + 1) * B63 : Nat) : ℝ) := Nat.cast_le.mpr hlt_nat.le
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
          have h1 : ((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ)) ≤ ((acc' : ℝ) + 1) / (B63 : ℝ) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2_63_pos h2_63_pos) h2_63_pos]; nlinarith [h2_63_pos]
          have h2 : ((acc' : ℝ) + 1) / (B63 : ℝ) ≤ ((acc' : ℝ) / (B63 : ℝ)) * c := by
            dsimp only [c]; rw [add_div, mul_add, mul_one, mul_one_div]
            have := div_le_div_of_nonneg_right hacc'_ge1 h2_63_pos.le; linarith
          exact h1.trans h2
        calc _ ≤ (((acc : ℝ) / (B63 : ℝ)) * c ^ (3 * k)) * (((r : ℝ) / (B63 : ℝ)) * c ^ 2) := hmul
          _ = (((acc : ℝ) / (B63 : ℝ)) * ((r : ℝ) / (B63 : ℝ))) * c ^ (3 * k + 2) := by rw [pow_add]; ring
          _ ≤ (((acc' : ℝ) / (B63 : ℝ)) * c) * c ^ (3 * k + 2) :=
              mul_le_mul_of_nonneg_right hdiv_step (pow_nonneg (by linarith) _)
          _ = ((acc' : ℝ) / (B63 : ℝ)) * c ^ (3 * (k + 1)) := by
              rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, pow_succ]; ring
      · have hbit0 : (F / 2 ^ (32 - (k + 1))) % 2 = 0 := by omega
        have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1) =
            ((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k := by
          rw [hq, hbit0, Nat.add_zero, pow_succ]; push_cast; field_simp
        rw [hqR]
        exact ihk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc_ge1 (by omega)) (by positivity))
  have h30 := hloop 30 le_rfl
  have hF_le : (F : ℝ) / (2 : ℝ) ^ 32 ≤ ((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30 + (3 : ℝ) / (2 : ℝ) ^ 32 := by
    have hnat : F ≤ 4 * (F / 4) + 3 := by omega
    have hR : (F : ℝ) ≤ ((4 * (F / 4) + 3 : Nat) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hR
    rw [show (32 - 30 : Nat) = 2 by decide, show (2 ^ 2 : Nat) = 4 by decide,
        show (32 : Nat) = 2 + 30 by decide, pow_add]
    have h30p : (0 : ℝ) < (2 : ℝ) ^ 30 := two_pow_pos_R 30
    rw [div_le_iff₀ (mul_pos (by norm_num) h30p)]; field_simp [h30p.ne']; linarith
  calc (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32)
      ≤ (2 : ℝ) ^ (((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30 + (3 : ℝ) / (2 : ℝ) ^ 32) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hF_le
    _ = (2 : ℝ) ^ (((F / 2 ^ (32 - 30) : Nat) : ℝ) / (2 : ℝ) ^ 30) * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) :=
        Real.rpow_add (by norm_num) _ _
    _ ≤ (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * c ^ 90) * (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) :=
        mul_le_mul_of_nonneg_right h30 (by positivity)

private theorem rpow7_32_le : (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ 100000001 / 100000000 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hln2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harg : Real.log 2 * ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ (1 / 500000000 : ℚ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have h7 : (7 : ℝ) / (2 : ℝ) ^ 32 ≤ 1 / 500000000 := by norm_num
    have hlp : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    exact (mul_le_mul_of_nonneg_right hln2 (by positivity)).trans (by linarith only [h7])
  have hu := exp_le_expUpperQ (x := 1 / 500000000) (by norm_num) (by norm_num) (n := 3) (by decide)
  have hq : expUpperQ (1 / 500000000) 3 ≤ 100000001 / 100000000 := by norm_num [expUpperQ, expLowerQ, Nat.factorial]
  have hqR : (expUpperQ (1 / 500000000) 3 : ℝ) ≤ 100000001 / 100000000 := by
    have h := Rat.cast_le (K := ℝ).mpr hq; push_cast at h; exact h
  exact (Real.exp_le_exp.mpr harg).trans (hu.trans hqR)

private theorem one_add_invB63_pow90_le : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤ 1000000001 / 1000000000 := by
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have h1 : 1 + (1 : ℝ) / (B63 : ℝ) ≤ Real.exp ((1 : ℝ) / (B63 : ℝ)) := by
    linarith only [Real.add_one_le_exp ((1 : ℝ) / (B63 : ℝ))]
  have hp : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤ Real.exp ((90 : ℝ) / (B63 : ℝ)) := by
    calc _ ≤ (Real.exp ((1 : ℝ) / (B63 : ℝ))) ^ 90 := pow_le_pow_left₀ (by positivity) h1 90
      _ = Real.exp ((90 : ℝ) * ((1 : ℝ) / (B63 : ℝ))) := (Real.exp_nat_mul _ 90).symm
      _ = Real.exp ((90 : ℝ) / (B63 : ℝ)) := by ring_nf
  have harg : (90 : ℝ) / (B63 : ℝ) ≤ (1 / 2000000000 : ℚ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_le_div_iff₀ h2_63_pos (by norm_num)]
    have : 90 * 2000000000 ≤ B63 := by unfold B63; decide
    have hR : ((90 * 2000000000 : Nat) : ℝ) ≤ (B63 : ℝ) := Nat.cast_le.mpr this
    push_cast at hR; linarith only [hR]
  have hu := exp_le_expUpperQ (x := 1 / 2000000000) (by norm_num) (by norm_num) (n := 3) (by decide)
  have hq : expUpperQ (1 / 2000000000) 3 ≤ 1000000001 / 1000000000 := by norm_num [expUpperQ, expLowerQ, Nat.factorial]
  have hqR : (expUpperQ (1 / 2000000000) 3 : ℝ) ≤ 1000000001 / 1000000000 := by
    have h := Rat.cast_le (K := ℝ).mpr hq; push_cast at h; exact h
  exact hp.trans ((Real.exp_le_exp.mpr harg).trans (hu.trans hqR))

/-- **`B9` Certified `T_sq` Completeness Lower Bound (`#136`, tightened `#187` + `#188` strict `<`):**
For every full-rank integer lattice (`1 ≤ ∏ r_sq`) with `D i / 2^P ≥ (1 - η) * r_sq i` (`η ≤ 2^{-36}`):
1. `8 ≤ certifiedTSq m P D` (exact unimodular coverage!), AND
2. `(9999999 / 10000000) * (GAMMA_NUM / GAMMA_DEN)^2 * (∏ r_sq)^{1/m} - 1 < certifiedTSq m P D`
   (strict `<`, eliminating any integer-floor off-by-1 gap!). -/
theorem certifiedTSq_ge {m P : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_lo : ∀ i < m, (1 - η) * r_sq i ≤ (D i : ℝ) / (2 : ℝ) ^ P) :
    8 ≤ certifiedTSq m P D ∧
    (9999999 / 10000000 : ℝ) * ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) - 1 <
      (certifiedTSq m P D : ℝ) := by
  unfold certifiedTSq; dsimp only
  set S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
  set avg := S / m
  set R : ℝ := (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : (0 : ℝ) < 1 - η := by
    have : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 2 := by norm_num
    linarith
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h2_32_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := two_pow_pos_R 32
  have h2_63_pos : (0 : ℝ) < (B63 : ℝ) := B63_pos_R
  have hR_le : (1 - η) * (2 : ℝ) ^ P * R ≤ (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) := by
    have hprod_lo : ((1 - η) * (2 : ℝ) ^ P) ^ m * ∏ i ∈ Finset.range m, r_sq i ≤
        ∏ i ∈ Finset.range m, (D i : ℝ) := by
      rw [show ((1 - η) * (2 : ℝ) ^ P) ^ m = ∏ _i ∈ Finset.range m, ((1 - η) * (2 : ℝ) ^ P) by
            rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
      exact prod_range_le_prod_range (fun i hi => by have := hr i hi; positivity)
        (fun i hi => by have := (le_div_iff₀ h2P_pos).mp (hD_lo i hi); nlinarith)
    have hD_hi := (prod_log2Fp32_bounds (n := m) hD_pos).2
    have hroot := Real.rpow_le_rpow (by positivity) (hprod_lo.trans hD_hi) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le),
        ← Real.rpow_natCast ((1 - η) * (2 : ℝ) ^ P) m, ← Real.rpow_mul (by positivity),
        show (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hroot
    refine hroot.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hS_lt : S < (avg + 1) * m := by
      have hdm : avg * m + S % m = S := by rw [Nat.mul_comm]; exact Nat.div_add_mod S m
      have hml : S % m < m := Nat.mod_lt S (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hSR : (S : ℝ) ≤ ((avg : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hS_lt.le
    rw [show (((S + 2 * m : Nat) : ℝ) / (2 : ℝ) ^ 32) * (1 / (m : ℝ)) =
        (((S : ℝ) + 2 * (m : ℝ)) / (m : ℝ)) / (2 : ℝ) ^ 32 by push_cast; field_simp [hm_pos.ne', h2_32_pos.ne']]
    apply div_le_div_of_nonneg_right _ h2_32_pos.le
    rw [div_le_iff₀ hm_pos]; linarith
  have h1m_inv : (1 : ℝ) / (1 - η) ≤ 1000000001 / 1000000000 := by
    rw [div_le_iff₀ h1m_pos]
    have h36 : (1 : ℝ) / (2 : ℝ) ^ 36 < 1 / 10000000000 := by norm_num
    linarith only [hη1, h36]
  have h7_le : (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ 100000001 / 100000000 := rpow7_32_le
  have hc90 : (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤ 1000000001 / 1000000000 := one_add_invB63_pow90_le
  split_ifs with hsmall
  · refine ⟨le_rfl, ?_⟩
    have havg_le : (avg : ℝ) + 3 ≤ (P : ℝ) * (2 : ℝ) ^ 32 + 7 := by
      have hnat : avg + 3 ≤ P * 2 ^ 32 + 7 := by omega
      have hR := Nat.cast_le (α := ℝ).mpr hnat; push_cast at hR; linarith only [hR]
    have hpow : (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := by
      calc _ ≤ (2 : ℝ) ^ (((P : ℝ) * (2 : ℝ) ^ 32 + 7) / (2 : ℝ) ^ 32) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right havg_le h2_32_pos.le)
        _ = (2 : ℝ) ^ ((P : ℝ) + (7 : ℝ) / (2 : ℝ) ^ 32) := by congr 1; field_simp [h2_32_pos.ne']
        _ = (2 : ℝ) ^ P * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    have hR_ub : R ≤ (1000000001 / 1000000000 : ℝ) * (100000001 / 100000000) := by
      have h1 : (1 - η) * R ≤ (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := by
        have htr := hR_le.trans hpow
        refine le_of_mul_le_mul_right ?_ h2P_pos
        calc (1 - η) * R * (2 : ℝ) ^ P = (1 - η) * (2 : ℝ) ^ P * R := by ring
          _ ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := htr
          _ = (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ P := by ring
      have h2 : R ≤ (1 / (1 - η)) * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h1m_pos, mul_comm]; exact h1
      exact h2.trans (mul_le_mul h1m_inv h7_le (by positivity) (by norm_num))
    have hgam : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ 88 / 10 := by unfold GAMMA_NUM GAMMA_DEN; norm_num
    have hR_nn : 0 ≤ R := Real.rpow_nonneg (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le) _
    have hprod_ub : (9999999 / 10000000 : ℝ) * ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * R < 9 := by
      have h1 : (9999999 / 10000000 : ℝ) * ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ (9999999 / 10000000 : ℝ) * (88 / 10) :=
        mul_le_mul_of_nonneg_left hgam (by norm_num)
      have h2 := mul_le_mul h1 hR_ub hR_nn (by norm_num)
      exact h2.trans_lt (by norm_num)
    simp only [Nat.cast_ofNat]; linarith only [hprod_ub]
  · set adj := avg - P * 2 ^ 32 - 1
    set E := adj / 2 ^ 32
    set F := adj % 2 ^ 32
    have hF_lt : F < 2 ^ 32 := Nat.mod_lt adj (Nat.pow_pos (by decide))
    have h8_ge : 8 ≤ ((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E) / (GAMMA_DEN * GAMMA_DEN * 2 ^ 63) := by
      refine (Nat.le_div_iff_mul_le (by unfold GAMMA_DEN; positivity)).mpr ?_
      have h1 : 8 * (GAMMA_DEN * GAMMA_DEN) ≤ GAMMA_NUM * GAMMA_NUM := by unfold GAMMA_NUM GAMMA_DEN; decide
      have h2 : 2 ^ 63 ≤ exp2Frac32 F := exp2Frac32Loop_ge_B63 F 30
      have h3 : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by decide)
      calc 8 * (GAMMA_DEN * GAMMA_DEN * 2 ^ 63)
          = (8 * (GAMMA_DEN * GAMMA_DEN)) * 2 ^ 63 * 1 := by ring
        _ ≤ (GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    refine ⟨h8_ge, ?_⟩
    have hadj_eq : (avg : ℝ) + 3 = (P : ℝ) * (2 : ℝ) ^ 32 + (E : ℝ) * (2 : ℝ) ^ 32 + (F : ℝ) + 4 := by
      have hdm : adj = 2 ^ 32 * E + F := (Nat.div_add_mod adj (2 ^ 32)).symm
      have hnat : avg + 3 = P * 2 ^ 32 + E * 2 ^ 32 + F + 4 := by omega
      have hR := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hR; linarith only [hR]
    have hpow_split : (2 : ℝ) ^ (((avg : ℝ) + 3) / (2 : ℝ) ^ 32) =
        (2 : ℝ) ^ P * ((2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32)) := by
      rw [hadj_eq, show ((P : ℝ) * (2 : ℝ) ^ 32 + (E : ℝ) * (2 : ℝ) ^ 32 + (F : ℝ) + 4) / (2 : ℝ) ^ 32 =
          (P : ℝ) + ((E : ℝ) + ((F : ℝ) / (2 : ℝ) ^ 32 + (4 : ℝ) / (2 : ℝ) ^ 32)) by field_simp [h2_32_pos.ne']; ring,
          Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_natCast, Real.rpow_natCast]; ring
    have hR_step : R ≤ (1 / (1 - η)) * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 *
        (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) := by
      have h1 : (1 - η) * R ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [hpow_split] at hR_le
        refine le_of_mul_le_mul_right ?_ h2P_pos
        calc (1 - η) * R * (2 : ℝ) ^ P = (1 - η) * (2 : ℝ) ^ P * R := by ring
          _ ≤ (2 : ℝ) ^ P * ((2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32)) := hR_le
          _ = (2 : ℝ) ^ E * (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ P := by ring
      have h43 : (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32) = (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h3 : (1 - η) * R ≤ (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 *
          (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) := by
        calc (1 - η) * R ≤ _ := h1
          _ ≤ (2 : ℝ) ^ E * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 *
                (2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32)) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_exp2Frac32 hF_lt) (by positivity)) (by positivity)
          _ = ((2 : ℝ) ^ ((3 : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ ((4 : ℝ) / (2 : ℝ) ^ 32)) *
                (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) := by ring
          _ = _ := by rw [h43]
      have h4 : R ≤ (1 / (1 - η)) * ((2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 *
          (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h1m_pos, mul_comm]; exact h3
      exact h4.trans_eq (by ring)
    have hfac : (1 / (1 - η)) * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤ 10000000 / 9999999 := by
      have h12 : (1 / (1 - η)) * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) ≤ (1000000001 / 1000000000 : ℝ) * (100000001 / 100000000) :=
        mul_le_mul h1m_inv h7_le (by positivity) (by norm_num)
      have h123 : (1 / (1 - η)) * (2 : ℝ) ^ ((7 : ℝ) / (2 : ℝ) ^ 32) * (1 + (1 : ℝ) / (B63 : ℝ)) ^ 90 ≤
          ((1000000001 / 1000000000 : ℝ) * (100000001 / 100000000)) * (1000000001 / 1000000000) :=
        mul_le_mul h12 hc90 (by positivity) (by norm_num)
      exact h123.trans (by norm_num)
    have hdiv_ge : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) - 1 <
        ((((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E) / (GAMMA_DEN * GAMMA_DEN * 2 ^ 63) : Nat) : ℝ) := by
      set numN := (GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E
      set denN := GAMMA_DEN * GAMMA_DEN * B63
      have hden_pos : 0 < denN := by unfold denN GAMMA_DEN B63; positivity
      have hlt_n : numN < (numN / denN + 1) * denN := by
        have hdm := Nat.div_add_mod numN denN; have hml := Nat.mod_lt numN hden_pos
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
      have hR : (numN : ℝ) < (((numN / denN : Nat) : ℝ) + 1) * (denN : ℝ) := by
        have h := Nat.cast_lt (α := ℝ).mpr hlt_n; push_cast at h; exact h
      have hdenR_pos : (0 : ℝ) < (denN : ℝ) := by exact_mod_cast hden_pos
      have hgd_pos : (0 : ℝ) < (GAMMA_DEN : ℝ) := by unfold GAMMA_DEN; positivity
      have heq : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) =
          (numN : ℝ) / (denN : ℝ) := by
        dsimp only [numN, denN]; push_cast; field_simp [hgd_pos.ne', h2_63_pos.ne']
      rw [heq, ← B63_eq, sub_lt_iff_lt_add, div_lt_iff₀ hdenR_pos]; exact hR
    have h999 : (9999999 / 10000000 : ℝ) * R ≤ ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E := by
      have h1 := mul_le_mul_of_nonneg_left hR_step (by norm_num : (0 : ℝ) ≤ 9999999 / 10000000)
      have h2 := mul_le_mul_of_nonneg_right hfac (by positivity : (0 : ℝ) ≤ ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E)
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 9999999 / 10000000)
      have h4 : (9999999 / 10000000 : ℝ) * ((10000000 / 9999999 : ℝ) * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E)) =
          ((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E := by ring
      exact h1.trans (h3.trans_eq h4)
    have hmul_g := mul_le_mul_of_nonneg_left h999 (sq_nonneg ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)))
    have hmul_g' : (9999999 / 10000000 : ℝ) * ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * R ≤
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * (((exp2Frac32 F : ℝ) / (B63 : ℝ)) * (2 : ℝ) ^ E) := by
      calc (9999999 / 10000000 : ℝ) * ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * R
          = ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * ((9999999 / 10000000 : ℝ) * R) := by ring
        _ ≤ _ := hmul_g
    exact lt_of_le_of_lt (sub_le_sub_right hmul_g' 1) hdiv_ge


end Submission.Step0
