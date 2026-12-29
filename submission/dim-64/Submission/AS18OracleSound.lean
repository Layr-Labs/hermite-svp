import Submission.AS18OracleGeom

/-!
# End-to-End Soundness of the RV64IM AS18 Exact-SVP Oracle (`AS18OracleSound`)

Proves **`rv64AS18Oracle_sound`**: under `FPCholeskyInv B MU D k FP_P (339/250)` (`k ≤ 64`),
`2 ≤ m ≤ 44`, `pos + m ≤ k`, and `∀ j < k, (D j : ℝ) ≤ 2^550`, with probability
`≥ ENNReal.ofReal (1 - 1 / 50000)`, `rv64AS18Oracle D MU pos m hm` returns `(m', found, c)`
achieving the Blichfeldt bound `(10001 / 10000) * (blichNum44 m / 10000) * gm`, with
`|c u| ≤ 2^36` and `∑ |c u| ≤ 2^38` whenever `found = true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace HermiteSVP.AS18

open scoped BigOperators ENNReal
open HermiteSVP.FP HermiteSVP.FPBkz HermiteSVP.Gen

-- =====================================================================
-- 0. Small Standalone Numeric & Algebraic Helpers (Fast, Zero `2^N` Blowup)
-- =====================================================================

private theorem two_pow_pos_s (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n :=
  pow_pos (by norm_num) n

private theorem one_div_two_pow_le_s {a b : Nat} (h : a ≤ b) :
    1 / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ a :=
  one_div_le_one_div_of_le (two_pow_pos_s a) (pow_le_pow_right₀ (by norm_num) h)

private theorem two_pow_ge_const {n : Nat} {c : ℝ} {m : Nat} (hm : m ≤ n) (hc : c ≤ (2 : ℝ) ^ m) :
    c ≤ (2 : ℝ) ^ n :=
  hc.trans (pow_le_pow_right₀ (by norm_num) hm)

private theorem exp_neg_sub_one_abs_le {x : ℝ} (hx : |x| ≤ 1 / 100) :
    |Real.exp x - 1| ≤ (102 / 100 : ℝ) * |x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    have hge : 1 ≤ Real.exp x := Real.one_le_exp hx0
    rw [abs_of_nonneg (by linarith)]
    have h1mx : 0 < 1 - x := by linarith
    have hexp_inv : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hle : Real.exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ h1mx]
      have hmul := mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hrat : 1 / (1 - x) - 1 ≤ (102 / 100 : ℝ) * x := by
      have heq : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
      rw [heq, div_le_iff₀ h1mx]
      nlinarith
    linarith
  · rw [abs_of_neg hx0] at hx ⊢
    have hle : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0.le
    rw [abs_of_nonpos (by linarith)]
    linarith [Real.add_one_le_exp x]

private theorem exp_neg_155_mul_600_le {P150 : Nat} (h150 : P150 = 150) :
    Real.exp (-155) * 600 ≤ 1 / (2 : ℝ) ^ P150 := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul20 : (27 / 20 : ℝ) * 2 = 27 / 10 := by norm_num
  have h10 : (20 : ℝ) ≤ (27 / 20 : ℝ) ^ 10 := by norm_num
  have h150' : (20 : ℝ) ^ 15 ≤ (27 / 20 : ℝ) ^ P150 := by
    rw [h150, show (150 : Nat) = 10 * 15 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h10 15
  have h600 : (600 : ℝ) ≤ (20 : ℝ) ^ 15 := by norm_num
  have h5 : (1 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
  have hpow : (600 : ℝ) * (2 : ℝ) ^ P150 ≤ (27 / 10 : ℝ) ^ 155 := by
    have hsplit : (27 / 10 : ℝ) ^ 155 = ((27 / 20 : ℝ) ^ P150 * (27 / 10 : ℝ) ^ 5) * (2 : ℝ) ^ P150 := by
      rw [show (155 : Nat) = P150 + 5 by omega, pow_add]
      have : (27 / 10 : ℝ) ^ P150 = (27 / 20 : ℝ) ^ P150 * (2 : ℝ) ^ P150 := by rw [← mul_pow, hmul20]
      rw [this]; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (two_pow_pos_s P150).le
    exact (le_mul_of_one_le_right (by norm_num) h5).trans
      (mul_le_mul_of_nonneg_right (h600.trans h150') (by positivity))
  have hexp_ge : (600 : ℝ) * (2 : ℝ) ^ P150 ≤ Real.exp 155 := by
    have h1 : (27 / 10 : ℝ) ^ 155 ≤ (Real.exp 1) ^ 155 := pow_le_pow_left₀ (by norm_num) he1 155
    rw [← Real.exp_nat_mul] at h1
    simpa using hpow.trans h1
  rw [le_div_iff₀ (two_pow_pos_s P150)]
  have hmul : Real.exp (-155) * Real.exp 155 = 1 := by rw [← Real.exp_add]; simp
  have hle := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-155)).le
  linarith [show Real.exp (-155) * (600 * (2 : ℝ) ^ P150) = Real.exp (-155) * 600 * (2 : ℝ) ^ P150 by ring]

private theorem exp_121_le_pow {P176 : Nat} (h176 : P176 = 176) :
    Real.exp 121 ≤ (2 : ℝ) ^ P176 := by
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h9 : (272 / 100 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 13 := by norm_num
  have h4 : (272 / 100 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 7 := by norm_num
  have h121 : (272 / 100 : ℝ) ^ 121 ≤ (2 : ℝ) ^ P176 := by
    have hsplit : (272 / 100 : ℝ) ^ 121 = ((272 / 100 : ℝ) ^ 9) ^ 13 * (272 / 100 : ℝ) ^ 4 := by
      rw [← pow_mul, ← pow_add]
    have h2split : (2 : ℝ) ^ P176 = ((2 : ℝ) ^ 13) ^ 13 * (2 : ℝ) ^ 7 := by
      rw [← pow_mul, ← pow_add, show 13 * 13 + 7 = P176 by omega]
    rw [hsplit, h2split]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h9 13) h4 (by positivity) (by positivity)
  have h1 : Real.exp 121 = (Real.exp 1) ^ 121 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le he 121).trans h121

private theorem exp_neg_104_mul_30000_le {P117 : Nat} (h117 : P117 = 117) :
    Real.exp (-104) * 30000 ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ P117 := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h13 : (2 : ℝ) ^ 18 ≤ (27 / 10 : ℝ) ^ 13 := by norm_num
  have h104 : (2 : ℝ) ^ 27 * (2 : ℝ) ^ P117 ≤ (27 / 10 : ℝ) ^ 104 := by
    have hsplit : (2 : ℝ) ^ 27 * (2 : ℝ) ^ P117 = ((2 : ℝ) ^ 18) ^ 8 := by
      rw [← pow_add, ← pow_mul, show 27 + P117 = 18 * 8 by omega]
    rw [hsplit, show (104 : Nat) = 13 * 8 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h13 8
  have h27 : (120000 : ℝ) ≤ (2 : ℝ) ^ 27 := by norm_num
  have hpow : (120000 : ℝ) * (2 : ℝ) ^ P117 ≤ (27 / 10 : ℝ) ^ 104 :=
    (mul_le_mul_of_nonneg_right h27 (two_pow_pos_s P117).le).trans h104
  have hexp_ge : (120000 : ℝ) * (2 : ℝ) ^ P117 ≤ Real.exp 104 := by
    have h1 : (27 / 10 : ℝ) ^ 104 ≤ (Real.exp 1) ^ 104 := pow_le_pow_left₀ (by norm_num) he1 104
    rw [← Real.exp_nat_mul] at h1; simpa using hpow.trans h1
  rw [le_div_iff₀ (two_pow_pos_s P117)]
  have hm : Real.exp (-104) * Real.exp 104 = 1 := by rw [← Real.exp_add]; simp
  have hle := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-104)).le
  linarith [show Real.exp (-104) * (120000 * (2 : ℝ) ^ P117) = 4 * (Real.exp (-104) * 30000 * (2 : ℝ) ^ P117) by ring]

private theorem exp_neg_145_le_pow {P190 : Nat} (h190 : P190 = 190) :
    Real.exp (-145) ≤ 1 / (4 * (2 : ℝ) ^ P190) := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (2 : ℝ) ^ 7 ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
  have h145 : (2 : ℝ) ^ 13 * (2 : ℝ) ^ P190 ≤ (27 / 10 : ℝ) ^ 145 := by
    have hsplit : (2 : ℝ) ^ 13 * (2 : ℝ) ^ P190 = ((2 : ℝ) ^ 7) ^ 29 := by
      rw [← pow_add, ← pow_mul, show 13 + P190 = 7 * 29 by omega]
    rw [hsplit, show (145 : Nat) = 5 * 29 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h5 29
  have h4 : (4 : ℝ) * (2 : ℝ) ^ P190 ≤ (27 / 10 : ℝ) ^ 145 :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 13) (two_pow_pos_s P190).le).trans h145
  have hexp_ge : (4 : ℝ) * (2 : ℝ) ^ P190 ≤ Real.exp 145 := by
    have h1 : (27 / 10 : ℝ) ^ 145 ≤ (Real.exp 1) ^ 145 := pow_le_pow_left₀ (by norm_num) he1 145
    rw [← Real.exp_nat_mul] at h1; simpa using h4.trans h1
  rw [le_div_iff₀ (mul_pos (by norm_num) (two_pow_pos_s P190))]
  have hm : Real.exp (-145) * Real.exp 145 = 1 := by rw [← Real.exp_add]; simp
  have hle := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-145)).le
  linarith

private theorem exp_neg_208_ge : 1 / (2 : ℝ) ^ 31 ≤ Real.exp (-(208 / 10 : ℝ)) := by
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (208 / 10 : ℝ) ≤ (2 : ℝ) ^ 31 := by
    have h21 : Real.exp (208 / 10 : ℝ) ≤ Real.exp 21 := Real.exp_le_exp.mpr (by norm_num)
    have h21' : Real.exp 21 = (Real.exp 1) ^ 21 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (272 / 100 : ℝ) ^ 21 ≤ (2 : ℝ) ^ 31 := by norm_num
    exact h21.trans (h21'.symm ▸ (pow_le_pow_left₀ (Real.exp_pos 1).le he 21).trans hnum)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 31)]
  have hm : Real.exp (-(208 / 10 : ℝ)) * Real.exp (208 / 10 : ℝ) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-(208 / 10 : ℝ))]

private theorem exp_neg_16_le : Real.exp (-16) ≤ 1 / 50000 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h16 : (50000 : ℝ) ≤ Real.exp 16 := by
    have h1 : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he2 16
    rw [← Real.exp_nat_mul] at h1
    have h65 : (50000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
    simpa using h65.trans h1
  rw [le_div_iff₀ (by norm_num)]
  have hm : Real.exp (-16) * Real.exp 16 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-16)]

private theorem banaszczyk_half_le :
    (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2) ≤ 39 / 40 := by
  have hsq_le : ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2)) ^ 2 ≤
      (39 / 40 : ℝ) ^ 2 := by
    have hlhs : ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2)) ^ 2 =
        (Real.pi * Real.exp 1 / 2) * Real.exp (-Real.pi / 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
      have h1 : -Real.pi * (1 / 2 : ℝ) ^ 2 + -Real.pi * (1 / 2 : ℝ) ^ 2 = -Real.pi / 2 := by ring
      rw [h1]; ring
    rw [hlhs]
    have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp_ge : (47 / 10 : ℝ) ≤ Real.exp (Real.pi / 2) := by
      have h1 : Real.exp (157 / 100 : ℝ) ≤ Real.exp (Real.pi / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 157 / 100) 5
      have h3 : (47 / 10 : ℝ) ≤ ∑ i ∈ Finset.range 5, (157 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
        rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
          Nat.factorial]
        norm_num
      exact h3.trans (h2.trans h1)
    have hprod : Real.exp (-Real.pi / 2) * Real.exp (Real.pi / 2) = 1 := by
      rw [← Real.exp_add, show -Real.pi / 2 + Real.pi / 2 = 0 by ring, Real.exp_zero]
    have hinv : Real.exp (-Real.pi / 2) ≤ 10 / 47 := by nlinarith [Real.exp_pos (-Real.pi / 2)]
    have hnum : Real.pi * Real.exp 1 / 2 ≤ 4284 / 1000 := by
      have := mul_le_mul hpi_hi.le he_hi.le (Real.exp_pos 1).le (by norm_num); linarith
    have hmul := mul_le_mul hnum hinv (Real.exp_pos _).le (by norm_num)
    linarith [show (4284 / 1000 : ℝ) * (10 / 47) ≤ (39 / 40 : ℝ) ^ 2 by norm_num]
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2) := by
    positivity
  nlinarith [hsq_le, hnn]

private theorem fp_D_pos_R {P192 P384 : Nat} (h192 : P192 = 192) (h384 : P384 = FP_P)
    {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) {j : Nat} (hj : j < k) :
    (1 - 1 / (2 : ℝ) ^ P192) * (gsSqQ B j hj : ℝ) ≤ (D j : ℝ) / (2 : ℝ) ^ P384 ∧
    (D j : ℝ) / (2 : ℝ) ^ P384 ≤ (1 + 1 / (2 : ℝ) ^ P192) * (gsSqQ B j hj : ℝ) ∧
    0 < D j := by
  obtain ⟨hlo, hhi, hpos⟩ := fp_D_pos_576 hk inv hj
  refine ⟨?_, ?_, hpos⟩
  · rw [h192, h384]; have hR := Rat.cast_le (K := ℝ).mpr hlo; push_cast at hR; exact hR
  · rw [h192, h384]; have hR := Rat.cast_le (K := ℝ).mpr hhi; push_cast at hR; exact hR

private theorem fp_mu_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    ∀ a b, a < k → b < a → |MU a b| ≤ (502 : Int) * (2 : Int) ^ FP_P / 1000 := by
  intro a b ha hb
  have hmu := inv.hmu a b ha hb
  have herr := inv.hMU_err a b ha hb
  have hP_posQ : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have h1 : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 5015 / 10000 := by
    have htri := abs_sub_abs_le_abs_sub ((MU a b : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B a b ha (by omega))
    have h4 : (4 : ℚ) * ((8 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 2000 := by
      have hk63 : (8 : ℚ) ^ b ≤ (8 : ℚ) ^ 63 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow : (4 : ℚ) * (8 : ℚ) ^ 63 * 2000 ≤ (2 : ℚ) ^ FP_P := by
        have h1 : (4 : ℚ) * (8 : ℚ) ^ 63 * 2000 = 8000 * (2 : ℚ) ^ 189 := by
          rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]; ring
        have h2 : (8000 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h3 : (2 : ℚ) ^ 202 ≤ (2 : ℚ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide)
        rw [h1]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by rw [← pow_add]; exact h3)
      rw [mul_div_assoc', div_le_div_iff₀ hP_posQ (by norm_num : (0 : ℚ) < 2000)]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk63 (by norm_num : (0 : ℚ) ≤ 4)) (by norm_num : (0 : ℚ) ≤ 2000)
      linarith only [hmul, hpow]
    linarith only [htri, hmu, herr, h4]
  rw [abs_div, abs_of_pos hP_posQ, div_le_iff₀ hP_posQ] at h1
  have h3 : (|MU a b| : Int) * 1000 ≤ (502 : Int) * (2 : Int) ^ FP_P - 1000 := by
    have hP10 : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide)
    have hq : ((|MU a b| * 1000 : Int) : ℚ) ≤ (((502 : Int) * (2 : Int) ^ FP_P - 1000 : Int) : ℚ) := by
      push_cast; linarith [show (2 : ℚ) ^ 12 = 4096 by norm_num]
    exact (Int.cast_le (R := ℚ)).mp hq
  exact (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 1000)).mpr (by omega)

/-- Product of conditional 1D densities sums to 1 (extracted standalone for fast elaboration). -/
private theorem klein_prod_tsum_one (m' : Nat) (q1d : Nat → (Fin m' → Int) → Int → ℝ)
    (hq_pos : ∀ u cur z, 0 < q1d u cur z)
    (hq_sum : ∀ u cur, Summable (fun z : ℤ => q1d u cur z))
    (hq_one : ∀ u cur, ∑' z : ℤ, q1d u cur z = 1)
    (hq_indep : ∀ u (cur1 cur2 : Fin m' → Int) z,
      (∀ w : Fin m', u < w.val → cur1 w = cur2 w) → q1d u cur1 z = q1d u cur2 z) :
    ∑' x : Fin m' → Int, (∏ u : Fin m', q1d u.val x (x u)) = 1 := by
  classical
  have hind : ∀ (rem : Nat) (hrem : rem ≤ m') (cur : Fin m' → Int),
      ∑' x : { x : Fin m' → Int // ∀ w : Fin m', rem ≤ w.val → x w = cur w },
        (∏ u : Fin m', if u.val < rem then q1d u.val x.1 (x.1 u) else 1) = 1 := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur
      let x0 : { x : Fin m' → Int // ∀ w : Fin m', 0 ≤ w.val → x w = cur w } := ⟨cur, fun _ _ => rfl⟩
      have huniq : ∀ x : { x : Fin m' → Int // ∀ w : Fin m', 0 ≤ w.val → x w = cur w }, x = x0 := fun x =>
        Subtype.ext (funext fun w => x.2 w (Nat.zero_le _))
      rw [tsum_eq_single x0 (fun x hx => absurd (huniq x) hx)]
      simp
    | succ rem ih =>
      intro hrem cur
      let remFin : Fin m' := ⟨rem, by omega⟩
      let e : (Σ z : ℤ, { x : Fin m' → Int // ∀ w : Fin m', rem ≤ w.val → x w = (if w.val = rem then z else cur w) }) ≃
          { x : Fin m' → Int // ∀ w : Fin m', rem + 1 ≤ w.val → x w = cur w } :=
        { toFun := fun p => ⟨p.2.1, fun w hw => by
            have h1 := p.2.2 w (by omega)
            rwa [if_neg (by omega)] at h1⟩
          invFun := fun x => ⟨x.1 remFin, ⟨x.1, fun w hw => by
            by_cases hweq : w.val = rem
            · rw [if_pos hweq]; exact congrArg x.1 (Fin.ext hweq)
            · rw [if_neg hweq]; exact x.2 w (by omega)⟩⟩
          left_inv := fun ⟨z, ⟨x, hx⟩⟩ => by
            have hz : x remFin = z := by have := hx remFin le_rfl; simpa [remFin] using this
            cases hz; rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hprod_sp : ∀ (z : ℤ) (x : { x : Fin m' → Int // ∀ w : Fin m', rem ≤ w.val → x w = (if w.val = rem then z else cur w) }),
          (∏ u : Fin m', if u.val < rem + 1 then q1d u.val x.1 (x.1 u) else 1) =
          q1d rem cur z * ∏ u : Fin m', if u.val < rem then q1d u.val x.1 (x.1 u) else 1 := fun z x => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
        have hxrem : x.1 remFin = z := by have := x.2 remFin le_rfl; simpa [remFin] using this
        have hself : (if remFin.val < rem + 1 then q1d remFin.val x.1 (x.1 remFin) else 1) = q1d rem cur z := by
          simp only [remFin, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hxrem]
          exact hq_indep rem x.1 cur z (fun w hw => by have := x.2 w (by omega); rwa [if_neg (by omega)] at this)
        rw [hself]; congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
        have hself2 : (if remFin.val < rem then q1d remFin.val x.1 (x.1 remFin) else (1 : ℝ)) = 1 := by simp [remFin]
        rw [hself2, one_mul]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hne : u.val ≠ rem := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        by_cases hlt : u.val < rem <;> [rw [if_pos (by omega), if_pos hlt]; rw [if_neg (by omega), if_neg hlt]]
      let Fib : ℤ → Type := fun z => { x : Fin m' → Int // ∀ w : Fin m', rem ≤ w.val → x w = (if w.val = rem then z else cur w) }
      let F : (Σ z : ℤ, Fib z) → ℝ := fun p => q1d rem cur p.1 * ∏ u : Fin m', if u.val < rem then q1d u.val p.2.1 (p.2.1 u) else 1
      have hfib_sum : ∀ z : ℤ, Summable (fun x : Fib z => F ⟨z, x⟩) := fun z => by
        have h1 : Summable (fun x : Fib z => ∏ u : Fin m', if u.val < rem then q1d u.val x.1 (x.1 u) else 1) := by
          by_contra hns
          have := tsum_eq_zero_of_not_summable hns
          linarith [ih (by omega) (fun w => if w.val = rem then z else cur w)]
        exact h1.mul_left (q1d rem cur z)
      have houter : Summable (fun z : ℤ => ∑' x : Fib z, F ⟨z, x⟩) := by
        refine (hq_sum rem cur).congr fun z => ?_
        change q1d rem cur z = ∑' x : Fib z, q1d rem cur z * ∏ u : Fin m', if u.val < rem then q1d u.val x.1 (x.1 u) else 1
        rw [tsum_mul_left, ih (by omega) (fun w => if w.val = rem then z else cur w), mul_one]
      have hsig : Summable F := (summable_sigma_of_nonneg (f := F) (fun p =>
        mul_nonneg (hq_pos rem cur p.1).le (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num]))).mpr ⟨hfib_sum, houter⟩
      rw [← e.tsum_eq]
      have hstep1 : (∑' p : Σ z : ℤ, Fib z,
              ∏ u : Fin m', if u.val < rem + 1 then q1d u.val (e p).1 ((e p).1 u) else (1 : ℝ)) =
          ∑' p : Σ z : ℤ, Fib z, F p :=
        tsum_congr fun p => hprod_sp p.1 p.2
      have hstep2 : (∑' p : Σ z : ℤ, Fib z, F p) = ∑' z : ℤ, ∑' x : Fib z, F ⟨z, x⟩ :=
        Summable.tsum_sigma' hfib_sum hsig
      have hstep3 : (∑' z : ℤ, ∑' x : Fib z, F ⟨z, x⟩) = ∑' z : ℤ, q1d rem cur z := tsum_congr fun z => by
        change (∑' x : Fib z, q1d rem cur z * ∏ u : Fin m', if u.val < rem then q1d u.val x.1 (x.1 u) else (1 : ℝ)) = q1d rem cur z
        rw [tsum_mul_left, ih (by omega) (fun w => if w.val = rem then z else cur w), mul_one]
      exact hstep1.trans (hstep2.trans (hstep3.trans (hq_one rem cur)))
  let eAll : { x : Fin m' → Int // ∀ w : Fin m', m' ≤ w.val → x w = 0 } ≃ (Fin m' → Int) :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, fun w hw => absurd hw (not_le_of_gt w.isLt)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← eAll.tsum_eq]
  refine (tsum_congr fun x => ?_).trans (hind m' le_rfl (fun _ => 0))
  exact Finset.prod_congr rfl fun u _ => (if_pos u.isLt).symm

-- =====================================================================
-- 1. Bounded-Coordinate Rényi-2 Chain Rule for `rv64KleinLoop`
-- =====================================================================

/-- Support of `rv64Sample1D`: any `z` with `|z - c0| > half` has zero probability
(when `2 ^ B = 2 * half`), without needing any positivity hypothesis on `thresh`. -/
theorem rv64Sample1D_compPmf_zero_of_outside {B R : Nat} {c0 half : ℤ} {thresh : Nat → Nat}
    (hhalf : ((2 ^ B : Nat) : ℤ) = 2 * half) (hh0 : 0 ≤ half)
    {z : ℤ} (hz : half < |z - c0|) :
    compPmf (rv64Sample1D B R c0 half thresh) z = 0 := by
  have htrial : ∀ k : Nat, 2 ^ B ≤ k → Pr{let y ← rv64Trial1D B thresh}[y = some k] = 0 := by
    intro k hk
    unfold rv64Trial1D
    simp only [OracleComp.prEvent_bind_eq_tsum]
    refine ENNReal.tsum_eq_zero.mpr fun u1 => ?_
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun u2_2 => ?_)
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun u2_1 => ?_)
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun u2_0 => ?_)
    refine mul_eq_zero_of_right _ ?_
    split_ifs
    · rw [prEvent_pure, if_neg]
      have hlt : u1.toNat % 2 ^ B < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
      intro heq; cases heq; omega
    · rw [prEvent_pure, if_neg (by simp)]
  have hloop : ∀ (n : Nat) (acc : Option Nat), (∀ k, acc = some k → k < 2 ^ B) →
      ∀ k, 2 ^ B ≤ k → Pr{let y ← rv64Loop1D B thresh n acc}[y = some k] = 0 := by
    intro n
    induction n with
    | zero =>
      intro acc hacc k hk
      unfold rv64Loop1D; rw [prEvent_pure, if_neg]
      intro h; have := hacc k h; omega
    | succ n ih =>
      intro acc hacc k hk
      unfold rv64Loop1D; rw [OracleComp.prEvent_bind_eq_tsum]
      refine ENNReal.tsum_eq_zero.mpr fun res => ?_
      cases acc with
      | some a =>
        exact mul_eq_zero_of_right _ (ih (some a) hacc k hk)
      | none =>
        cases res with
        | none => exact mul_eq_zero_of_right _ (ih none (fun _ h => by cases h) k hk)
        | some r =>
          by_cases hr : r < 2 ^ B
          · exact mul_eq_zero_of_right _ (ih (some r) (fun _ h => by cases h; exact hr) k hk)
          · exact mul_eq_zero_of_left (htrial r (by omega)) _
  have hpr0 : Pr{let y ← rv64Sample1D B R c0 half thresh}[y = z] = 0 := by
    unfold rv64Sample1D; rw [OracleComp.prEvent_bind_eq_tsum]
    refine ENNReal.tsum_eq_zero.mpr fun res => ?_
    cases res with
    | none =>
      refine mul_eq_zero_of_right _ ?_
      rw [prEvent_pure, if_neg]
      intro h; subst h; simp at hz; omega
    | some k =>
      by_cases hk : k < 2 ^ B
      · refine mul_eq_zero_of_right _ ?_
        rw [prEvent_pure, if_neg]
        intro h
        have hdiff : z - c0 = (k : ℤ) - half := by omega
        rw [hdiff] at hz
        rcases le_or_gt 0 ((k : ℤ) - half) with hp | hn
        · rw [abs_of_nonneg hp] at hz; omega
        · rw [abs_of_neg hn] at hz; omega
      · exact mul_eq_zero_of_left (hloop R none (fun _ h => by cases h) k (by omega)) _
  unfold compPmf; rw [hpr0, ENNReal.toReal_zero]

/-- Backward-inductive coordinate bound maintained by `rv64KleinLoop`. -/
def kleinCurBound (m' rem : Nat) (cur : Fin m' → Int) : Prop :=
  ∀ w : Fin m', rem ≤ w.val → |cur w| ≤ (2 : Int) ^ (17 + (m' - 1 - w.val))

theorem kleinCurBound_init (m' : Nat) : kleinCurBound m' m' (fun _ => 0) := by
  intro w hw; have := w.isLt; omega

theorem kleinCurBound_le_60 {m' rem : Nat} (hm'44 : m' ≤ 44) {cur : Fin m' → Int}
    (hb : kleinCurBound m' rem cur) :
    ∀ w : Fin m', rem ≤ w.val → |cur w| ≤ (2 : Int) ^ 60 := fun w hw =>
  (hb w hw).trans (pow_le_pow_right₀ (by decide) (by omega))

private theorem kleinCurBound_step_gen {P384 : Nat} (h384 : P384 = FP_P)
    {k pos m' rem : Nat} {MU : Nat → Nat → Int}
    (hstop' : pos + m' ≤ k) (hrem : rem < m')
    (hMU_le : ∀ a b, a < k → b < a → |MU a b| ≤ (502 : Int) * (2 : Int) ^ P384 / 1000)
    {cur : Fin m' → Int} (hb : kleinCurBound m' (rem + 1) cur)
    {z : ℤ} (hz : |z - kleinC0 (kleinCenterInt MU pos m' rem cur)| ≤ (2 : Int) ^ 16) :
    kleinCurBound m' rem (fun w => if w.val = rem then z else cur w) := by
  intro w hw
  by_cases hweq : w.val = rem
  · simp only [hweq, ↓reduceIte]
    set r := m' - 1 - rem
    have hsum_cur : (∑ j : Fin m', if rem < j.val then |cur j| else 0) ≤
        (2 : Int) ^ (17 + r) - (2 : Int) ^ 17 := by
      have hsub : ∀ s : Nat, s ≤ r →
          (∑ j : Fin m', if m' - s ≤ j.val then |cur j| else 0) ≤
            (2 : Int) ^ (17 + s) - (2 : Int) ^ 17 := by
        intro s
        induction s with
        | zero =>
          intro _
          have h0 : ∀ j : Fin m', ¬ (m' ≤ j.val) := fun j => by have := j.isLt; omega
          simp [h0]
        | succ s ih =>
          intro hs
          let u0 : Fin m' := ⟨m' - (s + 1), by omega⟩
          have hsplit : (∑ j : Fin m', if m' - (s + 1) ≤ j.val then |cur j| else 0) =
              |cur u0| + ∑ j : Fin m', if m' - s ≤ j.val then |cur j| else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hself : (if m' - (s + 1) ≤ u0.val then |cur u0| else 0) = |cur u0| := by simp [u0]
            rw [hself]; congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hz0 : (if m' - s ≤ u0.val then |cur u0| else 0) = 0 := by rw [if_neg]; simp [u0]; omega
            rw [hz0, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j.val ≠ m' - (s + 1) := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : m' - (s + 1) ≤ j.val ↔ m' - s ≤ j.val := by omega
            simp [hiff]
          rw [hsplit]
          have hu0 : |cur u0| ≤ (2 : Int) ^ (17 + s) := by
            have := hb u0 (by simp [u0]; omega)
            rwa [show m' - 1 - u0.val = s by simp [u0]; omega] at this
          have hih := ih (by omega)
          have hpow : (2 : Int) ^ (17 + (s + 1)) = (2 : Int) ^ (17 + s) + (2 : Int) ^ (17 + s) := by
            rw [show 17 + (s + 1) = (17 + s) + 1 by omega, pow_succ]; ring
          omega
      have h1 := hsub r le_rfl
      have h2 : (∑ j : Fin m', if rem < j.val then |cur j| else 0) =
          ∑ j : Fin m', if m' - r ≤ j.val then |cur j| else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : rem < j.val ↔ m' - r ≤ j.val := by omega
        simp [hiff]
      rwa [h2]
    have hP_pos : (0 : Int) < (2 : Int) ^ P384 := pow_pos (by decide) P384
    have hctr : |kleinCenterInt MU pos m' rem cur| ≤
        ((502 : Int) * (2 : Int) ^ P384 / 1000) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) := by
      unfold kleinCenterInt; rw [abs_neg]
      calc |∑ w : Fin m', if rem < w.val then cur w * MU (pos + w.val) (pos + rem) else 0|
          ≤ ∑ w : Fin m', |if rem < w.val then cur w * MU (pos + w.val) (pos + rem) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w : Fin m', ((502 : Int) * (2 : Int) ^ P384 / 1000) * (if rem < w.val then |cur w| else 0) := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with hlt
            · rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hMU_le (pos + w.val) (pos + rem) (by have := w.isLt; omega) (by omega)) (abs_nonneg _)
            · simp
        _ = ((502 : Int) * (2 : Int) ^ P384 / 1000) * ∑ w : Fin m', if rem < w.val then |cur w| else 0 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((502 : Int) * (2 : Int) ^ P384 / 1000) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) :=
            mul_le_mul_of_nonneg_left hsum_cur (Int.ediv_nonneg (by positivity) (by decide))
    have hc0 : |kleinC0 (kleinCenterInt MU pos m' rem cur)| ≤
        (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) / 1000 + 1 := by
      unfold kleinC0; rw [← h384]
      set ctr := kleinCenterInt MU pos m' rem cur
      set M : Int := (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) / 1000
      have hmul_le : ((502 : Int) * (2 : Int) ^ P384 / 1000) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) ≤
          (M + 1) * (2 : Int) ^ P384 := by
        have hdiff_nn : 0 ≤ (2 : Int) ^ (17 + r) - (2 : Int) ^ 17 := by
          have : (2 : Int) ^ 17 ≤ (2 : Int) ^ (17 + r) := pow_le_pow_right₀ (by decide) (by omega)
          linarith
        have h1 : (502 : Int) * (2 : Int) ^ P384 / 1000 * 1000 ≤ (502 : Int) * (2 : Int) ^ P384 :=
          Int.ediv_mul_le _ (by decide)
        have h2 : (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) < (M + 1) * 1000 := by
          dsimp only [M]
          have hdm := Int.mul_ediv_add_emod ((502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17)) 1000
          have hmod := Int.emod_lt_of_pos ((502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17)) (by decide : (0 : Int) < 1000)
          linarith
        have h3 := mul_le_mul_of_nonneg_right h1 hdiff_nn
        have h4 := mul_le_mul_of_nonneg_right h2.le hP_pos.le
        have heq1 : ((502 : Int) * (2 : Int) ^ P384) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) =
            (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) * (2 : Int) ^ P384 := by ring
        linarith
      have hctr_le : |ctr| ≤ (M + 1) * (2 : Int) ^ P384 := hctr.trans hmul_le
      have hhi : ctr / (2 : Int) ^ P384 ≤ M + 1 :=
        Int.ediv_le_of_le_mul hP_pos (by linarith [(abs_le.mp hctr_le).2])
      have hlo : -(M + 1) ≤ ctr / (2 : Int) ^ P384 :=
        (Int.le_ediv_iff_mul_le hP_pos).mpr (by linarith [(abs_le.mp hctr_le).1])
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hz_abs : |z| ≤ |kleinC0 (kleinCenterInt MU pos m' rem cur)| + (2 : Int) ^ 16 := by
      have := abs_sub_abs_le_abs_sub z (kleinC0 (kleinCenterInt MU pos m' rem cur)); linarith
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hctr0 : kleinCenterInt MU pos m' rem cur = 0 := by
        unfold kleinCenterInt
        have hsum0 : (∑ j : Fin m', if rem < j.val then cur j * MU (pos + j.val) (pos + rem) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by have := j.isLt; rw [if_neg (by omega)]
        rw [hsum0, neg_zero]
      have hc0_0 : kleinC0 (kleinCenterInt MU pos m' rem cur) = 0 := by rw [hctr0]; unfold kleinC0; simp
      rw [hc0_0, abs_zero, zero_add] at hz_abs
      exact hz_abs.trans (pow_le_pow_right₀ (by decide) (by omega))
    · have hpow18 : (2 : Int) ^ 18 ≤ (2 : Int) ^ (17 + r) := pow_le_pow_right₀ (by decide) (by omega)
      have hdiv_le : (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) / 1000 * 1000 ≤
          (502 : Int) * ((2 : Int) ^ (17 + r) - (2 : Int) ^ 17) := Int.ediv_mul_le _ (by decide)
      have h2_16 : (2 : Int) ^ 16 = 65536 := by decide
      have h2_17 : (2 : Int) ^ 17 = 131072 := by decide
      have h2_18 : (2 : Int) ^ 18 = 262144 := by decide
      omega
  · simp only [hweq, ↓reduceIte]; exact hb w (by omega)

theorem renyi2_kleinLoop_le_bounded (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m : Nat)
    {k : Nat} (hstop' : pos + m ≤ k)
    (hMU_le : ∀ a b, a < k → b < a → |MU a b| ≤ (502 : Int) * (2 : Int) ^ FP_P / 1000)
    (q1d : Nat → (Fin m → Int) → Int → ℝ)
    (hq_pos : ∀ u cur z, 0 < q1d u cur z)
    (hq_indep : ∀ u (cur1 cur2 : Fin m → Int) z,
      (∀ w : Fin m, u < w.val → cur1 w = cur2 w) → q1d u cur1 z = q1d u cur2 z)
    {r1 : ℝ} (hr1 : 0 ≤ r1)
    (h1d : ∀ (u : Nat) (_hu : u < m) (cur : Fin m → Int),
      kleinCurBound m (u + 1) cur →
      let ctr := kleinCenterInt MU pos m u cur
      let comp := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
        (2 ^ (AS18_KLEIN_B - 1))
        (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_over_s2 pos u))
      Summable (fun z : ℤ => compPmf comp z ^ 2 / q1d u cur z) ∧
      (∑' z : ℤ, compPmf comp z ^ 2 / q1d u cur z) ≤ r1) :
    ∀ (rem : Nat) (_hrem : rem ≤ m) (cur : Fin m → Int),
      kleinCurBound m rem cur →
      Summable (fun x : Fin m → Int =>
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) ∧
      (∑' x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) ≤ r1 ^ rem := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ cur _
    have hpmf : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m 0 cur) x = if cur = x then 1 else 0 := fun x => by
      unfold compPmf rv64KleinLoop; rw [prEvent_pure]; split_ifs <;> simp
    have hprod1 : ∀ x : Fin m → Int,
        (∏ u : Fin m, if u.val < 0 then q1d u.val x (x u) else (1 : ℝ)) = 1 := fun _ => by simp
    simp_rw [hpmf, hprod1, div_one]
    refine ⟨summable_of_ne_finset_zero (s := {cur}) fun x hx => by
      simp only [Finset.mem_singleton] at hx; simp [Ne.symm hx], ?_⟩
    rw [tsum_eq_single cur (fun x hx => by simp [Ne.symm hx])]; simp
  | succ rem ih =>
    intro hrem cur hcur_b
    let ctr := kleinCenterInt MU pos m rem cur
    let comp1 := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
      (2 ^ (AS18_KLEIN_B - 1))
      (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_over_s2 pos rem))
    have hpres : ∀ (j : Nat) (c0 : Fin m → Int) (x : Fin m → Int),
        (∃ w : Fin m, j ≤ w.val ∧ c0 w ≠ x w) →
        Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m j c0}[y = x] = 0 := by
      intro j
      induction j with
      | zero =>
        intro c0 x ⟨w, _, hne⟩
        unfold rv64KleinLoop; rw [prEvent_pure]
        have : c0 ≠ x := fun h => hne (congrFun h w)
        simp [this]
      | succ j ihj =>
        intro c0 x ⟨w, hw, hne⟩
        unfold rv64KleinLoop; rw [OracleComp.prEvent_bind_eq_tsum]
        have hzero : ∀ z : ℤ,
            Pr{let y ← rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 (kleinCenterInt MU pos m j c0)) (2 ^ (AS18_KLEIN_B - 1)) (s1dThresh AS18_KLEIN_B (kleinF (kleinCenterInt MU pos m j c0)) (kleinPiOverSig2 D pi_over_s2 pos j))}[y = z] *
            Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m j (fun w' => if w'.val = j then z else c0 w')}[y = x] = 0 := fun z => by
          rw [ihj _ x ⟨w, by omega, by simp [show w.val ≠ j by omega, hne]⟩, mul_zero]
        simp_rw [hzero, tsum_zero]
    let remFin : Fin m := ⟨rem, by omega⟩
    have hpmf_step : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x =
          compPmf comp1 (x remFin) *
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)) x := fun x => by
      unfold compPmf; conv_lhs => unfold rv64KleinLoop
      rw [OracleComp.prEvent_bind_eq_tsum]
      have hterm : ∀ z : ℤ,
          Pr{let y ← comp1}[y = z] *
            Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)}[y = x] =
          if z = x remFin then
            Pr{let y ← comp1}[y = x remFin] *
              Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)}[y = x]
          else 0 := fun z => by
        by_cases hz : z = x remFin
        · subst hz; rw [if_pos rfl]
        · rw [if_neg hz]
          rw [hpres rem (fun w => if w.val = rem then z else cur w) x ⟨remFin, le_rfl, by simp [remFin, hz]⟩, mul_zero]
      rw [tsum_congr hterm, tsum_ite_eq, ENNReal.toReal_mul]
    let eZ : (Σ z : ℤ, { x : Fin m → Int // x remFin = z }) ≃ (Fin m → Int) :=
      { toFun := fun p => p.2.1, invFun := fun x => ⟨x remFin, ⟨x, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by cases h; rfl, right_inv := fun _ => rfl }
    have hprod_split : ∀ x : Fin m → Int,
        (∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) =
          q1d rem x (x remFin) * ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1 := fun x => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
      have hself : (if remFin.val < rem + 1 then q1d remFin.val x (x remFin) else 1) = q1d rem x (x remFin) := by simp [remFin]
      rw [hself]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
      have hself2 : (if remFin.val < rem then q1d remFin.val x (x remFin) else (1 : ℝ)) = 1 := by simp [remFin]
      rw [hself2, one_mul]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : u.val ≠ rem := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      by_cases hlt : u.val < rem <;> [rw [if_pos (by omega), if_pos hlt]; rw [if_neg (by omega), if_neg hlt]]
    have hfac_pt : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
          (∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) =
        (compPmf comp1 (x remFin) ^ 2 / q1d rem cur (x remFin)) *
          (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)) x ^ 2 /
            ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) := fun x => by
      rw [hpmf_step, hprod_split]
      by_cases hagree : ∀ w : Fin m, rem < w.val → cur w = x w
      · rw [hq_indep rem x cur (x remFin) (fun w hw => (hagree w hw).symm)]; ring
      · push Not at hagree; obtain ⟨w, hw, hne⟩ := hagree
        have h0 : compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w' => if w'.val = rem then x remFin else cur w')) x = 0 := by
          unfold compPmf; rw [hpres rem _ x ⟨w, by omega, by simp [show w.val ≠ rem by omega, hne]⟩, ENNReal.toReal_zero]
        rw [h0]; ring
    have h1d_rem := h1d rem (by omega) cur hcur_b
    have hzero_out : ∀ z : ℤ, (2 : Int) ^ 16 < |z - kleinC0 ctr| → compPmf comp1 z = 0 := fun z hz =>
      rv64Sample1D_compPmf_zero_of_outside (by decide) (by decide) hz
    have hfib_sum : ∀ z : ℤ,
        Summable (fun xf : { x : Fin m → Int // x remFin = z } =>
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) := fun z => by
      by_cases hz : |z - kleinC0 ctr| ≤ (2 : Int) ^ 16
      · exact ((ih (by omega) _ (kleinCurBound_step_gen rfl hstop' (by omega) hMU_le hcur_b hz)).1.subtype _).mul_left _
      · push Not at hz
        simp only [hzero_out z hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
        exact summable_zero
    have hfib_le : ∀ z : ℤ,
        (∑' xf : { x : Fin m → Int // x remFin = z },
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) ≤
        (compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem := fun z => by
      by_cases hz : |z - kleinC0 ctr| ≤ (2 : Int) ^ 16
      · have hcb' := kleinCurBound_step_gen rfl hstop' (by omega) hMU_le hcur_b hz
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (hq_pos rem cur z).le)
        exact (Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun x _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num]))
          (fun _ => le_rfl) ((ih (by omega) _ hcb').1.subtype _) (ih (by omega) _ hcb').1).trans (ih (by omega) _ hcb').2
      · push Not at hz
        simp only [hzero_out z hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, tsum_zero, le_rfl]
    have hsum_outer : Summable (fun z : ℤ =>
        ∑' xf : { x : Fin m → Int // x remFin = z },
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) :=
      (h1d_rem.1.mul_right (r1 ^ rem)).of_nonneg_of_le
        (fun z => tsum_nonneg fun xf => mul_nonneg (div_nonneg (sq_nonneg _) (hq_pos _ _ _).le)
          (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num])))
        hfib_le
    have hsum_sig : Summable (fun p : Σ z : ℤ, { x : Fin m → Int // x remFin = z } =>
        (compPmf comp1 p.1 ^ 2 / q1d rem cur p.1) *
          (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then p.1 else cur w)) p.2.1 ^ 2 /
            ∏ u : Fin m, if u.val < rem then q1d u.val p.2.1 (p.2.1 u) else 1)) :=
      (summable_sigma_of_nonneg (fun p => mul_nonneg (div_nonneg (sq_nonneg _) (hq_pos _ _ _).le)
        (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num])))).mpr
        ⟨hfib_sum, hsum_outer⟩
    have hsum_all : Summable (fun x : Fin m → Int =>
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) :=
      (eZ.summable_iff).mp (hsum_sig.congr fun ⟨z, ⟨x, hx⟩⟩ => by
        dsimp only [Function.comp_apply, eZ, Equiv.coe_fn_mk]; rw [hfac_pt x, hx])
    refine ⟨hsum_all, ?_⟩
    calc (∑' x : Fin m → Int,
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
              ∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1)
        = ∑' p : Σ z : ℤ, { x : Fin m → Int // x remFin = z },
            (compPmf comp1 p.1 ^ 2 / q1d rem cur p.1) *
              (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then p.1 else cur w)) p.2.1 ^ 2 /
                ∏ u : Fin m, if u.val < rem then q1d u.val p.2.1 (p.2.1 u) else 1) := by
          rw [← eZ.tsum_eq]
          exact tsum_congr fun ⟨z, ⟨x, hx⟩⟩ => by dsimp only [eZ, Equiv.coe_fn_mk]; rw [hfac_pt x, hx]
      _ = ∑' z : ℤ, ∑' xf : { x : Fin m → Int // x remFin = z },
            (compPmf comp1 z ^ 2 / q1d rem cur z) *
              (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
                ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1) := hsum_sig.tsum_sigma' hfib_sum
      _ ≤ ∑' z : ℤ, (compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem :=
          Summable.tsum_le_tsum hfib_le hsum_outer (h1d_rem.1.mul_right (r1 ^ rem))
      _ = (∑' z : ℤ, compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem := tsum_mul_right
      _ ≤ r1 * r1 ^ rem := mul_le_mul_of_nonneg_right h1d_rem.2 (pow_nonneg hr1 rem)
      _ = r1 ^ (rem + 1) := (pow_succ' r1 rem).symm

-- =====================================================================
-- 2. 1D Sampler Rényi-2 Bound (`≤ 1 + 1 / 2^116`)
-- =====================================================================

private theorem gauss1d_window_tail_le {P150 : Nat} (h150 : P150 = 150) {σ c : ℝ} {c0 : ℤ}
    (hσ_lo : (68 / 10 : ℝ) ≤ σ) (hσ_hi : σ ≤ 9300)
    (hc_lo : (c0 : ℝ) ≤ c) (hc_hi : c ≤ (c0 : ℝ) + 1) :
    (∑' z : ℤ, if (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16) then (0 : ℝ) else
        Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) ≤ 1 / (2 : ℝ) ^ P150 := by
  have hσ_pos : 0 < σ := by linarith
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hsum_g := summable_gauss1d hσ_pos c
  have hsum_t : Summable (fun z : ℤ => if (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16) then (0 : ℝ) else
      Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) :=
    hsum_g.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun z => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
  refine hsum_t.tsum_le_of_sum_le fun F => ?_
  let N : Nat := F.sup (fun z => (z - c0).natAbs)
  let posS : Finset ℤ := (Finset.range (N + 1)).image (fun k : Nat => c0 + (65536 + (k : ℤ)))
  let negS : Finset ℤ := (Finset.range (N + 1)).image (fun k : Nat => c0 - (65537 + (k : ℤ)))
  have hsub : F.filter (fun z => ¬ (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16)) ⊆ posS ∪ negS := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hle : (z - c0).natAbs ≤ N := Finset.le_sup (f := fun z : ℤ => (z - c0).natAbs) hz.1
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hge : c0 + 65536 ≤ z
    · left; exact ⟨(z - c0 - 65536).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · right; exact ⟨(c0 - 65537 - z).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hfilt : (∑ z ∈ F, if (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16) then (0 : ℝ) else
        Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) =
      ∑ z ∈ F.filter (fun z => ¬ (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16)),
        Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  rw [hfilt]
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨k1, _, rfl⟩ := h1; obtain ⟨k2, _, heq⟩ := h2; omega
  have hstep_exp : ∀ (k : Nat) (x : ℝ), (65535 + (k : ℝ)) ≤ |x| →
      Real.exp (-Real.pi * x ^ 2 / σ ^ 2) ≤ Real.exp (-155) * (Real.exp (-(1 / 250 : ℝ))) ^ k := by
    intro k x hx
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (65535 + (k : ℝ)) ^ 2 ≤ x ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hx; rw [← sq, ← sq, sq_abs] at this; exact this
    have hσ2 : σ ^ 2 ≤ 9300 ^ 2 := by nlinarith
    have hnum : (155 : ℝ) + (k : ℝ) * (1 / 250 : ℝ) ≤ (314 / 100 : ℝ) * (65535 + (k : ℝ)) ^ 2 / 9300 ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [sq_nonneg (k : ℝ)]
    have hdiv : (314 / 100 : ℝ) * (65535 + (k : ℝ)) ^ 2 / 9300 ^ 2 ≤ Real.pi * x ^ 2 / σ ^ 2 := by
      calc (314 / 100 : ℝ) * (65535 + (k : ℝ)) ^ 2 / 9300 ^ 2
          ≤ Real.pi * x ^ 2 / 9300 ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hpi_lo.le hsq (by positivity) Real.pi_pos.le) (by positivity)
        _ ≤ Real.pi * x ^ 2 / σ ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (sq_nonneg x)) (sq_pos_of_pos hσ_pos) hσ2
    have hneg : -Real.pi * x ^ 2 / σ ^ 2 = -(Real.pi * x ^ 2 / σ ^ 2) := by ring
    rw [hneg]; linarith
  have hsum_pos : ∑ z ∈ posS, Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) ≤
      Real.exp (-155) * ∑ k ∈ Finset.range (N + 1), (Real.exp (-(1 / 250 : ℝ))) ^ k := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => hstep_exp k _ ?_
    have hk : (65535 + (k : ℝ)) ≤ (((c0 + (65536 + (k : ℤ)) : ℤ) : ℝ) - c) := by push_cast; linarith
    exact hk.trans (le_abs_self _)
  have hsum_neg : ∑ z ∈ negS, Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) ≤
      Real.exp (-155) * ∑ k ∈ Finset.range (N + 1), (Real.exp (-(1 / 250 : ℝ))) ^ k := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => hstep_exp k _ ?_
    have hk : (65535 + (k : ℝ)) ≤ -(((c0 - (65537 + (k : ℤ)) : ℤ) : ℝ) - c) := by push_cast; linarith
    exact hk.trans (neg_le_abs _)
  have hgeom : ∑ k ∈ Finset.range (N + 1), (Real.exp (-(1 / 250 : ℝ))) ^ k ≤ 300 := by
    set r := Real.exp (-(1 / 250 : ℝ))
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1mr_pos : 0 < 1 - r := by linarith
    have h1mr_ge : (1 / 300 : ℝ) ≤ 1 - r := by
      have h1 : (251 / 250 : ℝ) ≤ Real.exp (1 / 250 : ℝ) := by linarith [Real.add_one_le_exp (1 / 250 : ℝ)]
      have h2 : r * Real.exp (1 / 250 : ℝ) = 1 := by dsimp only [r]; rw [← Real.exp_add]; simp
      have h3 : r ≤ 250 / 251 := by nlinarith [Real.exp_pos (-(1 / 250 : ℝ))]
      linarith
    have hsum_r : ∑ k ∈ Finset.range (N + 1), r ^ k = (1 - r ^ (N + 1)) / (1 - r) := by
      have h1 := geom_sum_mul r (N + 1)
      have hne : r - 1 ≠ 0 := by linarith
      rw [eq_div_of_mul_eq hne h1]; field_simp [hne, h1mr_pos.ne']; ring
    rw [hsum_r, div_le_iff₀ h1mr_pos]
    have hrN : 0 ≤ r ^ (N + 1) := pow_nonneg (Real.exp_pos _).le _
    nlinarith
  calc ∑ z ∈ F.filter (fun z => ¬ (c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16)),
          Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)
      ≤ ∑ z ∈ posS ∪ negS, Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = (∑ z ∈ posS, Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) +
        (∑ z ∈ negS, Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)) := Finset.sum_union hdisj
    _ ≤ Real.exp (-155) * 300 + Real.exp (-155) * 300 := by
        have h1 := hsum_pos.trans (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le)
        have h2 := hsum_neg.trans (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le)
        linarith
    _ = Real.exp (-155) * 600 := by ring
    _ ≤ 1 / (2 : ℝ) ^ P150 := exp_neg_155_mul_600_le h150

/-- Final Rényi-2 assembly for `rv64Sample1D` (extracted with abstract `thresh` and `B`
so `Finset.range (2 ^ B)` never unfolds to `131072`). -/
private theorem renyi2_sample1d_as18_finish
    {B R P64 P116 P117 P128 P140 P159 P176 P192 P201 : Nat}
    (hB_eq : B = AS18_KLEIN_B) (hR_eq : R = AS18_KLEIN_R)
    (h64 : P64 = 64) (h116 : P116 = 116) (h117 : P117 = 117) (h128 : P128 = 128)
    (h140 : P140 = 140) (h159 : P159 = 159) (h176 : P176 = 176)
    (h192 : P192 = 192) (h201 : P201 = 201)
    {c0 : ℤ} (thresh : Nat → Nat) (g : ℤ → ℝ)
    (hg_pos : ∀ z, 0 < g z) (hg_sum : Summable g)
    (hth_le : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hZ_bounds : (66 / 10 : ℝ) ≤ (∑' z : ℤ, g z) ∧ (∑' z : ℤ, g z) ≤ 9400)
    (hgc0_ge : Real.exp (-1) ≤ g c0)
    (hsupp_exp : ∀ k < 2 ^ B, 0 < thresh k →
      let z := c0 + (k : ℤ) - (2 ^ (B - 1) : ℤ)
      |(thresh k : ℝ) / (2 : ℝ) ^ P192 - g z| ≤ (7 / (2 : ℝ) ^ P64) * g z + (1 / (2 : ℝ) ^ P159) ∧
      Real.exp (-121) ≤ g z)
    (hW_err : |(∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ P192) - (∑' z : ℤ, g z)| ≤
      (8 / (2 : ℝ) ^ P64) * (∑' z : ℤ, g z))
    (htail : (∑' z : ℤ, if (∃ k : Nat, k < 2 ^ B ∧
        c0 + (k : ℤ) - (2 ^ (B - 1) : ℤ) = z ∧ 0 < thresh k) then (0 : ℝ) else g z) ≤
      1 / (2 : ℝ) ^ P140) :
    let Z := ∑' z : ℤ, g z
    let comp := rv64Sample1D B R c0 (2 ^ (B - 1)) thresh
    Summable (fun z : ℤ => compPmf comp z ^ 2 / (g z / Z)) ∧
    (∑' z : ℤ, compPmf comp z ^ 2 / (g z / Z)) ≤ 1 + 1 / (2 : ℝ) ^ P116 := by
  intro Z comp
  have hP64 : (0 : ℝ) < (2 : ℝ) ^ P64 := two_pow_pos_s P64
  have hP117 : (0 : ℝ) < (2 : ℝ) ^ P117 := two_pow_pos_s P117
  have hP140 : (0 : ℝ) < (2 : ℝ) ^ P140 := two_pow_pos_s P140
  have hP159 : (0 : ℝ) < (2 : ℝ) ^ P159 := two_pow_pos_s P159
  have hP192 : (0 : ℝ) < (2 : ℝ) ^ P192 := two_pow_pos_s P192
  have hB_pos : (0 : ℝ) < (2 : ℝ) ^ B := two_pow_pos_s B
  have hZ_pos : 0 < Z := by linarith only [hZ_bounds.1]
  set δ_rel : ℝ := 7 / (2 : ℝ) ^ P64
  set δ_add : ℝ := 1 / (2 : ℝ) ^ P159
  set δ_W : ℝ := 8 / (2 : ℝ) ^ P64
  set δ_tail : ℝ := 1 / (2 : ℝ) ^ P140
  set g_min : ℝ := Real.exp (-121)
  set W : ℝ := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ P192
  have hW_ge65 : (65 / 10 : ℝ) ≤ W := by
    have hδW_tiny2 : δ_W ≤ 1 / 100000 := by
      dsimp only [δ_W]
      have h20 : (800000 : ℝ) ≤ (2 : ℝ) ^ P64 := two_pow_ge_const (m := 20) (by omega) (by norm_num)
      rw [div_le_div_iff₀ hP64 (by norm_num : (0 : ℝ) < 100000)]; linarith only [h20]
    have h1 := (abs_le.mp hW_err).1
    have h3 : δ_W * Z ≤ (1 / 100000 : ℝ) * 9400 := mul_le_mul hδW_tiny2 hZ_bounds.2 hZ_pos.le (by norm_num)
    linarith only [h1, h3, hZ_bounds.1]
  have hW_pos : 0 < W := lt_of_lt_of_le (by norm_num) hW_ge65
  have hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B),
      (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192) := by
    rw [← h192]
    have heq : (∑ k ∈ Finset.range (2 ^ B),
        (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ P192)) = W / (2 : ℝ) ^ B := by
      dsimp only [W]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [div_div, mul_comm]
    rw [heq]; exact div_pos hW_pos hB_pos
  have hδW_half : δ_W ≤ 1 / 2 := by
    dsimp only [δ_W]
    have h4 : (16 : ℝ) ≤ (2 : ℝ) ^ P64 := two_pow_ge_const (m := 4) (by omega) (by norm_num)
    rw [div_le_div_iff₀ hP64 (by norm_num)]; linarith only [h4]
  have hren := renyi2_sample1d_le (B := B) (R := R)
    (c0 := c0) (half := 2 ^ (B - 1)) thresh g hg_pos hg_sum
    (by rw [hB_eq]; unfold AS18_KLEIN_B; omega) hth_le hP_pos
    (δ_rel := δ_rel) (δ_add := δ_add) (δ_W := δ_W) (g_min := g_min)
    (div_nonneg (by norm_num) hP64.le) (one_div_nonneg.mpr hP159.le)
    (div_nonneg (by norm_num) hP64.le) hδW_half (Real.exp_pos _)
    (fun k hk hp => by rw [← h192]; exact hsupp_exp k hk hp)
    (by rw [← h192]; exact hW_err) htail
  refine ⟨hren.1, hren.2.trans ?_⟩
  have ht1 : 8 * (δ_rel + δ_W) ^ 2 ≤ 1 / (2 : ℝ) ^ P117 := by
    dsimp only [δ_rel, δ_W]
    have hpow : (2 : ℝ) ^ P64 * (2 : ℝ) ^ P64 = (2 : ℝ) ^ P128 := by rw [← pow_add, show P64 + P64 = P128 by omega]
    have hpow2 : (2 : ℝ) ^ P128 = (2 : ℝ) ^ P117 * (2 : ℝ) ^ 11 := by rw [← pow_add, show P117 + 11 = P128 by omega]
    have heq : 8 * (7 / (2 : ℝ) ^ P64 + 8 / (2 : ℝ) ^ P64) ^ 2 = 1800 / ((2 : ℝ) ^ P117 * (2 : ℝ) ^ 11) := by
      have : (7 / (2 : ℝ) ^ P64 + 8 / (2 : ℝ) ^ P64) ^ 2 = 225 / ((2 : ℝ) ^ P64 * (2 : ℝ) ^ P64) := by ring
      rw [this, hpow, hpow2]; ring
    rw [heq, div_le_div_iff₀ (mul_pos hP117 (two_pow_pos_s 11)) hP117]
    have := mul_le_mul_of_nonneg_left (by norm_num : (1800 : ℝ) ≤ (2 : ℝ) ^ 11) hP117.le; linarith only [this]
  have ht2 : δ_tail / Z ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ P117 := by
    dsimp only [δ_tail]
    have h1 : (1 / (2 : ℝ) ^ P140) / Z ≤ 1 / (2 : ℝ) ^ P140 := div_le_self (one_div_nonneg.mpr hP140.le) (by linarith only [hZ_bounds.1])
    have h2 : 1 / (2 : ℝ) ^ P140 ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ P117 := by
      have hp : (2 : ℝ) ^ P140 = (2 : ℝ) ^ P117 * (2 : ℝ) ^ 23 := by rw [← pow_add, show P117 + 23 = P140 by omega]
      rw [hp, div_le_div_iff₀ (mul_pos hP117 (two_pow_pos_s 23)) hP117]
      have := mul_le_mul_of_nonneg_left (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 23) hP117.le; linarith only [this]
    exact h1.trans h2
  have ht3 : 8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ P117 := by
    have hexp121 := exp_121_le_pow h176
    have hZ6 : (6 : ℝ) ≤ Z := by linarith only [hZ_bounds.1]
    have hP201 : (0 : ℝ) < (2 : ℝ) ^ P201 := two_pow_pos_s P201
    have hpow : (2 : ℝ) ^ P159 * (2 : ℝ) ^ P159 = (2 : ℝ) ^ P117 * (2 : ℝ) ^ P201 := by
      rw [← pow_add, ← pow_add, show P159 + P159 = P117 + P201 by omega]
    have hrew : 8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) =
        (8 * (2 ^ B : ℝ) * Real.exp 121) / (Z * ((2 : ℝ) ^ P159 * (2 : ℝ) ^ P159)) := by
      dsimp only [δ_add, g_min]; rw [div_pow, one_pow, sq ((2 : ℝ) ^ P159), Real.exp_neg]
      field_simp [hZ_pos.ne', (Real.exp_pos 121).ne', hP159.ne']
    rw [hrew, hpow, div_le_div_iff₀ (mul_pos hZ_pos (mul_pos hP117 hP201)) hP117]
    have hnum : 8 * (2 ^ B : ℝ) * Real.exp 121 ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ P176 := by
      have h17 : 8 * (2 ^ B : ℝ) = (2 : ℝ) ^ 20 := by rw [hB_eq]; unfold AS18_KLEIN_B; norm_num
      rw [h17]; exact mul_le_mul_of_nonneg_left hexp121 (two_pow_pos_s 20).le
    have hden : (2 : ℝ) ^ 20 * (2 : ℝ) ^ P176 ≤ (1 / 4 : ℝ) * (6 * (2 : ℝ) ^ P201) := by
      have hp : (2 : ℝ) ^ P201 = (2 : ℝ) ^ 20 * (2 : ℝ) ^ P176 * (2 : ℝ) ^ 5 := by
        rw [← pow_add, ← pow_add, show 20 + P176 + 5 = P201 by omega]
      rw [hp]
      have := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) ≤ (1 / 4 : ℝ) * (6 * (2 : ℝ) ^ 5))
        (mul_pos (two_pow_pos_s 20) (two_pow_pos_s P176)).le
      linarith only [this]
    have hZ_mul : (1 / 4 : ℝ) * (6 * ((2 : ℝ) ^ P117 * (2 : ℝ) ^ P201)) ≤
        (1 / 4 : ℝ) * (Z * ((2 : ℝ) ^ P117 * (2 : ℝ) ^ P201)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ6 (mul_pos hP117 hP201).le) (by norm_num)
    have hP117_mul := mul_le_mul_of_nonneg_right (hnum.trans hden) hP117.le
    linarith only [hP117_mul, hZ_mul]
  have ht4 : (1 - ∑ k ∈ Finset.range (2 ^ B),
      (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192)) ^ R * (Z / g c0) ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ P117 := by
    set P_acc := ∑ k ∈ Finset.range (2 ^ B),
      (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192)
    have hP_eq : P_acc = W / (2 : ℝ) ^ B := by
      dsimp only [P_acc, W]; rw [← h192, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [div_div, mul_comm]
    have hP_le1 : P_acc ≤ 1 := by
      dsimp only [P_acc]
      calc ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192)
          ≤ ∑ _k ∈ Finset.range (2 ^ B), (1 / (2 ^ B : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have ht : (thresh k : ℝ) ≤ (2 : ℝ) ^ P192 := by rw [h192]; exact_mod_cast hth_le k (Finset.mem_range.mp hk)
            rw [← h192, div_le_div_iff₀ (mul_pos hB_pos hP192) hB_pos]
            have := mul_le_mul_of_nonneg_right ht hB_pos.le; linarith only [this]
        _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hB_pos.ne']
    have hP_ge : (65 / 10 : ℝ) / (2 : ℝ) ^ B ≤ P_acc := by
      rw [hP_eq]; exact div_le_div_of_nonneg_right hW_ge65 hB_pos.le
    have hqR_le : (1 - P_acc) ^ R ≤ Real.exp (-104) := by
      have h1 := one_sub_pow_le_exp hP_pos.le hP_le1 R
      have h2 : (104 : ℝ) ≤ P_acc * (R : ℝ) := by
        have hR : (16 : ℝ) * (2 : ℝ) ^ B ≤ (R : ℝ) := by rw [hB_eq, hR_eq]; unfold AS18_KLEIN_B AS18_KLEIN_R; norm_num
        have hmul := mul_le_mul hP_ge hR (by positivity) hP_pos.le
        have hsimp : (65 / 10 : ℝ) / (2 : ℝ) ^ B * ((16 : ℝ) * (2 : ℝ) ^ B) = 104 := by
          field_simp [hB_pos.ne']; norm_num
        linarith only [hmul, hsimp]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith only [h2]))
    have hZg_le : Z / g c0 ≤ 30000 := by
      have h1 : Z / g c0 ≤ 9400 / Real.exp (-1) := div_le_div₀ (by norm_num) hZ_bounds.2 (Real.exp_pos _) hgc0_ge
      have h2 : 9400 / Real.exp (-1) = 9400 * Real.exp 1 := by rw [Real.exp_neg, div_inv_eq_mul]
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith only [h1, h2, h3]
    exact (mul_le_mul hqR_le hZg_le (div_nonneg hZ_pos.le (hg_pos c0).le) (Real.exp_pos _).le).trans
      (exp_neg_104_mul_30000_le h117)
  have h117_to_116 : 1 / (2 : ℝ) ^ P117 + (1 / 4 : ℝ) / (2 : ℝ) ^ P117 +
      (1 / 4 : ℝ) / (2 : ℝ) ^ P117 + (1 / 4 : ℝ) / (2 : ℝ) ^ P117 ≤ 1 / (2 : ℝ) ^ P116 := by
    have hp : (2 : ℝ) ^ P117 = 2 * (2 : ℝ) ^ P116 := by rw [show P117 = P116 + 1 by omega, pow_succ]; ring
    rw [hp]; field_simp [(two_pow_pos_s P116).ne']; norm_num
  linarith only [ht1, ht2, ht3, ht4, h117_to_116]

set_option maxRecDepth 2000 in
private theorem renyi2_sample1d_as18_gen
    {P64 P116 P117 P128 P140 P141 P142 P150 P159 P165 P176 P192 P201 : Nat}
    (h64 : P64 = 64) (h116 : P116 = 116) (h117 : P117 = 117) (h128 : P128 = 128)
    (h140 : P140 = 140) (h141 : P141 = 141) (h142 : P142 = 142)
    (h150 : P150 = 150) (h159 : P159 = 159) (h165 : P165 = 165) (h176 : P176 = 176)
    (h192 : P192 = 192) (h201 : P201 = 201)
    {c0 : ℤ} {f pi_sig2 : Nat} {σ c : ℝ}
    (hf : f < 2 ^ P64)
    (hσ_lo : (68 / 10 : ℝ) ≤ σ) (hσ_hi : σ ≤ 9300)
    (hc_err : |((c0 : ℝ) + (f : ℝ) / (2 : ℝ) ^ P64) - c| ≤ (101 / 100 : ℝ) / (2 : ℝ) ^ P64)
    (hpi_err : |(pi_sig2 : ℝ) / (2 : ℝ) ^ P192 - Real.pi / σ ^ 2| ≤
      (1 / (2 : ℝ) ^ P165) * (Real.pi / σ ^ 2)) :
    let g : ℤ → ℝ := fun z => Real.exp (-Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2)
    let Z := ∑' z : ℤ, g z
    let comp := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R c0 (2 ^ (AS18_KLEIN_B - 1))
      (s1dThresh AS18_KLEIN_B f pi_sig2)
    Summable (fun z : ℤ => compPmf comp z ^ 2 / (g z / Z)) ∧
    (∑' z : ℤ, compPmf comp z ^ 2 / (g z / Z)) ≤ 1 + 1 / (2 : ℝ) ^ P116 := by
  intro g Z comp
  have hσ_pos : 0 < σ := by linarith
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hP64 : (0 : ℝ) < (2 : ℝ) ^ P64 := two_pow_pos_s P64
  have hP117 : (0 : ℝ) < (2 : ℝ) ^ P117 := two_pow_pos_s P117
  have hP128 : (0 : ℝ) < (2 : ℝ) ^ P128 := two_pow_pos_s P128
  have hP140 : (0 : ℝ) < (2 : ℝ) ^ P140 := two_pow_pos_s P140
  have hP141 : (0 : ℝ) < (2 : ℝ) ^ P141 := two_pow_pos_s P141
  have hP142 : (0 : ℝ) < (2 : ℝ) ^ P142 := two_pow_pos_s P142
  have hP150 : (0 : ℝ) < (2 : ℝ) ^ P150 := two_pow_pos_s P150
  have hP159 : (0 : ℝ) < (2 : ℝ) ^ P159 := two_pow_pos_s P159
  have hP165 : (0 : ℝ) < (2 : ℝ) ^ P165 := two_pow_pos_s P165
  have hP192 : (0 : ℝ) < (2 : ℝ) ^ P192 := two_pow_pos_s P192
  have hg_pos : ∀ z : ℤ, 0 < g z := fun z => Real.exp_pos _
  have hg_sum : Summable g := summable_gauss1d hσ_pos c
  -- `Z ∈ [6.7, 9400]`
  have hZ_bounds : (67 / 10 : ℝ) ≤ Z ∧ Z ≤ 9400 := by
    have hma := gauss1dMass_approx hσ_pos c
    have hexp_s : Real.exp (-Real.pi * σ ^ 2) ≤ 1 / 1000 := by
      have h1 : (100 : ℝ) ≤ Real.pi * σ ^ 2 := by nlinarith
      have h2 : Real.exp (-Real.pi * σ ^ 2) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
      have h3 : (1000 : ℝ) ≤ Real.exp 100 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h210 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 100 :=
          (pow_le_pow_right₀ (by norm_num) (by decide)).trans (pow_le_pow_left₀ (by norm_num) he 100)
        rw [← Real.exp_nat_mul] at h210
        simpa using (show (1000 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num).trans h210
      rw [show (1 / 1000 : ℝ) = 1 / 1000 from rfl]
      have h4 : Real.exp (-100) ≤ 1 / 1000 := by
        rw [le_div_iff₀ (by norm_num)]
        have hm : Real.exp (-100) * Real.exp 100 = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-100)]
      exact h2.trans h4
    have hη_le : 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2)) ≤ 1 / 400 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have habs : |Z - σ| ≤ σ * (1 / 400) := hma.trans (mul_le_mul_of_nonneg_left hη_le hσ_pos.le)
    rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hZ_pos : 0 < Z := by linarith [hZ_bounds.1]
  have hf_lo : (0 : ℝ) ≤ (f : ℝ) / (2 : ℝ) ^ P64 := div_nonneg (Nat.cast_nonneg f) hP64.le
  have hf_hi : (f : ℝ) / (2 : ℝ) ^ P64 < 1 := (div_lt_one hP64).mpr (by exact_mod_cast hf)
  have h101_tiny : (101 / 100 : ℝ) / (2 : ℝ) ^ P64 ≤ 1 / 100 := by
    have h20 : (101 : ℝ) ≤ (2 : ℝ) ^ P64 := two_pow_ge_const (m := 7) (by omega) (by norm_num)
    rw [div_le_div_iff₀ hP64 (by norm_num)]; linarith
  have hc_lo_1 : (c0 : ℝ) - 1 / 100 ≤ c := by linarith [(abs_le.mp hc_err).2]
  have hc_hi_1 : c ≤ (c0 : ℝ) + 1 + 1 / 100 := by linarith [(abs_le.mp hc_err).1]
  set thresh := s1dThresh AS18_KLEIN_B f pi_sig2
  set δ_rel : ℝ := 7 / (2 : ℝ) ^ P64
  set δ_add : ℝ := 1 / (2 : ℝ) ^ P159
  set g_min : ℝ := Real.exp (-121)
  have hpi_sig2_pos_bnd : (99 / 100 : ℝ) * (Real.pi / σ ^ 2) ≤ (pi_sig2 : ℝ) / (2 : ℝ) ^ P192 ∧
      (pi_sig2 : ℝ) / (2 : ℝ) ^ P192 ≤ (101 / 100 : ℝ) * (Real.pi / σ ^ 2) := by
    have htiny : 1 / (2 : ℝ) ^ P165 ≤ 1 / 100 := by
      have : (100 : ℝ) ≤ (2 : ℝ) ^ P165 := two_pow_ge_const (m := 7) (by omega) (by norm_num)
      rw [div_le_div_iff₀ hP165 (by norm_num)]; linarith
    have habs := abs_le.mp hpi_err
    have hmul := mul_le_mul_of_nonneg_right htiny (by positivity : 0 ≤ Real.pi / σ ^ 2)
    exact ⟨by linarith, by linarith⟩
  -- Step 1: Active support error
  have hsupp_exp : ∀ k < 2 ^ AS18_KLEIN_B, 0 < thresh k →
      let z := c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ)
      |(thresh k : ℝ) / (2 : ℝ) ^ P192 - g z| ≤ δ_rel * g z + δ_add ∧ g_min ≤ g z := by
    intro k hk hpos z
    set dx := (((k : Int) - (2 ^ (AS18_KLEIN_B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs
    set xq := (dx * dx * pi_sig2) / 2 ^ 128
    have hxq_lt : xq < 120 * 2 ^ 192 := by
      by_contra hge; push Not at hge
      have h0 : thresh k = 0 := by dsimp only [thresh, s1dThresh, exp192Raw]; exact if_pos hge
      omega
    have hxq_real : (xq : ℝ) / (2 : ℝ) ^ P192 < 120 := by
      rw [div_lt_iff₀ hP192]
      have hlt' : xq < 120 * 2 ^ P192 := by rwa [h192]
      have hc : (xq : ℝ) < ((120 * 2 ^ P192 : Nat) : ℝ) := Nat.cast_lt.mpr hlt'
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    set c_app : ℝ := (c0 : ℝ) + (f : ℝ) / (2 : ℝ) ^ P64
    have hdx_eq : (dx : ℝ) / (2 : ℝ) ^ P64 = |(z : ℝ) - c_app| := by
      have hint : ((dx : Int) : ℝ) = |((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)| := by
        dsimp only [dx]; rw [Int.natCast_natAbs, Int.cast_abs, h64]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
      rw [← Int.cast_natCast (R := ℝ), hint]
      rw [show |((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)| / (2 : ℝ) ^ P64 =
          |(((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)) / (2 : ℝ) ^ P64| by
        rw [abs_div, abs_of_pos hP64]]
      congr 1; dsimp only [z, c_app]; push_cast; field_simp [hP64.ne']; ring
    have hxq_approx : |(xq : ℝ) / (2 : ℝ) ^ P192 - ((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192)| ≤
        1 / (2 : ℝ) ^ P192 := by
      have hdm : xq * 2 ^ P128 ≤ dx * dx * pi_sig2 ∧ dx * dx * pi_sig2 < (xq + 1) * 2 ^ P128 := by
        dsimp only [xq]; rw [h128]
        have h1 := Nat.div_add_mod (dx * dx * pi_sig2) (2 ^ 128)
        have h2 := Nat.mod_lt (dx * dx * pi_sig2) (Nat.two_pow_pos 128)
        rw [Nat.mul_comm] at h1
        have hmul : (dx * dx * pi_sig2 / 2 ^ 128 + 1) * 2 ^ 128 = dx * dx * pi_sig2 / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 := by ring
        omega
      have hpow64 : (2 : ℝ) ^ P64 * (2 : ℝ) ^ P64 = (2 : ℝ) ^ P128 := by rw [← pow_add, show P64 + P64 = P128 by omega]
      have hprod_eq : ((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192) =
          ((dx : ℝ) * (dx : ℝ) * (pi_sig2 : ℝ)) / ((2 : ℝ) ^ P128 * (2 : ℝ) ^ P192) := by
        rw [← sq_abs ((z : ℝ) - c_app), ← hdx_eq, div_pow, sq, sq, hpow64]; field_simp [hP128.ne', hP192.ne']
      rw [hprod_eq]
      have hc1 : ((xq * 2 ^ P128 : Nat) : ℝ) ≤ ((dx * dx * pi_sig2 : Nat) : ℝ) := Nat.cast_le.mpr hdm.1
      have hc2 : ((dx * dx * pi_sig2 : Nat) : ℝ) ≤ (((xq + 1) * 2 ^ P128 : Nat) : ℝ) := Nat.cast_le.mpr hdm.2.le
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hc1 hc2
      have hlo : (xq : ℝ) / (2 : ℝ) ^ P192 ≤ ((dx : ℝ) * (dx : ℝ) * (pi_sig2 : ℝ)) / ((2 : ℝ) ^ P128 * (2 : ℝ) ^ P192) := by
        rw [div_le_div_iff₀ hP192 (mul_pos hP128 hP192)]
        have := mul_le_mul_of_nonneg_right hc1 hP192.le; linarith
      have hhi : ((dx : ℝ) * (dx : ℝ) * (pi_sig2 : ℝ)) / ((2 : ℝ) ^ P128 * (2 : ℝ) ^ P192) ≤ ((xq : ℝ) + 1) / (2 : ℝ) ^ P192 := by
        rw [div_le_div_iff₀ (mul_pos hP128 hP192) hP192]
        have := mul_le_mul_of_nonneg_right hc2 hP192.le; linarith
      have hsplit : ((xq : ℝ) + 1) / (2 : ℝ) ^ P192 = (xq : ℝ) / (2 : ℝ) ^ P192 + 1 / (2 : ℝ) ^ P192 := by ring
      rw [abs_le]; constructor <;> linarith
    have hdz_le : |(z : ℝ) - c_app| ≤ (63 / 10 : ℝ) * σ := by
      have hE_le : ((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192) ≤ 121 := by
        have h1 := (abs_le.mp hxq_approx).1
        have h2 : 1 / (2 : ℝ) ^ P192 ≤ 1 := (div_le_one hP192).mpr (one_le_pow₀ (by norm_num))
        linarith
      have hsq_le : ((z : ℝ) - c_app) ^ 2 * ((99 / 100 : ℝ) * (Real.pi / σ ^ 2)) ≤ 121 := by
        have := mul_le_mul_of_nonneg_left hpi_sig2_pos_bnd.1 (sq_nonneg ((z : ℝ) - c_app)); linarith
      have hsq2 : ((z : ℝ) - c_app) ^ 2 ≤ ((63 / 10 : ℝ) * σ) ^ 2 := by
        have hpi99 : (31 / 10 : ℝ) ≤ (99 / 100 : ℝ) * Real.pi := by linarith
        have hdiv : ((z : ℝ) - c_app) ^ 2 * (31 / 10 : ℝ) ≤ 121 * σ ^ 2 := by
          have h1 : ((z : ℝ) - c_app) ^ 2 * ((31 / 10 : ℝ) / σ ^ 2) ≤ 121 := by
            have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpi99 (sq_nonneg σ)) (sq_nonneg ((z : ℝ) - c_app))
            have heq : (99 / 100 : ℝ) * (Real.pi / σ ^ 2) = ((99 / 100 : ℝ) * Real.pi) / σ ^ 2 := by ring
            rw [heq] at hsq_le; linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
          field_simp [(sq_pos_of_pos hσ_pos).ne'] at h2; linarith
        nlinarith
      have hsq3 : |(z : ℝ) - c_app| ^ 2 ≤ ((63 / 10 : ℝ) * σ) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg ((z : ℝ) - c_app)]
    set E_true : ℝ := Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2
    have hE_err : |(xq : ℝ) / (2 : ℝ) ^ P192 - E_true| ≤ (65 / 10 : ℝ) / (2 : ℝ) ^ P64 := by
      have hpiece_b : |((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192) -
          ((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2)| ≤ 126 / (2 : ℝ) ^ P165 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 := mul_le_mul_of_nonneg_left hpi_err (sq_nonneg ((z : ℝ) - c_app))
        have h2 : ((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2) ≤ 126 := by
          have hsq : ((z : ℝ) - c_app) ^ 2 ≤ ((63 / 10 : ℝ) * σ) ^ 2 := by
            have := mul_self_le_mul_self (abs_nonneg _) hdz_le; rw [← sq, ← sq, sq_abs] at this; exact this
          have h3 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ Real.pi / σ ^ 2)
          have h4 : ((63 / 10 : ℝ) * σ) ^ 2 * (Real.pi / σ ^ 2) = (63 / 10 : ℝ) ^ 2 * Real.pi := by field_simp [hσ_pos.ne']
          rw [h4] at h3; linarith [show (63 / 10 : ℝ) ^ 2 * Real.pi ≤ 126 by nlinarith]
        have h3 : ((z : ℝ) - c_app) ^ 2 * ((1 / (2 : ℝ) ^ P165) * (Real.pi / σ ^ 2)) =
            (((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2)) / (2 : ℝ) ^ P165 := by ring
        rw [h3] at h1; exact h1.trans (div_le_div_of_nonneg_right h2 hP165.le)
      have hpiece_c : |((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2) - E_true| ≤ (60 / 10 : ℝ) / (2 : ℝ) ^ P64 := by
        have hEq : ((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2) - E_true =
            (c - c_app) * (((z : ℝ) - c_app) + ((z : ℝ) - c)) * (Real.pi / σ ^ 2) := by dsimp only [E_true]; ring
        rw [hEq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / σ ^ 2), abs_sub_comm]
        have hsum_abs : |((z : ℝ) - c_app) + ((z : ℝ) - c)| ≤ (127 / 10 : ℝ) * σ := by
          have hdz_c : |(z : ℝ) - c| ≤ |(z : ℝ) - c_app| + |c_app - c| := by
            have := abs_add_le ((z : ℝ) - c_app) (c_app - c); simpa only [sub_add_sub_cancel] using this
          have htri := abs_add_le ((z : ℝ) - c_app) ((z : ℝ) - c); linarith
        have hmul1 : |c_app - c| * |((z : ℝ) - c_app) + ((z : ℝ) - c)| * (Real.pi / σ ^ 2) ≤
            ((101 / 100 : ℝ) / (2 : ℝ) ^ P64) * ((127 / 10 : ℝ) * σ) * (Real.pi / σ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc_err hsum_abs (abs_nonneg _) (by positivity)) (by positivity)
        have hsimp : ((101 / 100 : ℝ) / (2 : ℝ) ^ P64) * ((127 / 10 : ℝ) * σ) * (Real.pi / σ ^ 2) =
            ((101 / 100 : ℝ) * (127 / 10 : ℝ) * Real.pi / σ) / (2 : ℝ) ^ P64 := by field_simp [hσ_pos.ne', hP64.ne']
        rw [hsimp] at hmul1
        have hcoef : (101 / 100 : ℝ) * (127 / 10 : ℝ) * Real.pi / σ ≤ 60 / 10 := by rw [div_le_iff₀ hσ_pos]; nlinarith
        exact hmul1.trans (div_le_div_of_nonneg_right hcoef hP64.le)
      have htiny192 : 1 / (2 : ℝ) ^ P192 ≤ (1 / 10 : ℝ) / (2 : ℝ) ^ P64 := by
        have hpow : (2 : ℝ) ^ P192 = (2 : ℝ) ^ P64 * (2 : ℝ) ^ P128 := by rw [← pow_add, show P64 + P128 = P192 by omega]
        rw [hpow, div_le_div_iff₀ (mul_pos hP64 hP128) hP64]
        have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ P128 := two_pow_ge_const (m := 4) (by omega) (by norm_num)
        have := mul_le_mul_of_nonneg_left h10 hP64.le; linarith
      have htiny165 : 126 / (2 : ℝ) ^ P165 ≤ (4 / 10 : ℝ) / (2 : ℝ) ^ P64 := by
        have h101 : (2 : ℝ) ^ P165 = (2 : ℝ) ^ P64 * (2 : ℝ) ^ (P165 - P64) := by rw [← pow_add, show P64 + (P165 - P64) = P165 by omega]
        rw [h101, div_le_div_iff₀ (mul_pos hP64 (two_pow_pos_s (P165 - P64))) hP64]
        have h400 : (400 : ℝ) ≤ (2 : ℝ) ^ (P165 - P64) := two_pow_ge_const (m := 9) (by omega) (by norm_num)
        have := mul_le_mul_of_nonneg_left h400 hP64.le; linarith
      have htri1 := abs_sub_le ((xq : ℝ) / (2 : ℝ) ^ P192) (((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192)) E_true
      have htri2 := abs_sub_le (((z : ℝ) - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192)) (((z : ℝ) - c_app) ^ 2 * (Real.pi / σ ^ 2)) E_true
      have hsum65 : (1 / 10 : ℝ) / (2 : ℝ) ^ P64 + (4 / 10 : ℝ) / (2 : ℝ) ^ P64 + (60 / 10 : ℝ) / (2 : ℝ) ^ P64 =
          (65 / 10 : ℝ) / (2 : ℝ) ^ P64 := by ring
      linarith
    have hexp_app : |(thresh k : ℝ) / (2 : ℝ) ^ P192 - Real.exp (-((xq : ℝ) / (2 : ℝ) ^ P192))| ≤ δ_add := by
      have h := exp192Raw_approx xq; rw [← h192, ← h159] at h
      have hneg : -(xq : ℝ) / (2 : ℝ) ^ P192 = -((xq : ℝ) / (2 : ℝ) ^ P192) := by ring
      rwa [hneg] at h
    have hE_tiny : |E_true - (xq : ℝ) / (2 : ℝ) ^ P192| ≤ 1 / 100 := by
      rw [abs_sub_comm]
      have h10 : (650 : ℝ) ≤ (2 : ℝ) ^ P64 := two_pow_ge_const (m := 10) (by omega) (by norm_num)
      have h1 : (65 / 10 : ℝ) / (2 : ℝ) ^ P64 ≤ 1 / 100 := by rw [div_le_div_iff₀ hP64 (by norm_num)]; linarith
      exact hE_err.trans h1
    have hrel_step : |Real.exp (-((xq : ℝ) / (2 : ℝ) ^ P192)) - g z| ≤ δ_rel * g z := by
      have hgz_eq : g z = Real.exp (-E_true) := by dsimp only [g, E_true]; congr 1; ring
      rw [hgz_eq]
      have hfac : Real.exp (-((xq : ℝ) / (2 : ℝ) ^ P192)) - Real.exp (-E_true) =
          Real.exp (-E_true) * (Real.exp (E_true - (xq : ℝ) / (2 : ℝ) ^ P192) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 := exp_neg_sub_one_abs_le hE_tiny; rw [abs_sub_comm E_true] at h1
      have h2 : (102 / 100 : ℝ) * ((65 / 10 : ℝ) / (2 : ℝ) ^ P64) ≤ δ_rel := by
        dsimp only [δ_rel]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hP64.le
      exact h1.trans ((mul_le_mul_of_nonneg_left hE_err (by norm_num)).trans h2)
    have htri := abs_sub_le ((thresh k : ℝ) / (2 : ℝ) ^ P192) (Real.exp (-((xq : ℝ) / (2 : ℝ) ^ P192))) (g z)
    refine ⟨by linarith, ?_⟩
    have hE_lt121 : E_true ≤ 121 := by have := (abs_le.mp hE_tiny).2; linarith
    dsimp only [g, g_min]; apply Real.exp_le_exp.mpr
    have : -Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2 = -E_true := by dsimp only [E_true]; ring
    linarith
  -- Step 2: Tail bound `δ_tail = 1 / 2^P140`
  set δ_tail : ℝ := 1 / (2 : ℝ) ^ P140
  have htail : (∑' z : ℤ, if (∃ k : Nat, k < 2 ^ AS18_KLEIN_B ∧
      c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ) = z ∧ 0 < thresh k) then (0 : ℝ) else g z) ≤ δ_tail := by
    let inWin : ℤ → Prop := fun z => c0 - (2 : ℤ) ^ 16 ≤ z ∧ z < c0 + (2 : ℤ) ^ 16
    let act : ℤ → Prop := fun z => ∃ k : Nat, k < 2 ^ AS18_KLEIN_B ∧
      c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ) = z ∧ 0 < thresh k
    have hsplit_pt : ∀ z : ℤ, (if act z then (0 : ℝ) else g z) ≤
        (if inWin z then (0 : ℝ) else g z) + (if (inWin z ∧ ¬ act z) then g z else 0) := fun z => by
      by_cases ha : act z <;> by_cases hw : inWin z <;> simp [ha, hw, (hg_pos z).le]
    have hsum_act : Summable (fun z : ℤ => if act z then (0 : ℝ) else g z) :=
      hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
        (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
    have hsum_out : Summable (fun z : ℤ => if inWin z then (0 : ℝ) else g z) :=
      hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
        (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
    have hsum_in : Summable (fun z : ℤ => if (inWin z ∧ ¬ act z) then g z else 0) :=
      hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
        (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
    have hout_le : (∑' z : ℤ, if inWin z then (0 : ℝ) else g z) ≤ 2 / (2 : ℝ) ^ P150 := by
      let c0' : ℤ := Int.floor c
      have hc0'_lo : (c0' : ℝ) ≤ c := Int.floor_le c
      have hc0'_hi : c ≤ (c0' : ℝ) + 1 := (Int.lt_floor_add_one c).le
      have hc0'_near : c0 - 1 ≤ c0' ∧ c0' ≤ c0 + 1 := by
        constructor
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · have := Int.floor_lt.mpr (show c < ((c0 + 2 : ℤ) : ℝ) by push_cast; linarith); omega
      have hgw := gauss1d_window_tail_le h150 hσ_lo hσ_hi hc0'_lo hc0'_hi
      let exc : Finset ℤ := {c0 - (2 : ℤ) ^ 16 - 1, c0 + (2 : ℤ) ^ 16}
      have hpt_out : ∀ z : ℤ, (if inWin z then (0 : ℝ) else g z) ≤
          (if (c0' - (2 : ℤ) ^ 16 ≤ z ∧ z < c0' + (2 : ℤ) ^ 16) then (0 : ℝ) else g z) +
          (if z ∈ exc then g z else 0) := fun z => by
        by_cases hw : inWin z
        · rw [if_pos hw]; positivity
        · rw [if_neg hw]
          by_cases hw' : c0' - (2 : ℤ) ^ 16 ≤ z ∧ z < c0' + (2 : ℤ) ^ 16
          · rw [if_pos hw', zero_add, if_pos]
            simp only [exc, Finset.mem_insert, Finset.mem_singleton]; dsimp only [inWin] at hw; omega
          · rw [if_neg hw']; linarith [show (0 : ℝ) ≤ if z ∈ exc then g z else 0 by split_ifs <;> [exact (hg_pos z).le; exact le_rfl]]
      have hsum_gw : Summable (fun z : ℤ => if (c0' - (2 : ℤ) ^ 16 ≤ z ∧ z < c0' + (2 : ℤ) ^ 16) then (0 : ℝ) else g z) :=
        hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
          (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
      have hsum_exc : Summable (fun z : ℤ => if z ∈ exc then g z else 0) :=
        summable_of_ne_finset_zero (s := exc) fun z hz => if_neg hz
      have hexc_le : (∑' z : ℤ, if z ∈ exc then g z else 0) ≤ 1 / (2 : ℝ) ^ P150 := by
        rw [tsum_eq_sum (s := exc) (fun z hz => if_neg hz)]
        have h1 : ∀ z ∈ exc, g z ≤ 1 / (2 * (2 : ℝ) ^ P150) := fun z hz => by
          simp only [exc, Finset.mem_insert, Finset.mem_singleton] at hz
          have habs : (65534 : ℝ) ≤ |(z : ℝ) - c| := by
            rcases hz with rfl | rfl
            · exact (show (65534 : ℝ) ≤ -(((c0 - (2 : ℤ) ^ 16 - 1 : ℤ) : ℝ) - c) by push_cast; linarith).trans (neg_le_abs _)
            · exact (show (65534 : ℝ) ≤ (((c0 + (2 : ℤ) ^ 16 : ℤ) : ℝ) - c) by push_cast; linarith).trans (le_abs_self _)
          have hE : (155 : ℝ) ≤ Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2 := by
            have hsq : (65534 : ℝ) ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by
              have := mul_self_le_mul_self (by norm_num) habs; rw [← sq, ← sq, sq_abs] at this; exact this
            have hσ2 : σ ^ 2 ≤ 9300 ^ 2 := by nlinarith
            calc (155 : ℝ) ≤ (314 / 100 : ℝ) * (65534 : ℝ) ^ 2 / 9300 ^ 2 := by norm_num
              _ ≤ Real.pi * ((z : ℝ) - c) ^ 2 / 9300 ^ 2 :=
                  div_le_div_of_nonneg_right (mul_le_mul hpi_lo.le hsq (by norm_num) Real.pi_pos.le) (by norm_num)
              _ ≤ Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2 :=
                  div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (sq_pos_of_pos hσ_pos) hσ2
          have hexp155 : Real.exp (-155) ≤ 1 / (2 * (2 : ℝ) ^ P150) := by
            have h600 := exp_neg_155_mul_600_le h150
            rw [le_div_iff₀ (mul_pos (by norm_num) hP150)]
            rw [le_div_iff₀ hP150] at h600
            have h2le : Real.exp (-155) * (2 * (2 : ℝ) ^ P150) ≤ Real.exp (-155) * 600 * (2 : ℝ) ^ P150 := by
              have h2600 : (2 : ℝ) ≤ 600 := by norm_num
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2600 hP150.le) (Real.exp_pos (-155)).le
              linarith [show Real.exp (-155) * (600 * (2 : ℝ) ^ P150) = Real.exp (-155) * 600 * (2 : ℝ) ^ P150 by ring]
            linarith
          have hgz : g z ≤ Real.exp (-155) := by
            dsimp only [g]; apply Real.exp_le_exp.mpr
            linarith [show -Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2 = -(Real.pi * ((z : ℝ) - c) ^ 2 / σ ^ 2) by ring]
          exact hgz.trans hexp155
        calc ∑ z ∈ exc, (if z ∈ exc then g z else 0)
            ≤ ∑ _z ∈ exc, (1 / (2 * (2 : ℝ) ^ P150)) := Finset.sum_le_sum fun z hz => by rw [if_pos hz]; exact h1 z hz
          _ = (exc.card : ℝ) * (1 / (2 * (2 : ℝ) ^ P150)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / (2 * (2 : ℝ) ^ P150)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) (by positivity)
          _ = 1 / (2 : ℝ) ^ P150 := by field_simp [hP150.ne']
      calc (∑' z : ℤ, if inWin z then (0 : ℝ) else g z)
          ≤ ∑' z : ℤ, ((if (c0' - (2 : ℤ) ^ 16 ≤ z ∧ z < c0' + (2 : ℤ) ^ 16) then (0 : ℝ) else g z) +
              (if z ∈ exc then g z else 0)) := Summable.tsum_le_tsum hpt_out hsum_out (hsum_gw.add hsum_exc)
        _ = (∑' z : ℤ, if (c0' - (2 : ℤ) ^ 16 ≤ z ∧ z < c0' + (2 : ℤ) ^ 16) then (0 : ℝ) else g z) +
            (∑' z : ℤ, if z ∈ exc then g z else 0) := hsum_gw.tsum_add hsum_exc
        _ ≤ 1 / (2 : ℝ) ^ P150 + 1 / (2 : ℝ) ^ P150 := add_le_add hgw hexc_le
        _ = 2 / (2 : ℝ) ^ P150 := by ring
    have hin_le : (∑' z : ℤ, if (inWin z ∧ ¬ act z) then g z else 0) ≤ (2 : ℝ) ^ 17 * (2 / (2 : ℝ) ^ P159) := by
      let winSet : Finset ℤ := (Finset.range (2 ^ AS18_KLEIN_B)).image (fun k : Nat => c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))
      rw [tsum_eq_sum (s := winSet) (fun z hz => by
        rw [if_neg]; rintro ⟨hw, _⟩; apply hz; rw [Finset.mem_image]; dsimp only [inWin] at hw
        exact ⟨(z - c0 + 2 ^ 16).toNat, Finset.mem_range.mpr (by unfold AS18_KLEIN_B; omega), by unfold AS18_KLEIN_B; omega⟩)]
      have hpt_in : ∀ z ∈ winSet, (if (inWin z ∧ ¬ act z) then g z else 0) ≤ 2 / (2 : ℝ) ^ P159 := fun z hz => by
        split_ifs with hcond
        · rcases hcond with ⟨_, hna⟩
          rw [Finset.mem_image] at hz; obtain ⟨k, hk, rfl⟩ := hz; rw [Finset.mem_range] at hk
          have hth0 : thresh k = 0 := by by_contra hne; exact hna ⟨k, hk, rfl, Nat.pos_of_ne_zero hne⟩
          set dx := (((k : Int) - (2 ^ (AS18_KLEIN_B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs
          set xq := (dx * dx * pi_sig2) / 2 ^ 128
          have hexp_app := exp192Raw_approx xq
          have hth_eq : thresh k = exp192Raw xq := rfl
          rw [← hth_eq, hth0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _), ← h192, ← h159] at hexp_app
          have hpow64 : (2 : ℝ) ^ P64 * (2 : ℝ) ^ P64 = (2 : ℝ) ^ P128 := by rw [← pow_add, show P64 + P64 = P128 by omega]
          set c_app : ℝ := (c0 : ℝ) + (f : ℝ) / (2 : ℝ) ^ P64
          set zR : ℝ := ((c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ) : ℤ) : ℝ)
          have hdx_eq : (dx : ℝ) / (2 : ℝ) ^ P64 = |zR - c_app| := by
            have hint : ((dx : Int) : ℝ) = |((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)| := by
              dsimp only [dx]; rw [Int.natCast_natAbs, Int.cast_abs, h64]
              simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
            rw [← Int.cast_natCast (R := ℝ), hint]
            rw [show |((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)| / (2 : ℝ) ^ P64 =
                |(((k : ℝ) - (2 ^ (AS18_KLEIN_B - 1) : ℝ)) * (2 : ℝ) ^ P64 - (f : ℝ)) / (2 : ℝ) ^ P64| by
              rw [abs_div, abs_of_pos hP64]]
            congr 1; dsimp only [zR, c_app]; push_cast; field_simp [hP64.ne']; ring
          have hdm : xq * 2 ^ P128 ≤ dx * dx * pi_sig2 := by dsimp only [xq]; rw [h128]; exact Nat.div_mul_le_self _ _
          have hz_capp_le : |zR - c_app| ≤ 65537 := by
            have hk' : (k : ℝ) ≤ 131072 := by unfold AS18_KLEIN_B at hk; exact_mod_cast hk.le
            have heq : zR - c_app = (k : ℝ) - 65536 - (f : ℝ) / (2 : ℝ) ^ P64 := by
              dsimp only [zR, c_app]; unfold AS18_KLEIN_B; push_cast; ring
            rw [heq, abs_le]; constructor <;> linarith only [hk', hf_lo, hf_hi, Nat.cast_nonneg (α := ℝ) k]
          have hz_c_le : |zR - c| ≤ 65538 := by
            have htri := abs_add_le (zR - c_app) (c_app - c); simp only [sub_add_sub_cancel] at htri; linarith
          have hpi_s2_le1 : Real.pi / σ ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hσ_pos)]; nlinarith
          have hdiff_E : (xq : ℝ) / (2 : ℝ) ^ P192 - Real.pi * (zR - c) ^ 2 / σ ^ 2 ≤ 1 / 2 := by
            have hxq_lo : (xq : ℝ) / (2 : ℝ) ^ P192 ≤ (zR - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192) := by
              have hc1 : ((xq * 2 ^ P128 : Nat) : ℝ) ≤ ((dx * dx * pi_sig2 : Nat) : ℝ) := Nat.cast_le.mpr hdm
              simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc1
              have hprod_eq : (zR - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192) =
                  ((dx : ℝ) * (dx : ℝ) * (pi_sig2 : ℝ)) / ((2 : ℝ) ^ P128 * (2 : ℝ) ^ P192) := by
                rw [← sq_abs, ← hdx_eq, div_pow, sq, sq, hpow64]; field_simp [hP128.ne', hP192.ne']
              rw [hprod_eq, div_le_div_iff₀ hP192 (mul_pos hP128 hP192)]
              have := mul_le_mul_of_nonneg_right hc1 hP192.le; linarith
            have hb1 : (zR - c_app) ^ 2 * ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192 - Real.pi / σ ^ 2) ≤ 1 / 4 := by
              have h1 : |(pi_sig2 : ℝ) / (2 : ℝ) ^ P192 - Real.pi / σ ^ 2| ≤ 1 / (2 : ℝ) ^ P165 := by
                have := mul_le_mul_of_nonneg_left hpi_s2_le1 (one_div_nonneg.mpr hP165.le); linarith
              have h2 : (zR - c_app) ^ 2 ≤ 65537 ^ 2 := by
                have := mul_self_le_mul_self (abs_nonneg _) hz_capp_le; rw [← sq, ← sq, sq_abs] at this; exact this
              have h3 : (65537 : ℝ) ^ 2 / (2 : ℝ) ^ P165 ≤ 1 / 4 := by
                have h40 : (4 * 65537 ^ 2 : ℝ) ≤ (2 : ℝ) ^ P165 := two_pow_ge_const (m := 36) (by omega) (by norm_num)
                rw [div_le_div_iff₀ hP165 (by norm_num)]; linarith
              have h5 := mul_le_mul_of_nonneg_left (le_abs_self ((pi_sig2 : ℝ) / (2 : ℝ) ^ P192 - Real.pi / σ ^ 2)) (sq_nonneg (zR - c_app))
              have h6 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
              linarith [show (65537 : ℝ) ^ 2 * (1 / (2 : ℝ) ^ P165) = (65537 : ℝ) ^ 2 / (2 : ℝ) ^ P165 by ring]
            have hb2 : ((zR - c_app) ^ 2 - (zR - c) ^ 2) * (Real.pi / σ ^ 2) ≤ 1 / 4 := by
              have hdiff : |(zR - c_app) ^ 2 - (zR - c) ^ 2| ≤ 1 / 4 := by
                have heq : (zR - c_app) ^ 2 - (zR - c) ^ 2 = (c - c_app) * ((zR - c_app) + (zR - c)) := by ring
                rw [heq, abs_mul, abs_sub_comm]
                have hsum : |(zR - c_app) + (zR - c)| ≤ 131075 := by linarith [abs_add_le (zR - c_app) (zR - c)]
                have h1 := mul_le_mul hc_err hsum (abs_nonneg _) (by positivity)
                have h20 : (4 * (101 / 100 : ℝ) * 131075) ≤ (2 : ℝ) ^ P64 := two_pow_ge_const (m := 20) (by omega) (by norm_num)
                have h2 : ((101 / 100 : ℝ) / (2 : ℝ) ^ P64) * 131075 ≤ 1 / 4 := by
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ hP64 (by norm_num)]; linarith
                exact h1.trans h2
              have h3 := mul_le_mul (le_abs_self ((zR - c_app) ^ 2 - (zR - c) ^ 2)) hpi_s2_le1 (by positivity) (abs_nonneg _)
              linarith
            have hEq : Real.pi * (zR - c) ^ 2 / σ ^ 2 = (zR - c) ^ 2 * (Real.pi / σ ^ 2) := by ring
            rw [hEq]; linarith
          have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have h1 := Real.exp_one_lt_d9
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have hgz_le : g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ)) ≤
              Real.exp (1 / 2 : ℝ) * Real.exp (-(xq : ℝ) / (2 : ℝ) ^ P192) := by
            dsimp only [g]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have h1 : -(xq : ℝ) / (2 : ℝ) ^ P192 = -((xq : ℝ) / (2 : ℝ) ^ P192) := by ring
            have h2 : -Real.pi * (zR - c) ^ 2 / σ ^ 2 = -(Real.pi * (zR - c) ^ 2 / σ ^ 2) := by ring
            linarith
          have h2 := mul_le_mul hexp_half hexp_app (Real.exp_pos _).le (by norm_num)
          linarith [show (2 : ℝ) * (1 / (2 : ℝ) ^ P159) = 2 / (2 : ℝ) ^ P159 by ring]
        · exact div_nonneg (by norm_num) hP159.le
      calc ∑ z ∈ winSet, (if (inWin z ∧ ¬ act z) then g z else 0)
          ≤ ∑ _z ∈ winSet, (2 / (2 : ℝ) ^ P159) := Finset.sum_le_sum hpt_in
        _ = (winSet.card : ℝ) * (2 / (2 : ℝ) ^ P159) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ 17 * (2 / (2 : ℝ) ^ P159) := by
            have hcard : winSet.card ≤ 2 ^ 17 := Finset.card_image_le.trans (by simp [AS18_KLEIN_B])
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg (by norm_num) hP159.le)
    have hcomb_tail : 2 / (2 : ℝ) ^ P150 + (2 : ℝ) ^ 17 * (2 / (2 : ℝ) ^ P159) ≤ δ_tail := by
      dsimp only [δ_tail]
      have h1 : 2 / (2 : ℝ) ^ P150 ≤ 1 / (2 : ℝ) ^ P141 := by
        have hp : (2 : ℝ) ^ P150 = (2 : ℝ) ^ P141 * (2 : ℝ) ^ 9 := by rw [← pow_add, show P141 + 9 = P150 by omega]
        rw [hp, div_le_div_iff₀ (mul_pos hP141 (two_pow_pos_s 9)) hP141]
        have := mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 9) hP141.le; linarith
      have h2 : (2 : ℝ) ^ 17 * (2 / (2 : ℝ) ^ P159) = 1 / (2 : ℝ) ^ P141 := by
        have hp : (2 : ℝ) ^ P159 = (2 : ℝ) ^ P141 * (2 : ℝ) ^ 18 := by rw [← pow_add, show P141 + 18 = P159 by omega]
        have h18 : (2 : ℝ) ^ 17 * 2 = (2 : ℝ) ^ 18 := by norm_num
        rw [hp, mul_div_assoc', h18]; field_simp [hP141.ne', (two_pow_pos_s 18).ne']
      have h3 : (1 / (2 : ℝ) ^ P141) + (1 / (2 : ℝ) ^ P141) = 1 / (2 : ℝ) ^ P140 := by
        rw [show P141 = P140 + 1 by omega, pow_succ]; ring
      linarith
    calc (∑' z : ℤ, if act z then (0 : ℝ) else g z)
        ≤ ∑' z : ℤ, ((if inWin z then (0 : ℝ) else g z) + (if (inWin z ∧ ¬ act z) then g z else 0)) :=
          Summable.tsum_le_tsum hsplit_pt hsum_act (hsum_out.add hsum_in)
      _ = (∑' z : ℤ, if inWin z then (0 : ℝ) else g z) + (∑' z : ℤ, if (inWin z ∧ ¬ act z) then g z else 0) :=
          hsum_out.tsum_add hsum_in
      _ ≤ 2 / (2 : ℝ) ^ P150 + (2 : ℝ) ^ 17 * (2 / (2 : ℝ) ^ P159) := add_le_add hout_le hin_le
      _ ≤ δ_tail := hcomb_tail
  -- Step 3: Total weight error `|W - Z| ≤ (8 / 2^P64) * Z`
  set δ_W : ℝ := 8 / (2 : ℝ) ^ P64
  set W : ℝ := ∑ k ∈ Finset.range (2 ^ AS18_KLEIN_B), (thresh k : ℝ) / (2 : ℝ) ^ P192
  have hW_err : |W - Z| ≤ δ_W * Z := by
    let act : ℤ → Prop := fun z => ∃ k : Nat, k < 2 ^ AS18_KLEIN_B ∧
      c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ) = z ∧ 0 < thresh k
    let actK : Finset Nat := (Finset.range (2 ^ AS18_KLEIN_B)).filter (fun k => 0 < thresh k)
    let actZ : Finset ℤ := actK.image (fun k : Nat => c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))
    have hW_act : W = ∑ k ∈ actK, (thresh k : ℝ) / (2 : ℝ) ^ P192 := by
      dsimp only [W, actK]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h0 : 0 < thresh k
      · rw [if_pos h0]
      · rw [if_neg h0, show thresh k = 0 by omega]; simp
    have hZ_split : Z = (∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))) +
        (∑' z : ℤ, if act z then (0 : ℝ) else g z) := by
      have hsum1 : Summable (fun z : ℤ => if act z then g z else 0) :=
        hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
          (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
      have hsum2 : Summable (fun z : ℤ => if act z then (0 : ℝ) else g z) :=
        hg_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])
          (fun z => by split_ifs <;> [exact (hg_pos z).le; exact le_rfl])
      have hadd : Z = (∑' z : ℤ, if act z then g z else 0) + (∑' z : ℤ, if act z then (0 : ℝ) else g z) := by
        rw [← hsum1.tsum_add hsum2]; exact tsum_congr fun z => by by_cases h : act z <;> simp [h]
      rw [hadd]; refine congrArg (· + _) ?_
      have hts : (∑' z : ℤ, if act z then g z else 0) = ∑ z ∈ actZ, if act z then g z else 0 :=
        tsum_eq_sum fun z hz => by
          rw [if_neg]; rintro ⟨k, hk, rfl, hpos⟩; apply hz
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpos⟩, rfl⟩
      rw [hts]
      have hcongr : ∑ z ∈ actZ, (if act z then g z else 0) = ∑ z ∈ actZ, g z :=
        Finset.sum_congr rfl fun z hz => by
          rw [if_pos]; rw [Finset.mem_image] at hz; obtain ⟨k, hk, rfl⟩ := hz
          rw [Finset.mem_filter, Finset.mem_range] at hk; exact ⟨k, hk.1, rfl, hk.2⟩
      rw [hcongr, Finset.sum_image (fun a _ b _ h => by omega)]
    have hact_sum_le : ∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ)) ≤ Z := by
      have hnn : 0 ≤ ∑' z : ℤ, if act z then (0 : ℝ) else g z :=
        tsum_nonneg fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le]
      linarith only [hZ_split, hnn]
    have hdiff_act : |W - ∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))| ≤
        δ_rel * Z + (2 : ℝ) ^ 17 * δ_add := by
      rw [hW_act, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ actK, ((thresh k : ℝ) / (2 : ℝ) ^ P192 - g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ)))|
          ≤ ∑ k ∈ actK, |(thresh k : ℝ) / (2 : ℝ) ^ P192 - g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ actK, (δ_rel * g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ)) + δ_add) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk; exact (hsupp_exp k hk.1 hk.2).1
        _ = δ_rel * (∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))) + (actK.card : ℝ) * δ_add := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ_rel * Z + (2 : ℝ) ^ 17 * δ_add := by
            have h1 := mul_le_mul_of_nonneg_left hact_sum_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 7) hP64.le)
            have hcard : actK.card ≤ 2 ^ 17 := (Finset.card_filter_le _ _).trans (by simp [AS18_KLEIN_B])
            have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (actK.card : ℝ) ≤ (2 : ℝ) ^ 17) (one_div_nonneg.mpr hP159.le)
            linarith only [h1, h2]
    have htri : |W - Z| ≤ |W - ∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))| +
        (∑' z : ℤ, if act z then (0 : ℝ) else g z) := by
      have h1 := abs_sub_le W (∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))) Z
      have h2 : |(∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))) - Z| =
          ∑' z : ℤ, if act z then (0 : ℝ) else g z := by
        rw [show (∑ k ∈ actK, g (c0 + (k : ℤ) - (2 ^ (AS18_KLEIN_B - 1) : ℤ))) - Z =
            -(∑' z : ℤ, if act z then (0 : ℝ) else g z) by linarith only [hZ_split], abs_neg,
            abs_of_nonneg (tsum_nonneg fun z => by split_ifs <;> [exact le_rfl; exact (hg_pos z).le])]
      linarith only [h1, h2]
    have htiny : (2 : ℝ) ^ 17 * δ_add + δ_tail ≤ (1 / (2 : ℝ) ^ P64) * Z := by
      have h1 : (2 : ℝ) ^ 17 * δ_add ≤ 1 / (2 : ℝ) ^ P142 := by
        dsimp only [δ_add]
        have hp : (2 : ℝ) ^ P159 = (2 : ℝ) ^ P142 * (2 : ℝ) ^ 17 := by rw [← pow_add, show P142 + 17 = P159 by omega]
        rw [hp, mul_div_assoc', mul_one]
        have heq : (2 : ℝ) ^ 17 / ((2 : ℝ) ^ P142 * (2 : ℝ) ^ 17) = 1 / (2 : ℝ) ^ P142 := by
          field_simp [hP142.ne', (two_pow_pos_s 17).ne']
        linarith
      have h2 : (1 / (2 : ℝ) ^ P142) + (1 / (2 : ℝ) ^ P140) ≤ 1 / (2 : ℝ) ^ P64 := by
        have ha : 1 / (2 : ℝ) ^ P142 ≤ 1 / (2 : ℝ) ^ P140 := one_div_two_pow_le_s (by omega)
        have hb : 2 / (2 : ℝ) ^ P140 ≤ 1 / (2 : ℝ) ^ P64 := by
          have hp : (2 : ℝ) ^ P140 = (2 : ℝ) ^ P64 * (2 : ℝ) ^ (P140 - P64) := by rw [← pow_add, show P64 + (P140 - P64) = P140 by omega]
          rw [hp, div_le_div_iff₀ (mul_pos hP64 (two_pow_pos_s (P140 - P64))) hP64]
          have h76 : (2 : ℝ) ≤ (2 : ℝ) ^ (P140 - P64) := two_pow_ge_const (m := 1) (by omega) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left h76 hP64.le
          linarith only [hmul]
        linarith only [ha, hb, show (1 / (2 : ℝ) ^ P140) + (1 / (2 : ℝ) ^ P140) = 2 / (2 : ℝ) ^ P140 by ring]
      have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Z by linarith only [hZ_bounds.1]) (one_div_nonneg.mpr hP64.le)
      dsimp only [δ_tail] at *; linarith only [h1, h2, h3]
    have hδW_eq : δ_W * Z = δ_rel * Z + (1 / (2 : ℝ) ^ P64) * Z := by dsimp only [δ_W, δ_rel]; ring
    have htail' : (∑' z : ℤ, if act z then (0 : ℝ) else g z) ≤ δ_tail := htail
    linarith
  -- Step 4: Apply `renyi2_sample1d_as18_finish`
  have hgc0_ge : Real.exp (-1) ≤ g c0 := by
    dsimp only [g]; apply Real.exp_le_exp.mpr
    have habs : |((c0 : ℝ) - c)| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hc_lo_1, hc_hi_1]
    have hsq : ((c0 : ℝ) - c) ^ 2 ≤ 4 := by
      have := mul_self_le_mul_self (abs_nonneg _) habs; rw [← sq, sq_abs] at this; linarith only [this]
    have hdiv : Real.pi * ((c0 : ℝ) - c) ^ 2 / σ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hσ_pos)]; nlinarith only [hpi_hi, hsq, hσ_lo]
    linarith only [hdiv, show -Real.pi * ((c0 : ℝ) - c) ^ 2 / σ ^ 2 = -(Real.pi * ((c0 : ℝ) - c) ^ 2 / σ ^ 2) by ring]
  exact renyi2_sample1d_as18_finish rfl rfl h64 h116 h117 h128 h140 h159 h176 h192 h201
    thresh g hg_pos hg_sum (fun k _ => s1dThresh_le _ _ _ k)
    ⟨by linarith only [hZ_bounds.1], hZ_bounds.2⟩ hgc0_ge hsupp_exp hW_err htail

-- =====================================================================
-- 3. Full Klein Sampler Rényi-2 Bound (`≤ 1 + 1 / 2^109`)
-- =====================================================================

private theorem rv64KleinSample_renyi2_le_gen
    {P64 P69 P109 P115 P116 P165 P166 P190 P192 P251 P320 P384 P512 P550 : Nat}
    (h64 : P64 = 64) (h69 : P69 = 69) (h109 : P109 = 109) (h115 : P115 = 115) (h116 : P116 = 116)
    (h165 : P165 = 165) (h166 : P166 = 166) (h190 : P190 = 190) (h192 : P192 = 192)
    (h251 : P251 = 251) (h320 : P320 = 320) (h384 : P384 = FP_P) (h512 : P512 = 512) (h550 : P550 = 550)
    {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hm'2 : 2 ≤ oracleTrim D pos m)
    (hD_ub : ∀ j < k, (D j : ℝ) ≤ (2 : ℝ) ^ P550)
    (l : Nat) (hl : l < AS18_ORACLE_LADDERS) :
    let m' := oracleTrim D pos m
    let hstop' : pos + m' ≤ k := by have := oracleTrim_le D pos m; omega
    let dmax := oracleDMax D pos m'
    let pi_l := Nat.iterate oracleScalePi l (oracleInitPi dmax)
    let s_l := Real.sqrt (Real.pi * (2 : ℝ) ^ P192 / (pi_l : ℝ))
    let R := projBlockMat B pos m' hstop'
    let Z_L := ∑' x : Fin m' → Int, gaussRhoR R s_l x
    0 < s_l ∧
    Summable (fun x : Fin m' → Int =>
      compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 / (gaussRhoR R s_l x / Z_L)) ∧
    (∑' x : Fin m' → Int,
      compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 / (gaussRhoR R s_l x / Z_L)) ≤
      1 + 1 / (2 : ℝ) ^ P109 := by
  intro m' hstop' dmax pi_l s_l R Z_L
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hm'44 : m' ≤ 44 := by unfold AS18_BETA at hm; omega
  have hP64 : (0 : ℝ) < (2 : ℝ) ^ P64 := two_pow_pos_s P64
  have hP109 : (0 : ℝ) < (2 : ℝ) ^ P109 := two_pow_pos_s P109
  have hP115 : (0 : ℝ) < (2 : ℝ) ^ P115 := two_pow_pos_s P115
  have hP116 : (0 : ℝ) < (2 : ℝ) ^ P116 := two_pow_pos_s P116
  have hP165 : (0 : ℝ) < (2 : ℝ) ^ P165 := two_pow_pos_s P165
  have hP166 : (0 : ℝ) < (2 : ℝ) ^ P166 := two_pow_pos_s P166
  have hP190 : (0 : ℝ) < (2 : ℝ) ^ P190 := two_pow_pos_s P190
  have hP192 : (0 : ℝ) < (2 : ℝ) ^ P192 := two_pow_pos_s P192
  have hP320 : (0 : ℝ) < (2 : ℝ) ^ P320 := two_pow_pos_s P320
  have hP384 : (0 : ℝ) < (2 : ℝ) ^ P384 := two_pow_pos_s P384
  have hP512 : (0 : ℝ) < (2 : ℝ) ^ P512 := two_pow_pos_s P512
  obtain ⟨hdmax_pos, _⟩ := oracleDMax_bounds hk inv hm hstop hm'2
  have hdmax_ge : ∀ u < m', D (pos + u) ≤ dmax := fun u hu => oracleDMaxLoop_ge D pos m' (D pos) u hu
  obtain ⟨uM, huM, hdM⟩ := oracleDMax_mem D pos m' (by omega)
  have hdmax_ub : (dmax : ℝ) ≤ (2 : ℝ) ^ P550 := by
    have : dmax = D (pos + uM) := hdM; rw [this]; exact hD_ub (pos + uM) (by omega)
  have hd_pos : (0 : ℝ) < (dmax : ℝ) := by exact_mod_cast hdmax_pos
  have hd_toNat : ((dmax.toNat : Nat) : ℝ) = (dmax : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdmax_pos.le
  set dQ : ℝ := (dmax : ℝ) / (2 : ℝ) ^ P384
  have hdQ_pos : 0 < dQ := div_pos hd_pos hP384
  set pi0 := oracleInitPi dmax
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hW64_val : (AS18_PI81_W64 : ℝ) = 715458711908851584 := by
    unfold AS18_PI81_W64 AS18_PI81_HI AS18_PI81_LO; norm_num
  have hpow576 : (2 : ℝ) ^ P64 * (2 : ℝ) ^ P512 = (2 : ℝ) ^ P192 * (2 : ℝ) ^ P384 := by
    rw [← pow_add, ← pow_add, show P64 + P512 = P192 + P384 by unfold FP_P at h384; omega]
  have hpi0_div_le : (pi0 : ℝ) ≤ (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) := by
    rw [le_div_iff₀ hd_pos, ← hd_toNat]
    have h1 : pi0 * dmax.toNat ≤ AS18_PI81_W64 * 2 ^ P512 := by rw [h512]; exact Nat.div_mul_le_self _ _
    have h2 : ((pi0 * dmax.toNat : Nat) : ℝ) ≤ ((AS18_PI81_W64 * 2 ^ P512 : Nat) : ℝ) := Nat.cast_le.mpr h1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
  have hpi0_div_ge : (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) - 1 ≤ (pi0 : ℝ) := by
    have hlt : AS18_PI81_W64 * 2 ^ P512 < (pi0 + 1) * dmax.toNat := by
      have hd_nat : 0 < dmax.toNat := by change 0 < dmax at hdmax_pos; omega
      have hdiv := Nat.div_add_mod (AS18_PI81_W64 * 2 ^ P512) dmax.toNat
      have hpi0_eq : pi0 = (AS18_PI81_W64 * 2 ^ P512) / dmax.toNat := by rw [h512]; rfl
      have hmod := Nat.mod_lt (AS18_PI81_W64 * 2 ^ P512) hd_nat
      rw [← hpi0_eq, Nat.mul_comm dmax.toNat pi0] at hdiv
      have hmul : (pi0 + 1) * dmax.toNat = pi0 * dmax.toNat + dmax.toNat := by ring
      omega
    have h2 : ((AS18_PI81_W64 * 2 ^ P512 : Nat) : ℝ) ≤ (((pi0 + 1) * dmax.toNat : Nat) : ℝ) := Nat.cast_le.mpr hlt.le
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hd_toNat] at h2
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith
  have hpi0_ge20 : (2 : ℝ) ^ 20 ≤ (pi0 : ℝ) := by
    have hW64_lo : (2 : ℝ) ^ 59 ≤ (AS18_PI81_W64 : ℝ) := by rw [hW64_val]; norm_num
    have hrat : (2 : ℝ) ^ 21 ≤ (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hpow : (2 : ℝ) ^ 21 * (2 : ℝ) ^ P550 = (2 : ℝ) ^ 59 * (2 : ℝ) ^ P512 := by
        rw [← pow_add, ← pow_add, show 21 + P550 = 59 + P512 by omega]
      exact ((mul_le_mul_of_nonneg_left hdmax_ub (by norm_num)).trans_eq hpow).trans
        (mul_le_mul_of_nonneg_right hW64_lo hP512.le)
    linarith [show (2 : ℝ) ^ 20 + 1 ≤ (2 : ℝ) ^ 21 by norm_num]
  have hpi0_bnds : (Real.pi * (2 : ℝ) ^ P192) / (82 * dQ) ≤ (pi0 : ℝ) ∧
      (pi0 : ℝ) ≤ (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by
    have hW_lo : (Real.pi / (163 / 2 : ℝ)) * (2 : ℝ) ^ P64 ≤ (AS18_PI81_W64 : ℝ) := by
      rw [hW64_val, h64]
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi_hi.le (by norm_num : (0 : ℝ) ≤ 163 / 2)) (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 64)
      linarith [show (315 / 100 / (163 / 2 : ℝ)) * (2 : ℝ) ^ 64 ≤ 715458711908851584 by norm_num]
    have hW_hi : (AS18_PI81_W64 : ℝ) ≤ (Real.pi / 80) * (2 : ℝ) ^ P64 := by
      rw [hW64_val, h64]
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi_lo.le (by norm_num : (0 : ℝ) ≤ 80)) (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 64)
      linarith [show (715458711908851584 : ℝ) ≤ (314 / 100 / 80 : ℝ) * (2 : ℝ) ^ 64 by norm_num]
    have hupper : (pi0 : ℝ) ≤ (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by
      have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW_hi hP512.le) hd_pos.le
      have hb : ((Real.pi / 80) * (2 : ℝ) ^ P64) * (2 : ℝ) ^ P512 / (dmax : ℝ) = (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by
        dsimp only [dQ]; rw [mul_assoc (Real.pi / 80), hpow576]; field_simp [hd_pos.ne', hP384.ne']
      linarith
    refine ⟨?_, hupper⟩
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW_lo hP512.le) hd_pos.le
    have heq : ((Real.pi / (163 / 2 : ℝ)) * (2 : ℝ) ^ P64) * (2 : ℝ) ^ P512 / (dmax : ℝ) =
        (Real.pi * (2 : ℝ) ^ P192) / ((163 / 2 : ℝ) * dQ) := by
      dsimp only [dQ]; rw [mul_assoc (Real.pi / (163 / 2 : ℝ)), hpow576]; field_simp [hd_pos.ne', hP384.ne']
    rw [heq] at h1
    have hM : (2 : ℝ) ^ 20 ≤ (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := hpi0_ge20.trans hupper
    have hdiff : (Real.pi * (2 : ℝ) ^ P192) / ((163 / 2 : ℝ) * dQ) - (Real.pi * (2 : ℝ) ^ P192) / (82 * dQ) =
        (80 / (163 * 82) : ℝ) * ((Real.pi * (2 : ℝ) ^ P192) / (80 * dQ)) := by field_simp [hdQ_pos.ne']; ring
    have h1_le : (1 : ℝ) ≤ (80 / (163 * 82) : ℝ) * (2 : ℝ) ^ 20 := by norm_num
    have h2 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 80 / (163 * 82))
    linarith
  have hpi_l_bnds : (pi0 : ℝ) ≤ (pi_l : ℝ) ∧ (pi_l : ℝ) ≤ (169 / 100 : ℝ) * (pi0 : ℝ) := by
    have hstep : ∀ p : Nat, (2 : ℝ) ^ 20 ≤ (p : ℝ) →
        (p : ℝ) ≤ (oracleScalePi p : ℝ) ∧ (oracleScalePi p : ℝ) ≤ (4871 / 4096 : ℝ) * (p : ℝ) := by
      intro p _; unfold oracleScalePi; constructor
      · exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr (Nat.mul_le_mul_left p (by decide))
      · have h2 : (((p * 4871 / 4096) * 4096 : Nat) : ℝ) ≤ ((p * 4871 : Nat) : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
        push_cast at h2; linarith
    have hs1 := hstep pi0 hpi0_ge20
    have hs2 := hstep (oracleScalePi pi0) (hpi0_ge20.trans hs1.1)
    have hs3 := hstep (oracleScalePi (oracleScalePi pi0)) (hpi0_ge20.trans (hs1.1.trans hs2.1))
    dsimp only [pi_l]
    have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold AS18_ORACLE_LADDERS at hl; omega
    rcases hl4 with rfl | rfl | rfl | rfl
    · simp only [Function.iterate_zero, id_eq]; exact ⟨le_rfl, by linarith only [hpi0_ge20]⟩
    · simp only [Function.iterate_one]; exact ⟨hs1.1, by linarith only [hs1.2, hpi0_ge20]⟩
    · simp only [Function.iterate_succ_apply', Function.iterate_one]
      refine ⟨hs1.1.trans hs2.1, ?_⟩
      have h2 := hs2.2.trans (mul_le_mul_of_nonneg_left hs1.2 (by norm_num))
      have h3 : (4871 / 4096 : ℝ) * ((4871 / 4096 : ℝ) * (pi0 : ℝ)) ≤ (169 / 100 : ℝ) * (pi0 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hpi0_ge20])
      exact h2.trans h3
    · simp only [Function.iterate_succ_apply', Function.iterate_one]
      refine ⟨(hs1.1.trans hs2.1).trans hs3.1, ?_⟩
      have h2 := hs2.2.trans (mul_le_mul_of_nonneg_left hs1.2 (by norm_num))
      have h3 := hs3.2.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have h4 : (4871 / 4096 : ℝ) * ((4871 / 4096 : ℝ) * ((4871 / 4096 : ℝ) * (pi0 : ℝ))) ≤ (169 / 100 : ℝ) * (pi0 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hpi0_ge20])
      exact h3.trans h4
  have hpi_l_pos : (0 : ℝ) < (pi_l : ℝ) := lt_of_lt_of_le (by positivity) (hpi0_ge20.trans hpi_l_bnds.1)
  have hs_l_pos : 0 < s_l := Real.sqrt_pos.mpr (div_pos (mul_pos Real.pi_pos hP192) hpi_l_pos)
  have hs_l_sq : s_l ^ 2 = Real.pi * (2 : ℝ) ^ P192 / (pi_l : ℝ) := Real.sq_sqrt (div_nonneg (mul_pos Real.pi_pos hP192).le hpi_l_pos.le)
  have hs_l_bnds : (47 * dQ) ≤ s_l ^ 2 ∧ s_l ^ 2 ≤ (82 * dQ) := by
    rw [hs_l_sq]; constructor
    · rw [le_div_iff₀ hpi_l_pos]
      have h1 := hpi_l_bnds.2.trans (mul_le_mul_of_nonneg_left hpi0_bnds.2 (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 47 * dQ)
      have h3 : 47 * dQ * ((169 / 100 : ℝ) * (Real.pi * (2 : ℝ) ^ P192 / (80 * dQ))) =
          (47 * 169 / 8000 : ℝ) * (Real.pi * (2 : ℝ) ^ P192) := by field_simp [hdQ_pos.ne']; ring
      have h4 := mul_le_mul_of_nonneg_right (by norm_num : (47 * 169 / 8000 : ℝ) ≤ 1) (mul_pos Real.pi_pos hP192).le
      linarith
    · rw [div_le_iff₀ hpi_l_pos]
      have h2 := mul_le_mul_of_nonneg_left (hpi0_bnds.1.trans hpi_l_bnds.1) (by positivity : 0 ≤ 82 * dQ)
      have h3 : 82 * dQ * (Real.pi * (2 : ℝ) ^ P192 / (82 * dQ)) = Real.pi * (2 : ℝ) ^ P192 := by field_simp [hdQ_pos.ne']
      linarith
  let σ_u : Nat → ℝ := fun u => if hu : u < m' then s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ) else 1
  let c_u : Nat → (Fin m' → Int) → ℝ := fun u cur =>
    if hu : u < m' then
      - ∑ w : Fin m', if u < w.val then
        (cur w : ℝ) * (gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega) : ℝ) else 0
    else 0
  let q1d : Nat → (Fin m' → Int) → Int → ℝ := fun u cur z =>
    Real.exp (-Real.pi * ((z : ℝ) - c_u u cur) ^ 2 / (σ_u u) ^ 2) / gauss1dMass (σ_u u) (c_u u cur)
  have h192_le_2000 : 1 / (2 : ℝ) ^ P192 ≤ 1 / 2000 := by
    have : (2000 : ℝ) ≤ (2 : ℝ) ^ P192 := two_pow_ge_const (m := 11) (by omega) (by norm_num)
    rw [div_le_div_iff₀ hP192 (by norm_num)]; linarith
  have hσ_u_bnds : ∀ u (hu : u < m'), (68 / 10 : ℝ) ≤ σ_u u ∧ σ_u u ≤ 9300 := by
    intro u hu
    have hσeq : σ_u u = s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ) := dif_pos hu
    rw [hσeq]
    have hgs_pos : (0 : ℝ) < (gsSqQ B (pos + u) (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet (pos + u) (by omega)).2.1
    obtain ⟨hDu_lo, _, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos + u < k)
    have hDu_le_dmax : (D (pos + u) : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hdmax_ge u hu
    have hgs_le_dQ : (gsSqQ B (pos + u) (by omega) : ℝ) ≤ (1001 / 1000 : ℝ) * dQ := by
      have h2 : (D (pos + u) : ℝ) / (2 : ℝ) ^ P384 ≤ dQ := div_le_div_of_nonneg_right hDu_le_dmax hP384.le
      have h3 : (1999 / 2000 : ℝ) * (gsSqQ B (pos + u) (by omega) : ℝ) ≤ dQ := by nlinarith
      nlinarith
    have hgs_ge_dQ : dQ / (2 : ℝ) ^ 20 ≤ (gsSqQ B (pos + u) (by omega) : ℝ) := by
      obtain ⟨_, hDM_hi, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos + uM < k)
      have hgs_uM_pos : (0 : ℝ) < (gsSqQ B (pos + uM) (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet (pos + uM) (by omega)).2.1
      have hdQ_le : dQ ≤ 2 * (gsSqQ B (pos + uM) (by omega) : ℝ) := by
        dsimp only [dQ]; rw [show dmax = D (pos + uM) from hdM]; nlinarith
      have hrat : (gsSqQ B (pos + uM) (by omega) : ℝ) ≤ (2 : ℝ) ^ 19 * (gsSqQ B (pos + u) (by omega) : ℝ) := by
        exact_mod_cast oracleTrim_gsSqQ_ratio hk inv hm hstop hm'2 u uM hu huM
      rw [div_le_iff₀ (by norm_num)]
      have h20 : (2 : ℝ) * (2 : ℝ) ^ 19 = (2 : ℝ) ^ 20 := by norm_num
      nlinarith
    have hsq_lo : (68 / 10 : ℝ) ^ 2 ≤ (s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ)) ^ 2 := by
      rw [div_pow s_l, Real.sq_sqrt hgs_pos.le, le_div_iff₀ hgs_pos]; nlinarith only [hs_l_bnds.1, hgs_le_dQ, hdQ_pos]
    have hsq_hi : (s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ)) ^ 2 ≤ 9300 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hgs_pos.le, div_le_iff₀ hgs_pos]
      have hnum : (82 : ℝ) * (2 : ℝ) ^ 20 ≤ 9300 ^ 2 := by norm_num
      have h1 : 82 * dQ ≤ 9300 ^ 2 * (dQ / (2 : ℝ) ^ 20) := by
        rw [show 9300 ^ 2 * (dQ / (2 : ℝ) ^ 20) = (9300 ^ 2 / (2 : ℝ) ^ 20) * dQ by ring]
        refine mul_le_mul_of_nonneg_right ?_ hdQ_pos.le; rw [le_div_iff₀ (by norm_num)]; linarith
      have h2 := mul_le_mul_of_nonneg_left hgs_ge_dQ (by norm_num : (0 : ℝ) ≤ 9300 ^ 2)
      linarith [hs_l_bnds.2]
    have hpos_div : 0 ≤ s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ) := div_nonneg hs_l_pos.le (Real.sqrt_nonneg _)
    exact ⟨by nlinarith, by nlinarith⟩
  have hσ_u_pos : ∀ u, 0 < σ_u u := fun u => by
    by_cases hu : u < m'; linarith [(hσ_u_bnds u hu).1]; dsimp only [σ_u]; rw [dif_neg hu]; norm_num
  have hq_pos : ∀ u cur z, 0 < q1d u cur z := fun u cur z => div_pos (Real.exp_pos _) (gauss1dMass_pos (hσ_u_pos u) _)
  have hq_indep : ∀ u (cur1 cur2 : Fin m' → Int) z,
      (∀ w : Fin m', u < w.val → cur1 w = cur2 w) → q1d u cur1 z = q1d u cur2 z := by
    intro u cur1 cur2 z hagree
    have hc_eq : c_u u cur1 = c_u u cur2 := by
      dsimp only [c_u]; split_ifs with hu
      · congr 1; refine Finset.sum_congr rfl fun w _ => by split_ifs with hlt; rw [hagree w hlt]; rfl
      · rfl
    dsimp only [q1d]; rw [hc_eq]
  have hMU_le := fp_mu_abs_le hk inv
  -- Step 4: 1D Rényi-2 bound at each `u < m'`
  have h1d : ∀ (u : Nat) (hu : u < m') (cur : Fin m' → Int),
      kleinCurBound m' (u + 1) cur →
      let ctr := kleinCenterInt MU pos m' u cur
      let comp := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
        (2 ^ (AS18_KLEIN_B - 1))
        (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_l pos u))
      Summable (fun z : ℤ => compPmf comp z ^ 2 / q1d u cur z) ∧
      (∑' z : ℤ, compPmf comp z ^ 2 / q1d u cur z) ≤ 1 + 1 / (2 : ℝ) ^ P116 := by
    intro u hu cur hcb ctr comp
    have hf_lt : kleinF ctr < 2 ^ P64 := by
      unfold kleinF
      have hmod_lt : ctr % (2 : Int) ^ FP_P < (2 : Int) ^ FP_P := Int.emod_lt_of_pos _ (pow_pos (by decide) _)
      have hmod_nn : 0 ≤ ctr % (2 : Int) ^ FP_P := Int.emod_nonneg _ (pow_pos (by decide) _).ne'
      have hdiv_lt : (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 < (2 : Int) ^ P64 := by
        rw [Int.ediv_lt_iff_lt_mul (pow_pos (by decide) 320)]
        have hp : (2 : Int) ^ P64 * (2 : Int) ^ 320 = (2 : Int) ^ FP_P := by rw [← pow_add, show P64 + 320 = FP_P by unfold FP_P; omega]
        rwa [hp]
      have h0 : 0 ≤ (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 := Int.ediv_nonneg hmod_nn (pow_pos (by decide) 320).le
      exact Int.toNat_lt h0 |>.mpr (by exact_mod_cast hdiv_lt)
    have hc_err : |((kleinC0 ctr : ℝ) + (kleinF ctr : ℝ) / (2 : ℝ) ^ P64) - c_u u cur| ≤ (101 / 100 : ℝ) / (2 : ℝ) ^ P64 := by
      have htrunc : |((kleinC0 ctr : ℝ) + (kleinF ctr : ℝ) / (2 : ℝ) ^ P64) - (ctr : ℝ) / (2 : ℝ) ^ P384| ≤ 1 / (2 : ℝ) ^ P64 := by
        have hdm1 : (2 : Int) ^ FP_P * (ctr / (2 : Int) ^ FP_P) + ctr % (2 : Int) ^ FP_P = ctr :=
          Int.mul_ediv_add_emod ctr ((2 : Int) ^ FP_P)
        have hdm2 : (2 : Int) ^ 320 * ((ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320) +
            (ctr % (2 : Int) ^ FP_P) % (2 : Int) ^ 320 = ctr % (2 : Int) ^ FP_P :=
          Int.mul_ediv_add_emod (ctr % (2 : Int) ^ FP_P) ((2 : Int) ^ 320)
        set rem320 := (ctr % (2 : Int) ^ FP_P) % (2 : Int) ^ 320
        have hrem_nn : 0 ≤ rem320 := Int.emod_nonneg _ (pow_pos (by decide) 320).ne'
        have hrem_lt : rem320 < (2 : Int) ^ P320 := by rw [h320]; exact Int.emod_lt_of_pos _ (pow_pos (by decide) 320)
        have hfnat : ((kleinF ctr : Nat) : Int) = (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 := by
          unfold kleinF
          exact Int.toNat_of_nonneg (Int.ediv_nonneg (Int.emod_nonneg _ (pow_pos (by decide) _).ne') (pow_pos (by decide) _).le)
        have hctr_eq : (ctr : ℝ) = (kleinC0 ctr : ℝ) * (2 : ℝ) ^ P384 + (kleinF ctr : ℝ) * (2 : ℝ) ^ P320 + (rem320 : ℝ) := by
          have hint : ctr = kleinC0 ctr * (2 : Int) ^ P384 + ((kleinF ctr : Nat) : Int) * (2 : Int) ^ P320 + rem320 := by
            unfold kleinC0; rw [h384, h320, hfnat]; linarith
          have hR : (ctr : ℝ) = ((kleinC0 ctr * (2 : Int) ^ P384 + ((kleinF ctr : Nat) : Int) * (2 : Int) ^ P320 + rem320 : Int) : ℝ) := by exact_mod_cast hint
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using hR
        have hpow384 : (2 : ℝ) ^ P384 = (2 : ℝ) ^ P64 * (2 : ℝ) ^ P320 := by rw [← pow_add, show P64 + P320 = P384 by unfold FP_P at h384; omega]
        have hdiff_eq : ((kleinC0 ctr : ℝ) + (kleinF ctr : ℝ) / (2 : ℝ) ^ P64) - (ctr : ℝ) / (2 : ℝ) ^ P384 = -(rem320 : ℝ) / (2 : ℝ) ^ P384 := by
          rw [hctr_eq, hpow384]; field_simp [hP64.ne', hP320.ne']; ring
        rw [hdiff_eq, abs_div, abs_neg, abs_of_pos hP384, abs_of_nonneg (by exact_mod_cast hrem_nn), hpow384,
            div_le_div_iff₀ (mul_pos hP64 hP320) hP64]
        have hremR : (rem320 : ℝ) ≤ (2 : ℝ) ^ P320 := by exact_mod_cast hrem_lt.le
        have := mul_le_mul_of_nonneg_right hremR hP64.le; linarith
      have hmu_diff : |(ctr : ℝ) / (2 : ℝ) ^ P384 - c_u u cur| ≤ (1 / 100 : ℝ) / (2 : ℝ) ^ P64 := by
        have hdiff_eq : (ctr : ℝ) / (2 : ℝ) ^ P384 - c_u u cur =
            -(∑ w : Fin m', if u < w.val then
              (cur w : ℝ) * ((MU (pos + w.val) (pos + u) : ℝ) / (2 : ℝ) ^ P384 -
                (gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega) : ℝ)) else 0) := by
          dsimp only [ctr, kleinCenterInt, c_u]; rw [dif_pos hu, Int.cast_neg, neg_div, sub_neg_eq_add, Int.cast_sum, Finset.sum_div]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp only [Int.cast_mul, Int.cast_zero, zero_div, neg_zero, add_zero, sub_zero, mul_div_assoc] <;> ring
        rw [hdiff_eq, abs_neg]
        have h8_pow : (4 : ℚ) * (8 : ℚ) ^ 63 = (2 : ℚ) ^ 191 := by
          have : (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
          rw [this, ← pow_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
        have hP251 : (0 : ℝ) < (2 : ℝ) ^ P251 := two_pow_pos_s P251
        have hP69 : (0 : ℝ) < (2 : ℝ) ^ P69 := two_pow_pos_s P69
        calc |∑ w : Fin m', if u < w.val then
                (cur w : ℝ) * ((MU (pos + w.val) (pos + u) : ℝ) / (2 : ℝ) ^ P384 -
                  (gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega) : ℝ)) else 0|
            ≤ ∑ w : Fin m', |if u < w.val then
                (cur w : ℝ) * ((MU (pos + w.val) (pos + u) : ℝ) / (2 : ℝ) ^ P384 -
                  (gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega) : ℝ)) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _w : Fin m', ((2 : ℝ) ^ P251 / (2 : ℝ) ^ P384) := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs with hlt
              · rw [abs_mul]
                have hcw : |(cur w : ℝ)| ≤ (2 : ℝ) ^ 60 := by exact_mod_cast kleinCurBound_le_60 hm'44 hcb w (by omega)
                have herr := inv.hMU_err (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega)
                have herrR : |(MU (pos + w.val) (pos + u) : ℝ) / (2 : ℝ) ^ P384 -
                    (gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega) : ℝ)| ≤
                    (2 : ℝ) ^ (P251 - 60) / (2 : ℝ) ^ P384 := by
                  have hq : |(MU (pos + w.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
                      gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega)| ≤
                      (2 : ℚ) ^ 191 / (2 : ℚ) ^ FP_P := by
                    have hk63 : (8 : ℚ) ^ (pos + u) ≤ (8 : ℚ) ^ 63 := pow_le_pow_right₀ (by norm_num) (by omega)
                    have hle := herr.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk63 (by positivity)) (by norm_num : (0 : ℚ) ≤ 4))
                    rw [mul_div_assoc', h8_pow] at hle; exact hle
                  rw [show P251 - 60 = 191 by omega]
                  have hq' : |(MU (pos + w.val) (pos + u) : ℚ) / (2 : ℚ) ^ P384 -
                      gsMuQ B (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega)| ≤
                      (2 : ℚ) ^ 191 / (2 : ℚ) ^ P384 := by rwa [h384]
                  have hR := Rat.cast_le (K := ℝ).mpr hq'
                  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at hR
                  exact hR
                have hmul := mul_le_mul hcw herrR (abs_nonneg _) (by positivity)
                have hp251 : (2 : ℝ) ^ 60 * ((2 : ℝ) ^ (P251 - 60) / (2 : ℝ) ^ P384) = (2 : ℝ) ^ P251 / (2 : ℝ) ^ P384 := by
                  rw [← mul_div_assoc, ← pow_add, show 60 + (P251 - 60) = P251 by omega]
                rwa [hp251] at hmul
              · rw [abs_zero]; exact div_nonneg hP251.le hP384.le
          _ = (m' : ℝ) * ((2 : ℝ) ^ P251 / (2 : ℝ) ^ P384) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (1 / 100 : ℝ) / (2 : ℝ) ^ P64 := by
              have hp : (2 : ℝ) ^ P384 = (2 : ℝ) ^ P64 * (2 : ℝ) ^ P251 * (2 : ℝ) ^ P69 := by
                rw [← pow_add, ← pow_add, show P64 + P251 + P69 = P384 by unfold FP_P at h384; omega]
              have hrew : (m' : ℝ) * ((2 : ℝ) ^ P251 / (2 : ℝ) ^ P384) = ((m' : ℝ) / (2 : ℝ) ^ P69) / (2 : ℝ) ^ P64 := by
                rw [hp]; field_simp [hP64.ne', hP251.ne', hP69.ne']
              rw [hrew]; refine div_le_div_of_nonneg_right ?_ hP64.le
              rw [div_le_iff₀ hP69]
              have hm44' : (m' : ℝ) ≤ 44 := by exact_mod_cast hm'44
              have h69' : (4400 : ℝ) ≤ (2 : ℝ) ^ P69 := two_pow_ge_const (m := 13) (by omega) (by norm_num)
              linarith only [hm44', h69']
      have htri := abs_sub_le ((kleinC0 ctr : ℝ) + (kleinF ctr : ℝ) / (2 : ℝ) ^ P64) ((ctr : ℝ) / (2 : ℝ) ^ P384) (c_u u cur)
      have hsum_eq : (1 : ℝ) / (2 : ℝ) ^ P64 + (1 / 100 : ℝ) / (2 : ℝ) ^ P64 = (101 / 100 : ℝ) / (2 : ℝ) ^ P64 := by ring
      linarith only [htri, htrunc, hmu_diff, hsum_eq]
    have hpi_err : |(kleinPiOverSig2 D pi_l pos u : ℝ) / (2 : ℝ) ^ P192 - Real.pi / (σ_u u) ^ 2| ≤
        (1 / (2 : ℝ) ^ P165) * (Real.pi / (σ_u u) ^ 2) := by
      obtain ⟨hDu_lo, hDu_hi, hDu_pos⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos + u < k)
      have hDu_toNat : ((D (pos + u)).toNat : ℝ) = (D (pos + u) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hDu_pos.le
      have hgs_pos : (0 : ℝ) < (gsSqQ B (pos + u) (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet (pos + u) (by omega)).2.1
      have hpi_sig_eq : Real.pi / (σ_u u) ^ 2 = (gsSqQ B (pos + u) (by omega) : ℝ) * ((pi_l : ℝ) / (2 : ℝ) ^ P192) := by
        have hσeq : σ_u u = s_l / Real.sqrt (gsSqQ B (pos + u) (by omega) : ℝ) := dif_pos hu
        rw [hσeq, div_pow, Real.sq_sqrt hgs_pos.le, hs_l_sq]
        field_simp [Real.pi_pos.ne', hP192.ne', hpi_l_pos.ne', hgs_pos.ne']
      have hno_wrap : (D (pos + u)).toNat * pi_l / 2 ^ FP_P < 2 ^ 256 := by
        have hreal : ((D (pos + u)).toNat : ℝ) * (pi_l : ℝ) / (2 : ℝ) ^ P384 < (2 : ℝ) ^ P192 := by
          rw [hDu_toNat]
          have h1 : (D (pos + u) : ℝ) / (2 : ℝ) ^ P384 ≤ dQ := div_le_div_of_nonneg_right (by exact_mod_cast hdmax_ge u hu) hP384.le
          have h2 := hpi_l_bnds.2.trans (mul_le_mul_of_nonneg_left hpi0_bnds.2 (by norm_num))
          have h3 := mul_le_mul h1 h2 hpi_l_pos.le hdQ_pos.le
          have h4 : dQ * ((169 / 100 : ℝ) * ((Real.pi * (2 : ℝ) ^ P192) / (80 * dQ))) = ((169 / 100 : ℝ) * Real.pi / 80) * (2 : ℝ) ^ P192 := by
            field_simp [hdQ_pos.ne']
          have h5 : (169 / 100 : ℝ) * Real.pi / 80 < 1 := by linarith
          have h6 := mul_lt_mul_of_pos_right h5 hP192; rw [one_mul] at h6
          have heq : (D (pos + u) : ℝ) * (pi_l : ℝ) / (2 : ℝ) ^ P384 = ((D (pos + u) : ℝ) / (2 : ℝ) ^ P384) * (pi_l : ℝ) := by ring
          linarith
        have hnat_lt : (D (pos + u)).toNat * pi_l < 2 ^ P192 * 2 ^ P384 := by
          have h1 : (((D (pos + u)).toNat * pi_l : Nat) : ℝ) < ((2 ^ P192 * 2 ^ P384 : Nat) : ℝ) := by
            push_cast; exact (div_lt_iff₀ hP384).mp hreal
          exact Nat.cast_lt.mp h1
        have hdiv_lt : (D (pos + u)).toNat * pi_l / 2 ^ FP_P < 2 ^ 192 := by
          rw [← h384, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P384), ← h192]; exact hnat_lt
        exact lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by decide) (by decide))
      have hkl_eq : kleinPiOverSig2 D pi_l pos u = (D (pos + u)).toNat * pi_l / 2 ^ FP_P := by
        unfold kleinPiOverSig2; exact Nat.mod_eq_of_lt hno_wrap
      have hfl : |(kleinPiOverSig2 D pi_l pos u : ℝ) / (2 : ℝ) ^ P192 -
          ((D (pos + u) : ℝ) / (2 : ℝ) ^ P384) * ((pi_l : ℝ) / (2 : ℝ) ^ P192)| ≤ 1 / (2 : ℝ) ^ P192 := by
        rw [hkl_eq]
        set q := (D (pos + u)).toNat * pi_l / 2 ^ P384
        rw [show (D (pos + u)).toNat * pi_l / 2 ^ FP_P = q by rw [← h384]]
        have hdm1 : q * 2 ^ P384 ≤ (D (pos + u)).toNat * pi_l := Nat.div_mul_le_self _ _
        have hdm2 : (D (pos + u)).toNat * pi_l < (q + 1) * 2 ^ P384 := by
          have h1 := Nat.div_add_mod ((D (pos + u)).toNat * pi_l) (2 ^ P384)
          have h2 := Nat.mod_lt ((D (pos + u)).toNat * pi_l) (Nat.two_pow_pos P384)
          have hq_def : q = (D (pos + u)).toNat * pi_l / 2 ^ P384 := rfl
          rw [← hq_def, Nat.mul_comm] at h1
          have hmul : (q + 1) * 2 ^ P384 = q * 2 ^ P384 + 2 ^ P384 := by ring
          omega
        have hc1 : ((q * 2 ^ P384 : Nat) : ℝ) ≤ (((D (pos + u)).toNat * pi_l : Nat) : ℝ) := Nat.cast_le.mpr hdm1
        have hc2 : (((D (pos + u)).toNat * pi_l : Nat) : ℝ) ≤ (((q + 1) * 2 ^ P384 : Nat) : ℝ) := Nat.cast_le.mpr hdm2.le
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hDu_toNat] at hc1 hc2
        have hprod : ((D (pos + u) : ℝ) / (2 : ℝ) ^ P384) * ((pi_l : ℝ) / (2 : ℝ) ^ P192) =
            ((D (pos + u) : ℝ) * (pi_l : ℝ)) / ((2 : ℝ) ^ P384 * (2 : ℝ) ^ P192) := by ring
        rw [hprod, abs_le]
        have hlo : (q : ℝ) / (2 : ℝ) ^ P192 ≤ ((D (pos + u) : ℝ) * (pi_l : ℝ)) / ((2 : ℝ) ^ P384 * (2 : ℝ) ^ P192) := by
          rw [div_le_div_iff₀ hP192 (mul_pos hP384 hP192)]; have := mul_le_mul_of_nonneg_right hc1 hP192.le; linarith
        have hhi : ((D (pos + u) : ℝ) * (pi_l : ℝ)) / ((2 : ℝ) ^ P384 * (2 : ℝ) ^ P192) ≤ ((q : ℝ) + 1) / (2 : ℝ) ^ P192 := by
          rw [div_le_div_iff₀ (mul_pos hP384 hP192) hP192]; have := mul_le_mul_of_nonneg_right hc2 hP192.le; linarith
        have hsp : ((q : ℝ) + 1) / (2 : ℝ) ^ P192 = (q : ℝ) / (2 : ℝ) ^ P192 + 1 / (2 : ℝ) ^ P192 := by ring
        constructor <;> linarith
      have hDrel : |((D (pos + u) : ℝ) / (2 : ℝ) ^ P384) * ((pi_l : ℝ) / (2 : ℝ) ^ P192) -
          (gsSqQ B (pos + u) (by omega) : ℝ) * ((pi_l : ℝ) / (2 : ℝ) ^ P192)| ≤
          (1 / (2 : ℝ) ^ P192) * (Real.pi / (σ_u u) ^ 2) := by
        rw [← sub_mul, abs_mul, abs_of_pos (div_pos hpi_l_pos hP192), hpi_sig_eq]
        have h1 : |(D (pos + u) : ℝ) / (2 : ℝ) ^ P384 - (gsSqQ B (pos + u) (by omega) : ℝ)| ≤
            (1 / (2 : ℝ) ^ P192) * (gsSqQ B (pos + u) (by omega) : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have := mul_le_mul_of_nonneg_right h1 (div_pos hpi_l_pos hP192).le; linarith
      have hfl_rel : 1 / (2 : ℝ) ^ P192 ≤ (1 / (2 : ℝ) ^ P166) * (Real.pi / (σ_u u) ^ 2) := by
        have hlb : 1 / (2 : ℝ) ^ 25 ≤ Real.pi / (σ_u u) ^ 2 := by
          have hσ2 : (σ_u u) ^ 2 ≤ 9300 ^ 2 := by nlinarith [(hσ_u_bnds u hu).2, hσ_u_pos u]
          have hnum : (9300 : ℝ) ^ 2 ≤ (314 / 100 : ℝ) * (2 : ℝ) ^ 25 := by norm_num
          rw [div_le_div_iff₀ (two_pow_pos_s 25) (sq_pos_of_pos (hσ_u_pos u))]; nlinarith
        have hp : (2 : ℝ) ^ P192 = (2 : ℝ) ^ P166 * (2 : ℝ) ^ 26 := by rw [← pow_add, show P166 + 26 = P192 by omega]
        have h26 : 1 / (2 : ℝ) ^ P192 ≤ (1 / (2 : ℝ) ^ P166) * (1 / (2 : ℝ) ^ 25) := by
          rw [hp, one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos hP166 (two_pow_pos_s 25))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) hP166.le)
        exact h26.trans (mul_le_mul_of_nonneg_left hlb (one_div_nonneg.mpr hP166.le))
      have hsum_rel : 1 / (2 : ℝ) ^ P166 + 1 / (2 : ℝ) ^ P192 ≤ 1 / (2 : ℝ) ^ P165 := by
        have h192' : 1 / (2 : ℝ) ^ P192 ≤ 1 / (2 : ℝ) ^ P166 := one_div_two_pow_le_s (by omega)
        have h166' : 1 / (2 : ℝ) ^ P166 + 1 / (2 : ℝ) ^ P166 = 1 / (2 : ℝ) ^ P165 := by
          rw [show P166 = P165 + 1 by omega, pow_succ]; ring
        linarith
      have htri := abs_sub_le ((kleinPiOverSig2 D pi_l pos u : ℝ) / (2 : ℝ) ^ P192)
        (((D (pos + u) : ℝ) / (2 : ℝ) ^ P384) * ((pi_l : ℝ) / (2 : ℝ) ^ P192)) (Real.pi / (σ_u u) ^ 2)
      rw [hpi_sig_eq] at htri
      have hmul_rel := mul_le_mul_of_nonneg_right hsum_rel (div_nonneg Real.pi_pos.le (sq_nonneg (σ_u u)))
      rw [hpi_sig_eq] at hDrel hfl_rel hmul_rel ⊢; linarith
    exact renyi2_sample1d_as18_gen h64 h116 rfl rfl rfl rfl rfl rfl rfl h165 rfl h192 rfl hf_lt
      (hσ_u_bnds u hu).1 (hσ_u_bnds u hu).2 hc_err hpi_err
  -- Step 5: Chain rule & Klein smoothing transfer
  have hloop := renyi2_kleinLoop_le_bounded D MU pi_l pos m' hstop' hMU_le q1d hq_pos hq_indep
    (by linarith [one_div_nonneg.mpr hP116.le] : 0 ≤ 1 + 1 / (2 : ℝ) ^ P116) h1d m' le_rfl (fun _ => 0) (kleinCurBound_init m')
  let Zprod : (Fin m' → Int) → ℝ := fun x => ∏ u : Fin m', gauss1dMass (σ_u u.val) (c_u u.val x)
  have hprod_eq : ∀ x : Fin m' → Int,
      (∏ u : Fin m', if u.val < m' then q1d u.val x (x u) else 1) = gaussRhoR R s_l x / Zprod x := by
    intro x
    have hsimp : (∏ u : Fin m', if u.val < m' then q1d u.val x (x u) else 1) =
        (∏ u : Fin m', Real.exp (-Real.pi * ((x u : ℝ) - c_u u.val x) ^ 2 / (σ_u u.val) ^ 2)) / Zprod x := by
      dsimp only [Zprod]; rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun u _ => by dsimp only [q1d]; rw [if_pos u.isLt]
    rw [hsimp]; congr 1; rw [← Real.exp_sum]; unfold gaussRhoR; congr 1
    rw [vecNormSqR_projBlockMat_eq B inv.hdet]; unfold projSqNormQ; push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hgs_pos : (0 : ℝ) < (gsSqQ B (pos + u.val) (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet (pos + u.val) (by omega)).2.1
    have hσeq : (σ_u u.val) ^ 2 = s_l ^ 2 / (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
      dsimp only [σ_u]; rw [dif_pos u.isLt, div_pow, Real.sq_sqrt hgs_pos.le]
    have hceq : (x u : ℝ) - c_u u.val x = (x u : ℝ) + ∑ j : Fin m', if u.val < j.val then
        (x j : ℝ) * (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0 := by
      dsimp only [c_u]; rw [dif_pos u.isLt, sub_neg_eq_add]
    have hsum_cast : (∑ j : Fin m', ((if u.val < j.val then (x j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by have := j.isLt; omega) (by have := u.isLt; omega) else 0 : ℚ) : ℝ)) =
        ∑ j : Fin m', if u.val < j.val then (x j : ℝ) * (gsMuQ B (pos + j.val) (pos + u.val) (by have := j.isLt; omega) (by have := u.isLt; omega) : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hσeq, hceq, hsum_cast, div_div_eq_mul_div]; ring
  have hnorm1 : ∑' x : Fin m' → Int, gaussRhoR R s_l x / Zprod x = 1 := by
    have h1 := klein_prod_tsum_one m' q1d hq_pos
      (fun u cur => (summable_gauss1d (hσ_u_pos u) _).div_const _)
      (fun u cur => by dsimp only [q1d]; rw [tsum_div_const]; exact div_self (gauss1dMass_pos (hσ_u_pos u) _).ne')
      hq_indep
    refine (tsum_congr fun x => ?_).trans h1
    rw [← hprod_eq x]
    exact Finset.prod_congr rfl fun u _ => if_pos u.isLt
  let C : ℝ := ∏ u : Fin m', σ_u u.val
  let η : ℝ := 1 / (2 : ℝ) ^ P190
  have hC_pos : 0 < C := Finset.prod_pos fun u _ => hσ_u_pos u.val
  have hη_lt : ∀ u : Fin m', 2 * Real.exp (-Real.pi * (σ_u u.val) ^ 2) /
      (1 - Real.exp (-Real.pi * (σ_u u.val) ^ 2)) ≤ η := by
    intro u
    have h145 : (145 : ℝ) ≤ Real.pi * (σ_u u.val) ^ 2 := by have h68 := (hσ_u_bnds u.val u.isLt).1; nlinarith
    have hexp_le : Real.exp (-Real.pi * (σ_u u.val) ^ 2) ≤ Real.exp (-145) := Real.exp_le_exp.mpr (by linarith)
    have hexp145 := exp_neg_145_le_pow h190
    have hle_half : Real.exp (-Real.pi * (σ_u u.val) ^ 2) ≤ 1 / 2 := by
      have h1 : 1 / (4 * (2 : ℝ) ^ P190) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hP190) (by norm_num)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ P190 := one_le_pow₀ (by norm_num); linarith
      exact hexp_le.trans (hexp145.trans h1)
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left (hexp_le.trans hexp145) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - Real.exp (-Real.pi * (σ_u u.val) ^ 2) by linarith) (one_div_nonneg.mpr hP190.le)
    dsimp only [η] at h2 ⊢; linarith [show 2 * (1 / (4 * (2 : ℝ) ^ P190)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ P190) by ring]
  have hη1 : η < 1 := by
    dsimp only [η]; rw [div_lt_one hP190]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ P190 := two_pow_ge_const (m := 1) (by omega) (by norm_num); linarith
  have hprod_le_R : ∀ {f g : Fin m' → ℝ}, (∀ u, 0 ≤ f u) → (∀ u, f u ≤ g u) →
      ∏ u : Fin m', f u ≤ ∏ u : Fin m', g u := fun {f g} hf hfg => by
    have haux : ∀ s : Finset (Fin m'), ∏ u ∈ s, f u ≤ ∏ u ∈ s, g u := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun u _ => hf u) ((hf a).trans (hfg a))
    exact haux Finset.univ
  have hZ_lo : ∀ x : Fin m' → Int, (1 - η) ^ m' * C ≤ Zprod x := fun x => by
    dsimp only [C, Zprod]
    have hEq : (1 - η) ^ m' * ∏ u : Fin m', σ_u u.val = ∏ u : Fin m', (1 - η) * σ_u u.val := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hEq]
    refine hprod_le_R (fun u => mul_nonneg (by linarith only [hη1]) (hσ_u_pos u.val).le) fun u => ?_
    have hma := gauss1dMass_approx (hσ_u_pos u.val) (c_u u.val x)
    have habs := (abs_le.mp (hma.trans (mul_le_mul_of_nonneg_left (hη_lt u) (hσ_u_pos u.val).le))).1
    linarith only [habs]
  have hZ_hi : ∀ x : Fin m' → Int, Zprod x ≤ (1 + η) ^ m' * C := fun x => by
    dsimp only [C, Zprod]
    have hEq : (1 + η) ^ m' * ∏ u : Fin m', σ_u u.val = ∏ u : Fin m', (1 + η) * σ_u u.val := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hEq]
    refine hprod_le_R (fun u => (gauss1dMass_pos (hσ_u_pos u.val) _).le) fun u => ?_
    have hma := gauss1dMass_approx (hσ_u_pos u.val) (c_u u.val x)
    have habs := (abs_le.mp (hma.trans (mul_le_mul_of_nonneg_left (hη_lt u) (hσ_u_pos u.val).le))).2
    linarith only [habs]
  have hsum_s : Summable (fun x : Fin m' → Int =>
      compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 / (gaussRhoR R s_l x / Zprod x)) :=
    hloop.1.congr fun x => by rw [hprod_eq x]; rfl
  have hr_s : (∑' x : Fin m' → Int,
      compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 / (gaussRhoR R s_l x / Zprod x)) ≤
      (1 + 1 / (2 : ℝ) ^ P116) ^ m' :=
    (tsum_congr fun x => by rw [hprod_eq x]; rfl).symm.trans_le hloop.2
  have hideal := renyi2_klein_to_ideal (projBlockMat_det_ne_zero B inv.hdet hstop')
    hs_l_pos hC_pos (one_div_nonneg.mpr hP190.le) hη1 Zprod hZ_lo hZ_hi hnorm1
    (rv64KleinSample D MU pi_l pos m') hsum_s hr_s
  refine ⟨hs_l_pos, hideal.1, hideal.2.trans ?_⟩
  have hprod_base : ((1 + η) / (1 - η)) * (1 + 1 / (2 : ℝ) ^ P116) ≤ 1 + 1 / (2 : ℝ) ^ P115 := by
    have hη_le : η ≤ 1 / (8 * (2 : ℝ) ^ P116) := by
      dsimp only [η]
      have hp : (2 : ℝ) ^ P190 = (2 : ℝ) ^ P116 * (2 : ℝ) ^ (P190 - P116) := by rw [← pow_add, show P116 + (P190 - P116) = P190 by omega]
      rw [hp, div_le_div_iff₀ (mul_pos hP116 (two_pow_pos_s (P190 - P116))) (mul_pos (by norm_num) hP116)]
      have h74 : (8 : ℝ) ≤ (2 : ℝ) ^ (P190 - P116) := two_pow_ge_const (m := 3) (by omega) (by norm_num)
      have := mul_le_mul_of_nonneg_left h74 hP116.le; linarith
    have hη_half : η ≤ 1 / 2 := by
      have h8 : 1 / (8 * (2 : ℝ) ^ P116) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hP116) (by norm_num)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ P116 := one_le_pow₀ (by norm_num); linarith
      linarith
    have h1 : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      have hη_nn : 0 ≤ η := one_div_nonneg.mpr hP190.le
      rw [div_le_iff₀ (by linarith only [hη_half])]
      nlinarith only [hη_half, hη_nn]
    have h2 : (1 + 4 * η) * (1 + 1 / (2 : ℝ) ^ P116) ≤ 1 + 2 / (2 : ℝ) ^ P116 := by
      have h4η : 4 * η ≤ 1 / (2 * (2 : ℝ) ^ P116) := by
        have h := mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (1 / (8 * (2 : ℝ) ^ P116)) = 1 / (2 * (2 : ℝ) ^ P116) := by ring
        linarith only [h, heq]
      have h116' : 1 / (2 : ℝ) ^ P116 ≤ 1 := (div_le_one hP116).mpr (one_le_pow₀ (by norm_num))
      have hprod_sq : (4 * η) * (1 / (2 : ℝ) ^ P116) ≤ 1 / (2 * (2 : ℝ) ^ P116) := by
        have h116_nn : 0 ≤ 1 / (2 : ℝ) ^ P116 := one_div_nonneg.mpr hP116.le
        have h4η_nn : 0 ≤ 4 * η := mul_nonneg (by norm_num) (one_div_nonneg.mpr hP190.le)
        have hmul := mul_le_mul h4η h116' h116_nn (one_div_nonneg.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hP116).le)
        linarith only [hmul]
      have hexp : (1 + 4 * η) * (1 + 1 / (2 : ℝ) ^ P116) = 1 + 1 / (2 : ℝ) ^ P116 + 4 * η + (4 * η) * (1 / (2 : ℝ) ^ P116) := by ring
      have hsum2 : 1 / (2 * (2 : ℝ) ^ P116) + 1 / (2 * (2 : ℝ) ^ P116) = 1 / (2 : ℝ) ^ P116 := by ring
      have hsum3 : (1 : ℝ) + 1 / (2 : ℝ) ^ P116 + 1 / (2 : ℝ) ^ P116 = 1 + 2 / (2 : ℝ) ^ P116 := by ring
      linarith only [hexp, h4η, hprod_sq, hsum2, hsum3]
    have h115' : 2 / (2 : ℝ) ^ P116 = 1 / (2 : ℝ) ^ P115 := by rw [show P116 = P115 + 1 by omega, pow_succ]; ring
    exact (mul_le_mul_of_nonneg_right h1 (by linarith [one_div_nonneg.mpr hP116.le])).trans (h2.trans_eq (by rw [h115']))
  calc ((1 + η) / (1 - η)) ^ m' * (1 + 1 / (2 : ℝ) ^ P116) ^ m'
      = (((1 + η) / (1 - η)) * (1 + 1 / (2 : ℝ) ^ P116)) ^ m' := (mul_pow _ _ _).symm
    _ ≤ (1 + 1 / (2 : ℝ) ^ P115) ^ m' :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith [one_div_nonneg.mpr hP190.le]) (by linarith)) (by linarith [one_div_nonneg.mpr hP116.le])) hprod_base m'
    _ ≤ (1 + 1 / (2 : ℝ) ^ P115) ^ 44 := pow_le_pow_right₀ (by linarith [one_div_nonneg.mpr hP115.le]) hm'44
    _ ≤ Real.exp (44 / (2 : ℝ) ^ P115) := by
        have h1 : 1 + 1 / (2 : ℝ) ^ P115 ≤ Real.exp (1 / (2 : ℝ) ^ P115) := by linarith [Real.add_one_le_exp (1 / (2 : ℝ) ^ P115)]
        have h2 := pow_le_pow_left₀ (by linarith [one_div_nonneg.mpr hP115.le]) h1 44
        rw [← Real.exp_nat_mul] at h2
        have heq : ((44 : Nat) : ℝ) * (1 / (2 : ℝ) ^ P115) = 44 / (2 : ℝ) ^ P115 := by push_cast; ring
        rwa [heq] at h2
    _ ≤ 1 + 1 / (2 : ℝ) ^ P109 := by
        have hx : |44 / (2 : ℝ) ^ P115| ≤ 1 / 100 := by
          rw [abs_of_pos (div_pos (by norm_num) hP115)]
          have h13 : (4400 : ℝ) ≤ (2 : ℝ) ^ P115 := two_pow_ge_const (m := 13) (by omega) (by norm_num)
          rw [div_le_div_iff₀ hP115 (by norm_num)]; linarith
        have h1 := (abs_le.mp (exp_neg_sub_one_abs_le hx)).2
        rw [abs_of_pos (div_pos (by norm_num) hP115)] at h1
        have h2 : (102 / 100 : ℝ) * (44 / (2 : ℝ) ^ P115) ≤ 1 / (2 : ℝ) ^ P109 := by
          have hp : (2 : ℝ) ^ P115 = (2 : ℝ) ^ P109 * (2 : ℝ) ^ 6 := by rw [← pow_add, show P109 + 6 = P115 by omega]
          rw [hp, mul_div_assoc', div_le_div_iff₀ (mul_pos hP109 (two_pow_pos_s 6)) hP109]
          have := mul_le_mul_of_nonneg_right (by norm_num : (102 / 100 : ℝ) * 44 ≤ (2 : ℝ) ^ 6) hP109.le; linarith
        linarith

-- =====================================================================
-- 4. Coordinate-Bound Probability-1 Invariant & Top-Level `rv64AS18Oracle_sound`
-- =====================================================================

def OracleCoord60 {m' : Nat} (st : OracleState m') : Prop :=
  (∀ u : Fin m', |st.bestC u| ≤ (2 : Int) ^ 60) ∧
  (∀ lv idx slot, st.table lv idx = some slot → ∀ u : Fin m', |slot u| ≤ (2 : Int) ^ 60)

private theorem oraclePush_coord60 (D : Nat → Int) (MU : Nat → Nat → Int) (pos m' : Nat)
    (hm' : m' ≤ AS18_BETA) :
    ∀ (rem : Nat) (st : OracleState m') (cur : Fin m' → Int),
      OracleCoord60 st → (∀ u : Fin m', |cur u| ≤ (2 : Int) ^ 60) →
      OracleCoord60 (oraclePush D MU pos m' hm' rem st cur) := by
  intro rem
  induction rem with
  | zero => intro st _ h _; exact h
  | succ rem ih =>
    intro st cur hst hcur
    unfold oraclePush; dsimp only; split_ifs with hlvl
    · have hcidx : cosetIdx m' cur < 2 ^ AS18_BETA := lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm')
      cases hslot : st.table ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m' cur, hcidx⟩ with
      | none =>
        refine ⟨hst.1, fun lv idx s hs u => ?_⟩
        unfold OracleState.setSlot at hs; dsimp only at hs
        by_cases heq : lv = ⟨AS18_T - (rem + 1), hlvl⟩ ∧ idx = ⟨cosetIdx m' cur, hcidx⟩
        · rw [if_pos heq] at hs; cases hs; exact hcur u
        · rw [if_neg heq] at hs; exact hst.2 lv idx s hs u
      | some slot =>
        have hslot_b := hst.2 _ _ slot hslot
        have hhalf : ∀ a b : Int, |a| ≤ (2 : Int) ^ 60 → |b| ≤ (2 : Int) ^ 60 →
            |(a - b) / 2| ≤ (2 : Int) ^ 60 ∧ |(a + b) / 2| ≤ (2 : Int) ^ 60 := by
          intro a b ha hb; have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
          constructor <;> apply abs_le.mpr <;> constructor <;> omega
        have hst1 : OracleCoord60 (st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m' cur, hcidx⟩ none) :=
          ⟨hst.1, fun lv idx s hs u => by
            unfold OracleState.setSlot at hs; dsimp only at hs
            by_cases heq : lv = ⟨AS18_T - (rem + 1), hlvl⟩ ∧ idx = ⟨cosetIdx m' cur, hcidx⟩
            · rw [if_pos heq] at hs; cases hs
            · rw [if_neg heq] at hs; exact hst.2 lv idx s hs u⟩
        have hst2 : OracleCoord60
            (if (∃ u : Fin m', (slot u - cur u) / 2 ≠ 0) ∧
                as18ProjNorm MU D pos m' (fun u => (slot u - cur u) / 2) <
                  (st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m' cur, hcidx⟩ none).bestNorm then
              { st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m' cur, hcidx⟩ none with
                found := true
                bestNorm := as18ProjNorm MU D pos m' (fun u => (slot u - cur u) / 2)
                bestC := fun u => (slot u - cur u) / 2 }
            else st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m' cur, hcidx⟩ none) := by
          split_ifs
          · exact ⟨fun u => (hhalf _ _ (hslot_b u) (hcur u)).1, hst1.2⟩
          · exact hst1
        exact ih _ _ hst2 (fun u => (hhalf _ _ (hslot_b u) (hcur u)).2)
    · exact hst

private theorem rv64KleinLoop_coord60 (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m' : Nat)
    {k : Nat} (hstop' : pos + m' ≤ k) (hm'44 : m' ≤ 44)
    (hMU_le : ∀ a b, a < k → b < a → |MU a b| ≤ (502 : Int) * (2 : Int) ^ FP_P / 1000) :
    ∀ (rem : Nat) (_hrem : rem ≤ m') (cur : Fin m' → Int),
      kleinCurBound m' rem cur →
      Pr{let x ← rv64KleinLoop D MU pi_over_s2 pos m' rem cur}[∀ u : Fin m', |x u| ≤ (2 : Int) ^ 60] = 1 := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ cur hcb; unfold rv64KleinLoop
    rw [prEvent_pure, if_pos (fun u => kleinCurBound_le_60 hm'44 hcb u (Nat.zero_le _))]
  | succ rem ih =>
    intro hrem cur hcb; unfold rv64KleinLoop; rw [OracleComp.prEvent_bind_eq_tsum]
    let ctr := kleinCenterInt MU pos m' rem cur
    let comp1 := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
      (2 ^ (AS18_KLEIN_B - 1))
      (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_over_s2 pos rem))
    have hterm : ∀ z : ℤ,
        Pr{let y ← comp1}[y = z] *
          Pr{let x ← rv64KleinLoop D MU pi_over_s2 pos m' rem (fun w => if w.val = rem then z else cur w)}[∀ u, |x u| ≤ (2 : Int) ^ 60] =
        Pr{let y ← comp1}[y = z] := fun z => by
      by_cases hz : |z - kleinC0 ctr| ≤ (2 : Int) ^ 16
      · rw [ih (by omega) _ (kleinCurBound_step_gen rfl hstop' (by omega) hMU_le hcb hz), mul_one]
      · push Not at hz
        have h0 : compPmf comp1 z = 0 := rv64Sample1D_compPmf_zero_of_outside (by decide) (by decide) hz
        have h0' : Pr{let y ← comp1}[y = z] = 0 := by
          unfold compPmf at h0; exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (prEvent_ne_top _)
        rw [h0', zero_mul]
    exact (tsum_congr hterm).trans (OracleComp.tsum_prEvent_eq_one comp1)

private theorem oracleLadders_coord60 (D : Nat → Int) (MU : Nat → Nat → Int)
    (pos m' : Nat) (hm' : m' ≤ AS18_BETA) {k : Nat} (hstop' : pos + m' ≤ k)
    (hMU_le : ∀ a b, a < k → b < a → |MU a b| ≤ (502 : Int) * (2 : Int) ^ FP_P / 1000) :
    ∀ (L pi : Nat) (st : OracleState m'),
      OracleCoord60 st →
      Pr{let stf ← oracleLadders D MU pos m' hm' L pi st}[OracleCoord60 stf] = 1 := by
  classical
  have hm'44 : m' ≤ 44 := by unfold AS18_BETA at hm'; exact hm'
  have hlad : ∀ (pi K : Nat) (st : OracleState m'),
      OracleCoord60 st →
      Pr{let stf ← oracleLadder D MU pi pos m' hm' K st}[OracleCoord60 stf] = 1 := by
    intro pi K
    induction K with
    | zero => intro st hst; unfold oracleLadder; rw [prEvent_pure, if_pos hst]
    | succ K ih =>
      intro st hst; simp only [oracleLadder]; rw [OracleComp.prEvent_bind_eq_tsum]
      have hkl := rv64KleinLoop_coord60 D MU pi pos m' hstop' hm'44 hMU_le m' le_rfl (fun _ => 0) (kleinCurBound_init m')
      have hterm : ∀ x : Fin m' → Int,
          Pr{let y ← rv64KleinSample D MU pi pos m'}[y = x] *
            Pr{let stf ← oracleLadder D MU pi pos m' hm' K (oraclePush D MU pos m' hm' AS18_T st x)}[OracleCoord60 stf] =
          Pr{let y ← rv64KleinSample D MU pi pos m'}[y = x] := fun x => by
        by_cases hx : ∀ u : Fin m', |x u| ≤ (2 : Int) ^ 60
        · rw [ih _ (oraclePush_coord60 D MU pos m' hm' AS18_T st x hst hx), mul_one]
        · have h0 : Pr{let y ← rv64KleinSample D MU pi pos m'}[y = x] = 0 := by
            rw [OracleComp.prEvent_eq_tsum_ite] at hkl
            have htot := OracleComp.tsum_prEvent_eq_one (rv64KleinSample D MU pi pos m')
            have hadd : (∑' y, if (∀ u, |y u| ≤ (2 : Int) ^ 60) then Pr{let z ← rv64KleinSample D MU pi pos m'}[z = y] else 0) +
                (∑' y, if ¬ (∀ u, |y u| ≤ (2 : Int) ^ 60) then Pr{let z ← rv64KleinSample D MU pi pos m'}[z = y] else 0) = 1 := by
              rw [← ENNReal.tsum_add]
              exact (tsum_congr fun y => by
                by_cases hy : ∀ u : Fin m', |y u| ≤ (2 : Int) ^ 60
                · rw [if_pos hy, if_neg (not_not.mpr hy), add_zero]
                · rw [if_neg hy, if_pos hy, zero_add]).trans htot
            rw [show (∑' y, if (∀ u, |y u| ≤ (2 : Int) ^ 60) then Pr{let z ← rv64KleinSample D MU pi pos m'}[z = y] else 0) = 1 from hkl] at hadd
            have hneg0 : (∑' y, if ¬ (∀ u, |y u| ≤ (2 : Int) ^ 60) then Pr{let z ← rv64KleinSample D MU pi pos m'}[z = y] else 0) = 0 :=
              ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
            have hle := ENNReal.le_tsum x (f := fun y => if ¬ (∀ u, |y u| ≤ (2 : Int) ^ 60) then Pr{let z ← rv64KleinSample D MU pi pos m'}[z = y] else 0)
            rw [if_pos hx, hneg0] at hle; exact le_antisymm hle bot_le
          rw [h0, zero_mul]
      simp_rw [hterm]; exact OracleComp.tsum_prEvent_eq_one _
  intro L
  induction L with
  | zero => intro pi st hst; unfold oracleLadders; rw [prEvent_pure, if_pos hst]
  | succ L ih =>
    intro pi st hst
    have hclr : OracleCoord60 st.clearTable := ⟨hst.1, fun _ _ _ h => by simp [OracleState.clearTable] at h⟩
    simp only [oracleLadders]; rw [OracleComp.prEvent_bind_eq_tsum]
    have hstep : ∀ st' : OracleState m',
        Pr{let y ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[y = st'] *
          Pr{let stf ← oracleLadders D MU pos m' hm' L (oracleScalePi pi) st'}[OracleCoord60 stf] =
        if OracleCoord60 st' then Pr{let y ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[y = st'] else 0 := fun st' => by
      by_cases h : OracleCoord60 st'
      · rw [if_pos h, ih _ st' h, mul_one]
      · rw [if_neg h]
        have hzero : Pr{let y ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[y = st'] = 0 := by
          have h1 := hlad pi AS18_ORACLE_K st.clearTable hclr
          rw [OracleComp.prEvent_eq_tsum_ite] at h1
          have htot := OracleComp.tsum_prEvent_eq_one (oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable)
          have hadd : (∑' y, if OracleCoord60 y then Pr{let z ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[z = y] else 0) +
              (∑' y, if ¬ OracleCoord60 y then Pr{let z ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[z = y] else 0) = 1 := by
            rw [← ENNReal.tsum_add]
            exact (tsum_congr fun y => by by_cases hy : OracleCoord60 y <;> simp [hy]).trans htot
          rw [h1] at hadd
          have h0 : (∑' y, if ¬ OracleCoord60 y then Pr{let z ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[z = y] else 0) = 0 :=
            ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
          have hle := ENNReal.le_tsum st' (f := fun y => if ¬ OracleCoord60 y then Pr{let z ← oracleLadder D MU pi pos m' hm' AS18_ORACLE_K st.clearTable}[z = y] else 0)
          rw [if_pos h, h0] at hle; exact le_antisymm hle bot_le
        rw [hzero, zero_mul]
    simp_rw [hstep]; rw [← OracleComp.prEvent_eq_tsum_ite]
    exact hlad pi AS18_ORACLE_K st.clearTable hclr

private theorem levelPairsLB_geom_ge (m' N : Nat) :
    ∀ t : Nat, N + 2 ^ m' + 2 ≤ 2 ^ (t + 1) * (levelPairsLB m' N t + 2 ^ m' + 2) := by
  intro t
  induction t generalizing N with
  | zero => unfold levelPairsLB; simp; omega
  | succ t ih =>
    unfold levelPairsLB
    have h1 := ih ((N - 2 ^ m') / 2)
    have h2 : N + 2 ^ m' + 2 ≤ 2 * ((N - 2 ^ m') / 2 + 2 ^ m' + 2) := by omega
    calc N + 2 ^ m' + 2
        ≤ 2 * ((N - 2 ^ m') / 2 + 2 ^ m' + 2) := h2
      _ ≤ 2 * (2 ^ (t + 1) * (levelPairsLB m' ((N - 2 ^ m') / 2) t + 2 ^ m' + 2)) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (t + 1 + 1) * (levelPairsLB m' ((N - 2 ^ m') / 2) t + 2 ^ m' + 2) := by rw [pow_succ']; ring

private theorem prEvent_and_of_eq_one {α : Type} (comp : ProbComp α) (P Q : α → Prop)
    {p : ENNReal} (hP : p ≤ Pr{let x ← comp}[P x]) (hQ : Pr{let x ← comp}[Q x] = 1) :
    p ≤ Pr{let x ← comp}[P x ∧ Q x] := by
  classical
  have hQ0 : ∀ x, ¬ Q x → Pr{let y ← comp}[y = x] = 0 := by
    intro x hnx; rw [OracleComp.prEvent_eq_tsum_ite] at hQ
    have htot := OracleComp.tsum_prEvent_eq_one comp
    have hadd : (∑' y, if Q y then Pr{let z ← comp}[z = y] else 0) +
        (∑' y, if ¬ Q y then Pr{let z ← comp}[z = y] else 0) = 1 := by
      rw [← ENNReal.tsum_add]; exact (tsum_congr fun y => by by_cases hy : Q y <;> simp [hy]).trans htot
    rw [hQ] at hadd
    have h0 : (∑' y, if ¬ Q y then Pr{let z ← comp}[z = y] else 0) = 0 :=
      ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
    have hle := ENNReal.le_tsum x (f := fun y => if ¬ Q y then Pr{let z ← comp}[z = y] else 0)
    rw [if_pos hnx, h0] at hle; exact le_antisymm hle bot_le
  refine hP.trans ?_
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hpx : P x <;> by_cases hqx : Q x <;> simp [hpx, hqx, hQ0]

private theorem rv64AS18Oracle_sound_gen
    {P69 P79 P85 P88 P109 P114 P190 P192 P384 P550 : Nat}
    (h69 : P69 = 69) (h79 : P79 = 79) (h85 : P85 = 85) (h88 : P88 = 88)
    (h109 : P109 = 109) (h114 : P114 = 114) (h190 : P190 = 190) (h192 : P192 = 192)
    (h384 : P384 = FP_P) (h550 : P550 = 550)
    {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm2 : 2 ≤ m) (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hD_ub : ∀ j < k, (D j : ℝ) ≤ (2 : ℝ) ^ P550) :
    let m' := oracleTrim D pos m
    let hstop' : pos + m' ≤ k := by have := oracleTrim_le D pos m; omega
    let gm := (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
    let target := (10001 / 10000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * gm
    ENNReal.ofReal (1 - 1 / 50000) ≤
      Pr{let res ← rv64AS18Oracle D MU pos m hm}[
        res.1 = m' ∧
        (res.2.1 = true →
          res.2.2 ≠ 0 ∧
          (projSqNormQ B pos m' hstop' res.2.2 : ℝ) ≤ target ∧
          (∀ u : Fin m', |res.2.2 u| ≤ (2 : Int) ^ 36) ∧
          (∑ u : Fin m', (res.2.2 u).natAbs) ≤ 2 ^ 38) ∧
        (res.2.1 = false → (gsSqQ B pos (by omega) : ℝ) ≤ target)] := by
  classical
  intro m' hstop' gm target
  have hm44 : m ≤ 44 := by unfold AS18_BETA at hm; exact hm
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hm'_pos : 1 ≤ m' := oracleTrim_pos D pos m (by omega)
  have hP69 : (0 : ℝ) < (2 : ℝ) ^ P69 := two_pow_pos_s P69
  have hP79 : (0 : ℝ) < (2 : ℝ) ^ P79 := two_pow_pos_s P79
  have hP85 : (0 : ℝ) < (2 : ℝ) ^ P85 := two_pow_pos_s P85
  have hP88 : (0 : ℝ) < (2 : ℝ) ^ P88 := two_pow_pos_s P88
  have hP109 : (0 : ℝ) < (2 : ℝ) ^ P109 := two_pow_pos_s P109
  have hP190 : (0 : ℝ) < (2 : ℝ) ^ P190 := two_pow_pos_s P190
  have hP192 : (0 : ℝ) < (2 : ℝ) ^ P192 := two_pow_pos_s P192
  have hP384 : (0 : ℝ) < (2 : ℝ) ^ P384 := two_pow_pos_s P384
  have hblich := oracleTrim_blichfeldt_le hk inv hm2 hm44 hstop
  have hgm_pos : 0 < gm := Real.rpow_pos_of_pos (Finset.prod_pos fun u _ => by
    exact_mod_cast (bStar_props B inv.hdet (pos + u.val) (by omega)).2.1) _
  have h190_le_30 : 1 / (2 : ℝ) ^ P190 ≤ 1 / (2 : ℝ) ^ 30 := one_div_two_pow_le_s (by omega)
  have h192_le_30 : 1 / (2 : ℝ) ^ P192 ≤ 1 / (2 : ℝ) ^ 30 := one_div_two_pow_le_s (by omega)
  have h190_lt : (1 + 1 / (2 : ℝ) ^ P190) ≤ 10001 / 10000 := by
    have h14 : (10000 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    have h1 : 1 / (2 : ℝ) ^ 30 ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) h14
    linarith
  unfold rv64AS18Oracle; dsimp only
  split_ifs with hlt2
  · have hm'1 : m' = 1 := by omega
    rw [prEvent_pure, if_pos]
    · exact ENNReal.ofReal_le_one.mpr (by norm_num)
    · refine ⟨rfl, fun h => by simp at h, fun _ => ?_⟩
      have h1 := hblich.1 hm'1; rw [← h190] at h1
      have hbn_nn : (0 : ℝ) ≤ (blichNum44 m : ℝ) / 10000 := by positivity
      have h2 := mul_le_mul_of_nonneg_right h190_lt (mul_nonneg hbn_nn hgm_pos.le)
      dsimp only [target]; linarith
  · push Not at hlt2
    have hm'44 : m' ≤ 44 := by omega
    obtain ⟨v, hv_ne, hv_min, hv_le_gs, hv_bl, hv_lb, hv_cb⟩ := exists_shortest_proj_vec hk inv hm hstop hlt2
    set R := projBlockMat B pos m' hstop'
    have hdetR : R.det ≠ 0 := projBlockMat_det_ne_zero B inv.hdet hstop'
    set dmax := oracleDMax D pos m'
    obtain ⟨hdmax_pos, _⟩ := oracleDMax_bounds hk inv hm hstop hlt2
    have hdmax_ge : ∀ u < m', D (pos + u) ≤ dmax := fun u hu => oracleDMaxLoop_ge D pos m' (D pos) u hu
    obtain ⟨uD, huD, hdD⟩ := oracleDMax_mem D pos m' (by omega)
    have hdmax_ub : (dmax : ℝ) ≤ (2 : ℝ) ^ 550 := by
      have : dmax = D (pos + uD) := hdD; rw [this, ← h550]; exact hD_ub (pos + uD) (by omega)
    have hgs0_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
    have hlam_lo : ((dmax : ℝ) / (2 : ℝ) ^ FP_P) / (2 : ℝ) ^ 20 ≤ vecNormSqR R v := by
      have hex : ∃ u : Fin m', v u ≠ 0 := by by_contra hall; push Not at hall; exact hv_ne (funext hall)
      let S : Finset (Fin m') := Finset.univ.filter (fun u => v u ≠ 0)
      have hSne : S.Nonempty := by obtain ⟨u, hu⟩ := hex; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      let uMax : Fin m' := S.max' hSne
      have huMax_ne : v uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have huMax_gt : ∀ j : Fin m', uMax.val < j.val → v j = 0 := fun j hj => by
        by_contra hne; exact absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le_of_gt hj)
      have hterm_ge : (gsSqQ B (pos + uMax.val) (by omega) : ℝ) ≤ vecNormSqR R v := by
        rw [vecNormSqR_projBlockMat_eq B inv.hdet]
        have hsingle : ((v uMax : ℚ) + ∑ j : Fin m', if uMax.val < j.val then
              (v j : ℚ) * gsMuQ B (pos + j.val) (pos + uMax.val) (by omega) (by omega) else 0) ^ 2 *
              gsSqQ B (pos + uMax.val) (by omega) ≤ projSqNormQ B pos m' hstop' v := by
          unfold projSqNormQ
          exact Finset.single_le_sum (fun w _ => mul_nonneg (sq_nonneg _)
            (bStar_props B inv.hdet (pos + w.val) (by omega)).2.1.le) (Finset.mem_univ uMax)
        have htail0 : (∑ j : Fin m', if uMax.val < j.val then
            (v j : ℚ) * gsMuQ B (pos + j.val) (pos + uMax.val) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by split_ifs with hlt; rw [huMax_gt j hlt]; simp; rfl
        rw [htail0, add_zero] at hsingle
        have hv1 : (1 : ℚ) ≤ (v uMax : ℚ) ^ 2 := by
          have h1 : (1 : Int) ≤ v uMax * v uMax := by rcases lt_or_gt_of_ne huMax_ne with hlt | hgt <;> [nlinarith only [hlt]; nlinarith only [hgt]]
          have h1q : (1 : ℚ) ≤ (v uMax : ℚ) * (v uMax : ℚ) := by exact_mod_cast h1
          rwa [sq]
        have hgs_u := (bStar_props B inv.hdet (pos + uMax.val) (by omega)).2.1
        have hq : gsSqQ B (pos + uMax.val) (by omega) ≤ projSqNormQ B pos m' hstop' v := by nlinarith only [hsingle, hv1, hgs_u]
        exact_mod_cast hq
      obtain ⟨_, hDD_hi, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos + uD < k)
      have hgs_uD_pos : (0 : ℝ) < (gsSqQ B (pos + uD) (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet (pos + uD) (by omega)).2.1
      have hdD_le : (dmax : ℝ) / (2 : ℝ) ^ P384 ≤ 2 * (gsSqQ B (pos + uD) (by omega) : ℝ) := by
        rw [show dmax = D (pos + uD) from hdD]
        have h2 : 1 + 1 / (2 : ℝ) ^ P192 ≤ 2 := by linarith only [h192_le_30, show (1 / (2 : ℝ) ^ 30 : ℝ) ≤ 1 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h2 hgs_uD_pos.le; linarith only [hDD_hi, hmul]
      have hrat : (gsSqQ B (pos + uD) (by omega) : ℝ) ≤ (2 : ℝ) ^ 19 * (gsSqQ B (pos + uMax.val) (by omega) : ℝ) := by
        exact_mod_cast oracleTrim_gsSqQ_ratio hk inv hm hstop hlt2 uMax.val uD uMax.isLt huD
      rw [← h384, div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 20)]
      have h20 : (2 : ℝ) * (2 : ℝ) ^ 19 = (2 : ℝ) ^ 20 := by norm_num
      nlinarith only [hdD_le, hrat, hterm_ge, h20]
    have hlam_hi : vecNormSqR R v ≤ 2 * ((dmax : ℝ) / (2 : ℝ) ^ FP_P) := by
      obtain ⟨hD0_lo, _, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos < k)
      have hD0_le : (D pos : ℝ) ≤ (dmax : ℝ) := by have := hdmax_ge 0 (by omega); simp only [add_zero] at this; exact_mod_cast this
      have h2 : (D pos : ℝ) / (2 : ℝ) ^ P384 ≤ (dmax : ℝ) / (2 : ℝ) ^ P384 := div_le_div_of_nonneg_right hD0_le hP384.le
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ P192 := by linarith only [h192_le_30, show (1 / (2 : ℝ) ^ 30 : ℝ) ≤ 1 / 2 by norm_num]
      rw [← h384]
      have hmul := mul_le_mul_of_nonneg_right hhalf hgs0_pos.le; linarith only [hD0_lo, h2, hmul, hv_le_gs]
    obtain ⟨l, hl, t, ht, hpi_l_pos, hs_lo, hs_hi⟩ := exists_as18_ladder hdmax_pos hdmax_ub hlt2 hm'44 hlam_lo hlam_hi
    set pi0 := oracleInitPi dmax
    set pi_l := Nat.iterate oracleScalePi l pi0
    set s_l := Real.sqrt (Real.pi * (2 : ℝ) ^ 192 / (pi_l : ℝ))
    have hren := rv64KleinSample_renyi2_le_gen rfl rfl h109 rfl rfl rfl rfl h190 h192 rfl rfl h384 rfl h550 hk inv hm hstop hlt2 hD_ub l hl
    have hs_l_pos : 0 < s_l := by dsimp only [s_l]; rw [← h192]; exact hren.1
    have hsum_r2 : Summable (fun x : Fin m' → Int =>
        compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 /
          (gaussRhoR R s_l x / ∑' y : Fin m' → Int, gaussRhoR R s_l y)) := by
      dsimp only [s_l]; rw [← h192]; exact hren.2.1
    have hr2_le : (∑' x : Fin m' → Int,
        compPmf (rv64KleinSample D MU pi_l pos m') x ^ 2 /
          (gaussRhoR R s_l x / ∑' y : Fin m' → Int, gaussRhoR R s_l y)) ≤ 1 + 1 / (2 : ℝ) ^ P109 := by
      dsimp only [s_l]; rw [← h192]; exact hren.2.2
    set s_lt := s_l / (Real.sqrt 2) ^ t
    have hs_lt_pos : 0 < s_lt := div_pos hs_l_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) t)
    set p_hit : ℝ := 1 / (2 : ℝ) ^ P79
    have hhit_all : ∀ c : Fin m' → Bool,
        p_hit ≤ ∑' y : { y : Fin m' → Int // inCoset c y },
          (gaussRhoR R s_lt y.1 / cosetMassR R s_lt c) *
          ((gaussRhoR R s_lt (y.1 + (2 : Int) • v) + gaussRhoR R s_lt (y.1 - (2 : Int) • v)) /
            cosetMassR R s_lt c) := by
      intro c
      have hr_gt : 1 / Real.sqrt (2 * Real.pi) < (1 / 2 : ℝ) := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num), one_mul, one_mul]
        have h2pi : (4 : ℝ) < 2 * Real.pi := by linarith only [Real.pi_gt_three]
        have hsq : (2 : ℝ) ^ 2 < (Real.sqrt (2 * Real.pi)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith only [h2pi]
        nlinarith only [hsq, Real.sqrt_nonneg (2 * Real.pi)]
      have hmin_r : ∀ u : Fin m' → Int, u ≠ 0 →
          (1 / 2 : ℝ) ^ 2 * (m' : ℝ) * (s_lt / Real.sqrt 2) ^ 2 ≤ vecNormSqR R ((2 : Int) • u) := by
        intro u hu
        have h2u : vecNormSqR R ((2 : Int) • u) = 4 * vecNormSqR R u := by
          unfold vecNormSqR; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (∑ j : Fin m', R i j * (((2 : Int) • u) j : ℝ)) = 2 * ∑ j : Fin m', R i j * (u j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring
          rw [this]; ring
        rw [h2u, div_pow s_lt, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hv_le_u := hv_min u hu
        have hm'_posR : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
        have h1 : (m' : ℝ) * s_lt ^ 2 ≤ 32 * vecNormSqR R v := by
          have := mul_le_mul_of_nonneg_left hs_hi hm'_posR.le
          have heq : (m' : ℝ) * (32 / (m' : ℝ) * vecNormSqR R v) = 32 * vecNormSqR R v := by field_simp [hm'_posR.ne']
          linarith only [this, heq]
        linarith only [h1, hv_le_u]
      have hδ_le : ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2)) ^ m' ≤
          (39 / 40 : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) banaszczyk_half_le m').trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt2)
      have hδ_lt1 : ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2)) ^ m' < 1 :=
        lt_of_le_of_lt hδ_le (by norm_num)
      have hsvp := as18_exact_svp_hit_prob_R hdetR hs_lt_pos hr_gt c v (μ := Real.sqrt (vecNormSqR R v))
        (by rw [Real.sq_sqrt (vecNormSqR_nonneg R v)]) hmin_r hδ_lt1
      refine le_trans ?_ hsvp
      rw [Real.sq_sqrt (vecNormSqR_nonneg R v)]
      have hexp_ge : 1 / (2 : ℝ) ^ 31 ≤ Real.exp (-4 * Real.pi * vecNormSqR R v / s_lt ^ 2) := by
        have hrat : 4 * Real.pi * vecNormSqR R v / s_lt ^ 2 ≤ 208 / 10 := by
          rw [div_le_iff₀ (sq_pos_of_pos hs_lt_pos)]
          have hm'_posR : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
          have h2 : 4 * Real.pi ≤ (208 / 10 : ℝ) * (32 / ((6 / 5 : ℝ) * (m' : ℝ))) := by
            have hm44R : (m' : ℝ) ≤ 44 := by exact_mod_cast hm'44
            have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith only [Real.pi_lt_d2]
            have h3 : (32 / ((6 / 5 : ℝ) * 44 : ℝ)) ≤ 32 / ((6 / 5 : ℝ) * (m' : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hm44R])
            nlinarith only [hpi_hi, h3]
          have h3 := mul_le_mul_of_nonneg_right h2 (vecNormSqR_nonneg R v)
          have h4 := mul_le_mul_of_nonneg_left hs_lo (by norm_num : (0 : ℝ) ≤ 208 / 10)
          linarith only [h3, h4]
        have h1 : Real.exp (-(208 / 10 : ℝ)) ≤ Real.exp (-4 * Real.pi * vecNormSqR R v / s_lt ^ 2) := by
          apply Real.exp_le_exp.mpr
          linarith only [hrat, show -4 * Real.pi * vecNormSqR R v / s_lt ^ 2 = -(4 * Real.pi * vecNormSqR R v / s_lt ^ 2) by ring]
        exact exp_neg_208_ge.trans h1
      have h1mδ : (1 / 16 : ℝ) ≤ 2 * (1 - ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
          Real.exp (-Real.pi * (1 / 2 : ℝ) ^ 2)) ^ m') := by linarith only [hδ_le, show (39 / 40 : ℝ) ^ 2 = 1521 / 1600 by norm_num]
      have h2m' : (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ 44 := pow_le_pow_right₀ (by norm_num) hm'44
      have hmul := mul_le_mul h1mδ hexp_ge (by positivity) (by positivity)
      have hdiv := div_le_div₀ (by positivity) hmul (two_pow_pos_s m') h2m'
      have h79_eq : p_hit = (1 / 16 : ℝ) * (1 / (2 : ℝ) ^ 31) / (2 : ℝ) ^ 44 := by
        dsimp only [p_hit]
        have hpow : (2 : ℝ) ^ P79 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 31 * (2 : ℝ) ^ 44 := by
          rw [← pow_add, ← pow_add, show 4 + 31 + 44 = P79 by omega]
        rw [hpow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
        field_simp [(two_pow_pos_s 4).ne', (two_pow_pos_s 31).ne', (two_pow_pos_s 44).ne']
      linarith only [hdiv, h79_eq]
    -- Step 4: `levelPairsLB ≥ 2^P85` and Cauchy–Schwarz error `≤ 1 / 50000`
    have hK_eq : AS18_ORACLE_K = 2 ^ P114 := by unfold AS18_ORACLE_K AS18_ORACLE_K_SHIFT; rw [h114]
    have hN_ge : (2 : ℝ) ^ P85 ≤ (levelPairsLB m' AS18_ORACLE_K t : ℝ) := by
      have hg := levelPairsLB_geom_ge m' AS18_ORACLE_K t
      have ht28 : t + 1 ≤ 28 := by unfold AS18_T at ht; omega
      have h2t : 2 ^ (t + 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) ht28
      have h2m : 2 ^ m' ≤ 2 ^ 44 := Nat.pow_le_pow_right (by decide) hm'44
      have hpow114 : 2 ^ 28 * (2 ^ P85 + 2 ^ 44 + 2) ≤ 2 ^ P114 := by
        have hsplit : 2 ^ P114 = 2 ^ 28 * 2 ^ (P85 + 1) := by rw [← pow_add, show 28 + (P85 + 1) = P114 by omega]
        rw [hsplit]; refine Nat.mul_le_mul_left (2 ^ 28) ?_
        rw [pow_succ]; have h44 : 2 ^ 44 + 2 ≤ 2 ^ P85 := by
          have ha : (2 : Nat) ^ 44 ≤ (2 : Nat) ^ 84 := Nat.pow_le_pow_right (by decide) (by decide)
          have hb : (2 : Nat) ≤ (2 : Nat) ^ 84 := Nat.le_trans (by decide : (2 : Nat) ≤ (2 : Nat) ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
          have hc : (2 : Nat) ^ 84 + (2 : Nat) ^ 84 = (2 : Nat) ^ P85 := by rw [show P85 = 84 + 1 by omega, pow_succ]; ring
          omega
        omega
      have hle_nat : 2 ^ P85 ≤ levelPairsLB m' AS18_ORACLE_K t := by
        by_contra hlt_n; push Not at hlt_n
        have ha : levelPairsLB m' AS18_ORACLE_K t + 2 ^ m' + 2 < 2 ^ P85 + 2 ^ 44 + 2 := by omega
        have h1 : 2 ^ (t + 1) * (levelPairsLB m' AS18_ORACLE_K t + 2 ^ m' + 2) < 2 ^ 28 * (2 ^ P85 + 2 ^ 44 + 2) :=
          (Nat.mul_le_mul_right (levelPairsLB m' AS18_ORACLE_K t + 2 ^ m' + 2) h2t).trans_lt
            (Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos 28))
        have hg' : 2 ^ P114 + 2 ^ m' + 2 ≤ 2 ^ (t + 1) * (levelPairsLB m' AS18_ORACLE_K t + 2 ^ m' + 2) :=
          hK_eq ▸ hg
        have hlt_K : 2 ^ P114 + 2 ^ m' + 2 < 2 ^ P114 := hg'.trans_lt (h1.trans_le hpow114)
        exact absurd hlt_K (Nat.not_lt.mpr ((Nat.le_add_right (2 ^ P114) (2 ^ m')).trans (Nat.le_add_right _ 2)))
      exact_mod_cast hle_nat
    have hsqrt_le : Real.sqrt ((1 + 1 / (2 : ℝ) ^ P109) ^ AS18_ORACLE_K *
        Real.exp (-p_hit * (levelPairsLB m' AS18_ORACLE_K t : ℝ))) ≤ 1 / 50000 := by
      have hrK : (1 + 1 / (2 : ℝ) ^ P109) ^ AS18_ORACLE_K ≤ Real.exp 32 := by
        have h1 : 1 + 1 / (2 : ℝ) ^ P109 ≤ Real.exp (1 / (2 : ℝ) ^ P109) := by linarith only [Real.add_one_le_exp (1 / (2 : ℝ) ^ P109)]
        have h2 := pow_le_pow_left₀ (by linarith only [one_div_nonneg.mpr hP109.le]) h1 AS18_ORACLE_K
        rw [← Real.exp_nat_mul] at h2
        have h3 : (AS18_ORACLE_K : ℝ) * (1 / (2 : ℝ) ^ P109) = 32 := by
          rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat]
          have hp : (2 : ℝ) ^ P114 = (2 : ℝ) ^ P109 * (2 : ℝ) ^ 5 := by rw [← pow_add, show P109 + 5 = P114 by omega]
          rw [hp]; field_simp [hP109.ne']; norm_num
        rwa [h3] at h2
      have hmiss : Real.exp (-p_hit * (levelPairsLB m' AS18_ORACLE_K t : ℝ)) ≤ Real.exp (-64) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hN_ge (one_div_nonneg.mpr hP79.le)
        have h2 : p_hit * (2 : ℝ) ^ P85 = 64 := by
          dsimp only [p_hit]
          have hp : (2 : ℝ) ^ P85 = (2 : ℝ) ^ P79 * (2 : ℝ) ^ 6 := by rw [← pow_add, show P79 + 6 = P85 by omega]
          rw [hp]; field_simp [hP79.ne']; norm_num
        linarith only [h1, h2]
      have hprod_le : (1 + 1 / (2 : ℝ) ^ P109) ^ AS18_ORACLE_K *
          Real.exp (-p_hit * (levelPairsLB m' AS18_ORACLE_K t : ℝ)) ≤ Real.exp (-32) := by
        have h1 := mul_le_mul hrK hmiss (Real.exp_pos _).le (Real.exp_pos _).le
        rw [← Real.exp_add, show (32 : ℝ) + -64 = -32 by norm_num] at h1; exact h1
      have hsq : Real.sqrt (Real.exp (-32)) = Real.exp (-16) := by
        rw [show (-32 : ℝ) = (-16) + (-16) by norm_num, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
      exact (Real.sqrt_le_sqrt hprod_le).trans (hsq ▸ exp_neg_16_le)
    -- Step 5: Multi-ladder lift + intersection with probability-1 invariants
    set st0 : OracleState m' := { table := fun _ _ => none, found := false, bestNorm := D pos, bestC := fun _ => 0 }
    set B_bound : Int := max (as18ProjNorm MU D pos m' v) (as18ProjNorm MU D pos m' (-v))
    have hhit_ladders : ENNReal.ofReal (1 - 1 / 50000) ≤
        Pr{let stf ← (oracleLadders D MU pos m' ((oracleTrim_le D pos m).trans hm) AS18_ORACLE_LADDERS pi0 st0)}[stf.bestNorm ≤ B_bound] := by
      refine oracleLadders_hit_prob_ge_of_ladder D MU pos m' ((oracleTrim_le D pos m).trans hm)
        B_bound (ENNReal.ofReal (1 - 1 / 50000)) l AS18_ORACLE_LADDERS pi0 hl st0 ?_
      intro st hempty
      have hp1 : p_hit ≤ 1 := (div_le_one hP79).mpr (one_le_pow₀ (by norm_num))
      have h1 := oracleLadder_hit_prob_ge_renyi2 D MU pi_l pos m' ((oracleTrim_le D pos m).trans hm)
        R hdetR s_l hs_l_pos v hv_ne t ht AS18_ORACLE_K (one_div_nonneg.mpr hP79.le) hp1
        (by linarith only [one_div_nonneg.mpr hP109.le]) hhit_all hsum_r2 hr2_le st hempty B_bound (le_max_left _ _) (le_max_right _ _)
      exact (ENNReal.ofReal_le_ofReal (by linarith only [hsqrt_le])).trans h1
    have hnormInv := oracleLadders_normInv D MU pos m' ((oracleTrim_le D pos m).trans hm) (D pos)
      AS18_ORACLE_LADDERS pi0 st0 ⟨le_rfl, fun _ => rfl, fun h => by dsimp only [st0] at h; exact False.elim (Bool.false_ne_true h)⟩
    have hcoordInv := oracleLadders_coord60 D MU pos m' ((oracleTrim_le D pos m).trans hm) hstop' (fp_mu_abs_le hk inv)
      AS18_ORACLE_LADDERS pi0 st0 ⟨fun _ => by dsimp only [st0]; simp, fun _ _ _ h => by dsimp only [st0] at h; cases h⟩
    have hcomb2 := prEvent_and_of_eq_one _ _ _ (prEvent_and_of_eq_one _ _ _ hhit_ladders hnormInv) hcoordInv
    -- Step 6: Translate to final Blichfeldt + coordinate postcondition
    have hgs_ub : ∀ u (hu : u < m'), gsSqQ B (pos + u) (by omega) ≤ (2 : ℚ) ^ 108 * gsSqQ B pos (by omega) := by
      intro u hu
      have h1 := oracleTrim_gsSqQ_ratio hk inv hm hstop hlt2 0 u (by omega) hu; simp only [add_zero] at h1
      have h19 : (2 : ℚ) ^ 19 ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hposQ := (bStar_props B inv.hdet pos (by omega)).2.1
      exact h1.trans (mul_le_mul_of_nonneg_right h19 hposQ.le)
    have hB_bound_R : (B_bound : ℝ) / (2 : ℝ) ^ P384 ≤
        (1 + 1 / (2 : ℝ) ^ 29) * vecNormSqR R v + (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) := by
      have hv_err := as18ProjNorm_err hk inv (by omega) hstop' ((oracleTrim_le D pos m).trans hm) hgs_ub
        (fun u => (hv_cb u).trans (pow_le_pow_right₀ (by decide) (by decide)))
      have hnv_err := as18ProjNorm_err hk inv (by omega) hstop' ((oracleTrim_le D pos m).trans hm) hgs_ub
        (c := -v) (fun u => by change |-(v u)| ≤ _; rw [abs_neg]; exact (hv_cb u).trans (pow_le_pow_right₀ (by decide) (by decide)))
      have hnv_eq : projSqNormQ B pos m' hstop' (-v) = projSqNormQ B pos m' hstop' v := by
        have h1 : (projSqNormQ B pos m' hstop' (-v) : ℝ) = (projSqNormQ B pos m' hstop' v : ℝ) := by
          rw [← vecNormSqR_projBlockMat_eq B inv.hdet, ← vecNormSqR_projBlockMat_eq B inv.hdet, vecNormSqR_neg]
        exact_mod_cast h1
      rw [hnv_eq] at hnv_err
      have h1 : (as18ProjNorm MU D pos m' v : ℝ) / (2 : ℝ) ^ P384 ≤
          (1 + 1 / (2 : ℝ) ^ 29) * vecNormSqR R v + (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) := by
        rw [vecNormSqR_projBlockMat_eq B inv.hdet, h384, h88]
        have hq : (as18ProjNorm MU D pos m' v : ℚ) / (2 : ℚ) ^ FP_P ≤
          (1 + 1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m' hstop' v + (1 / (2 : ℚ) ^ 88) * gsSqQ B pos (by omega) := by
          linarith [(abs_le.mp hv_err).2]
        have hR := Rat.cast_le (K := ℝ).mpr hq; push_cast at hR; exact hR
      have h2 : (as18ProjNorm MU D pos m' (-v) : ℝ) / (2 : ℝ) ^ P384 ≤
          (1 + 1 / (2 : ℝ) ^ 29) * vecNormSqR R v + (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) := by
        rw [vecNormSqR_projBlockMat_eq B inv.hdet, h384, h88]
        have hq : (as18ProjNorm MU D pos m' (-v) : ℚ) / (2 : ℚ) ^ FP_P ≤
          (1 + 1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m' hstop' v + (1 / (2 : ℚ) ^ 88) * gsSqQ B pos (by omega) := by
          linarith [(abs_le.mp hnv_err).2]
        have hR := Rat.cast_le (K := ℝ).mpr hq; push_cast at hR; exact hR
      dsimp only [B_bound]
      rcases le_total (as18ProjNorm MU D pos m' v) (as18ProjNorm MU D pos m' (-v)) with hle | hle
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left hle]; exact h1
    have hmin_target : vecNormSqR R v ≤ (1 + 1 / (2 : ℝ) ^ P190) * ((blichNum44 m : ℝ) / 10000) * gm := by
      rw [h190]; exact (le_min hv_le_gs hv_bl).trans (hblich.2 hlt2)
    have h69_le_30 : 1 / (2 : ℝ) ^ P69 ≤ 1 / (2 : ℝ) ^ 30 := one_div_two_pow_le_s (by omega)
    have hB_le_target : (B_bound : ℝ) / (2 : ℝ) ^ P384 ≤
        (1 + 1 / (2 : ℝ) ^ 28) * ((1 + 1 / (2 : ℝ) ^ P190) * ((blichNum44 m : ℝ) / 10000) * gm) := by
      have h88_v : (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) ≤ (1 / (2 : ℝ) ^ P69) * vecNormSqR R v := by
        have hp : (2 : ℝ) ^ P88 = (2 : ℝ) ^ P69 * (2 : ℝ) ^ 19 := by rw [← pow_add, show P69 + 19 = P88 by omega]
        have h1 : (gsSqQ B pos (by omega) : ℝ) ≤ (2 : ℝ) ^ 19 * vecNormSqR R v := by
          rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 19), mul_comm] at hv_lb
        rw [hp, one_div_mul_eq_div, div_le_iff₀ (mul_pos hP69 (two_pow_pos_s 19))]
        have heq : 1 / (2 : ℝ) ^ P69 * vecNormSqR R v * ((2 : ℝ) ^ P69 * (2 : ℝ) ^ 19) = (2 : ℝ) ^ 19 * vecNormSqR R v := by
          field_simp [hP69.ne']
        linarith
      have h29 : (1 + 1 / (2 : ℝ) ^ 29) + 1 / (2 : ℝ) ^ P69 ≤ 1 + 1 / (2 : ℝ) ^ 28 := by
        linarith [show (1 + 1 / (2 : ℝ) ^ 29) + 1 / (2 : ℝ) ^ 30 ≤ 1 + 1 / (2 : ℝ) ^ 28 by norm_num]
      have h1 : (B_bound : ℝ) / (2 : ℝ) ^ P384 ≤ (1 + 1 / (2 : ℝ) ^ 28) * vecNormSqR R v := by
        have := mul_le_mul_of_nonneg_right h29 (vecNormSqR_nonneg R v); linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hmin_target (by norm_num))
    refine hcomb2.trans ?_
    rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
    refine ENNReal.tsum_le_tsum fun stf => ?_
    by_cases hgood : (stf.bestNorm ≤ B_bound ∧ OracleNormInv D MU pos m' (D pos) stf) ∧ OracleCoord60 stf
    · rw [if_pos hgood, prEvent_pure, if_pos, mul_one]
      obtain ⟨⟨hbn_le, hni⟩, hci⟩ := hgood
      refine ⟨rfl, ?_, ?_⟩
      · intro hfound
        obtain ⟨⟨u, hu⟩, hnorm_eq, hlt_D0⟩ := hni.2.2 hfound
        have hc_ne : stf.bestC ≠ 0 := fun h => hu (congrFun h u)
        have hc_err := as18ProjNorm_err hk inv (by omega) hstop' ((oracleTrim_le D pos m).trans hm) hgs_ub hci.1
        have hc_lo : (1 - 1 / (2 : ℝ) ^ 29) * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) -
            (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) ≤ (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 := by
          rw [← hnorm_eq, h384, h88]
          have hq : (1 - 1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m' hstop' stf.bestC -
              (1 / (2 : ℚ) ^ 88) * gsSqQ B pos (by omega) ≤ (as18ProjNorm MU D pos m' stf.bestC : ℚ) / (2 : ℚ) ^ FP_P := by
            linarith only [(abs_le.mp hc_err).1]
          have hR := Rat.cast_le (K := ℝ).mpr hq
          simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using hR
        have hbn_R : (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 ≤ (B_bound : ℝ) / (2 : ℝ) ^ P384 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbn_le) hP384.le
        have hc_ge_v : vecNormSqR R v ≤ (projSqNormQ B pos m' hstop' stf.bestC : ℝ) := by
          rw [← vecNormSqR_projBlockMat_eq B inv.hdet]; exact hv_min stf.bestC hc_ne
        have h88_c : (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) ≤
            (1 / (2 : ℝ) ^ P69) * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) := by
          have hp : (2 : ℝ) ^ P88 = (2 : ℝ) ^ P69 * (2 : ℝ) ^ 19 := by rw [← pow_add, show P69 + 19 = P88 by omega]
          have h1 : (gsSqQ B pos (by omega) : ℝ) ≤ (2 : ℝ) ^ 19 * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) := by
            have := hv_lb.trans hc_ge_v; rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 19), mul_comm] at this
          rw [hp, one_div_mul_eq_div, div_le_iff₀ (mul_pos hP69 (two_pow_pos_s 19))]
          have heq : 1 / (2 : ℝ) ^ P69 * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) *
              ((2 : ℝ) ^ P69 * (2 : ℝ) ^ 19) = (2 : ℝ) ^ 19 * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) := by
            field_simp [hP69.ne']
          linarith
        have hc_proj_le : (projSqNormQ B pos m' hstop' stf.bestC : ℝ) ≤ target := by
          have hnn : (0 : ℝ) ≤ (projSqNormQ B pos m' hstop' stf.bestC : ℝ) := by
            rw [← vecNormSqR_projBlockMat_eq B inv.hdet]; exact vecNormSqR_nonneg R _
          have h29 : (1 - 1 / (2 : ℝ) ^ 28 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ 29) - 1 / (2 : ℝ) ^ P69 := by
            linarith [show (1 - 1 / (2 : ℝ) ^ 28 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ 29) - 1 / (2 : ℝ) ^ 30 by norm_num]
          have h1 : (1 - 1 / (2 : ℝ) ^ 28) * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) ≤
              (1 + 1 / (2 : ℝ) ^ 28) * ((1 + 1 / (2 : ℝ) ^ P190) * ((blichNum44 m : ℝ) / 10000) * gm) := by
            have := mul_le_mul_of_nonneg_right h29 hnn; linarith
          have hcoef : (1 + 1 / (2 : ℝ) ^ 28) * (1 + 1 / (2 : ℝ) ^ P190) ≤ (1 - 1 / (2 : ℝ) ^ 28) * (10001 / 10000) := by
            have h30 : (1 + 1 / (2 : ℝ) ^ 28) * (1 + 1 / (2 : ℝ) ^ 30) ≤ (1 - 1 / (2 : ℝ) ^ 28) * (10001 / 10000) := by norm_num
            have := mul_le_mul_of_nonneg_left (show 1 + 1 / (2 : ℝ) ^ P190 ≤ 1 + 1 / (2 : ℝ) ^ 30 by linarith) (by norm_num : (0 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ 28)
            linarith
          have hbn_nn : (0 : ℝ) ≤ ((blichNum44 m : ℝ) / 10000) * gm := by positivity
          have h2 := mul_le_mul_of_nonneg_right hcoef hbn_nn
          dsimp only [target]; linarith
        have hc_le_2gs : projSqNormQ B pos m' hstop' stf.bestC ≤ 2 * gsSqQ B pos (by omega) := by
          obtain ⟨_, hD0_hi, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos < k)
          have hltR : (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 ≤ (D pos : ℝ) / (2 : ℝ) ^ P384 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt_D0.le) hP384.le
          have hD0_ub : (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 ≤ (1 + 1 / (2 : ℝ) ^ 30) * (gsSqQ B pos (by omega) : ℝ) := by
            have := mul_le_mul_of_nonneg_left (show 1 + 1 / (2 : ℝ) ^ P192 ≤ 1 + 1 / (2 : ℝ) ^ 30 by linarith) hgs0_pos.le
            linarith
          have h88_le30 : (1 / (2 : ℝ) ^ P88) * (gsSqQ B pos (by omega) : ℝ) ≤ (1 / (2 : ℝ) ^ 30) * (gsSqQ B pos (by omega) : ℝ) :=
            mul_le_mul_of_nonneg_right (one_div_two_pow_le_s (by omega)) hgs0_pos.le
          have hR : (projSqNormQ B pos m' hstop' stf.bestC : ℝ) ≤ 2 * (gsSqQ B pos (by omega) : ℝ) := by
            have hnum : (1 + 1 / (2 : ℝ) ^ 30) + 1 / (2 : ℝ) ^ 30 ≤ (1 - 1 / (2 : ℝ) ^ 29) * 2 := by norm_num
            have := mul_le_mul_of_nonneg_right hnum hgs0_pos.le; linarith
          exact_mod_cast hR
        have hcb := projSqNormQ_coord_bound hk inv hm hstop (by omega : 2 ≤ oracleTrim D pos m) stf.bestC hc_le_2gs
        exact ⟨hc_ne, hc_proj_le, hcb.1, hcb.2⟩
      · intro hnfound
        have hD0_eq := hni.2.1 hnfound
        obtain ⟨hD0_lo, _, _⟩ := fp_D_pos_R h192 h384 hk inv (by omega : pos < k)
        have hbn_R : (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 ≤ (B_bound : ℝ) / (2 : ℝ) ^ P384 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbn_le) hP384.le
        rw [hD0_eq] at hbn_R
        have hcoef : (1 + 1 / (2 : ℝ) ^ 28) * (1 + 1 / (2 : ℝ) ^ P190) ≤ (1 - 1 / (2 : ℝ) ^ P192) * (10001 / 10000) := by
          have h30 : (1 + 1 / (2 : ℝ) ^ 28) * (1 + 1 / (2 : ℝ) ^ 30) ≤ (1 - 1 / (2 : ℝ) ^ 30) * (10001 / 10000) := by norm_num
          have h1 := mul_le_mul_of_nonneg_left (show 1 + 1 / (2 : ℝ) ^ P190 ≤ 1 + 1 / (2 : ℝ) ^ 30 by linarith) (by norm_num : (0 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ 28)
          have h2 : (1 - 1 / (2 : ℝ) ^ 30 : ℝ) * (10001 / 10000) ≤ (1 - 1 / (2 : ℝ) ^ P192) * (10001 / 10000) := by linarith
          linarith
        have hbn_nn : (0 : ℝ) ≤ ((blichNum44 m : ℝ) / 10000) * gm := by positivity
        have h2 := mul_le_mul_of_nonneg_right hcoef hbn_nn
        have h1m_pos : 0 < 1 - 1 / (2 : ℝ) ^ P192 := by linarith [show 1 / (2 : ℝ) ^ 30 ≤ 1 / 2 by norm_num]
        have hmul_gs : (1 - 1 / (2 : ℝ) ^ P192) * (gsSqQ B pos (by omega) : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ P192) * target := by
          dsimp only [target]; linarith
        exact le_of_mul_le_mul_left hmul_gs h1m_pos
    · rw [if_neg hgood]; exact bot_le

/-- **End-to-End Soundness of `rv64AS18Oracle`**:
Under `FPCholeskyInv B MU D k FP_P (339/250)` (`k ≤ 64`), `2 ≤ m ≤ 44`, `pos + m ≤ k`,
and `∀ j < k, (D j : ℝ) ≤ 2^550`, with probability `≥ ENNReal.ofReal (1 - 1 / 50000)`,
`rv64AS18Oracle D MU pos m hm` returns `(m', found, c)` achieving the Blichfeldt bound
`(10001 / 10000) * (blichNum44 m / 10000) * gm`, with `|c u| ≤ 2^36` and `∑ |c u| ≤ 2^38`
whenever `found = true`. -/
theorem rv64AS18Oracle_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm2 : 2 ≤ m) (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hD_ub : ∀ j < k, (D j : ℝ) ≤ (2 : ℝ) ^ 550) :
    let m' := oracleTrim D pos m
    let hstop' : pos + m' ≤ k := by have := oracleTrim_le D pos m; omega
    let gm := (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
    let target := (10001 / 10000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * gm
    ENNReal.ofReal (1 - 1 / 50000) ≤
      Pr{let res ← rv64AS18Oracle D MU pos m hm}[
        res.1 = m' ∧
        (res.2.1 = true →
          res.2.2 ≠ 0 ∧
          (projSqNormQ B pos m' hstop' res.2.2 : ℝ) ≤ target ∧
          (∀ u : Fin m', |res.2.2 u| ≤ (2 : Int) ^ 36) ∧
          (∑ u : Fin m', (res.2.2 u).natAbs) ≤ 2 ^ 38) ∧
        (res.2.1 = false → (gsSqQ B pos (by omega) : ℝ) ≤ target)] :=
  rv64AS18Oracle_sound_gen rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hk inv hm2 hm hstop hD_ub

/-- **Probability-1 Validity Invariant for `rv64AS18Oracle`**:
With probability `1` (hence on every execution path in `support`), `rv64AS18Oracle D MU pos m hm`
returns `(m', found, c)` with `m' = oracleTrim D pos m`, and whenever `found = true`:
`2 ≤ m'`, `c ≠ 0`, `∀ u, |c u| ≤ 2^36`, and `∑ |c u| ≤ 2^38`. -/
theorem rv64AS18Oracle_valid_prob_one {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm2 : 2 ≤ m) (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k) :
    let m' := oracleTrim D pos m
    Pr{let res ← rv64AS18Oracle D MU pos m hm}[
      res.1 = m' ∧
      (res.2.1 = true →
        2 ≤ m' ∧
        res.2.2 ≠ 0 ∧
        (∀ u : Fin m', |res.2.2 u| ≤ (2 : Int) ^ 36) ∧
        (∑ u : Fin m', (res.2.2 u).natAbs) ≤ 2 ^ 38)] = 1 := by
  classical
  intro m'
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hstop' : pos + m' ≤ k := by omega
  refine le_antisymm (by
    rw [OracleComp.prEvent_eq_tsum_ite]
    exact (ENNReal.tsum_le_tsum fun x => by split_ifs <;> [exact le_rfl; exact bot_le]).trans
      (OracleComp.tsum_prEvent_eq_one _).le) ?_
  unfold rv64AS18Oracle
  dsimp only
  by_cases hlt2 : m' < 2
  · rw [dif_pos hlt2, prEvent_pure, if_pos ⟨rfl, fun h => absurd h Bool.false_ne_true⟩]
  · rw [dif_neg hlt2]
    set dmax := oracleDMax D pos m'
    set pi0 := oracleInitPi dmax
    set st0 : OracleState m' := { table := fun _ _ => none, found := false, bestNorm := D pos, bestC := fun _ => 0 }
    have hnorm1 := oracleLadders_normInv D MU pos m' (hm'_le.trans hm) (D pos)
      AS18_ORACLE_LADDERS pi0 st0 ⟨le_rfl, fun _ => rfl, fun h => by dsimp only [st0] at h; exact False.elim (Bool.false_ne_true h)⟩
    have hcoord1 := oracleLadders_coord60 D MU pos m' (hm'_le.trans hm) hstop' (fp_mu_abs_le hk inv)
      AS18_ORACLE_LADDERS pi0 st0 ⟨fun _ => by dsimp only [st0]; simp, fun _ _ _ h => by dsimp only [st0] at h; cases h⟩
    have hboth := prEvent_and_of_eq_one _ _ _ hnorm1.ge hcoord1
    refine hboth.trans ?_
    rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
    refine ENNReal.tsum_le_tsum fun stf => ?_
    by_cases hgood : OracleNormInv D MU pos m' (D pos) stf ∧ OracleCoord60 stf
    · rw [if_pos hgood, prEvent_pure, if_pos, mul_one]
      obtain ⟨hni, hci⟩ := hgood
      refine ⟨rfl, fun hfound => ?_⟩
      obtain ⟨⟨u0, hu0⟩, hnorm_eq, hlt_D0⟩ := hni.2.2 hfound
      have hc_ne : stf.bestC ≠ 0 := fun h => hu0 (congrFun h u0)
      have hgs_ub : ∀ u (hu : u < m'), gsSqQ B (pos + u) (by omega) ≤ (2 : ℚ) ^ 108 * gsSqQ B pos (by omega) := by
        intro u hu
        have h1 := oracleTrim_gsSqQ_ratio hk inv hm hstop (by omega : 2 ≤ oracleTrim D pos m) 0 u (by omega) hu; simp only [add_zero] at h1
        have h19 : (2 : ℚ) ^ 19 ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
        have hposQ := (bStar_props B inv.hdet pos (by omega)).2.1
        exact h1.trans (mul_le_mul_of_nonneg_right h19 hposQ.le)
      have herr := as18ProjNorm_err hk inv (by omega) hstop' (hm'_le.trans hm) hgs_ub hci.1
      rw [hnorm_eq] at herr
      have hgs0_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
      have hD0_ub : (stf.bestNorm : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + 1 / (2 : ℝ) ^ (30 : Nat)) * (gsSqQ B pos (by omega) : ℝ) := by
        generalize h192 : (192 : Nat) = P192
        generalize h384 : FP_P = P384
        have hP384 : (0 : ℝ) < (2 : ℝ) ^ P384 := two_pow_pos_s P384
        obtain ⟨_, hD0_hi, _⟩ := fp_D_pos_R h192.symm h384.symm hk inv (by omega : pos < k)
        have hltR : (stf.bestNorm : ℝ) / (2 : ℝ) ^ P384 ≤ (D pos : ℝ) / (2 : ℝ) ^ P384 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt_D0.le) hP384.le
        have h192_le30 : 1 / (2 : ℝ) ^ P192 ≤ 1 / (2 : ℝ) ^ (30 : Nat) := one_div_two_pow_le_s (by omega)
        have h1 := mul_le_mul_of_nonneg_left (show 1 + 1 / (2 : ℝ) ^ P192 ≤ 1 + 1 / (2 : ℝ) ^ (30 : Nat) by linarith only [h192_le30]) hgs0_pos.le
        linarith only [hltR, hD0_hi, h1]
      have h88_le30 : 1 / (2 : ℝ) ^ (88 : Nat) ≤ 1 / (2 : ℝ) ^ (30 : Nat) := one_div_two_pow_le_s (by decide)
      have herrR : (1 - 1 / (2 : ℝ) ^ (29 : Nat)) * (projSqNormQ B pos m' hstop' stf.bestC : ℝ) -
          (1 / (2 : ℝ) ^ (88 : Nat)) * (gsSqQ B pos (by omega) : ℝ) ≤ (stf.bestNorm : ℝ) / (2 : ℝ) ^ FP_P := by
        have hq : (1 - 1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m' hstop' stf.bestC -
            (1 / (2 : ℚ) ^ 88) * gsSqQ B pos (by omega) ≤ (stf.bestNorm : ℚ) / (2 : ℚ) ^ FP_P := by
          linarith [(abs_le.mp herr).1]
        have hR := Rat.cast_le (K := ℝ).mpr hq; push_cast at hR; exact hR
      have hc_le_2gs : projSqNormQ B pos m' hstop' stf.bestC ≤ 2 * gsSqQ B pos (by omega) := by
        have h88_m := mul_le_mul_of_nonneg_right h88_le30 hgs0_pos.le
        have hnum : (1 + 1 / (2 : ℝ) ^ (30 : Nat)) + 1 / (2 : ℝ) ^ (30 : Nat) ≤ (1 - 1 / (2 : ℝ) ^ (29 : Nat)) * 2 := by norm_num
        have h2 := mul_le_mul_of_nonneg_right hnum hgs0_pos.le
        have hR : (projSqNormQ B pos m' hstop' stf.bestC : ℝ) ≤ 2 * (gsSqQ B pos (by omega) : ℝ) := by
          linarith only [herrR, hD0_ub, h88_m, h2]
        exact_mod_cast hR
      have hcb := projSqNormQ_coord_bound hk inv hm hstop (by omega : 2 ≤ oracleTrim D pos m) stf.bestC hc_le_2gs
      exact ⟨by omega, hc_ne, hcb.1, hcb.2⟩
    · rw [if_neg hgood]; exact bot_le

end HermiteSVP.AS18
