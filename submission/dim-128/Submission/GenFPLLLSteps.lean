import Submission.GenFPChol

/-!
# Verified Fixed-Point LLL Sub-Loops (`fl_ldtmp`, `fl_updb`, `fl_updm`, `fl_sr`, `fl_sttmp`)

100% parameterized by `FP_N, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W, FP_DELTA_NUM, FP_DELTA_DEN`
and a track-level numeric certificate `FPParams` (reusable verbatim across `dim-512`, `dim-256`, ...).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP

private theorem int_abs_lt_pow2_of_rat {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by
  exact_mod_cast h

-- =====================================================================
-- 1. Track-level numeric certificate (`FPParams`) & Cholesky overflow bridges
-- =====================================================================

/-- Track-level numeric bounds proved once via `norm_num` in `RiscvMain.lean`. -/
structure FPParams where
  delta_num : Nat
  alpha : ℚ
  M_sq_0 : ℚ
  S1_nat : Nat
  d_swap_num : Nat
  d_swap_den : Nat
  e_half : Nat
  hP_eq : FP_P = 64 * FP_P_WORDS
  hP_words_pos : 0 < FP_P_WORDS
  hLB_pos : 0 < FP_L_B
  hLB_lt_Btmp : FP_L_B < FP_L_BTMP
  hLBtmp_le_W : FP_L_BTMP ≤ FP_L_W
  hLMU_le_W : FP_L_MU ≤ FP_L_W
  hP_le_LMU : FP_P_WORDS ≤ FP_L_MU
  hP_lt_W : FP_P_WORDS < FP_L_W
  h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W
  hN_lt : FP_N < 2 ^ 20
  hW_lt : FP_L_W < 2 ^ 10
  hdelta_den_pos : 0 < FP_DELTA_DEN
  hdelta_le : delta_num ≤ FP_DELTA_DEN
  hdelta_lt63 : delta_num < 2 ^ 63
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 1397 / 1000
  hM_pos : 0 < M_sq_0
  hS1_200 : 200 ≤ S1_nat
  hM_S1 : (1 + ((FP_N - 1 : Nat) : ℚ) * (251 / 500 : ℚ) ^ 2) * M_sq_0 ≤ (S1_nat : ℚ) ^ 2
  hP_big : (16579 / 5000 : ℚ) ^ FP_N * 45000000 ≤ (2 : ℚ) ^ FP_P
  hP_unred : 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * (S1_nat : ℚ) ≤ (2 : ℚ) ^ FP_P
  halpha_def : (delta_num : ℚ) / (FP_DELTA_DEN : ℚ) - 1 / 100000 - (48469 / 96750 : ℚ) ^ 2 ≥ 1 / alpha
  hd_swap_den_pos : 0 < d_swap_den
  hd_swap_lt : d_swap_num < d_swap_den
  hd_swap_ge : (delta_num : ℚ) / (FP_DELTA_DEN : ℚ) + 1 / 100000 ≤ (d_swap_num : ℚ) / (d_swap_den : ℚ)
  he_half_pos : 0 < e_half
  hpow_half : 2 * d_swap_num ^ e_half < d_swap_den ^ e_half
  hS1_fit_B : (S1_nat : Int) < 2 ^ (64 * FP_L_B - 1)
  hGram_fit_sum : (FP_N : Int) * (S1_nat : Int) ^ 2 < 2 ^ (64 * (2 * FP_L_B) - 1)
  hGram_fit_shift : (FP_N : Int) * (S1_nat : Int) ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1)
  hChol_R_fit : (4 * (FP_N : ℚ) + 2) * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hS1_shr : 2 * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 448
  hInvD_gt256 : (2 : ℚ) ^ 256 * (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) < (2 : ℚ) ^ FP_P
  hInvD_lt511 : (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448 < (2 : ℚ) ^ 511
  hSR_q_fit : 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * (S1_nat : ℚ) < (2 : ℚ) ^ (64 * FP_L_BTMP - 1)
  hSR_Btmp_fit : 4 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * (S1_nat : ℚ) ^ 2 < (2 : ℚ) ^ (64 * FP_L_BTMP - 1)
  hSR_MU_fit : 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * (S1_nat : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hSR_prod_fit : 4 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * (S1_nat : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hMU_store_fit : FP_P ≤ 64 * FP_L_MU
  hLov_fit : (4 * (FP_N : ℚ) + 2) * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P * (FP_DELTA_DEN : ℚ) < (2 : ℚ) ^ (64 * FP_L_W - 1)

namespace FPParams

def S1 (p : FPParams) : ℚ := (p.S1_nat : ℚ)

theorem hS1_200_q (p : FPParams) : (200 : ℚ) ≤ p.S1 := by
  unfold S1; exact_mod_cast p.hS1_200

theorem hS1_ge (p : FPParams) : (1 : ℚ) ≤ p.S1 := by
  linarith [p.hS1_200_q]

theorem hP_big_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) : (16579 / 5000 : ℚ) ^ k * 45000000 ≤ (2 : ℚ) ^ FP_P := by
  have h1 : (16579 / 5000 : ℚ) ^ k ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) hk
  linarith [p.hP_big]

theorem hP_unred_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    193500 * (391910981 / 100000000 : ℚ) ^ (k - 2) * p.S1 ≤ (2 : ℚ) ^ FP_P := by
  have h1 : (391910981 / 100000000 : ℚ) ^ (k - 2) ≤ (391910981 / 100000000 : ℚ) ^ (FP_N - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 193500 * (391910981 / 100000000 : ℚ) ^ (k - 2) * p.S1 ≤ 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * p.S1 := by
    have hnn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
    nlinarith
  exact h2.trans p.hP_unred

theorem entry_abs_le (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    ∀ r c : Fin k, |B r c| ≤ (p.S1_nat : Int) := by
  intro r c
  have hq := entry_abs_le_of_rowSqQ B r.isLt (by linarith [p.hS1_ge]) (hrows r.val r.isLt) c
  unfold S1 at hq
  exact_mod_cast hq

theorem gram_sum_fit_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    (k : Int) * (p.S1_nat : Int) ^ 2 < 2 ^ (64 * (2 * FP_L_B) - 1) := by
  have h1 : (k : Int) * (p.S1_nat : Int) ^ 2 ≤ (FP_N : Int) * (p.S1_nat : Int) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  exact lt_of_le_of_lt h1 p.hGram_fit_sum

/-- Precondition bridge for `run_comp_invd` on any diagonal entry `D a` (`a < i`) under `FPCholeskyInv`. -/
theorem invD_bounds (p : FPParams) {k i a : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (ha : a < i)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    (2 : Int) ^ 256 < D a ∧ D a < (2 : Int) ^ 511 ∧ (2 : Int) ^ (FP_P + 448) / D a < (2 : Int) ^ 511 := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hD_low := (fp_D_pos inv ha).1
  have hgs_low := fp_gsSqQ_lower inv ha
  have hgs_pos : 0 < gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1
  have ha_pow : p.alpha ^ a ≤ (1397 / 1000 : ℚ) ^ (FP_N - 1) :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) inv.halpha_le a).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hgs_ge : (1 : ℚ) ≤ (1397 / 1000 : ℚ) ^ (FP_N - 1) * gsSqQ B a (by omega) :=
    hgs_low.trans (mul_le_mul_of_nonneg_right ha_pow hgs_pos.le)
  have hD_ge_Q : (2 : ℚ) ^ FP_P ≤ (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (D a : ℚ) := by
    have h1 : (999 / 1000 : ℚ) * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P ≤ (D a : ℚ) := by
      have := (le_div_iff₀ hP_pos).mp hD_low; linarith
    have h2 : (2 : ℚ) ^ FP_P ≤ (1397 / 1000 : ℚ) ^ (FP_N - 1) * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P := by
      calc (2 : ℚ) ^ FP_P = 1 * (2 : ℚ) ^ FP_P := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hgs_ge hP_pos.le
    have h3 : (1397 / 1000 : ℚ) ^ (FP_N - 1) * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P ≤
        (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (D a : ℚ) := by
      have hpos : (0 : ℚ) ≤ (1397 / 1000 : ℚ) ^ (FP_N - 1) := by positivity
      have hsub : gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P ≤ (1000 / 999 : ℚ) * (D a : ℚ) := by linarith
      nlinarith
    exact h2.trans h3
  have hgt256_Q : (2 : ℚ) ^ 256 < (D a : ℚ) := by
    have h1 : (2 : ℚ) ^ 256 * ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ)) < (2 : ℚ) ^ FP_P := by
      linarith [p.hInvD_gt256]
    have hpos : (0 : ℚ) < (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) := by positivity
    have h2 : (2 : ℚ) ^ 256 * ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ)) <
        ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ)) * (D a : ℚ) := lt_of_lt_of_le h1 (by linarith)
    nlinarith
  have hgt256 : (2 : Int) ^ 256 < D a := by exact_mod_cast hgt256_Q
  have hD_posI : (0 : Int) < D a := lt_trans (by positivity) hgt256
  have hD_posQ : (0 : ℚ) < (D a : ℚ) := by exact_mod_cast hD_posI
  have hlt511 : D a < (2 : Int) ^ 511 := by
    have herr := inv.hD_err a ha
    have hK : (16579 / 5000 : ℚ) ^ a ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsm : 95 * ((16579 / 5000 : ℚ) ^ a / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]; linarith [p.hP_big]
    have hgs_le : gsSqQ B a (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B a (by omega) ≤ rowSqQ B a (by omega) := by
        rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
        have : 0 ≤ ∑ l : Fin a, (gsMuQ B a l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        linarith
      exact hsub.trans (hrows a (by omega))
    have hD_leQ : (D a : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      have h1 := (abs_le.mp herr).2
      have h2 : (D a : ℚ) / (2 : ℚ) ^ FP_P ≤ 2 * gsSqQ B a (by omega) := by nlinarith
      have h3 : (D a : ℚ) ≤ 2 * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P := (div_le_iff₀ hP_pos).mp h2
      nlinarith
    have hfit : (D a : ℚ) < (2 : ℚ) ^ 511 := by
      have h1 : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 511 := by
        have hc := p.hChol_R_fit
        rw [show 64 * FP_L_W - 1 = 511 by decide] at hc
        unfold S1
        have hN : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _
        have hle : 2 * (p.S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P ≤
            (4 * (FP_N : ℚ) + 2) * (p.S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hP_pos.le
        exact lt_of_le_of_lt hle hc
      exact lt_of_le_of_lt hD_leQ h1
    exact_mod_cast hfit
  have hinv_lt511 : (2 : Int) ^ (FP_P + 448) / D a < (2 : Int) ^ 511 := by
    have hmul_lt : (2 : ℚ) ^ (FP_P + 448) < (2 : ℚ) ^ 511 * (D a : ℚ) := by
      rw [pow_add]
      have h1 := p.hInvD_lt511
      have h2 : (2 : ℚ) ^ FP_P * (2 : ℚ) ^ 448 ≤
          ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448) * (D a : ℚ) := by
        have hm := mul_le_mul_of_nonneg_right hD_ge_Q (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 448)
        have heq : (1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (D a : ℚ) * (2 : ℚ) ^ 448 =
            ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448) * (D a : ℚ) := by ring
        rwa [heq] at hm
      have h3 : ((1397 / 1000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448) * (D a : ℚ) <
          (2 : ℚ) ^ 511 * (D a : ℚ) := mul_lt_mul_of_pos_right h1 hD_posQ
      exact lt_of_le_of_lt h2 h3
    have hmul_I : (2 : Int) ^ (FP_P + 448) < (2 : Int) ^ 511 * D a := by exact_mod_cast hmul_lt
    by_contra hge
    push Not at hge
    have hmul_ge : (2 : Int) ^ 511 * D a ≤ ((2 : Int) ^ (FP_P + 448) / D a) * D a :=
      mul_le_mul_of_nonneg_right hge hD_posI.le
    have hdiv := Int.mul_ediv_add_emod ((2 : Int) ^ (FP_P + 448)) (D a)
    have hmn := Int.emod_nonneg ((2 : Int) ^ (FP_P + 448)) hD_posI.ne'
    have hcomm : D a * ((2 : Int) ^ (FP_P + 448) / D a) = ((2 : Int) ^ (FP_P + 448) / D a) * D a := mul_comm _ _
    omega
  exact ⟨hgt256, hlt511, hinv_lt511⟩

theorem gram_shift_fit_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    (k : Int) * (p.S1_nat : Int) ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
  have h1 : (k : Int) * (p.S1_nat : Int) ^ 2 ≤ (FP_N : Int) * (p.S1_nat : Int) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  exact lt_of_le_of_lt h1 p.hGram_fit_shift

/-- Helper: `|gsMuQ B i j| ≤ S1 * (2349/2000)^j` under `FPCholeskyInv` and `rowSqQ B i ≤ S1^2`. -/
theorem gsMuQ_abs_le (p : FPParams) {k i j : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hi : i < k) (hj : j < i)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrow_i : rowSqQ B i hi ≤ p.S1 ^ 2) :
    |gsMuQ B i j hi (by omega)| ≤ p.S1 * (23639 / 20000 : ℚ) ^ j := by
  have hsq := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : j < k)
  have hgs_pos := (bStar_props B inv.hdet j (by omega)).2.1
  have hlow := fp_gsSqQ_lower inv hj
  have hdiv_sq : (gsMuQ B i j hi (by omega)) ^ 2 ≤ rowSqQ B i hi / gsSqQ B j (by omega) := by
    have hmu_r : gsMuQ B i j hi (by omega) = gsR B i j hi (by omega) / gsSqQ B j (by omega) := by
      unfold gsMuQ gsR gsSqQ; rfl
    rw [hmu_r, div_pow, div_le_div_iff₀ (sq_pos_of_pos hgs_pos) hgs_pos]
    nlinarith
  have hinv_le : 1 / gsSqQ B j (by omega) ≤ p.alpha ^ j := by
    rw [div_le_iff₀ hgs_pos]; linarith
  have ha_sq : p.alpha ≤ (23639 / 20000 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have ha_pow : p.alpha ^ j ≤ ((23639 / 20000 : ℚ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by linarith [inv.halpha_ge]) ha_sq j
  have hbound_sq : (gsMuQ B i j hi (by omega)) ^ 2 ≤ (p.S1 * (23639 / 20000 : ℚ) ^ j) ^ 2 := by
    calc (gsMuQ B i j hi (by omega)) ^ 2
        ≤ rowSqQ B i hi / gsSqQ B j (by omega) := hdiv_sq
      _ = rowSqQ B i hi * (1 / gsSqQ B j (by omega)) := by ring
      _ ≤ p.S1 ^ 2 * p.alpha ^ j :=
          mul_le_mul hrow_i hinv_le (by positivity) (sq_nonneg _)
      _ ≤ p.S1 ^ 2 * ((23639 / 20000 : ℚ) ^ j) ^ 2 :=
          mul_le_mul_of_nonneg_left ha_pow (sq_nonneg _)
      _ = (p.S1 * (23639 / 20000 : ℚ) ^ j) ^ 2 := by ring
  have h := sq_le_sq.mp hbound_sq
  have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
  rwa [abs_of_nonneg (mul_nonneg hS1_nn (by positivity))] at h

/-- Helper: `|MU a b| ≤ 2 ^ FP_P` for any stored entry `(a < i, b < a)` under `FPCholeskyInv`. -/
theorem mu_abs_le_powP (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha) {a b : Nat} (ha : a < i) (hb : b < a) :
    |(MU a b : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hmu := inv.hmu a b ha hb
  have herr := inv.hMU_err a b ha hb
  have hK : (16579 / 5000 : ℚ) ^ b ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by have := inv.hi; omega)
  have hsmall : 118 * ((16579 / 5000 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have habs : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by
    have htri := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
      (gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
    rw [sub_add_cancel] at htri
    linarith
  rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
  exact habs

/-- Helper: `|gsR B i j| ≤ S1 ^ 2` when all rows satisfy `rowSqQ ≤ S1 ^ 2`. -/
theorem gsR_abs_le_S1_sq (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    |gsR B i j hi hj| ≤ p.S1 ^ 2 := by
  have hsq := gsR_sq_le_rowSqQ_mul_gsSqQ B hi hj
  have hgs_le : gsSqQ B j hj ≤ rowSqQ B j hj := by
    rw [rowSqQ_eq_gsSqQ_add_sum B hdet hj]
    have hsum_nn : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val hj (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
    linarith
  have hprod : rowSqQ B i hi * gsSqQ B j hj ≤ p.S1 ^ 2 * p.S1 ^ 2 := by
    have hri_nn : 0 ≤ rowSqQ B i hi := by
      rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgj_nn : 0 ≤ gsSqQ B j hj := (bStar_props B hdet j hj).2.1.le
    exact mul_le_mul (hrows i hi) (hgs_le.trans (hrows j hj)) hgj_nn (sq_nonneg _)
  have hsq2 : (gsR B i j hi hj) ^ 2 ≤ (p.S1 ^ 2) ^ 2 := by nlinarith
  have h := sq_le_sq.mp hsq2
  rwa [abs_of_nonneg (sq_nonneg p.S1)] at h

/-- Helper: `|gramMat B i j| ≤ k * S1 ^ 2`. -/
theorem gramMat_abs_le (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) (i j : Fin k) :
    |(gramMat B i j : ℚ)| ≤ (k : ℚ) * p.S1 ^ 2 := by
  have hent := p.entry_abs_le hrows
  have h1 : |(gramMat B i j : ℚ)| ≤ ∑ c : Fin k, |(B i c : ℚ)| * |(B j c : ℚ)| := by
    unfold gramMat
    simp only [Matrix.of_apply]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun c _ => by rw [abs_mul]
  have h2 : ∑ c : Fin k, |(B i c : ℚ)| * |(B j c : ℚ)| ≤ ∑ _c : Fin k, p.S1 ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hi : |(B i c : ℚ)| ≤ p.S1 := by unfold S1; exact_mod_cast hent i c
    have hj : |(B j c : ℚ)| ≤ p.S1 := by unfold S1; exact_mod_cast hent j c
    have hnn : 0 ≤ p.S1 := by linarith [p.hS1_ge]
    nlinarith [abs_nonneg (B i c : ℚ), abs_nonneg (B j c : ℚ)]
  have h3 : ∑ _c : Fin k, p.S1 ^ 2 = (k : ℚ) * p.S1 ^ 2 := by simp
  linarith

/-- Helper: `|(a * b) / 2^P| ≤ |a| * |b| / 2^P + 1` in `ℚ`. -/
theorem int_mul_ediv_pow2_abs_le (a b : Int) (P : Nat) :
    |(((a * b) / ((2 : Int) ^ P) : Int) : ℚ)| ≤ |(a : ℚ)| * |(b : ℚ)| / (2 : ℚ) ^ P + 1 := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hP_posI : (0 : Int) < (2 : Int) ^ P := by positivity
  have hdiv := Int.mul_ediv_add_emod (a * b) ((2 : Int) ^ P)
  have hmnn := Int.emod_nonneg (a * b) hP_posI.ne'
  have hmlt := Int.emod_lt_of_pos (a * b) hP_posI
  have hQ : ((a : ℚ) * (b : ℚ)) = (2 : ℚ) ^ P * (((a * b) / ((2 : Int) ^ P) : Int) : ℚ) +
      (((a * b) % ((2 : Int) ^ P) : Int) : ℚ) := by exact_mod_cast hdiv.symm
  have hrem_lt : |(((a * b) % ((2 : Int) ^ P) : Int) : ℚ)| ≤ (2 : ℚ) ^ P := by
    rw [abs_of_nonneg (by exact_mod_cast hmnn)]; exact_mod_cast hmlt.le
  have hq : (((a * b) / ((2 : Int) ^ P) : Int) : ℚ) =
      (a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P - (((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P := by
    field_simp [hP_pos.ne']; linarith
  rw [hq]
  have htri := abs_sub ((a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P) ((((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)
  have h1 : |(a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P| = |(a : ℚ)| * |(b : ℚ)| / (2 : ℚ) ^ P := by
    rw [abs_div, abs_mul, abs_of_pos hP_pos]
  have h2 : |(((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| ≤ 1 := by
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos]; exact hrem_lt
  linarith

/-- Helper: `|R_row| < 2^(64*FP_L_W - 1)` implies `-(2^(64*(2*FP_L_W)-1)) + 1 < R_row * 2^FP_P`. -/
theorem r_mul_powP_gt_lo (p : FPParams) {r : Int}
    (hr : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ r ∧ r < 2 ^ (64 * FP_L_W - 1)) :
    -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < r * (2 : Int) ^ FP_P := by
  have hP_le : FP_P ≤ 64 * FP_L_W - 64 := by have := p.hP_eq; have := p.hP_lt_W; omega
  have hpowP : (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 64) :=
    pow_le_pow_right₀ (by decide) hP_le
  have hprod : (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ (64 * FP_L_W - 64) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) - 1 := by
    rw [← pow_add]
    have h1 : (2 : Int) ^ (64 * FP_L_W - 1 + (64 * FP_L_W - 64)) * 2 ≤ (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by decide) (by have := p.hP_lt_W; omega)
    have hpos : (2 : Int) ≤ (2 : Int) ^ (64 * FP_L_W - 1 + (64 * FP_L_W - 64)) := by
      calc (2 : Int) = (2 : Int) ^ 1 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by decide) (by have := p.hP_lt_W; omega)
    linarith
  have hmul : -(2 ^ (64 * FP_L_W - 1) : Int) * (2 : Int) ^ (64 * FP_L_W - 64) ≤ r * (2 : Int) ^ FP_P := by
    have h1 : -(2 ^ (64 * FP_L_W - 1) : Int) * (2 : Int) ^ FP_P ≤ r * (2 : Int) ^ FP_P :=
      mul_le_mul_of_nonneg_right hr.1 (by positivity)
    have h2 : (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ (64 * FP_L_W - 64) :=
      mul_le_mul_of_nonneg_left hpowP (by positivity)
    linarith
  linarith

/-- Bridge for `run_fp_chol_row` in UNREDUCED mode (`mode = 0`): proves ALL overflow bounds + accuracy! -/
theorem chol_unred_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        91 * ((391910981 / 100000000 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤
        188 * ((391910981 / 100000000 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (fp_D_pos inv hj).2
  have hgs_le_S1 : ∀ j (hj : j < i), gsSqQ B j (by omega) ≤ p.S1 ^ 2 := fun j hj => by
    have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
      rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
      have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
      linarith
    exact hsub.trans (hrows j (by omega))
  have hP_unred69 : 91 * ((391910981 / 100000000 : ℚ) ^ (k - 2) * p.S1) ≤ (2 : ℚ) ^ FP_P := by
    have h1 := p.hP_unred_k hk
    have hnn : 0 ≤ (391910981 / 100000000 : ℚ) ^ (k - 2) * p.S1 := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have herr := fp_cholesky_unreduced_err inv hi hS1_ge (hrows i hi) hgs_le_S1 hP_unred69 p.hS1_shr R_row MU_row
    (fun j hj => by
      have h := fpCholR_eq B MU D i FP_P hi (j := j) (by omega)
      simp only [hj, ite_true] at h; exact h)
    (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr j hj).1
    have h2 := p.gsR_abs_le_S1_sq inv.hdet hrows hi (by omega : j < k)
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        linarith
      exact hsub.trans (hrows j (by omega))
    have hU : 91 * ((391910981 / 100000000 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have hUj : (391910981 / 100000000 : ℚ) ^ j ≤ (391910981 / 100000000 : ℚ) ^ (FP_N - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
      have hUnn : (0 : ℚ) ≤ (391910981 / 100000000 : ℚ) ^ j := by positivity
      have : 91 * ((391910981 / 100000000 : ℚ) ^ j * p.S1) ≤ 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * p.S1 := by
        calc 91 * ((391910981 / 100000000 : ℚ) ^ j * p.S1) = (91 * (391910981 / 100000000 : ℚ) ^ j) * p.S1 := by ring
          _ ≤ (193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2)) * p.S1 :=
              mul_le_mul_of_nonneg_right (by have : (0 : ℚ) ≤ (391910981 / 100000000 : ℚ) ^ j := by { positivity }; linarith) hS1_nn
          _ = 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1.le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i, ∀ t < j,
      |(((MU j t * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (MU j t) (R_row t) FP_P
    have hmu := p.mu_abs_le_powP hk inv hj ht
    have hr := hR_abs t (by omega)
    have hprod : |(MU j t : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht => by
          simp only [hj, ite_true]
          exact hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
      dsimp only [q]; simp only [hj, ite_true]; exact hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN1 : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j hj j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have hmu_err := (herr j hj).2
    have hmu_mag : |gsMuQ B i j hi (by omega)| ≤ p.S1 * (23639 / 20000 : ℚ) ^ j :=
      p.gsMuQ_abs_le hi hj inv (hrows i hi)
    have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
    have hU : 188 * ((391910981 / 100000000 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have hUj : (391910981 / 100000000 : ℚ) ^ j ≤ (391910981 / 100000000 : ℚ) ^ (FP_N - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hUnn : (0 : ℚ) ≤ (391910981 / 100000000 : ℚ) ^ j := by positivity
      have : 188 * ((391910981 / 100000000 : ℚ) ^ j * p.S1) ≤ 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * p.S1 := by
        calc 188 * ((391910981 / 100000000 : ℚ) ^ j * p.S1) = (188 * (391910981 / 100000000 : ℚ) ^ j) * p.S1 := by ring
          _ ≤ (193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2)) * p.S1 :=
              mul_le_mul_of_nonneg_right (by have : (0 : ℚ) ≤ (391910981 / 100000000 : ℚ) ^ j := by { positivity }; linarith) hS1_nn
          _ = 193500 * (391910981 / 100000000 : ℚ) ^ (FP_N - 2) * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)) (gsMuQ B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hpow248 : (23639 / 20000 : ℚ) ^ j ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h248_ge : (1 : ℚ) ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) := one_le_pow₀ (by norm_num)
    have habsQ : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1 : |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 := by
        have hps1 : p.S1 * (23639 / 20000 : ℚ) ^ j ≤ p.S1 * (23639 / 12500 : ℚ) ^ (FP_N - 2) :=
          mul_le_mul_of_nonneg_left hpow248 hS1_nn
        have h1_le : (1 : ℚ) ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 := by
          calc (1 : ℚ) = 1 * 1 := by ring
            _ ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 := mul_le_mul h248_ge p.hS1_ge (by norm_num) (by positivity)
        linarith
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
      exact lt_of_le_of_lt h1 p.hSR_MU_fit
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat habsQ
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hMU_fit, herr⟩

/-- Bridge for `run_fp_chol_row` in REDUCED mode (`mode = 1`): proves ALL overflow bounds + accuracy! -/
theorem chol_red_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, |R_row j| < D j) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        68 * ((16579 / 5000 : ℚ) ^ j / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤ 117 * ((16579 / 5000 : ℚ) ^ j / (2 : ℚ) ^ FP_P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      68 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (fp_D_pos inv hj).2
  have hgs_shr : ∀ j (hj : j < i), gsSqQ B j (by omega) * (2 : ℚ) ^ FP_P ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 448 := fun j hj => by
    have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
      rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
      have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
      linarith
    have hle : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := hsub.trans (hrows j (by omega))
    have h2 : gsSqQ B j (by omega) * (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      nlinarith [sq_nonneg p.S1]
    exact h2.trans p.hS1_shr
  have herr := fp_cholesky_reduced_err inv hi hmu_i hgs_shr R_row MU_row
    (fun j hj => fpCholR_eq B MU D i FP_P hi hj) (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr.1 j hj).1
    have h2 := p.gsR_abs_le_S1_sq inv.hdet hrows hi (by omega : j < k)
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        linarith
      exact hsub.trans (hrows j (by omega))
    have hK : 68 * ((16579 / 5000 : ℚ) ^ j / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have hKj : (16579 / 5000 : ℚ) ^ j ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1.le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hdivskip : ∀ j < i, |R_row j| < D j := by
    intro j hj
    have hgs_pos : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have h1 := (herr.1 j hj).1
    have hK : 68 * ((16579 / 5000 : ℚ) ^ j / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hKj : (16579 / 5000 : ℚ) ^ j ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have hr_abs : |gsR B i j hi (by omega)| ≤ (251 / 500 : ℚ) * gsSqQ B j (by omega) := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, abs_mul, abs_of_pos hgs_pos]
      exact mul_le_mul_of_nonneg_right (hmu_i j hj) hgs_pos.le
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hD_low := (fp_D_pos inv hj).1
    have hlt_q : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| < (D j : ℚ) / (2 : ℚ) ^ FP_P := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_lt_div_iff_of_pos_right hP_pos] at hlt_q
    exact_mod_cast hlt_q
  have hMUr_abs : ∀ t < i, |(MU_row t : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    intro t ht
    have h1 := (herr.1 t ht).2
    have h2 := hmu_i t ht
    have hK : 117 * ((16579 / 5000 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hKt : (16579 / 5000 : ℚ) ^ t ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)) (gsMuQ B i t hi (by omega))
    rw [sub_add_cancel] at htri
    have habs : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i + 1, ∀ t < j,
      |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (if j < i then MU j t else MU_row t) (R_row t) FP_P
    have hmu : |((if j < i then MU j t else MU_row t : Int) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      split_ifs with hji
      · exact p.mu_abs_le_powP hk inv hji ht
      · exact hMUr_abs t (by omega)
    have hr := hR_abs t (by omega)
    have hprod : |((if j < i then MU j t else MU_row t : Int) : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht =>
          hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j (by omega) j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have h1 := hMUr_abs j hj
    have hlt : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h2 : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) :=
        pow_lt_pow_right₀ (by norm_num) (by have := p.hP_eq; have := p.hP_lt_W; omega)
      linarith
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hdivskip, hMU_fit, herr.1, herr.2⟩

end FPParams

-- =====================================================================
-- 2. Cycle bounds & memory frames for size-reduction sub-loops
-- =====================================================================

def cyFPLdtmp (k : Nat) : Nat := 4 + k * (21 + (7 + 9 * FP_L_BTMP))

def cyFPUpdb (k : Nat) : Nat := 12 + 63 * k

def cyFPUpdm (k : Nat) : Nat :=
  5 + k * (48 + 28 + cyBiMulS10 + (4 + 15 * FP_L_W))

def cyFPSRStep (k j : Nat) : Nat :=
  59 + 32 * FP_L_W + cyFPUpdb k + cyFPUpdm j

def cyFPSRLoop (k : Nat) : Nat → Nat
  | 0 => 2
  | j + 1 => cyFPSRStep k j + cyFPSRLoop k j

theorem cyFPSRLoop_mono {k : Nat} : ∀ {a b : Nat}, a ≤ b → cyFPSRLoop k a ≤ cyFPSRLoop k b := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [cyFPSRLoop]; omega

def cyFPSR (k : Nat) : Nat :=
  15 + cyFPSRLoop k (k - 1)

def cyFPSRAt (k i : Nat) : Nat :=
  3 + cyFPSRLoop k i

def cyFPSttmp (k : Nat) : Nat := 4 + k * (21 + (7 + 9 * FP_L_BTMP))

/-- Memory frame for `fl_updb` (`1053..1095`): touches only `sb+232`, `MulsHdr`,
`tb+9*8*FP_L_BTMP..tb+11*8*FP_L_BTMP`, `slot 14..17`, and `B_tmp`
(leaves `slot 4` (`q`), `slot 13`, `B`, `D`, `MU`, `MU_row`, `T_ONE`, and `sb+0,64,72,96..120` untouched!). -/
def FPUpdbMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a (lay.tb + 9 * (8 * FP_L_BTMP)) (lay.tb + 11 * (8 * FP_L_BTMP)) ∨
  InRange a (lay.slot 14) (lay.slot 18) ∨
  InRange a lay.rBase lay.muRowBase

/-- Memory frame for `fl_updm` (`1096..1137`): touches only `sb+80`, `MulsHdr`, `slot 9..17`, and `MU_row[0..j-1]`. -/
def FPUpdmMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a (lay.slot 9) (lay.slot 18) ∨
  InRange a lay.muRowBase (lay.muRowAddr j)

/-- Body memory frame for `fl_sr` (leaves `sb + 72` untouched for the `j` decrement at `1138`). -/
def FPSRBodyMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 20) ∨
  InRange a lay.rBase lay.muRowBase ∨
  InRange a lay.muRowBase lay.muBase

/-- Memory frame for `fl_sr` (`1008..1141`): leaves `B`, `D`, `MU`, `T_ONE`, and `sb+0,64,96..120` untouched. -/
def FPSRMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 72 ∨ FPSRBodyMod lay a

theorem not_fpSRBodyMod_sb72 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPSRBodyMod lay (lay.sb + 72) := by
  intro h
  simp only [FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h <;> omega

/-- Global memory frame for `fplll_run` (`967..1320`): leaves `outBase`, `T_ONE`, and `sb+96,104,112,120` untouched. -/
def FPLLLMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb ∨ a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ FPCholMod lay a ∨
  InRange a lay.bBase (lay.bBase + k * lay.bStride) ∨ InRange a lay.dBase lay.sbEnd

theorem not_fpSRMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120 ∨ off = 240) :
    ¬FPSRMod lay (lay.sb + off) := by
  intro h
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem not_fpSRMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPSRMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPSRMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hlt := lay.bAddr_lt_sb hr hc ht
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPSRMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  have hd_le : lay.dBase ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega
  have hmr_le : lay.muRowBase ≤ lay.muBase := by
    simp only [FPLayout.muBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬FPSRMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.rBase := by
    have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.tb]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hr_le : lay.rBase ≤ lay.muRowBase := by
    simp only [FPLayout.muRowBase]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

-- =====================================================================
-- 3. Verified `fl_ldtmp` (`988..1007` -> `1008`)
-- =====================================================================

private theorem fl_ldtmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (21 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (21 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.muRowBase) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs h64 h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 990) (addr := lay.sb + 232) (by omega) hpc dec_990
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 991) (target := 1008) (by omega) hpc1 dec_991
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 991) (off := 68) (target := 1008) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hB_mem hdone
    have hck : c < k := by omega
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hb_ok := lay.bAddr_ok hi hck
    -- 990: LD x5, 232(x21)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 990) (addr := lay.sb + 232) (by omega) hpc dec_990
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 991: BGE x5, x8, fl_ldtmp_d (not taken)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 991) (target := 992) (by omega) hpc1 dec_991
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 992..994: x10 = btmpAddr c
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 992) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc2 dec_992 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 993) (rd := .x6)
      (by omega) hpc3 dec_993 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 994) (rd := .x10)
      (by omega) hpc4 dec_994 ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))) hx6_4 (by decide)
    -- 995..1000: x11 = bAddr i c
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 995) (addr := lay.sb + 64) (by omega) hpc5 dec_995
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_5 : rdW s5 (lay.sb + 64) = BitVec.ofNat 64 i := by
      simp only [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact h64
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_mul_nat_ex (idx := 996) (rd := .x7)
      (by omega) hpc6 dec_996 (hx7_6.trans h64_5)
      ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_add_nat_ex (idx := 997) (rd := .x7)
      (by omega) hpc7 dec_997
      ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))))))
      hx7_7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_li_nat_ex (idx := 998) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc8 dec_998 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_mul_nat_ex (idx := 999) (rd := .x28)
      (by omega) hpc9 dec_999
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))))))
      hx28_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 1000) (rd := .x11)
      (by omega) hpc10 dec_1000 ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)) hx28_10 (by decide)
    -- 1001..1003: bi_sext(btmpAddr c, bAddr i c, FP_L_B, FP_L_BTMP)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1001) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_1001 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 1002) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpc12 dec_1002 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1003) (target := 773) (rd := .x1) (by omega) hpc13 dec_1003
      (pc_jal_bwd (idx := 1003) (off := 2096232) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ k * k := by
        have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [FPLayout.bAddr, FPLayout.bStride]; ring
      have heq2 : lay.bBase + k * lay.bStride = lay.bBase + 8 * (k * k * FP_L_B) := by
        simp only [FPLayout.bStride]; ring
      have hle_sb := lay.bBase_end_le_sb
      simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.btmpAddr c) (src := lay.bAddr i c) (Ls := FP_L_B) (Ld := FP_L_BTMP) (ret := 1004)
      hbtmp_ok hb_ok.toRead (Or.inr (Or.inr hdisj)) p.hLB_pos (by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega)
      (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)))))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : FPRegs lay s14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.2.2.1).trans
            ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : FPRegs lay s15 := FPRegs.of_leaf hreg15 hregs14
    -- 1004..1007: c := c + 1; J fl_ldtmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 1004) (addr := lay.sb + 232) (by omega) hpc15 dec_1004
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem15.rdW_eq (by omega) (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        show rdW s14 (lay.sb + 232) = rdW s (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm14_s], h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 1005) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_1005 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 1006) (addr := lay.sb + 232) (by omega) hpc17 dec_1006
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 1007) (target := 990) (by omega) hpc18 dec_1007
      (pc_jal_bwd (idx := 1007) (off := 2097084) (target := 990) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, FPLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hbtmp_c : getS s19 (lay.btmpAddr c) FP_L_BTMP = B ⟨i, hi⟩ ⟨c, hck⟩ := by
      have heq1 : getS s19 (lay.btmpAddr c) FP_L_BTMP = getS s15 (lay.btmpAddr c) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h18 := hfr18 (lay.btmpAddr c + 8 * t) (by have := hbtmp_ok.lt_pow64; omega)
          (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      rw [heq1, hsext15 p.hLB_lt_Btmp.le]
      rw [show getS s14 (lay.bAddr i c) FP_L_B = getS s (lay.bAddr i c) FP_L_B from
        getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
      exact hB_mem i c hi hck
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.muRowBase) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.muRowBase,
            FPLayout.rBase, FPLayout.dBase, FPLayout.tb] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ hck
          have hkv : k * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) :=
            Nat.mul_le_mul_left k (by unfold FP_L_BTMP FP_L_W; decide)
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [show rdW s19 (lay.sb + 232) = rdW s18 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm19], hwr18, hx5_17])
      (fun r j hr hj => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
          have hlt := lay.bAddr_lt_sb hr hj ht
          intro h; rcases h with h|h
          · omega
          · simp only [InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb] at h; omega)]
        exact hB_mem r j hr hj)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c
        · rw [hmem_step.getS_eq (lay.btmpAddr_ok (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.btmpAddr] at h
              have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ c * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_B FP_L_BTMP = FP_L_BTMP := Nat.max_eq_right p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_ldtmp` (`988..1007` -> `1008`): loads `B[i][0..k-1]` into `B_tmp[0..k-1]`. -/
theorem run_fl_ldtmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {s : State} {i : Nat} (hi : i < k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 988))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPLdtmp k) (cyFPLdtmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.muRowBase) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 988) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_988 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 989) (addr := lay.sb + 232) (by omega) hpc1 dec_989
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.muRowBase) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := fl_ldtmp_loop lay p B hi k 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.muRowBase, FPLayout.bBase, FPLayout.tb]; omega), h64])
    (hwr2.trans hx5_1)
    (fun r j hr hj => by
      rw [hmem2.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
        have hlt := lay.bAddr_lt_sb hr hj ht
        intro h; rcases h with h|h
        · omega
        · simp only [InRange, FPLayout.btmpBase, FPLayout.muRowBase, FPLayout.tb] at h; omega)]
      exact hB_mem r j hr hj)
    (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.muRowBase) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [FPLayout.btmpAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPLdtmp; omega) (by unfold cyFPLdtmp; omega), hpcf, hregsf, hmem2.trans hmemf', hdonef⟩

-- =====================================================================
-- 4. Verified native `4×1` `fl_updb` (`1045 -> 1699..1763 -> 1096`)
-- =====================================================================

private def u4 (w0 w1 w2 w3 : BitVec 64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192

private theorem getU_4_eq (s : State) (ptr : Nat) :
    getU s ptr 4 = u4 (rdW s ptr) (rdW s (ptr + 8)) (rdW s (ptr + 16)) (rdW s (ptr + 24)) := by
  simp only [getU, u4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring_nf

private theorem bv64_and_srai63 (q b : BitVec 64) :
    q &&& b.sshiftRight 63 = if b.toNat < 2 ^ 63 then 0#64 else q := by
  have hs := bv64_srai63_val b
  have hmask : b.sshiftRight 63 = if b.toNat < 2 ^ 63 then 0#64 else BitVec.ofInt 64 (-1) := by
    apply BitVec.eq_of_toNat_eq
    rw [hs]
    split_ifs <;> decide
  rw [hmask]
  split_ifs with h
  · exact BitVec.and_zero
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hone : (BitVec.ofInt 64 (-1)).getLsbD k = true := by
      have : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := by decide
      rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hk
    rw [BitVec.getLsbD_and, hone, Bool.and_true]

private theorem sub64_borrow_eq (a b : BitVec 64) :
    let bw : BitVec 64 := if a.toNat < b.toNat then 1#64 else 0#64
    ((a - b).toNat : Int) + (b.toNat : Int) = (a.toNat : Int) + (bw.toNat : Int) * (2 ^ 64 : Int) := by
  intro bw
  have ha := a.isLt; have hb := b.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  dsimp only [bw]
  by_cases h : a.toNat < b.toNat
  · rw [if_pos h, h10.1]; omega
  · rw [if_neg h, h10.2]; omega

private theorem sub64_mid_borrow_eq (t p bw : BitVec 64) (hbw : bw.toNat ≤ 1) :
    let b1 : BitVec 64 := if t.toNat < p.toNat then 1#64 else 0#64
    let ta := t - p
    let b2 : BitVec 64 := if ta.toNat < bw.toNat then 1#64 else 0#64
    let r := ta - bw
    let bw' := b1 + b2
    bw'.toNat ≤ 1 ∧
    (r.toNat : Int) + (p.toNat : Int) + (bw.toNat : Int) = (t.toNat : Int) + (bw'.toNat : Int) * (2 ^ 64 : Int) := by
  intro b1 ta b2 r bw'
  have ht := t.isLt; have hp := p.isLt; have hta_lt := ta.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have h1 := sub64_borrow_eq t p
  have h2 := sub64_borrow_eq ta bw
  have hb1_le : b1.toNat ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
  have hb2_le : b2.toNat ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
  have hnot_both : ¬(b1.toNat = 1 ∧ b2.toNat = 1) := by
    rintro ⟨hb1, hb2⟩
    have hlt1 : t.toNat < p.toNat := by dsimp only [b1] at hb1; split_ifs at hb1 <;> omega
    have hlt2 : ta.toNat < bw.toNat := by dsimp only [b2] at hb2; split_ifs at hb2 <;> omega
    have : ta.toNat = 2 ^ 64 + t.toNat - p.toNat := by
      have hr : ta.toNat = (2 ^ 64 - p.toNat + t.toNat) % 2 ^ 64 := BitVec.toNat_sub t p
      omega
    omega
  have hbw'_t : bw'.toNat = b1.toNat + b2.toNat := by
    dsimp only [bw']; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  rw [hbw'_t]; push_cast; linarith [h1, h2]

private theorem add64_carry_eq (a b : BitVec 64) :
    let c : BitVec 64 := if (a + b).toNat < b.toNat then 1#64 else 0#64
    ((a + b).toNat : Int) + (c.toNat : Int) * (2 ^ 64 : Int) = (a.toNat : Int) + (b.toNat : Int) := by
  intro c
  have ha := a.isLt; have hb := b.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  dsimp only [c]
  by_cases h : (a + b).toNat < b.toNat
  · rw [if_pos h, h10.1]; omega
  · rw [if_neg h, h10.2]; omega

set_option exponentiation.threshold 512 in
private theorem mul4x1_sub_mod256 (q0 q1 q2 q3 b t0 t1 t2 t3 : BitVec 64) :
    let p0 := q0 * b
    let h0 := rv64_mulhu q0 b
    let p1 := q1 * b
    let h1 := rv64_mulhu q1 b
    let p2 := q2 * b
    let h2 := rv64_mulhu q2 b
    let p3 := q3 * b
    let m1 := p1 + h0
    let c1 : BitVec 64 := if m1.toNat < h0.toNat then 1#64 else 0#64
    let m2a := p2 + h1
    let c2a : BitVec 64 := if m2a.toNat < h1.toNat then 1#64 else 0#64
    let m2 := m2a + c1
    let c2b : BitVec 64 := if m2.toNat < c1.toNat then 1#64 else 0#64
    let m3 := p3 + h2 + c2a + c2b
    let ms := b.sshiftRight 63
    let a1 := q0 &&& ms
    let a2 := q1 &&& ms
    let a3 := q2 &&& ms
    let bw1 : BitVec 64 := if m1.toNat < a1.toNat then 1#64 else 0#64
    let pr1 := m1 - a1
    let bw2a : BitVec 64 := if m2.toNat < a2.toNat then 1#64 else 0#64
    let pr2a := m2 - a2
    let bw2b : BitVec 64 := if pr2a.toNat < bw1.toNat then 1#64 else 0#64
    let pr2 := pr2a - bw1
    let pr3 := m3 - a3 - bw2a - bw2b
    let sbw0 : BitVec 64 := if t0.toNat < p0.toNat then 1#64 else 0#64
    let rv0 := t0 - p0
    let sbw1a : BitVec 64 := if t1.toNat < pr1.toNat then 1#64 else 0#64
    let t1a := t1 - pr1
    let sbw1b : BitVec 64 := if t1a.toNat < sbw0.toNat then 1#64 else 0#64
    let rv1 := t1a - sbw0
    let sbw1 := sbw1a + sbw1b
    let sbw2a : BitVec 64 := if t2.toNat < pr2.toNat then 1#64 else 0#64
    let t2a := t2 - pr2
    let sbw2b : BitVec 64 := if t2a.toNat < sbw1.toNat then 1#64 else 0#64
    let rv2 := t2a - sbw1
    let sbw2 := sbw2a + sbw2b
    let rv3 := t3 - pr3 - sbw2
    let bs : Int := if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - (2 ^ 64 : Int)
    ((u4 rv0 rv1 rv2 rv3 : Int) - ((u4 t0 t1 t2 t3 : Int) - (u4 q0 q1 q2 q3 : Int) * bs)) % (2 ^ 256 : Int) = 0 := by
  intro p0 h0 p1 h1 p2 h2 p3 m1 c1 m2a c2a m2 c2b m3 ms a1 a2 a3 bw1 pr1 bw2a pr2a bw2b pr2 pr3
    sbw0 rv0 sbw1a t1a sbw1b rv1 sbw1 sbw2a t2a sbw2b rv2 sbw2 rv3 bs
  have hmul0 : (p0.toNat : Int) + (h0.toNat : Int) * (2 ^ 64 : Int) = (q0.toNat : Int) * (b.toNat : Int) := by
    have ha : p0.toNat = (q0.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul q0 b
    have hb : h0.toNat = (q0.toNat * b.toNat) / 2 ^ 64 := by
      dsimp only [h0]; rw [rv64_mulhu_eq, bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' q0.isLt b.isLt))]
    have : p0.toNat + h0.toNat * 2 ^ 64 = q0.toNat * b.toNat := by omega
    exact_mod_cast this
  have hmul1 : (p1.toNat : Int) + (h1.toNat : Int) * (2 ^ 64 : Int) = (q1.toNat : Int) * (b.toNat : Int) := by
    have ha : p1.toNat = (q1.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul q1 b
    have hb : h1.toNat = (q1.toNat * b.toNat) / 2 ^ 64 := by
      dsimp only [h1]; rw [rv64_mulhu_eq, bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' q1.isLt b.isLt))]
    have : p1.toNat + h1.toNat * 2 ^ 64 = q1.toNat * b.toNat := by omega
    exact_mod_cast this
  have hmul2 : (p2.toNat : Int) + (h2.toNat : Int) * (2 ^ 64 : Int) = (q2.toNat : Int) * (b.toNat : Int) := by
    have ha : p2.toNat = (q2.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul q2 b
    have hb : h2.toNat = (q2.toNat * b.toNat) / 2 ^ 64 := by
      dsimp only [h2]; rw [rv64_mulhu_eq, bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' q2.isLt b.isLt))]
    have : p2.toNat + h2.toNat * 2 ^ 64 = q2.toNat * b.toNat := by omega
    exact_mod_cast this
  have hmul3 : (p3.toNat : Int) = (q3.toNat : Int) * (b.toNat : Int) - (2 ^ 64 : Int) * (((q3.toNat * b.toNat) / 2 ^ 64 : Nat) : Int) := by
    have ha : p3.toNat = (q3.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul q3 b
    have : p3.toNat + (q3.toNat * b.toNat) / 2 ^ 64 * 2 ^ 64 = q3.toNat * b.toNat := by omega
    have hZ : (p3.toNat : Int) + (((q3.toNat * b.toNat) / 2 ^ 64 : Nat) : Int) * (2 ^ 64 : Int) = (q3.toNat : Int) * (b.toNat : Int) := by exact_mod_cast this
    linarith
  have hm1_eq := add64_carry_eq p1 h0
  have hm2a_eq := add64_carry_eq p2 h1
  have hm2_eq := add64_carry_eq m2a c1
  have hm3a_eq := add64_carry_eq p3 h2
  have hm3b_eq := add64_carry_eq (p3 + h2) c2a
  have hm3c_eq := add64_carry_eq (p3 + h2 + c2a) c2b
  have hpr1_eq := sub64_borrow_eq m1 a1
  have hpr2a_eq := sub64_borrow_eq m2 a2
  have hpr2_eq := sub64_borrow_eq pr2a bw1
  have hpr3a_eq := sub64_borrow_eq m3 a3
  have hpr3b_eq := sub64_borrow_eq (m3 - a3) bw2a
  have hpr3c_eq := sub64_borrow_eq (m3 - a3 - bw2a) bw2b
  have hrv0_eq := sub64_borrow_eq t0 p0
  have hsbw0_le : sbw0.toNat ≤ 1 := by dsimp only [sbw0]; split_ifs <;> decide
  have hrv1_mid := sub64_mid_borrow_eq t1 pr1 sbw0 hsbw0_le
  have hrv2_mid := sub64_mid_borrow_eq t2 pr2 sbw1 hrv1_mid.1
  have hrv3a_eq := sub64_borrow_eq t3 pr3
  have hrv3b_eq := sub64_borrow_eq (t3 - pr3) sbw2
  have ha1_eq : (a1.toNat : Int) = if b.toNat < 2 ^ 63 then 0 else (q0.toNat : Int) := by
    dsimp only [a1, ms]; rw [bv64_and_srai63]; split_ifs <;> simp
  have ha2_eq : (a2.toNat : Int) = if b.toNat < 2 ^ 63 then 0 else (q1.toNat : Int) := by
    dsimp only [a2, ms]; rw [bv64_and_srai63]; split_ifs <;> simp
  have ha3_eq : (a3.toNat : Int) = if b.toNat < 2 ^ 63 then 0 else (q2.toNat : Int) := by
    dsimp only [a3, ms]; rw [bv64_and_srai63]; split_ifs <;> simp
  set K3 : Int := (((q3.toNat * b.toNat) / 2 ^ 64 : Nat) : Int)
  set cm3a : Int := ((if (p3 + h2).toNat < h2.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set cm3b : Int := ((if (p3 + h2 + c2a).toNat < c2a.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set cm3c : Int := ((if (p3 + h2 + c2a + c2b).toNat < c2b.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set bp3a : Int := ((if m3.toNat < a3.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set bp3b : Int := ((if (m3 - a3).toNat < bw2a.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set bp3c : Int := ((if (m3 - a3 - bw2a).toNat < bw2b.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set bt3a : Int := ((if t3.toNat < pr3.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  set bt3b : Int := ((if (t3 - pr3).toNat < sbw2.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)
  by_cases hsign : b.toNat < 2 ^ 63
  · have ha1z : (a1.toNat : Int) = 0 := by rw [ha1_eq, if_pos hsign]
    have ha2z : (a2.toNat : Int) = 0 := by rw [ha2_eq, if_pos hsign]
    have ha3z : (a3.toNat : Int) = 0 := by rw [ha3_eq, if_pos hsign]
    have hbsz : bs = (b.toNat : Int) := if_pos hsign
    have heq : (u4 rv0 rv1 rv2 rv3 : Int) - ((u4 t0 t1 t2 t3 : Int) - (u4 q0 q1 q2 q3 : Int) * bs) =
        (2 ^ 256 : Int) * (K3 + cm3a + cm3b + cm3c - bp3a - bp3b - bp3c + bt3a + bt3b) := by
      simp only [u4]; push_cast; rw [hbsz]
      linear_combination hrv0_eq + (2 ^ 64 : Int) * hrv1_mid.2 + (2 ^ 128 : Int) * hrv2_mid.2 +
        (2 ^ 192 : Int) * (hrv3a_eq + hrv3b_eq) -
        hmul0 - (2 ^ 64 : Int) * (hpr1_eq + hm1_eq + hmul1 - ha1z) -
        (2 ^ 128 : Int) * (hpr2a_eq + hpr2_eq + hm2a_eq + hm2_eq + hmul2 - ha2z) -
        (2 ^ 192 : Int) * (hpr3a_eq + hpr3b_eq + hpr3c_eq + hm3a_eq + hm3b_eq + hm3c_eq + hmul3 - ha3z)
    rw [heq]; exact Int.mul_emod_right _ _
  · have ha1q : (a1.toNat : Int) = (q0.toNat : Int) := by rw [ha1_eq, if_neg hsign]
    have ha2q : (a2.toNat : Int) = (q1.toNat : Int) := by rw [ha2_eq, if_neg hsign]
    have ha3q : (a3.toNat : Int) = (q2.toNat : Int) := by rw [ha3_eq, if_neg hsign]
    have hbsn : bs = (b.toNat : Int) - (2 ^ 64 : Int) := if_neg hsign
    have heq : (u4 rv0 rv1 rv2 rv3 : Int) - ((u4 t0 t1 t2 t3 : Int) - (u4 q0 q1 q2 q3 : Int) * bs) =
        (2 ^ 256 : Int) * (K3 + cm3a + cm3b + cm3c - bp3a - bp3b - bp3c + bt3a + bt3b - (q3.toNat : Int)) := by
      simp only [u4]; push_cast; rw [hbsn]
      linear_combination hrv0_eq + (2 ^ 64 : Int) * hrv1_mid.2 + (2 ^ 128 : Int) * hrv2_mid.2 +
        (2 ^ 192 : Int) * (hrv3a_eq + hrv3b_eq) -
        hmul0 - (2 ^ 64 : Int) * (hpr1_eq + hm1_eq + hmul1 - ha1q) -
        (2 ^ 128 : Int) * (hpr2a_eq + hpr2_eq + hm2a_eq + hm2_eq + hmul2 - ha2q) -
        (2 ^ 192 : Int) * (hpr3a_eq + hpr3b_eq + hpr3c_eq + hm3a_eq + hm3b_eq + hm3c_eq + hmul3 - ha3q)
    rw [heq]; exact Int.mul_emod_right _ _

private theorem fl_updb_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {j : Nat} (hj : j < k) (q : Int) (btmp0 : Fin k → Int) (q0 q1 q2 q3 : BitVec 64)
    (hq_mod : ((u4 q0 q1 q2 q3 : Int) - q) % (2 ^ 256 : Int) = 0)
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1662) →
      FPRegs lay s →
      s.getReg .x11 = BitVec.ofNat 64 (lay.bAddr j c) →
      s.getReg .x5 = BitVec.ofNat 64 (lay.bBase + (j + 1) * lay.bStride) →
      s.getReg .x10 = BitVec.ofNat 64 (lay.btmpAddr c) →
      s.getReg .x12 = q0 → s.getReg .x13 = q1 → s.getReg .x14 = q2 → s.getReg .x4 = q3 →
      (∀ t (ht : t < k), getS s (lay.bAddr j t) FP_L_B = B ⟨j, hj⟩ ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, by omega⟩ - q * B ⟨j, hj⟩ ⟨t, by omega⟩) →
      (∀ t (_ht1 : c ≤ t) (ht2 : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht2⟩) →
      ∃ sf : State, GuardedRuns regions image s sf (1 + 56 * rem) (1 + 63 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d) ∧
        FPRegs lay sf ∧
        MemOnlyIn s sf (lay.btmpAddr c) lay.muRowBase ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hb_end_lt : lay.bBase + (j + 1) * lay.bStride < 2 ^ 64 := by
    have h1 : (j + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hj
    have hle := lay.bBase_end_le_sb
    have hsb := lay.sb_lt_pow64
    omega
  have hbtmp_end_lt : lay.muRowBase < 2 ^ 64 := by
    have hsb := lay.sbEnd_lt_pow64
    have h2 : lay.muRowBase ≤ lay.sbEnd := by
      simp only [FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase,
        FPLayout.rBase, FPLayout.dBase]; omega
    omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs hx11 hx5 hx10 _ _ _ _ _ hdone _
    have hck : c = k := by omega
    subst c
    have haddr_eq : lay.bAddr j k = lay.bBase + (j + 1) * lay.bStride := by
      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1662) (target := 1096)
      (by omega) hpc dec_1662 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx5, haddr_eq, hpc]
        have hult : (BitVec.ofNat 64 (lay.bBase + (j + 1) * lay.bStride)).ult (BitVec.ofNat 64 (lay.bBase + (j + 1) * lay.bStride)) = false := by
          rw [BitVec.ult]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hult]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s.setPC (by decide))
    exact ⟨s1, r1, hpc1, FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemOnlyIn.of_mem_eq hm1 _ _,
      fun t ht => by rw [getS_of_mem_eq hm1]; exact hdone t ht⟩
  | succ rem ih =>
    intro c s hcr hpc hregs hx11 hx5 hx10 hx12 hx13 hx14 hx4 hB_mem hdone hrem
    have hck : c < k := by omega
    have hb_ok := lay.bAddr_ok hj hck
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hwb := hb_ok.toRead.word (show 0 < FP_L_B by decide)
    have hwt0r := hbtmp_ok.toRead.word (show 0 < FP_L_BTMP by decide)
    have hwt1r := hbtmp_ok.toRead.word (show 1 < FP_L_BTMP by decide)
    have hwt2r := hbtmp_ok.toRead.word (show 2 < FP_L_BTMP by decide)
    have hwt3r := hbtmp_ok.toRead.word (show 3 < FP_L_BTMP by decide)
    have hwt0 := hbtmp_ok.word (show 0 < FP_L_BTMP by decide)
    have hwt1 := hbtmp_ok.word (show 1 < FP_L_BTMP by decide)
    have hwt2 := hbtmp_ok.word (show 2 < FP_L_BTMP by decide)
    have hwt3 := hbtmp_ok.word (show 3 < FP_L_BTMP by decide)
    have hb_lt_end : lay.bAddr j c < lay.bBase + (j + 1) * lay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
      rw [Nat.add_mul, one_mul] at h1
      have h2 : lay.bBase + (j + 1) * lay.bStride = lay.bBase + j * lay.bStride + k * (8 * FP_L_B) := by
        simp only [FPLayout.bStride]; ring
      have hL : FP_L_B = 1 := rfl
      simp only [FPLayout.bAddr] at *; omega
    -- Block 1 (1662..1670): BGEU not taken, LD b0, 7 MUL/MULHU -> s9
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1662) (target := 1663)
      (by omega) hpc dec_1662 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx5, hpc]
        have hult : (BitVec.ofNat 64 (lay.bAddr j c)).ult (BitVec.ofNat 64 (lay.bBase + (j + 1) * lay.bStride)) = true := by
          rw [BitVec.ult, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact decide_eq_true hb_lt_end
        rw [hult]; simp)
    let b : BitVec 64 := rdW s (lay.bAddr j c)
    obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1663)
      (addr := lay.bAddr j c) (by omega) hpc1 dec_1663
      (by rw [(hr1 .x11).trans hx11, sext12_zero, BitVec.add_zero])
      (by simpa using hwb.1) (by simpa using hwb.2.1) (by simpa using hwb.2.2) (by decide)
    have hx15_b : s2.getReg .x15 = b := hx15_2.trans (rdW_of_mem_eq hm1 _)
    let p0 := q0 * b; let h0 := rv64_mulhu q0 b
    let p1 := q1 * b; let h1 := rv64_mulhu q1 b
    let p2 := q2 * b; let h2 := rv64_mulhu q2 b
    let p3 := q3 * b
    have hq0_2 : s2.getReg .x12 = q0 := (hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)
    have hq1_2 : s2.getReg .x13 = q1 := (hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13)
    have hq2_2 : s2.getReg .x14 = q2 := (hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)
    have hq3_2 : s2.getReg .x4 = q3 := (hr2 .x4 (by decide)).trans ((hr1 .x4).trans hx4)
    obtain ⟨s3, r3, hpc3, hm3, hx16_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1664)
      (rd := .x16) (val := p0) (by omega) hpc2 dec_1664 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hq0_2, hx15_b]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx17_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1665)
      (rd := .x17) (val := h0) (by omega) hpc3 dec_1665 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x12 (by decide)).trans hq0_2, (hr3 .x15 (by decide)).trans hx15_b]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1666)
      (rd := .x28) (val := p1) (by omega) hpc4 dec_1666 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans hq1_2), (hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1667)
      (rd := .x29) (val := h1) (by omega) hpc5 dec_1667 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans hq1_2)),
          (hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b))]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1668)
      (rd := .x30) (val := p2) (by omega) hpc6 dec_1668 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans hq2_2))),
          (hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b)))]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx2_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1669)
      (rd := .x2) (val := h2) (by omega) hpc7 dec_1669 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans hq2_2)))),
          (hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b))))]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx3_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 1670)
      (rd := .x3) (val := p3) (by omega) hpc8 dec_1670 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr8 .x4 (by decide)).trans ((hr7 .x4 (by decide)).trans ((hr6 .x4 (by decide)).trans ((hr5 .x4 (by decide)).trans ((hr4 .x4 (by decide)).trans ((hr3 .x4 (by decide)).trans hq3_2))))),
          (hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b)))))]) (by decide)
    have hkeep9 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → s9.getReg reg = s.getReg reg :=
      fun reg h2 h3 h15 h16 h17 h28 h29 h30 =>
        (hr9 reg h3).trans ((hr8 reg h2).trans ((hr7 reg h30).trans ((hr6 reg h29).trans
          ((hr5 reg h28).trans ((hr4 reg h17).trans ((hr3 reg h16).trans ((hr2 reg h15).trans (hr1 reg))))))))
    have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hx15_9 : s9.getReg .x15 = b := (hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_b))))))
    have hx16_9 : s9.getReg .x16 = p0 := (hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans hx16_3)))))
    have hx17_9 : s9.getReg .x17 = h0 := (hr9 .x17 (by decide)).trans ((hr8 .x17 (by decide)).trans ((hr7 .x17 (by decide)).trans ((hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans hx17_4))))
    have hx28_9 : s9.getReg .x28 = p1 := (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans hx28_5)))
    have hx29_9 : s9.getReg .x29 = h1 := (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans hx29_6))
    have hx30_9 : s9.getReg .x30 = p2 := (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans hx30_7)
    have hx2_9 : s9.getReg .x2 = h2 := (hr9 .x2 (by decide)).trans hx2_8
    -- Block 2 (1671..1679): carry propagation -> (p0, m1, m2, m3) in (x16, x28, x30, x3) -> s18
    let m1 := p1 + h0
    let c1 : BitVec 64 := if m1.toNat < h0.toNat then 1#64 else 0#64
    let m2a := p2 + h1
    let c2a : BitVec 64 := if m2a.toNat < h1.toNat then 1#64 else 0#64
    let m2 := m2a + c1
    let c2b : BitVec 64 := if m2.toNat < c1.toNat then 1#64 else 0#64
    let m3 := p3 + h2 + c2a + c2b
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 1671)
      (rd := .x28) (val := m1) (by omega) hpc9 dec_1671 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_9, hx17_9]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx31_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 1672)
      (rd := .x31) (val := c1) (by omega) hpc10 dec_1672 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_10, (hr10 .x17 (by decide)).trans hx17_9]
          dsimp only [c1]; by_cases h : m1.toNat < h0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx30_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 1673)
      (rd := .x30) (val := m2a) (by omega) hpc11 dec_1673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans hx30_9),
          (hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans hx29_9)]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx17_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 1674)
      (rd := .x17) (val := c2a) (by omega) hpc12 dec_1674 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_12, (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans hx29_9))]
          dsimp only [c2a]; by_cases h : m2a.toNat < h1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 1675)
      (rd := .x30) (val := m2) (by omega) hpc13 dec_1675 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr13 .x30 (by decide)).trans hx30_12, (hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans hx31_11)]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx29_15, hr15⟩ := step_alu_ex (regions := regions) (s := s14) (idx := 1676)
      (rd := .x29) (val := c2b) (by omega) hpc14 dec_1676 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_14, (hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans hx31_11))]
          dsimp only [c2b]; by_cases h : m2.toNat < c1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx3_16, hr16⟩ := step_alu_ex (regions := regions) (s := s15) (idx := 1677)
      (rd := .x3) (val := p3 + h2) (by omega) hpc15 dec_1677 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr15 .x3 (by decide)).trans ((hr14 .x3 (by decide)).trans ((hr13 .x3 (by decide)).trans ((hr12 .x3 (by decide)).trans ((hr11 .x3 (by decide)).trans ((hr10 .x3 (by decide)).trans hx3_9))))),
              (hr15 .x2 (by decide)).trans ((hr14 .x2 (by decide)).trans ((hr13 .x2 (by decide)).trans ((hr12 .x2 (by decide)).trans ((hr11 .x2 (by decide)).trans ((hr10 .x2 (by decide)).trans hx2_9)))))]) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx3_17, hr17⟩ := step_alu_ex (regions := regions) (s := s16) (idx := 1678)
      (rd := .x3) (val := p3 + h2 + c2a) (by omega) hpc16 dec_1678 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx3_16, (hr16 .x17 (by decide)).trans ((hr15 .x17 (by decide)).trans ((hr14 .x17 (by decide)).trans hx17_13))]) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx3_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17) (idx := 1679)
      (rd := .x3) (val := m3) (by omega) hpc17 dec_1679 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx3_17, (hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans hx29_15)]) (by decide)
    have hkeep18_9 : ∀ reg, reg ≠ .x3 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s18.getReg reg = s9.getReg reg :=
      fun reg h3 h17 h28 h29 h30 h31 =>
        (hr18 reg h3).trans ((hr17 reg h3).trans ((hr16 reg h3).trans ((hr15 reg h29).trans
          ((hr14 reg h30).trans ((hr13 reg h17).trans ((hr12 reg h30).trans ((hr11 reg h31).trans (hr10 reg h28))))))))
    have hkeep18 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s18.getReg reg = s.getReg reg :=
      fun reg h2 h3 h15 h16 h17 h28 h29 h30 h31 =>
        (hkeep18_9 reg h3 h17 h28 h29 h30 h31).trans (hkeep9 reg h2 h3 h15 h16 h17 h28 h29 h30)
    have hm18_s : s18.mem = s.mem :=
      (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))))))).trans hm9_s
    have hx15_18 : s18.getReg .x15 = b := (hkeep18_9 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15_9
    have hx16_18 : s18.getReg .x16 = p0 := (hkeep18_9 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16_9
    have hx28_18 : s18.getReg .x28 = m1 := (hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans ((hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans hx28_10)))))))
    have hx30_18 : s18.getReg .x30 = m2 := (hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans hx30_14)))
    -- Block 3 (1680..1692): sign correction -> (p0, pr1, pr2, pr3) in (x16, x28, x30, x3) -> s31
    let ms := b.sshiftRight 63
    let a1 := q0 &&& ms; let a2 := q1 &&& ms; let a3 := q2 &&& ms
    let bw1 : BitVec 64 := if m1.toNat < a1.toNat then 1#64 else 0#64
    let pr1 := m1 - a1
    let bw2a : BitVec 64 := if m2.toNat < a2.toNat then 1#64 else 0#64
    let pr2a := m2 - a2
    let bw2b : BitVec 64 := if pr2a.toNat < bw1.toNat then 1#64 else 0#64
    let pr2 := pr2a - bw1
    let pr3 := m3 - a3 - bw2a - bw2b
    have hq0_18 : s18.getReg .x12 = q0 := (hkeep18 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12
    have hq1_18 : s18.getReg .x13 = q1 := (hkeep18 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13
    have hq2_18 : s18.getReg .x14 = q2 := (hkeep18 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14
    obtain ⟨s19, r19, hpc19, hm19, hx15_19, hr19⟩ := step_alu_ex (regions := regions) (s := s18) (idx := 1680)
      (rd := .x15) (val := ms) (by omega) hpc18 dec_1680 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx15_18]; rfl) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx17_20, hr20⟩ := step_alu_ex (regions := regions) (s := s19) (idx := 1681)
      (rd := .x17) (val := a1) (by omega) hpc19 dec_1681 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr19 .x12 (by decide)).trans hq0_18, hx15_19]) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx29_21, hr21⟩ := step_alu_ex (regions := regions) (s := s20) (idx := 1682)
      (rd := .x29) (val := a2) (by omega) hpc20 dec_1682 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr20 .x13 (by decide)).trans ((hr19 .x13 (by decide)).trans hq1_18), (hr20 .x15 (by decide)).trans hx15_19]) (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx2_22, hr22⟩ := step_alu_ex (regions := regions) (s := s21) (idx := 1683)
      (rd := .x2) (val := a3) (by omega) hpc21 dec_1683 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr21 .x14 (by decide)).trans ((hr20 .x14 (by decide)).trans ((hr19 .x14 (by decide)).trans hq2_18)),
          (hr21 .x15 (by decide)).trans ((hr20 .x15 (by decide)).trans hx15_19)]) (by decide)
    have hx28_22 : s22.getReg .x28 = m1 := (hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans hx28_18)))
    have hx30_22 : s22.getReg .x30 = m2 := (hr22 .x30 (by decide)).trans ((hr21 .x30 (by decide)).trans ((hr20 .x30 (by decide)).trans ((hr19 .x30 (by decide)).trans hx30_18)))
    have hx17_22 : s22.getReg .x17 = a1 := (hr22 .x17 (by decide)).trans ((hr21 .x17 (by decide)).trans hx17_20)
    have hx29_22 : s22.getReg .x29 = a2 := (hr22 .x29 (by decide)).trans hx29_21
    obtain ⟨s23, r23, hpc23, hm23, hx31_23, hr23⟩ := step_alu_ex (regions := regions) (s := s22) (idx := 1684)
      (rd := .x31) (val := bw1) (by omega) hpc22 dec_1684 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_22, hx17_22]; dsimp only [bw1]; by_cases h : m1.toNat < a1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_alu_ex (regions := regions) (s := s23) (idx := 1685)
      (rd := .x28) (val := pr1) (by omega) hpc23 dec_1685 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr23 .x28 (by decide)).trans hx28_22, (hr23 .x17 (by decide)).trans hx17_22]) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx17_25, hr25⟩ := step_alu_ex (regions := regions) (s := s24) (idx := 1686)
      (rd := .x17) (val := bw2a) (by omega) hpc24 dec_1686 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr24 .x30 (by decide)).trans ((hr23 .x30 (by decide)).trans hx30_22),
          (hr24 .x29 (by decide)).trans ((hr23 .x29 (by decide)).trans hx29_22)]
          dsimp only [bw2a]; by_cases h : m2.toNat < a2.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx30_26, hr26⟩ := step_alu_ex (regions := regions) (s := s25) (idx := 1687)
      (rd := .x30) (val := pr2a) (by omega) hpc25 dec_1687 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr25 .x30 (by decide)).trans ((hr24 .x30 (by decide)).trans ((hr23 .x30 (by decide)).trans hx30_22)),
          (hr25 .x29 (by decide)).trans ((hr24 .x29 (by decide)).trans ((hr23 .x29 (by decide)).trans hx29_22))]) (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_alu_ex (regions := regions) (s := s26) (idx := 1688)
      (rd := .x29) (val := bw2b) (by omega) hpc26 dec_1688 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_26, (hr26 .x31 (by decide)).trans ((hr25 .x31 (by decide)).trans ((hr24 .x31 (by decide)).trans hx31_23))]
          dsimp only [bw2b]; by_cases h : pr2a.toNat < bw1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx30_28, hr28⟩ := step_alu_ex (regions := regions) (s := s27) (idx := 1689)
      (rd := .x30) (val := pr2) (by omega) hpc27 dec_1689 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr27 .x30 (by decide)).trans hx30_26,
          (hr27 .x31 (by decide)).trans ((hr26 .x31 (by decide)).trans ((hr25 .x31 (by decide)).trans ((hr24 .x31 (by decide)).trans hx31_23)))]) (by decide)
    have hkeep28_22 : ∀ reg, reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s28.getReg reg = s22.getReg reg :=
      fun reg h17 h28 h29 h30 h31 =>
        (hr28 reg h30).trans ((hr27 reg h29).trans ((hr26 reg h30).trans ((hr25 reg h17).trans ((hr24 reg h28).trans (hr23 reg h31)))))
    have hkeep22_18 : ∀ reg, reg ≠ .x2 → reg ≠ .x15 → reg ≠ .x17 → reg ≠ .x29 → s22.getReg reg = s18.getReg reg :=
      fun reg h2 h15 h17 h29 =>
        (hr22 reg h2).trans ((hr21 reg h29).trans ((hr20 reg h17).trans (hr19 reg h15)))
    have hx3_28 : s28.getReg .x3 = m3 :=
      (hkeep28_22 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep22_18 .x3 (by decide) (by decide) (by decide) (by decide)).trans hx3_18)
    have hx2_28 : s28.getReg .x2 = a3 :=
      (hkeep28_22 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2_22
    obtain ⟨s29, r29, hpc29, hm29, hx3_29, hr29⟩ := step_alu_ex (regions := regions) (s := s28) (idx := 1690)
      (rd := .x3) (val := m3 - a3) (by omega) hpc28 dec_1690 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx3_28, hx2_28]) (by decide)
    obtain ⟨s30, r30, hpc30, hm30, hx3_30, hr30⟩ := step_alu_ex (regions := regions) (s := s29) (idx := 1691)
      (rd := .x3) (val := m3 - a3 - bw2a) (by omega) hpc29 dec_1691 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx3_29, (hr29 .x17 (by decide)).trans ((hr28 .x17 (by decide)).trans ((hr27 .x17 (by decide)).trans ((hr26 .x17 (by decide)).trans hx17_25)))]) (by decide)
    obtain ⟨s31, r31, hpc31, hm31, hx3_31, hr31⟩ := step_alu_ex (regions := regions) (s := s30) (idx := 1692)
      (rd := .x3) (val := pr3) (by omega) hpc30 dec_1692 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx3_30, (hr30 .x29 (by decide)).trans ((hr29 .x29 (by decide)).trans ((hr28 .x29 (by decide)).trans hx29_27))]) (by decide)
    have hkeep31_18 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x15 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s31.getReg reg = s18.getReg reg :=
      fun reg h2 h3 h15 h17 h28 h29 h30 h31 =>
        (hr31 reg h3).trans ((hr30 reg h3).trans ((hr29 reg h3).trans
          ((hkeep28_22 reg h17 h28 h29 h30 h31).trans (hkeep22_18 reg h2 h15 h17 h29))))
    have hkeep31 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s31.getReg reg = s.getReg reg :=
      fun reg h2 h3 h15 h16 h17 h28 h29 h30 h31 =>
        (hkeep31_18 reg h2 h3 h15 h17 h28 h29 h30 h31).trans (hkeep18 reg h2 h3 h15 h16 h17 h28 h29 h30 h31)
    have hm31_s : s31.mem = s.mem :=
      (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans hm19)))))))))))).trans hm18_s
    have hx16_31 : s31.getReg .x16 = p0 := (hkeep31_18 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16_18
    have hx28_31 : s31.getReg .x28 = pr1 := (hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans ((hr29 .x28 (by decide)).trans ((hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans ((hr25 .x28 (by decide)).trans hx28_24))))))
    have hx30_31 : s31.getReg .x30 = pr2 := (hr31 .x30 (by decide)).trans ((hr30 .x30 (by decide)).trans ((hr29 .x30 (by decide)).trans hx30_28))
    -- Block 4 (1693..1696): LD t0, t1, t2, t3 from btmpAddr c -> s35
    let t0 := rdW s (lay.btmpAddr c); let t1 := rdW s (lay.btmpAddr c + 8)
    let t2 := rdW s (lay.btmpAddr c + 16); let t3 := rdW s (lay.btmpAddr c + 24)
    have hx10_31 : s31.getReg .x10 = BitVec.ofNat 64 (lay.btmpAddr c) :=
      (hkeep31 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10
    obtain ⟨s32, r32, hpc32, hm32, hx6_32, hr32⟩ := step_ld_ex (regions := regions) (s := s31) (idx := 1693)
      (addr := lay.btmpAddr c) (by omega) hpc31 dec_1693 (by rw [hx10_31, sext12_zero, BitVec.add_zero])
      (by simpa using hwt0r.1) (by simpa using hwt0r.2.1) (by simpa using hwt0r.2.2) (by decide)
    obtain ⟨s33, r33, hpc33, hm33, hx7_33, hr33⟩ := step_ld_ex (regions := regions) (s := s32) (idx := 1694)
      (addr := lay.btmpAddr c + 8) (by omega) hpc32 dec_1694
      (by rw [(hr32 .x10 (by decide)).trans hx10_31, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt1r.1) (by simpa using hwt1r.2.1) (by simpa using hwt1r.2.2) (by decide)
    obtain ⟨s34, r34, hpc34, hm34, hx15_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33) (idx := 1695)
      (addr := lay.btmpAddr c + 16) (by omega) hpc33 dec_1695
      (by rw [(hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans hx10_31), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt2r.1) (by simpa using hwt2r.2.1) (by simpa using hwt2r.2.2) (by decide)
    obtain ⟨s35, r35, hpc35, hm35, hx2_35, hr35⟩ := step_ld_ex (regions := regions) (s := s34) (idx := 1696)
      (addr := lay.btmpAddr c + 24) (by omega) hpc34 dec_1696
      (by rw [(hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans hx10_31)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt3r.1) (by simpa using hwt3r.2.1) (by simpa using hwt3r.2.2) (by decide)
    have hkeep35_31 : ∀ reg, reg ≠ .x2 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x15 → s35.getReg reg = s31.getReg reg :=
      fun reg h2 h6 h7 h15 => (hr35 reg h2).trans ((hr34 reg h15).trans ((hr33 reg h7).trans (hr32 reg h6)))
    have hm35_s : s35.mem = s.mem := (hm35.trans (hm34.trans (hm33.trans hm32))).trans hm31_s
    have hx6_t0 : s35.getReg .x6 = t0 := (hr35 .x6 (by decide)).trans ((hr34 .x6 (by decide)).trans ((hr33 .x6 (by decide)).trans (hx6_32.trans (rdW_of_mem_eq hm31_s _))))
    have hx7_t1 : s35.getReg .x7 = t1 := (hr35 .x7 (by decide)).trans ((hr34 .x7 (by decide)).trans (hx7_33.trans (rdW_of_mem_eq (hm32.trans hm31_s) _)))
    have hx15_t2 : s35.getReg .x15 = t2 := (hr35 .x15 (by decide)).trans (hx15_34.trans (rdW_of_mem_eq (hm33.trans (hm32.trans hm31_s)) _))
    have hx2_t3 : s35.getReg .x2 = t3 := hx2_35.trans (rdW_of_mem_eq (hm34.trans (hm33.trans (hm32.trans hm31_s))) _)
    have hx16_35 : s35.getReg .x16 = p0 := (hkeep35_31 .x16 (by decide) (by decide) (by decide) (by decide)).trans hx16_31
    have hx28_35 : s35.getReg .x28 = pr1 := (hkeep35_31 .x28 (by decide) (by decide) (by decide) (by decide)).trans hx28_31
    have hx30_35 : s35.getReg .x30 = pr2 := (hkeep35_31 .x30 (by decide) (by decide) (by decide) (by decide)).trans hx30_31
    have hx3_35 : s35.getReg .x3 = pr3 := (hkeep35_31 .x3 (by decide) (by decide) (by decide) (by decide)).trans hx3_31
    -- Block 5 (1697..1710): 4-limb subtraction -> (rv0, rv1, rv2, rv3) in (x6, x7, x15, x2) -> s49
    let sbw0 : BitVec 64 := if t0.toNat < p0.toNat then 1#64 else 0#64
    let rv0 := t0 - p0
    let sbw1a : BitVec 64 := if t1.toNat < pr1.toNat then 1#64 else 0#64
    let t1a := t1 - pr1
    let sbw1b : BitVec 64 := if t1a.toNat < sbw0.toNat then 1#64 else 0#64
    let rv1 := t1a - sbw0
    let sbw1 := sbw1a + sbw1b
    let sbw2a : BitVec 64 := if t2.toNat < pr2.toNat then 1#64 else 0#64
    let t2a := t2 - pr2
    let sbw2b : BitVec 64 := if t2a.toNat < sbw1.toNat then 1#64 else 0#64
    let rv2 := t2a - sbw1
    let sbw2 := sbw2a + sbw2b
    let rv3 := t3 - pr3 - sbw2
    obtain ⟨s36, r36, hpc36, hm36, hx31_36, hr36⟩ := step_alu_ex (regions := regions) (s := s35) (idx := 1697)
      (rd := .x31) (val := sbw0) (by omega) hpc35 dec_1697 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_t0, hx16_35]; dsimp only [sbw0]; by_cases h : t0.toNat < p0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s37, r37, hpc37, hm37, hx6_37, hr37⟩ := step_alu_ex (regions := regions) (s := s36) (idx := 1698)
      (rd := .x6) (val := rv0) (by omega) hpc36 dec_1698 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr36 .x6 (by decide)).trans hx6_t0, (hr36 .x16 (by decide)).trans hx16_35]) (by decide)
    obtain ⟨s38, r38, hpc38, hm38, hx17_38, hr38⟩ := step_alu_ex (regions := regions) (s := s37) (idx := 1699)
      (rd := .x17) (val := sbw1a) (by omega) hpc37 dec_1699 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr37 .x7 (by decide)).trans ((hr36 .x7 (by decide)).trans hx7_t1),
          (hr37 .x28 (by decide)).trans ((hr36 .x28 (by decide)).trans hx28_35)]
          dsimp only [sbw1a]; by_cases h : t1.toNat < pr1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s39, r39, hpc39, hm39, hx7_39, hr39⟩ := step_alu_ex (regions := regions) (s := s38) (idx := 1700)
      (rd := .x7) (val := t1a) (by omega) hpc38 dec_1700 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr38 .x7 (by decide)).trans ((hr37 .x7 (by decide)).trans ((hr36 .x7 (by decide)).trans hx7_t1)),
          (hr38 .x28 (by decide)).trans ((hr37 .x28 (by decide)).trans ((hr36 .x28 (by decide)).trans hx28_35))]) (by decide)
    obtain ⟨s40, r40, hpc40, hm40, hx29_40, hr40⟩ := step_alu_ex (regions := regions) (s := s39) (idx := 1701)
      (rd := .x29) (val := sbw1b) (by omega) hpc39 dec_1701 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_39, (hr39 .x31 (by decide)).trans ((hr38 .x31 (by decide)).trans ((hr37 .x31 (by decide)).trans hx31_36))]
          dsimp only [sbw1b]; by_cases h : t1a.toNat < sbw0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s41, r41, hpc41, hm41, hx7_41, hr41⟩ := step_alu_ex (regions := regions) (s := s40) (idx := 1702)
      (rd := .x7) (val := rv1) (by omega) hpc40 dec_1702 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr40 .x7 (by decide)).trans hx7_39,
          (hr40 .x31 (by decide)).trans ((hr39 .x31 (by decide)).trans ((hr38 .x31 (by decide)).trans ((hr37 .x31 (by decide)).trans hx31_36)))]) (by decide)
    obtain ⟨s42, r42, hpc42, hm42, hx31_42, hr42⟩ := step_alu_ex (regions := regions) (s := s41) (idx := 1703)
      (rd := .x31) (val := sbw1) (by omega) hpc41 dec_1703 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr41 .x17 (by decide)).trans ((hr40 .x17 (by decide)).trans ((hr39 .x17 (by decide)).trans hx17_38)),
          (hr41 .x29 (by decide)).trans hx29_40]) (by decide)
    have hkeep42_35 : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x17 → reg ≠ .x29 → reg ≠ .x31 → s42.getReg reg = s35.getReg reg :=
      fun reg h6 h7 h17 h29 h31 =>
        (hr42 reg h31).trans ((hr41 reg h7).trans ((hr40 reg h29).trans ((hr39 reg h7).trans ((hr38 reg h17).trans ((hr37 reg h6).trans (hr36 reg h31))))))
    have hx15_42 : s42.getReg .x15 = t2 := (hkeep42_35 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15_t2
    have hx30_42 : s42.getReg .x30 = pr2 := (hkeep42_35 .x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx30_35
    obtain ⟨s43, r43, hpc43, hm43, hx17_43, hr43⟩ := step_alu_ex (regions := regions) (s := s42) (idx := 1704)
      (rd := .x17) (val := sbw2a) (by omega) hpc42 dec_1704 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx15_42, hx30_42]; dsimp only [sbw2a]; by_cases h : t2.toNat < pr2.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s44, r44, hpc44, hm44, hx15_44, hr44⟩ := step_alu_ex (regions := regions) (s := s43) (idx := 1705)
      (rd := .x15) (val := t2a) (by omega) hpc43 dec_1705 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr43 .x15 (by decide)).trans hx15_42, (hr43 .x30 (by decide)).trans hx30_42]) (by decide)
    obtain ⟨s45, r45, hpc45, hm45, hx29_45, hr45⟩ := step_alu_ex (regions := regions) (s := s44) (idx := 1706)
      (rd := .x29) (val := sbw2b) (by omega) hpc44 dec_1706 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx15_44, (hr44 .x31 (by decide)).trans ((hr43 .x31 (by decide)).trans hx31_42)]
          dsimp only [sbw2b]; by_cases h : t2a.toNat < sbw1.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s46, r46, hpc46, hm46, hx15_46, hr46⟩ := step_alu_ex (regions := regions) (s := s45) (idx := 1707)
      (rd := .x15) (val := rv2) (by omega) hpc45 dec_1707 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr45 .x15 (by decide)).trans hx15_44,
          (hr45 .x31 (by decide)).trans ((hr44 .x31 (by decide)).trans ((hr43 .x31 (by decide)).trans hx31_42))]) (by decide)
    obtain ⟨s47, r47, hpc47, hm47, hx31_47, hr47⟩ := step_alu_ex (regions := regions) (s := s46) (idx := 1708)
      (rd := .x31) (val := sbw2) (by omega) hpc46 dec_1708 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr46 .x17 (by decide)).trans ((hr45 .x17 (by decide)).trans ((hr44 .x17 (by decide)).trans hx17_43)),
          (hr46 .x29 (by decide)).trans hx29_45]) (by decide)
    have hkeep47_42 : ∀ reg, reg ≠ .x15 → reg ≠ .x17 → reg ≠ .x29 → reg ≠ .x31 → s47.getReg reg = s42.getReg reg :=
      fun reg h15 h17 h29 h31 =>
        (hr47 reg h31).trans ((hr46 reg h15).trans ((hr45 reg h29).trans ((hr44 reg h15).trans (hr43 reg h17))))
    obtain ⟨s48, r48, hpc48, hm48, hx2_48, hr48⟩ := step_alu_ex (regions := regions) (s := s47) (idx := 1709)
      (rd := .x2) (val := t3 - pr3) (by omega) hpc47 dec_1709 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hkeep47_42 .x2 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep42_35 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2_t3),
              (hkeep47_42 .x3 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep42_35 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3_35)]) (by decide)
    obtain ⟨s49, r49, hpc49, hm49, hx2_49, hr49⟩ := step_alu_ex (regions := regions) (s := s48) (idx := 1710)
      (rd := .x2) (val := rv3) (by omega) hpc48 dec_1710 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx2_48, (hr48 .x31 (by decide)).trans hx31_47]) (by decide)
    have hkeep49_35 : ∀ reg, reg ≠ .x2 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x15 → reg ≠ .x17 → reg ≠ .x29 → reg ≠ .x31 → s49.getReg reg = s35.getReg reg :=
      fun reg h2 h6 h7 h15 h17 h29 h31 =>
        (hr49 reg h2).trans ((hr48 reg h2).trans ((hkeep47_42 reg h15 h17 h29 h31).trans (hkeep42_35 reg h6 h7 h17 h29 h31)))
    have hkeep49 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s49.getReg reg = s.getReg reg :=
      fun reg h2 h3 h6 h7 h15 h16 h17 h28 h29 h30 h31 =>
        (hkeep49_35 reg h2 h6 h7 h15 h17 h29 h31).trans ((hkeep35_31 reg h2 h6 h7 h15).trans (hkeep31 reg h2 h3 h15 h16 h17 h28 h29 h30 h31))
    have hm49_s : s49.mem = s.mem :=
      (hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans (hm37.trans hm36))))))))))))).trans hm35_s
    have hx10_49 : s49.getReg .x10 = BitVec.ofNat 64 (lay.btmpAddr c) :=
      (hkeep49 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10
    have hx6_49 : s49.getReg .x6 = rv0 :=
      (hr49 .x6 (by decide)).trans ((hr48 .x6 (by decide)).trans ((hkeep47_42 .x6 (by decide) (by decide) (by decide) (by decide)).trans
        ((hr42 .x6 (by decide)).trans ((hr41 .x6 (by decide)).trans ((hr40 .x6 (by decide)).trans ((hr39 .x6 (by decide)).trans ((hr38 .x6 (by decide)).trans hx6_37)))))))
    have hx7_49 : s49.getReg .x7 = rv1 :=
      (hr49 .x7 (by decide)).trans ((hr48 .x7 (by decide)).trans ((hkeep47_42 .x7 (by decide) (by decide) (by decide) (by decide)).trans
        ((hr42 .x7 (by decide)).trans hx7_41)))
    have hx15_49 : s49.getReg .x15 = rv2 :=
      (hr49 .x15 (by decide)).trans ((hr48 .x15 (by decide)).trans ((hr47 .x15 (by decide)).trans hx15_46))
    -- Block 6 (1711..1717): SD rv0..rv3 to btmpAddr c; ADDI x11, 8; ADDI x10, 32; J 1662 -> s56
    obtain ⟨s50, r50, hpc50, hwr50, hfr50, hr50⟩ := step_sd_ex (regions := regions) (s := s49) (idx := 1711)
      (addr := lay.btmpAddr c) (by omega) hpc49 dec_1711 (by rw [hx10_49, sext12_zero, BitVec.add_zero])
      (by simpa using hwt0.1) (by simpa using hwt0.2.1) (by simpa using hwt0.2.2)
    obtain ⟨s51, r51, hpc51, hwr51, hfr51, hr51⟩ := step_sd_ex (regions := regions) (s := s50) (idx := 1712)
      (addr := lay.btmpAddr c + 8) (by omega) hpc50 dec_1712
      (by rw [(hr50 .x10).trans hx10_49, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt1.1) (by simpa using hwt1.2.1) (by simpa using hwt1.2.2)
    obtain ⟨s52, r52, hpc52, hwr52, hfr52, hr52⟩ := step_sd_ex (regions := regions) (s := s51) (idx := 1713)
      (addr := lay.btmpAddr c + 16) (by omega) hpc51 dec_1713
      (by rw [(hr51 .x10).trans ((hr50 .x10).trans hx10_49), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt2.1) (by simpa using hwt2.2.1) (by simpa using hwt2.2.2)
    obtain ⟨s53, r53, hpc53, hwr53, hfr53, hr53⟩ := step_sd_ex (regions := regions) (s := s52) (idx := 1714)
      (addr := lay.btmpAddr c + 24) (by omega) hpc52 dec_1714
      (by rw [(hr52 .x10).trans ((hr51 .x10).trans ((hr50 .x10).trans hx10_49)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hwt3.1) (by simpa using hwt3.2.1) (by simpa using hwt3.2.2)
    obtain ⟨s54, r54, hpc54, hm54, hx11_54, hr54⟩ := step_addi_nat_ex (regions := regions) (s := s53) (idx := 1715)
      (rd := .x11) (off := 8) (by omega) hpc53 dec_1715
      ((hr53 .x11).trans ((hr52 .x11).trans ((hr51 .x11).trans ((hr50 .x11).trans ((hkeep49 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)))))
      (by decide) (by decide) (by decide)
    obtain ⟨s55, r55, hpc55, hm55, hx10_55, hr55⟩ := step_addi_nat_ex (regions := regions) (s := s54) (idx := 1716)
      (rd := .x10) (off := 32) (by omega) hpc54 dec_1716
      ((hr54 .x10 (by decide)).trans ((hr53 .x10).trans ((hr52 .x10).trans ((hr51 .x10).trans ((hr50 .x10).trans hx10_49)))))
      (by decide) (by decide) (by decide)
    obtain ⟨s56, r56, hpc56, hm56, hr56⟩ := step_j_ex (regions := regions) (s := s55) (idx := 1717) (target := 1662)
      (by omega) hpc55 dec_1717 (pc_jal_bwd (idx := 1717) (off := 2096932) (target := 1662) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s56 (lay.btmpAddr c) (lay.btmpAddr (c + 1)) := fun a ha hd => by
      simp only [FPLayout.btmpAddr, FP_L_BTMP] at hd
      rw [rdW_of_mem_eq (hm56.trans (hm55.trans hm54)) _,
          hfr53 a ha (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; omega),
          hfr52 a ha (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; omega),
          hfr51 a ha (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; omega),
          hfr50 a ha (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; omega),
          rdW_of_mem_eq hm49_s _]
    have hkeep56_arg : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s56.getReg reg = s.getReg reg :=
      fun reg h2 h3 h6 h7 h10 h11 h15 h16 h17 h28 h29 h30 h31 =>
        (hr56 reg).trans ((hr55 reg h10).trans ((hr54 reg h11).trans ((hr53 reg).trans ((hr52 reg).trans ((hr51 reg).trans ((hr50 reg).trans
          (hkeep49 reg h2 h3 h6 h7 h15 h16 h17 h28 h29 h30 h31)))))))
    have hregs56 : FPRegs lay s56 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧
            r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact hkeep56_arg r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1
          hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1
          hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2) hregs
    -- Exact mathematical postcondition for column c!
    have hbtmp_c_new : getS s56 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
      have hbtmp_lt := hbtmp_ok.lt_pow64; simp only [FP_L_BTMP] at hbtmp_lt
      have hw0 : rdW s56 (lay.btmpAddr c) = rv0 := by
        rw [rdW_of_mem_eq (hm56.trans (hm55.trans hm54)) _, hfr53 _ (by omega) (by omega),
            hfr52 _ (by omega) (by omega), hfr51 _ (by omega) (by omega), hwr50, hx6_49]
      have hw1 : rdW s56 (lay.btmpAddr c + 8) = rv1 := by
        rw [rdW_of_mem_eq (hm56.trans (hm55.trans hm54)) _, hfr53 _ (by omega) (by omega),
            hfr52 _ (by omega) (by omega), hwr51, hr50 .x7, hx7_49]
      have hw2 : rdW s56 (lay.btmpAddr c + 16) = rv2 := by
        rw [rdW_of_mem_eq (hm56.trans (hm55.trans hm54)) _, hfr53 _ (by omega) (by omega),
            hwr52, hr51 .x15, hr50 .x15, hx15_49]
      have hw3 : rdW s56 (lay.btmpAddr c + 24) = rv3 := by
        rw [rdW_of_mem_eq (hm56.trans (hm55.trans hm54)) _, hwr53, hr52 .x2, hr51 .x2, hr50 .x2, hx2_49]
      have hU4 : getU s56 (lay.btmpAddr c) 4 = u4 rv0 rv1 rv2 rv3 := by rw [getU_4_eq, hw0, hw1, hw2, hw3]
      have hB_eq : (if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - (2 ^ 64 : Int)) = B ⟨j, hj⟩ ⟨c, hck⟩ := by
        have hBs := hB_mem c hck
        unfold getS FP_L_B at hBs; dsimp only at hBs
        have hu1 : getU s (lay.bAddr j c) 1 = b.toNat := by simp [getU, b]
        rw [hu1] at hBs; split_ifs at hBs with hs
        · rw [if_pos hs]; exact hBs
        · rw [if_neg hs]; push_cast at hBs; exact hBs
      have ht_mod : ((u4 t0 t1 t2 t3 : Int) - btmp0 ⟨c, hck⟩) % (2 ^ 256 : Int) = 0 := by
        have hts := hrem c le_rfl hck
        rw [← getU_4_eq s (lay.btmpAddr c)]
        unfold getS FP_L_BTMP at hts; dsimp only at hts
        split_ifs at hts with hs
        · rw [← hts]; simp
        · rw [← hts]; push_cast; ring_nf; exact Int.emod_self
      have hmain := mul4x1_sub_mod256 q0 q1 q2 q3 b t0 t1 t2 t3
      obtain ⟨kM, hkM⟩ := Int.dvd_of_emod_eq_zero hmain
      obtain ⟨kQ, hkQ⟩ := Int.dvd_of_emod_eq_zero hq_mod
      obtain ⟨kT, hkT⟩ := Int.dvd_of_emod_eq_zero ht_mod
      have hmod256 : ((getU s56 (lay.btmpAddr c) 4 : Int) - (btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩)) % (2 ^ 256 : Int) = 0 := by
        rw [hU4, ← hB_eq]
        have heq : (u4 rv0 rv1 rv2 rv3 : Int) - (btmp0 ⟨c, hck⟩ - q * (if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64)) =
            (2 ^ 256 : Int) * (kM + kT - kQ * (if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64)) := by
          linear_combination hkM + hkT - (if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64) * hkQ
        rw [heq]; exact Int.mul_emod_right _ _
      exact getS_eq_val_of_getU (by decide) (hres_fit ⟨c, hck⟩).1 (hres_fit ⟨c, hck⟩).2 hmod256
    have rb1 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
    have rb2 := (((((((r10.thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18
    have rb3 := (((((((((((r19.thenDo r20).thenDo r21).thenDo r22).thenDo r23).thenDo r24).thenDo r25).thenDo r26).thenDo r27).thenDo r28).thenDo r29).thenDo r30).thenDo r31
    have rb4 := ((r32.thenDo r33).thenDo r34).thenDo r35
    have rb5 := ((((((((((((r36.thenDo r37).thenDo r38).thenDo r39).thenDo r40).thenDo r41).thenDo r42).thenDo r43).thenDo r44).thenDo r45).thenDo r46).thenDo r47).thenDo r48).thenDo r49
    have rb6 := (((((r50.thenDo r51).thenDo r52).thenDo r53).thenDo r54).thenDo r55).thenDo r56
    simp only [instructionCycles] at rb1 rb2 rb3 rb4 rb5 rb6
    have hbody := ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s56 (by omega) hpc56 hregs56
      (((hr56 .x11).trans ((hr55 .x11 (by decide)).trans hx11_54)).trans (congrArg (BitVec.ofNat 64) (by simp only [FPLayout.bAddr, FP_L_B]; ring)))
      ((hkeep56_arg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
      (((hr56 .x10).trans hx10_55).trans (congrArg (BitVec.ofNat 64) (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; ring)))
      ((hkeep56_arg .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hkeep56_arg .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      ((hkeep56_arg .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14)
      ((hkeep56_arg .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4)
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hj ht).lt_pow64 (Or.inl (by
          have hlt := lay.bAddr_lt_sb hj ht (show 0 < FP_L_B by decide)
          have hL : FP_L_B = 1 := rfl
          simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb] at *; omega))]
        exact hB_mem t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c_new
        · rw [hmem_step.getS_eq (lay.btmpAddr_ok (by omega)).lt_pow64 (Or.inl (by
            simp only [FPLayout.btmpAddr]
            have := Nat.mul_le_mul_right (8 * FP_L_BTMP) (show t + 1 ≤ c by omega)
            rw [Nat.add_mul, one_mul] at this; omega))]
          exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hmem_step.getS_eq (lay.btmpAddr_ok ht2).lt_pow64 (Or.inr (by
          simp only [FPLayout.btmpAddr]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right (8 * FP_L_BTMP) ht1) _))]
        exact hrem t (by omega) ht2)
    have hrun := hbody.thenDo rf
    have hst : 56 + (1 + 56 * rem) = 1 + 56 * (rem + 1) := by omega
    have hcy : 63 + (1 + 63 * rem) = 1 + 63 * (rem + 1) := by omega
    rw [hst, hcy] at hrun
    have hstep_le : lay.btmpAddr (c + 1) ≤ lay.muRowBase := by
      have hkv : k * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) :=
        Nat.mul_le_mul_left k (by unfold FP_L_BTMP FP_L_W; decide)
      have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) :=
        Nat.mul_le_mul_right (8 * FP_L_BTMP) hck
      have h2 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) := le_trans h1 hkv
      simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase]
      exact Nat.add_le_add_left h2 _
    exact ⟨sf, hrun, hpcf, hregsf,
      (hmem_step.mono le_rfl hstep_le).trans (hmemf.mono (by simp only [FPLayout.btmpAddr, FP_L_BTMP]; omega) le_rfl), hdonef⟩

/-- Full verified native `4×1` `fl_updb` (`1045 -> 1699..1763 -> 1096`), `12 + 63*k` cycles, touching ONLY `[btmpBase, dBase)`. -/
theorem run_fl_updb {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {s : State} {j : Nat} (hj : j < k) (q : Int) (btmp0 : Fin k → Int)
    (hq_fit : -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_BTMP - 1))
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1045))
    (hregs : FPRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 4) FP_L_W = q)
    (hB_mem : ∀ t (ht : t < k), getS s (lay.bAddr j t) FP_L_B = B ⟨j, hj⟩ ⟨t, ht⟩)
    (hbtmp_mem : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdb k) (cyFPUpdb k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d) ∧
      FPRegs lay sf ∧
      MemOnlyIn s sf lay.btmpBase lay.muRowBase ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs72r := lay.hdr_ok.toRead.word (show 9 < 32 by decide)
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W false := by
    simpa using (lay.slot_ok (idx := 4) (w := 1) (by decide)).toRead
  have hwq0 := hslot4_ok.word (show 0 < FP_L_W by decide)
  have hwq1 := hslot4_ok.word (show 1 < FP_L_W by decide)
  have hwq2 := hslot4_ok.word (show 2 < FP_L_W by decide)
  have hwq3 := hslot4_ok.word (show 3 < FP_L_W by decide)
  -- 1045: JAL x0, 1653
  obtain ⟨s0, r0, hpc0, hm0, hr0⟩ := step_j_ex (regions := regions) (s := s) (idx := 1045) (target := 1653)
    (by omega) hpc dec_1045 (pc_jal_fwd (idx := 1045) (off := 2432) (target := 1653) (by decide) (by decide))
  have hregs0 : FPRegs lay s0 := FPRegs.of_sregs (fun r _ => hr0 r) hregs
  -- 1653..1661: setup pointers & load q[0..3]
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s0) (idx := 1653)
    (addr := lay.sb + 72) (by omega) hpc0 dec_1653
    (by rw [hregs0.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 1654) (rd := .x6)
    (by omega) hpc1 dec_1654 (hx6_1.trans ((rdW_of_mem_eq hm0 _).trans h72)) ((hr1 .x27 (by decide)).trans hregs0.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_add_nat_ex (idx := 1655) (rd := .x11)
    (by omega) hpc2 dec_1655 ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hregs0.hx19)) hx6_2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_add_nat_ex (idx := 1656) (rd := .x5)
    (by omega) hpc3 dec_1656 hx11_3 ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hregs0.hx27))) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_addi_nat_ex (idx := 1657) (rd := .x10) (off := 0)
    (by omega) hpc4 dec_1657 ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20 (by decide)).trans ((hr1 .x20 (by decide)).trans hregs0.hx20))))
    (by decide) (by decide) (by decide)
  have hx22_5 : s5.getReg .x22 = BitVec.ofNat 64 lay.tb :=
    (hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs0.hx22))))
  obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1658)
    (addr := lay.slot 4) (by omega) hpc5 dec_1658
    (by rw [hx22_5, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (by simpa using hwq0.1) (by simpa using hwq0.2.1) (by simpa using hwq0.2.2) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6) (idx := 1659)
    (addr := lay.slot 4 + 8) (by omega) hpc6 dec_1659
    (by rw [(hr6 .x22 (by decide)).trans hx22_5, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (by decide)]; exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.slot, FP_L_W]))
    (by simpa using hwq1.1) (by simpa using hwq1.2.1) (by simpa using hwq1.2.2) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7) (idx := 1660)
    (addr := lay.slot 4 + 16) (by omega) hpc7 dec_1660
    (by rw [(hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans hx22_5), show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (by decide)]; exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.slot, FP_L_W]))
    (by simpa using hwq2.1) (by simpa using hwq2.2.1) (by simpa using hwq2.2.2) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx4_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8) (idx := 1661)
    (addr := lay.slot 4 + 24) (by omega) hpc8 dec_1661
    (by rw [(hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans hx22_5)), show (280 : BitVec 12) = BitVec.ofNat 12 280 from rfl, bv64_add_sext12_nat (by decide)]; exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.slot, FP_L_W]))
    (by simpa using hwq3.1) (by simpa using hwq3.2.1) (by simpa using hwq3.2.2) (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))))
  have hregs9 : FPRegs lay s9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x4 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r hne.1).trans ((hr8 r hne.2.2.2.2.2.2.2).trans ((hr7 r hne.2.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.1).trans
        ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.2.2.2.1).trans ((hr2 r hne.2.2.1).trans (hr1 r hne.2.2.1))))))))) hregs0
  let q0 := rdW s (lay.slot 4); let q1 := rdW s (lay.slot 4 + 8)
  let q2 := rdW s (lay.slot 4 + 16); let q3 := rdW s (lay.slot 4 + 24)
  have hq_mod : ((u4 q0 q1 q2 q3 : Int) - q) % (2 ^ 256 : Int) = 0 := by
    have htr := getS_trunc_eq (s := s) (s' := s) (dst := lay.slot 4) (src := lay.slot 4) (Ls := FP_L_W) (Ld := 4)
      (by decide) (by decide) (fun _ _ => rfl) (by rw [hq_mem]; exact hq_fit.1) (by rw [hq_mem]; exact hq_fit.2)
    rw [hq_mem] at htr
    rw [← getU_4_eq s (lay.slot 4)]
    unfold getS at htr; dsimp only at htr
    split_ifs at htr with hs
    · rw [← htr]; simp
    · rw [← htr]; push_cast; ring_nf; exact Int.emod_self
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_updb_loop lay B hj q btmp0 q0 q1 q2 q3 hq_mod hres_fit k 0 s9 (by omega) hpc9 hregs9
      (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))))).trans (by simp [FPLayout.bAddr]))
      (((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4))))).trans (congrArg (BitVec.ofNat 64) (by ring)))
      (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)))).trans (by simp [FPLayout.btmpAddr]))
      ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans (hx12_6.trans (rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))) _)))))
      ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans (hx13_7.trans (rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))) _))))
      ((hr9 .x14 (by decide)).trans (hx14_8.trans (rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))) _)))
      (hx4_9.trans (rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))))) _))
      (fun t ht => by rw [getS_of_mem_eq hm9_s]; exact hB_mem t ht)
      (fun t ht => by omega)
      (fun t _ ht => by rw [getS_of_mem_eq hm9_s]; exact hbtmp_mem t ht)
  have r_pre := ((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hrun : GuardedRunsLe regions s sf (cyFPUpdb k) (cyFPUpdb k) :=
    (GuardedRunsLe.of_exact (r_pre.thenDo rf)).mono (by unfold cyFPUpdb; omega) (by unfold cyFPUpdb; omega)
  have hmem_all : MemOnlyIn s sf lay.btmpBase lay.muRowBase :=
    (MemOnlyIn.of_mem_eq hm9_s _ _).trans (by simpa [FPLayout.btmpAddr] using hmemf)
  exact ⟨sf, hrun, hpcf, hregsf, hmem_all, hdonef⟩

-- =====================================================================
-- 5. Verified `fl_updm` (`1096..1137` -> `1138`)
-- =====================================================================

private theorem fl_updm_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {j : Nat} (hj : j < k) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem l : Nat) (s : State),
      l + rem = j →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updm) →
      FPRegs lay s →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 l →
      getS s (lay.slot 4) FP_L_W = q →
      (∀ t < j, 2 * getS s (lay.muAddr j t) FP_L_MU = MU j t) →
      (∀ t < l, getS s (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) →
      (∀ t, l ≤ t → t < j → getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (48 + 28 + cyBiMulS10 + (4 + 15 * FP_L_W)) + 3)
          (rem * (48 + 28 + cyBiMulS10 + (4 + 15 * FP_L_W)) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPUpdmMod lay j) ∧
        (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hj_lt63 : j < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLMU_pos : 0 < FP_L_MU := by have := p.hP_words_pos; have := p.hP_le_LMU; omega
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot16_1_ok : BufOk regions (lay.slot 16) FP_L_W true := by simpa using lay.slot_ok (idx := 16) (w := 1) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro l s hl hpc hregs h72 h80 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1098) (addr := lay.sb + 80) (by omega) hpc dec_1098
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1099) (addr := lay.sb + 72) (by omega) hpc1 dec_1099
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1100) (target := 1138) (by omega) hpc2 dec_1100
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_true_of_ge (i := l) (L := j) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 1100) (off := 152) (target := 1138) (by decide) (by omega)))
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs,
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, fun t ht => by
        rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro l s hl hpc hregs h72 h80 hq_mem hMU_mem hdone hrem
    have hlj : l < j := by omega
    have hlk : l < k := by omega
    have hmu_ok := lay.muAddr_ok hj hlj
    have hmur_ok := lay.muRowAddr_ok hlk
    -- 1098..1100: LD x5, 80(x21); LD x6, 72(x21); BGE x5, x6, fl_srn (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1098) (addr := lay.sb + 80) (by omega) hpc dec_1098
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1099) (addr := lay.sb + 72) (by omega) hpc1 dec_1099
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1100) (target := 1101) (by omega) hpc2 dec_1100
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_false_of_lt hlj hj_lt63, hpc2, pc_add4]; rfl)
    -- 1101..1107: x11 = lay.muAddr j l
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 1101) (rd := .x7)
      (by omega) hpc3 dec_1101 ((hr3 .x6).trans (hx6_2.trans h72_1)) (by omega) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 1102) (rd := .x7)
      (by omega) hpc4 dec_1102 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans (hx6_2.trans h72_1))) hx7_4 (by decide)
    have hjj_lt : j * (j - 1) < 2 ^ 64 := by
      have h1 : j * (j - 1) ≤ FP_N * FP_N := Nat.mul_le_mul (by have := lay.hkN; omega) (by have := lay.hkN; omega)
      have := p.hN_lt
      have : FP_N * FP_N < 2 ^ 40 := by nlinarith
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 1103) (rd := .x7)
      (by omega) hpc5 dec_1103 hx7_5 hjj_lt (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 1104) (rd := .x7)
      (by omega) hpc6 dec_1104 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h80)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_li_nat_ex (idx := 1105) (rd := .x11) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_1105 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 1106) (rd := .x7)
      (by omega) hpc8 dec_1106 ((hr8 .x7 (by decide)).trans hx7_7) hx11_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 1107) (rd := .x11)
      (by omega) hpc9 dec_1107
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    -- 1108..1113: bi_sext(slot 14, muAddr j l, FP_L_MU, FP_L_W)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_li_nat_ex (idx := 1108) (rd := .x10) (rd_nat := 14)
      (by omega) hpc10 dec_1108 (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_mul_nat_ex (idx := 1109) (rd := .x10)
      (by omega) hpc11 dec_1109 hx10_11
      ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))))))) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_add_nat_ex (idx := 1110) (rd := .x10)
      (by omega) hpc12 dec_1110
      ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))))
      hx10_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 1111) (rd := .x12) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_1111 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_addi_nat_ex (idx := 1112) (rd := .x13) (off := 0)
      (by omega) hpc14 dec_1112
      ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))))))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
      (idx := 1113) (target := lbl_mu_load_shl1) (rd := .x1) (by omega) hpc15 dec_1113
      (pc_jal_fwd (idx := 1113) (off := 2420) (target := lbl_mu_load_shl1) (by decide) (by simp [lbl_mu_load_shl1])) (by decide)
    have hm16_s : s16.mem = s.mem :=
      hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
    have hregs16 : FPRegs lay s16 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 r hne.2.2.2.2.2.2.2).trans ((hr15 r hne.2.2.2.2.2.2.1).trans ((hr14 r hne.2.2.2.2.2.1).trans
          ((hr13 r hne.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans ((hr11 r hne.2.2.2.1).trans
            ((hr10 r hne.2.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans
              ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.2.1).trans
                ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))))))))))))))) hregs
    obtain ⟨s17, r17, hpc17, hreg17, hmem17, hsext17⟩ := run_mu_load_shl1 (regions := regions) (s := s16)
      (dst := lay.slot 14) (src := lay.muAddr j l) (ret := 1114)
      hslot14_ok hmu_ok.toRead
      (Or.inl (by simp only [FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FP_L_W]; omega))
      (by omega) hpc16 hx1_16
      ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
      ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))))))
    have hregs17 : FPRegs lay s17 := FPRegs.of_leaf hreg17 hregs16
    -- 1114..1124: bi_mul_s(slot 16, slot 4, slot 14, FP_L_W)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_li_nat_ex (idx := 1114) (rd := .x10) (rd_nat := 16)
      (by omega) hpc17 dec_1114 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_mul_nat_ex (idx := 1115) (rd := .x10)
      (by omega) hpcm1 dec_1115 hx10_m1 ((hrm1 .x18 (by decide)).trans hregs17.hx18) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_nat_ex (idx := 1116) (rd := .x10)
      (by omega) hpcm2 dec_1116 ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li_nat_ex (idx := 1117) (rd := .x11) (rd_nat := 4)
      (by omega) hpcm3 dec_1117 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_mul_nat_ex (idx := 1118) (rd := .x11)
      (by omega) hpcm4 dec_1118 hx11_m4 ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18)))) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_add_nat_ex (idx := 1119) (rd := .x11)
      (by omega) hpcm5 dec_1119 ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22))))) hx11_m5 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_li_nat_ex (idx := 1120) (rd := .x12) (rd_nat := 14)
      (by omega) hpcm6 dec_1120 (by decide) (by decide) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_mul_nat_ex (idx := 1121) (rd := .x12)
      (by omega) hpcm7 dec_1121 hx12_m7 ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_nat_ex (idx := 1122) (rd := .x12)
      (by omega) hpcm8 dec_1122 ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)))))))) hx12_m8 (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_addi_nat_ex (idx := 1123) (rd := .x13) (off := 0)
      (by omega) hpcm9 dec_1123 ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hregs17.hx9))))))))) (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx1_m11, hrm11⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 1124) (target := 269) (rd := .x1) (by omega) hpcm10 dec_1124
      (pc_jal_bwd (idx := 1124) (off := 2093732) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm_m11_17 : m11.mem = s17.mem :=
      hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))
    have hregs_m11 : FPRegs lay m11 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrm11 r hne.2.2.2.2).trans ((hrm10 r hne.2.2.2.1).trans ((hrm9 r hne.2.2.1).trans
          ((hrm8 r hne.2.2.1).trans ((hrm7 r hne.2.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.1).trans
            ((hrm4 r hne.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1))))))))))) hregs17
    obtain ⟨m12, rm12, hpcm12, hreg_m12, hmem_m12, hmul_m12⟩ := run_bi_mul_s (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 4) (pb := lay.slot 14) (L := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 1125)
      hslot16_ok hslot4_ok.toRead hslot14_ok.toRead hslot9_ok hslot10_ok hhdr
      hW_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      hpcm11 hx1_m11
      ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3))))))))
      ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6)))))
      ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9))
      ((hrm11 .x13 (by decide)).trans (by simpa using hx13_m10))
      hregs_m11.hx18 hregs_m11.hx21 hregs_m11.hx22
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (by have := hslot16_ok.lt_pow64; simp only [FPLayout.slot] at *; omega)
    have hregs_m12 : FPRegs lay m12 := FPRegs.of_calleeSaved hreg_m12 hregs_m11
    have hmem_m12_s : MemExcept s m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) := by
      have h1 : MemExcept s s17 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm16_s _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun a ha => by
          right; simp only [InRange, FPLayout.slot, FP_L_W] at ha ⊢; omega)
      have h2 : MemExcept s17 m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm_m11_17 _).trans (hmem_m12.mono fun a ha => by
          rcases ha with h|h|h
          · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
          · left; exact h
          · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
      exact h1.trans h2
    have hprod_val : getS m12 (lay.slot 16) FP_L_W = q * MU j l := by
      have h4_val : getS m11 (lay.slot 4) FP_L_W = q := by
        rw [show getS m11 (lay.slot 4) FP_L_W = getS s17 (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17]]
        rw [hmem17.getS_eq (by have := hslot4_ok.lt_pow64; omega) (Or.inl (by simp only [FPLayout.slot]; omega))]
        rw [show getS s16 (lay.slot 4) FP_L_W = getS s (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hq_mem
      have h14_val : getS m11 (lay.slot 14) FP_L_W = MU j l := by
        rw [show getS m11 (lay.slot 14) FP_L_W = getS s17 (lay.slot 14) 8 from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17], hsext17]
        rw [show getS s16 (lay.muAddr j l) 5 = getS s (lay.muAddr j l) FP_L_MU from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hMU_mem l hlj
      have h2L : getS m12 (lay.slot 16) (2 * FP_L_W) = q * MU j l := by rw [hmul_m12, h4_val, h14_val]
      have htrunc := getS_trunc_eq (s := m12) (s' := m12) (dst := lay.slot 16) (src := lay.slot 16)
        (Ls := 2 * FP_L_W) (Ld := FP_L_W) hW_pos (by omega) (fun _ _ => rfl)
        (by rw [h2L]; exact (hprod_fit l hlj).1) (by rw [h2L]; exact (hprod_fit l hlj).2)
      rw [htrunc, h2L]
    -- 1125..1133: bi_sub(muRowAddr l, muRowAddr l, slot 16, FP_L_W)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := m12)
      (idx := 1125) (addr := lay.sb + 80) (by omega) hpcm12 dec_1125
      (by rw [hregs_m12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_m12 : rdW m12 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_m12_s (lay.sb + 80) (by omega) (by
        simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb]; rintro (h|h)
        · rcases h with h|h|h|h <;> omega
        · omega), h80]
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_mul_nat_ex (idx := 1126) (rd := .x5)
      (by omega) hpcu1 dec_1126 (hx5_u1.trans h80_m12) ((hru1 .x18 (by decide)).trans hregs_m12.hx18) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_add_nat_ex (idx := 1127) (rd := .x10)
      (by omega) hpcu2 dec_1127 ((hru2 .x25 (by decide)).trans ((hru1 .x25 (by decide)).trans hregs_m12.hx25)) hx5_u2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_addi_nat_ex (idx := 1128) (rd := .x11) (off := 0)
      (by omega) hpcu3 dec_1128 hx10_u3 (by decide) (by decide) (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_li_nat_ex (idx := 1129) (rd := .x12) (rd_nat := 16)
      (by omega) hpcu4 dec_1129 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_mul_nat_ex (idx := 1130) (rd := .x12)
      (by omega) hpcu5 dec_1130 hx12_u5
      ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_m12.hx18))))) (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_add_nat_ex (idx := 1131) (rd := .x12)
      (by omega) hpcu6 dec_1131
      ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hregs_m12.hx22))))))
      hx12_u6 (by decide)
    obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_addi_nat_ex (idx := 1132) (rd := .x13) (off := 0)
      (by omega) hpcu7 dec_1132
      ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_m12.hx9))))))) (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8)
      (idx := 1133) (target := 151) (rd := .x1) (by omega) hpcu8 dec_1133
      (pc_jal_bwd (idx := 1133) (off := 2093224) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmu9_m12 : u9.mem = m12.mem :=
      hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
    obtain ⟨u10, ru10, hpcu10, hreg_u10, hmem_u10, hsub_u10⟩ := run_bi_sub (regions := regions) (s := u9)
      (dst := lay.muRowAddr l) (pa := lay.muRowAddr l) (pb := lay.slot 16) (L := FP_L_W) (ret := 1134)
      hmur_ok hmur_ok.toRead hslot16_1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      (((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4))))) |>.trans (by simp [FPLayout.muRowAddr]))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans (by simpa using hx13_u8))
    have hregs_u9 : FPRegs lay u9 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru9 r hne.2.2.2.2.2).trans ((hru8 r hne.2.2.2.2.1).trans ((hru7 r hne.2.2.2.1).trans
          ((hru6 r hne.2.2.2.1).trans ((hru5 r hne.2.2.2.1).trans ((hru4 r hne.2.2.1).trans
            ((hru3 r hne.2.1).trans ((hru2 r hne.1).trans (hru1 r hne.1))))))))) hregs_m12
    have hregs_u10 : FPRegs lay u10 := FPRegs.of_leaf hreg_u10 hregs_u9
    -- 1134..1137: l := l + 1; J fl_updm
    obtain ⟨u11, ru11, hpcu11, hmu11, hx5_u11, hru11⟩ := step_ld_ex (regions := regions) (s := u10)
      (idx := 1134) (addr := lay.sb + 80) (by omega) hpcu10 dec_1134
      (by rw [hregs_u10.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_u10 : rdW u10 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_u10.rdW_eq (by omega) (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        show rdW u9 (lay.sb + 80) = rdW m12 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu9_m12], h80_m12]
    obtain ⟨u12, ru12, hpcu12, hmu12, hx5_u12, hru12⟩ := step_addi_nat_ex (idx := 1135) (rd := .x5) (off := 1)
      (by omega) hpcu11 dec_1135 (hx5_u11.trans h80_u10) (by decide) (by decide) (by decide)
    obtain ⟨u13, ru13, hpcu13, hwr_u13, hfr_u13, hru13⟩ := step_sd_ex (regions := regions) (s := u12)
      (idx := 1136) (addr := lay.sb + 80) (by omega) hpcu12 dec_1136
      (by rw [(hru12 .x21 (by decide)).trans ((hru11 .x21 (by decide)).trans hregs_u10.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨u14, ru14, hpcu14, hmu14, hru14⟩ := step_j_ex (regions := regions) (s := u13)
      (idx := 1137) (target := 1098) (by omega) hpcu13 dec_1137
      (pc_jal_bwd (idx := 1137) (off := 2096996) (target := 1098) (by decide) (by decide) (by omega) (by omega))
    have hregs_u14 : FPRegs lay u14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru14 r).trans ((hru13 r).trans ((hru12 r hne5).trans (hru11 r hne5)))) hregs_u10
    have hmem_step : MemExcept s u14 (FPUpdmMod lay j) := by
      have h1 : MemExcept s m12 (FPUpdmMod lay j) := hmem_m12_s.mono fun a ha => by
        rcases ha with h|h
        · right; left; exact h
        · right; right; left; exact h
      have h2 : MemExcept m12 u10 (FPUpdmMod lay j) := (MemExcept.of_mem_eq hmu9_m12 _).trans
        ((MemExcept.of_memOnlyIn_range hmem_u10).mono fun a ha => by
          right; right; right; simp only [InRange, FPLayout.muRowAddr] at ha ⊢
          have h1 : (l + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ hlj
          rw [Nat.add_mul, one_mul] at h1; omega)
      have h3 : MemExcept u10 u14 (FPUpdmMod lay j) :=
        ((MemExcept.of_mem_eq (hmu12.trans hmu11) _).trans
          (fun a halt hnot => hfr_u13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmu14 _)
      exact (h1.trans h2).trans h3
    have hmur_l_new : getS u14 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
      have h_u9_l : getS u9 (lay.muRowAddr l) FP_L_W = MU_cur l := by
        rw [show getS u9 (lay.muRowAddr l) FP_L_W = getS m12 (lay.muRowAddr l) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        rw [hmem_m12_s.getS_eq hmur_ok.lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega)]
        exact hrem l le_rfl hlj
      have h_u9_p : getS u9 (lay.slot 16) FP_L_W = q * MU j l := by
        rw [show getS u9 (lay.slot 16) FP_L_W = getS m12 (lay.slot 16) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        exact hprod_val
      have h_u10 : getS u10 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
        have h := getS_sub_of_mod hW_pos hsub_u10
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).1)
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).2)
        rwa [h_u9_l, h_u9_p] at h
      have h_u14 : getS u14 (lay.muRowAddr l) FP_L_W = getS u10 (lay.muRowAddr l) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr l + 8 * w) (by have := hmur_ok.lt_pow64; omega)
          (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      rw [h_u14, h_u10]
    have hmur_other : ∀ t (ht : t < j), t ≠ l → getS u14 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W := by
      intro t ht hne
      have htk : t < k := by omega
      have h1 : getS u14 (lay.muRowAddr t) FP_L_W = getS u10 (lay.muRowAddr t) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr t + 8 * w) (by have := (lay.muRowAddr_ok htk).lt_pow64; omega)
          (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      have h2 : getS u10 (lay.muRowAddr t) FP_L_W = getS m12 (lay.muRowAddr t) FP_L_W := by
        rw [hmem_u10.getS_eq (by have := (lay.muRowAddr_ok htk).lt_pow64; omega) (by
          simp only [FPLayout.muRowAddr]
          by_cases hlt : t < l
          · left; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show t + 1 ≤ l by omega); rw [Nat.add_mul, one_mul] at h1; omega
          · right; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show l + 1 ≤ t by omega); rw [Nat.add_mul, one_mul] at h1; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]
      have h3 : getS m12 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W :=
        hmem_m12_s.getS_eq (lay.muRowAddr_ok htk).lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega)
      rw [h1, h2, h3]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (l + 1) u14 (by omega) hpcu14 hregs_u14
      (by rw [hmem_step (lay.sb + 72) (by omega) (by
        simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), h72])
      (by rw [show rdW u14 (lay.sb + 80) = rdW u13 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu14], hwr_u13, hx5_u12])
      (by rw [hmem_step.getS_eq hslot4_ok.lt_pow64 (fun w hw => by
        simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), hq_mem])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w hw => by
          have hlo : lay.muBase ≤ lay.muAddr j t + 8 * w := by simp only [FPLayout.muAddr]; omega
          have hle_mu : lay.muRowAddr j ≤ lay.muBase := by
            simp only [FPLayout.muRowAddr, FPLayout.muBase]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
          simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hlo hle_mu ⊢
          rintro (h|h|h|h)
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega
          · omega)]
        exact hMU_mem t ht)
      (fun t ht => by
        by_cases htl : t = l
        · subst htl; exact hmur_l_new
        · rw [hmur_other t (by omega) htl]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hmur_other t ht2 (by omega)]; exact hrem t (by omega) ht2)
    have hmax : max FP_L_MU FP_L_W = FP_L_W := Nat.max_eq_right p.hLMU_le_W
    have hr1_16 := (((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)
    have hrm1_11 := ((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)
    have hru1_9 := ((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)
    have hru11_14 := (((GuardedRunsLe.of_exact ru11).thenDo (GuardedRunsLe.of_exact ru12)).thenDo (GuardedRunsLe.of_exact ru13)).thenDo (GuardedRunsLe.of_exact ru14)
    have hr_body := ((((hr1_16.thenDo r17).thenDo hrm1_11).thenDo rm12).thenDo (hru1_9.thenDo ru10)).thenDo hru11_14
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul] at *; omega) (by rw [add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Full verified `fl_updm` (`1096..1137` -> `1138`). -/
theorem run_fl_updm {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {s : State} {j : Nat} (hj : j < k) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d))
    (hregs : FPRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 4) FP_L_W = q)
    (hMU_mem : ∀ t < j, 2 * getS s (lay.muAddr j t) FP_L_MU = MU j t)
    (hMUr_mem : ∀ t < j, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdm j) (cyFPUpdm j) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPUpdmMod lay j) ∧
      (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs80w := lay.hdr_ok.word (show 10 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1096) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1096 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1097) (addr := lay.sb + 80) (by omega) hpc1 dec_1097
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (FPUpdmMod lay j) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  have hmem2_eq : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_updm_loop lay p MU hj q MU_cur hprod_fit hres_fit j 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2_eq (lay.sb + 72) (by omega) (by omega), h72])
      (hwr2.trans hx5_1)
      (by rw [hmem2_eq.getS_eq (by have := (lay.slot_ok (idx := 4) (w := 1) (by decide)).lt_pow64; omega) (fun t _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), hq_mem])
      (fun t ht => by rw [hmem2_eq.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem t ht)
      (fun t ht => by omega)
      (fun t _ ht => by rw [hmem2_eq.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMUr_mem t ht)
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPUpdm; omega) (by unfold cyFPUpdm; omega), hpcf, hregsf, hmem2.trans hmemf, hdonef⟩

-- =====================================================================
-- 6. Verified `fl_sr` (`1008..1141` -> `1142`): 1-pass backward size-reduction
-- =====================================================================

private theorem fl_sr_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B0 : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k), rowSqQ B0 a ha ≤ p.S1 ^ 2) :
    ∀ (rem : Nat) (B_cur : Fin k → Fin k → Int) (MU_cur : Nat → Int) (s : State),
      FPSizeRedInv B0 B_cur MU MU_cur i rem FP_P hi p.S1 →
      (∀ r (_hr : i < r) (hrk : r < k), B_cur ⟨r, hrk⟩ = B0 ⟨r, hrk⟩) →
      (∀ m ≤ k, bD (gramMat B_cur) m = bD (gramMat B0) m) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sr) →
      FPRegs lay s →
      rdW s (lay.sb + 72) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      getS s (lay.slot 20) FP_L_W = 1 →
      (∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B_cur ⟨i, hi⟩ ⟨t, ht⟩) →
      (∀ t < rem, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ (sf : State) (B' : Fin k → Fin k → Int),
        GuardedRunsLe regions s sf (cyFPSRLoop k rem) (cyFPSRLoop k rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPSRMod lay) ∧
        SameRowLat B' B0 ∧
        (Matrix.of B').det = (Matrix.of B0).det ∧
        (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
        (∀ a (_ha : i < a) (hak : a < k), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
        (∀ m ≤ k, bD (gramMat B') m = bD (gramMat B0) m) ∧
        (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 48469 / 96750) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot4_btmp_ok : BufOk regions (lay.slot 4) FP_L_BTMP true :=
    (hslot4_ok.sub (off := 0) (n := FP_L_BTMP) p.hLBtmp_le_W) |> fun h => by simpa using h
  have hslot13_btmp_ok : BufOk regions (lay.slot 13) FP_L_BTMP true :=
    ((lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by have := p.hLBtmp_le_W; omega)) |> fun h => by simpa using h
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  have hk_le_N : k ≤ FP_N := lay.hkN
  intro rem
  induction rem with
  | zero =>
    intro B_cur MU_cur s sri htail hbD hpc hregs h72 _ _ _ hbtmp _
    simp only [ite_true] at h72
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1011) (addr := lay.sb + 72) (by omega) hpc dec_1011
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1012) (target := 1142) (by omega) hpc1 dec_1012
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h72, getReg_x0, show (BitVec.ofInt 64 (-1)).slt 0#64 = true by decide, hpc1]
        simp only [ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1012) (off := 520) (target := 1142) (by decide) (by omega)))
    refine ⟨s2, B_cur, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by unfold cyFPSRLoop; omega) (by unfold cyFPSRLoop; omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      sri.hlat, sri.hdet, sri.hpref, htail, hbD,
      fun l hl => sri.hred l (Nat.zero_le l) hl,
      fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hbtmp t ht⟩
  | succ j ih =>
    intro B_cur MU_cur s sri htail hbD hpc hregs h72 htone hB_mem hMU_mem hbtmp hMUr
    have hji : j < i := by have := sri.hrem; omega
    have hjk : j < k := by omega
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h72
    have hstep := fp_size_reduce_step inv hi (by have := p.hP_eq; have := p.hP_words_pos; omega)
      p.hS1_200_q (p.hP_unred_k hk_le_N) (fun a ha => hrows_S1 a (by omega)) sri
    set q : Int := (MU_cur j + (2 : Int) ^ (FP_P - 1)) / ((2 : Int) ^ FP_P)
    set B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, hjk⟩ q
    set MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    have hq_bnd : |(q : ℚ)| ≤ 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 := hstep.1
    have hMU_cur_bnd : ∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 := hstep.2.1
    have hB_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 4 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 ^ 2 := hstep.2.2.1
    have hsri_next : FPSizeRedInv B0 B_next MU MU_next i j FP_P hi p.S1 := hstep.2.2.2
    have hpow248_le : (23639 / 12500 : ℚ) ^ (i - 1) ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_fit_btmp : -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_BTMP - 1) := by
      have h1 : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
        have h2 : 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 ≤ 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 := by
          have : 0 ≤ p.S1 := by linarith [p.hS1_ge]
          nlinarith
        exact lt_of_le_of_lt (hq_bnd.trans h2) p.hSR_q_fit
      have hI : |q| < 2 ^ (64 * FP_L_BTMP - 1) := by exact_mod_cast h1
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hq_fit_W : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
      have hpow : (2 : Int) ^ (64 * FP_L_BTMP - 1) ≤ (2 : Int) ^ (64 * FP_L_W - 1) :=
        pow_le_pow_right₀ (by decide) (by have := p.hLBtmp_le_W; omega)
      omega
    have hmur_j_ok := lay.muRowAddr_ok hjk
    have hmur_hi_ok : BufOk regions (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hmur_j_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by have := p.hP_lt_W; omega)
    have hmur_rnd_w := hmur_j_ok.toRead.word (show FP_P_WORDS - 1 < FP_L_W by have := p.hP_words_pos; have := p.hP_lt_W; omega)
    -- 1011..1012: LD x5, 72(x21); BLT x5, x0, fl_srdone (not taken since 0 ≤ j < 2^63)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1011) (addr := lay.sb + 72) (by omega) hpc dec_1011
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hj_slt0 : (BitVec.ofNat 64 j).slt 0#64 = false := by
      have hj_lt : j < 2 ^ 63 := by have := p.hN_lt; omega
      exact bv64_bge_true_of_ge (Nat.zero_le j) hj_lt
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1012) (target := 1013) (by omega) hpc1 dec_1012
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h72, getReg_x0, hj_slt0, hpc1, pc_add4]; rfl)
    -- 1013..1022: bi_sext(slot 4, muRowAddr j + 8*FP_P_WORDS, FP_L_W - FP_P_WORDS, FP_L_W)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (idx := 1013) (rd := .x6)
      (by omega) hpc2 dec_1013 ((hr2 .x5).trans (hx5_1.trans h72)) ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 1014) (rd := .x6)
      (by omega) hpc3 dec_1014 ((hr3 .x25 (by decide)).trans ((hr2 .x25).trans ((hr1 .x25 (by decide)).trans hregs.hx25))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_li_nat_ex (idx := 1015) (rd := .x10) (rd_nat := 4)
      (by omega) hpc4 dec_1015 (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_mul_nat_ex (idx := 1016) (rd := .x10)
      (by omega) hpc5 dec_1016 hx10_5 ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 1017) (rd := .x10)
      (by omega) hpc6 dec_1017 ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)))))) hx10_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_li_nat_ex (idx := 1018) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpc7 dec_1018 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_add_nat_ex (idx := 1019) (rd := .x11)
      (by omega) hpc8 dec_1019 ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4)))) hx7_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 1020) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpc9 dec_1020 (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (idx := 1021) (rd := .x13) (off := 0)
      (by omega) hpc10 dec_1021 ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9)))))))))) (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 1022) (target := 773) (rd := .x1) (by omega) hpc11 dec_1022
      (pc_jal_bwd (idx := 1022) (off := 2096156) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs12 : FPRegs lay s12 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.1).trans
          ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.1).trans
            ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))) hregs
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13, _⟩ := run_bi_sext (regions := regions) (s := s12)
      (dst := lay.slot 4) (src := lay.muRowAddr j + 8 * FP_P_WORDS) (Ls := FP_L_W - FP_P_WORDS) (Ld := FP_L_W) (ret := 1023)
      hslot4_ok hmur_hi_ok.toRead
      (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hP_lt_W; omega) hW_pos (by have := p.hW_lt; omega) (by have := p.hW_lt; omega)
      (by omega) hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)))))
      ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9)))
      ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
      ((hr12 .x13 (by decide)).trans (by simpa using hx13_11))
    have hregs13 : FPRegs lay s13 := FPRegs.of_leaf hreg13 hregs12
    have hfloor13 : getS s13 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      rw [hsext13 (by omega)]
      exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s]
    -- 1023..1029: load rounding word MU_row[j][P_words - 1]; BGE x7, x0, fl_qok
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 1023) (addr := lay.sb + 72) (by omega) hpc13 dec_1023
      (by rw [hregs13.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_13 : rdW s13 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem13.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        show rdW s12 (lay.sb + 72) = rdW s (lay.sb + 72) from by simp [rdW, MachineState.getMem, hm12_s], h72]
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_mul_nat_ex (idx := 1024) (rd := .x6)
      (by omega) hpc14 dec_1024 (hx5_14.trans h72_13) ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_add_nat_ex (idx := 1025) (rd := .x6)
      (by omega) hpc15 dec_1025 ((hr15 .x25 (by decide)).trans ((hr14 .x25 (by decide)).trans hregs13.hx25)) hx6_15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_li_nat_ex (idx := 1026) (rd := .x7) (rd_nat := 8 * (FP_P_WORDS - 1))
      (by omega) hpc16 dec_1026 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_add_nat_ex (idx := 1027) (rd := .x6)
      (by omega) hpc17 dec_1027 ((hr17 .x6 (by decide)).trans hx6_16) hx7_17 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1028) (addr := lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) (by omega) hpc18 dec_1028
      (by rw [hx6_18, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hmur_rnd_w.1 hmur_rnd_w.2.1 hmur_rnd_w.2.2 (by decide)
    have hm19_13 : s19.mem = s13.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14))))
    have hrnd_w_eq : rdW s18 (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) = rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) := by
      rw [rdW_of_mem_eq (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14)))) _]
      rw [hmem13.rdW_eq (by have := hmur_j_ok.lt_pow64; have := p.hP_lt_W; have := p.hP_words_pos; omega) (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)]
      exact rdW_of_mem_eq hm12_s _
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r hne.2.2).trans ((hr18 r hne.2.1).trans ((hr17 r hne.2.2).trans ((hr16 r hne.2.1).trans ((hr15 r hne.2.1).trans (hr14 r hne.1)))))) hregs13
    -- Branch at 1029 -> reach lbl_fl_qok (1039) with getS (slot 4) FP_L_W = q!
    have hround_eq : q = if (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true then
        getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) + 1
      else getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      have h := getS_round_div_pow2_eq (s := s) (ptr := lay.muRowAddr j) p.hP_words_pos p.hP_lt_W
      rw [← p.hP_eq, hMUr j (by omega)] at h
      exact h
    have ⟨sq, rq, hpcq, hregsq, hmemq, hq_slot4⟩ :
        ∃ sq : State, GuardedRunsLe regions s19 sq (12 + (4 + 15 * FP_L_W)) (12 + (4 + 15 * FP_L_W)) ∧
          sq.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_qok) ∧
          FPRegs lay sq ∧
          MemOnlyIn s19 sq (lay.slot 4) (lay.slot 5) ∧
          getS sq (lay.slot 4) FP_L_W = q := by
      by_cases hneg : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true
      · -- 1029 not taken, 1030..1038: bi_add(slot 4, slot 4, slot 20, FP_L_W)
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 1029) (target := 1030) (by omega) hpc19 dec_1029
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hneg, hpc19, pc_add4]; rfl)
        obtain ⟨a2, ra2, ha2pc, ha2m, hx10_2, ha2r⟩ := step_li_nat_ex (idx := 1030) (rd := .x10) (rd_nat := 4)
          (by omega) ha1pc dec_1030 (by decide) (by decide) (by decide)
        obtain ⟨a3, ra3, ha3pc, ha3m, hx10_3, ha3r⟩ := step_mul_nat_ex (idx := 1031) (rd := .x10)
          (by omega) ha2pc dec_1031 hx10_2 ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)) (by decide)
        obtain ⟨a4, ra4, ha4pc, ha4m, hx10_4, ha4r⟩ := step_add_nat_ex (idx := 1032) (rd := .x10)
          (by omega) ha3pc dec_1032 ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))) hx10_3 (by decide)
        obtain ⟨a5, ra5, ha5pc, ha5m, hx11_5, ha5r⟩ := step_addi_nat_ex (idx := 1033) (rd := .x11) (off := 0)
          (by omega) ha4pc dec_1033 hx10_4 (by decide) (by decide) (by decide)
        obtain ⟨a6, ra6, ha6pc, ha6m, hx12_6, ha6r⟩ := step_li_nat_ex (idx := 1034) (rd := .x12) (rd_nat := 20)
          (by omega) ha5pc dec_1034 (by decide) (by decide) (by decide)
        obtain ⟨a7, ra7, ha7pc, ha7m, hx12_7, ha7r⟩ := step_mul_nat_ex (idx := 1035) (rd := .x12)
          (by omega) ha6pc dec_1035 hx12_6 ((ha6r .x18 (by decide)).trans ((ha5r .x18 (by decide)).trans ((ha4r .x18 (by decide)).trans ((ha3r .x18 (by decide)).trans ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)))))) (by decide)
        obtain ⟨a8, ra8, ha8pc, ha8m, hx12_8, ha8r⟩ := step_add_nat_ex (idx := 1036) (rd := .x12)
          (by omega) ha7pc dec_1036 ((ha7r .x22 (by decide)).trans ((ha6r .x22 (by decide)).trans ((ha5r .x22 (by decide)).trans ((ha4r .x22 (by decide)).trans ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))))))) hx12_7 (by decide)
        obtain ⟨a9, ra9, ha9pc, ha9m, hx13_9, ha9r⟩ := step_addi_nat_ex (idx := 1037) (rd := .x13) (off := 0)
          (by omega) ha8pc dec_1037 ((ha8r .x9 (by decide)).trans ((ha7r .x9 (by decide)).trans ((ha6r .x9 (by decide)).trans ((ha5r .x9 (by decide)).trans ((ha4r .x9 (by decide)).trans ((ha3r .x9 (by decide)).trans ((ha2r .x9 (by decide)).trans ((ha1r .x9).trans hregs19.hx9)))))))) (by decide) (by decide) (by decide)
        obtain ⟨a10, ra10, ha10pc, ha10m, hx1_10, ha10r⟩ := step_jal_ex (regions := regions) (s := a9)
          (idx := 1038) (target := 133) (rd := .x1) (by omega) ha9pc dec_1038
          (pc_jal_bwd (idx := 1038) (off := 2093532) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm_a10_19 : a10.mem = s19.mem :=
          ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m))))))))
        have hregs_a10 : FPRegs lay a10 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha10r r hne.2.2.2.2).trans ((ha9r r hne.2.2.2.1).trans ((ha8r r hne.2.2.1).trans
              ((ha7r r hne.2.2.1).trans ((ha6r r hne.2.2.1).trans ((ha5r r hne.2.1).trans
                ((ha4r r hne.1).trans ((ha3r r hne.1).trans ((ha2r r hne.1).trans (ha1r r)))))))))) hregs19
        obtain ⟨a11, ra11, ha11pc, hreg_a11, hmem_a11, hadd_a11⟩ := run_bi_add (regions := regions) (s := a10)
          (dst := lay.slot 4) (pa := lay.slot 4) (pb := lay.slot 20) (L := FP_L_W) (ret := 1039)
          hslot4_ok hslot4_ok.toRead hslot20_ok.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
          (by have := p.hW_lt; omega) (by omega) ha10pc hx1_10
          ((ha10r .x10 (by decide)).trans ((ha9r .x10 (by decide)).trans ((ha8r .x10 (by decide)).trans ((ha7r .x10 (by decide)).trans ((ha6r .x10 (by decide)).trans ((ha5r .x10 (by decide)).trans hx10_4))))))
          (((ha10r .x11 (by decide)).trans ((ha9r .x11 (by decide)).trans ((ha8r .x11 (by decide)).trans ((ha7r .x11 (by decide)).trans ((ha6r .x11 (by decide)).trans hx11_5))))) |>.trans (by simp [FPLayout.slot]))
          ((ha10r .x12 (by decide)).trans ((ha9r .x12 (by decide)).trans hx12_8))
          ((ha10r .x13 (by decide)).trans (by simpa using hx13_9))
        have h4_a10 : getS a10 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
          rw [show getS a10 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13], hfloor13]
        have h20_a10 : getS a10 (lay.slot 20) FP_L_W = 1 := by
          rw [show getS a10 (lay.slot 20) FP_L_W = getS s13 (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13]]
          rw [hmem13.getS_eq (by have := hslot20_ok.lt_pow64; omega) (Or.inr (by simp only [FPLayout.slot]; omega))]
          rw [show getS s12 (lay.slot 20) FP_L_W = getS s (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s], htone]
        have hsum_eq : getS a10 (lay.slot 4) FP_L_W + getS a10 (lay.slot 20) FP_L_W = q := by
          rw [h4_a10, h20_a10, hround_eq, ite_eq_left_iff.mpr (fun h => (h hneg).elim)]
        have hq_a11 : getS a11 (lay.slot 4) FP_L_W = q := by
          have h := getS_add_of_bi_add hW_pos hadd_a11 (by rw [hsum_eq]; exact hq_fit_W.1) (by rw [hsum_eq]; exact hq_fit_W.2)
          rwa [hsum_eq] at h
        have hr_a := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo (GuardedRunsLe.of_exact ra9)).thenDo (GuardedRunsLe.of_exact ra10)
        refine ⟨a11, (hr_a.thenDo ra11).mono (by omega) (by omega), ha11pc,
          FPRegs.of_leaf hreg_a11 hregs_a10,
          (MemOnlyIn.of_mem_eq hm_a10_19 _ _).trans (hmem_a11.mono le_rfl (by simp only [FPLayout.slot]; omega)),
          hq_a11⟩
      · -- 1029 taken -> lbl_fl_qok (1039)
        have hnot_slt : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = false := by
          cases hb : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64
          · rfl
          · exact (hneg hb).elim
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 1029) (target := 1039) (by omega) hpc19 dec_1029
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hnot_slt, hpc19]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg (s19.setPC) (pc_branch_fwd (idx := 1029) (off := 40) (target := 1039) (by decide) (by omega)))
        have hq_a1 : getS a1 (lay.slot 4) FP_L_W = q := by
          rw [show getS a1 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, ha1m, hm19_13], hfloor13,
            hround_eq, ite_eq_right_iff.mpr (fun h => (hneg h).elim)]
        refine ⟨a1, (GuardedRunsLe.of_exact ra1).mono (by omega) (by omega), ha1pc,
          FPRegs.of_calleeSaved (fun r _ => ha1r r) hregs19, MemOnlyIn.of_mem_eq ha1m _ _, hq_a1⟩
    have hmem_sq_s : MemOnlyIn s sq (lay.slot 4) (lay.slot 5) :=
      ((MemOnlyIn.of_mem_eq hm12_s _ _).trans (hmem13.mono le_rfl (by simp only [FPLayout.slot]; omega))).trans
        ((MemOnlyIn.of_mem_eq hm19_13 _ _).trans hmemq)
    -- 1039..1044: bi_is_zero(slot 4, FP_L_W); BNE x10, x0, fl_srn
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_li_nat_ex (idx := 1039) (rd := .x10) (rd_nat := 4)
      (by omega) hpcq dec_1039 (by decide) (by decide) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_mul_nat_ex (idx := 1040) (rd := .x10)
      (by omega) hpcz1 dec_1040 hx10_z1 ((hrz1 .x18 (by decide)).trans hregsq.hx18) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_add_nat_ex (idx := 1041) (rd := .x10)
      (by omega) hpcz2 dec_1041 ((hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hregsq.hx22)) hx10_z2 (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_addi_nat_ex (idx := 1042) (rd := .x11) (off := 0)
      (by omega) hpcz3 dec_1042 ((hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hregsq.hx9))) (by decide) (by decide) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4)
      (idx := 1043) (target := 169) (rd := .x1) (by omega) hpcz4 dec_1043
      (pc_jal_bwd (idx := 1043) (off := 2093656) (target := 169) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmz5_q : z5.mem = sq.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
    have hregs_z5 : FPRegs lay z5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrz5 r hne.2.2).trans ((hrz4 r hne.2.1).trans ((hrz3 r hne.1).trans ((hrz2 r hne.1).trans (hrz1 r hne.1))))) hregsq
    obtain ⟨z6, rz6, hpcz6, hmz6, hreg_z6, hx10_z6⟩ := run_bi_is_zero (regions := regions) (s := z5)
      (pa := lay.slot 4) (L := FP_L_W) (ret := 1044)
      hslot4_ok.toRead (by have := p.hW_lt; omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans (by simpa using hx11_z4))
    have hregs_z6 : FPRegs lay z6 :=
      { hx8  := (hreg_z6 .x8  (by decide) (by decide)).trans hregs_z5.hx8
        hx9  := (hreg_z6 .x9  (by decide) (by decide)).trans hregs_z5.hx9
        hx18 := (hreg_z6 .x18 (by decide) (by decide)).trans hregs_z5.hx18
        hx19 := (hreg_z6 .x19 (by decide) (by decide)).trans hregs_z5.hx19
        hx20 := (hreg_z6 .x20 (by decide) (by decide)).trans hregs_z5.hx20
        hx21 := (hreg_z6 .x21 (by decide) (by decide)).trans hregs_z5.hx21
        hx22 := (hreg_z6 .x22 (by decide) (by decide)).trans hregs_z5.hx22
        hx23 := (hreg_z6 .x23 (by decide) (by decide)).trans hregs_z5.hx23
        hx24 := (hreg_z6 .x24 (by decide) (by decide)).trans hregs_z5.hx24
        hx25 := (hreg_z6 .x25 (by decide) (by decide)).trans hregs_z5.hx25
        hx26 := (hreg_z6 .x26 (by decide) (by decide)).trans hregs_z5.hx26
        hx27 := (hreg_z6 .x27 (by decide) (by decide)).trans hregs_z5.hx27 }
    have hmz6_q : z6.mem = sq.mem := hmz6.trans hmz5_q
    have hq_zero_iff : getU z5 (lay.slot 4) FP_L_W = 0 ↔ q = 0 := by
      have hsq4 : getS z5 (lay.slot 4) FP_L_W = q := by
        rw [show getS z5 (lay.slot 4) FP_L_W = getS sq (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmz5_q], hq_slot4]
      rw [← hsq4]; unfold getS; dsimp only
      have hlt := getU_lt z5 (lay.slot 4) FP_L_W
      have hpow_pos : 0 < 2 ^ (64 * FP_L_W - 1) := Nat.two_pow_pos _
      split_ifs with h
      · constructor <;> intro h0 <;> omega
      · have hne1 : getU z5 (lay.slot 4) FP_L_W ≠ 0 := by omega
        have hne2 : (getU z5 (lay.slot 4) FP_L_W : Int) - (2 ^ (64 * FP_L_W) : Nat) ≠ 0 := by
          have : (getU z5 (lay.slot 4) FP_L_W : Int) < (2 ^ (64 * FP_L_W) : Nat) := by exact_mod_cast hlt
          omega
        exact ⟨fun h0 => (hne1 h0).elim, fun h0 => (hne2 h0).elim⟩
    -- Branch at 1044 -> reach lbl_fl_srn (1138) with B_next in B_tmp and MU_next in MU_row!
    have ⟨sn, rn, hpcn, hregsn, hmemn, hbtmp_n, hMUr_n⟩ :
        ∃ sn : State, GuardedRunsLe regions z6 sn
            (1 + cyFPUpdb k + cyFPUpdm j)
            (1 + cyFPUpdb k + cyFPUpdm j) ∧
          sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
          FPRegs lay sn ∧
          MemExcept z6 sn (FPSRBodyMod lay) ∧
          (∀ t (ht : t < k), getS sn (lay.btmpAddr t) FP_L_BTMP = B_next ⟨i, hi⟩ ⟨t, ht⟩) ∧
          (∀ t < j, getS sn (lay.muRowAddr t) FP_L_W = MU_next t) := by
      by_cases hq0 : q = 0
      · -- q = 0: BNE x10, x0, fl_srn is TAKEN!
        have hu0 : getU z5 (lay.slot 4) FP_L_W = 0 := hq_zero_iff.mpr hq0
        obtain ⟨b1, rb1, hb1pc, hb1m, hb1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 1044) (target := 1138) (by omega) hpcz6 dec_1044
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_left_iff.mpr (fun h => (h hu0).elim), getReg_x0, show (1#64 != 0#64) = true by decide, hpcz6]
            simp only [ite_true]
            exact congrArg (z6.setPC) (pc_branch_fwd (idx := 1044) (off := 376) (target := 1138) (by decide) (by omega)))
        have hBnext_eq : B_next = B_cur := by
          funext r c; dsimp only [B_next]; unfold rowUpdate
          by_cases hr : r = ⟨i, hi⟩ <;> simp [hr, hq0]
        have hMUnext_eq : ∀ t < j, MU_next t = MU_cur t := fun t ht => by
          dsimp only [MU_next]; simp only [ht, ite_true, hq0, zero_mul, sub_zero]
        refine ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hb1pc,
          FPRegs.of_calleeSaved (fun r _ => hb1r r) hregs_z6,
          MemExcept.of_mem_eq hb1m _,
          fun t ht => by
            rw [hBnext_eq, show getS b1 (lay.btmpAddr t) FP_L_BTMP = getS sq (lay.btmpAddr t) FP_L_BTMP from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64
              (Or.inr (by simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase]; omega))]
            exact hbtmp t ht,
          fun t ht => by
            rw [hMUnext_eq t ht, show getS b1 (lay.muRowAddr t) FP_L_W = getS sq (lay.muRowAddr t) FP_L_W from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64
              (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))]
            exact hMUr t (by omega)⟩
      · -- q ≠ 0: 1044 not taken -> direct native 3×1 run_fl_updb (1045..1088 -> 1096) -> run_fl_updm!
        have hu_ne : getU z5 (lay.slot 4) FP_L_W ≠ 0 := fun h0 => hq0 (hq_zero_iff.mp h0)
        obtain ⟨c1, rc1, hc1pc, hc1m, hc1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 1044) (target := 1045) (by omega) hpcz6 dec_1044
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_right_iff.mpr (fun h => (hu_ne h).elim), getReg_x0, show (0#64 != 0#64) = false by decide, hpcz6, pc_add4]; rfl)
        have hregs_c1 : FPRegs lay c1 := FPRegs.of_calleeSaved (fun r _ => hc1r r) hregs_z6
        have hmc1_sq : c1.mem = sq.mem := hc1m.trans hmz6_q
        -- Overflow bounds for run_fl_updb
        have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
        have hpow_le : (23639 / 12500 : ℚ) ^ (i - 1) ≤ (23639 / 12500 : ℚ) ^ (FP_N - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hres_b_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c ∧
            B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c < 2 ^ (64 * FP_L_BTMP - 1) := by
          intro c
          have heq : B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c = B_next ⟨i, hi⟩ c := by
            dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) c]
          rw [heq]
          have h1 : |(B_next ⟨i, hi⟩ c : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
            have h2 : 4 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 ^ 2 ≤ 4 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (sq_nonneg _)
            exact lt_of_le_of_lt ((hB_next_bnd c).trans h2) p.hSR_Btmp_fit
          have hI : |B_next ⟨i, hi⟩ c| < 2 ^ (64 * FP_L_BTMP - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        -- Run native 4×1 fl_updb!
        obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hbtmp_u1⟩ :=
          run_fl_updb lay B0 hjk q (fun c => B_cur ⟨i, hi⟩ c) hq_fit_btmp hres_b_fit
            hc1pc hregs_c1
            (by rw [rdW_of_mem_eq hmc1_sq, hmem_sq_s.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega), h72])
            (by rw [getS_of_mem_eq hmc1_sq, hq_slot4])
            (fun t ht => by
              rw [getS_of_mem_eq hmc1_sq, hmem_sq_s.getS_eq (lay.bAddr_ok hjk ht).lt_pow64 (Or.inl (by
                have hlt := lay.bAddr_lt_sb hjk ht (show 0 < FP_L_B by decide)
                have hL : FP_L_B = 1 := rfl
                simp only [FPLayout.slot, FPLayout.tb]; omega))]
              exact hB_mem j t hjk ht)
            (fun t ht => by
              rw [getS_of_mem_eq hmc1_sq, hmem_sq_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64
                (Or.inr (by simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb]; omega))]
              exact hbtmp t ht)
        -- Overflow bounds for run_fl_updm
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        have hprod_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hmu_le := p.mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast; rw [abs_mul]
            have h2 : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h3 : 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P ≤ 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P
                  = (2 * (23639 / 12500 : ℚ) ^ (i - 1)) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (2 * (23639 / 12500 : ℚ) ^ (FP_N - 2)) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 2 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 * (2 : ℚ) ^ FP_P := by ring
            exact lt_of_le_of_lt (h2.trans h3) p.hSR_MU_fit
          have hI : |q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hres_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧
            MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hcur := hMU_cur_bnd l (by omega)
          rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hcur
          have hmu_le := p.mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((MU_cur l - q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast
            have htri := abs_sub (MU_cur l : ℚ) ((q : ℚ) * (MU j l : ℚ))
            rw [abs_mul] at htri
            have hmul : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 2 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h2 : 4 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P ≤ 4 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 4 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P
                  = (4 * (23639 / 12500 : ℚ) ^ (i - 1)) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (4 * (23639 / 12500 : ℚ) ^ (FP_N - 2)) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 4 * (23639 / 12500 : ℚ) ^ (FP_N - 2) * p.S1 * (2 : ℚ) ^ FP_P := by ring
            have hsum : |(MU_cur l : ℚ)| + |(q : ℚ)| * |(MU j l : ℚ)| ≤ 4 * (23639 / 12500 : ℚ) ^ (i - 1) * p.S1 * (2 : ℚ) ^ FP_P := by
              linarith
            exact lt_of_le_of_lt ((htri.trans hsum).trans h2) p.hSR_prod_fit
          have hI : |MU_cur l - q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hq4_u1 : getS u1 (lay.slot 4) FP_L_W = q := by
          rw [hmem_u1.getS_eq hslot4_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.btmpBase]; omega)),
              getS_of_mem_eq hmc1_sq, hq_slot4]
        -- Run fl_updm!
        have h72_u1 : rdW u1 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hmem_u1.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.btmpBase, FPLayout.tb]; omega)),
              rdW_of_mem_eq hmc1_sq, hmem_sq_s.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega), h72]
        obtain ⟨u2, ru2, hpcu2, hregs_u2, hmem_u2, hmur_u2⟩ :=
          run_fl_updm lay p MU hjk q MU_cur hprod_m_fit hres_m_fit
            hpcu1 hregs_u1 h72_u1 hq4_u1
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muAddr_ok hjk ht).lt_pow64 (Or.inr (by
                have hkv : k * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) :=
                  Nat.mul_le_mul_left k (by unfold FP_L_BTMP FP_L_W; decide)
                simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
                  FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega))]
              rw [getS_of_mem_eq hmc1_sq, hmem_sq_s.getS_eq (lay.muAddr_ok hjk ht).lt_pow64
                (Or.inr (by simp only [FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))]
              exact hMU_mem j t hji ht)
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (Or.inr (by
                have hkv : k * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) :=
                  Nat.mul_le_mul_left k (by unfold FP_L_BTMP FP_L_W; decide)
                simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase,
                  FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega))]
              rw [getS_of_mem_eq hmc1_sq, hmem_sq_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64
                (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))]
              exact hMUr t (by omega))
        have hmem_z6_u2 : MemExcept z6 u2 (FPSRBodyMod lay) :=
          ((MemExcept.of_mem_eq hc1m _).trans ((MemExcept.of_memOnlyIn_range hmem_u1).mono fun _ h =>
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))).trans
            (hmem_u2.mono fun a ha => by
              rcases ha with h|h|h|h
              · left; exact h
              · right; right; left; exact h
              · right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
              · right; right; right; right; right
                simp only [InRange, FPLayout.muRowAddr, FPLayout.muBase] at h ⊢
                have := Nat.mul_le_mul_right (8 * FP_L_W) hjk.le; omega)
        refine ⟨u2, (((GuardedRunsLe.of_exact rc1).thenDo ru1).thenDo ru2).mono (by omega) (by omega),
          hpcu2, hregs_u2, hmem_z6_u2,
          fun t ht => by
            rw [hmem_u2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by
              have hkv : k * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_W) :=
                Nat.mul_le_mul_left k (by unfold FP_L_BTMP FP_L_W; decide)
              have hhi : lay.btmpAddr t + 8 * w < lay.muRowBase := by
                have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ ht
                rw [Nat.add_mul, one_mul] at h1
                simp only [FPLayout.btmpAddr, FPLayout.btmpBase,
                  FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.tb] at hw ⊢
                omega
              have hlo : lay.slot 18 ≤ lay.btmpAddr t + 8 * w := by
                simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase,
                  FPLayout.rBase, FPLayout.dBase, FPLayout.tb]; omega
              simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at hhi hlo ⊢
              rintro (h|h|h|h) <;> omega)]
            rw [hbtmp_u1 t ht]; dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) ⟨t, ht⟩],
          fun t ht => by dsimp only [MU_next]; simp only [ht, ite_true]; exact hmur_u2 t ht⟩
    -- 1138..1141: f_j := j - 1; J fl_sr (1011)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 1138) (addr := lay.sb + 72) (by omega) hpcn dec_1138
      (by rw [hregsn.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_sn : rdW sn (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmemn (lay.sb + 72) (by omega) (not_fpSRBodyMod_sb72 lay), rdW_of_mem_eq hmz6_q,
        hmem_sq_s.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega), h72]
    have hdec_val : BitVec.ofNat 64 j + signExtend12 (4095 : BitVec 12) =
        if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1) := by
      by_cases hj0 : j = 0
      · subst hj0; simp only [ite_true, sext12_neg1]; decide
      · simp only [hj0, ite_false]; exact bv64_sub_one (by omega) (by have := p.hN_lt; omega)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1)
      (idx := 1139) (rd := .x5) (val := if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1))
      (by omega) hpcn1 dec_1139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_n1, h72_sn, hdec_val]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2)
      (idx := 1140) (addr := lay.sb + 72) (by omega) hpcn2 dec_1140
      (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hregsn.hx21),
        show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3)
      (idx := 1141) (target := 1011) (by omega) hpcn3 dec_1141
      (pc_jal_bwd (idx := 1141) (off := 2096632) (target := 1011) (by decide) (by decide) (by omega) (by omega))
    have hregs_n4 : FPRegs lay n4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne5).trans (hrn1 r hne5)))) hregsn
    have hmem_step : MemExcept s n4 (FPSRMod lay) := by
      have h1 : MemExcept s z6 (FPSRMod lay) :=
        ((MemExcept.of_memOnlyIn_range hmem_sq_s).mono fun a ha => by
          right; right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega).trans
          (MemExcept.of_mem_eq hmz6_q _)
      have h2 : MemExcept z6 sn (FPSRMod lay) := hmemn.mono fun _ h => Or.inr h
      have h3 : MemExcept sn n4 (FPSRMod lay) :=
        ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans
          (fun a halt hnot => hfr_n3 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmn4 _)
      exact (h1.trans h2).trans h3
    have hmem_n4_sn : MemExcept sn n4 (fun a => a = lay.sb + 72) :=
      ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans (fun a halt hnot => hfr_n3 a halt hnot)).trans
        (MemExcept.of_mem_eq hmn4 _)
    have htail_next : ∀ r (hr : i < r) (hrk : r < k), B_next ⟨r, hrk⟩ = B0 ⟨r, hrk⟩ := by
      intro r hr hrk
      funext c; dsimp only [B_next]; unfold rowUpdate
      have hne : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hne, ite_false]; exact congrFun (htail r hr hrk) c
    have hbD_next : ∀ m ≤ k, bD (gramMat B_next) m = bD (gramMat B0) m := fun m hm =>
      (bD_rowUpdate_eq B_cur hji hi q hm).trans (hbD m hm)
    obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩ :=
      ih B_next MU_next n4 hsri_next htail_next hbD_next hpcn4 hregs_n4
        (by rw [rdW_of_mem_eq hmn4, hwr_n3, hx5_n2])
        (by rw [hmem_step.getS_eq hslot20_ok.lt_pow64 (fun t ht => not_fpSRMod_tone lay ht), htone])
        (fun r u hr hu => by
          rw [hmem_step.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t ht => not_fpSRMod_bAddr lay hr hu ht)]
          exact hB_mem r u hr hu)
        (fun a b ha hb => by
          rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => not_fpSRMod_muAddr lay)]
          exact hMU_mem a b ha hb)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
          exact hbtmp_n t ht)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
          exact hMUr_n t ht)
    have hmax1 : max (FP_L_W - FP_P_WORDS) FP_L_W = FP_L_W := Nat.max_eq_right (by omega)
    have hr1_12 := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    have hr14_19 := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hrz1_5 := ((((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2)).thenDo (GuardedRunsLe.of_exact rz3)).thenDo (GuardedRunsLe.of_exact rz4)).thenDo (GuardedRunsLe.of_exact rz5)
    have hrn1_4 := (((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)
    have hr_body := ((((((hr1_12.thenDo r13).thenDo hr14_19).thenDo rq).thenDo hrz1_5).thenDo rz6).thenDo rn).thenDo hrn1_4
    refine ⟨sf, B', (hr_body.thenDo rf).mono (by rw [hmax1]; simp only [cyFPSRLoop, cyFPSRStep]; omega) (by rw [hmax1]; simp only [cyFPSRLoop, cyFPSRStep]; simp only [instructionCycles]; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩

/-- Full verified `fl_sr` (`1008..1141` -> `1142`): 1-pass backward size-reduction of row `i`. -/
theorem run_fl_sr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B0 : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k), rowSqQ B0 a ha ≤ p.S1 ^ 2)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B0 i l hi (by omega)| ≤
        188 * ((391910981 / 100000000 : ℚ) ^ l * p.S1 / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ ⟨u, hu⟩)
    (hMU_mem : ∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B0 ⟨i, hi⟩ ⟨t, ht⟩)
    (hMUr : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    ∃ (sf : State) (B' : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf (cyFPSRAt k i) (cyFPSRAt k i) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPSRMod lay) ∧
      SameRowLat B' B0 ∧
      (Matrix.of B').det = (Matrix.of B0).det ∧
      (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
      (∀ a (_ha : i < a) (hak : a < k), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
      (∀ m ≤ k, bD (gramMat B') m = bD (gramMat B0) m) ∧
      (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 48469 / 96750) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1008..1010: LD x5, 64(x21); ADDI x5, x5, -1; SD x5, 72(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1008) (addr := lay.sb + 64) (by omega) hpc dec_1008
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_addi_neg1_ex (idx := 1009) (rd := .x5)
    (by omega) hpc1 dec_1009 (hx5_1.trans h64) hi1 (by have := lay.hkN; have := p.hN_lt; omega) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 1010) (addr := lay.sb + 72) (by omega) hpc2 dec_1010
    (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
      show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs72w.1 hs72w.2.1 hs72w.2.2
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r).trans ((hr2 r hne5).trans (hr1 r hne5))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 72) :=
    (MemExcept.of_mem_eq (hm2.trans hm1) _).trans (fun a halt hnot => hfr3 a halt hnot)
  have hsri0 : FPSizeRedInv B0 B0 MU MU_row i i FP_P hi p.S1 :=
    { hrem := le_rfl
      hlat := sameRowLat_refl B0
      hdet := rfl
      hpref := fun _ _ => rfl
      hred := fun t ht1 ht2 => by omega
      hmag := fun l hl => by
        have h1 := p.gsMuQ_abs_le hi hl inv (hrows_S1 i hi)
        have h2 : (23639 / 20000 : ℚ) ^ l ≤ (23639 / 20000 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : p.S1 * (23639 / 20000 : ℚ) ^ l ≤ p.S1 * (23639 / 20000 : ℚ) ^ (i - 1) :=
          mul_le_mul_of_nonneg_left h2 (by linarith [p.hS1_ge])
        simp only [Nat.sub_self, pow_zero, one_mul]; linarith
      herr := fun l hl => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact hMU_init l hl
      hbnd := fun c => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact entry_abs_le_of_rowSqQ B0 hi (by linarith [p.hS1_ge]) (hrows_S1 i hi) c }
  obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩ :=
    fl_sr_loop lay p B0 MU D hi1 hi inv hrows_S1 i B0 MU_row s3 hsri0 (fun _ _ _ => rfl) (fun _ _ => rfl) hpc3 hregs3
      (by simp only [show i ≠ 0 by omega, ite_false]; exact hwr3.trans hx5_2)
      (by rw [hmem3.getS_eq hslot20_ok.lt_pow64 (fun t _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone])
      (fun r u hr hu => by rw [hmem3.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t ht => by have := lay.bAddr_lt_sb hr hu ht; omega)]; exact hB_mem r u hr hu)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
      (fun t ht => by rw [hmem3.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by rw [hmem3.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMUr t ht)
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  refine ⟨sf, B', (hr_pre.thenDo rf).mono (by unfold cyFPSRAt; omega) (by unfold cyFPSRAt; omega),
    hpcf, hregsf, (hmem3.mono fun _ h => Or.inl h).trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩

-- =====================================================================
-- 7. Verified `fl_sttmp` (`1142..1161` -> `1162`): truncate `B_tmp` -> `B[i]`
-- =====================================================================

private theorem fl_sttmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {i : Nat} (hi : i < k)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.bAddr i t) FP_L_B = rowI ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (21 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (21 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs _ h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1144) (addr := lay.sb + 232) (by omega) hpc dec_1144
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1145) (target := 1162) (by omega) hpc1 dec_1145
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1145) (off := 68) (target := 1162) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hbtmp hdone
    have hck : c < k := by omega
    have hb_ok := lay.bAddr_ok hi hck
    have hbtmp_ok := lay.btmpAddr_ok hck
    -- 1144..1145: LD x5, 232(x21); BGE x5, x8, fl_sttmp_d (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1144) (addr := lay.sb + 232) (by omega) hpc dec_1144
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1145) (target := 1146) (by omega) hpc1 dec_1145
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 1146..1151: x10 = lay.bAddr i c
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1146) (addr := lay.sb + 64) (by omega) hpc2 dec_1146
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_2 : rdW s2 (lay.sb + 64) = BitVec.ofNat 64 i := by rw [rdW_of_mem_eq (hm2.trans hm1), h64]
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 1147) (rd := .x7)
      (by omega) hpc3 dec_1147 (hx7_3.trans h64_2) ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1148) (rd := .x7)
      (by omega) hpc4 dec_1148 ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))) hx7_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_li_nat_ex (idx := 1149) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc5 dec_1149 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_mul_nat_ex (idx := 1150) (rd := .x28)
      (by omega) hpc6 dec_1150 ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))) hx28_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 1151) (rd := .x10)
      (by omega) hpc7 dec_1151 ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)) hx28_7 (by decide)
    -- 1152..1157: bi_sext(bAddr i c, btmpAddr c, FP_L_BTMP, FP_L_B)
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 1152) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc8 dec_1152 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_mul_nat_ex (idx := 1153) (rd := .x6)
      (by omega) hpc9 dec_1153 ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))))))))) hx6_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 1154) (rd := .x11)
      (by omega) hpc10 dec_1154 ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))))))))) hx6_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1155) (rd := .x12) (rd_nat := FP_L_BTMP)
      (by omega) hpc11 dec_1155 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 1156) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc12 dec_1156 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1157) (target := 773) (rd := .x1) (by omega) hpc13 dec_1157
      (pc_jal_bwd (idx := 1157) (off := 2095616) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ k * k := by
        have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [FPLayout.bAddr, FPLayout.bStride]; ring
      have heq2 : lay.bBase + k * lay.bStride = lay.bBase + 8 * (k * k * FP_L_B) := by
        simp only [FPLayout.bStride]; ring
      have hle_sb := lay.bBase_end_le_sb
      simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, _, htrunc15⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.bAddr i c) (src := lay.btmpAddr c) (Ls := FP_L_BTMP) (Ld := FP_L_B) (ret := 1158)
      hb_ok hbtmp_ok.toRead (Or.inr (Or.inl hdisj)) hBtmp_pos p.hLB_pos
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : FPRegs lay s14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.1).trans ((hr9 r hne.2.1).trans
            ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : FPRegs lay s15 := FPRegs.of_leaf hreg15 hregs14
    -- 1158..1161: c := c + 1; J fl_sttmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 1158) (addr := lay.sb + 232) (by omega) hpc15 dec_1158
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      have hlt_sb := lay.bAddr_lt_sb hi hck (show 0 < FP_L_B by decide)
      have hL : FP_L_B = 1 := rfl
      rw [hmem15.rdW_eq (by omega) (by omega), rdW_of_mem_eq hm14_s, h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 1159) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_1159 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 1160) (addr := lay.sb + 232) (by omega) hpc17 dec_1160
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 1161) (target := 1144) (by omega) hpc18 dec_1161
      (pc_jal_bwd (idx := 1161) (off := 2097084) (target := 1144) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hb_ic_new : getS s19 (lay.bAddr i c) FP_L_B = rowI ⟨c, hck⟩ := by
      have h1 : getS s19 (lay.bAddr i c) FP_L_B = getS s15 (lay.bAddr i c) FP_L_B := by
        apply getS_congr; intro t ht
        have hlt_sb := lay.bAddr_lt_sb hi hck ht
        have h18 := hfr18 (lay.bAddr i c + 8 * t) (by have := hb_ok.lt_pow64; omega) (by omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      have hsrc_val : getS s14 (lay.btmpAddr c) FP_L_BTMP = rowI ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hbtmp c hck
      rw [h1, htrunc15 p.hLB_lt_Btmp (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).1) (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).2), hsrc_val]
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, FPLayout.bStride] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : lay.bBase + (i + 1) * (8 * FP_L_B * k) = lay.bBase + i * (8 * FP_L_B * k) + k * (8 * FP_L_B) := by ring
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by
        have hlt_sb := lay.bAddr_lt_sb hi hck (show 0 < FP_L_B by decide)
        have hL : FP_L_B = 1 := rfl
        simp only [InRange, FPLayout.bAddr, hL] at *; omega), h64])
      (by rw [rdW_of_mem_eq hm19, hwr18, hx5_17])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by
          intro h; rcases h with h|h
          · simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.tb] at h; omega
          · have hhi : lay.bAddr i (c + 1) ≤ lay.btmpBase := by
              have hrc : i * k + c + 1 ≤ k * k := by
                have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
                omega
              have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
              have heq1 : lay.bAddr i (c + 1) = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
                simp only [FPLayout.bAddr, FPLayout.bStride]; ring
              have heq2 : lay.bBase + k * lay.bStride = lay.bBase + 8 * (k * k * FP_L_B) := by
                simp only [FPLayout.bStride]; ring
              have hle_sb := lay.bBase_end_le_sb
              simp only [FPLayout.btmpBase, FPLayout.tb]; omega
            simp only [InRange, FPLayout.btmpAddr] at h; omega)]
        exact hbtmp t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hb_ic_new
        · rw [hmem_step.getS_eq (lay.bAddr_ok hi (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · have hlt_sb := lay.bAddr_lt_sb (r := i) (c := t) hi (by omega) hw; omega
            · simp only [InRange, FPLayout.bAddr] at h
              have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_BTMP FP_L_B = FP_L_BTMP := Nat.max_eq_left p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; omega) (by rw [hmax, add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_sttmp` (`1142..1161` -> `1162`): writes `B_tmp` (`FP_L_BTMP`) back into row `i` of `B` (`FP_L_B`). -/
theorem run_fl_sttmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {s : State} {i : Nat} (hi : i < k)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPSttmp k) (cyFPSttmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) ∧
      (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1142) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1142 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1143) (addr := lay.sb + 232) (by omega) hpc1 dec_1143
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_sttmp_loop lay p rowI hi hrow_fit k 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
      (hwr2.trans hx5_1)
      (fun t ht => by rw [hmem2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [FPLayout.bAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPSttmp; omega) (by unfold cyFPSttmp; omega), hpcf, hregsf,
    (hmem2.mono fun _ h => Or.inl h).trans hmemf', hdonef⟩

end HermiteSVP.Gen
