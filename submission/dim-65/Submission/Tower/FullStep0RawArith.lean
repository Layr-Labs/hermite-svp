import Submission.Tower.FullStep0TightOps

/-!
# Wide Step 0 Primal & Dual SVP Raw, `LLL`, and `SizeRedRng` Wrappers (`FullStep0Raw`)

Unified wide-gap Step 0 RV64IM-to-math wrappers supporting the full Step 0 invariant regime
(**`G k ≤ 2^80`**, **`G_sqrt = 2^40`**, **`M_sq = 2^207`**, **`S1 = 2^107`**, **`gsSqQ ≥ 2^{-105}`**,
**`η = 1/1001`**, **0 RV64IM instr changes**):
1. `step0_D_bounds_wide`, `step0_dualSetupArithOk_wide`, `step0_fpEnumArithOk_wide` (`0 < D < 2^700`).
2. `step0_primal_x_bound_tight` (`q ≤ 16 → 2^{14+M_exp}`, `q ≤ 28 → 2^{22+M_exp}`) &
   `step0_dual_x_natAbs_le_wide` (`hgs_rat_last ≤ if q ≤ 16 then 101 else 1000`).
3. `step0_primal_rho_rel_of_Q_le` & `step0_dual_rho_rel_wide` (`hgs_rat0`/`hgs_rat_last ≤ 2^13`,
   general `hgs_rat_all ≤ 2^50`).
4. `step0_primalSvpRaw_tight` & `step0_dualSvpRaw_tight` (also exporting `hmin_prim` / `hmin_dual`).
5. `fpLLLRange_s8_step0` & `step0_fpSizeRedRng_s8` (`G k ≤ 2^80, M_sq = 2^207, S1 = 2^107`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1024

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 1: Wide `D`, `DualSetupArithOk`, and `FPEnumArithOk` Bounds
-- =====================================================================

theorem fpCholeskyInvTight_hG_big_80 {k : Nat} (hk65 : k ≤ 65) {G : Nat → ℚ}
    (hGk : G k ≤ (2 : ℚ) ^ 80) :
    G k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 384 := by
  have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 130 :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℚ) ≤ 4) k).trans
      ((pow_le_pow_right₀ (by norm_num) hk65).trans_eq (by rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]))
  calc G k * (37 / 10 : ℚ) ^ k * 10000
      ≤ (2 : ℚ) ^ 80 * (2 : ℚ) ^ 130 * (2 : ℚ) ^ 14 :=
        mul_le_mul (mul_le_mul hGk h37 (by positivity) (by positivity)) (by norm_num) (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 224 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

theorem step0_6000_pow_9_2_65_le : 6000 * (9 / 2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 154 := by
  have hQ : (6000 : ℚ) * (9 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 219 := by exact_mod_cast (by decide : 6000 * 9 ^ 65 ≤ 2 ^ 219)
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 65)]
  exact hQ.trans_eq (by rw [← pow_add])

theorem step0_eps8_wide_le {k : Nat} (hk65 : k ≤ 65) {G : Nat → ℚ} (hGk : G k ≤ (2 : ℚ) ^ 80) :
    G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 170 := by
  have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 130 :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℚ) ≤ 4) k).trans
      ((pow_le_pow_right₀ (by norm_num) hk65).trans_eq (by rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc G k * (37 / 10 : ℚ) ^ k * (2 : ℚ) ^ 170
      ≤ (2 : ℚ) ^ 80 * (2 : ℚ) ^ 130 * (2 : ℚ) ^ 170 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGk h37 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 380 := by rw [← pow_add, ← pow_add]
    _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)

/-- Wide `D` bounds from `FPCholeskyInvTight` (`G k ≤ 2^80`, `gsSqQ ≤ 2^207`, `gsSqQ ≥ 2^{-105}`). -/
theorem step0_D_bounds_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) :
    ∀ r (hr : r < q),
      0 < D (a + r) ∧
      (D (a + r) : ℚ) < (2 : ℚ) ^ 598 ∧
      (2 : ℚ) ^ 268 ≤ (D (a + r) : ℚ) ∧
      (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ∧
      (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by
  intro r hr
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : G (a + r) * (37 / 10 : ℚ) ^ (a + r) / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num)]
    have hmul := mul_le_mul (hchol.hG_le (a + r) (by omega))
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + r ≤ k))
      (by positivity) (by linarith only [hchol.hG_ge1 k])
    exact (mul_le_mul_of_nonneg_right hmul (by norm_num)).trans ((fpCholeskyInvTight_hG_big_80 hk65 hG_le).trans_eq (one_mul _).symm)
  have hgp := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have herr := hchol.hD_err (a + r) (by omega); simp only [gsSqS_zero] at herr
  have hab := abs_le.mp (herr.trans (mul_le_mul_of_nonneg_right hsm hgp.le))
  have hlo : (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 := by
    linarith only [hab.1]
  have hhi : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by
    linarith only [hab.2]
  have hD_pos : 0 < D (a + r) := by
    exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
  have hD_ub : (D (a + r) : ℚ) < (2 : ℚ) ^ 598 := by
    have h1 := (div_le_iff₀ hP_pos).mp (hhi.trans (mul_le_mul_of_nonneg_left (hgs_le (a + r) (by omega)) (by norm_num)))
    calc (D (a + r) : ℚ) ≤ (10001 / 10000 : ℚ) * ((2 : ℚ) ^ 213 * (2 : ℚ) ^ 384) := by rw [← mul_assoc]; exact h1
      _ < 2 * ((2 : ℚ) ^ 213 * (2 : ℚ) ^ 384) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 598 := by rw [← pow_add, ← pow_succ']
  have hD_lb : (2 : ℚ) ^ 268 ≤ (D (a + r) : ℚ) := by
    have h1 := (le_div_iff₀ hP_pos).mp ((mul_le_mul_of_nonneg_left (hgs_lb r hr) (by norm_num)).trans hlo)
    have h2 : (2 : ℚ) ^ 268 ≤ (9999 / 10000 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ 115) * (2 : ℚ) ^ 384 := by
      have hp : (2 : ℚ) ^ 384 = (2 : ℚ) ^ 115 * (2 * (2 : ℚ) ^ 268) := by rw [← pow_succ', ← pow_add]
      rw [hp]; have hne : (2 : ℚ) ^ 115 ≠ 0 := by positivity
      field_simp [hne]; norm_num
    exact h2.trans h1
  exact ⟨hD_pos, hD_ub, hD_lb, hlo, hhi⟩

private theorem fsr_pow_8_5_28 : (8 / 5 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 := by
  have hr : (8 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 * (5 : ℝ) ^ 28 := by exact_mod_cast (by decide : 8 ^ 28 ≤ 2 ^ 19 * 5 ^ 28)
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ 28)]; exact hr

theorem step0_dualSetupArithOk_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) :
    DualSetupArithOk q a MU D := by
  have hDb := step0_D_bounds_wide haq hk65 hchol hG_le hgs_le hgs_lb
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ 384 :=
    fun i hi j hj => (hmu502 i hi j hj).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hPK : (20 * q : ℝ) ≤ (2 : ℝ) ^ 384 :=
    (by exact_mod_cast (by omega : 20 * q ≤ 1024) : (20 * q : ℝ) ≤ (2 : ℝ) ^ 10).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have hLInv_bd := fpDualLInv_abs_le hmu hPK
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  refine ⟨fun r hr => (hDb r hr).1, ?_, ?_, ?_⟩
  · intro r hr; unfold fpDualD
    have hden_pos := (hDb (q - 1 - r) (by omega)).1
    have hq_le : (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r)) < (2 : Int) ^ 714 := by
      rw [Int.ediv_lt_iff_lt_mul hden_pos]
      have hQ : ((D (a + (q - 1)) * (2 : Int) ^ 384 : Int) : ℚ) < (((2 : Int) ^ 714 * D (a + (q - 1 - r)) : Int) : ℚ) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
        calc (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384
            < (2 : ℚ) ^ 598 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right (hDb (q - 1) (by omega)).2.1 (by positivity)
          _ = (2 : ℚ) ^ 714 * (2 : ℚ) ^ 268 := by rw [← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 714 * (D (a + (q - 1 - r)) : ℚ) := mul_le_mul_of_nonneg_left (hDb (q - 1 - r) (by omega)).2.2.1 (by positivity)
      exact Int.cast_lt.mp hQ
    exact lt_trans hq_le (pow_lt_pow_right₀ (by decide) (by decide))
  · intro i hi j hj
    have h2 : (8 / 5 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 19 := by
      have hp : (8 / 5 : ℝ) ^ (i - j) ≤ (8 / 5 : ℝ) ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hp, fsr_pow_8_5_28]
    have hR : ((|fpDualLInv 384 MU a i j| : Int) : ℝ) < (((2 : Int) ^ 447 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      calc ((|fpDualLInv 384 MU a i j| : Int) : ℝ) ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (2 : ℝ) ^ 384 := by
              simpa only [Int.cast_abs] using hLInv_bd i hi j hj
        _ < (2 : ℝ) ^ 19 * (2 : ℝ) ^ 384 := mul_lt_mul_of_pos_right h2 hP_pos
        _ = (2 : ℝ) ^ 403 := by rw [← pow_add]
        _ < (2 : ℝ) ^ 447 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact Int.cast_lt.mp hR
  · intro i hi j hj m hjm hmi
    let P2 : Int := (2 : Int) ^ 384
    have hP2_pos : (0 : Int) < P2 := pow_pos (by decide) 384
    have hP2R : (P2 : ℝ) = (2 : ℝ) ^ 384 := by dsimp only [P2]; rw [Int.cast_pow, Int.cast_ofNat]
    have hterm_le : ∀ t ∈ Finset.Ico (j + 1) m,
        |(((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2 : Int) : ℝ)| ≤ (2 : ℝ) ^ 404 := fun t ht => by
      have ⟨hjt, htm⟩ := Finset.mem_Ico.mp ht
      have hL : |((fpDualLInv 384 MU a i t : Int) : ℝ)| ≤ (2 : ℝ) ^ 403 := by
        have hp : (8 / 5 : ℝ) ^ (i - t) - 1 ≤ (2 : ℝ) ^ 19 := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8 / 5) (show i - t ≤ 28 by omega)
          linarith only [this, fsr_pow_8_5_28]
        exact (hLInv_bd i hi t (by omega)).trans ((mul_le_mul_of_nonneg_right hp hP_pos.le).trans_eq (by rw [← pow_add]))
      have hM : |((MU (a + t) (a + j) : Int) : ℝ)| ≤ (2 : ℝ) ^ 384 :=
        (hmu t (by omega) j (by omega)).trans (mul_le_of_le_one_left hP_pos.le (by norm_num))
      set z : Int := fpDualLInv 384 MU a i t * MU (a + t) (a + j)
      have hcast : (z : ℝ) = (2 : ℝ) ^ 384 * ((z / P2 : Int) : ℝ) + ((z % P2 : Int) : ℝ) := by
        rw [← hP2R]; exact_mod_cast (Int.mul_ediv_add_emod z P2).symm
      have hz_le : |(z : ℝ)| ≤ (2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 := by
        dsimp only [z]; rw [Int.cast_mul, abs_mul]; exact mul_le_mul hL hM (abs_nonneg _) (by positivity)
      have hrem_le : |((z % P2 : Int) : ℝ)| ≤ (2 : ℝ) ^ 384 := by
        rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg z hP2_pos.ne'), ← hP2R]
        exact_mod_cast (Int.emod_lt_of_pos z hP2_pos).le
      have hqP : (2 : ℝ) ^ 384 * |((z / P2 : Int) : ℝ)| ≤ ((2 : ℝ) ^ 403 + 1) * (2 : ℝ) ^ 384 := by
        have htri := abs_sub (z : ℝ) ((z % P2 : Int) : ℝ)
        rw [show (z : ℝ) - ((z % P2 : Int) : ℝ) = (2 : ℝ) ^ 384 * ((z / P2 : Int) : ℝ) by linarith only [hcast],
            abs_mul, abs_of_pos hP_pos] at htri
        exact htri.trans ((add_le_add hz_le hrem_le).trans_eq (by ring))
      have h403 : (2 : ℝ) ^ 403 + 1 ≤ (2 : ℝ) ^ 404 := by
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ 403 := one_le_pow₀ (by norm_num)
        rw [show (2 : ℝ) ^ 404 = 2 * (2 : ℝ) ^ 403 by rw [pow_succ']]
        generalize (2 : ℝ) ^ 403 = X at hge ⊢; linarith only [hge]
      exact le_of_mul_le_mul_left (hqP.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h403 hP_pos.le)) hP_pos
    have hM_le : |((MU (a + i) (a + j) : Int) : ℝ)| ≤ (2 : ℝ) ^ 404 :=
      (hmu i hi j hj).trans ((mul_le_of_le_one_left hP_pos.le (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    have hsum_R : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2| : Int) : ℝ) < (((2 : Int) ^ 511 : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
      have hsum_bd : |∑ t ∈ Finset.Ico (j + 1) m, (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2 : Int) : ℝ)| ≤ 28 * (2 : ℝ) ^ 404 := by
        calc _ ≤ ∑ _t ∈ Finset.Ico (j + 1) m, (2 : ℝ) ^ 404 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
          _ = ((m - (j + 1) : Nat) : ℝ) * (2 : ℝ) ^ 404 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ 28 * (2 : ℝ) ^ 404 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m - (j + 1) ≤ 28)) (by positivity)
      calc _ ≤ (2 : ℝ) ^ 404 + 28 * (2 : ℝ) ^ 404 := (abs_add_le _ _).trans (add_le_add hM_le hsum_bd)
        _ = 29 * (2 : ℝ) ^ 404 := by ring
        _ < (2 : ℝ) ^ 5 * (2 : ℝ) ^ 404 := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ 409 := by rw [← pow_add]
        _ < (2 : ℝ) ^ 511 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact Int.cast_lt.mp hsum_R

theorem fsr_u_abs_le_11 {D_r rem sj xr : Int}
    (hDr : (1 : ℝ) ≤ (D_r : ℝ)) (hrem_lt : (rem : ℝ) ≤ 103 * (D_r : ℝ))
    (hterm : fpTerm 384 D_r sj xr ≤ rem) :
    |(sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ)| ≤ 11 := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hDr_pos : (0 : ℝ) < (D_r : ℝ) := lt_of_lt_of_le (by norm_num) hDr
  set u : Int := sj + xr * (2 : Int) ^ 384
  set u2 : Int := (u * u) / (2 : Int) ^ 384
  have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ 384 ≤ (rem : ℝ) + 1 := by
    have hdiv := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u2 * D_r) hP2_pos
    have hcast : (u2 : ℝ) * (D_r : ℝ) = (fpTerm 384 D_r sj xr : ℝ) * (2 : ℝ) ^ 384 +
        (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) := by
      have hZ : u2 * D_r = fpTerm 384 D_r sj xr * (2 : Int) ^ 384 + (u2 * D_r) % (2 : Int) ^ 384 := by
        unfold fpTerm; rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have hR := Int.cast_lt (R := ℝ).mpr hr; simpa only [Int.cast_pow, Int.cast_ofNat] using hR
    have ht : (fpTerm 384 D_r sj xr : ℝ) ≤ (rem : ℝ) := Int.cast_le.mpr hterm
    rw [div_le_iff₀ hP_pos]; linarith only [hcast, hrR, mul_le_mul_of_nonneg_right ht hP_pos.le]
  have h2 : ((u : ℝ) / (2 : ℝ) ^ 384) ^ 2 ≤ 121 := by
    have hdiv := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u * u) hP2_pos
    have hcast : (u : ℝ) ^ 2 = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := by
      have hZ : u * u = u2 * (2 : Int) ^ 384 + (u * u) % (2 : Int) ^ 384 := by
        dsimp only [u2]; rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      rw [sq]; simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have hR := Int.cast_lt (R := ℝ).mpr hr; simpa only [Int.cast_pow, Int.cast_ofNat] using hR
    have hu2_le : (u2 : ℝ) ≤ 104 * (2 : ℝ) ^ 384 := by
      have hr' := mul_le_mul_of_nonneg_right (show (rem : ℝ) + 1 ≤ 104 * (D_r : ℝ) by linarith only [hrem_lt, hDr]) hP_pos.le
      exact le_of_mul_le_mul_right (by linarith only [(div_le_iff₀ hP_pos).mp h1, hr']) hDr_pos
    have hP_sq : (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 384) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hP_pos.le (one_le_pow₀ (by norm_num))
    have hmul : (u2 : ℝ) * (2 : ℝ) ^ 384 ≤ 104 * ((2 : ℝ) ^ 384) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu2_le hP_pos.le; rw [sq]; linarith only [this]
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ 384) ^ 2)]
    calc (u : ℝ) ^ 2 = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := hcast
      _ ≤ 104 * ((2 : ℝ) ^ 384) ^ 2 + ((2 : ℝ) ^ 384) ^ 2 := add_le_add hmul (hrR.le.trans hP_sq)
      _ = 105 * ((2 : ℝ) ^ 384) ^ 2 := by ring
      _ ≤ 121 * ((2 : ℝ) ^ 384) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have heq : (u : ℝ) / (2 : ℝ) ^ 384 = (sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ) := by
    dsimp only [u]; rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, add_div, mul_div_cancel_right₀ _ hP_pos.ne']
  rw [← heq]
  have hsq : |(u : ℝ) / (2 : ℝ) ^ 384| ^ 2 ≤ (11 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [h2]
  nlinarith only [hsq, abs_nonneg ((u : ℝ) / (2 : ℝ) ^ 384)]

private theorem fsr_tail_geom (m : Nat) :
    ∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) ≤ 503 / 997 := by
  have h1 : ∀ n, ∑ s ∈ Finset.range n, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) =
      (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ n) := by
    intro n; induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
    | succ n ih =>
      have hterm : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ n / (5 / 2 : ℝ) ^ (n + 1) =
          (503 / 2500 : ℝ) * (1503 / 2500 : ℝ) ^ n := by
        rw [pow_succ, ← div_div, mul_div_assoc, ← div_pow, show (1503 / 1000 : ℝ) / (5 / 2 : ℝ) = 1503 / 2500 by norm_num]; ring
      rw [Finset.sum_range_succ, ih, hterm, pow_succ]; ring
  rw [h1 m]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1503 / 2500) m]

private theorem fsr_11_pow_5_2_27 : (11 : ℝ) * (5 / 2 : ℝ) ^ 27 < (2 : ℝ) ^ 40 := by
  have hR : (11 : ℝ) * (5 : ℝ) ^ 27 < (2 : ℝ) ^ 67 := by exact_mod_cast (by decide : 11 * 5 ^ 27 < 2 ^ 67)
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 27)]
  exact hR.trans_eq (by rw [← pow_add])

theorem fsr_rem0_div {D : Nat → Int} {a q : Nat} {aBound : Nat → Nat}
    (hq1 : 1 ≤ q) (hD_pos : ∀ r < q, 0 < D (a + r))
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000) :
    (fpRem0 (D a) : ℝ) ≤ fpRTop 384 D a q ∧ ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 103 * (D (a + r) : ℝ) := by
  have hrem0_le_Rtop : (fpRem0 (D a) : ℝ) ≤ fpRTop 384 D a q := by
    unfold fpRTop fpPadRem
    have hnn : 0 ≤ ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) :=
      Finset.sum_nonneg fun j hj => by
        unfold fpDelta
        have hp : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
        positivity
    linarith only [hnn]
  refine ⟨hrem0_le_Rtop, fun r hr => ?_⟩
  have hDr : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
  have ha : (aBound r : ℝ) / 1000 ≤ 101 / 10 := by
    have : (aBound r : ℝ) ≤ 10100 := by exact_mod_cast (haBound_lt r hr).le
    linarith only [this]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hRtop_le r hr).trans ha) 2
  have hRtop_nn : 0 ≤ fpRTop 384 D a q := by
    have hDa : (0 : Int) ≤ D a := by
      have h0 := hD_pos 0 (by omega)
      rw [Nat.add_zero] at h0; exact h0.le
    have hrm : (0 : ℝ) ≤ (fpRem0 (D a) : ℝ) := by
      unfold fpRem0
      have := Int.ediv_nonneg (show 0 ≤ 1001 * D a by omega) (by decide : (0 : Int) ≤ 1000)
      exact_mod_cast (by omega : 0 ≤ (1001 * D a) / 1000 + 1)
    exact hrm.trans hrem0_le_Rtop
  rw [Real.sq_sqrt (div_nonneg hRtop_nn hDr.le)] at hsq
  exact (div_le_iff₀ hDr).mp ((div_le_div_of_nonneg_right hrem0_le_Rtop hDr.le).trans (hsq.trans (by norm_num)))

private theorem fsr_q128_rad64_lt {Dr rem : Int}
    (hDr_p : 0 < Dr) (hrem_p : 0 < rem) (hrem_103 : rem ≤ 103 * Dr) :
    fpQ128 rem Dr < 2 ^ 136 ∧ fpRad64 rem Dr < (2 : Int) ^ 69 := by
  have hdiv_le : (rem * (2 : Int) ^ 128) / Dr ≤ 103 * (2 : Int) ^ 128 :=
    (Int.ediv_le_iff_le_mul hDr_p).mpr (by
      have := (mul_le_mul_of_nonneg_right hrem_103 (pow_nonneg (by decide) _)).trans_eq
        (by ring : 103 * Dr * (2 : Int) ^ 128 = 103 * (2 : Int) ^ 128 * Dr)
      linarith only [this, hDr_p])
  have hq_lt : fpQ128 rem Dr < 2 ^ 136 := by
    unfold fpQ128
    have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / Dr :=
      Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_p.le
    have h1 : ((rem * (2 : Int) ^ 128) / Dr).toNat ≤ 103 * 2 ^ 128 := by
      exact_mod_cast (show (((rem * (2 : Int) ^ 128) / Dr).toNat : Int) ≤ 103 * (2 : Int) ^ 128 by
        rw [Int.toNat_of_nonneg hnn]; exact hdiv_le)
    have h2 : 103 * 2 ^ 128 + 1 < 2 ^ 136 := by decide
    omega
  have hrad_lt : fpRad64 rem Dr < (2 : Int) ^ 69 := by
    unfold fpRad64
    have hsq_lt : Nat.sqrt (fpQ128 rem Dr) < 2 ^ 68 := by
      by_contra hge
      have h1 := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      have h2 := Nat.sqrt_le (fpQ128 rem Dr)
      have h3 : 2 ^ 68 * 2 ^ 68 = 2 ^ 136 := by rw [← pow_add]
      omega
    have h2 : 2 ^ 68 < 2 ^ 69 := by decide
    exact_mod_cast (show Nat.sqrt (fpQ128 rem Dr) + 1 < 2 ^ 69 by omega)
  exact ⟨hq_lt, hrad_lt⟩

/-- Wide `FPEnumArithOk` supporting **ANY** `0 < D < 2^700` (no `2^300` lower bound needed). -/
theorem step0_fpEnumArithOk_wide {MU : Nat → Nat → Int} {D : Nat → Int}
    {a q : Nat} {aBound : Nat → Nat}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hD_ub : ∀ r < q, D (a + r) < (2 : Int) ^ 720)
    (hMU_le : ∀ i < q, ∀ j < i,
      (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384)
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q,
      Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000) :
    FPEnumArithOk MU D a q aBound := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hD_ge1 : ∀ r < q, (1 : ℝ) ≤ (D (a + r) : ℝ) := fun r hr => by
    exact_mod_cast (by have := hD_pos r hr; omega : (1 : Int) ≤ D (a + r))
  have ⟨hrem0_le_Rtop, hrem0_div⟩ := fsr_rem0_div hq1 hD_pos haBound_lt hRtop_le
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895 := by
    have hDa_p : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
    have hDa_ub : (D a : ℝ) < (2 : ℝ) ^ 720 := by
      have h0 : D a < (2 : Int) ^ 720 := by simpa only [Nat.add_zero] using hD_ub 0 (by omega)
      have h0R := Int.cast_lt (R := ℝ).mpr h0; rwa [Int.cast_pow, Int.cast_ofNat] at h0R
    have h1 := hrem0_div 0 (by omega); rw [Nat.add_zero] at h1
    have hR : (fpRem0 (D a) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      calc (fpRem0 (D a) : ℝ) ≤ 103 * (D a : ℝ) := h1
        _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 720 := mul_lt_mul'' (by norm_num) hDa_ub (by norm_num) (by exact_mod_cast hDa_p.le)
        _ = (2 : ℝ) ^ 727 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 895 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact Int.cast_lt.mp hR
  have hqrad : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 136 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 69 := fun r hr rem hp hle =>
    fsr_q128_rad64_lt (hD_pos r hr) hp
      (by exact_mod_cast (Int.cast_le (R := ℝ).mpr hle).trans (hrem0_div r hr))
  refine {
    hD_pos := hD_pos, hrem0_lt := hrem0_lt
    hRtop_pos := by
      have hDa : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      have : (0 : ℝ) < (fpRem0 (D a) : ℝ) := by
        unfold fpRem0; exact_mod_cast (by omega : 0 < (1001 * D a) / 1000 + 1)
      linarith only [this, hrem0_le_Rtop]
    haBound_ok := hRtop_le
    hq128_lt := fun r hr rem hp hle =>
      ⟨(hqrad r hr rem hp hle).1.trans (pow_lt_pow_right₀ (by decide) (by decide)),
       (hqrad r hr rem hp hle).2.trans (pow_lt_pow_right₀ (by decide) (by decide))⟩
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      have htail_le : ∀ t, r < t → t < q → fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpRem0 (D a) := fun t hrt htq => by
        have hsingle : fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpTailRho 384 MU D a (r + 1) q x :=
          Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨by omega, htq⟩)
        omega
      have hsj_sum : ∀ t m, t < q → t + 1 ≤ m → m ≤ q →
          (∀ u, t < u → u < q → |(x u : ℝ)| ≤ 11 * (5 / 2 : ℝ) ^ (q - 1 - u)) →
          |∑ u ∈ Finset.Ico (t + 1) m, ((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384| ≤
            11 * (5 / 2 : ℝ) ^ (q - 1 - t) * (503 / 997 : ℝ) := fun t m htq htm hmq hxu => by
        calc _ ≤ ∑ u ∈ Finset.Ico (t + 1) m, |((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ Finset.Ico (t + 1) q, |((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmq) fun _ _ _ => abs_nonneg _
          _ ≤ ∑ u ∈ Finset.Ico (t + 1) q, (11 * (5 / 2 : ℝ) ^ (q - 1 - u)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - t - 1)) :=
              Finset.sum_le_sum fun u hu => by
                have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu
                rw [abs_div, abs_of_pos hP_pos, Int.cast_mul, abs_mul, mul_div_assoc]
                exact mul_le_mul (hxu u htu huq) ((div_le_iff₀ hP_pos).mpr (hMU_le u huq t (by omega))) (by positivity) (by positivity)
          _ = 11 * (5 / 2 : ℝ) ^ (q - 1 - t) * ∑ s ∈ Finset.range (q - 1 - t), (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun u _ => u - t - 1) (fun u hu => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hu; omega))
                (fun u1 hu1 u2 hu2 h => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
                (fun s hs => ⟨t + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
                (fun u hu => by have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu; rw [show q - 1 - t = (q - 1 - u) + ((u - t - 1) + 1) by omega, pow_add]; field_simp)
          _ ≤ 11 * (5 / 2 : ℝ) ^ (q - 1 - t) * (503 / 997 : ℝ) := mul_le_mul_of_nonneg_left (fsr_tail_geom _) (by positivity)
      have hx_real : ∀ d, ∀ t, r < t → t < q → q - 1 - t = d → |(x t : ℝ)| ≤ 11 * (5 / 2 : ℝ) ^ d := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro t hrt htq hd
          have hsj_le : |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| ≤ 11 * (5 / 2 : ℝ) ^ d * (503 / 997 : ℝ) := by
            unfold fpSj; rw [Int.cast_sum, Finset.sum_div, ← hd]
            exact hsj_sum t q htq (by omega) le_rfl fun u htu huq => ih (q - 1 - u) (by omega) u (by omega) huq rfl
          have hu11 := fsr_u_abs_le_11 (hD_ge1 t htq) (hrem0_div t htq) (htail_le t hrt htq)
          have htri := abs_sub ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ)) ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384)
          rw [add_sub_cancel_left] at htri
          by_cases hd0 : d = 0
          · subst hd0
            have hsj0 : fpSj MU a t q x = 0 := Finset.sum_eq_zero fun u hu => by have := Finset.mem_Ico.mp hu; omega
            rw [hsj0, Int.cast_zero, zero_div, zero_add] at hu11; simpa only [pow_zero, mul_one] using hu11
          · have h25 : (1 : ℝ) ≤ (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ d :=
              (by norm_num : (1 : ℝ) = (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ 1).le.trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
            have h11 : (11 : ℝ) ≤ 11 * (5 / 2 : ℝ) ^ d * (494 / 997 : ℝ) := by nlinarith only [h25]
            linarith only [htri, hu11, hsj_le, h11]
      have hx_40 : ∀ t, r < t → t < q → |(x t : ℝ)| < (2 : ℝ) ^ 40 := fun t hrt htq =>
        ((hx_real (q - 1 - t) t hrt htq rfl).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : q - 1 - t ≤ 27)) (by norm_num))).trans_lt fsr_11_pow_5_2_27
      have hx_62 : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62 := fun t hrt htq => by
        have hlt : |(x t : ℝ)| < (((2 : Int) ^ 62 : Int) : ℝ) := by
          rw [Int.cast_pow, Int.cast_ofNat]; exact (hx_40 t hrt htq).trans (pow_lt_pow_right₀ (by norm_num) (by decide))
        have ⟨hl, hr'⟩ := abs_lt.mp hlt
        exact ⟨(Int.cast_lt (R := ℝ).mp (by rwa [Int.cast_neg])).le, Int.cast_lt (R := ℝ).mp hr'⟩
      have hsj_part_40 : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| < (2 : ℝ) ^ 40 := fun m hrm hmq => by
        have h1 := hsj_sum r m hr hrm hmq fun u hru huq => hx_real (q - 1 - u) u hru huq rfl
        have h2 : (5 / 2 : ℝ) ^ (q - 1 - r) ≤ (5 / 2 : ℝ) ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ 11 * (5 / 2 : ℝ) ^ 27 * (503 / 997 : ℝ) := h1.trans (by nlinarith only [h2])
          _ ≤ 11 * (5 / 2 : ℝ) ^ 27 := mul_le_of_le_one_right (by positivity) (by norm_num)
          _ < (2 : ℝ) ^ 40 := fsr_11_pow_5_2_27
      have hpart_895 : ∀ m, r + 1 ≤ m → m ≤ q → |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895 := fun m hrm hmq => by
        have h1 := hsj_part_40 m hrm hmq
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        exact Int.cast_lt.mp (by rw [Int.cast_abs, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_le (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)) : ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ))
      have hsj_Z : |fpSj MU a r q x| < (2 : Int) ^ 424 := by
        have h1 := hsj_part_40 q (by omega) le_rfl
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        exact Int.cast_lt.mp (by rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; unfold fpSj; rw [Int.cast_sum]; exact h1.trans_eq (by rw [← pow_add]) : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ))
      have hsj64_105 : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 105 := by
        unfold fpSj64
        have h320_p : (0 : Int) < (2 : Int) ^ 320 := pow_pos (by decide) 320
        have hpow1 : (2 : Int) ^ 424 ≤ ((2 : Int) ^ 105 - 1) * (2 : Int) ^ 320 := by
          have h104 : (2 : Int) ^ 104 ≤ (2 : Int) ^ 105 - 1 := by decide
          calc (2 : Int) ^ 424 = (2 : Int) ^ 104 * (2 : Int) ^ 320 := by rw [← pow_add]
            _ ≤ ((2 : Int) ^ 105 - 1) * (2 : Int) ^ 320 := mul_le_mul_of_nonneg_right h104 h320_p.le
        have hpow2 : (2 : Int) ^ 424 < (2 : Int) ^ 105 * (2 : Int) ^ 320 := by
          rw [← pow_add]; exact pow_lt_pow_right₀ (by decide) (by decide)
        have hab := abs_lt.mp hsj_Z
        exact abs_lt.mpr
          ⟨by have hneg : -((2 : Int) ^ 105 - 1) * (2 : Int) ^ 320 ≤ fpSj MU a r q x := by
                rw [neg_mul]; exact (neg_le_neg hpow1).trans hab.1.le
              have hge := (Int.le_ediv_iff_mul_le h320_p).mpr hneg
              omega,
           (Int.ediv_lt_iff_lt_mul h320_p).mpr (lt_trans hab.2 hpow2)⟩
      have hrem_le : rem ≤ fpRem0 (D a) := by
        have hsum_nn : (0 : Int) ≤ ∑ j ∈ Finset.Ico (r + 1) q, fpTerm 384 (D (a + j)) (fpSj MU a j q x) (x j) :=
          Finset.sum_nonneg fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)
        unfold fpTailRho at hrem_eq; linarith only [hrem_eq, hsum_nn]
      have hrad_69 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 69 := (hqrad r hr rem hrem_p hrem_le).2
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
      have hlo_ge : -(2 ^ 42 : Int) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) := by
        unfold fpLo; have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 + 1 ≤ (2 : Int) ^ 42 * (2 : Int) ^ 64 := by decide
        exact (Int.le_ediv_iff_mul_le h64_pos).mpr (by rw [neg_mul]; linarith only [hab.2, hrad_69, hpow])
      have hhi_lt : fpHi 384 (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 42 := by
        unfold fpHi; have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 < ((2 : Int) ^ 42 - 1) * (2 : Int) ^ 64 := by decide
        have h1 : (-fpSj64 384 (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 < (2 : Int) ^ 42 - 1 :=
          (Int.ediv_lt_iff_lt_mul h64_pos).mpr (by linarith only [hab.1, hrad_69, hpow])
        omega
      have h42_62 : (2 : Int) ^ 42 ≤ (2 : Int) ^ 62 := pow_le_pow_right₀ (by decide) (by decide)
      refine ⟨hx_62, hpart_895, hsj64_105.trans (pow_lt_pow_right₀ (by decide) (by decide)),
        ⟨by linarith only [hlo_ge, h42_62], by linarith only [hhi_lt, h42_62]⟩, fun xr hxl hxh => ?_⟩
      have hxr_abs : |xr| ≤ (2 : Int) ^ 42 := abs_le.mpr ⟨by omega, by omega⟩
      have hu_427 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 427 := by
        have h1 := (abs_add_le (fpSj MU a r q x) (xr * (2 : Int) ^ 384)).trans (add_le_add le_rfl (by rw [abs_mul, abs_of_pos hP2_pos]))
        have h2 := mul_le_mul_of_nonneg_right hxr_abs hP2_pos.le
        have h3 : (2 : Int) ^ 424 + (2 : Int) ^ 42 * (2 : Int) ^ 384 ≤ (2 : Int) ^ 427 := by
          rw [show (2 : Int) ^ 424 = (2 : Int) ^ 40 * (2 : Int) ^ 384 by rw [← pow_add],
              show (2 : Int) ^ 427 = (2 : Int) ^ 43 * (2 : Int) ^ 384 by rw [← pow_add], ← add_mul]
          exact mul_le_mul_of_nonneg_right (by decide : (2 : Int) ^ 40 + (2 : Int) ^ 42 ≤ (2 : Int) ^ 43) hP2_pos.le
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hsj_Z h2)) h3
      set u := fpSj MU a r q x + xr * (2 : Int) ^ 384
      have hu2_lt : (u * u) / (2 : Int) ^ 384 < (2 : Int) ^ 470 := by
        refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        have hsq : u * u < (2 : Int) ^ 427 * (2 : Int) ^ 427 := by
          have := mul_lt_mul'' hu_427 hu_427 (abs_nonneg u) (abs_nonneg u); rwa [← sq, sq_abs, sq] at this
        exact hsq.trans_le (by rw [← pow_add, ← pow_add])
      have hterm_lt : fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 895 := by
        unfold fpTerm; refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        calc (u * u) / (2 : Int) ^ 384 * D (a + r)
            < (2 : Int) ^ 470 * (2 : Int) ^ 720 := mul_lt_mul'' hu2_lt (hD_ub r hr) (Int.ediv_nonneg (mul_self_nonneg _) hP2_pos.le) (hD_pos r hr).le
          _ = (2 : Int) ^ 1190 := by rw [← pow_add]
          _ ≤ (2 : Int) ^ 895 * (2 : Int) ^ 384 := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by decide)
      exact ⟨hu_427.trans (pow_lt_pow_right₀ (by decide) (by decide)), hu2_lt.trans (pow_lt_pow_right₀ (by decide) (by decide)), hterm_lt⟩
  }

-- =====================================================================
-- Section 2: Primal & Dual Coordinate Bounds & Relative-Error Theorems
-- =====================================================================

private theorem fsr_geom (c : ℝ) (d : Nat) :
    c + ∑ s ∈ Finset.range d, (502 / 1000 : ℝ) * (c * (1502 / 1000 : ℝ) ^ s) = c * (1502 / 1000 : ℝ) ^ d := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one]
  | succ d ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private theorem fsr_geom_501 (c : ℚ) (d : Nat) :
    c + ∑ s ∈ Finset.range d, (501 / 1000 : ℚ) * (c * (1501 / 1000 : ℚ) ^ s) = c * (1501 / 1000 : ℚ) ^ d := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one]
  | succ d ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

theorem fsr_u_diff_le {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {x : Nat → Int}
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80) {r : Nat} (hr : r < q) :
    |((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ 384) -
      ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤
      (∑ t ∈ Finset.range q, |(x t : ℚ)|) * (2 * ((1 : ℚ) / (2 : ℚ) ^ 170)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  set eps8 : ℚ := G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384
  have heps_le : eps8 ≤ (1 : ℚ) / (2 : ℚ) ^ 170 := step0_eps8_wide_le hk65 hG_le
  have hdiff : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ 384) -
      ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) =
      ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ 384 -
        if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) := by
    unfold fpSj; rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t ht => by simp only [(Finset.mem_Ico.mp ht).2, ↓reduceDIte, Int.cast_mul]; ring
  rw [hdiff]
  have h1 : |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ 384 -
      if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤ (∑ t ∈ Finset.range q, |(x t : ℚ)|) * (2 * eps8) := by
    calc _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (2 * eps8) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => by
          have ⟨_, htq⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left htq, abs_mul]
          have hme := hchol.hMU_err (a + t) (a + r) (by omega) (by omega)
          have hmul := mul_le_mul (hchol.hG_le (a + r) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + r ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
          have h2e : (27 / 20 : ℚ) * (G (a + r) * (37 / 10 : ℚ) ^ (a + r) / (2 : ℚ) ^ 384) ≤ 2 * eps8 := by
            dsimp only [eps8]; rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right (mul_le_mul (by norm_num : (27 / 20 : ℚ) ≤ 2) hmul (mul_nonneg (by linarith only [hchol.hG_ge1 (a + r)]) (by positivity)) (by norm_num)) hP_pos.le
          exact mul_le_mul_of_nonneg_left (hme.trans h2e) (abs_nonneg _))
      _ ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| * (2 * eps8) := Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2) fun _ _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hP_pos.le))
      _ = _ := (Finset.sum_mul _ _ _).symm
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_le (by norm_num)) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem step0_primal_x_bound_tight {k a q M_exp : Nat} {Bmat : Nat → Nat → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hMU_le : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384)
    (hrem0_div : ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 103 * (D (a + r) : ℝ))
    (hrho : fpRho 384 MU D a q x ≤ D a)
    (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ 2 ^ M_exp) :
    let ex := if q ≤ 16 then 14 else 22
    (∀ t < q, |x t| < (2 : Int) ^ ex) ∧
    (∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ ex) ∧
    (primalPhi k a q x Bmat ≤ 2 ^ (ex + M_exp)) := by
  intro ex
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hD_ge1 : ∀ r < q, (1 : ℝ) ≤ (D (a + r) : ℝ) := fun r hr => by
    exact_mod_cast (by have := hD_pos r hr; omega : (1 : Int) ≤ D (a + r))
  have hrho_rem : fpRho 384 MU D a q x ≤ fpRem0 (D a) := by
    have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0; exact hrho.trans (fpRem0_gt h0).le
  have hu_le : ∀ r < q, |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| ≤ 11 := fun r hr => by
    have hterm : fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRem0 (D a) :=
      (Finset.single_le_sum (f := fun j => fpTerm 384 (D (a + j)) (fpSj MU a j q x) (x j))
        (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)).trans hrho_rem
    have h := fsr_u_abs_le_11 (hD_ge1 r hr) (hrem0_div r hr) hterm; rwa [add_comm] at h
  have hx_d : ∀ d < q, (|x (q - 1 - d)| : ℝ) ≤ (11 : ℝ) * (1502 / 1000 : ℝ) ^ d := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdq; set r := q - 1 - d; have hr : r < q := by omega
      have hsj_bd : |(fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384| ≤
          ∑ s ∈ Finset.range d, (502 / 1000 : ℝ) * ((11 : ℝ) * (1502 / 1000 : ℝ) ^ s) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hbij : ∑ t ∈ Finset.Ico (r + 1) q, |(x t * MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ 384| =
            ∑ s ∈ Finset.range d, |(x (q - 1 - s) * MU (a + (q - 1 - s)) (a + r) : ℝ) / (2 : ℝ) ^ 384| :=
          Finset.sum_bij (fun t _ => q - 1 - t) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
            (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
            (fun s hs => ⟨q - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
            (fun t ht => by rw [show q - 1 - (q - 1 - t) = t by have := Finset.mem_Ico.mp ht; omega])
        simp_rw [Int.cast_mul]; rw [hbij]
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' : s < d := Finset.mem_range.mp hs
        rw [abs_div, abs_of_pos hP_pos, abs_mul]
        have hm : |(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384 ≤ 502 / 1000 := by
          rw [div_le_iff₀ hP_pos]; exact_mod_cast hMU_le (q - 1 - s) (by omega) r (by omega)
        rw [show |(x (q - 1 - s) : ℝ)| * |(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384 =
            (|(MU (a + (q - 1 - s)) (a + r) : ℝ)| / (2 : ℝ) ^ 384) * |(x (q - 1 - s) : ℝ)| by ring]
        exact mul_le_mul hm (by exact_mod_cast ih s hs' (by omega)) (abs_nonneg _) (by norm_num)
      have htri := abs_sub ((x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384) ((fpSj MU a r q x : ℝ) / (2 : ℝ) ^ 384)
      rw [add_sub_cancel_right] at htri
      exact_mod_cast (by linarith only [htri, hu_le r hr, hsj_bd, fsr_geom 11 d] : |(x r : ℝ)| ≤ 11 * (1502 / 1000 : ℝ) ^ d)
  have hsum_R : ∑ t ∈ Finset.range q, |(x t : ℝ)| < (2 : ℝ) ^ ex := by
    have hbij : ∑ t ∈ Finset.range q, |(x t : ℝ)| = ∑ d ∈ Finset.range q, |(x (q - 1 - d) : ℝ)| :=
      Finset.sum_bij (fun t _ => q - 1 - t) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; omega)
        (fun d hd => ⟨q - 1 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), by have := Finset.mem_range.mp hd; omega⟩)
        (fun t ht => by rw [show q - 1 - (q - 1 - t) = t by have := Finset.mem_range.mp ht; omega])
    rw [hbij]
    have hle : ∑ d ∈ Finset.range q, |(x (q - 1 - d) : ℝ)| ≤ ∑ d ∈ Finset.range q, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d :=
      Finset.sum_le_sum fun d hd => by exact_mod_cast hx_d d (Finset.mem_range.mp hd)
    by_cases h16 : q ≤ 16
    · have hex_eq : ex = 14 := ite_eq_left h16
      rw [hex_eq]
      calc _ ≤ ∑ d ∈ Finset.range 16, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d :=
            hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h16) fun _ _ _ => by positivity)
        _ = 11 * ((1502 / 1000 : ℝ) ^ 16 - 1) / (502 / 1000 : ℝ) := by rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]; ring
        _ < (2 : ℝ) ^ 14 := by norm_num
    · have hex_eq : ex = 22 := ite_eq_right h16
      rw [hex_eq]
      calc _ ≤ ∑ d ∈ Finset.range 28, (11 : ℝ) * (1502 / 1000 : ℝ) ^ d :=
            hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq28) fun _ _ _ => by positivity)
        _ = 11 * ((1502 / 1000 : ℝ) ^ 28 - 1) / (502 / 1000 : ℝ) := by rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]; ring
        _ < (2 : ℝ) ^ 22 := by norm_num
  have hsum_nat : ∑ t ∈ Finset.range q, (x t).natAbs ≤ 2 ^ ex := by
    have hR : ((∑ t ∈ Finset.range q, (x t).natAbs : Nat) : ℝ) ≤ ((2 ^ ex : Nat) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
      refine (Finset.sum_le_sum fun t _ => ?_).trans hsum_R.le
      rw [show ((x t).natAbs : ℝ) = |(x t : ℝ)| by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl]
    exact Nat.cast_le.mp hR
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hlt : ((|x t| : Int) : ℝ) < (((2 : Int) ^ ex : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      exact (Finset.single_le_sum (f := fun u => |(x u : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr ht)).trans_lt hsum_R
    exact Int.cast_lt.mp hlt
  · exact_mod_cast (by simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hsum_R.le :
      ((∑ t ∈ Finset.range q, |(x t : ℚ)| : ℚ) : ℝ) ≤ (((2 : ℚ) ^ ex : ℚ) : ℝ))
  · unfold primalPhi
    calc ∑ t ∈ Finset.range q, (x t).natAbs * rowMax k Bmat (a + t)
        ≤ ∑ t ∈ Finset.range q, (x t).natAbs * 2 ^ M_exp := Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hrmax t (Finset.mem_range.mp ht))
      _ = (∑ t ∈ Finset.range q, (x t).natAbs) * 2 ^ M_exp := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ ex * 2 ^ M_exp := Nat.mul_le_mul_right _ hsum_nat
      _ = 2 ^ (ex + M_exp) := (Nat.pow_add 2 ex M_exp).symm

theorem step0_dual_x_natAbs_le_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {y : Fin k → ℝ} {x : Nat → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k)
    (hgs_last : ∀ l (hl : l < q),
      gsSqQ B (a + l) (by omega) ≤ (if q ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B (a + (q - 1)) (by omega))
    (hmu_blk : ∀ r (hr : r < q), ∀ l (hl : l < r),
      |gsMuQ B (a + r) (a + l) (by omega) (by omega)| ≤ 501 / 1000)
    (horth : ∀ j (hj : j < a), ∑ c : Fin k, y c * (B ⟨j, by omega⟩ c : ℝ) = 0)
    (hdot : ∀ r (hr : r < q), ∑ c : Fin k, y c * (B ⟨a + r, by omega⟩ c : ℝ) = (x (q - 1 - r) : ℝ))
    (hy_sq : ∑ c : Fin k, y c ^ 2 ≤ (1005 / 1000 : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) :
    ∀ t < q, (x t).natAbs ≤ if q ≤ 16 then 22 else 89 := by
  have hgs_last_pos : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B hdet (a + (q - 1)) (by omega)).2.1
  intro t ht
  set r := q - 1 - t
  have hrq : r < q := by omega
  have har_lt : a + r < k := by omega
  have hy_bstar_lt : ∀ j (hj : j < a), ∑ c : Fin k, y c * (bStar B j (by omega) c : ℝ) = 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hb : ∀ c : Fin k, (bStar B j (by omega) c : ℝ) =
          (B ⟨j, by omega⟩ c : ℝ) - ∑ u : Fin j, (gsMuQ B j u.val (by omega) (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) := by
        intro c; conv_lhs => rw [bStar]
        dsimp only [gsMuQ, gsSqQ]; push_cast; rfl
      calc ∑ c : Fin k, y c * (bStar B j (by omega) c : ℝ)
          = ∑ c : Fin k, y c * (B ⟨j, by omega⟩ c : ℝ) -
              ∑ u : Fin j, (gsMuQ B j u.val (by omega) (by omega) : ℝ) * ∑ c : Fin k, y c * (bStar B u.val (by omega) c : ℝ) := by
            simp_rw [hb, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [horth j hj, Finset.sum_eq_zero fun u _ => by rw [ih u.val u.isLt (by omega), mul_zero], sub_zero]
  let pvec : Fin k → ℝ := fun c => (bStar B (a + r) har_lt c : ℝ) +
    ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)
  have hdot_pvec : ∑ c : Fin k, y c * pvec c = (x t : ℝ) := by
    have hrow : ∀ c : Fin k, (B ⟨a + r, har_lt⟩ c : ℝ) = pvec c +
        ∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ) := by
      intro c
      have h1 : (bStar B (a + r) har_lt c : ℝ) = (B ⟨a + r, har_lt⟩ c : ℝ) -
          ∑ u : Fin (a + r), (gsMuQ B (a + r) u.val har_lt (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) := by
        conv_lhs => rw [bStar]
        dsimp only [gsMuQ, gsSqQ]; push_cast; rfl
      let termFn : Nat → ℝ := fun u => if hu : u < a + r then (gsMuQ B (a + r) u har_lt (by omega) : ℝ) * (bStar B u (by omega) c : ℝ) else 0
      have hsplit : ∑ u : Fin (a + r), (gsMuQ B (a + r) u.val har_lt (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) =
          (∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ)) +
          ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ) := by
        calc _ = ∑ u ∈ Finset.range (a + r), termFn u := by rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun u _ => by dsimp only [termFn]; rw [dite_eq_left u.isLt]
          _ = (∑ l ∈ Finset.range a, termFn l) + ∑ l ∈ Finset.range r, termFn (a + l) := Finset.sum_range_add termFn a r
          _ = _ := by
            congr 1
            · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun l _ => by dsimp only [termFn]; rw [dite_eq_left (by omega)]
            · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun l _ => by dsimp only [termFn]; rw [dite_eq_left (by omega)]
      dsimp only [pvec]; linarith only [h1, hsplit]
    have h0 := hdot r hrq; rw [show q - 1 - r = t by omega] at h0; rw [← h0]; simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    have hzero : ∑ c : Fin k, y c * ∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ) = 0 := by
      calc _ = ∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * ∑ c : Fin k, y c * (bStar B l.val (by omega) c : ℝ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun l _ => by rw [hy_bstar_lt l.val l.isLt, mul_zero]
    rw [hzero, add_zero]
  have hcs : (x t : ℝ) ^ 2 ≤ (∑ c : Fin k, y c ^ 2) * ∑ c : Fin k, pvec c ^ 2 := by
    rw [← hdot_pvec]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y pvec
  have horth_bs : ∀ i j (hi : i < k) (hj : j < k), i ≠ j → ∑ c : Fin k, (bStar B i hi c : ℝ) * (bStar B j hj c : ℝ) = 0 := fun i j hi hj hne => by
    have hQ : gsDot (bStar B i hi) (bStar B j hj) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := (bStar_props B hdet j hj).1 i hlt; unfold gsDot at h ⊢; rw [Finset.sum_congr rfl fun c _ => mul_comm _ _]; exact h
      · exact (bStar_props B hdet i hi).1 j hgt
    simpa only [gsDot, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using congrArg (Rat.cast (K := ℝ)) hQ
  have hnorm_bs : ∀ i (hi : i < k), ∑ c : Fin k, (bStar B i hi c : ℝ) ^ 2 = (gsSqQ B i hi : ℝ) := fun i hi => by
    have hQ : ∑ c : Fin k, bStar B i hi c ^ 2 = gsSqQ B i hi := by unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
    simpa only [Rat.cast_sum, Rat.cast_pow] using congrArg (Rat.cast (K := ℝ)) hQ
  have hpvec_sq : ∑ c : Fin k, pvec c ^ 2 = (gsSqQ B (a + r) har_lt : ℝ) +
      ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 * (gsSqQ B (a + l.val) (by omega) : ℝ) := by
    have hexp : ∀ c : Fin k, pvec c ^ 2 = (bStar B (a + r) har_lt c : ℝ) ^ 2 +
        2 * (bStar B (a + r) har_lt c : ℝ) * (∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)) +
        (∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)) ^ 2 := fun c => by dsimp only [pvec]; ring
    simp_rw [hexp, Finset.sum_add_distrib, hnorm_bs (a + r) har_lt]
    have hcross : ∑ c : Fin k, 2 * (bStar B (a + r) har_lt c : ℝ) *
        (∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)) = 0 := by
      calc _ = ∑ l : Fin r, 2 * (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) *
              ∑ c : Fin k, (bStar B (a + r) har_lt c : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun l _ => by rw [horth_bs (a + r) (a + l.val) har_lt (by omega) (by omega), mul_zero]
    have hdiag : ∑ c : Fin k, (∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)) ^ 2 =
        ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 * (gsSqQ B (a + l.val) (by omega) : ℝ) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single l]
      · calc _ = (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) *
                ∑ c : Fin k, (bStar B (a + l.val) (by omega) c : ℝ) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [hnorm_bs (a + l.val) (by omega)]
      · intro l' _ hne
        calc _ = (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (gsMuQ B (a + r) (a + l'.val) har_lt (by omega) : ℝ) *
                ∑ c : Fin k, (bStar B (a + l.val) (by omega) c : ℝ) * (bStar B (a + l'.val) (by omega) c : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [horth_bs (a + l.val) (a + l'.val) (by omega) (by omega) (fun h => hne (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [hcross, add_zero, hdiag]
  set C_rat : ℝ := if q ≤ 16 then 101 else 1000
  have hgs_lastR : ∀ l (hl : l < q), (gsSqQ B (a + l) (by omega) : ℝ) ≤ C_rat * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := fun l hl => by
    have hR := (Rat.cast_le (K := ℝ)).mpr (hgs_last l hl)
    by_cases h16 : q ≤ 16
    · simp only [C_rat, h16, ↓reduceIte] at hR ⊢; simpa only [Rat.cast_mul, Rat.cast_ofNat] using hR
    · simp only [C_rat, h16, ↓reduceIte] at hR ⊢; simpa only [Rat.cast_mul, Rat.cast_ofNat] using hR
  have hpvec_bd : ∑ c : Fin k, pvec c ^ 2 ≤ (1 + (r : ℝ) * (501 / 1000 : ℝ) ^ 2) * C_rat * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
    rw [hpvec_sq]
    have hsum : ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 * (gsSqQ B (a + l.val) (by omega) : ℝ) ≤
        (r : ℝ) * ((501 / 1000 : ℝ) ^ 2 * (C_rat * (gsSqQ B (a + (q - 1)) (by omega) : ℝ))) := by
      calc _ ≤ ∑ _l : Fin r, (501 / 1000 : ℝ) ^ 2 * (C_rat * (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) :=
            Finset.sum_le_sum fun l _ => by
              have hm : |(gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ)| ≤ 501 / 1000 := by
                simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hmu_blk r hrq l.val l.isLt)
              exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2) (hgs_lastR l.val (by omega))
                (by exact_mod_cast (bStar_props B hdet (a + l.val) (by omega)).2.1.le) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith only [hgs_lastR r hrq, hsum]
  have hx_sq : (x t : ℝ) ^ 2 ≤ (1005 / 1000 : ℝ) * (1 + (r : ℝ) * (501 / 1000 : ℝ) ^ 2) * C_rat := by
    have h1 := hcs.trans (mul_le_mul hy_sq hpvec_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg (by norm_num) hgs_last_pos.le))
    have hcancel : (1005 / 1000 : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) *
        ((1 + (r : ℝ) * (501 / 1000 : ℝ) ^ 2) * C_rat * (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) =
        (1005 / 1000 : ℝ) * (1 + (r : ℝ) * (501 / 1000 : ℝ) ^ 2) * C_rat := by field_simp [hgs_last_pos.ne']
    rwa [hcancel] at h1
  have hna_sq : ((x t).natAbs : ℝ) ^ 2 = (x t : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun z : Int => (z : ℝ)) (Int.natAbs_sq (x t))
  by_cases h16 : q ≤ 16
  · rw [ite_eq_left h16]; dsimp only [C_rat] at hx_sq; rw [ite_eq_left h16] at hx_sq
    have hr15 : (r : ℝ) ≤ 15 := by exact_mod_cast (by omega : r ≤ 15)
    have hlt : ((x t).natAbs : ℝ) ^ 2 ≤ (22 : ℝ) ^ 2 := by rw [hna_sq]; nlinarith only [hx_sq, hr15]
    exact_mod_cast (show ((x t).natAbs : ℝ) ≤ 22 by nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (x t).natAbs])
  · rw [ite_eq_right h16]; dsimp only [C_rat] at hx_sq; rw [ite_eq_right h16] at hx_sq
    have hr27 : (r : ℝ) ≤ 27 := by exact_mod_cast (by omega : r ≤ 27)
    have hlt : ((x t).natAbs : ℝ) ^ 2 ≤ (89 : ℝ) ^ 2 := by rw [hna_sq]; nlinarith only [hx_sq, hr27]
    exact_mod_cast (show ((x t).natAbs : ℝ) ≤ 89 by nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (x t).natAbs])

/-- Upper relative-error bound for **ANY** nonzero `y` with `fpProjQForm B a q y ≤ gsSq a`. -/
theorem step0_primal_rho_rel_of_Q_le {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {y : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_rat0 : ∀ r (hr : r < q), gsSqQ B a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega))
    (hgs_rat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega))
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hnz : ∃ t < q, y t ≠ 0)
    (hQ_le : (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a) :
    (fpRho 384 MU D a q y : ℝ) / (2 : ℝ) ^ 384 ≤ (1002 / 1001 : ℝ) * (fpProjQForm B a q haq y : ℝ) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  set eps8 : ℚ := G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384
  have heps_le : eps8 ≤ (1 : ℚ) / (2 : ℚ) ^ 170 := step0_eps8_wide_le hk65 hG_le
  have heps_nn : 0 ≤ eps8 := div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hP_pos.le
  have hQ_le_Q : fpProjQForm B a q haq y ≤ gsSqQ B a (by omega) := by
    exact_mod_cast (by rwa [← gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)] : (fpProjQForm B a q haq y : ℝ) ≤ (gsSqQ B a (by omega) : ℝ))
  have huex_91 : ∀ r (hr : r < q),
      |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0| ≤ 91 := fun r hr => by
    set u_ex : ℚ := (y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
    have hsingle : gsSqQ B (a + r) (by omega) * u_ex ^ 2 ≤ fpProjQForm B a q haq y := by
      unfold fpProjQForm
      have h := Finset.single_le_sum (f := fun j => if hj : j < q then gsSqQ B (a + j) (by omega) * ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun j _ => by split_ifs with hj; exact mul_nonneg (bStar_props B hchol.hdet (a + j) (by omega)).2.1.le (sq_nonneg _); exact le_rfl) (Finset.mem_range.mpr hr)
      rwa [dite_eq_left hr] at h
    have hsq : u_ex ^ 2 ≤ (91 : ℚ) ^ 2 :=
      (le_of_mul_le_mul_left (hsingle.trans (hQ_le_Q.trans ((hgs_rat0 r hr).trans_eq (mul_comm _ _)))) (bStar_props B hchol.hdet (a + r) (by omega)).2.1).trans (by norm_num)
    rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg u_ex]
  have hy_d : ∀ d < q, |(y (q - 1 - d) : ℚ)| ≤ 91 * (1501 / 1000 : ℚ) ^ d := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdq; set r := q - 1 - d; have hr : r < q := by omega
      have hsj_bd : |∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0| ≤
          ∑ s ∈ Finset.range d, (501 / 1000 : ℚ) * (91 * (1501 / 1000 : ℚ) ^ s) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hbij : ∑ t ∈ Finset.Ico (r + 1) q, |if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0| =
            ∑ s ∈ Finset.range d, |(y (q - 1 - s) : ℚ) * gsMuQ B (a + (q - 1 - s)) (a + r) (by omega) (by omega)| :=
          Finset.sum_bij (fun t _ => q - 1 - t) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
            (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
            (fun s hs => ⟨q - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
            (fun t ht => by simp only [(Finset.mem_Ico.mp ht).2, ↓reduceDIte, show q - 1 - (q - 1 - t) = t by have := Finset.mem_Ico.mp ht; omega])
        rw [hbij]
        exact Finset.sum_le_sum fun s hs => by
          have hs' : s < d := Finset.mem_range.mp hs
          rw [abs_mul, mul_comm]; exact mul_le_mul (hchol.hmu (a + (q - 1 - s)) (a + r) (by omega) (by omega)) (ih s hs' (by omega)) (abs_nonneg _) (by norm_num)
      have htri := abs_sub ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)
        (∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)
      rw [add_sub_cancel_right] at htri; linarith only [htri, huex_91 r hr, hsj_bd, fsr_geom_501 91 d]
  have hy_sum : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 25 := by
    have hbij : ∑ t ∈ Finset.range q, |(y t : ℚ)| = ∑ d ∈ Finset.range q, |(y (q - 1 - d) : ℚ)| :=
      Finset.sum_bij (fun t _ => q - 1 - t) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; omega)
        (fun d hd => ⟨q - 1 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), by have := Finset.mem_range.mp hd; omega⟩)
        (fun t ht => by rw [show q - 1 - (q - 1 - t) = t by have := Finset.mem_range.mp ht; omega])
    rw [hbij]
    calc _ ≤ ∑ d ∈ Finset.range 28, (91 : ℚ) * (1501 / 1000 : ℚ) ^ d :=
          (Finset.sum_le_sum fun d hd => hy_d d (Finset.mem_range.mp hd)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq28) fun _ _ _ => by positivity)
      _ = (91 : ℚ) * ((1501 / 1000 : ℚ) ^ 28 - 1) / (501 / 1000 : ℚ) := by rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1501 / 1000 : ℚ) ≠ 1)]; ring
      _ ≤ (2 : ℚ) ^ 25 := by norm_num
  obtain ⟨t0, ht0q, ht0nz⟩ := hnz
  let S := (Finset.range q).filter (fun t => y t ≠ 0)
  have hSne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht0q, ht0nz⟩⟩
  set rmax := S.max' hSne
  have hrm_q : rmax < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
  have hrm_nz : y rmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hgt_z : ∀ t, rmax < t → t < q → y t = 0 := fun t h1 h2 => by
    by_contra hne; exact absurd (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hne⟩)) (by omega)
  have hQ_ge_rm : gsSqQ B (a + rmax) (by omega) ≤ fpProjQForm B a q haq y := by
    have hsingle : gsSqQ B (a + rmax) (by omega) * ((y rmax : ℚ) + ∑ t ∈ Finset.Ico (rmax + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + rmax) (by omega) (by omega) else 0) ^ 2 ≤ fpProjQForm B a q haq y := by
      unfold fpProjQForm
      have h := Finset.single_le_sum (f := fun j => if hj : j < q then gsSqQ B (a + j) (by omega) * ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun j _ => by split_ifs with hj; exact mul_nonneg (bStar_props B hchol.hdet (a + j) (by omega)).2.1.le (sq_nonneg _); exact le_rfl) (Finset.mem_range.mpr hrm_q)
      rwa [dite_eq_left hrm_q] at h
    have hsum0 : ∑ t ∈ Finset.Ico (rmax + 1) q, (if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + rmax) (by omega) (by omega) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left h2, hgt_z t (by omega) h2, Int.cast_zero, zero_mul]
    rw [hsum0, add_zero] at hsingle
    have hy1 : (1 : ℚ) ≤ (y rmax : ℚ) ^ 2 := by exact_mod_cast (by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (y rmax)] : (1 : Int) ≤ y rmax ^ 2)
    exact (le_mul_of_one_le_right (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le hy1).trans hsingle
  have hterm_err : ∀ r ∈ Finset.range q,
      (fpTerm 384 (D (a + r)) (fpSj MU a r q y) (y r) : ℚ) / (2 : ℚ) ^ 384 -
        (if hr : r < q then gsSqQ B (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0) ≤
      (1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega) := fun r hr_mem => by
    have hr := Finset.mem_range.mp hr_mem; rw [dite_eq_left hr]
    set u_fp : ℚ := (y r : ℚ) + (fpSj MU a r q y : ℚ) / (2 : ℚ) ^ 384
    set u_ex : ℚ := (y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
    have htb : (fpTerm 384 (D (a + r)) (fpSj MU a r q y) (y r) : ℚ) / (2 : ℚ) ^ 384 ≤ u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) :=
      (fpTerm_div_bounds (P := 384) (sj := fpSj MU a r q y) (xr := y r) (hD_pos r hr)).2
    have hdu : |u_fp - u_ex| ≤ (1 : ℚ) / (2 : ℚ) ^ 143 :=
      (fsr_u_diff_le haq hk65 hchol hG_le hr).trans ((mul_le_mul_of_nonneg_right hy_sum (by positivity)).trans (by norm_num))
    have huf_sq : u_fp ^ 2 ≤ u_ex ^ 2 + (1 : ℚ) / (2 : ℚ) ^ 134 := by
      have hsub : |u_fp - u_ex| * |u_fp + u_ex| ≤ (1 : ℚ) / (2 : ℚ) ^ 143 * 183 := by
        refine mul_le_mul hdu ?_ (abs_nonneg _) (by positivity)
        have htri := abs_add_le (u_fp - u_ex) (2 * u_ex)
        rw [show (u_fp - u_ex) + 2 * u_ex = u_fp + u_ex by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at htri
        linarith only [htri, hdu, huex_91 r hr, (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 143 ≤ 1)]
      have hdiff_sq : u_fp ^ 2 - u_ex ^ 2 ≤ (1 : ℚ) / (2 : ℚ) ^ 134 :=
        (le_abs_self _).trans ((by rw [show u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) by ring, abs_mul] : _ = _).le.trans (hsub.trans (by norm_num)))
      linarith only [hdiff_sq]
    have hgp := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
    have hD_err : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (1 + eps8) * gsSqQ B (a + r) (by omega) := by
      have h1 := hchol.hD_err (a + r) (by omega); rw [gsSqS_zero] at h1
      have hmul := mul_le_mul (hchol.hG_le (a + r) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + r ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
      have h2 : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B (a + r) (by omega) ≤ eps8 * gsSqQ B (a + r) (by omega) :=
        (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hP_pos.le) hgp.le))).2
      linarith only [h2]
    have huex2 : u_ex ^ 2 ≤ 8281 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (huex_91 r hr) 2).trans_eq (by norm_num)
    have hprod_bd : u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) - gsSqQ B (a + r) (by omega) * u_ex ^ 2 ≤ (1 : ℚ) / (2 : ℚ) ^ 130 * gsSqQ B (a + r) (by omega) := by
      have h1 := mul_le_mul huf_sq hD_err (div_nonneg (by exact_mod_cast (hD_pos r hr).le) hP_pos.le) (by positivity)
      have hcoef : eps8 * u_ex ^ 2 + (1 + eps8) / (2 : ℚ) ^ 134 ≤ 1 / (2 : ℚ) ^ 130 := by
        nlinarith only [heps_le, heps_nn, huex2, (by norm_num : (8281 : ℚ) / (2 : ℚ) ^ 170 + (1 + 1 / (2 : ℚ) ^ 170) / (2 : ℚ) ^ 134 ≤ 1 / (2 : ℚ) ^ 130)]
      nlinarith only [h1, mul_le_mul_of_nonneg_right hcoef hgp.le]
    by_cases hle : r ≤ rmax
    · calc _ ≤ (1 : ℚ) / (2 : ℚ) ^ 130 * gsSqQ B (a + r) (by omega) := by linarith only [htb, hprod_bd]
        _ ≤ (1 : ℚ) / (2 : ℚ) ^ 130 * ((2 : ℚ) ^ 50 * gsSqQ B (a + rmax) (by omega)) := mul_le_mul_of_nonneg_left (hgs_rat_all r rmax hle hrm_q) (by positivity)
        _ = (1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega) := by rw [show (2 : ℚ) ^ 130 = (2 : ℚ) ^ 50 * (2 : ℚ) ^ 80 by rw [← pow_add]]; field_simp
    · have hfp_z : fpSj MU a r q y = 0 := Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [hgt_z t (by omega) h2, zero_mul]
      have hu_ex_z : u_ex = 0 := by
        dsimp only [u_ex]; rw [hgt_z r (by omega) hr, Int.cast_zero, zero_add]
        exact Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left h2, hgt_z t (by omega) h2, Int.cast_zero, zero_mul]
      have hterm_z : fpTerm 384 (D (a + r)) (fpSj MU a r q y) (y r) = 0 := by unfold fpTerm; rw [hfp_z, hgt_z r (by omega) hr]; simp only [zero_mul, zero_add, Int.zero_ediv]
      rw [hterm_z, hu_ex_z]; simp only [Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self]
      exact mul_nonneg (by positivity) (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le
  have hrho_eq : (fpRho 384 MU D a q y : ℚ) / (2 : ℚ) ^ 384 - fpProjQForm B a q haq y =
      ∑ r ∈ Finset.range q, ((fpTerm 384 (D (a + r)) (fpSj MU a r q y) (y r) : ℚ) / (2 : ℚ) ^ 384 -
        if hr : r < q then gsSqQ B (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0) := by
    unfold fpRho fpTailRho fpProjQForm; rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have htot_Q : (fpRho 384 MU D a q y : ℚ) / (2 : ℚ) ^ 384 ≤ (1002 / 1001 : ℚ) * fpProjQForm B a q haq y := by
    have hsum := Finset.sum_le_sum hterm_err; rw [← hrho_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hq_bd : (q : ℚ) * (1 / (2 : ℚ) ^ 80) ≤ 1 / 1001 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hq28 : (q : ℚ) ≤ 28) (by positivity)).trans (by norm_num)
    have hrm_nn := (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le
    calc (fpRho 384 MU D a q y : ℚ) / (2 : ℚ) ^ 384
        ≤ fpProjQForm B a q haq y + (q : ℚ) * (1 / (2 : ℚ) ^ 80) * gsSqQ B (a + rmax) (by omega) := by linarith only [hsum]
      _ ≤ fpProjQForm B a q haq y + (1 / 1001 : ℚ) * gsSqQ B (a + rmax) (by omega) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hq_bd hrm_nn)
      _ ≤ fpProjQForm B a q haq y + (1 / 1001 : ℚ) * fpProjQForm B a q haq y := add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ_ge_rm (by norm_num))
      _ = (1002 / 1001 : ℚ) * fpProjQForm B a q haq y := by ring
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr htot_Q

/-- Wide Uniform Dual Relative-Error Bound (`η = 1/1001`, `G k ≤ 2^80`, `gsSqQ ≤ 2^207`, `gsSqQ ≥ 2^{-105}`). -/
theorem step0_dual_rho_rel_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_hi : gsSqQ B (a + (q - 1)) (by omega) ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega))
    (hgs_rat_last : ∀ l (hl : l < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + (q - 1)) (by omega))
    (hgs_rat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega))
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hnz : ∃ t < q, x t ≠ 0) :
    let ySq := ∑ c : Fin k, dualVecOfU B a q haq (fun r => (x (q - 1 - r) : ℝ)) c ^ 2
    ((1000 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) ≤
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384) ∧
    ((fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 ≤
      (1002 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq)) := by
  intro ySq
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hPQ_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  set eps8 : ℝ := ((G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384 : ℚ) : ℝ)
  have heps_le : eps8 ≤ (1 : ℝ) / (2 : ℝ) ^ 170 := by
    simpa only [eps8, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (step0_eps8_wide_le hk65 hG_le)
  have heps_nn : 0 ≤ eps8 := Rat.cast_nonneg.mpr (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hPQ_pos.le)
  have hgs_pos : ∀ r (hr : r < q), 0 < gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]; exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hgs_lb_R : ∀ r (hr : r < q), (1 : ℝ) / (2 : ℝ) ^ 115 ≤ gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hgs_lb r hr)
  have hgs_rl : ∀ l (hl : l < q), gsSq (rowToCol B) (a + l) ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + (q - 1)) := fun l hl => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega), gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]; exact_mod_cast hgs_rat_last l hl
  have hgs_ra : ∀ l r (hl : l ≤ r) (hr : r < q), gsSq (rowToCol B) (a + l) ≤ (2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) := fun l r hl hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega), gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]; exact_mod_cast hgs_rat_all l r hl hr
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hLhat_le : ∀ i < q, ∀ j < i, (|fpDualLInv 384 MU a i j| : ℝ) / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 16 := fun i hi j hj => by
    rw [div_le_iff₀ hP_pos]
    exact (step0_dualLInv_le_503 hq28 hmu502 i hi j hj).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : i - j - 1 ≤ 26)) (by norm_num)).trans (by norm_num)) hP_pos.le)
  let u : Nat → ℝ := fun r => (x (q - 1 - r) : ℝ)
  let L : Nat → Nat → ℝ := fun i j => if h : i < q ∧ j < q then (gsMuQ B (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let L_hat : Nat → Nat → ℝ := fun i j => (fpDualLInv 384 MU a i j : ℝ) / (2 : ℝ) ^ 384
  let w : Nat → ℝ := fwdSub L u
  let w_hat : Nat → ℝ := fun i => u i + ∑ j ∈ Finset.range i, L_hat i j * u j
  have hySq_eq : ySq = ∑ r ∈ Finset.range q, w r ^ 2 / gsSq (rowToCol B) (a + r) := dualVecOfU_normSq haq hchol.hdet u
  have hS_ne : ((Finset.range q).filter (fun r => u r ≠ 0)).Nonempty := by
    obtain ⟨t, htq, htx⟩ := hnz; exact ⟨q - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by dsimp only [u]; rw [show q - 1 - (q - 1 - t) = t by omega]; exact_mod_cast htx⟩⟩
  set S_u := (Finset.range q).filter (fun r => u r ≠ 0)
  set rmin := S_u.min' hS_ne
  have hrm_q : rmin < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S_u hS_ne)).1
  have hrm_nz : x (q - 1 - rmin) ≠ 0 := by have h := (Finset.mem_filter.mp (Finset.min'_mem S_u hS_ne)).2; dsimp only [u] at h; exact_mod_cast h
  have hw_lt_zero : ∀ j < rmin, w j = 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm; have hspec := fwdSub_spec L u j
      have huj : u j = 0 := by by_contra hne; have := Finset.min'_le S_u j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩); omega
      rw [huj, Finset.sum_eq_zero fun t ht => by change L j t * w t = 0; rw [ih t (Finset.mem_range.mp ht) (by have := Finset.mem_range.mp ht; omega), mul_zero], add_zero] at hspec; exact hspec
  have hw_rm_sq : (1 : ℝ) ≤ w rmin ^ 2 := by
    have hspec := fwdSub_spec L u rmin
    rw [Finset.sum_eq_zero fun t ht => by change L rmin t * w t = 0; rw [hw_lt_zero t (Finset.mem_range.mp ht), mul_zero], add_zero] at hspec
    change w rmin = u rmin at hspec; rw [hspec]; dsimp only [u]
    exact_mod_cast (by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (x (q - 1 - rmin))] : (1 : Int) ≤ x (q - 1 - rmin) ^ 2)
  have hy_lb : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    have hsingle : w rmin ^ 2 / gsSq (rowToCol B) (a + rmin) ≤ ySq := by
      rw [hySq_eq]; exact Finset.single_le_sum (fun r hr => div_nonneg (sq_nonneg _) (hgs_pos r (Finset.mem_range.mp hr)).le) (Finset.mem_range.mpr hrm_q)
    have h3 : (1 : ℝ) ≤ gsSq (rowToCol B) (a + rmin) * ySq :=
      (div_le_iff₀ (hgs_pos rmin hrm_q)).mp ((div_le_div_of_nonneg_right hw_rm_sq (hgs_pos rmin hrm_q).le).trans hsingle) |>.trans_eq (mul_comm _ _)
    exact h3.trans ((mul_le_mul_of_nonneg_right (hgs_rl rmin hrm_q) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring))
  have hQ_pos : 0 < gsSq (rowToCol B) (a + (q - 1)) * ySq := by nlinarith only [hy_lb]
  have hmu_err : ∀ i < q, ∀ j < i, |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ 384 - L i j| ≤ 2 * eps8 := fun i hi j hj => by
    dsimp only [L]; rw [dite_eq_left ⟨hi, by omega⟩]
    have hme := hchol.hMU_err (a + i) (a + j) (by omega) (by omega)
    have hmul := mul_le_mul (hchol.hG_le (a + j) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + j ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hQ : |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega)| ≤ 2 * (G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384) :=
      hme.trans (mul_le_mul (by norm_num : (27 / 20 : ℚ) ≤ 2) (div_le_div_of_nonneg_right hmul hPQ_pos.le) (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 (a + j)]) (by positivity)) hPQ_pos.le) (by norm_num))
    simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
  set δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ 145
  have hw_err_sq : ∀ r < q, (w_hat r - w r) ^ 2 / gsSq (rowToCol B) (a + r) ≤ (1 : ℝ) / (2 : ℝ) ^ 210 * ySq := fun r hr => by
    have hid := dual_perturbation_identity L_hat L u r
    have hcoef : ∀ l < r, |L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l| ≤ δ := fun l hl => by
      have hres := fpDualLInv_residual (FP_P := 384) (DBKZ_K := q) (MU := MU) (a := a) hr hl
      set A := L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)
      set B1 := L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384
      set C1 := ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)
      have hdiff_eq : L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l = (A + B1) + C1 := by
        dsimp only [A, B1, C1]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff_eq]
      have h1 := abs_add_le (A + B1) C1
      have h2 := abs_add_le A B1
      have hm0 : |B1| ≤ 2 * eps8 := by dsimp only [B1]; rw [abs_sub_comm]; exact hmu_err r hr l hl
      have hs0 : |C1| ≤ 28 * (2 : ℝ) ^ 16 * (2 * eps8) := by
        dsimp only [C1]
        calc _ ≤ ∑ _t ∈ Finset.Ico (l + 1) r, (2 : ℝ) ^ 16 * (2 * eps8) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => by
                have ⟨_, h2t⟩ := Finset.mem_Ico.mp ht; rw [abs_mul]
                refine mul_le_mul (by dsimp only [L_hat]; rw [abs_div, abs_of_pos hP_pos]; exact hLhat_le r hr t h2t) ?_ (abs_nonneg _) (by positivity)
                rw [abs_sub_comm]; exact hmu_err t (by omega) l (by omega))
          _ = ((r - (l + 1) : Nat) : ℝ) * ((2 : ℝ) ^ 16 * (2 * eps8)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ 28 * (2 : ℝ) ^ 16 * (2 * eps8) := by
              have hc : ((r - (l + 1) : Nat) : ℝ) ≤ 28 := by exact_mod_cast (by omega : r - (l + 1) ≤ 28)
              nlinarith only [hc, heps_nn]
      have hres_le : (q : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 170 := by
        have hsp : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 214 * (2 : ℝ) ^ 170 := by rw [← pow_add]
        refine (div_le_div_of_nonneg_right (by exact_mod_cast hq28 : (q : ℝ) ≤ 28) hP_pos.le).trans ?_
        rw [hsp, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (28 : ℝ) ≤ (2 : ℝ) ^ 214 := le_trans (by norm_num : (28 : ℝ) ≤ (2 : ℝ) ^ 5) (pow_le_pow_right₀ (by norm_num) (by decide))
        have hpos : (0 : ℝ) < (2 : ℝ) ^ 170 := by positivity
        nlinarith only [this, hpos]
      have hA : |A| ≤ (q : ℝ) / (2 : ℝ) ^ 384 := hres
      have hs0' : |C1| ≤ 28 * (2 : ℝ) ^ 16 * (2 * (1 / (2 : ℝ) ^ 170)) :=
        hs0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_le (by norm_num)) (by positivity))
      have hsum_d : (1 : ℝ) / (2 : ℝ) ^ 170 + 2 * (1 / (2 : ℝ) ^ 170) + 28 * (2 : ℝ) ^ 16 * (2 * (1 / (2 : ℝ) ^ 170)) ≤ δ := by dsimp only [δ]; norm_num
      exact h1.trans ((add_le_add (h2.trans (add_le_add (hA.trans hres_le)
        (hm0.trans (mul_le_mul_of_nonneg_left heps_le (by norm_num))))) hs0').trans hsum_d)
    have habs : |w_hat r - w r| ≤ δ * ∑ l ∈ Finset.range r, |w l| := by
      dsimp only [w_hat, w, L_hat] at hid ⊢; rw [hid, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoef l (Finset.mem_range.mp hl)) (abs_nonneg _))
    have hcs_l : (∑ l ∈ Finset.range r, |w l|) ^ 2 ≤ (r : ℝ) * ∑ l ∈ Finset.range r, w l ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range r) (fun _ => (1 : ℝ)) (fun l => |w l|)
    have hsum_w : ∑ l ∈ Finset.range r, w l ^ 2 ≤ (2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) * ySq := by
      calc ∑ l ∈ Finset.range r, w l ^ 2
          = ∑ l ∈ Finset.range r, gsSq (rowToCol B) (a + l) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_congr rfl fun l hl => by field_simp [(hgs_pos l (by have := Finset.mem_range.mp hl; omega)).ne']
        _ ≤ ∑ l ∈ Finset.range r, ((2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r)) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hgs_ra l r (Finset.mem_range.mp hl).le hr) (div_nonneg (sq_nonneg _) (hgs_pos l (by have := Finset.mem_range.mp hl; omega)).le)
        _ = (2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) * ∑ l ∈ Finset.range r, w l ^ 2 / gsSq (rowToCol B) (a + l) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) * ySq := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hgs_pos r hr).le)
              rw [hySq_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le) fun j hj _ => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le
    have hsq1 : (w_hat r - w r) ^ 2 ≤ δ ^ 2 * ((28 : ℝ) * ((2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) * ySq)) := by
      have h0 : (w_hat r - w r) ^ 2 ≤ (δ * ∑ l ∈ Finset.range r, |w l|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hcs2 := hcs_l.trans (mul_le_mul (by exact_mod_cast (by omega : r ≤ 28) : (r : ℝ) ≤ 28) hsum_w (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      exact h0.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
    have hdiv := div_le_div_of_nonneg_right hsq1 (hgs_pos r hr).le
    rw [show δ ^ 2 * (28 * ((2 : ℝ) ^ 50 * gsSq (rowToCol B) (a + r) * ySq)) / gsSq (rowToCol B) (a + r) = (δ ^ 2 * 28 * (2 : ℝ) ^ 50) * ySq by field_simp [(hgs_pos r hr).ne']] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (by dsimp only [δ]; norm_num : δ ^ 2 * 28 * (2 : ℝ) ^ 50 ≤ 1 / (2 : ℝ) ^ 210) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hterm_err : ∀ r' ∈ Finset.range q,
      |(fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))| ≤
      (1 : ℝ) / (2 : ℝ) ^ 35 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := fun r' hr'_mem => by
    have hr' := Finset.mem_range.mp hr'_mem; set r := q - 1 - r'; have hr : r < q := by omega
    have hu_eq : (x r' : ℝ) + (fpSj (fpDualMU 384 q MU a) 0 r' q x : ℝ) / (2 : ℝ) ^ 384 = w_hat r := by
      dsimp only [w_hat, u, fpSj]; rw [show q - 1 - r = r' by omega, Int.cast_sum, Finset.sum_div]; congr 1
      refine Finset.sum_bij (fun t' _ => q - 1 - t') (fun t' ht' => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht'; omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
        (fun j hj => ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
        (fun t' ht' => by dsimp only [fpDualMU, L_hat]; rw [Nat.zero_add, Nat.zero_add, show q - 1 - (q - 1 - t') = t' by have := Finset.mem_Ico.mp ht'; omega, Int.cast_mul]; ring)
    have hD_err_fn : ∀ s (hs : s < q), |(D (a + s) : ℝ) / (2 : ℝ) ^ 384 - gsSq (rowToCol B) (a + s)| ≤ eps8 * gsSq (rowToCol B) (a + s) := fun s hs => by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      have h1 := hchol.hD_err (a + s) (by omega); simp only [gsSqS_zero] at h1
      have hmul := mul_le_mul (hchol.hG_le (a + s) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + s ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
      simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hPQ_pos.le) (bStar_props B hchol.hdet (a + s) (by omega)).2.1.le))
    set Dq := (D (a + (q - 1)) : ℝ) / (2 : ℝ) ^ 384; set Dr := (D (a + r) : ℝ) / (2 : ℝ) ^ 384
    set gq := gsSq (rowToCol B) (a + (q - 1)); set gr := gsSq (rowToCol B) (a + r)
    have hgq_p : 0 < gq := hgs_pos (q - 1) (by omega); have hgr_p : 0 < gr := hgs_pos r hr
    have hDr_p : 0 < Dr := div_pos (by exact_mod_cast hD_pos r hr) hP_pos
    have hDdual_pos : 0 ≤ (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 := by
      unfold fpDualD; exact div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg (hD_pos (q - 1) (by omega)).le hP2_pos.le) (hD_pos (q - 1 - r') (by omega)).le) hP_pos.le
    have hDdual_div : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr| ≤ 1 / (2 : ℝ) ^ 384 := by
      unfold fpDualD; set num := D (a + (q - 1)) * (2 : Int) ^ 384; set den := D (a + r); have hden_p := hD_pos r hr
      have hcast : (num : ℝ) = (den : ℝ) * ((num / den : Int) : ℝ) + ((num % den : Int) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod num den).symm
      have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_p.ne'
      have hnum_eq : (num : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) = Dq / Dr := by dsimp only [num, den, Dq, Dr]; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp [hP_pos.ne', hden_ne]
      have hsub : Dq / Dr - ((num / den : Int) : ℝ) / (2 : ℝ) ^ 384 = ((num % den : Int) : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) := by rw [← hnum_eq, hcast]; field_simp [hP_pos.ne', hden_ne]; ring
      rw [abs_sub_comm, hsub, abs_div, abs_of_pos (mul_pos (by exact_mod_cast hden_p) hP_pos), abs_of_nonneg (by exact_mod_cast Int.emod_nonneg num hden_p.ne')]
      exact (div_le_div_iff₀ (mul_pos (by exact_mod_cast hden_p) hP_pos) hP_pos).mpr (by have := mul_le_mul_of_nonneg_right (by exact_mod_cast (Int.emod_lt_of_pos num hden_p).le : ((num % den : Int) : ℝ) ≤ (den : ℝ)) hP_pos.le; linarith only [this])
    have hDq_Dr_err : |Dq / Dr - gq / gr| ≤ 3 * eps8 * (gq / gr) := by
      have he1 : eps8 ≤ 1 / 3 := heps_le.trans (by norm_num)
      have hDr_ab : -(eps8 * gr) ≤ Dr - gr ∧ Dr - gr ≤ eps8 * gr := abs_le.mp (hD_err_fn r hr)
      have hDq_ab : -(eps8 * gq) ≤ Dq - gq ∧ Dq - gq ≤ eps8 * gq := abs_le.mp (hD_err_fn (q - 1) (by omega))
      rw [show Dq / Dr - gq / gr = (Dq * gr - gq * Dr) / (Dr * gr) by field_simp [hDr_p.ne', hgr_p.ne'], abs_div, abs_of_pos (mul_pos hDr_p hgr_p)]
      have hnum_bd : |Dq * gr - gq * Dr| ≤ 2 * eps8 * (gq * gr) := by rw [abs_le]; constructor <;> nlinarith only [hDr_ab.1, hDr_ab.2, hDq_ab.1, hDq_ab.2, hgq_p, hgr_p, heps_nn]
      have hden_lo : (2 / 3 : ℝ) * (gr * gr) ≤ Dr * gr := by have := mul_le_mul_of_nonneg_right he1 hgr_p.le; nlinarith only [hDr_ab.1, this, hgr_p]
      rw [show 3 * eps8 * (gq / gr) = (3 * eps8 * gq) / gr by ring, div_le_div_iff₀ (mul_pos hDr_p hgr_p) hgr_p]
      exact (mul_le_mul_of_nonneg_right hnum_bd hgr_p.le).trans (by have := mul_le_mul_of_nonneg_left hden_lo (show 0 ≤ 3 * eps8 * gq by positivity); linarith only [this])
    have hD_tot : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - gq / gr| ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
      have htri := abs_add_le ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr) (Dq / Dr - gq / gr); rw [sub_add_sub_cancel] at htri
      have h1_eps : (1 : ℝ) / (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gq / gr) := by rw [mul_div_assoc', le_div_iff₀ hgr_p]; linarith only [hgs_rl r hr]
        rw [show ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) = ((2 : ℝ) ^ 13 * (gq / gr)) / (2 : ℝ) ^ 384 by ring]; exact div_le_div_of_nonneg_right h1_le hP_pos.le
      have : 0 ≤ eps8 * (gq / gr) := mul_nonneg heps_nn (div_nonneg hgq_p.le hgr_p.le)
      linarith only [htri, hDdual_div, h1_eps, hDq_Dr_err, this]
    have hD_le2 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 ≤ 2 * (gq / gr) := by
      have h13_384 : (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 / 2 := by
        rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by norm_num)]
        have h370 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        rw [show (2 : ℝ) ^ 13 * 2 = (2 : ℝ) ^ 14 from (pow_succ (2 : ℝ) 13).symm, one_mul]; exact h370
      have he : 4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 := by linarith only [heps_le, h13_384, (by norm_num : (4 : ℝ) * (1 / (2 : ℝ) ^ 170) ≤ 1 / 2)]
      nlinarith only [(abs_le.mp hD_tot).2, he, div_nonneg hgq_p.le hgr_p.le]
    have htb : |((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384) -
        w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384)| ≤ ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 := by
      have hDD_pos : 0 < fpDualD 384 q D a r' := by
        unfold fpDualD; have hD2 := hD_pos (q - 1 - r') (by omega)
        have hratio : D (a + (q - 1 - r')) ≤ D (a + (q - 1)) * (2 : Int) ^ 384 := by
          have h2 : Dr ≤ 2 * gr := by
            have he : eps8 ≤ 1 := heps_le.trans (by norm_num)
            have hr2 : Dr - gr ≤ eps8 * gr := (abs_le.mp (hD_err_fn r hr)).2
            nlinarith only [hr2, he, hgr_p]
          have h3 : (1 / 2 : ℝ) * gq ≤ Dq := by
            have he : eps8 ≤ 1 / 2 := heps_le.trans (by norm_num)
            have hq1' : -(eps8 * gq) ≤ Dq - gq := (abs_le.mp (hD_err_fn (q - 1) (by omega))).1
            nlinarith only [hq1', he, hgq_p]
          have h15 : Dr ≤ (2 : ℝ) ^ 15 * Dq := by linarith only [h2, h3, hgs_rl r hr]
          have hle := h15.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 15 ≤ 384)) (div_nonneg (by exact_mod_cast (hD_pos (q - 1) (by omega)).le) hP_pos.le))
          have hmul := mul_le_mul_of_nonneg_right hle hP_pos.le; dsimp only [Dr, Dq] at hmul; field_simp [hP_pos.ne'] at hmul; rw [mul_comm] at hmul
          exact Int.cast_le (R := ℝ).mp (by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact hmul)
        have hge1 : 1 ≤ (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r')) := (Int.le_ediv_iff_mul_le hD2).mpr (by rw [one_mul]; exact hratio)
        exact lt_of_lt_of_le (by decide : (0 : Int) < 1) hge1
      have hQ := fpTerm_div_bounds (P := 384) (sj := fpSj (fpDualMU 384 q MU a) 0 r' q x) (xr := x r') hDD_pos
      have h1R : w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 <
          (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 := by rw [← hu_eq]; exact_mod_cast hQ.1
      have h2R : (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 ≤
          w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) := by rw [← hu_eq]; exact_mod_cast hQ.2
      exact abs_le.mpr ⟨by linarith only [h1R], by linarith only [h2R, div_nonneg (add_nonneg hDdual_pos zero_le_one) hP_pos.le]⟩
    have hround_bd : ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 ≤ (1 : ℝ) / (2 : ℝ) ^ 40 * (gq * ySq) := by
      have hgq_hi : gq ≤ (2 : ℝ) ^ 213 := by dsimp only [gq]; rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]; simpa only [Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hgs_hi
      have h1_gr : (1 : ℝ) / gr ≤ (2 : ℝ) ^ 115 := (div_le_iff₀ hgr_p).mpr (by have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 115)).mp (hgs_lb_R r hr); linarith only [this])
      have hgq_gr : gq / gr ≤ (2 : ℝ) ^ 328 := by rw [show gq / gr = gq * (1 / gr) by ring, show (2 : ℝ) ^ 328 = (2 : ℝ) ^ 213 * (2 : ℝ) ^ 115 by rw [← pow_add]]; exact mul_le_mul hgq_hi h1_gr (div_nonneg zero_le_one hgr_p.le) (by positivity)
      have hnum : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 343 * (gq * ySq) := by
        have h1_328 : (1 : ℝ) ≤ (2 : ℝ) ^ 328 := one_le_pow₀ (by norm_num)
        have hD_328 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 ≤ 2 * (2 : ℝ) ^ 328 := hD_le2.trans (mul_le_mul_of_nonneg_left hgq_gr (by norm_num))
        have h1 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 330 := by
          calc (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ 2 * (2 : ℝ) ^ 328 + (2 : ℝ) ^ 328 := add_le_add hD_328 h1_328
            _ = 3 * (2 : ℝ) ^ 328 := by ring
            _ ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ 328 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ 330 := by rw [← pow_add]
        have h2 := mul_le_mul_of_nonneg_left hy_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 330); rw [mul_one] at h2
        exact h1.trans (h2.trans_eq (by rw [← mul_assoc, ← pow_add]))
      calc _ ≤ ((2 : ℝ) ^ 343 * (gq * ySq)) / (2 : ℝ) ^ 384 := div_le_div_of_nonneg_right hnum hP_pos.le
        _ = ((2 : ℝ) ^ 343 / (2 : ℝ) ^ 384) * (gq * ySq) := by ring
        _ ≤ (1 / (2 : ℝ) ^ 40) * (gq * ySq) := by
            refine mul_le_mul_of_nonneg_right ?_ hQ_pos.le
            rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 343 * (2 : ℝ) ^ 41 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 40 ≤ 41)) (by positivity)
    have hdiff_w : |w_hat r ^ 2 - w r ^ 2| / gr ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by rw [hySq_eq]; exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hr)
      set a1 := |w_hat r - w r| / Real.sqrt gr; set b1 := |w r| / Real.sqrt gr
      have hsq_a : a1 ^ 2 ≤ (1 / (2 : ℝ) ^ 210) * ySq := by dsimp only [a1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact hw_err_sq r hr
      have hsq_b : b1 ^ 2 ≤ ySq := by dsimp only [b1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact hw_r_sq
      have hab : a1 * b1 ≤ (1 / (2 : ℝ) ^ 105) * ySq := by
        have hsq : (a1 * b1) ^ 2 ≤ ((1 / (2 : ℝ) ^ 105) * ySq) ^ 2 := by
          rw [mul_pow, mul_pow, show (1 / (2 : ℝ) ^ 105) ^ 2 = (1 / (2 : ℝ) ^ 210 : ℝ) by norm_num]
          exact (mul_le_mul hsq_a hsq_b (sq_nonneg _) (by positivity)).trans_eq (by ring)
        nlinarith only [hsq, mul_nonneg (div_nonneg (abs_nonneg (w_hat r - w r)) (Real.sqrt_nonneg gr)) (div_nonneg (abs_nonneg (w r)) (Real.sqrt_nonneg gr)), (show 0 ≤ (1 / (2 : ℝ) ^ 105) * ySq by positivity)]
      have htri_sq : |w_hat r ^ 2 - w r ^ 2| / gr ≤ 2 * (a1 * b1) + a1 ^ 2 := by
        have h0 : |w_hat r ^ 2 - w r ^ 2| ≤ |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) := by
          rw [show w_hat r ^ 2 - w r ^ 2 = (w_hat r - w r) * (w_hat r + w r) by ring, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := abs_add_le (w_hat r - w r) (2 * w r); rw [show (w_hat r - w r) + 2 * w r = w_hat r + w r by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith only [h1]
        have heq : |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) / gr = 2 * (a1 * b1) + a1 ^ 2 := by dsimp only [a1, b1]; field_simp [(Real.sqrt_pos.mpr hgr_p).ne']; rw [Real.sq_sqrt hgr_p.le]
        linarith only [div_le_div_of_nonneg_right h0 hgr_p.le, heq]
      have hySq_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [htri_sq, hab, hsq_a, (by norm_num : 2 * (1 / (2 : ℝ) ^ 105) + (1 / (2 : ℝ) ^ 210) ≤ 1 / (2 : ℝ) ^ 103), hySq_nn]
    have hw_hat_sq : w_hat r ^ 2 / gr ≤ 2 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by rw [hySq_eq]; exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hr)
      have h1 : (w_hat r ^ 2 - w r ^ 2) / gr ≤ (1 / (2 : ℝ) ^ 103) * ySq := (le_abs_self _).trans (by rw [abs_div, abs_of_pos hgr_p]; exact hdiff_w)
      have hySq_nn : 0 ≤ ySq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 103 ≤ 1) hySq_nn
      rw [sub_div] at h1; linarith only [h1, h3, hw_r_sq]
    have h2_abs : |w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr)| ≤ (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) * (gq * ySq) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ w_hat r ^ 2 * ((4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr)) := mul_le_mul_of_nonneg_left hD_tot (sq_nonneg _)
        _ = (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (w_hat r ^ 2 / gr)) := by ring
        _ ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (2 * ySq)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_hat_sq hgq_p.le) (by positivity)
        _ = _ := by ring
    have h3_abs : |w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr)| ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * (gq * ySq) := by
      rw [show w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr) = gq * ((w_hat r ^ 2 - w r ^ 2) / gr) by ring, abs_mul, abs_of_pos hgq_p, abs_div, abs_of_pos hgr_p]
      exact (mul_le_mul_of_nonneg_left hdiff_w hgq_p.le).trans_eq (by ring)
    have htri1 := abs_add_le ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 - w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384))
      (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - gq * (w r ^ 2 / gr))
    have htri2 := abs_add_le (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr)) (w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr))
    rw [sub_add_sub_cancel] at htri1 htri2
    have h14_384 : 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) ≤ 1 / (2 : ℝ) ^ 170 := by
      rw [show 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) = (2 : ℝ) ^ 14 / (2 : ℝ) ^ 384 by rw [pow_succ]; ring,
          show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 170 ≤ 370)) (by positivity)
    have hcoef : (1 : ℝ) / (2 : ℝ) ^ 40 + (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 35 := by
      linarith only [heps_le, h14_384, (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 40 + 8 * (1 / (2 : ℝ) ^ 170) + 1 / (2 : ℝ) ^ 170 + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 35)]
    linarith only [htri1, htri2, htb, hround_bd, h2_abs, h3_abs, mul_le_mul_of_nonneg_right hcoef hQ_pos.le]
  have hrho_eq : (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 - gsSq (rowToCol B) (a + (q - 1)) * ySq =
      ∑ r' ∈ Finset.range q, ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))) := by
    unfold fpRho fpTailRho; rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div]; simp_rw [Nat.zero_add]
    have hsum_y : gsSq (rowToCol B) (a + (q - 1)) * ySq = ∑ r' ∈ Finset.range q, gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r'))) := by
      rw [hySq_eq, Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => q - 1 - r) (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun r1 hr1 r2 hr2 h => by have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2; omega)
        (fun r' hr' => ⟨q - 1 - r', Finset.mem_range.mpr (by have := Finset.mem_range.mp hr'; omega), by have := Finset.mem_range.mp hr'; omega⟩)
        (fun r hr => by rw [show q - 1 - (q - 1 - r) = r by have := Finset.mem_range.mp hr; omega])
    rw [hsum_y, ← Finset.sum_sub_distrib]
  have htot : |(fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 - gsSq (rowToCol B) (a + (q - 1)) * ySq| ≤
      (1 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    rw [hrho_eq]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_err)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
    have hq_bd : (q : ℝ) * (1 / (2 : ℝ) ^ 35) ≤ 1 / 1001 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hq28 : (q : ℝ) ≤ 28) (by positivity)).trans (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right hq_bd hQ_pos.le)
  have hab := abs_le.mp htot
  exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩

end Submission.Tower
