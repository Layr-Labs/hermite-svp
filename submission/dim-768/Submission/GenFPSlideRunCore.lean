import Submission.GenFPDirectStep
import Submission.FPSlideDualCut144
import Submission.FenchelADR
import Submission.FPSlideDualCut160

/-!
# Verified 5-Level Self-Dual `SlideDual` Coroutine (`GenFPSlideRun`, `PC 3100..3322, 3532, 3729..3753`)

Formally verifies the complete RV64IM fixed-point 5-level `SlideDual`/`DualSlide` recursive engine
(`21 → 42 → 68 → 98 → 124 → 144`) parameterized over `FenchelCerts144` (smooth `Fenchel-ADR`
certificates):

1. **Pure-math Trim, Monotonicity, P3 Dual-HKZ, and Parent-Window Fuel Helpers**:
   - `p3_dualHKZ_prof_22/27/31` (`[0] + Dual-HKZ[1..q-1]` using `lnGbCENat144`),
   - `primalCleanFP_extend_of_trim_R`, `dualCleanFP_extend_of_trim_R`, `primalBlockCE_of_trim_to_cut`,
   - `chernoffProvider144_of_profile144Base` (covers all 5 levels `β₁ ∈ {21, 42, 68, 98, 124}`),
   - `dWin`, `fuelOfD`, `pWin_bD_local_bound`, `pWin_bD3_local_bound` (exact parent-window bounds).
2. **Parent-Window Clean/Dirty `(cyClean, deltaB)` Architecture + `L5 P0` Cross-Pass Amortization**:
   - `L1..L4` (`1 ≤ sp < 5, rep = 1`) use `lbl_rep_chk` (`3316 → 3729..3736`) so each parent pass
     incurs at most ONE `deltaB` surcharge across all child calls, and clean calls use exact
     parent-window fuels `fuelOfD d1` / `fuelOfD d3`.
   - `L5` (`sp = 0, rep = 0`) amortizes `P0` (`L4`, `124`) across all `fuel3Top + 1` passes using
     the shared `F[0]` edge fuel `fuel1Edge = 1110`, landing strictly inside `W < 2^256`!
3. **Unified Entry Point (`run_fp_slide_run`)**:
   - Dispatches `2 ≤ stop - base ≤ 144` across all 6 regimes (`L0..L5`), yielding `PrimalBlockCE`
     for `mode = 0` plus `SameRowLat`, `gsSqQ ≤ p.M_sq_0`, and `rowSqQ ≤ p.S1 ^ 2`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut144 HermiteSVP.Gen.FenchelADR

-- =====================================================================
-- 1. Pure-Math Helpers: P3 Dual-HKZ, Trim Extension, CE Bridge, `FenchelCerts144`
-- =====================================================================

private def p3NegL : Nat → Nat
  | 0 => 0
  | 1 => 6059441 | 2 => 12588563 | 3 => 17257747 | 4 => 21371715 | 5 => 25086529
  | 6 => 28489259 | 7 => 31642517 | 8 => 34586940 | 9 => 37354823 | 10 => 39970512
  | 11 => 42446123 | 12 => 44808823 | 13 => 47066838 | 14 => 49231244 | 15 => 51310519
  | 16 => 53312421 | 17 => 55243927 | 18 => 57110661 | 19 => 58902890 | 20 => 60651308
  | 21 => 62348261 | 22 => 63997862 | 23 => 65602159 | 24 => 67165078 | 25 => 68688337
  | 26 => 70174515 | 27 => 71625891 | 28 => 73044287 | 29 => 74406282 | 30 => 75763245
  | 31 => 77086968
  | _ => 77086968

private def p3NegLSum : Nat → Nat
  | 0 => 0
  | n + 1 => p3NegLSum n + p3NegL n

private def p3NegLStepOk (j : Nat) : Bool :=
  if 2 ≤ j ∧ j ≤ 31 then
    decide (p3NegLSum j + j * (lnGbCENat144 j + 809523) ≤ (j - 1) * p3NegL j) &&
    decide (p3NegL j ≤ 96468992)
  else
    decide (p3NegL j ≤ 96468992)

private theorem p3NegL_check_all : (List.range 32).all p3NegLStepOk = true := by decide +kernel

private theorem p3NegLSum_eq_finset : ∀ n, p3NegLSum n = ∑ u ∈ Finset.Ico 1 n, p3NegL u
  | 0 => by simp [p3NegLSum]
  | 1 => by simp [p3NegLSum, p3NegL]
  | n + 2 => by
      rw [p3NegLSum, p3NegLSum_eq_finset (n + 1), Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]

/-- Per-level P3 node capacities (`[0] + Dual-HKZ[1..q-1]` with `LLL=6059441, SLK=809523`). -/
def nodeCapP3_22 : Nat := 3 * 10 ^ 15
def nodeCapP3_27 : Nat := 2 * 10 ^ 19
def nodeCapP3_31 : Nat := 7 * 10 ^ 21

private theorem log_287_div_200_le_sr : Real.log ((287 : ℝ) / 200) ≤ (6059441 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (287 : ℚ) / 200 ≤ HermiteSVP.Bkz.expLowerRat 7 ((6059441 : ℚ) / 16777216) := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp
    (by norm_num : (0 : ℚ) ≤ (6059441 : ℚ) / 16777216) 7
  have h1R : (((287 : ℚ) / 200 : ℚ) : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 7 ((6059441 : ℚ) / 16777216) : ℝ) :=
    Rat.cast_le.mpr h1
  simpa [Rat.cast_div, Rat.cast_ofNat] using h1R.trans h2

private theorem p3_dualHKZ_prof_gen {q qMax sumBound qSqBound nodeCap : Nat} {gsRatio : Nat → ℝ}
    (hq2 : 2 ≤ q) (hqMax : q ≤ qMax) (hqMax31 : qMax ≤ 31)
    (hsumN : (qMax - 1) * 33554432 + 10 * (∑ j ∈ Finset.Ico 1 qMax, (p3NegL j - 20971520)) ≤ 10 * sumBound * 33554432)
    (hqSqN : qMax * (qMax + 1) ≤ 2 * qSqBound)
    (hnat : qSqBound * 272 ^ (15 + sumBound) ≤ nodeCap * 100 ^ (15 + sumBound))
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) := by
  have hd_lo : ∀ j < q, -((p3NegL j : ℝ) / 16777216) ≤ Real.log (gsRatio j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; simp [p3NegL, hg0]
      · by_cases hj1 : j = 1
        · subst hj1
          have h1 := hge 1 hj; rw [pow_one] at h1
          have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 200 / 287) h1
          have hneg : Real.log ((200 : ℝ) / 287) = -Real.log ((287 : ℝ) / 200) := by
            rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
          rw [hneg] at hlog
          have h50 := log_287_div_200_le_sr
          simp only [p3NegL]; push_cast; linarith
        · have hj2 : 2 ≤ j := by omega
          have hchk := List.all_eq_true.mp p3NegL_check_all j (List.mem_range.mpr (by omega))
          unfold p3NegLStepOk at hchk
          simp only [hj2, show j ≤ 31 by omega, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hstepN : p3NegLSum j + j * (lnGbCENat144 j + 809523) ≤ (j - 1) * p3NegL j := hchk.1
          have hsum_lo : -((p3NegLSum j : ℝ) / 16777216) ≤ ∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u) := by
            rw [p3NegLSum_eq_finset j, Nat.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun u hu => ih u (Finset.mem_Ico.mp hu).2 (by have := (Finset.mem_Ico.mp hu).2; omega)
          have hdu := hdual j hj2 hj
          have hstepR : (p3NegLSum j : ℝ) + ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) ≤
              ((j - 1 : Nat) : ℝ) * (p3NegL j : ℝ) := by exact_mod_cast hstepN
          have hjm1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
          have hmul : -(((j - 1 : Nat) : ℝ) * ((p3NegL j : ℝ) / 16777216)) ≤
              ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) := by linarith
          nlinarith
  have hd_ge5 : ∀ j < q, -(23 / 4 : ℝ) ≤ Real.log (gsRatio j) := fun j hj => by
    have hchk := List.all_eq_true.mp p3NegL_check_all j (List.mem_range.mpr (by omega))
    unfold p3NegLStepOk at hchk
    have hleN : p3NegL j ≤ 96468992 := by
      split_ifs at hchk
      · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hchk).2
      · exact of_decide_eq_true hchk
    have hleR : (p3NegL j : ℝ) ≤ 96468992 := by exact_mod_cast hleN
    linarith [hd_lo j hj]
  have hgs122 : ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
    unfold gsLoBound
    have hneg : -Real.log (gsRatio j) ≤ (160870912 : ℝ) / 16777216 := by linarith [hd_ge5 j hj]
    have hexp := exp_le_122sq_fast (-Real.log (gsRatio j)) hneg
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
    have hp := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hm := mul_le_mul_of_nonneg_left hexp hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
  have hexp1_lt272 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_pi15 : Real.log (Real.pi / 15) ≤ -(5 / 4 : ℝ) := by
    have hexp025 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1
      linarith
    have hexp125 : Real.exp (5 / 4 : ℝ) ≤ (4 / 3 : ℝ) ^ 5 := by
      calc Real.exp (5 / 4 : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ 5 := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (4 / 3 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le hexp025 5
    have h1 : Real.pi / 15 ≤ Real.exp (-(5 / 4 : ℝ)) := by
      rw [Real.exp_neg]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hmul : (Real.pi / 15) * Real.exp (5 / 4 : ℝ) ≤ 1 := by
        calc (Real.pi / 15) * Real.exp (5 / 4 : ℝ)
            ≤ (3.15 / 15) * (4 / 3 : ℝ) ^ 5 :=
              mul_le_mul (by linarith) hexp125 (Real.exp_pos _).le (by norm_num)
          _ ≤ 1 := by norm_num
      rw [inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]; exact hmul
    have h2 := Real.log_le_log (div_pos Real.pi_pos (by norm_num)) h1
    rwa [Real.log_exp] at h2
  have htier0_le : (tierLnC24 0 : ℝ) / 16777216 ≤ 1 / 10 := by
    have : tierLnC24 0 ≤ 1677721 := by decide
    have hR : (tierLnC24 0 : ℝ) ≤ 1677721 := by exact_mod_cast this
    linarith
  let fZ : Nat → ℝ := fun j =>
    if j = 0 then 3
    else Real.exp ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432)
  let fP : Nat → ℝ := fun j => fZ j / 2
  have hfZ_ge1 : ∀ j, 1 ≤ fZ j := fun j => by
    dsimp [fZ]; split_ifs
    · norm_num
    · exact Real.one_le_exp (by positivity)
  have hth_le : ∀ j < q, j ≠ 0 → theta3 (15 * gsRatio j) ≤ fZ j := fun j hj hj0 => by
    have ht_pos : 0 < 15 * gsRatio j := mul_pos (by norm_num) (hpos j hj)
    have htier := theta3_le_exp_tier ht_pos 0 trivial
    have hlog_eq : Real.log (Real.pi / (15 * gsRatio j)) = Real.log (Real.pi / 15) - Real.log (gsRatio j) := by
      rw [show Real.pi / (15 * gsRatio j) = (Real.pi / 15) / gsRatio j by ring,
        Real.log_div (div_pos Real.pi_pos (by norm_num)).ne' (hpos j hj).ne']
    have hmax_le : max 0 (Real.log (Real.pi / (15 * gsRatio j))) / 2 ≤
        ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432 := by
      rw [hlog_eq]
      have hdiff : Real.log (Real.pi / 15) - Real.log (gsRatio j) ≤
          ((p3NegL j - 20971520 : Nat) : ℝ) / 16777216 := by
        have hlo := hd_lo j hj
        by_cases hbig : 20971520 ≤ p3NegL j
        · have hsub : ((p3NegL j - 20971520 : Nat) : ℝ) = (p3NegL j : ℝ) - 20971520 := Nat.cast_sub hbig
          rw [hsub]; linarith
        · have hlt : (p3NegL j : ℝ) ≤ 20971520 := by exact_mod_cast (by omega : p3NegL j ≤ 20971520)
          have hnn : (0 : ℝ) ≤ ((p3NegL j - 20971520 : Nat) : ℝ) / 16777216 := by positivity
          linarith
      have hm : max 0 (Real.log (Real.pi / 15) - Real.log (gsRatio j)) ≤
          ((p3NegL j - 20971520 : Nat) : ℝ) / 16777216 := max_le (by positivity) hdiff
      linarith
    have hcomb : (tierLnC24 0 : ℝ) / 16777216 + max 0 (Real.log (Real.pi / (15 * gsRatio j))) / 2 ≤
        (1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432 := by linarith
    dsimp [fZ]; rw [ite_eq_right hj0]
    calc theta3 (15 * gsRatio j)
        ≤ Real.exp ((tierLnC24 0 : ℝ) / 16777216) * Real.exp (max 0 (Real.log (Real.pi / (15 * gsRatio j))) / 2) := htier
      _ = Real.exp ((tierLnC24 0 : ℝ) / 16777216 + max 0 (Real.log (Real.pi / (15 * gsRatio j))) / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432) := Real.exp_le_exp.mpr hcomb
  have hth0_le3 : theta3 (15 * gsRatio 0) ≤ 3 := by
    rw [hg0, mul_one]
    have hmono : theta3 15 ≤ theta3 1 := theta3_antitone (by norm_num) (by norm_num)
    have hdir := theta3_le_direct (by norm_num : (0 : ℝ) < 1)
    have he1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    have he3 : Real.exp (-3 * (1 : ℝ)) ≤ (1 : ℝ) / 2 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans he1
    set e1 : ℝ := Real.exp (-1 : ℝ)
    set e3 : ℝ := Real.exp (-3 * (1 : ℝ))
    have hden : 0 < 1 - e3 := by linarith only [he3]
    have hdiv : 2 * e1 / (1 - e3) ≤ 2 :=
      (div_le_iff₀ hden).mpr (by linarith only [he1, he3])
    linarith only [hmono, hdir, hdiv]
  have hnodeUB : Real.exp (15 : ℝ) * chernoffSR fZ fP (q - 1) ≤ (nodeCap : ℝ) := by
    have h1 := chernoffSR_le_sq_prod fZ fP hfZ_ge1 (fun _ => le_rfl) (q - 1)
    have hprod_eq : ∏ j ∈ Finset.Ico 1 (q - 1 + 1), fZ j =
        Real.exp (∑ j ∈ Finset.Ico 1 q, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432)) := by
      rw [show q - 1 + 1 = q by omega, Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      dsimp [fZ]; rw [ite_eq_right (by omega : j ≠ 0)]
    have hsum_le : ∑ j ∈ Finset.Ico 1 q, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432) ≤ (sumBound : ℝ) := by
      have hsub : Finset.Ico 1 q ⊆ Finset.Ico 1 qMax := Finset.Ico_subset_Ico_right hqMax
      have hsumR : (((qMax - 1 : Nat) : ℝ) * 33554432) + 10 * ((∑ j ∈ Finset.Ico 1 qMax, (p3NegL j - 20971520) : Nat) : ℝ) ≤
          10 * (sumBound : ℝ) * 33554432 := by exact_mod_cast hsumN
      calc ∑ j ∈ Finset.Ico 1 q, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432)
          ≤ ∑ j ∈ Finset.Ico 1 qMax, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ((qMax - 1 : Nat) : ℝ) / 10 + ((∑ j ∈ Finset.Ico 1 qMax, (p3NegL j - 20971520) : Nat) : ℝ) / 33554432 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_div, Nat.cast_sum]
            ring
        _ ≤ (sumBound : ℝ) := by linarith
    have hq_sq : (((q - 1 + 1) * (q - 1 + 2) : Nat) : ℝ) / 2 ≤ (qSqBound : ℝ) := by
      have : (q - 1 + 1) * (q - 1 + 2) ≤ qMax * (qMax + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (q - 1 + 1) * (q - 1 + 2) ≤ 2 * qSqBound := this.trans hqSqN
      have hR : (((q - 1 + 1) * (q - 1 + 2) : Nat) : ℝ) ≤ 2 * (qSqBound : ℝ) := by exact_mod_cast h2
      linarith
    have hexp_eb : Real.exp ((15 + sumBound : Nat) : ℝ) ≤ (272 / 100 : ℝ) ^ (15 + sumBound) := by
      calc Real.exp ((15 + sumBound : Nat) : ℝ) = (Real.exp 1) ^ (15 + sumBound) := by
            rw [← Real.exp_nat_mul]; simp
        _ ≤ (272 / 100 : ℝ) ^ (15 + sumBound) := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt272.le _
    have hfin : (qSqBound : ℝ) * (272 / 100 : ℝ) ^ (15 + sumBound) ≤ (nodeCap : ℝ) := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (100 : ℝ) ^ (15 + sumBound))]
      exact_mod_cast hnat
    calc Real.exp (15 : ℝ) * chernoffSR fZ fP (q - 1)
        ≤ Real.exp (15 : ℝ) * ((((q - 1 + 1) * (q - 1 + 2) : Nat) : ℝ) / 2 *
            Real.exp (∑ j ∈ Finset.Ico 1 q, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432))) := by
          rw [← hprod_eq]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = ((((q - 1 + 1) * (q - 1 + 2) : Nat) : ℝ) / 2) *
            Real.exp (15 + ∑ j ∈ Finset.Ico 1 q, ((1 : ℝ) / 10 + ((p3NegL j - 20971520 : Nat) : ℝ) / 33554432)) := by
          rw [Real.exp_add]; ring
      _ ≤ (qSqBound : ℝ) * Real.exp ((15 + sumBound : Nat) : ℝ) :=
          mul_le_mul hq_sq (Real.exp_le_exp.mpr (by push_cast; linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ (qSqBound : ℝ) * (272 / 100 : ℝ) ^ (15 + sumBound) := mul_le_mul_of_nonneg_left hexp_eb (by positivity)
      _ ≤ (nodeCap : ℝ) := hfin
  refine ⟨⟨{
    c := 15
    hc_pos := by norm_num
    fZ := fZ
    fP := fP
    hfZ_nn := fun u => (zero_le_one.trans (hfZ_ge1 u))
    hfP_nn := fun u => div_nonneg (zero_le_one.trans (hfZ_ge1 u)) (by norm_num)
    hfZ := fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; dsimp [fZ]; simp [hth0_le3]
      · exact hth_le r hr hr0
    hfP := fun r hr => by
      have h0 : (theta3 (15 * gsRatio r) - 1) / 2 ≤ theta3 (15 * gsRatio r) / 2 := by linarith
      refine h0.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
      by_cases hr0 : r = 0
      · subst hr0; dsimp [fZ]; simp [hth0_le3]
      · exact hth_le r hr hr0
    nodeUB := nodeCap
    hnodeUB := hnodeUB
  }, le_rfl, by norm_num, by dsimp [fZ]; norm_num⟩, hgs122⟩

theorem p3_dualHKZ_prof_22 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq22 : q ≤ 22)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_22 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 22) (sumBound := 15) (qSqBound := 253) (nodeCap := nodeCapP3_22)
    hq2 hq22 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

theorem p3_dualHKZ_prof_27 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq27 : q ≤ 27)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_27 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 27) (sumBound := 23) (qSqBound := 378) (nodeCap := nodeCapP3_27)
    hq2 hq27 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

theorem p3_dualHKZ_prof_31 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq31 : q ≤ 31)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_31 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 31) (sumBound := 29) (qSqBound := 496) (nodeCap := nodeCapP3_31)
    hq2 hq31 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

private theorem fwdSub_shift_zero_sr {k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (ha' : a ≤ a') (hst' : a' < stop) (hstop : stop ≤ k)
    {u u' : Nat → ℝ} (h0 : ∀ r < a' - a, u r = 0)
    (hsh : ∀ r < stop - a', u (a' - a + r) = u' r) :
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let L' : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a' ∧ j < stop - a' then (gsMuQ R (a' + i) (a' + j) (by omega) (by omega) : ℝ) else 0
    (∀ r < a' - a, fwdSub L u r = 0) ∧
    (∀ r < stop - a', fwdSub L u (a' - a + r) = fwdSub L' u' r) := by
  intro L L'
  have hpre0 : ∀ r < a' - a, fwdSub L u r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [fwdSub, h0 r hr, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => by
        have hj := Finset.mem_range.mp j.2
        rw [ih j.1 hj (by omega), mul_zero]
  refine ⟨hpre0, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rw [fwdSub, fwdSub, hsh r hr]
    rw [Finset.sum_attach (Finset.range (a' - a + r)) (fun j => L (a' - a + r) j * fwdSub L u j),
        Finset.sum_attach (Finset.range r) (fun j => L' r j * fwdSub L' u' j)]
    congr 1
    rw [Finset.sum_range_add]
    have hz0 : ∑ j ∈ Finset.range (a' - a), L (a' - a + r) j * fwdSub L u j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hpre0 j (Finset.mem_range.mp hj), mul_zero]
    rw [hz0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_range.mp hj
    rw [ih j hjr (by omega)]
    have hL_eq : L (a' - a + r) (a' - a + j) = L' r j := by
      dsimp only [L, L']
      rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨by omega, by omega⟩]
      congr 1
      have h1 : a + (a' - a + r) = a' + r := by omega
      have h2 : a + (a' - a + j) = a' + j := by omega
      unfold gsMuQ; congr 1
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        have hr1 : (R ⟨a + (a' - a + r), by omega⟩ c : ℚ) = (R ⟨a' + r, by omega⟩ c : ℚ) := by
          congr 2; exact Fin.ext h1
        dsimp only; rw [hr1, hb]
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        rw [hb]
    rw [hL_eq]

/-- Extend `PrimalCleanFP num 10000 R a stop'` (`num ≤ 9989`) across trimmed tail `[stop', stop)`. -/
theorem primalCleanFP_extend_of_trim_R {num k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hnum : num ≤ 9989) (hdet : (Matrix.of R).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP num 10000 R a stop')
    (htrim : ∀ j, stop' ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R a ≤ gsSqR R j) :
    PrimalCleanFP num 10000 R a stop := by
  intro ha _ z hnz
  by_cases htail : ∃ t, stop' - a ≤ t ∧ t < stop - a ∧ z t ≠ 0
  · let S := (Finset.range (stop - a)).filter (fun t => stop' - a ≤ t ∧ z t ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨t, h1, h2, h3⟩ := htail
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h1, h3⟩⟩
    let m := S.max' hSne
    have hm_mem := S.max'_mem hSne
    have hm_lt : m < stop - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_ge : stop' - a ≤ m := (Finset.mem_filter.mp hm_mem).2.1
    have hm_nz : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2.2
    have hgt_zero : ∀ t, m < t → t < stop - a → z t = 0 := fun t h1 h2 => by
      by_contra hnz_t
      have := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, by omega, hnz_t⟩); omega
    have hQ : gsSqQ R (a + m) (by omega) ≤ fpProjQForm R a (stop - a) (by omega) z := by
      unfold fpProjQForm
      have h1 := Finset.single_le_sum
        (f := fun r => if hr : r < stop - a then gsSqQ R (a + r) (by omega) *
            ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun r _ => by split_ifs; exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
        (Finset.mem_range.mpr hm_lt)
      simp only [hm_lt, dite_true] at h1
      have hsum0 : (∑ t ∈ Finset.Ico (m + 1) (stop - a),
          if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + m) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, hgt_zero t (by omega) ht2]
      rw [hsum0, add_zero] at h1
      have hzm1 : (1 : ℚ) ≤ (z m : ℚ) ^ 2 := by
        have hI : (1 : ℤ) ≤ z m * z m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hQ1 : (1 : ℚ) ≤ (z m : ℚ) * (z m : ℚ) := by exact_mod_cast hI
        linarith [sq (z m : ℚ)]
      nlinarith [(bStar_props R hdet (a + m) (by omega)).2.1.le]
    have htr := htrim (a + m) (by omega) (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)] at htr
    have hQR : (gsSqQ R (a + m) (by omega) : ℝ) ≤ (fpProjQForm R a (stop - a) (by omega) z : ℝ) := by exact_mod_cast hQ
    have hga_pos : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdet a (by omega)).2.1
    have hnumR : (num : ℝ) ≤ 9989 := by exact_mod_cast hnum
    have hR : (num : ℝ) * (gsSqQ R a (by omega) : ℝ) ≤ (10000 : ℝ) * (fpProjQForm R a (stop - a) (by omega) z : ℝ) := by nlinarith
    exact_mod_cast hR
  · push Not at htail
    have hnz' : ∃ t < stop' - a, z t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < stop' - a
      · exact ⟨t, hlt, htnz⟩
      · exact absurd (htail t (by omega) ht) htnz
    have hcl' := hcl ha' (by omega) z hnz'
    have hEq : fpProjQForm R a (stop - a) (by omega) z = fpProjQForm R a (stop' - a) (by omega) z := by
      unfold fpProjQForm
      rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        simp only [hr', show r < stop - a by omega, dite_true]
        have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
            ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
              if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
          · refine Finset.sum_congr rfl fun t ht => by
              have ht2 := (Finset.mem_Ico.mp ht).2; simp only [ht2, show t < stop - a by omega, dite_true]
          · intro t ht hnot
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            have hge : stop' - a ≤ t := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)
            simp [ht2, htail t hge ht2]
        rw [hsub]
      · intro r hr hnot
        have hr2 := Finset.mem_range.mp hr
        have hge : stop' - a ≤ r := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
        simp only [hr2, dite_true, htail r hge hr2, Int.cast_zero, zero_add]
        have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp [ht2, htail t (by omega) ht2]
        rw [hsum0]; ring
    rwa [hEq]

/-- Extend `DualCleanFP num 10000 R a' stop` (`num ≤ 9989`) across trimmed head `[a, a')`. -/
theorem dualCleanFP_extend_of_trim_R {num k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hnum : num ≤ 9989) (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop) (hstop : stop ≤ k)
    (hcl : DualCleanFP num 10000 R a' stop)
    (htrim : ∀ j, a ≤ j → j < a' → (9989 / 10000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) :
    DualCleanFP num 10000 R a stop := by
  intro ha _ u hnz
  by_cases hhead : ∃ r < a' - a, u r ≠ 0
  · let S := (Finset.range (a' - a)).filter (fun r => u r ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨r, h1, h2⟩ := hhead
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩⟩
    let m := S.min' hSne
    have hm_mem := S.min'_mem hSne
    have hm_lt : m < a' - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_nz : u m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hlt_zero : ∀ r < m, u r = 0 := fun r hr => by
      by_contra hnz_r
      have := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz_r⟩); omega
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let uR : Nat → ℝ := fun r => if r < stop - a then (u r : ℝ) else 0
    have hfw0 : ∀ r < m, fwdSub L uR r = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        rw [fwdSub]
        have hu0 : uR r = 0 := by simp [uR, show r < stop - a by omega, hlt_zero r hr]
        rw [hu0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => by
          have hj := Finset.mem_range.mp j.2
          rw [ih j.1 hj (by omega), mul_zero]
    have hfwM : fwdSub L uR m = (u m : ℝ) := by
      rw [fwdSub]
      have huM : uR m = (u m : ℝ) := by simp [uR, show m < stop - a by omega]
      rw [huM, sub_eq_self]
      refine Finset.sum_eq_zero fun j _ => by rw [hfw0 j.1 (Finset.mem_range.mp j.2), mul_zero]
    have hnorm_ge : 1 / gsSqR R (a + m) ≤ ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) uR c ^ 2 := by
      rw [dualVecOfU_normSq (by omega) hdet]
      have h1 := Finset.single_le_sum
        (f := fun s => fwdSub L uR s ^ 2 / gsSq (rowToCol R) (a + s))
        (fun s hs => div_nonneg (sq_nonneg _) (by
          rw [gsSq_rowToCol_eq_gsSqQ R hdet (by have := Finset.mem_range.mp hs; omega)]
          exact_mod_cast (bStar_props R hdet (a + s) (by have := Finset.mem_range.mp hs; omega)).2.1.le))
        (Finset.mem_range.mpr (by omega : m < stop - a))
      rw [hfwM, gsSq_rowToCol_eq_gsSqQ R hdet (by omega), ← gsSqR_eq R (by omega)] at h1
      have hum1 : (1 : ℝ) ≤ (u m : ℝ) ^ 2 := by
        have hI : (1 : ℤ) ≤ u m * u m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hR : (1 : ℝ) ≤ (u m : ℝ) * (u m : ℝ) := by exact_mod_cast hI
        linarith [sq (u m : ℝ)]
      have hdiv := div_le_div_of_nonneg_right hum1 (gsSqR_pos R hdet (by omega : a + m < k)).le
      exact hdiv.trans h1
    have htr := htrim (a + m) (by omega) (by omega)
    have hgm_pos : 0 < gsSqR R (a + m) := gsSqR_pos R hdet (by omega)
    have hgsL_pos : 0 < gsSqR R (stop - 1) := gsSqR_pos R hdet (by omega)
    have hprod : (9989 / 10000 : ℝ) ≤ gsSqR R (stop - 1) * (1 / gsSqR R (a + m)) := by
      rw [mul_one_div, le_div_iff₀ hgm_pos]; exact htr
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge hgsL_pos.le
    rw [gsSqR_eq R (by omega)] at hprod hmul
    have hnumR : (num : ℝ) ≤ 9989 := by exact_mod_cast hnum
    have h1 : (9989 / 10000 : ℝ) ≤ (gsSqQ R (stop - 1) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2 :=
      hprod.trans hmul
    push_cast; nlinarith
  · push Not at hhead
    let u' : Nat → ℤ := fun r => u (a' - a + r)
    have hnz' : ∃ r < stop - a', u' r ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < a' - a
      · exact absurd (hhead t hlt) htnz
      · refine ⟨t - (a' - a), by omega, ?_⟩
        simpa only [u', show a' - a + (t - (a' - a)) = t by omega] using htnz
    have hcl' := hcl ha' hstop u' hnz'
    have hnorm_eq :
        ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R a' (stop - a') (by omega) (fun r => if r < stop - a' then (u' r : ℝ) else 0) c ^ 2 := by
      rw [dualVecOfU_normSq (by omega) hdet, dualVecOfU_normSq (by omega) hdet]
      obtain ⟨h0, hsh⟩ := fwdSub_shift_zero_sr (R := R) hle ha' hstop
        (u := fun r => if r < stop - a then (u r : ℝ) else 0)
        (u' := fun r => if r < stop - a' then (u' r : ℝ) else 0)
        (fun r hr => by simp [hhead r hr])
        (fun r hr => by simp [u', hr, show a' - a + r < stop - a by omega])
      have hsplit : stop - a = (a' - a) + (stop - a') := by omega
      conv_lhs => rw [show Finset.range (stop - a) = Finset.range ((a' - a) + (stop - a')) from congrArg Finset.range hsplit, Finset.sum_range_add]
      have hz : ∑ s ∈ Finset.range (a' - a),
          fwdSub (fun i j => if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0)
            (fun r => if r < stop - a then (u r : ℝ) else 0) s ^ 2 / gsSq (rowToCol R) (a + s) = 0 :=
        Finset.sum_eq_zero fun s hs => by rw [h0 s (Finset.mem_range.mp hs)]; ring
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      rw [hsh s hs', show a + (a' - a + s) = a' + s by omega]
    rwa [hnorm_eq]

def checkTrimCE (b1 s : Nat) : Bool :=
  (gammaBarCENum160 b1 ^ b1) * (100000 ^ (s - b1)) * (primalCEDen144 s ^ s) ≤
    (9529 ^ b1) * (9989 ^ (s - b1)) * (primalCENum144 s ^ s)

theorem trim_ce_ok :
    (List.range 21).all (fun i => checkTrimCE 21 (22 + i)) = true ∧
    (List.range 26).all (fun i => checkTrimCE 42 (43 + i)) = true ∧
    (List.range 30).all (fun i => checkTrimCE 68 (69 + i)) = true ∧
    (List.range 38).all (fun i => checkTrimCE 98 (99 + i)) = true ∧
    (List.range 26).all (fun i => checkTrimCE 124 (125 + i)) = true := by
  decide +kernel

theorem primalBlockCE_of_trim_to_cut {k base stop b1 : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hb1_lo : 2 ≤ b1) (hb1_lt : b1 < stop - base) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP 9529 10000 R base (base + b1))
    (htrim : ∀ j, base + b1 ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R base ≤ gsSqR R j)
    (hchk : checkTrimCE b1 (stop - base) = true) :
    PrimalBlockCE R R base stop := by
  intro ha2 hstop' hL144
  let s := stop - base
  have hs_pos : 0 < s := by dsimp [s]; omega
  let σ : Fin b1 → ℝ := fun u => Real.sqrt (gsSqR R (base + u.val))
  have hσ_pos : ∀ u : Fin b1, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by have := u.isLt; omega))
  have hσ_sq : ∀ u : Fin b1, σ u ^ 2 = gsSqR R (base + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by have := u.isLt; omega)).le
  let M : Matrix (Fin b1) (Fin b1) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (base + t.val) (base + u.val) (by have := t.isLt; omega) (by have := u.isLt; omega) : ℝ) else 0
  have hupper : ∀ u t : Fin b1, t < u → M u t = 0 := fun u t htu => by simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin b1, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + u.val) (by have := u.isLt; omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular160 (by omega : 1 ≤ b1) (by omega : b1 ≤ 160) M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < b1 then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < base + b1 - base, z t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin b1, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R base b1 (by omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + u.val) (by have := u.isLt; omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) b1,
          if ht : t < b1 then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (base + t) (base + u.val) (by omega) (by omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by have := u.isLt; omega)]
    push_cast
    refine congrArg (fun x => (gsSqQ R (base + u.val) (by have := u.isLt; omega) : ℝ) * ((v u : ℝ) + x) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin b1, M u u ^ 2 = ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
    have h1 : ∀ u : Fin b1, M u u ^ 2 = gsSqR R (base + u.val) := fun u => by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + u.val) (by have := u.isLt; omega), Rat.cast_one, mul_one, hσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    refine Finset.prod_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, u.isLt⟩
    · intro u1 _ u2 _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hclR : (9529 : ℝ) * gsSqR R base ≤ (10000 : ℝ) * (fpProjQForm R base b1 (by omega) z : ℝ) := by
    have hcl0 := hcl (by omega) (by omega) z hnz
    rw [fpProjQForm_congr_q (h₂ := by omega) (by omega : base + b1 - base = b1)] at hcl0
    rw [gsSqR_eq R (by omega)]; exact_mod_cast hcl0
  rw [hlhs_eq, hprod_diag] at hv_le
  have hprod1_pos : 0 < ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgs_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hhead_le : gsSqR R base ^ b1 ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE160 b1 : ℝ)) ^ b1 * ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
    have h1 : gsSqR R base ≤
        ((10000 / 9529 : ℝ) * (gammaBarRatCE160 b1 : ℝ)) *
          (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ)) := by
      have ha : gsSqR R base ≤ (10000 / 9529 : ℝ) * (fpProjQForm R base b1 (by omega) z : ℝ) := by linarith
      calc _ ≤ (10000 / 9529 : ℝ) * ((gammaBarRatCE160 b1 : ℝ) *
            (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ hgs_pos.le h1 b1
    have hrpow : ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) ^ b1 =
        ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod1_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  have htail_le : gsSqR R base ^ (s - b1) ≤
      (10000 / 9989 : ℝ) ^ (s - b1) * ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
    have hprod_ge : ((9989 / 10000 : ℝ) * gsSqR R base) ^ (s - b1) ≤ ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
      calc ((9989 / 10000 : ℝ) * gsSqR R base) ^ (s - b1)
          = ∏ _j ∈ Finset.Ico b1 s, ((9989 / 10000 : ℝ) * gsSqR R base) := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
            have hle_fin : ∀ (T : Finset ℕ), (∀ j ∈ T, (9989 / 10000 : ℝ) * gsSqR R base ≤ gsSqR R (base + j)) →
                ∏ _j ∈ T, ((9989 / 10000 : ℝ) * gsSqR R base) ≤ ∏ j ∈ T, gsSqR R (base + j) := fun T => by
              induction T using Finset.induction_on with
              | empty => intro _; simp
              | insert a t ha ih =>
                intro h
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (h a (Finset.mem_insert_self a t))
                  (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
                  (Finset.prod_nonneg fun _ _ => by positivity)
                  (le_trans (by positivity) (h a (Finset.mem_insert_self a t)))
            exact hle_fin _ fun j hj => htrim (base + j) (by have := (Finset.mem_Ico.mp hj).1; omega)
              (by have := (Finset.mem_Ico.mp hj).2; dsimp [s] at *; omega)
    rw [mul_pow] at hprod_ge
    have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : (0 : ℝ) ≤ (10000 / 9989 : ℝ) ^ (s - b1))
    have hcancel : (10000 / 9989 : ℝ) ^ (s - b1) * ((9989 / 10000 : ℝ) ^ (s - b1) * gsSqR R base ^ (s - b1)) =
        gsSqR R base ^ (s - b1) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hprod_all : (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) * (∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j)) =
      (bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ) := by
    rw [Finset.prod_Ico_consecutive _ (Nat.zero_le b1) (by dsimp [s]; omega)]
    have hpos_a : (0 : ℝ) < (bD (gramMat R) base : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    have hsplitQ : (bD (gramMat R) stop : ℚ) = (bD (gramMat R) base : ℚ) *
        ∏ u : Fin s, gsSqQ R (base + u.val) (by have := u.isLt; dsimp [s] at this; omega) := by
      have hprod_stop := bD_eq_prod_gsSqQ R hdet hstop
      have hprod_a := bD_eq_prod_gsSqQ R hdet (by omega : base ≤ k)
      have hst_eq : stop = base + s := by dsimp [s]; omega
      have htoR : ∀ m (hm : m ≤ k), (∏ i : Fin m, gsSqQ R i.val (by omega)) =
          ∏ i ∈ Finset.range m, if hi : i < k then gsSqQ R i hi else 1 := fun m hm => by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun i _ => by simp [show i.val < k by omega]
      have htoL : (∏ u : Fin s, gsSqQ R (base + u.val) (by have := u.isLt; dsimp [s] at this; omega)) =
          ∏ u ∈ Finset.range s, if hu : base + u < k then gsSqQ R (base + u) hu else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun u _ => by
          have : base + u.val < k := by have := u.isLt; dsimp [s] at this; omega
          simp [this]
      rw [hprod_stop, hprod_a, htoR stop hstop, htoR base (by omega), htoL, hst_eq, Finset.prod_range_add]
    have hsplitR : (bD (gramMat R) stop : ℝ) = (bD (gramMat R) base : ℝ) *
        ∏ u : Fin s, (gsSqQ R (base + u.val) (by have := u.isLt; dsimp [s] at this; omega) : ℝ) := by
      have hR := congrArg (Rat.cast (K := ℝ)) hsplitQ
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_prod] using hR
    have hico_eq : (∏ j ∈ Finset.Ico 0 s, gsSqR R (base + j)) =
        ∏ u : Fin s, (gsSqQ R (base + u.val) (by have := u.isLt; dsimp [s] at this; omega) : ℝ) := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun u _ => gsSqR_eq R (by have := u.isLt; dsimp [s] at this; omega)
    rw [hico_eq, hsplitR, mul_div_cancel_left₀ _ hpos_a.ne']
  have hden_pos : (0 : ℝ) < (primalCEDen144 s : ℝ) := by
    unfold primalCEDen144; split_ifs <;> norm_num
  have hconst_le : ((10000 / 9529 : ℝ) * (gammaBarRatCE160 b1 : ℝ)) ^ b1 * (10000 / 9989 : ℝ) ^ (s - b1) ≤
      (primalCEBound144 s : ℝ) ^ s := by
    have hN : (gammaBarCENum160 b1 ^ b1) * (100000 ^ (s - b1)) * (primalCEDen144 s ^ s) ≤
        (9529 ^ b1) * (9989 ^ (s - b1)) * (primalCENum144 s ^ s) := by
      simpa only [checkTrimCE, decide_eq_true_eq] using hchk
    have hR : ((gammaBarCENum160 b1 : ℝ) ^ b1) * ((100000 : ℝ) ^ (s - b1)) * ((primalCEDen144 s : ℝ) ^ s) ≤
        ((9529 : ℝ) ^ b1) * ((9989 : ℝ) ^ (s - b1)) * ((primalCENum144 s : ℝ) ^ s) := by exact_mod_cast hN
    have hgb1 : (gammaBarRatCE160 b1 : ℝ) = (gammaBarCENum160 b1 : ℝ) / 100000 := by
      unfold gammaBarRatCE160; push_cast; rfl
    have hgbs : (primalCEBound144 s : ℝ) = (primalCENum144 s : ℝ) / (10 * (primalCEDen144 s : ℝ)) := by
      unfold primalCEBound144; push_cast; rfl
    rw [hgb1, hgbs]
    have h1 : ((10000 / 9529 : ℝ) * ((gammaBarCENum160 b1 : ℝ) / 100000)) ^ b1 =
        (gammaBarCENum160 b1 : ℝ) ^ b1 / ((10 : ℝ) ^ b1 * (9529 : ℝ) ^ b1) := by
      rw [show (10000 / 9529 : ℝ) * ((gammaBarCENum160 b1 : ℝ) / 100000) =
          (gammaBarCENum160 b1 : ℝ) / (10 * 9529) by ring, div_pow, mul_pow]
    have h2 : ((primalCENum144 s : ℝ) / (10 * (primalCEDen144 s : ℝ))) ^ s =
        (primalCENum144 s : ℝ) ^ s / ((10 : ℝ) ^ s * (primalCEDen144 s : ℝ) ^ s) := by
      rw [div_pow, mul_pow]
    have h3 : (10000 / 9989 : ℝ) ^ (s - b1) = ((100000 : ℝ) ^ (s - b1)) / ((10 : ℝ) ^ (s - b1) * (9989 : ℝ) ^ (s - b1)) := by
      rw [show (10000 / 9989 : ℝ) = (100000 : ℝ) / (10 * 9989) by norm_num, div_pow, mul_pow]
    rw [h1, h2, h3, div_mul_div_comm]
    have h10s : (10 : ℝ) ^ b1 * (10 : ℝ) ^ (s - b1) = (10 : ℝ) ^ s := by
      rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega]
    have hden1 : (0 : ℝ) < ((10 : ℝ) ^ b1 * (9529 : ℝ) ^ b1) * ((10 : ℝ) ^ (s - b1) * (9989 : ℝ) ^ (s - b1)) := by positivity
    have hden2 : (0 : ℝ) < (10 : ℝ) ^ s * (primalCEDen144 s : ℝ) ^ s := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hEqL : (gammaBarCENum160 b1 : ℝ) ^ b1 * (100000 : ℝ) ^ (s - b1) * ((10 : ℝ) ^ s * (primalCEDen144 s : ℝ) ^ s) =
        (10 : ℝ) ^ s * (((gammaBarCENum160 b1 : ℝ) ^ b1) * ((100000 : ℝ) ^ (s - b1)) * ((primalCEDen144 s : ℝ) ^ s)) := by ring
    have hEqR : (primalCENum144 s : ℝ) ^ s * (((10 : ℝ) ^ b1 * (9529 : ℝ) ^ b1) * ((10 : ℝ) ^ (s - b1) * (9989 : ℝ) ^ (s - b1))) =
        (10 : ℝ) ^ s * (((9529 : ℝ) ^ b1) * ((9989 : ℝ) ^ (s - b1)) * ((primalCENum144 s : ℝ) ^ s)) := by
      calc _ = ((10 : ℝ) ^ b1 * (10 : ℝ) ^ (s - b1)) * (((9529 : ℝ) ^ b1) * ((9989 : ℝ) ^ (s - b1)) * ((primalCENum144 s : ℝ) ^ s)) := by ring
        _ = _ := by rw [h10s]
    rw [hEqL, hEqR]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have hmul_all : gsSqR R base ^ s ≤ (primalCEBound144 s : ℝ) ^ s * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) := by
    have hprod2_pos : 0 < ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) :=
      Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; dsimp [s] at *; omega)
    have hcomb := mul_le_mul hhead_le htail_le (pow_nonneg hgs_pos.le _) ((pow_nonneg hgs_pos.le _).trans hhead_le)
    rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega] at hcomb
    have hrearr : ((10000 / 9529 : ℝ) * (gammaBarRatCE160 b1 : ℝ)) ^ b1 * (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) *
        ((10000 / 9989 : ℝ) ^ (s - b1) * (∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j))) =
        (((10000 / 9529 : ℝ) * (gammaBarRatCE160 b1 : ℝ)) ^ b1 * (10000 / 9989 : ℝ) ^ (s - b1)) *
        ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) * (∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j))) := by ring
    rw [hrearr, hprod_all] at hcomb
    have hpos_a : (0 : ℝ) < (bD (gramMat R) base : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    have hpos_st : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdet hstop
    exact hcomb.trans (mul_le_mul_of_nonneg_right hconst_le (div_pos hpos_st hpos_a).le)
  have hpos_a : (0 : ℝ) < (bD (gramMat R) base : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
  have hpos_st : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdet hstop
  have hgb_nn : (0 : ℝ) ≤ (primalCEBound144 s : ℝ) :=
    (mul_nonneg (by norm_num) (primalCERat144_pos_real (by omega) hL144).le).trans
      (ce_9919_le_primalCEBound144 (by omega) hL144)
  have hgs_le : gsSqR R base ≤ (primalCEBound144 s : ℝ) *
      ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hgs_pos.le s) hmul_all (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (s : ℝ))
    have hL : (gsSqR R base ^ s) ^ ((1 : ℝ) / (s : ℝ)) = gsSqR R base := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgs_pos.le,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hR : ((primalCEBound144 s : ℝ) ^ s * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ))) ^ ((1 : ℝ) / (s : ℝ)) =
        (primalCEBound144 s : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg hgb_nn s) (div_pos hpos_st hpos_a).le,
          ← Real.rpow_natCast, ← Real.rpow_mul hgb_nn,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [hL, hR] at hr
  have hrpow_eq : (bD (gramMat R) base : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) =
      (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
    rw [Real.div_rpow hpos_st.le hpos_a.le]
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (((s : ℝ) - 1) / (s : ℝ)) + (1 : ℝ) / (s : ℝ) = 1 := by field_simp [hsne]; ring
    have ha_split : (bD (gramMat R) base : ℝ) =
        (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) base : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [← Real.rpow_add hpos_a, hexp, Real.rpow_one]
    have ha_rpow_ne : (bD (gramMat R) base : ℝ) ^ ((1 : ℝ) / (s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpos_a _).ne'
    calc (bD (gramMat R) base : ℝ) * ((bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) / (bD (gramMat R) base : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
        = ((bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) base : ℝ) ^ ((1 : ℝ) / (s : ℝ))) *
            ((bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) / (bD (gramMat R) base : ℝ) ^ ((1 : ℝ) / (s : ℝ))) := by rw [← ha_split]
      _ = (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
            field_simp [ha_rpow_ne]
  have hbD_eq : (bD (gramMat R) (base + 1) : ℝ) = (bD (gramMat R) base : ℝ) * gsSqR R base := by
    rw [gsSqR_eq R (by omega), gsSqQ_eq_bD_div R hdet (by omega)]
    push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
  calc (bD (gramMat R) (base + 1) : ℝ) = (bD (gramMat R) base : ℝ) * gsSqR R base := hbD_eq
    _ ≤ (bD (gramMat R) base : ℝ) * ((primalCEBound144 s : ℝ) *
          ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hgs_le hpos_a.le
    _ = (primalCEBound144 s : ℝ) * ((bD (gramMat R) base : ℝ) *
          ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) := by ring
    _ = (primalCEBound144 s : ℝ) *
          (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        rw [hrpow_eq]; ring

theorem chernoffProfileProvider_congr {q nodeCap : Nat} {g1 g2 : Nat → ℝ}
    (heq : ∀ j < q, g1 j = g2 j) (h : ChernoffProfileProvider q nodeCap g1) :
    ChernoffProfileProvider q nodeCap g2 := by
  intro scale hsc_lo hub hlb
  have hprod_eq : ∀ m ≤ q, ∏ j ∈ Finset.range m, g1 j = ∏ j ∈ Finset.range m, g2 j := fun m hm =>
    Finset.prod_congr rfl fun j hj => heq j (by have := Finset.mem_range.mp hj; omega)
  have hub1 : ∀ m, 2 ≤ m → m ≤ q →
      1 / scale ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
        (∏ j ∈ Finset.range m, g1 j) ^ ((1 : ℝ) / (m : ℝ)) := fun m hm2 hmq => by
    rw [hprod_eq m hmq]; exact hub m hm2 hmq
  have hlb1 : scale ≤ 1 ∨ ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
      (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
        (∏ j ∈ Finset.range m0, g1 j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale :=
    hlb.imp id fun ⟨m0, hm2, hmq, hle⟩ => ⟨m0, hm2, hmq, by rwa [hprod_eq m0 hmq]⟩
  obtain ⟨s_ref, ch, hs_ref, hch_ub, hch_c, hch_f0⟩ := h scale hsc_lo hub1 hlb1
  refine ⟨s_ref, {
    c := ch.c, hc_pos := ch.hc_pos, fZ := ch.fZ, fP := ch.fP,
    fPair := ch.fPair, usePair := ch.usePair,
    hfZ_nn := ch.hfZ_nn, hfP_nn := ch.hfP_nn, hfPair_nn := ch.hfPair_nn,
    hfZ := fun r hr => by rw [← heq r hr]; exact ch.hfZ r hr,
    hfP := fun r hr => by rw [← heq r hr]; exact ch.hfP r hr,
    hfPair := fun r hr huse => by rw [← heq r (by omega), ← heq (r + 1) hr]; exact ch.hfPair r hr huse,
    nodeUB := ch.nodeUB, hnodeUB := ch.hnodeUB
  }, hs_ref, hch_ub, hch_c, hch_f0⟩

theorem sd144_chk_L1 :
    (List.range 23).all (fun j => if 2 ≤ j then
      decide (2 * j * (lnGbCENat144 j + 809523) ≤ (j - 1) * 50000000) &&
      decide (lnGbCENat144 j + 809523 ≤ 25000000) else true) = true := by decide +kernel

theorem sd144_chk_L25_left :
    (List.range 125).all (fun j => if 2 ≤ j then
      decide (2 * j * (lnGbCENat144 j + 809523) ≤ (j - 1) * 97000000) &&
      decide (lnGbCENat144 j + 809523 ≤ 48000000) else true) = true := by decide +kernel

theorem sd144_chk_L25_right :
    (List.range 32).all (fun j => if 2 ≤ j then
      decide (2 * j * (lnGbCENat144 j + 809523) ≤ (j - 1) * 58000000) &&
      decide (lnGbCENat144 j + 809523 ≤ 28000000) else true) = true := by decide +kernel

/-- Unified bridge from unscaled `SlideDualProfile144Base` (`β₁ ∈ {21, 42, 68, 98, 124}`, `β₁ < s ≤ maxS`)
+ a clamped `SlideDualProfile144` provider to BOTH `ChernoffProfileProvider s nodeCap gsRatio` AND
`∀ j < s, 1 / 122^2 ≤ gsRatio j`! -/
theorem chernoffProvider144_of_profile144Base {s β₁ pbCap maxS bLeft p1C bRight p2C nodeCap : Nat}
    {gsRatio : Nat → ℝ}
    (hβ_lo : 2 ≤ β₁) (hβ_hi : β₁ ≤ 124) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hpb_maxS : maxS - 1 ≤ pbCap)
    (hs_lo : β₁ < s) (hs_hi : s ≤ maxS) (hmaxS_le : maxS ≤ 2 * β₁) (hmaxS_144 : maxS ≤ 144)
    (hLR_le : bLeft + bRight ≤ 155000000)
    (hLeft_chk : ∀ j, 2 ≤ j → j ≤ β₁ → 2 * j * (lnGbCENat144 j + 809523) ≤ (j - 1) * bLeft ∧ lnGbCENat144 j + 809523 ≤ p1C)
    (hRight_chk : ∀ j, 2 ≤ j → j ≤ maxS - β₁ + 1 → 2 * j * (lnGbCENat144 j + 809523) ≤ (j - 1) * bRight ∧ lnGbCENat144 j + 809523 ≤ p2C)
    (havg_le1 : ∀ m0, β₁ < m0 → m0 ≤ min pbCap s → β₁ * p1C + (m0 - β₁) * (bLeft + p2C) + p2C ≤ m0 * 83886080)
    (havg_le2 : ∀ m0, min pbCap s < m0 → m0 ≤ s → β₁ * p1C + (m0 - 1 - β₁) * (bLeft + p2C) + p2C + (bLeft + bRight) ≤ m0 * 83886080)
    (hp1C_le : p1C ≤ 83886080) (h6M_le : 6059441 ≤ bLeft)
    (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile144Base s β₁ pbCap 6059441 809523 (fun j => Real.log (gsRatio j)))
    (hprov : ∀ (g' : Nat → ℝ), (∀ j < s, 0 < g' j) →
      SlideDualProfile144 s β₁ pbCap 6059441 809523 (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ g' j)) :
    ChernoffProfileProvider s nodeCap gsRatio ∧ (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  let u0 : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hneg_left : ∀ j, j ≤ β₁ → -u0 j ≤ (bLeft : ℝ) / 16777216 := fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0; have := hprof.hd0; dsimp [u0]; rw [this]; positivity
    · by_cases hj1 : j = 1
      · subst hj1
        have h1 := hprof.hlll 0 (by omega); have h0 := hprof.hd0
        have h6R : (6059441 : ℝ) ≤ (bLeft : ℝ) := by exact_mod_cast h6M_le
        dsimp [u0] at *; linarith
      · have hj2 : 2 ≤ j := by omega
        have hp := hprof.hp0 j hj2 hj
        have hd := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hj⟩)
        have hL : j + 1 - 1 = j := by omega
        simp only [hL] at hd
        have hchk := (hLeft_chk j hj2 hj).1
        have hchkR : (2 : ℝ) * ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) ≤
            ((j - 1 : Nat) : ℝ) * (bLeft : ℝ) := by
          have : 2 * (j * (lnGbCENat144 j + 809523)) ≤ (j - 1) * bLeft := by
            simpa [Nat.mul_assoc] using hchk
          exact_mod_cast this
        have hjm1 : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        dsimp [u0] at *; nlinarith
  have hneg_all : ∀ j < s, -u0 j ≤ ((bLeft + bRight : Nat) : ℝ) / 16777216 := fun j hj => by
    by_cases hle : j ≤ β₁
    · have h1 := hneg_left j hle
      have hbr : (bLeft : ℝ) ≤ ((bLeft + bRight : Nat) : ℝ) := by exact_mod_cast (show bLeft ≤ bLeft + bRight by omega)
      linarith
    · have hj_gt : β₁ < j := by omega
      have hLb_le : j - β₁ + 1 ≤ maxS - β₁ + 1 := by omega
      have hpb : ((j - (β₁ - 1) - 1 : Nat) : ℝ) * u0 (β₁ - 1) - ∑ t ∈ Finset.Ico β₁ j, u0 t ≤
          (((j - (β₁ - 1)) * (lnGbCENat144 (j - (β₁ - 1)) + 809523) : Nat) : ℝ) / 16777216 :=
        hprof.hpb j hj_gt (by omega)
      have hd := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_gt, hj⟩)
      have hLb1 : j - (β₁ - 1) = j + 1 - β₁ := by omega
      have hLb2 : j + 1 - β₁ = j - β₁ + 1 := by omega
      simp only [hLb1, hLb2] at hpb hd
      have hchk := (hRight_chk (j - β₁ + 1) (by omega) hLb_le).1
      have hchkR : (2 : ℝ) * (((j - β₁ + 1) * (lnGbCENat144 (j - β₁ + 1) + 809523) : Nat) : ℝ) ≤
          ((j - β₁ + 1 - 1 : Nat) : ℝ) * (bRight : ℝ) := by
        have : 2 * ((j - β₁ + 1) * (lnGbCENat144 (j - β₁ + 1) + 809523)) ≤ (j - β₁ + 1 - 1) * bRight := by
          simpa [Nat.mul_assoc] using hchk
        exact_mod_cast this
      have hposL : (0 : ℝ) < ((j - β₁ + 1 - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - β₁ + 1 - 1 by omega)
      have hdiff : u0 (β₁ - 1) - u0 j ≤ (bRight : ℝ) / 16777216 := by dsimp [u0] at *; nlinarith
      have hl := hneg_left (β₁ - 1) (by omega)
      push_cast; linarith
  have h122_unscaled : ∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j := fun j hj => by
    have h155 : ((bLeft + bRight : Nat) : ℝ) ≤ 155000000 := by exact_mod_cast hLR_le
    have hexp := exp_le_122sq_fast (-u0 j) (by linarith [hneg_all j hj])
    dsimp [u0] at hexp
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
    have hp := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hm := mul_le_mul_of_nonneg_left hexp hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
  have havg_u0 : ∀ m0, 2 ≤ m0 → m0 ≤ s →
      -(∑ j ∈ Finset.Ico 0 m0, u0 j) ≤ (m0 : ℝ) * ((83886080 : ℝ) / 16777216) := fun m0 hm2 hms => by
    have hsum0 : ∑ j ∈ Finset.Ico 0 m0, u0 j = ∑ j ∈ Finset.Ico 1 m0, u0 j := by
      rw [← Finset.sum_Ico_consecutive u0 (by omega : 0 ≤ 1) (by omega : 1 ≤ m0)]
      have h01 : Finset.Ico 0 1 = {0} := by decide
      rw [h01, Finset.sum_singleton]; dsimp [u0]; rw [hprof.hd0, zero_add]
    rw [hsum0]
    by_cases hleβ : m0 ≤ β₁
    · have hp := hprof.hp0 m0 hm2 hleβ
      have h43 : ((lnGbCENat144 m0 + 809523 : Nat) : ℝ) ≤ (p1C : ℝ) := by exact_mod_cast (hLeft_chk m0 hm2 hleβ).2
      have hm_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg _
      have hmul : ((m0 * (lnGbCENat144 m0 + 809523) : Nat) : ℝ) ≤ (m0 : ℝ) * (p1C : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 hm_nn
      have hp1R : (p1C : ℝ) ≤ 83886080 := by exact_mod_cast hp1C_le
      have hm83 : (m0 : ℝ) * (p1C : ℝ) ≤ (m0 : ℝ) * 83886080 := mul_le_mul_of_nonneg_left hp1R hm_nn
      dsimp [u0]; linarith
    · have hpart1 : -(∑ j ∈ Finset.Ico 1 β₁, u0 j) ≤ (β₁ : ℝ) * ((p1C : ℝ) / 16777216) := by
        have hp := hprof.hp0 β₁ hβ_lo le_rfl
        have h43 : ((lnGbCENat144 β₁ + 809523 : Nat) : ℝ) ≤ (p1C : ℝ) := by exact_mod_cast (hLeft_chk β₁ hβ_lo le_rfl).2
        have hmul : ((β₁ * (lnGbCENat144 β₁ + 809523) : Nat) : ℝ) ≤ (β₁ : ℝ) * (p1C : ℝ) := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
        dsimp [u0]; linarith
      have hpb_sum : ∀ m, β₁ < m → m ≤ min pbCap s →
          -(∑ j ∈ Finset.Ico β₁ m, u0 j) ≤
            (((m - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) + (p2C : ℝ)) / 16777216 := fun m hm_gt hm_le => by
        have hpb := hprof.hpb m hm_gt hm_le
        have hLb_eq : m - (β₁ - 1) = m - β₁ + 1 := by omega
        have hLb_m1 : m - (β₁ - 1) - 1 = m - β₁ := by omega
        simp only [hLb_m1] at hpb
        have hLb_le : m - (β₁ - 1) ≤ maxS - β₁ + 1 := by omega
        have h35 : ((lnGbCENat144 (m - (β₁ - 1)) + 809523 : Nat) : ℝ) ≤ (p2C : ℝ) := by
          exact_mod_cast (hRight_chk (m - (β₁ - 1)) (by omega) hLb_le).2
        have hmul35 : (((m - (β₁ - 1)) * (lnGbCENat144 (m - (β₁ - 1)) + 809523) : Nat) : ℝ) ≤
            (((m - β₁ : Nat) : ℝ) + 1) * (p2C : ℝ) := by
          rw [Nat.cast_mul, hLb_eq, Nat.cast_add, Nat.cast_one]
          rw [hLb_eq] at h35
          exact mul_le_mul_of_nonneg_left h35 (by positivity)
        have hβ1_lo := hneg_left (β₁ - 1) (by omega)
        have hterm1 : ((m - β₁ : Nat) : ℝ) * (-u0 (β₁ - 1)) ≤ ((m - β₁ : Nat) : ℝ) * ((bLeft : ℝ) / 16777216) :=
          mul_le_mul_of_nonneg_left hβ1_lo (Nat.cast_nonneg _)
        push_cast; dsimp [u0] at *; linarith
      by_cases hlepb : m0 ≤ min pbCap s
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0)]
        have hpart2 := hpb_sum m0 (by omega) hlepb
        have hnat := havg_le1 m0 (by omega) hlepb
        have hR : (β₁ : ℝ) * (p1C : ℝ) + ((m0 - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) + (p2C : ℝ) ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0),
            ← Finset.sum_Ico_consecutive u0 (by omega : β₁ ≤ m0 - 1) (by omega : m0 - 1 ≤ m0)]
        have hsing : Finset.Ico (m0 - 1) m0 = {m0 - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]
        have hpart2 := hpb_sum (m0 - 1) (by omega) (by omega)
        have hlast := hneg_all (m0 - 1) (by omega)
        have hnat := havg_le2 m0 (by omega) hms
        have hR : (β₁ : ℝ) * (p1C : ℝ) + ((m0 - 1 - β₁ : Nat) : ℝ) * ((bLeft + p2C : Nat) : ℝ) +
            (p2C : ℝ) + ((bLeft + bRight : Nat) : ℝ) ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
  refine ⟨?_, h122_unscaled⟩
  intro scale hsc_lo hub hlb
  have hsc_pos : 0 < scale := lt_of_lt_of_le (by norm_num) hsc_lo
  have hu0_lo : -Real.log scale ≤ (20000 : ℝ) / 16777216 := by
    have h1 : Real.log ((10000 : ℝ) / 10011) ≤ Real.log scale := Real.log_le_log (by norm_num) hsc_lo
    have h2 : -Real.log ((10000 : ℝ) / 10011) = Real.log ((10011 : ℝ) / 10000) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    have h3 : Real.log ((10011 : ℝ) / 10000) ≤ (10011 : ℝ) / 10000 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hu0_hi : Real.log scale ≤ (83886080 : ℝ) / 16777216 := by
    rcases hlb with hle1 | ⟨m0, hm2, hms, hge⟩
    · have h0 : Real.log scale ≤ 0 := Real.log_nonpos hsc_pos.le hle1
      linarith
    · have hgb1 : (1 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
        exact_mod_cast gammaBarRatCE160_ge_one (by omega) (by omega)
      have hprod_pos : 0 < ∏ j ∈ Finset.range m0, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hge1 : (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
        have hr_pos : 0 < (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
          Real.rpow_pos_of_pos hprod_pos _
        have hfac : (1 : ℝ) ≤ (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) := by nlinarith
        nlinarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hprod_pos _) hge1
      rw [Real.log_rpow hprod_pos, Real.log_prod (fun j hj => (hpos j (by have := Finset.mem_range.mp hj; omega)).ne'),
          Real.log_div one_ne_zero hsc_pos.ne', Real.log_one, zero_sub] at hlog
      have havg := havg_u0 m0 hm2 hms
      rw [Nat.Ico_zero_eq_range] at havg
      have hm_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast (show 0 < m0 by omega)
      have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
      rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      dsimp [u0] at havg; nlinarith
  have hsc_150 : scale ≤ 150 := by
    have h1 : scale ≤ Real.exp 5 := by
      rw [← Real.exp_log hsc_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 5 ≤ (272 / 100 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (lt_trans Real.exp_one_lt_d9 (by norm_num)).le 5
    linarith [h1, h2, h3, (by norm_num : (272 / 100 : ℝ) ^ 5 ≤ 150)]
  let g' : Nat → ℝ := fun j => gsRatio j * scale
  have hg'_pos : ∀ j < s, 0 < g' j := fun j hj => mul_pos (hpos j hj) hsc_pos
  have hlog_g' : ∀ j < s, Real.log (g' j) = u0 j + Real.log scale := fun j hj => by
    dsimp [g', u0]; exact Real.log_mul (hpos j hj).ne' hsc_pos.ne'
  have hprof144 : SlideDualProfile144 s β₁ pbCap 6059441 809523 (fun j => Real.log (g' j)) := {
    hβ := hβ_lo, hβ128 := by omega, hpb_lo := hpb_lo, hpb_hi := hpb_hi,
    hs_lo := hs_lo, hs_hi := by omega, hs144 := by omega,
    hu0_lo := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_lo,
    hu0_hi := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_hi,
    hlll := fun j hj => by
      rw [hlog_g' j (by omega), hlog_g' (j + 1) (by omega)]
      have := hprof.hlll j hj; dsimp [u0]; linarith,
    htrim := by
      rw [hlog_g' (s - 1) (by omega), hlog_g' 0 (by omega)]
      have := hprof.htrim; have h0 := hprof.hd0; dsimp [u0]; linarith,
    hp0 := fun m hm2 hmβ => by
      rw [hlog_g' 0 (by omega)]
      have hsum : ∑ j ∈ Finset.Ico 1 m, Real.log (g' j) =
          (∑ j ∈ Finset.Ico 1 m, u0 j) + ((m - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [hsum]; dsimp [u0]; rw [hprof.hd0, zero_add]
      have := hprof.hp0 m hm2 hmβ; linarith,
    hpb := fun m hm_gt hm_le => by
      dsimp only
      rw [hlog_g' (β₁ - 1) (by omega)]
      have hsum : ∑ j ∈ Finset.Ico β₁ m, Real.log (g' j) =
          (∑ j ∈ Finset.Ico β₁ m, u0 j) + ((m - (β₁ - 1) - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show m - (β₁ - 1) - 1 = m - β₁ by omega]
      rw [hsum]
      have := hprof.hpb m hm_gt hm_le; dsimp [u0]; linarith,
    hdual := fun ap i hcond => by
      dsimp only
      rw [hlog_g' i (by rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)]
      have hsum : ∑ j ∈ Finset.Ico ap i, Real.log (g' j) =
          (∑ j ∈ Finset.Ico ap i, u0 j) + ((i + 1 - ap - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show i + 1 - ap - 1 = i - ap by rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]
      rw [hsum]
      have := hprof.hdual ap i hcond; dsimp [u0]; linarith,
    hcl := fun m hm2 hms => by
      have hsum : ∑ j ∈ Finset.Ico 0 m, Real.log (g' j) =
          (∑ j ∈ Finset.range m, u0 j) + (m : ℝ) * Real.log scale := by
        rw [Nat.Ico_zero_eq_range,
            Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := Finset.mem_range.mp hj; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      have hubm := hub m hm2 hms
      have hprod_pos : 0 < ∏ j ∈ Finset.range m, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hce_pos : (0 : ℝ) < ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) := by
        by_contra hle; push_neg at hle
        have h1 := mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_pos_of_pos hprod_pos (1 / (m : ℝ))).le
        have h2 := div_pos one_pos hsc_pos
        linarith
      have hlog := Real.log_le_log (div_pos one_pos hsc_pos) hubm
      rw [Real.log_div one_ne_zero hsc_pos.ne', Real.log_one, zero_sub,
          Real.log_mul hce_pos.ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
          Real.log_rpow hprod_pos,
          Real.log_prod (fun j hj => (hpos j (by have := Finset.mem_range.mp hj; omega)).ne')] at hlog
      have hce_eq : ceGammaNum144 m = ceGammaNum144Cut m := by
        unfold ceGammaNum144 ceGammaNum144Cut; rfl
      have hcl_sp := lnClampNat144_spec hm2 (by omega)
      rw [← hce_eq] at hcl_sp
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmul := mul_le_mul_of_nonneg_left (hlog.trans (add_le_add hcl_sp le_rfl)) hm_pos.le
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      have hcast : ((m * lnClampNat144 m : Nat) : ℝ) / 16777216 = (m : ℝ) * ((lnClampNat144 m : ℝ) / 16777216) := by
        rw [Nat.cast_mul]; ring
      rw [hcast]; dsimp [u0]; linarith
  }
  obtain ⟨⟨ch, hch_ub, _, hch_c, hch_f0⟩, _⟩ := hprov g' hg'_pos hprof144
  exact ⟨scale, ChernoffProfile.toRM ch, Or.inr ⟨rfl, hsc_150⟩, hch_ub, hch_c, hch_f0⟩

/-- Parametric certificate bundle for 5-level `SlideDual-144` (`[21, 42, 68, 98, 124, 144]`),
decoupling `GenFPSlideRun` / `GenFPSlideDualMain` from generated certificate files. -/
structure FenchelCerts144 where
  nc1 : Nat
  nc2 : Nat
  nc3 : Nat
  nc4_of : Nat → Nat
  nc4_mono : ∀ {s1 s2}, s1 ≤ s2 → nc4_of s1 ≤ nc4_of s2
  nc5 : Nat
  prov1 : FPSlideDualCertProvider144 21 41 42 6059441 809523 nc1
  prov2 : FPSlideDualCertProvider144 42 67 68 6059441 809523 nc2
  prov3 : FPSlideDualCertProvider144 68 97 98 6059441 809523 nc3
  prov4 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 98 < s → s ≤ 124 →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfile144 s 98 123 6059441 809523 (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nc4_of s ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)
  prov5 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 124 < s → s ≤ 150 →
    (∀ j < s, 0 < gsRatio j) →
    FenchelADR.PolyProfile s 124 149 6059441 809523 83886080 FPSlideDualCut160.lnGb160Match FPSlideDualCut160.lnClamp160Match false (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nc5 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)

/-- Parent-window distance product `x * (w - x)` for `x ∈ [0, w]`. -/
def dWin (w x : Nat) : Nat := x * (w - x)

/-- Exact fuel bound `fuelOfD d` for `(954/1000)^fuel * (287/200)^d < 1` (`d ≥ 1`), `0` for `d = 0`. -/
def fuelOfD (d : Nat) : Nat := if d = 0 then 0 else 31 * ((d + 3) / 4)

theorem fuelOfD_mono {d1 d2 : Nat} (h : d1 ≤ d2) : fuelOfD d1 ≤ fuelOfD d2 := by
  unfold fuelOfD; split_ifs <;> omega

theorem dWin_mono_w {w1 w2 x : Nat} (hw : w1 ≤ w2) : dWin w1 x ≤ dWin w2 x := by
  unfold dWin; exact Nat.mul_le_mul_left x (by omega)

theorem ratio_fuelOfD_lt {d : Nat} (hd : 1 ≤ d) :
    ((954 : ℚ) / 1000) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d < 1 := by
  have hq : 0 < (d + 3) / 4 := by omega
  have h4 : d ≤ 4 * ((d + 3) / 4) := by omega
  have h1 := ratio_mul4_lt ((d + 3) / 4) 0 hq
  have h2 : ((287 : ℚ) / 200) ^ d ≤ ((287 : ℚ) / 200) ^ (4 * ((d + 3) / 4)) :=
    pow_le_pow_right₀ (by norm_num) h4
  have hnn : (0 : ℚ) ≤ ((954 : ℚ) / 1000) ^ (31 * ((d + 3) / 4)) := by positivity
  have heq : fuelOfD d = 31 * ((d + 3) / 4) + 0 := by unfold fuelOfD; simp [show d ≠ 0 by omega]
  rw [heq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hnn) h1

/-- Parent-window local 1-boundary lower bound on `[pLo, pHi) ⊆ [lo, hi)` (valid while parent stays clean). -/
theorem pWin_bD_local_bound {k lo hi pLo pHi m d : Nat} {Cg alpha : ℚ}
    {R_p R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hlo_pLo : lo ≤ pLo) (hpLo_m : pLo ≤ m) (hm_pHi : m ≤ pHi) (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k)
    (hd1 : 1 ≤ d) (hd : (m - pLo) * (pHi - m) ≤ d)
    (hpLo : PrefixSpanEqB R_p R pLo (by omega))
    (hpHi : PrefixSpanEqB R_p R pHi (by omega))
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD_min : ℚ,
      (954 : ℚ) ^ (fuelOfD d) * (bD (gramMat R) m : ℚ) < (1000 : ℚ) ^ (fuelOfD d) * bD_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_p Rf pLo (by omega) → PrefixSpanEqB R_p Rf pHi (by omega) →
        bD_min ≤ (bD (gramMat Rf) m : ℚ)) := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha287 : alpha ≤ 287 / 200 := hinv.halpha_le
  have ha_pos : (0 : ℚ) < alpha ^ d := pow_pos (by linarith) d
  have hpos_R : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by
    exact_mod_cast bD_gram_pos R hinv.hdet (by omega : m ≤ k)
  refine ⟨(bD (gramMat R) m : ℚ) / alpha ^ d, ?_, ?_⟩
  · have hrat := ratio_fuelOfD_lt hd1
    have h1000_pos : (0 : ℚ) < (1000 : ℚ) ^ (fuelOfD d) := by positivity
    rw [div_pow] at hrat
    have hmul_lt : (954 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d < (1000 : ℚ) ^ (fuelOfD d) := by
      have := mul_lt_mul_of_pos_right hrat h1000_pos
      have heq : (954 : ℚ) ^ (fuelOfD d) / (1000 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d * (1000 : ℚ) ^ (fuelOfD d) =
          (954 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d := by field_simp [h1000_pos.ne']
      linarith
    have ha_le : alpha ^ d ≤ ((287 : ℚ) / 200) ^ d := pow_le_pow_left₀ (by linarith) ha287 d
    have hstep1 : (954 : ℚ) ^ (fuelOfD d) * alpha ^ d < (1000 : ℚ) ^ (fuelOfD d) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_le (by positivity)) hmul_lt
    have hstep2 := mul_lt_mul_of_pos_right hstep1 (div_pos hpos_R ha_pos)
    have hL : (954 : ℚ) ^ (fuelOfD d) * alpha ^ d * ((bD (gramMat R) m : ℚ) / alpha ^ d) =
        (954 : ℚ) ^ (fuelOfD d) * (bD (gramMat R) m : ℚ) := by field_simp [ha_pos.ne']
    linarith
  · intro Rf hdetf hplof hphif
    have hlo := bD_block_local_lower hinv.hdet hdetf hpLo_m hm_pHi (by omega)
      (hpLo.symm.trans hplof) (hpHi.symm.trans hphif) ha1
      (fun j h1 h2 => hinv.hlov j (by omega) (by omega))
    have hpos_f : (0 : ℚ) < (bD (gramMat Rf) m : ℚ) := by
      exact_mod_cast bD_gram_pos Rf hdetf (by omega : m ≤ k)
    have hlo_d : (bD (gramMat R) m : ℚ) ≤ alpha ^ d * (bD (gramMat Rf) m : ℚ) :=
      hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 hd) hpos_f.le)
    rw [div_le_iff₀ ha_pos]; linarith

/-- Parent-window local 3-boundary lower bound on `[pLo, pHi) ⊆ [lo, hi)` (valid while parent stays clean). -/
theorem pWin_bD3_local_bound {k lo hi pLo pHi b1 b2 b3 d : Nat} {Cg alpha : ℚ}
    {R_p R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hlo_pLo : lo ≤ pLo) (hb1 : pLo ≤ b1 ∧ b1 ≤ pHi) (hb2 : pLo ≤ b2 ∧ b2 ≤ pHi) (hb3 : pLo ≤ b3 ∧ b3 ≤ pHi)
    (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k)
    (hd1 : 1 ≤ d) (hd : (b1 - pLo) * (pHi - b1) + (b2 - pLo) * (pHi - b2) + (b3 - pLo) * (pHi - b3) ≤ d)
    (hpLo : PrefixSpanEqB R_p R pLo (by omega))
    (hpHi : PrefixSpanEqB R_p R pHi (by omega))
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD3_min : ℚ,
      (954 : ℚ) ^ (fuelOfD d) * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) <
        (1000 : ℚ) ^ (fuelOfD d) * bD3_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_p Rf pLo (by omega) → PrefixSpanEqB R_p Rf pHi (by omega) →
        bD3_min ≤ ((bD (gramMat Rf) b1 * bD (gramMat Rf) b2 * bD (gramMat Rf) b3 : Int) : ℚ)) := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha287 : alpha ≤ 287 / 200 := hinv.halpha_le
  have ha_pos : (0 : ℚ) < alpha ^ d := pow_pos (by linarith) d
  have hp1 : (0 : ℚ) < (bD (gramMat R) b1 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hp2 : (0 : ℚ) < (bD (gramMat R) b2 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hp3 : (0 : ℚ) < (bD (gramMat R) b3 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hprod_pos : (0 : ℚ) < ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) := by
    push_cast; exact mul_pos (mul_pos hp1 hp2) hp3
  refine ⟨((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) / alpha ^ d, ?_, ?_⟩
  · have hrat := ratio_fuelOfD_lt hd1
    have h1000_pos : (0 : ℚ) < (1000 : ℚ) ^ (fuelOfD d) := by positivity
    rw [div_pow] at hrat
    have hmul_lt : (954 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d < (1000 : ℚ) ^ (fuelOfD d) := by
      have := mul_lt_mul_of_pos_right hrat h1000_pos
      have heq : (954 : ℚ) ^ (fuelOfD d) / (1000 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d * (1000 : ℚ) ^ (fuelOfD d) =
          (954 : ℚ) ^ (fuelOfD d) * ((287 : ℚ) / 200) ^ d := by field_simp [h1000_pos.ne']
      linarith
    have ha_le : alpha ^ d ≤ ((287 : ℚ) / 200) ^ d := pow_le_pow_left₀ (by linarith) ha287 d
    have hstep1 : (954 : ℚ) ^ (fuelOfD d) * alpha ^ d < (1000 : ℚ) ^ (fuelOfD d) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_le (by positivity)) hmul_lt
    have hstep2 := mul_lt_mul_of_pos_right hstep1 (div_pos hprod_pos ha_pos)
    have hL : (954 : ℚ) ^ (fuelOfD d) * alpha ^ d *
        (((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) / alpha ^ d) =
        (954 : ℚ) ^ (fuelOfD d) * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) := by
      field_simp [ha_pos.ne']
    linarith
  · intro Rf hdetf hplof hphif
    have hlo1 : ∀ m, pLo ≤ m → m ≤ pHi →
        (bD (gramMat R) m : ℚ) ≤ alpha ^ ((m - pLo) * (pHi - m)) * (bD (gramMat Rf) m : ℚ) := fun m h1 h2 =>
      bD_block_local_lower hinv.hdet hdetf h1 h2 (by omega)
        (hpLo.symm.trans hplof) (hpHi.symm.trans hphif) ha1
        (fun j hj1 hj2 => hinv.hlov j (by omega) (by omega))
    have hl1 := hlo1 b1 hb1.1 hb1.2
    have hl2 := hlo1 b2 hb2.1 hb2.2
    have hl3 := hlo1 b3 hb3.1 hb3.2
    have hf1 : (0 : ℚ) < (bD (gramMat Rf) b1 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    have hf2 : (0 : ℚ) < (bD (gramMat Rf) b2 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    have hf3 : (0 : ℚ) < (bD (gramMat Rf) b3 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    rw [div_le_iff₀ ha_pos]; push_cast
    have h12 := mul_le_mul hl1 hl2 hp2.le (by positivity)
    have h123 := mul_le_mul h12 hl3 hp3.le (by positivity)
    have hpow : alpha ^ ((b1 - pLo) * (pHi - b1)) * alpha ^ ((b2 - pLo) * (pHi - b2)) * alpha ^ ((b3 - pLo) * (pHi - b3)) ≤
        alpha ^ d := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ ha1 hd
    have heq : (alpha ^ ((b1 - pLo) * (pHi - b1)) * (bD (gramMat Rf) b1 : ℚ)) *
        (alpha ^ ((b2 - pLo) * (pHi - b2)) * (bD (gramMat Rf) b2 : ℚ)) *
        (alpha ^ ((b3 - pLo) * (pHi - b3)) * (bD (gramMat Rf) b3 : ℚ)) =
        (alpha ^ ((b1 - pLo) * (pHi - b1)) * alpha ^ ((b2 - pLo) * (pHi - b2)) * alpha ^ ((b3 - pLo) * (pHi - b3))) *
        ((bD (gramMat Rf) b1 : ℚ) * (bD (gramMat Rf) b2 : ℚ) * (bD (gramMat Rf) b3 : ℚ)) := by ring
    have hstep := mul_le_mul_of_nonneg_right hpow (mul_pos (mul_pos hf1 hf2) hf3).le
    linarith

theorem memPrefixSpanB_ext_of_rows_ge_sr {k hi m : Nat} {A B : Fin k → Fin k → Int}
    (hhi_m : hi ≤ m) (hm : m ≤ k)
    (hpref : ∀ v, memPrefixSpanB A hi (by omega) v → memPrefixSpanB B hi (by omega) v)
    (hrows_ge : ∀ r, hi ≤ r → (hr : r < k) → B ⟨r, hr⟩ = A ⟨r, hr⟩) :
    ∀ v, memPrefixSpanB A m hm v → memPrefixSpanB B m hm v := by
  intro v ⟨c, hc⟩
  let v_lo : Fin k → Int := fun col => ∑ t : Fin hi, c ⟨t.val, by omega⟩ * A ⟨t.val, by omega⟩ col
  obtain ⟨d, hd⟩ := hpref v_lo ⟨fun t => c ⟨t.val, by omega⟩, fun _ => rfl⟩
  refine ⟨fun t => if ht : t.val < hi then d ⟨t.val, ht⟩ else c t, fun col => ?_⟩
  rw [hc col, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin m => t.val < hi),
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin m => t.val < hi)]
  congr 1
  · have hA_lo : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < hi), c t * A ⟨t.val, by omega⟩ col = v_lo col := by
      dsimp only [v_lo]
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin hi))
        (fun _ _ => Finset.mem_univ _) (fun t1 _ t2 _ h => Fin.ext (Fin.mk.inj h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    have hB_lo : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < hi),
          (if ht : t.val < hi then d ⟨t.val, ht⟩ else c t) * B ⟨t.val, by omega⟩ col =
        ∑ u : Fin hi, d u * B ⟨u.val, by omega⟩ col := by
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin hi))
        (fun _ _ => Finset.mem_univ _) (fun t1 _ t2 _ h => Fin.ext (Fin.mk.inj h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun t ht => by have hlt := (Finset.mem_filter.mp ht).2; simp [hlt])
    rw [hA_lo, hB_lo, hd col]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hge : ¬ t.val < hi := (Finset.mem_filter.mp ht).2
    simp only [hge, ↓reduceDIte, congrFun (hrows_ge t.val (by omega) (by omega)) col]

theorem f0Snap_chain_k_sr {k sp lo hi : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → True))
    (hlo_hi : lo < hi) (hhi_k : hi ≤ k)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∀ r (hr : r < hi) t (hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * alpha ^ (t - r) * gsSqQ R t ht := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  have hC1 : 1 ≤ Cg := hinv.hC_ge
  have hC0 : 0 ≤ Cg := by linarith
  intro r hr t hrt ht
  by_cases hth : t < hi
  · have h1 := fp_gsSqQ_ratio_gap hinv hrt hth
    have hgf_r : 1 ≤ gapFac lo r Cg := by unfold gapFac; split_ifs; exact le_rfl; exact hC1
    have hgf_t : gapFac lo t Cg ≤ Cg := by unfold gapFac; split_ifs; exact hC1; exact le_rfl
    have hgs_r_nn : 0 ≤ gsSqQ R r (by omega) := (bStar_props R hinv.hdet r (by omega)).2.1.le
    have hgs_nn : 0 ≤ alpha ^ (t - r) * gsSqQ R t ht := mul_nonneg (pow_nonneg ha0 _) (bStar_props R hinv.hdet t ht).2.1.le
    calc gsSqQ R r (by omega)
        = 1 * gsSqQ R r (by omega) := (one_mul _).symm
      _ ≤ gapFac lo r Cg * gsSqQ R r (by omega) := mul_le_mul_of_nonneg_right hgf_r hgs_r_nn
      _ ≤ gapFac lo t Cg * alpha ^ (t - r) * gsSqQ R t ht := h1
      _ = gapFac lo t Cg * (alpha ^ (t - r) * gsSqQ R t ht) := mul_assoc _ _ _
      _ ≤ Cg * (alpha ^ (t - r) * gsSqQ R t ht) := mul_le_mul_of_nonneg_right hgf_t hgs_nn
      _ = Cg * alpha ^ (t - r) * gsSqQ R t ht := (mul_assoc _ _ _).symm
  · have hsp_pos : 0 < sp := by by_contra h0; have := hhi_def.1 (by omega); omega
    have hpref_ge : ∀ m, hi ≤ m → (hm : m ≤ k) → PrefixSpanEqB R_snap R m hm := fun m hhim hm v =>
      ⟨memPrefixSpanB_ext_of_rows_ge_sr hhim hm (fun w hw => (hsnap.hpref_hi w).mp hw) hsnap.hrows_ge v,
       memPrefixSpanB_ext_of_rows_ge_sr hhim hm (fun w hw => (hsnap.hpref_hi w).mpr hw)
         (fun idx hidx hidxk => (hsnap.hrows_ge idx hidx hidxk).symm) v⟩
    have hgs_t : gsSqQ R t ht = gsSqQ R_snap t ht := by
      rw [gsSqQ_eq_bD_div R hinv.hdet ht, gsSqQ_eq_bD_div R_snap hsnap.hdet0 ht,
          bD_eq_of_prefixSpanEqB hsnap.hdet0 (by omega) (hpref_ge t (by omega) (by omega)),
          bD_eq_of_prefixSpanEqB hsnap.hdet0 (by omega) (hpref_ge (t + 1) (by omega) (by omega))]
    have hchain_snap : ∀ a b, (hab : a ≤ b) → (hb : b < k) →
        gsSqQ R_snap a (by omega) ≤ alpha ^ (b - a) * gsSqQ R_snap b hb := by
      intro a b hab hb
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := ih (by omega) (by omega)
        have h2 := hsnap.hlll_snap hsp_pos (a + n) (by omega)
        have hidx : gsSqQ R_snap (a + n + 1) (by omega) = gsSqQ R_snap (a + (n + 1)) (by omega) := by congr 1
        calc gsSqQ R_snap a (by omega) ≤ alpha ^ n * gsSqQ R_snap (a + n) (by omega) := h1
          _ ≤ alpha ^ n * (alpha * gsSqQ R_snap (a + n + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg ha0 n)
          _ = alpha ^ (n + 1) * gsSqQ R_snap (a + (n + 1)) (by omega) := by rw [hidx, pow_succ]; ring
    by_cases hrlo : r < lo
    · have hbs_r : ∀ l (hl : l < lo), bStar R l (by omega) = bStar R_snap l (by omega) := by
        intro l
        induction l using Nat.strong_induction_on with
        | ind l ih =>
          intro hl; funext c
          conv_lhs => rw [bStar]
          conv_rhs => rw [bStar]
          dsimp only
          rw [congrFun (hsnap.hrows_lt l hl) c]; congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hbj := ih j.val j.isLt (by omega)
          have hdot : gsDot (fun c0 => (R ⟨l, by omega⟩ c0 : ℚ)) (bStar R j.val (by omega)) =
              gsDot (fun c0 => (R_snap ⟨l, by omega⟩ c0 : ℚ)) (bStar R_snap j.val (by omega)) := by
            unfold gsDot; exact Finset.sum_congr rfl fun c0 _ => by dsimp only; rw [congrFun (hsnap.hrows_lt l hl) c0, hbj]
          rw [hdot, hbj]
      have hgs_r : gsSqQ R r (by omega) = gsSqQ R_snap r (by omega) := by unfold gsSqQ; rw [hbs_r r hrlo]
      have hch := hchain_snap r t hrt ht
      have hnn : 0 ≤ alpha ^ (t - r) * gsSqQ R_snap t ht := mul_nonneg (pow_nonneg ha0 _) (bStar_props R_snap hsnap.hdet0 t ht).2.1.le
      rw [hgs_r, hgs_t]
      calc gsSqQ R_snap r (by omega) ≤ 1 * (alpha ^ (t - r) * gsSqQ R_snap t ht) := by simpa only [one_mul] using hch
        _ ≤ Cg * (alpha ^ (t - r) * gsSqQ R_snap t ht) := mul_le_mul_of_nonneg_right hC1 hnn
        _ = Cg * alpha ^ (t - r) * gsSqQ R_snap t ht := (mul_assoc _ _ _).symm
    · have hlo_r : lo ≤ r := by omega
      have h1 := fp_gsSqQ_ratio_no_cross hinv (l := r) (j := hi - 1) (by omega) (by omega) (Or.inr hlo_r)
      have hbD_hi : bD (gramMat R) hi = bD (gramMat R_snap) hi := bD_eq_of_prefixSpanEqB hsnap.hdet0 hhi_k hsnap.hpref_hi
      have hR_sm1_pos : (0 : ℚ) < (bD (gramMat R) (hi - 1) : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
      have hR0_sm1_pos : (0 : ℚ) < (bD (gramMat R_snap) (hi - 1) : ℚ) := by exact_mod_cast bD_gram_pos R_snap hsnap.hdet0 (by omega)
      have hR_st : (bD (gramMat R) (hi - 1) : ℚ) * gsSqQ R (hi - 1) (by omega) =
          (bD (gramMat R_snap) (hi - 1) : ℚ) * gsSqQ R_snap (hi - 1) (by omega) := by
        have hA := gsSqQ_eq_bD_div R hinv.hdet (by omega : hi - 1 < k)
        have hB := gsSqQ_eq_bD_div R_snap hsnap.hdet0 (by omega : hi - 1 < k)
        rw [show hi - 1 + 1 = hi by omega, hbD_hi] at hA
        rw [show hi - 1 + 1 = hi by omega] at hB
        rw [hA, hB]; field_simp [hR_sm1_pos.ne', hR0_sm1_pos.ne']
      have hlow := bD_block_local_lower hsnap.hdet0 hinv.hdet (m := hi - 1) (by omega) (by omega) hhi_k
        hsnap.hpref_lo hsnap.hpref_hi ha1 (fun j _ hj => hsnap.hlll_snap hsp_pos j (by omega))
      have hexp : (hi - 1 - lo) * (hi - (hi - 1)) = hi - (lo + 1) := by
        rw [show hi - (hi - 1) = 1 by omega, mul_one]; omega
      rw [hexp] at hlow
      have hCg_bd : (bD (gramMat R_snap) (hi - 1) : ℚ) ≤ Cg * (bD (gramMat R) (hi - 1) : ℚ) :=
        hlow.trans (mul_le_mul_of_nonneg_right (hsnap.hCg_pow hsp_pos) hR_sm1_pos.le)
      have hgs_top : gsSqQ R (hi - 1) (by omega) ≤ Cg * gsSqQ R_snap (hi - 1) (by omega) := by
        have hgs0_nn : 0 ≤ gsSqQ R_snap (hi - 1) (by omega) := (bStar_props R_snap hsnap.hdet0 (hi - 1) (by omega)).2.1.le
        have hmul : (bD (gramMat R) (hi - 1) : ℚ) * gsSqQ R (hi - 1) (by omega) ≤
            (bD (gramMat R) (hi - 1) : ℚ) * (Cg * gsSqQ R_snap (hi - 1) (by omega)) := by
          rw [hR_st]; have := mul_le_mul_of_nonneg_right hCg_bd hgs0_nn; linarith
        exact le_of_mul_le_mul_left hmul hR_sm1_pos
      have hch_t := hchain_snap (hi - 1) t (by omega) ht
      rw [hgs_t]
      calc gsSqQ R r (by omega)
          ≤ alpha ^ (hi - 1 - r) * gsSqQ R (hi - 1) (by omega) := h1
        _ ≤ alpha ^ (hi - 1 - r) * (Cg * gsSqQ R_snap (hi - 1) (by omega)) :=
            mul_le_mul_of_nonneg_left hgs_top (pow_nonneg ha0 _)
        _ ≤ alpha ^ (hi - 1 - r) * (Cg * (alpha ^ (t - (hi - 1)) * gsSqQ R_snap t ht)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch_t hC0) (pow_nonneg ha0 _)
        _ = Cg * (alpha ^ (hi - 1 - r) * alpha ^ (t - (hi - 1))) * gsSqQ R_snap t ht := by ring
        _ = Cg * alpha ^ (t - r) * gsSqQ R_snap t ht := by
            rw [← pow_add, show hi - 1 - r + (t - (hi - 1)) = t - r by omega]

/-- Fixed-point Tail-Trim comparison (`999 * D[pivot] ≤ 1000 * D[j]`) implies `(9989/10000) * gsSqR pivot ≤ gsSqR j`. -/
theorem trim_cmp_ge_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hi : i < k) (hj : j < k)
    (hei : (9999999 / 10000000 : ℝ) * (gsSqQ R i hi : ℝ) ≤ (D i : ℝ) / (2 : ℝ) ^ FP_P)
    (hej : (D j : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R j hj : ℝ))
    (hge : 999 * D i ≤ 1000 * D j) :
    (9989 / 10000 : ℝ) * gsSqR R i ≤ gsSqR R j := by
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
  obtain ⟨S, hS_eq⟩ : ∃ v : ℝ, v = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  rw [← hS_eq] at hei hej h2P_pos
  clear hS_eq
  have hgeR : (999 : ℝ) * ((D i : ℝ) / S) ≤ (1000 : ℝ) * ((D j : ℝ) / S) := by
    have h1 : (999 : ℝ) * (D i : ℝ) ≤ (1000 : ℝ) * (D j : ℝ) := by exact_mod_cast hge
    have h2 := div_le_div_of_nonneg_right h1 h2P_pos.le
    simpa only [mul_div_assoc] using h2
  rw [gsSqR_eq R hi, gsSqR_eq R hj]
  have hgi : (0 : ℝ) < (gsSqQ R i hi : ℝ) := by exact_mod_cast (bStar_props R hdet i hi).2.1
  have hgj : (0 : ℝ) < (gsSqQ R j hj : ℝ) := by exact_mod_cast (bStar_props R hdet j hj).2.1
  nlinarith

/-- Fixed-point Tail-Trim break (`1000 * D[j] < 999 * D[pivot]`) implies `gsSqR j ≤ gsSqR pivot`. -/
theorem trim_cmp_lt_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hi : i < k) (hj : j < k)
    (hei : (D i : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R i hi : ℝ))
    (hej : (9999999 / 10000000 : ℝ) * (gsSqQ R j hj : ℝ) ≤ (D j : ℝ) / (2 : ℝ) ^ FP_P)
    (hlt : 1000 * D j < 999 * D i) :
    gsSqR R j ≤ gsSqR R i := by
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
  obtain ⟨S, hS_eq⟩ : ∃ v : ℝ, v = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  rw [← hS_eq] at hei hej h2P_pos
  clear hS_eq
  have hltR : (1000 : ℝ) * ((D j : ℝ) / S) < (999 : ℝ) * ((D i : ℝ) / S) := by
    have h1 : (1000 : ℝ) * (D j : ℝ) < (999 : ℝ) * (D i : ℝ) := by exact_mod_cast hlt
    have h2 := div_lt_div_of_pos_right h1 h2P_pos
    simpa only [mul_div_assoc] using h2
  rw [gsSqR_eq R hi, gsSqR_eq R hj]
  have hgi : (0 : ℝ) < (gsSqQ R i hi : ℝ) := by exact_mod_cast (bStar_props R hdet i hi).2.1
  have hgj : (0 : ℝ) < (gsSqQ R j hj : ℝ) := by exact_mod_cast (bStar_props R hdet j hj).2.1
  nlinarith

/-- Strict product drop on `bD[b1] * bD[b2] * bD[b3]` when all 3 are non-increasing and one drops `< 954/1000`. -/
theorem bD_triple_drop {k b1 b2 b3 : Nat} {R R' : Fin k → Fin k → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k)
    (hle1 : bD (gramMat R') b1 ≤ bD (gramMat R) b1)
    (hle2 : bD (gramMat R') b2 ≤ bD (gramMat R) b2)
    (hle3 : bD (gramMat R') b3 ≤ bD (gramMat R) b3)
    (hdrop : (1000 : Int) * bD (gramMat R') b1 < (954 : Int) * bD (gramMat R) b1 ∨
             (1000 : Int) * bD (gramMat R') b2 < (954 : Int) * bD (gramMat R) b2 ∨
             (1000 : Int) * bD (gramMat R') b3 < (954 : Int) * bD (gramMat R) b3) :
    (1000 : Int) * (bD (gramMat R') b1 * bD (gramMat R') b2 * bD (gramMat R') b3) <
      (954 : Int) * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
  have hp1 := bD_gram_pos R hdet hb1; have hp2 := bD_gram_pos R hdet hb2; have hp3 := bD_gram_pos R hdet hb3
  have hp1' := bD_gram_pos R' hdet' hb1; have hp2' := bD_gram_pos R' hdet' hb2; have hp3' := bD_gram_pos R' hdet' hb3
  rcases hdrop with hd1 | hd2 | hd3
  · have h23 : bD (gramMat R') b2 * bD (gramMat R') b3 ≤ bD (gramMat R) b2 * bD (gramMat R) b3 :=
      mul_le_mul hle2 hle3 hp3'.le hp2.le
    have h1 : (1000 * bD (gramMat R') b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) <
        (954 * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd1 (mul_pos hp2' hp3')
    have h2 : (954 * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) ≤
        (954 * bD (gramMat R) b1) * (bD (gramMat R) b2 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h23 (by linarith)
    linarith
  · have h13 : bD (gramMat R') b1 * bD (gramMat R') b3 ≤ bD (gramMat R) b1 * bD (gramMat R) b3 :=
      mul_le_mul hle1 hle3 hp3'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) <
        (954 * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd2 (mul_pos hp1' hp3')
    have h2 : (954 * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) ≤
        (954 * bD (gramMat R) b2) * (bD (gramMat R) b1 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h13 (by linarith)
    linarith
  · have h12 : bD (gramMat R') b1 * bD (gramMat R') b2 ≤ bD (gramMat R) b1 * bD (gramMat R) b2 :=
      mul_le_mul hle1 hle2 hp2'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) <
        (954 * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) :=
      mul_lt_mul_of_pos_right hd3 (mul_pos hp1' hp2')
    have h2 : (954 * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) ≤
        (954 * bD (gramMat R) b3) * (bD (gramMat R) b1 * bD (gramMat R) b2) :=
      mul_le_mul_of_nonneg_left h12 (by linarith)
    linarith

theorem pow954_step_q {rem : Nat} {x y : Int} {bmin : ℚ}
    (hpow : (954 : ℚ) ^ (rem + 1) * (x : ℚ) < (1000 : ℚ) ^ (rem + 1) * bmin)
    (hdrop : (1000 : Int) * y < (954 : Int) * x) :
    (954 : ℚ) ^ rem * (y : ℚ) < (1000 : ℚ) ^ rem * bmin := by
  have hdropQ : (1000 : ℚ) * (y : ℚ) < (954 : ℚ) * (x : ℚ) := by exact_mod_cast hdrop
  have hmul := mul_lt_mul_of_pos_left hdropQ (by positivity : (0 : ℚ) < (954 : ℚ) ^ rem)
  have hL : (954 : ℚ) ^ rem * ((1000 : ℚ) * (y : ℚ)) = (1000 : ℚ) * ((954 : ℚ) ^ rem * (y : ℚ)) := by ring
  have hR : (954 : ℚ) ^ rem * ((954 : ℚ) * (x : ℚ)) = (954 : ℚ) ^ (rem + 1) * (x : ℚ) := by rw [pow_succ]; ring
  have h1000 : (1000 : ℚ) ^ (rem + 1) * bmin = (1000 : ℚ) * ((1000 : ℚ) ^ rem * bmin) := by rw [pow_succ']; ring
  linarith

theorem pow954_mono_q {rem : Nat} {x y : Int} {bmin : ℚ}
    (hpow : (954 : ℚ) ^ rem * (x : ℚ) < (1000 : ℚ) ^ rem * bmin)
    (hle : y ≤ x) :
    (954 : ℚ) ^ rem * (y : ℚ) < (1000 : ℚ) ^ rem * bmin := by
  have hleQ : (y : ℚ) ≤ (x : ℚ) := by exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_left hleQ (by positivity : (0 : ℚ) ≤ (954 : ℚ) ^ rem)
  linarith

-- =====================================================================
-- 2. `SlideRunMod`, `FrameHdr`, `cyLoopSum` & Exact 5-Level Cycle Tree
-- =====================================================================

/-- Memory modified by `fp_slide_run` invoked at stack depth `sp` (`sp < 5`). -/
def SlideRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  DirectRunMod dlay addr ∨
  addr = dlay.db + 192 ∨
  (∃ slot : Nat, sp ≤ slot ∧ slot < 5 ∧ InRange addr (dlay.frameAddr slot) (dlay.frameAddr slot + 80))

theorem directStepMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectStepMod dlay addr) : SlideRunMod dlay sp addr :=
  Or.inl (Or.inl h)

theorem directRunMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectRunMod dlay addr) : SlideRunMod dlay sp addr :=
  Or.inl h

theorem slideRunMod_mono_sp {regions : MemoryRegions} {k inL outL sp₁ sp₂ : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hle : sp₁ ≤ sp₂) {addr : Nat}
    (h : SlideRunMod dlay sp₂ addr) : SlideRunMod dlay sp₁ addr := by
  rcases h with h | h | ⟨slot, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨slot, le_trans hle h1, h2, h3⟩)

theorem slideRunMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : SlideRunMod dlay sp addr) : SDLoopMod dlay addr := by
  have h1 : dlay.db + 656 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
      FPSlideDualLayout.uBase]; omega
  rcases h with h | rfl | ⟨slot, _, h2, h3⟩
  · exact directRunMod_to_sdLoopMod dlay h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · unfold InRange FPSlideDualLayout.frameAddr at h3
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem not_slideRunMod_db8 {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ SlideRunMod dlay sp (dlay.db + 8) := by
  rintro ((hds | h232 | h240) | h192 | ⟨sl, _, _, hrg⟩)
  · exact not_directStepMod_db8 dlay hds
  · omega
  · omega
  · omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

theorem not_slideRunMod_db16 {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ SlideRunMod dlay sp (dlay.db + 16) := by
  rintro ((hds | h232 | h240) | h192 | ⟨sl, _, _, hrg⟩)
  · exact not_directStepMod_db16 dlay hds
  · omega
  · omega
  · omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

theorem not_slideRunMod_frame_nonDirty {regions : MemoryRegions} {k inL outL sp slot off : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsl : slot < sp) (hsl5 : slot < 5) (hoff : off < 64) :
    ¬ SlideRunMod dlay sp (dlay.frameAddr slot + off) := by
  rintro (h | h | ⟨sl', hsl', _, hrg⟩)
  · rcases h with hds | h232 | h240
    · exact not_directStepMod_ctrl dlay
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold InRange FPSlideDualLayout.frameAddr; omega)
        (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h|h|h|h) <;> omega) hds
    · unfold FPSlideDualLayout.frameAddr at h232; omega
    · unfold FPSlideDualLayout.frameAddr at h240; omega
  · unfold FPSlideDualLayout.frameAddr at h; omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

/-- Static header words stored in frame `slot` (`fp[0..48]`). -/
structure FrameHdr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (slot ret mode base stop b1 cut rep : Nat) (s : State) : Prop where
  hret : rdW s (dlay.frameAddr slot + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  hmode : rdW s (dlay.frameAddr slot + 8) = BitVec.ofNat 64 mode
  hbase : rdW s (dlay.frameAddr slot + 16) = BitVec.ofNat 64 base
  hstop : rdW s (dlay.frameAddr slot + 24) = BitVec.ofNat 64 stop
  hb1 : rdW s (dlay.frameAddr slot + 32) = BitVec.ofNat 64 b1
  hcut : rdW s (dlay.frameAddr slot + 40) = BitVec.ofNat 64 cut
  hrep : rdW s (dlay.frameAddr slot + 48) = BitVec.ofNat 64 rep

theorem FrameHdr.of_memExcept_slide {regions : MemoryRegions} {k inL outL sp slot ret mode base stop b1 cut rep : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hsl : slot < sp) (hsl5 : slot < 5)
    (hhdr : FrameHdr dlay slot ret mode base stop b1 cut rep s)
    (hmem : MemExcept s s' (SlideRunMod dlay sp)) :
    FrameHdr dlay slot ret mode base stop b1 cut rep s' := by
  have hlt := dlay.db_lt_pow64
  have hkeep : ∀ off < 64, rdW s' (dlay.frameAddr slot + off) = rdW s (dlay.frameAddr slot + off) := fun off hoff =>
    hmem _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay hsl hsl5 hoff)
  exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
         (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
         (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
         (hkeep 48 (by decide)).trans hhdr.hrep⟩

theorem FrameHdr.of_mem_eq {regions : MemoryRegions} {k inL outL slot ret mode base stop b1 cut rep : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hhdr : FrameHdr dlay slot ret mode base stop b1 cut rep s) (hm : s'.mem = s.mem) :
    FrameHdr dlay slot ret mode base stop b1 cut rep s' :=
  ⟨(rdW_of_mem_eq hm _).trans hhdr.hret, (rdW_of_mem_eq hm _).trans hhdr.hmode,
   (rdW_of_mem_eq hm _).trans hhdr.hbase, (rdW_of_mem_eq hm _).trans hhdr.hstop,
   (rdW_of_mem_eq hm _).trans hhdr.hb1, (rdW_of_mem_eq hm _).trans hhdr.hcut,
   (rdW_of_mem_eq hm _).trans hhdr.hrep⟩

/-- Cycle budget for Tail-Trim (`lbl_sd_trim_p` or `lbl_sd_trim_d`) over `≤ maxS` steps. -/
def cySDTrim (maxS : Nat) : Nat :=
  40 + maxS * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))

/-- Cycle budget for ONE complete `Trim + Final` phase (excluding inner passes). -/
def cySDTail (k maxS maxSwaps BuP BuD nodeCapFinal : Nat) : Nat :=
  60 + cySDTrim maxS + cyDirectStep k maxS maxSwaps BuP BuD nodeCapFinal

/-- Exact per-size loop cycle sum for `P1` / `P2` calls of sizes `q = 2 .. rem + 1`. -/
def cyLoopSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | rem' + 1, cyAt => (75 + cyAt (rem' + 2)) + cyLoopSum rem' cyAt

theorem cyLoopSum_mono_rem {r1 r2 : Nat} {cyAt : Nat → Nat} (h : r1 ≤ r2) :
    cyLoopSum r1 cyAt ≤ cyLoopSum r2 cyAt := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    change cyLoopSum r1 cyAt ≤ (75 + cyAt (m + 2)) + cyLoopSum m cyAt
    omega

theorem cyLoopSum_single_le (rem' : Nat) (cyAt : Nat → Nat) :
    75 + cyAt (rem' + 2) ≤ cyLoopSum (rem' + 1) cyAt := by
  unfold cyLoopSum; omega

/-- Parent-window `d3` upper bound for `P1` child (`q ∈ [2, w]`, child cut `b1c`). -/
def d3P1 (w b1c q : Nat) : Nat := dWin w (q - b1c) + dWin w q

/-- Parent-window `d3` upper bound for `P2` child (`q ∈ [2, b1]`, window width `w`, child cut `b1c`). -/
def d3InCut (w b1c q : Nat) : Nat := dWin w 1 + dWin w (q + 1 - b1c) + dWin w (q + 1)

/-- Level-0 (`s ≤ 21`, `rep ∈ {0, 1}`): `lbl_fp_slide_run` jumps to `lbl_fp_direct_run`. -/
def cySlideLvl0 (k q maxSwaps BuP BuD fuel1 nodeCap rep : Nat) : Nat :=
  10 + cyDirectRun k q maxSwaps BuP BuD fuel1 nodeCap rep

/-- Clean Level-0 child call (`s ≤ 21, rep = 1`) using `fuel1Mid`. -/
def cyL0Clean (k maxSwaps BuP BuD nodeCapLLL21 : Nat) : Nat :=
  cySlideLvl0 k 21 maxSwaps BuP BuD fuel1Mid nodeCapLLL21 1

/-- Clean unit cost for one outer iteration of a child frame (`d3` parent-window inner passes + `Trim + Final`). -/
def cyOneClean (cyPass cyTail d3 : Nat) : Nat :=
  50 + (fuelOfD d3 + 1) * cyPass + cyTail

/-- Clean child frame cost (`sp ≥ 1, rep = 1`, dispatch + push + `fuelOfD d1 + 1` outer iters + pop). -/
def cyCleanFrame (cyPass cyTail d1 d3 : Nat) : Nat :=
  140 + (fuelOfD d1 + 1) * cyOneClean cyPass cyTail d3

/-- Level-1 (`b1 = 21, maxS = 42`): children are L0 (`deltaB = 0`). -/
def cyPassL1 (k maxSwaps BuP BuD nodeCapLLL21 : Nat) : Nat :=
  let c0 := cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  220 + (75 + c0) + cyLoopSum 20 (fun _ => c0) + cyLoopSum 20 (fun _ => c0) +
    cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_22

def deltaBL1 (k maxSwaps BuP BuD nodeCapLLL21 : Nat) : Nat :=
  (fuel3Mid + 1) * cyPassL1 k maxSwaps BuP BuD nodeCapLLL21

def cyTailL1 (k maxSwaps BuP BuD nc1 : Nat) : Nat :=
  cySDTail k 42 maxSwaps BuP BuD nc1

def cyCleanL1 (k maxSwaps BuP BuD nodeCapLLL21 nc1 d1 d3 : Nat) : Nat :=
  cyCleanFrame (cyPassL1 k maxSwaps BuP BuD nodeCapLLL21) (cyTailL1 k maxSwaps BuP BuD nc1) d1 d3

/-- Level-2 (`b1 = 42, maxS = 68`): children are L0 (`≤21`) and L1 (`22..42`). -/
def cyP1AtL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 26 (q - 1)) (d3P1 26 21 q)

def cyP2AtL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else if q < 42 then cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 42 q) (d3InCut 42 21 q)
  else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 0 (d3InCut 68 21 42)

def cyPassL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) : Nat :=
  220 + (75 + cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 42 1) (dWin 42 21)) +
    cyLoopSum 25 (cyP1AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
    cyLoopSum 41 (cyP2AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
    cyDirectStep k 68 maxSwaps BuP BuD nodeCapP3_27 +
    deltaBL1 k maxSwaps BuP BuD nodeCapLLL21

def deltaBL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) : Nat :=
  (fuel3Mid + 1) * cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1

def cyTailL2 (k maxSwaps BuP BuD nc2 : Nat) : Nat :=
  cySDTail k 68 maxSwaps BuP BuD nc2

def cyCleanL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 d1 d3 : Nat) : Nat :=
  cyCleanFrame (cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) (cyTailL2 k maxSwaps BuP BuD nc2) d1 d3

/-- Level-3 (`b1 = 68, maxS = 98`): children are L0 (`≤21`), L1 (`22..42`), L2 (`43..68`). -/
def cyP1AtL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 30 (q - 1)) (d3P1 30 21 q)

def cyP2AtL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else if q ≤ 42 then cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 68 q) (d3InCut 68 21 q)
  else if q < 68 then cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 68 q) (d3InCut 68 42 q)
  else cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 0 (d3InCut 98 42 68)

def cyPassL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) : Nat :=
  220 + (75 + cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 68 1) (dWin 68 42)) +
    cyLoopSum 29 (cyP1AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
    cyLoopSum 67 (cyP2AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) +
    cyDirectStep k 98 maxSwaps BuP BuD nodeCapP3_31 +
    max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21) (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1)

def deltaBL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) : Nat :=
  (fuel3Mid + 1) * cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2

def cyTailL3 (k maxSwaps BuP BuD nc3 : Nat) : Nat :=
  cySDTail k 98 maxSwaps BuP BuD nc3

def cyCleanL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 d1 d3 : Nat) : Nat :=
  cyCleanFrame (cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) (cyTailL3 k maxSwaps BuP BuD nc3) d1 d3

/-- Level-4 (`b1 = 98, maxS = 124`): children are L0..L3, tail uses per-`s` `nc4_of s`. -/
def cyP1AtL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 26 (q - 1)) (d3P1 26 21 q)

def cyP2AtL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else if q ≤ 42 then cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 98 q) (d3InCut 98 21 q)
  else if q ≤ 68 then cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 98 q) (d3InCut 98 42 q)
  else if q < 98 then cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 (dWin 98 q) (d3InCut 98 68 q)
  else cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 0 (d3InCut 124 68 98)

def cyPassL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) : Nat :=
  220 + (75 + cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 (dWin 98 1) (dWin 98 68)) +
    cyLoopSum 25 (cyP1AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
    cyLoopSum 97 (cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) +
    cyDirectStep k 124 maxSwaps BuP BuD nodeCapP3_27 +
    max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
      (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2))

def deltaBL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) : Nat :=
  (fuel3Mid + 1) * cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3

def cyTailL4 (k maxSwaps BuP BuD : Nat) (nc4_of : Nat → Nat) (s : Nat) : Nat :=
  cySDTail k s maxSwaps BuP BuD (nc4_of s)

def cyOneCleanL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (s d3 : Nat) : Nat :=
  cyOneClean (cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) (cyTailL4 k maxSwaps BuP BuD nc4_of s) d3

def cyCleanL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (s d1 d3 : Nat) : Nat :=
  cyCleanFrame (cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) (cyTailL4 k maxSwaps BuP BuD nc4_of s) d1 d3

/-- Level-5 (`b1 = 124, maxS = 144`, `sp = 0, rep = 0`): cross-pass `P0` amortization! -/
def cyP0UnitL5 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) : Nat :=
  cyOneCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of 124 (dWin 124 98)

def cyP2AtL5 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else if q ≤ 42 then cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 124 q) (d3InCut 124 21 q)
  else if q ≤ 68 then cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 124 q) (d3InCut 124 42 q)
  else if q ≤ 98 then cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 (dWin 124 q) (d3InCut 124 68 q)
  else if q < 124 then cyCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of q (dWin 124 q) (d3InCut 124 98 q)
  else cyCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of 124 0 (d3InCut 150 98 124)

def cyP1AtL5 (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) (q : Nat) : Nat :=
  if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
  else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 27 q) (d3InCut 27 21 q)

def cyPassL5 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) : Nat :=
  220 + (75 + (140 + cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of)) +
    cyLoopSum 25 (cyP1AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
    cyLoopSum 123 (cyP2AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of) +
    cyDirectStep k 150 maxSwaps BuP BuD nodeCapP3_27 +
    max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
      (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1)
        (max (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) (deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3)))

/-- Top-level (`sp = 0, rep = 0`) cycle bounds for all 5 recursive levels (`L1..L5`)! -/
def cySlideTopL1 (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) : Nat :=
  160 + (fuelOfD (21 * 21) + 1) * cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 + cyTailL1 k maxSwaps BuP BuD nc1

def cySlideTopL2 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) : Nat :=
  160 + (fuelOfD (42 * 26) + 1) * cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 + cyTailL2 k maxSwaps BuP BuD nc2

def cySlideTopL3 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) : Nat :=
  160 + (fuelOfD (68 * 30) + 1) * cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 + cyTailL3 k maxSwaps BuP BuD nc3

def cySlideTopL4 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) : Nat :=
  160 + (fuelOfD (98 * 26) + 1) * cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 +
    cyTailL4 k maxSwaps BuP BuD nc4_of 124

def cySlideTopL5 (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (nc5 : Nat) : Nat :=
  160 + (fuelOfD (124 * 26) + 1) * cyPassL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of +
    fuel1Edge * cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of +
    cySDTail k 150 maxSwaps BuP BuD nc5

theorem cyDirectStep_mono_q {k q₁ q₂ maxSwaps BuP BuD nc : Nat} (h : q₁ ≤ q₂) :
    cyDirectStep k q₁ maxSwaps BuP BuD nc ≤ cyDirectStep k q₂ maxSwaps BuP BuD nc := by
  have h1 : cyEn128Chernoff q₁ (fpNodeUB nc) ≤ cyEn128Chernoff q₂ (fpNodeUB nc) :=
    cyEn128Chernoff_mono h le_rfl
  have h2 : cyEuclidPrimal128 k q₁ BuP ≤ cyEuclidPrimal128 k q₂ BuP := by
    unfold cyEuclidPrimal128
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) 90) (Nat.mul_le_mul_right _ h)
  have h3 : cyEuclidDual k q₁ BuD ≤ cyEuclidDual k q₂ BuD := by
    unfold cyEuclidDual cyEuclidDualRound
    have hr : 66 + 15 * q₁ + q₁ * cyEuclidDualRedStep k ≤ 66 + 15 * q₂ + q₂ * cyEuclidDualRedStep k :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 15 h) 66) (Nat.mul_le_mul_right _ h)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 26 h) 100) _)
      (Nat.mul_le_mul_left BuD hr)
  have h4 : cyDualSetup q₁ ≤ cyDualSetup q₂ := by
    unfold cyDualSetup cyDualSetupJ
    have hj : 165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₁ * cyDualSetupT ≤
        165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₂ * cyDualSetupT :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul h hj) 70)) 120)
      (Nat.mul_le_mul_right _ h)
  have h5 : cyWrapLoc q₁ ≤ cyWrapLoc q₂ := by
    unfold cyWrapLoc
    have hm : q₁ * q₁ ≤ q₂ * q₂ := Nat.mul_le_mul h h
    have hm40 : 40 * q₁ * q₁ ≤ 40 * q₂ * q₂ := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 40 hm
    omega
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right h5 20) _) h1) h2) _)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h4 _) (Nat.add_le_add_right h5 20)) h1) h3) _)

theorem cyDirectStep_mono_nc {k q maxSwaps BuP BuD nc₁ nc₂ : Nat} (h : nc₁ ≤ nc₂) :
    cyDirectStep k q maxSwaps BuP BuD nc₁ ≤ cyDirectStep k q maxSwaps BuP BuD nc₂ := by
  have hfp : fpNodeUB nc₁ ≤ fpNodeUB nc₂ := by
    unfold fpNodeUB; exact Nat.div_le_div_right (by omega)
  have h1 : cyEn128Chernoff q (fpNodeUB nc₁) ≤ cyEn128Chernoff q (fpNodeUB nc₂) :=
    cyEn128Chernoff_mono le_rfl hfp
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) _)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) _)

theorem cyDirectRun_mono_q {k q₁ q₂ maxSwaps BuP BuD fuel1 nc rep : Nat} (h : q₁ ≤ q₂) :
    cyDirectRun k q₁ maxSwaps BuP BuD fuel1 nc rep ≤ cyDirectRun k q₂ maxSwaps BuP BuD fuel1 nc rep := by
  have h1 := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nc) h
  unfold cyDirectRun
  split_ifs
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) _


-- =====================================================================
-- 2b. Equation Lemmas, `@[irreducible]` Barrier & `O(1)` Cycle Helpers
-- =====================================================================

theorem cyLoopSum_zero (cyAt : Nat → Nat) : cyLoopSum 0 cyAt = 0 := rfl

theorem cyLoopSum_succ (rem' : Nat) (cyAt : Nat → Nat) :
    cyLoopSum (rem' + 1) cyAt = (75 + cyAt (rem' + 2)) + cyLoopSum rem' cyAt := rfl

theorem cyLoopSum_congr_n {n1 n2 : Nat} (h : n1 = n2) (f : Nat → Nat) :
    cyLoopSum n1 f = cyLoopSum n2 f := congrArg (fun n => cyLoopSum n f) h

theorem cyOneClean_eq (cyPass cyTail d3 : Nat) :
    cyOneClean cyPass cyTail d3 = 50 + (fuelOfD d3 + 1) * cyPass + cyTail := rfl

theorem cyCleanFrame_eq (cyPass cyTail d1 d3 : Nat) :
    cyCleanFrame cyPass cyTail d1 d3 = 140 + (fuelOfD d1 + 1) * cyOneClean cyPass cyTail d3 := rfl

theorem cyCleanFrame_mono {cyPass cyTail d1a d1b d3a d3b : Nat} (h1 : d1a ≤ d1b) (h3 : d3a ≤ d3b) :
    cyCleanFrame cyPass cyTail d1a d3a ≤ cyCleanFrame cyPass cyTail d1b d3b := by
  have hf1 := fuelOfD_mono h1; have hf3 := fuelOfD_mono h3
  have ho : cyOneClean cyPass cyTail d3a ≤ cyOneClean cyPass cyTail d3b := by
    unfold cyOneClean; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right cyPass (by omega)) 50) cyTail
  unfold cyCleanFrame
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) ho) 140

theorem cyPassL1_eq (k maxSwaps BuP BuD nodeCapLLL21 : Nat) :
    cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 =
      220 + (75 + cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
        cyLoopSum 20 (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
        cyLoopSum 20 (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
        cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_22 := rfl

theorem deltaBL1_eq (k maxSwaps BuP BuD nodeCapLLL21 : Nat) :
    deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 =
      (fuel3Mid + 1) * cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 := rfl

theorem cyTailL1_eq (k maxSwaps BuP BuD nc1 : Nat) :
    cyTailL1 k maxSwaps BuP BuD nc1 = cySDTail k 42 maxSwaps BuP BuD nc1 := rfl

theorem cyCleanL1_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 d1 d3 : Nat) :
    cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 d1 d3 =
      cyCleanFrame (cyPassL1 k maxSwaps BuP BuD nodeCapLLL21) (cyTailL1 k maxSwaps BuP BuD nc1) d1 d3 := rfl

theorem cyPassL2_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) :
    cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 =
      220 + (75 + cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 42 1) (dWin 42 21)) +
        cyLoopSum 25 (cyP1AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
        cyLoopSum 41 (cyP2AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
        cyDirectStep k 68 maxSwaps BuP BuD nodeCapP3_27 +
        deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 := rfl

theorem deltaBL2_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) :
    deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 =
      (fuel3Mid + 1) * cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 := rfl

theorem cyTailL2_eq (k maxSwaps BuP BuD nc2 : Nat) :
    cyTailL2 k maxSwaps BuP BuD nc2 = cySDTail k 68 maxSwaps BuP BuD nc2 := rfl

theorem cyCleanL2_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 d1 d3 : Nat) :
    cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 d1 d3 =
      cyCleanFrame (cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) (cyTailL2 k maxSwaps BuP BuD nc2) d1 d3 := rfl

theorem cyPassL3_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) :
    cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 =
      220 + (75 + cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 68 1) (dWin 68 42)) +
        cyLoopSum 29 (cyP1AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
        cyLoopSum 67 (cyP2AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) +
        cyDirectStep k 98 maxSwaps BuP BuD nodeCapP3_31 +
        max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21) (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) := rfl

theorem deltaBL3_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) :
    deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 =
      (fuel3Mid + 1) * cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 := rfl

theorem cyTailL3_eq (k maxSwaps BuP BuD nc3 : Nat) :
    cyTailL3 k maxSwaps BuP BuD nc3 = cySDTail k 98 maxSwaps BuP BuD nc3 := rfl

theorem cyCleanL3_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 d1 d3 : Nat) :
    cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 d1 d3 =
      cyCleanFrame (cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) (cyTailL3 k maxSwaps BuP BuD nc3) d1 d3 := rfl

theorem cyPassL4_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) :
    cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 =
      220 + (75 + cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 (dWin 98 1) (dWin 98 68)) +
        cyLoopSum 25 (cyP1AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
        cyLoopSum 97 (cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) +
        cyDirectStep k 124 maxSwaps BuP BuD nodeCapP3_27 +
        max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
          (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2)) := rfl

theorem deltaBL4_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) :
    deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 =
      (fuel3Mid + 1) * cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 := rfl

theorem cyTailL4_eq (k maxSwaps BuP BuD : Nat) (nc4_of : Nat → Nat) (s : Nat) :
    cyTailL4 k maxSwaps BuP BuD nc4_of s = cySDTail k s maxSwaps BuP BuD (nc4_of s) := rfl

theorem cyOneCleanL4_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (s d3 : Nat) :
    cyOneCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of s d3 =
      cyOneClean (cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) (cyTailL4 k maxSwaps BuP BuD nc4_of s) d3 := rfl

theorem cyCleanL4_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (s d1 d3 : Nat) :
    cyCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of s d1 d3 =
      cyCleanFrame (cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) (cyTailL4 k maxSwaps BuP BuD nc4_of s) d1 d3 := rfl

theorem cyP0UnitL5_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) :
    cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of =
      cyOneCleanL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of 124 (dWin 124 98) := rfl

theorem cyPassL5_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) :
    cyPassL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of =
      220 + (75 + (140 + cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of)) +
        cyLoopSum 25 (cyP1AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
        cyLoopSum 123 (cyP2AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of) +
        cyDirectStep k 150 maxSwaps BuP BuD nodeCapP3_27 +
        max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
          (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1)
            (max (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) (deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3))) := rfl

theorem cySlideTopL1_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) :
    cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 =
      160 + (fuelOfD (21 * 21) + 1) * cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 + cyTailL1 k maxSwaps BuP BuD nc1 := rfl

theorem cySlideTopL2_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) :
    cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 =
      160 + (fuelOfD (42 * 26) + 1) * cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 + cyTailL2 k maxSwaps BuP BuD nc2 := rfl

theorem cySlideTopL3_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) :
    cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 =
      160 + (fuelOfD (68 * 30) + 1) * cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 + cyTailL3 k maxSwaps BuP BuD nc3 := rfl

theorem cySlideTopL4_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) :
    cySlideTopL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of =
      160 + (fuelOfD (98 * 26) + 1) * cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 +
        cyTailL4 k maxSwaps BuP BuD nc4_of 124 := rfl

theorem cySlideTopL5_eq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) (nc5 : Nat) :
    cySlideTopL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of nc5 =
      160 + (fuelOfD (124 * 26) + 1) * cyPassL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of +
        fuel1Edge * cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of +
        cySDTail k 150 maxSwaps BuP BuD nc5 := rfl

-- Prevent `Meta.isDefEq` / `omega` from ever unfolding the 5-level `cyLoopSum` hierarchy!
attribute [irreducible]
  cyLoopSum cyOneClean cyCleanFrame
  cyPassL1 deltaBL1 cyTailL1 cyCleanL1
  cyPassL2 deltaBL2 cyTailL2 cyCleanL2
  cyPassL3 deltaBL3 cyTailL3 cyCleanL3
  cyPassL4 deltaBL4 cyTailL4 cyOneCleanL4 cyCleanL4
  cyP0UnitL5 cyPassL5
  cySlideTopL1 cySlideTopL2 cySlideTopL3 cySlideTopL4 cySlideTopL5

theorem cyPassL1_defeq (k maxSwaps BuP BuD nodeCapLLL21 : Nat) :
    220 + (75 + cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
      cyLoopSum (42 - 1 - 21) (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
      cyLoopSum (21 - 1) (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) +
      cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_22 + 0 =
    cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 := by
  rw [cyPassL1_eq, Nat.add_zero, cyLoopSum_congr_n (by decide : 42 - 1 - 21 = 20), cyLoopSum_congr_n (by decide : 21 - 1 = 20)]

theorem cyPassL2_defeq (k maxSwaps BuP BuD nodeCapLLL21 nc1 : Nat) :
    220 + (75 + cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 nc1 (dWin 42 1) (dWin 42 21)) +
      cyLoopSum (68 - 1 - 42) (cyP1AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
      cyLoopSum (42 - 1) (cyP2AtL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
      cyDirectStep k 68 maxSwaps BuP BuD nodeCapP3_27 +
      deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 =
    cyPassL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 := by
  rw [cyPassL2_eq, cyLoopSum_congr_n (by decide : 68 - 1 - 42 = 25), cyLoopSum_congr_n (by decide : 42 - 1 = 41)]

theorem cyPassL3_defeq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 : Nat) :
    220 + (75 + cyCleanL2 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 (dWin 68 1) (dWin 68 42)) +
      cyLoopSum (98 - 1 - 68) (cyP1AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
      cyLoopSum (68 - 1) (cyP2AtL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) +
      cyDirectStep k 98 maxSwaps BuP BuD nodeCapP3_31 +
      max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21) (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) =
    cyPassL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 := by
  rw [cyPassL3_eq, cyLoopSum_congr_n (by decide : 98 - 1 - 68 = 29), cyLoopSum_congr_n (by decide : 68 - 1 = 67)]

theorem cyPassL4_defeq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) :
    220 + (75 + cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 (dWin 98 1) (dWin 98 68)) +
      cyLoopSum (124 - 1 - 98) (cyP1AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
      cyLoopSum (98 - 1) (cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3) +
      cyDirectStep k 124 maxSwaps BuP BuD nodeCapP3_27 +
      max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
        (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1) (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2)) =
    cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 := by
  rw [cyPassL4_eq, cyLoopSum_congr_n (by decide : 124 - 1 - 98 = 25), cyLoopSum_congr_n (by decide : 98 - 1 = 97)]

theorem cyPassL5_defeq (k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 : Nat) (nc4_of : Nat → Nat) :
    220 + (75 + (140 + cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of)) +
      cyLoopSum (150 - 1 - 124) (cyP1AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1) +
      cyLoopSum (124 - 1) (cyP2AtL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of) +
      cyDirectStep k 150 maxSwaps BuP BuD nodeCapP3_27 +
      max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
        (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 nc1)
          (max (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2) (deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3))) =
    cyPassL5 k maxSwaps BuP BuD nodeCapLLL21 nc1 nc2 nc3 nc4_of := by
  rw [cyPassL5_eq, cyLoopSum_congr_n (by decide : 150 - 1 - 124 = 25), cyLoopSum_congr_n (by decide : 124 - 1 = 123)]

theorem cy_ite_le {P : Prop} [Decidable P] {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + (if P then 0 else c) ≤ b + (if P then 0 else d) := by
  split_ifs <;> omega

theorem cy_self_add_ite_le {P : Prop} [Decidable P] {a c : Nat} :
    a ≤ a + (if P then 0 else c) := by
  split_ifs <;> omega

theorem cy_add_zero_ite_le {P : Prop} [Decidable P] {a c d : Nat} (h : c ≤ d) :
    a + (if P then 0 else c) ≤ a + 0 * 0 + (if P then 0 else d) := by
  split_ifs <;> omega

theorem cy_clean_outer_le {P : Prop} [Decidable P] {f r x d : Nat} :
    25 + 35 + (30 + (1 + (f - r)) * x + (if P then 0 else d)) ≤
    140 + (f + 1) * x + (if P then 0 else d) := by
  have := Nat.mul_le_mul_right x (show 1 + (f - r) ≤ f + 1 by omega)
  split_ifs <;> omega

theorem cy_clean_gen_le {P : Prop} [Decidable P] {rem1 rem_out x d : Nat} :
    25 + 35 + (30 + (1 + (rem1 - rem_out)) * x + (if P then 0 else d)) ≤
    140 + (1 + (rem1 - rem_out)) * x + (if P then 0 else d) := by
  split_ifs <;> omega

theorem cy_top_outer_le {n p m u t : Nat} :
    25 + 35 + (80 + n * p + m * u + t) ≤ 160 + n * p + m * u + t := by omega

theorem cy_top_outer_zero_le {n p t : Nat} :
    25 + 35 + (80 + n * p + 0 * 0 + t) ≤ 160 + n * p + t := by omega

theorem cy_p0_amort_le {P : Prop} [Decidable P] {rem1 rem_next u d1 d2 : Nat} (hd : d1 ≤ d2) :
    140 + (1 + (rem1 - rem_next)) * u + (if P then 0 else d1) ≤
    (140 + u) + (rem1 - rem_next) * u + (if P then 0 else d2) := by
  rw [Nat.add_mul, one_mul]; split_ifs <;> omega

theorem cy_l4_clean_le {P : Prop} [Decidable P] {f r x d1 d2 : Nat} (hd : d1 ≤ d2) :
    140 + (1 + (f - r)) * x + (if P then 0 else d1) ≤
    140 + (f + 1) * x + (if P then 0 else d2) := by
  have := Nat.mul_le_mul_right x (show 1 + (f - r) ≤ f + 1 by omega)
  split_ifs <;> omega

theorem cy_l4_frozen_le {P : Prop} [Decidable P] {r x d1 d2 : Nat} (hd : d1 ≤ d2) :
    140 + (1 + (0 - r)) * x + (if P then 0 else d1) ≤
    140 + (0 + 1) * x + (if P then 0 else d2) := by
  have : 1 + (0 - r) = 0 + 1 := by omega
  rw [this]; split_ifs <;> omega

end HermiteSVP.Gen
