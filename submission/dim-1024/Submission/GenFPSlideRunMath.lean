import Submission.GenFPDirectStep
import Submission.FPSlideDualCut137

/-!
# Verified 2-Level Self-Dual `SlideDual` Coroutine (`GenFPSlideRun`, `PC 3100..3322`)

Formally verifies the complete RV64IM fixed-point `SlideDual`/`DualSlide` recursive engine
(`lbl_fp_slide_run = 3100..3322`) across all 3 levels (`32 → 64 → 104`):

1. **Pure-math Trim, Monotonicity & P3 Dual-HKZ Helpers**:
   - `primalCleanFP_extend_of_trim_R`, `dualCleanFP_extend_of_trim_R` (extend `CleanFP` across trimmed tail/head),
   - `trim_cmp_ge_gsSqR`, `trim_cmp_lt_gsSqR` (translate fixed-point `1000 * D[j]` vs `999 * D[pivot]` to exact `gsSqR`),
   - `p3_dualHKZ_prof` (`nodeCapP3_L2 := 5 * 10^49`, `gsRatio ≥ 1/60^2` for Level-2 P3 `q ≤ 41` using `[0] + Dual-HKZ[1..q-1]`).
2. **Verified Tail-Trim Loops**:
   - `run_sd_trim_p` (`3223..3259`) and `run_sd_trim_d` (`3268..3305`).
3. **Parameterized Generic Frame Engine (`run_sd_frame`, `3125..3322`) with `cyLoopSplit`**:
   - Single unified proof covering BOTH Level 1 (`32 → 64`, `pbCap = 63`, `fpCertProvider32`, `qSplit = 31`, `rep ∈ {0, 1}`)
     and Level 2 (`64 → 104`, `pbCap = 104`, `fpCertProvider64`, `qSplit = 32`, `rep = 0`)!
   - Exact **two-level lexicographic termination** with split child-size cycle accounting (`cyLoopSplit`).
4. **Unified Entry Point (`run_fp_slide_run`, `3100..3322`)**:
   - Dispatches `2 ≤ s ≤ 32` (Level 0 `run_fp_direct_run`), `33 ≤ s ≤ 64` (Level 1), and `65 ≤ s ≤ 104` (Level 2),
     yielding `PrimalBlockCE R Rf base stop` for `mode = 0`!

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
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut128 HermiteSVP.Gen.FPSlideDualCut137

-- =====================================================================
-- 1. Pure-Math Helpers: Trim Extension, D-Cmp, P3 Dual-HKZ Profile
-- =====================================================================

private def p3NegL : Nat → Nat
  | 0 => 0
  | 1 => 6059441 | 2 => 12588563 | 3 => 17257747 | 4 => 21371715 | 5 => 25086529
  | 6 => 28489259 | 7 => 31642517 | 8 => 34586940 | 9 => 37354823 | 10 => 39970512
  | 11 => 42446123 | 12 => 44808823 | 13 => 47066838 | 14 => 49231244 | 15 => 51310519
  | 16 => 53312421 | 17 => 55243927 | 18 => 57110661 | 19 => 58902890 | 20 => 60651308
  | 21 => 62348261 | 22 => 63997862 | 23 => 65602159 | 24 => 67165078 | 25 => 68688337
  | 26 => 70174515 | 27 => 71625891 | 28 => 73044287 | 29 => 74406282 | 30 => 75763245
  | 31 => 77086968 | 32 => 78386097 | 33 => 79659912 | 34 => 80909326 | 35 => 82139123
  | 36 => 83342763 | 37 => 84521488 | 38 => 85683696 | 39 => 86824506
  | 40 => 87935979 | 41 => 89068135 | 42 => 90125402 | 43 => 91217624 | 44 => 92249238
  | 45 => 93306284 | 46 => 94325807 | 47 => 95318467 | 48 => 96351301
  | 49 => 97318394 | 50 => 98255993 | 51 => 99215004 | 52 => 100161509 | 53 => 101095853
  | _ => 101095853

private def p3NegLSum : Nat → Nat
  | 0 => 0
  | n + 1 => p3NegLSum n + p3NegL n

private def p3NegLStepOk (j : Nat) : Bool :=
  if 2 ≤ j ∧ j ≤ 53 then
    decide (p3NegLSum j + j * (lnGbCENat114 j + 809523) ≤ (j - 1) * p3NegL j) &&
    decide (p3NegL j ≤ 101500000)
  else
    decide (p3NegL j ≤ 101500000)

private theorem p3NegL_check_all : (List.range 54).all p3NegLStepOk = true := by decide

private theorem p3NegLSum_eq_finset : ∀ n, p3NegLSum n = ∑ u ∈ Finset.Ico 1 n, p3NegL u
  | 0 => by simp [p3NegLSum]
  | 1 => by simp [p3NegLSum, p3NegL]
  | n + 2 => by
      rw [p3NegLSum, p3NegLSum_eq_finset (n + 1), Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]

/-- Per-level P3 node capacities (`[0] + Dual-HKZ[1..q-1]` with `LLL=6059441, SLK=809523`). -/
def nodeCapP3_L1 : Nat := 3 * 10 ^ 15
def nodeCapP3_L2 : Nat := 5 * 10 ^ 31
def nodeCapP3_L3 : Nat := 11 * 10 ^ 43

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
    (hq2 : 2 ≤ q) (hqMax : q ≤ qMax) (hqMax54 : qMax ≤ 54)
    (hsumN : (qMax - 1) * 33554432 + 10 * (∑ j ∈ Finset.Ico 1 qMax, (p3NegL j - 20971520)) ≤ 10 * sumBound * 33554432)
    (hqSqN : qMax * (qMax + 1) ≤ 2 * qSqBound)
    (hnat : qSqBound * 272 ^ (15 + sumBound) ≤ nodeCap * 100 ^ (15 + sumBound))
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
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
          simp only [hj2, show j ≤ 53 by omega, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hstepN : p3NegLSum j + j * (lnGbCENat114 j + 809523) ≤ (j - 1) * p3NegL j := hchk.1
          have hsum_lo : -((p3NegLSum j : ℝ) / 16777216) ≤ ∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u) := by
            rw [p3NegLSum_eq_finset j, Nat.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun u hu => ih u (Finset.mem_Ico.mp hu).2 (by have := (Finset.mem_Ico.mp hu).2; omega)
          have hdu := hdual j hj2 hj
          have hstepR : (p3NegLSum j : ℝ) + ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) ≤
              ((j - 1 : Nat) : ℝ) * (p3NegL j : ℝ) := by exact_mod_cast hstepN
          have hjm1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
          have hmul : -(((j - 1 : Nat) : ℝ) * ((p3NegL j : ℝ) / 16777216)) ≤
              ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) := by linarith
          nlinarith
  have hd_ge5 : ∀ j < q, -(25 / 4 : ℝ) ≤ Real.log (gsRatio j) := fun j hj => by
    have hchk := List.all_eq_true.mp p3NegL_check_all j (List.mem_range.mpr (by omega))
    unfold p3NegLStepOk at hchk
    have hleN : p3NegL j ≤ 101500000 := by
      split_ifs at hchk
      · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hchk).2
      · exact of_decide_eq_true hchk
    have hleR : (p3NegL j : ℝ) ≤ 101500000 := by exact_mod_cast hleN
    linarith [hd_lo j hj]
  have hgs67 : ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
    refine (gsLoBound_le_67 q).trans ?_
    have hneg : -Real.log (gsRatio j) ≤ (140870912 : ℝ) / 16777216 := by linarith [hd_ge5 j hj]
    have hexp := exp_le_67sq_fast (-Real.log (gsRatio j)) hneg
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
    have hp := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67 ^ 2)]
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
  }, le_rfl, by norm_num, by dsimp [fZ]; norm_num⟩, hgs67⟩

theorem p3_dualHKZ_prof_L1 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq22 : q ≤ 22)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L1 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 22) (sumBound := 15) (qSqBound := 253) (nodeCap := nodeCapP3_L1)
    hq2 hq22 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

theorem p3_dualHKZ_prof_L2 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq42 : q ≤ 42)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L2 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 42) (sumBound := 51) (qSqBound := 903) (nodeCap := nodeCapP3_L2)
    hq2 hq42 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

theorem p3_dualHKZ_prof_L3 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq54 : q ≤ 54)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 54) (sumBound := 79) (qSqBound := 1485) (nodeCap := nodeCapP3_L3)
    hq2 hq54 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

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

/-- Extend `PrimalCleanFP num 10000 R a stop'` (`num ≤ 9930`) across trimmed tail `[stop', stop)`. -/
theorem primalCleanFP_extend_of_trim_R {num k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hnum : num ≤ 9930) (hdet : (Matrix.of R).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP num 10000 R a stop')
    (htrim : ∀ j, stop' ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R a ≤ gsSqR R j) :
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
    have hnumR : (num : ℝ) ≤ 9930 := by exact_mod_cast hnum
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

/-- Extend `DualCleanFP num 10000 R a' stop` (`num ≤ 9930`) across trimmed head `[a, a')`. -/
theorem dualCleanFP_extend_of_trim_R {num k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hnum : num ≤ 9930) (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop) (hstop : stop ≤ k)
    (hcl : DualCleanFP num 10000 R a' stop)
    (htrim : ∀ j, a ≤ j → j < a' → (993 / 1000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) :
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
    have hprod : (993 / 1000 : ℝ) ≤ gsSqR R (stop - 1) * (1 / gsSqR R (a + m)) := by
      rw [mul_one_div, le_div_iff₀ hgm_pos]; exact htr
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge hgsL_pos.le
    rw [gsSqR_eq R (by omega)] at hprod hmul
    have hnumR : (num : ℝ) ≤ 9930 := by exact_mod_cast hnum
    have h1 : (993 / 1000 : ℝ) ≤ (gsSqQ R (stop - 1) (by omega) : ℝ) *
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

def checkTrimCE (cNum b1 s : Nat) : Bool :=
  (gammaBarCENum137 b1 ^ b1) * (10000 ^ (s - b1)) * (primalCEDen128 s ^ s) ≤
    (cNum ^ b1) * (993 ^ (s - b1)) * (gammaBarCENum137 s ^ s)

theorem trim_ce_ok :
    (List.range 21).all (fun i => checkTrimCE 9529 21 (22 + i)) = true ∧
    (List.range 42).all (fun i => checkTrimCE 9529 42 (43 + i)) = true ∧
    (List.range 53).all (fun i => checkTrimCE 9919 84 (85 + i)) = true := by
  decide

theorem primalBlockCE_of_trim_to_cut {k base stop b1 cNum : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hcPos : 0 < cNum) (hb1_lo : 2 ≤ b1) (hb1_lt : b1 < stop - base) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP cNum 10000 R base (base + b1))
    (htrim : ∀ j, base + b1 ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R base ≤ gsSqR R j)
    (hchk : checkTrimCE cNum b1 (stop - base) = true) :
    PrimalBlockCE R R base stop := by
  intro ha2 hstop' hL137
  let s := stop - base
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hcR_pos : (0 : ℝ) < (cNum : ℝ) := by exact_mod_cast hcPos
  -- Step 1: CE bound on `[base, base + b1)` from `PrimalCleanFP cNum 10000`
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
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular137 (by omega : 1 ≤ b1) (by omega : b1 ≤ 137) M hupper hdiag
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
  have hclR : (cNum : ℝ) * gsSqR R base ≤ (10000 : ℝ) * (fpProjQForm R base b1 (by omega) z : ℝ) := by
    have hcl0 := hcl (by omega) (by omega) z hnz
    rw [fpProjQForm_congr_q (h₂ := by omega) (by omega : base + b1 - base = b1)] at hcl0
    rw [gsSqR_eq R (by omega)]; exact_mod_cast hcl0
  rw [hlhs_eq, hprod_diag] at hv_le
  have hprod1_pos : 0 < ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgs_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hhead_le : gsSqR R base ^ b1 ≤
      (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE137 b1 : ℝ)) ^ b1 * ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
    have h1 : gsSqR R base ≤
        (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE137 b1 : ℝ)) *
          (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ)) := by
      have ha : gsSqR R base ≤ ((10000 : ℝ) / (cNum : ℝ)) * (fpProjQForm R base b1 (by omega) z : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcR_pos]; linarith
      calc _ ≤ ((10000 : ℝ) / (cNum : ℝ)) * ((gammaBarRatCE137 b1 : ℝ) *
            (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by positivity))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ hgs_pos.le h1 b1
    have hrpow : ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) ^ b1 =
        ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod1_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  -- Step 2: Tail-trim bound on `[base + b1, stop)`
  have htail_le : gsSqR R base ^ (s - b1) ≤
      (1000 / 993 : ℝ) ^ (s - b1) * ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
    have hprod_ge : ((993 / 1000 : ℝ) * gsSqR R base) ^ (s - b1) ≤ ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
      calc ((993 / 1000 : ℝ) * gsSqR R base) ^ (s - b1)
          = ∏ _j ∈ Finset.Ico b1 s, ((993 / 1000 : ℝ) * gsSqR R base) := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ ∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j) := by
            have hle_fin : ∀ (T : Finset ℕ), (∀ j ∈ T, (993 / 1000 : ℝ) * gsSqR R base ≤ gsSqR R (base + j)) →
                ∏ _j ∈ T, ((993 / 1000 : ℝ) * gsSqR R base) ≤ ∏ j ∈ T, gsSqR R (base + j) := fun T => by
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
    have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : (0 : ℝ) ≤ (1000 / 993 : ℝ) ^ (s - b1))
    have hcancel : (1000 / 993 : ℝ) ^ (s - b1) * ((993 / 1000 : ℝ) ^ (s - b1) * gsSqR R base ^ (s - b1)) =
        gsSqR R base ^ (s - b1) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  -- Step 3: Multiply and compare constants via `checkTrimCE`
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
  have hden_pos : (0 : ℝ) < (primalCEDen128 s : ℝ) := by
    unfold primalCEDen128; split_ifs <;> norm_num
  have hconst_le : (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE137 b1 : ℝ)) ^ b1 * (1000 / 993 : ℝ) ^ (s - b1) ≤
      (primalCEBound128 s : ℝ) ^ s := by
    have hN : (gammaBarCENum137 b1 ^ b1) * (10000 ^ (s - b1)) * (primalCEDen128 s ^ s) ≤
        (cNum ^ b1) * (993 ^ (s - b1)) * (gammaBarCENum137 s ^ s) := by
      simpa only [checkTrimCE, decide_eq_true_eq] using hchk
    have hR : ((gammaBarCENum137 b1 : ℝ) ^ b1) * ((10000 : ℝ) ^ (s - b1)) * ((primalCEDen128 s : ℝ) ^ s) ≤
        ((cNum : ℝ) ^ b1) * ((993 : ℝ) ^ (s - b1)) * ((gammaBarCENum137 s : ℝ) ^ s) := by exact_mod_cast hN
    have hgb1 : (gammaBarRatCE137 b1 : ℝ) = (gammaBarCENum137 b1 : ℝ) / 100000 := by
      unfold gammaBarRatCE137; push_cast; rfl
    have hgbs : (primalCEBound128 s : ℝ) = (gammaBarCENum137 s : ℝ) / (10 * (primalCEDen128 s : ℝ)) := by
      unfold primalCEBound128; push_cast; rfl
    rw [hgb1, hgbs]
    have h1 : (((10000 : ℝ) / (cNum : ℝ)) * ((gammaBarCENum137 b1 : ℝ) / 100000)) ^ b1 =
        (gammaBarCENum137 b1 : ℝ) ^ b1 / ((10 : ℝ) ^ b1 * (cNum : ℝ) ^ b1) := by
      rw [show ((10000 : ℝ) / (cNum : ℝ)) * ((gammaBarCENum137 b1 : ℝ) / 100000) =
          (gammaBarCENum137 b1 : ℝ) / (10 * (cNum : ℝ)) by field_simp [hcR_pos.ne']; ring, div_pow, mul_pow]
    have h2 : ((gammaBarCENum137 s : ℝ) / (10 * (primalCEDen128 s : ℝ))) ^ s =
        (gammaBarCENum137 s : ℝ) ^ s / ((10 : ℝ) ^ s * (primalCEDen128 s : ℝ) ^ s) := by
      rw [div_pow, mul_pow]
    have h3 : (1000 / 993 : ℝ) ^ (s - b1) = (1000 : ℝ) ^ (s - b1) / (993 : ℝ) ^ (s - b1) := div_pow _ _ _
    rw [h1, h2, h3, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 : (10 : ℝ) ^ s = (10 : ℝ) ^ b1 * (10 : ℝ) ^ (s - b1) := by
      rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega]
    have h1000 : (1000 : ℝ) ^ (s - b1) * (10 : ℝ) ^ (s - b1) = (10000 : ℝ) ^ (s - b1) := by
      rw [← mul_pow]; norm_num
    calc (gammaBarCENum137 b1 : ℝ) ^ b1 * (1000 : ℝ) ^ (s - b1) * ((10 : ℝ) ^ s * (primalCEDen128 s : ℝ) ^ s)
        = (10 : ℝ) ^ b1 * ((gammaBarCENum137 b1 : ℝ) ^ b1 * (10000 : ℝ) ^ (s - b1) * (primalCEDen128 s : ℝ) ^ s) := by
            rw [h10, ← h1000]; ring
      _ ≤ (10 : ℝ) ^ b1 * ((cNum : ℝ) ^ b1 * (993 : ℝ) ^ (s - b1) * (gammaBarCENum137 s : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (gammaBarCENum137 s : ℝ) ^ s * ((10 : ℝ) ^ b1 * (cNum : ℝ) ^ b1 * (993 : ℝ) ^ (s - b1)) := by ring
  have hpos_a : (0 : ℝ) < (bD (gramMat R) base : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
  have hpos_s : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdet hstop
  have hpow_s : gsSqR R base ^ s ≤
      ((primalCEBound128 s : ℝ) *
        ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s := by
    have hgb1_nn : (0 : ℝ) ≤ (gammaBarRatCE137 b1 : ℝ) := (gammaBarRatCE137_pos_real (by omega) (by omega)).le
    have hmul := mul_le_mul hhead_le htail_le (by positivity)
      (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) hgb1_nn) _) hprod1_pos.le)
    rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega] at hmul
    have hrpow : (((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
        (bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hpos_s hpos_a).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [mul_pow, hrpow]
    calc gsSqR R base ^ s
        ≤ ((((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE137 b1 : ℝ)) ^ b1 * (1000 / 993 : ℝ) ^ (s - b1)) *
            ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) * (∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j))) := by linarith
      _ = ((((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE137 b1 : ℝ)) ^ b1 * (1000 / 993 : ℝ) ^ (s - b1)) *
            ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) := by rw [hprod_all]
      _ ≤ (primalCEBound128 s : ℝ) ^ s *
            ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst_le (div_pos hpos_s hpos_a).le
  have hgs_le : gsSqR R base ≤ (primalCEBound128 s : ℝ) *
      ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
    have hnn : 0 ≤ (primalCEBound128 s : ℝ) *
        ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) :=
      mul_nonneg ((mul_nonneg (by norm_num) (gammaBarRatCE137_pos_real (by omega) hL137).le).trans
        (ce_9919_le_primalCEBound128 (by omega) hL137)) (by positivity)
    exact le_of_pow_le_pow_left₀ (by omega : s ≠ 0) hnn hpow_s
  have hrpow_eq : (bD (gramMat R) base : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) =
      (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
    rw [Real.div_rpow hpos_s.le hpos_a.le]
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
  have hbD1_eq : (bD (gramMat R) (base + 1) : ℝ) = (bD (gramMat R) base : ℝ) * gsSqR R base := by
    rw [gsSqR_eq R (by omega), gsSqQ_eq_bD_div R hdet (by omega)]
    push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
  calc (bD (gramMat R) (base + 1) : ℝ) = (bD (gramMat R) base : ℝ) * gsSqR R base := hbD1_eq
    _ ≤ (bD (gramMat R) base : ℝ) * ((primalCEBound128 s : ℝ) *
          ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hgs_le hpos_a.le
    _ = (primalCEBound128 s : ℝ) *
          ((bD (gramMat R) base : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) := by ring
    _ = (primalCEBound128 s : ℝ) *
          (bD (gramMat R) base : ℝ) ^ (((s : ℝ) - 1) / (s : ℝ)) * (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        rw [hrpow_eq]; ring

theorem chernoffProfileProvider_congr {q nodeCap : Nat} {g1 g2 : Nat → ℝ}
    (heq : ∀ j < q, g1 j = g2 j) (h : ChernoffProfileProvider q nodeCap g1) :
    ChernoffProfileProvider q nodeCap g2 := by
  intro scale hsc_lo hub hlb
  have hprod_eq : ∀ m ≤ q, ∏ j ∈ Finset.range m, g1 j = ∏ j ∈ Finset.range m, g2 j := fun m hm =>
    Finset.prod_congr rfl fun j hj => heq j (by have := Finset.mem_range.mp hj; omega)
  have hub1 : ∀ m, 2 ≤ m → m ≤ q →
      1 / scale ≤ (((31 * m + 296 : Nat) : ℝ) / 256) * (1028 / 1000 : ℝ) *
        (∏ j ∈ Finset.range m, g1 j) ^ ((1 : ℝ) / (m : ℝ)) := fun m hm2 hmq => by
    rw [hprod_eq m hmq]; exact hub m hm2 hmq
  have hlb1 : scale ≤ 1 ∨ ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
      (1010 / 1000 : ℝ) * (gammaBarRatCE137 m0 : ℝ) *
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

theorem log_10000_div_9529_le : Real.log ((10000 : ℝ) / 9529) ≤ (809523 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (10000 : ℚ) / 9529 ≤ HermiteSVP.Bkz.expLowerRat 4 ((809523 : ℚ) / 16777216) := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp (by norm_num : (0 : ℚ) ≤ (809523 : ℚ) / 16777216) 4
  have h1R : (((10000 : ℚ) / 9529 : ℚ) : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 4 ((809523 : ℚ) / 16777216) : ℝ) :=
    Rat.cast_le.mpr h1
  simpa [Rat.cast_div, Rat.cast_ofNat] using h1R.trans h2

theorem log_10000_div_9919_le : Real.log ((10000 : ℝ) / 9919) ≤ (136449 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (10000 : ℚ) / 9919 ≤ HermiteSVP.Bkz.expLowerRat 4 ((136449 : ℚ) / 16777216) := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp (by norm_num : (0 : ℚ) ≤ (136449 : ℚ) / 16777216) 4
  have h1R : (((10000 : ℚ) / 9919 : ℚ) : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 4 ((136449 : ℚ) / 16777216) : ℝ) :=
    Rat.cast_le.mpr h1
  simpa [Rat.cast_div, Rat.cast_ofNat] using h1R.trans h2

private theorem log_10000_div_5119_le : Real.log ((10000 : ℝ) / 5119) ≤ (11234460 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (10000 : ℚ) / 5119 ≤ (HermiteSVP.Bkz.expLowerRat 7 ((11234460 : ℚ) / 67108864)) ^ 4 := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp (by norm_num : (0 : ℚ) ≤ (11234460 : ℚ) / 67108864) 7
  have hnn : (0 : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 7 ((11234460 : ℚ) / 67108864) : ℝ) := by
    have : (0 : ℚ) ≤ HermiteSVP.Bkz.expLowerRat 7 ((11234460 : ℚ) / 67108864) := by
      norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact_mod_cast this
  have hpow : ((HermiteSVP.Bkz.expLowerRat 7 ((11234460 : ℚ) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((11234460 : ℚ) / 67108864 : ℚ) : ℝ)) ^ 4 := pow_le_pow_left₀ hnn h2 4
  have hexp4 : (Real.exp (((11234460 : ℚ) / 67108864 : ℚ) : ℝ)) ^ 4 = Real.exp ((11234460 : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1R : ((10000 : ℝ) / 5119) ≤ ((HermiteSVP.Bkz.expLowerRat 7 ((11234460 : ℚ) / 67108864) : ℝ)) ^ 4 := by
    have h := Rat.cast_le (K := ℝ).mpr h1
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using h
  exact h1R.trans (hpow.trans hexp4.le)

theorem primalCleanFP_mono_num {k c1 c2 a stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : c1 ≤ c2) (h : PrimalCleanFP c2 10000 R a stop) :
    PrimalCleanFP c1 10000 R a stop := by
  intro ha hstop z hnz
  have hg : 0 < gsSqQ R a (by omega) := (bStar_props R hdet a (by omega)).2.1
  have hmul : (c1 : ℚ) * gsSqQ R a (by omega) ≤ (c2 : ℚ) * gsSqQ R a (by omega) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hg.le
  exact hmul.trans (h ha hstop z hnz)

theorem dualCleanFP_mono_num {k c1 c2 a stop : Nat} {R : Fin k → Fin k → ℤ}
    (hle : c1 ≤ c2) (h : DualCleanFP c2 10000 R a stop) :
    DualCleanFP c1 10000 R a stop := by
  intro ha hstop u hnz
  have hleR : (c1 : ℝ) ≤ (c2 : ℝ) := by exact_mod_cast hle
  exact hleR.trans (h ha hstop u hnz)

theorem log_primal_of_cleanFP_slk {k base i stop cNum slk : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hcPos : 0 < cNum)
    (hlogC : Real.log ((10000 : ℝ) / (cNum : ℝ)) ≤ (slk : ℝ) / 16777216)
    (hstop_le : base + stop ≤ k) (hi : i < stop)
    (hL2 : 2 ≤ stop - i) (hL106 : stop - i ≤ 114)
    (hclean : PrimalCleanFP cNum 10000 R (base + i) (base + stop))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u < stop, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat114 L + slk) : Nat) : ℝ) / 16777216 := by
  intro L
  have hcR_pos : (0 : ℝ) < (cNum : ℝ) := by exact_mod_cast hcPos
  let σ : Fin L → ℝ := fun u => Real.sqrt (gsSqR R (base + i + u.val))
  have hσ_pos : ∀ u : Fin L, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega))
  have hσ_sq : ∀ u : Fin L, σ u ^ 2 = gsSqR R (base + i + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (base + i + t.val) (base + i + u.val) (by omega) (by omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular114 (by omega : 1 ≤ L) hL106 M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < L then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < base + stop - (base + i), z t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) L,
          if ht : t < L then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (base + i + t) (base + i + u.val) (by omega) (by omega) : ℝ) else 0 := by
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
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ R (base + i + u.val) (by omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = gsSqR R (base + i + u.val) := fun u => by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one, hσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    refine Finset.prod_bij (fun u _ => i + u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _; congr 1; omega
  have hclR : (cNum : ℝ) * gsSqR R (base + i) ≤ (10000 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    have hcl := hclean (by omega) hstop_le z hnz
    have hsub : base + stop - (base + i) = L := by omega
    rw [fpProjQForm_congr_q (h₂ := by omega) hsub] at hcl
    rw [gsSqR_eq R (by omega)]; exact_mod_cast hcl
  rw [hlhs_eq, hprod_diag] at hv_le
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u < stop, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico i stop, g j = (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hbase_le : gsSqR R (base + i) ^ L ≤
      (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : gsSqR R (base + i) ≤
        (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) *
          (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have ha : gsSqR R (base + i) ≤ ((10000 : ℝ) / (cNum : ℝ)) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcR_pos]; linarith
      calc _ ≤ ((10000 : ℝ) / (cNum : ℝ)) * ((gammaBarRatCE114 L : ℝ) *
            (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by positivity))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (gsSqR_pos R hdet (by omega)).le h1 L
    have hrpow : ((∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  have hineq_g : (g i) ^ L ≤ (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, g j := by
    dsimp only [g]; rw [div_pow, hprod_g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  have hsplit_p : ∏ j ∈ Finset.Ico i stop, g j = g i * ∏ j ∈ Finset.Ico (i + 1) stop, g j := by
    have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hpow_s : (g i) ^ L = g i * (g i) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rw [hsplit_p, hpow_s] at hineq_g
  have hcancel : (g i) ^ (L - 1) ≤ (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, g j :=
    le_of_mul_le_mul_left (by linarith) (hg_pos i hi)
  have hgb : 0 < (gammaBarRatCE114 L : ℝ) := gammaBarRatCE114_pos_real (by omega) hL106
  have hfac_pos : (0 : ℝ) < (10000 : ℝ) / (cNum : ℝ) := by positivity
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2
  have hlog := Real.log_le_log (pow_pos (hg_pos i hi) (L - 1)) hcancel
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos hfac_pos hgb) L).ne' hprod_g_pos.ne',
      Real.log_pow, Real.log_mul hfac_pos.ne' hgb.ne',
      Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2).ne')] at hlog
  have hdi : Real.log (g i) = d i := (hd i hi).symm
  have hdj : ∑ j ∈ Finset.Ico (i + 1) stop, Real.log (g j) = ∑ j ∈ Finset.Ico (i + 1) stop, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat114_spec hL2 hL106
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat114 L : ℝ) + (slk : ℝ))) / 16777216 =
    (L : ℝ) * ((lnGbCENat114 L : ℝ) / 16777216 + (slk : ℝ) / 16777216) by ring]

theorem log_dual_of_cleanFP_slk {k base start i cNum slk : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hcPos : 0 < cNum)
    (hlogC : Real.log ((10000 : ℝ) / (cNum : ℝ)) ≤ (slk : ℝ) / 16777216)
    (hi_le : base + i + 1 ≤ k) (hsi : start < i)
    (hL2 : 2 ≤ i + 1 - start) (hL106 : i + 1 - start ≤ 114)
    (hclean : DualCleanFP cNum 10000 R (base + start) (base + i + 1))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u ≤ i, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat114 L + slk) : Nat) : ℝ) / 16777216 := by
  intro L
  have hcR_pos : (0 : ℝ) < (cNum : ℝ) := by exact_mod_cast hcPos
  let Lmat : Nat → Nat → ℝ := fun r t =>
    if h : r < L ∧ t < L then (gsMuQ R (base + start + r) (base + start + t) (by omega) (by omega) : ℝ) else 0
  let invσ : Fin L → ℝ := fun u => 1 / Real.sqrt (gsSqR R (base + start + (L - 1 - u.val)))
  have hinvσ_pos : ∀ u : Fin L, 0 < invσ u := fun u =>
    div_pos one_pos (Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega)))
  have hinvσ_sq : ∀ u : Fin L, invσ u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
    dsimp only [invσ]; rw [div_pow, one_pow, Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le]
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then invσ u * unitTriInv Lmat (L - 1 - u.val) (L - 1 - t.val) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one]; exact hinvσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular114 (by omega : 1 ≤ L) hL106 M hupper hdiag
  let uInt : Nat → ℤ := fun r => if hr : r < L then v ⟨L - 1 - r, by omega⟩ else 0
  have hnz : ∃ r < base + i + 1 - (base + start), uInt r ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext t
    have h1 := h0 (L - 1 - t.val) (by omega)
    simp only [uInt, show L - 1 - t.val < L by omega, dite_true,
      show L - 1 - (L - 1 - t.val) = t.val by omega] at h1
    exact h1
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
        (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet]
    refine Finset.sum_bij (fun u _ => L - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by omega)
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro r hr; have hrL := Finset.mem_range.mp hr
      exact ⟨⟨L - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _
      have hinner : ∑ t ∈ Finset.Ici u, M u t * (v t : ℝ) =
          invσ u * fwdSub Lmat (fun r => if r < L then (uInt r : ℝ) else 0) (L - 1 - u.val) := by
        rw [fwdSub_eq_sum_unitTriInv, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => L - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have hle := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          exact Finset.mem_range.mpr (by omega)
        · intro t1 _ t2 _ h; exact Fin.ext (by omega)
        · intro j hj; have hjle := Finset.mem_range.mp hj
          exact ⟨⟨L - 1 - j, by omega⟩, Finset.mem_Ici.mpr (Fin.le_def.mpr (by dsimp only; omega)), by dsimp only; omega⟩
        · intro t ht
          have hle : u ≤ t := Finset.mem_Ici.mp ht
          simp only [M, hle, ↓reduceIte, uInt, show L - 1 - t.val < L by omega, dite_true,
            show L - 1 - (L - 1 - t.val) = t.val by omega]
          ring
      rw [hinner, mul_pow, hinvσ_sq u, gsSqR_eq R (by omega), gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      ring
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = 1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
      simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one, hinvσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    have hbij : ∏ u : Fin L, (1 / gsSqR R (base + start + (L - 1 - u.val))) =
        ∏ j ∈ Finset.Ico start (i + 1), (1 / gsSqR R (base + j)) := by
      refine Finset.prod_bij (fun u _ => start + (L - 1 - u.val)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u1 _ u2 _ h; exact Fin.ext (by omega)
      · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        exact ⟨⟨L - 1 - (j - start), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro u _; congr 2; omega
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hlhs_eq, hprod_diag] at hv_le
  have hclR : (cNum : ℝ) ≤ (10000 : ℝ) * gsSqR R (base + i) *
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    have hcl := hclean (by omega) hi_le uInt hnz
    have hsubL : base + i + 1 - (base + start) = L := by omega
    have h1 : (gsSqQ R (base + i + 1 - 1) (by omega) : ℝ) = gsSqR R (base + i) := by
      rw [gsSqR_eq R (by omega)]; exact congrArg Rat.cast (gsSqQ_congr (by omega))
    have h2 : ∑ c : Fin k, dualVecOfU R (base + start) (base + i + 1 - (base + start)) (by omega)
          (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
          (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hu_eq : (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) =
          (fun r => if r < L then (uInt r : ℝ) else 0) := by funext r; simp only [hsubL]
      rw [hu_eq, dualVecOfU_congr_q (h₂ := by omega) hsubL]
    rw [h1, h2] at hcl; exact hcl
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgsi_pos : 0 < gsSqR R (base + i) := gsSqR_pos R hdet (by omega)
  have hfac_pos : (0 : ℝ) < (10000 : ℝ) / (cNum : ℝ) := by positivity
  have hbase_le : ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) ≤
      (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * gsSqR R (base + i) ^ L := by
    have h1 : ((cNum : ℝ) / 10000) ≤ gsSqR R (base + i) *
        ((gammaBarRatCE114 L : ℝ) * (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) := by
      have ha : ((cNum : ℝ) / 10000) ≤ gsSqR R (base + i) *
          ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
        linarith
      exact ha.trans (mul_le_mul_of_nonneg_left hv_le hgsi_pos.le)
    have hrpow : ((1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hprod_pos).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have h2 : (1 : ℝ) ≤ (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) * gsSqR R (base + i) *
        (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h1 hfac_pos.le
      have hcan : ((10000 : ℝ) / (cNum : ℝ)) * ((cNum : ℝ) / 10000) = 1 := by field_simp [hcR_pos.ne']
      rw [hcan] at hm; linarith
    have hpow := pow_le_pow_left₀ zero_le_one h2 L
    rw [one_pow, mul_pow, mul_pow, hrpow, mul_one_div, le_div_iff₀ hprod_pos] at hpow
    linarith
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u ≤ i, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico start (i + 1), g j =
      (∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hineq_g : ∏ j ∈ Finset.Ico start (i + 1), g j ≤
      (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * (g i) ^ L := by
    dsimp only [g]; rw [hprod_g, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  rw [Finset.prod_Ico_succ_top hsi.le] at hineq_g
  have hpow_s : (g i) ^ L = (g i) ^ (L - 1) * g i := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  rw [hpow_s] at hineq_g
  have hcancel : ∏ j ∈ Finset.Ico start i, g j ≤ (((10000 : ℝ) / (cNum : ℝ)) * (gammaBarRatCE114 L : ℝ)) ^ L * (g i) ^ (L - 1) :=
    le_of_mul_le_mul_right (by linarith) (hg_pos i le_rfl)
  have hgb : 0 < (gammaBarRatCE114 L : ℝ) := gammaBarRatCE114_pos_real (by omega) hL106
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico start i, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2.le
  have hlog := Real.log_le_log hprod_g_pos hcancel
  rw [Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2.le).ne'),
      Real.log_mul (pow_pos (mul_pos hfac_pos hgb) L).ne' (pow_pos (hg_pos i le_rfl) (L - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_mul hfac_pos.ne' hgb.ne'] at hlog
  have hdi : Real.log (g i) = d i := (hd i le_rfl).symm
  have hdj : ∑ j ∈ Finset.Ico start i, Real.log (g j) = ∑ j ∈ Finset.Ico start i, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2.le).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat114_spec hL2 hL106
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat114 L : ℝ) + (slk : ℝ))) / 16777216 =
    (L : ℝ) * ((lnGbCENat114 L : ℝ) / 16777216 + (slk : ℝ) / 16777216) by ring]

/-- Unscaled slide-dual profile with split slack: `slk` for P0/P1/P2, `pbSlackOf slk` for P3. -/
structure SlideDualProfileU (s β₁ pbCap lllNat slk : Nat) (u : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ106 : β₁ ≤ 114
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hd0 : u 0 = 0
  hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim : u (s - 1) - u 0 ≤ 0
  hp0 : ∀ m, 2 ≤ m → m ≤ β₁ →
    ((m - 1 : Nat) : ℝ) * u 0 - ∑ j ∈ Finset.Ico 1 m, u j ≤
      ((m * (lnGbCENat114 m + slk) : Nat) : ℝ) / 16777216
  hpb : ∀ m, β₁ < m → m ≤ min pbCap s →
    let Lb := m - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * u (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ m, u j ≤
      ((Lb * (lnGbCENat114 Lb + pbSlackOf slk) : Nat) : ℝ) / 16777216
  hdual : ∀ ap i, ((1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, u j) - ((L - 1 : Nat) : ℝ) * u i ≤
      ((L * (lnGbCENat114 L + slk) : Nat) : ℝ) / 16777216

theorem SlideDualProfileU.to106 {s β₁ pbCap lllNat slk : Nat} {u : Nat → ℝ}
    (hpb_eq : pbSlackOf slk = slk) (h : SlideDualProfileU s β₁ pbCap lllNat slk u) :
    SlideDualProfile106 s β₁ pbCap lllNat slk u :=
  ⟨h.hβ, h.hβ106, h.hpb_lo, h.hpb_hi, h.hs_lo, h.hs_hi, h.hd0, h.hlll,
   by simpa only [h.hd0, sub_zero] using h.htrim,
   fun m hm2 hmβ => by simpa only [h.hd0, mul_zero, zero_sub] using h.hp0 m hm2 hmβ,
   fun m hm1 hm2 => by simpa only [hpb_eq] using h.hpb m hm1 hm2,
   h.hdual⟩

theorem slideDualProfileU_of_cleanFP {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap cNum p3CNum slk : Nat)
    (hcPos : 0 < cNum) (hp3Pos : 0 < p3CNum)
    (hlogC : Real.log ((10000 : ℝ) / (cNum : ℝ)) ≤ (slk : ℝ) / 16777216)
    (hlogP3 : Real.log ((10000 : ℝ) / (p3CNum : ℝ)) ≤ (pbSlackOf slk : ℝ) / 16777216)
    (hβ : 2 ≤ β₁) (hβ106 : β₁ ≤ 114) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hP0 : PrimalCleanFP cNum 10000 R base (base + β₁))
    (hPb : PrimalCleanFP p3CNum 10000 R (base + (β₁ - 1)) (base + min pbCap s))
    (hDual : ∀ i, 2 ≤ i → i < s → DualCleanFP cNum 10000 R (base + if i ≤ β₁ then 1 else β₁) (base + i + 1))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let gsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + u) / gsSqR R base else 1
    SlideDualProfileU s β₁ pbCap 6059441 slk (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => by
    dsimp only [gsRatio]; rw [ite_eq_left hu]; exact div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hd0 : Real.log (gsRatio 0) = 0 := by
    dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
  refine ⟨hβ, hβ106, hpb_lo, hpb_hi, hs_lo, hs_hi, hd0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := hgs_pos j (by omega); have h2 := hgs_pos (j + 1) (by omega)
    have hlovR : gsSqR R (base + j) ≤ (287 / 200 : ℝ) * gsSqR R (base + (j + 1)) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov j hj); simpa using this
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (287 : ℝ) / 200 := by
      rw [div_le_iff₀ h2]; dsimp only [gsRatio]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have h3 := div_le_div_of_nonneg_right hlovR hc0.le
      rw [mul_div_assoc] at h3; exact h3
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_287_div_200_le_sr
  · rw [hd0, sub_zero]
    have hlast := hgs_pos (s - 1) (by omega)
    dsimp only [gsRatio] at hlast ⊢; rw [ite_eq_left (by omega)] at hlast ⊢
    exact Real.log_nonpos hlast.le ((div_le_one hc0).mpr hTrim)
  · intro m hm2 hmβ
    have hP0m : PrimalCleanFP cNum 10000 R base (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hP0
    have h := log_primal_of_cleanFP_slk hdet hcPos hlogC (base := base) (i := 0) (stop := m)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [Nat.add_zero] using hP0m) hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    simpa only [Nat.sub_zero] using h
  · intro m hm1 hm2
    have hPbm : PrimalCleanFP p3CNum 10000 R (base + (β₁ - 1)) (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hPb
    have h := log_primal_of_cleanFP_slk hdet hp3Pos hlogP3 (base := base) (i := β₁ - 1) (stop := m)
      (by omega) (by omega) (by omega) (by omega) hPbm hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · intro ap i hcond
    have hi2 : 2 ≤ i := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if i ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(i ≤ β₁) := by omega
        simp [hgt, h1]
    have hDsub : DualCleanFP cNum 10000 R (base + ap) (base + i + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) (by omega)
        (hDual i hi2 his)
    have hL2 : 2 ≤ i + 1 - ap := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hL106 : i + 1 - ap ≤ 114 := by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
    exact log_dual_of_cleanFP_slk hdet hcPos hlogC (base := base) (start := ap) (i := i)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) hL2 hL106 hDsub hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])

theorem slideDualProfileU_of_cleanFP_dualSlide {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap cNum p3CNum slk : Nat)
    (hcPos : 0 < cNum) (hp3Pos : 0 < p3CNum)
    (hlogC : Real.log ((10000 : ℝ) / (cNum : ℝ)) ≤ (slk : ℝ) / 16777216)
    (hlogP3 : Real.log ((10000 : ℝ) / (p3CNum : ℝ)) ≤ (pbSlackOf slk : ℝ) / 16777216)
    (hβ : 2 ≤ β₁) (hβ106 : β₁ ≤ 114) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hD0 : DualCleanFP cNum 10000 R (base + (s - β₁)) (base + s))
    (hDb : DualCleanFP p3CNum 10000 R (base + (s - min pbCap s)) (base + (s - β₁) + 1))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalCleanFP cNum 10000 R (base + (s - 1 - u)) (base + (s - if u ≤ β₁ then 1 else β₁)))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let dualGsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + (s - 1)) / gsSqR R (base + (s - 1 - u)) else 1
    SlideDualProfileU s β₁ pbCap 6059441 slk (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsSqR R (base + (s - 1)) := gsSqR_pos R hdet (by omega)
  let dFwd : Nat → ℝ := fun r => if r < s then Real.log (gsSqR R (base + r) / gsSqR R (base + (s - 1))) else 0
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsSqR R (base + (s - 1 - u)) := gsSqR_pos R hdet (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [ite_eq_left hu, ite_eq_left (by omega), Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  have hd0 : Real.log (dualGsRatio 0) = 0 := by
    dsimp only [dualGsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  refine ⟨hβ, hβ106, hpb_lo, hpb_hi, hs_lo, hs_hi, hd0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hp_pos : 0 < gsSqR R (base + p) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hp1_pos : 0 < gsSqR R (base + (p + 1)) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hlovR : gsSqR R (base + p) ≤ (287 / 200 : ℝ) * gsSqR R (base + (p + 1)) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov p (by dsimp [p]; omega)); simpa using this
    dsimp only [dFwd]; rw [ite_eq_left (by dsimp [p]; omega), ite_eq_left (by dsimp [p]; omega),
      Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsSqR R (base + p) / gsSqR R (base + (p + 1)) ≤ 287 / 200 := by
      rw [div_le_iff₀ hp1_pos]; exact hlovR
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_287_div_200_le_sr]
  · rw [hd0, sub_zero]
    dsimp only [dualGsRatio]; rw [ite_eq_left (by omega), Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · intro m hm2 hmβ
    rw [hd0, mul_zero, zero_sub]
    have hD0m : DualCleanFP cNum 10000 R (base + (s - m)) (base + (s - 1) + 1) := by
      have hsub := dualCleanFP_raise_left (a' := base + (s - m)) hdet (by omega) (by omega) hstop hD0
      simpa only [show base + (s - 1) + 1 = base + s by omega] using hsub
    have hlogD := log_dual_of_cleanFP_slk hdet hcPos hlogC (base := base) (start := s - m) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0m hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - 1 + 1 - (s - m) = m := by omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by
      dsimp only [dFwd]; rw [ite_eq_left (by omega), div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 m, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - m) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · intro m hm1 hm2
    dsimp only []
    let Lb := m - (β₁ - 1)
    have hDbm : DualCleanFP p3CNum 10000 R (base + (s - m)) (base + (s - β₁) + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by omega) (by omega) hDb
    have hlogD := log_dual_of_cleanFP_slk hdet hp3Pos hlogP3 (base := base) (start := s - m) (i := s - β₁)
      (by omega) (by omega) (by omega) (by omega) hDbm hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - β₁ + 1 - (s - m) = Lb := by dsimp [Lb]; omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - m) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat114 Lb + pbSlackOf slk) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]; linarith
  · intro ap u hcond
    dsimp only []
    have hu2 : 2 ≤ u := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hus : u < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if u ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(u ≤ β₁) := by omega
        simp [hgt, h1]
    let L := u + 1 - ap
    have hPsub : PrimalCleanFP cNum 10000 R (base + (s - 1 - u)) (base + (s - ap)) :=
      primalCleanFP_shrink_right (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
        (by omega) (by split_ifs <;> omega) (hPrimal u hu2 hus)
    have hlogP := log_primal_of_cleanFP_slk hdet hcPos hlogC (base := base) (i := s - 1 - u) (stop := s - ap)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega) hPsub hcLast dFwd
      (fun r hr => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - ap - (s - 1 - u) = L := by dsimp [L]; rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    dsimp only [] at hlogP; rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - ap), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat114 L + slk) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]; linarith

private theorem sd137_chk_85M :
    (List.range 85).all (fun j => if 2 ≤ j then decide (2 * j * (lnGbCENat114 j + 809523) ≤ (j - 1) * 85000000) else true) = true := by decide

private theorem sd137_chk_71M :
    (List.range 55).all (fun j => if 2 ≤ j then decide (2 * j * (lnGbCENat114 j + 809523) ≤ (j - 1) * 71000000) else true) = true := by decide

private theorem sd137_chk_70M_512 :
    (List.range 22).all (fun j => if 2 ≤ j then decide (2 * j * (lnGbCENat114 j + 11234460) ≤ (j - 1) * 70000000) else true) = true := by decide

private theorem sd137_chk_43M :
    (List.range 85).all (fun j => if 2 ≤ j then decide (lnGbCENat114 j + 809523 ≤ 43000000) else true) = true := by decide

private theorem sd137_chk_35M :
    (List.range 55).all (fun j => if 2 ≤ j then decide (lnGbCENat114 j + 809523 ≤ 35000000) else true) = true := by decide

private theorem sd137_chk_35M_512 :
    (List.range 23).all (fun j => if 2 ≤ j then decide (lnGbCENat114 j + 11234460 ≤ 35000000) else true) = true := by decide

/-- Unified bridge from unscaled `SlideDualProfileU` (covering L1@sp=2 `(21, 41, 11234460)`,
L2-hi `(42, 83, 809523)`, and L3 `(84, 136, 136449)`) + a clamped `SlideDualProfile137` provider
to BOTH `ChernoffProfileProvider s nodeCap gsRatio` AND `∀ j < s, gsLoBound s ≤ gsRatio j`! -/
theorem chernoffProvider137_of_profileU {s β₁ pbCap slk nodeCap : Nat} {gsRatio : Nat → ℝ}
    (hcfg : (β₁ = 21 ∧ pbCap = 41 ∧ slk = 11234460 ∧ s ≤ 42) ∨
            (β₁ = 42 ∧ pbCap = 83 ∧ slk = 809523 ∧ 77 ≤ s ∧ s ≤ 84) ∨
            (β₁ = 84 ∧ pbCap = 136 ∧ slk = 136449 ∧ s ≤ 137))
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileU s β₁ pbCap 6059441 slk (fun j => Real.log (gsRatio j)))
    (hprov : ∀ (g' : Nat → ℝ), (∀ j < s, 0 < g' j) →
      SlideDualProfile137 s β₁ pbCap 6059441 slk (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, gsLoBound s ≤ g' j)) :
    ChernoffProfileProvider s nodeCap gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := by
  have hs137 : s ≤ 137 := by rcases hcfg with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  let u0 : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hln_le43 : ∀ m, 2 ≤ m → m ≤ β₁ → ((lnGbCENat114 m + slk : Nat) : ℝ) ≤ 43000000 := fun m hm2 hmβ => by
    rcases hcfg with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _⟩
    · have h := List.all_eq_true.mp sd137_chk_35M_512 m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h; exact_mod_cast (by omega : lnGbCENat114 m + 11234460 ≤ 43000000)
    · have h := List.all_eq_true.mp sd137_chk_43M m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h; exact_mod_cast h
    · have h := List.all_eq_true.mp sd137_chk_43M m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h; exact_mod_cast (by omega : lnGbCENat114 m + 136449 ≤ 43000000)
  have hln_le35_pb : ∀ m, 2 ≤ m → m ≤ s - β₁ + 1 → ((lnGbCENat114 m + pbSlackOf slk : Nat) : ℝ) ≤ 35000000 := fun m hm2 hmhi => by
    rcases hcfg with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _⟩
    · have h := List.all_eq_true.mp sd137_chk_35M_512 m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h
      have hp : pbSlackOf 11234460 = 11234460 := by decide
      rw [hp]; exact_mod_cast h
    · have h := List.all_eq_true.mp sd137_chk_35M m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h
      have hp : pbSlackOf 809523 = 809523 := by decide
      rw [hp]; exact_mod_cast h
    · have h := List.all_eq_true.mp sd137_chk_35M m (List.mem_range.mpr (by omega))
      simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h
      have hp : pbSlackOf 136449 = 809523 := by decide
      rw [hp]; exact_mod_cast h
  have hneg_left_gen : ∀ j, j ≤ β₁ → -u0 j ≤ ((if β₁ = 21 then 70000000 else 85000000 : Nat) : ℝ) / 16777216 := fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0; have := hprof.hd0; dsimp [u0]; rw [this]; positivity
    · by_cases hj1 : j = 1
      · subst hj1
        have h1 := hprof.hlll 0 (by omega); have h0 := hprof.hd0
        dsimp [u0] at *; split_ifs <;> linarith
      · have hj2 : 2 ≤ j := by omega
        have hp := hprof.hp0 j hj2 hj
        have hd := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hj⟩)
        have hL : j + 1 - 1 = j := by omega
        simp only [hL, hprof.hd0, mul_zero, zero_sub] at hp hd
        have hjm1 : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        have hchkR : (2 : ℝ) * ((j * (lnGbCENat114 j + slk) : Nat) : ℝ) ≤
            ((j - 1 : Nat) : ℝ) * ((if β₁ = 21 then 70000000 else 85000000 : Nat) : ℝ) := by
          rcases hcfg with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _⟩
          · have hchk := List.all_eq_true.mp sd137_chk_70M_512 j (List.mem_range.mpr (by omega))
            simp only [hj2, ↓reduceIte, decide_eq_true_eq] at hchk
            have : 2 * (j * (lnGbCENat114 j + 11234460)) ≤ (j - 1) * 70000000 := by simpa [Nat.mul_assoc] using hchk
            exact_mod_cast this
          · have hchk := List.all_eq_true.mp sd137_chk_85M j (List.mem_range.mpr (by omega))
            simp only [hj2, ↓reduceIte, decide_eq_true_eq] at hchk
            have : 2 * (j * (lnGbCENat114 j + 809523)) ≤ (j - 1) * 85000000 := by simpa [Nat.mul_assoc] using hchk
            exact_mod_cast this
          · have hchk := List.all_eq_true.mp sd137_chk_85M j (List.mem_range.mpr (by omega))
            simp only [hj2, ↓reduceIte, decide_eq_true_eq] at hchk
            have h1 : 2 * (j * (lnGbCENat114 j + 136449)) ≤ 2 * (j * (lnGbCENat114 j + 809523)) := by
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left j (by omega))
            have h2 : 2 * (j * (lnGbCENat114 j + 809523)) ≤ (j - 1) * 85000000 := by simpa [Nat.mul_assoc] using hchk
            exact_mod_cast (h1.trans h2)
        dsimp [u0] at *; nlinarith
  have hneg_left : ∀ j, j ≤ β₁ → -u0 j ≤ (85000000 : ℝ) / 16777216 := fun j hj => by
    have h := hneg_left_gen j hj; split_ifs at h <;> linarith
  have hneg_all_gen : ∀ j < s, -u0 j ≤ ((if β₁ = 21 then 140000000 else 156000000 : Nat) : ℝ) / 16777216 := fun j hj => by
    by_cases hle : j ≤ β₁
    · have h := hneg_left_gen j hle; split_ifs at h ⊢ <;> linarith
    · have hj_gt : β₁ < j := by omega
      have hpb := hprof.hpb j hj_gt (by rcases hcfg with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega)
      have hd := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_gt, hj⟩)
      have hLb1 : j - (β₁ - 1) = j + 1 - β₁ := by omega
      have hLb2 : j + 1 - β₁ = j - β₁ + 1 := by omega
      simp only [hLb1, hLb2] at hpb hd
      have hposL : (0 : ℝ) < ((j - β₁ + 1 - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - β₁ + 1 - 1 by omega)
      have hdiff : u0 (β₁ - 1) - u0 j ≤ ((if β₁ = 21 then 70000000 else 71000000 : Nat) : ℝ) / 16777216 := by
        have hchkR : ((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + pbSlackOf slk) : Nat) +
            ((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + slk) : Nat) ≤
            (j - β₁ + 1 - 1) * (if β₁ = 21 then 70000000 else 71000000) := by
          rcases hcfg with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _⟩
          · have hp : pbSlackOf 11234460 = 11234460 := by decide
            rw [hp]
            have hchk := List.all_eq_true.mp sd137_chk_70M_512 (j - 21 + 1) (List.mem_range.mpr (by omega))
            simp only [show 2 ≤ j - 21 + 1 by omega, ↓reduceIte, decide_eq_true_eq] at hchk
            rw [← Nat.two_mul, ← Nat.mul_assoc]; exact hchk
          · have hp : pbSlackOf 809523 = 809523 := by decide
            rw [hp]
            have hchk := List.all_eq_true.mp sd137_chk_71M (j - 42 + 1) (List.mem_range.mpr (by omega))
            simp only [show 2 ≤ j - 42 + 1 by omega, ↓reduceIte, decide_eq_true_eq] at hchk
            rw [← Nat.two_mul, ← Nat.mul_assoc]; exact hchk
          · have hp : pbSlackOf 136449 = 809523 := by decide
            rw [hp]
            have hchk := List.all_eq_true.mp sd137_chk_71M (j - 84 + 1) (List.mem_range.mpr (by omega))
            simp only [show 2 ≤ j - 84 + 1 by omega, ↓reduceIte, decide_eq_true_eq] at hchk
            have hle1 : (j - 84 + 1) * (lnGbCENat114 (j - 84 + 1) + 136449) ≤
                (j - 84 + 1) * (lnGbCENat114 (j - 84 + 1) + 809523) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : (j - 84 + 1) * (lnGbCENat114 (j - 84 + 1) + 809523) +
                (j - 84 + 1) * (lnGbCENat114 (j - 84 + 1) + 809523) ≤ (j - 84 + 1 - 1) * 71000000 := by
              rw [← Nat.two_mul, ← Nat.mul_assoc]; exact hchk
            exact (Nat.add_le_add_left hle1 _).trans h2
        have hchkRR : (((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + pbSlackOf slk) : Nat) : ℝ) +
            (((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + slk) : Nat) : ℝ) ≤
            ((j - β₁ + 1 - 1 : Nat) : ℝ) * ((if β₁ = 21 then 70000000 else 71000000 : Nat) : ℝ) := by
          exact_mod_cast hchkR
        dsimp [u0] at *; nlinarith
      have hLprev := hneg_left_gen (β₁ - 1) (by omega)
      split_ifs at hdiff hLprev ⊢ <;> linarith
  have hneg_all : ∀ j < s, -u0 j ≤ (156000000 : ℝ) / 16777216 := fun j hj => by
    have h := hneg_all_gen j hj; split_ifs at h <;> linarith
  have hgs_unscaled : ∀ j < s, gsLoBound s ≤ gsRatio j := fun j hj => by
    rcases hcfg with ⟨rfl, _, rfl, hs42⟩ | ⟨rfl, _, rfl, hs77, _⟩ | ⟨rfl, _, rfl, _⟩
    · refine (gsLoBound_le_67 s).trans ?_
      have hneg : -u0 j ≤ (140870912 : ℝ) / 16777216 := by
        have h := hneg_all_gen j hj; simp only [↓reduceIte] at h; linarith
      have hexp := exp_le_67sq_fast (-u0 j) hneg
      dsimp [u0] at hexp; rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
      have hp := hpos j hj; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67 ^ 2)]
      have hm := mul_le_mul_of_nonneg_left hexp hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    · have hgs_eq : gsLoBound s = (1 : ℝ) / 122 ^ 2 := by unfold gsLoBound; rw [ite_eq_right (by omega)]
      rw [hgs_eq]
      have hexp := exp_le_122sq_fast (-u0 j) (by linarith [hneg_all j hj])
      dsimp [u0] at hexp; rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
      have hp := hpos j hj; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
      have hm := mul_le_mul_of_nonneg_left hexp hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    · have hgs_eq : gsLoBound s = (1 : ℝ) / 122 ^ 2 := by unfold gsLoBound; rw [ite_eq_right (by omega)]
      rw [hgs_eq]
      have hexp := exp_le_122sq_fast (-u0 j) (by linarith [hneg_all j hj])
      dsimp [u0] at hexp; rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp
      have hp := hpos j hj; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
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
      rw [hprof.hd0, mul_zero, zero_sub] at hp
      have h43 := hln_le43 m0 hm2 hleβ
      have hmul : ((m0 * (lnGbCENat114 m0 + slk) : Nat) : ℝ) ≤ (m0 : ℝ) * 43000000 := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
      dsimp [u0]; linarith
    · have hpart1 : -(∑ j ∈ Finset.Ico 1 β₁, u0 j) ≤ (β₁ : ℝ) * (43000000 / 16777216 : ℝ) := by
        have hp := hprof.hp0 β₁ hprof.hβ le_rfl
        rw [hprof.hd0, mul_zero, zero_sub] at hp
        have h43 := hln_le43 β₁ hprof.hβ le_rfl
        have hmul : ((β₁ * (lnGbCENat114 β₁ + slk) : Nat) : ℝ) ≤ (β₁ : ℝ) * 43000000 := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
        dsimp [u0]; linarith
      have hpb_sum : ∀ m, β₁ < m → m ≤ min pbCap s →
          -(∑ j ∈ Finset.Ico β₁ m, u0 j) ≤
            (((m - β₁ : Nat) : ℝ) * 120000000 + 35000000) / 16777216 := fun m hm_gt hm_le => by
        have hpb := hprof.hpb m hm_gt hm_le
        have hLb_eq : m - (β₁ - 1) = m - β₁ + 1 := by omega
        have hLb_m1 : m - (β₁ - 1) - 1 = m - β₁ := by omega
        simp only [hLb_m1] at hpb
        have h35 := hln_le35_pb (m - (β₁ - 1)) (by omega) (by omega)
        have hmul35 : (((m - (β₁ - 1)) * (lnGbCENat114 (m - (β₁ - 1)) + pbSlackOf slk) : Nat) : ℝ) ≤
            (((m - β₁ : Nat) : ℝ) + 1) * 35000000 := by
          rw [Nat.cast_mul]
          have hm1 : ((m - (β₁ - 1) : Nat) : ℝ) = ((m - β₁ : Nat) : ℝ) + 1 := by exact_mod_cast hLb_eq
          rw [hm1]
          exact mul_le_mul_of_nonneg_left h35 (by positivity)
        have hβ1_lo := hneg_left (β₁ - 1) (by omega)
        have hterm1 : ((m - β₁ : Nat) : ℝ) * (-u0 (β₁ - 1)) ≤ ((m - β₁ : Nat) : ℝ) * (85000000 / 16777216 : ℝ) :=
          mul_le_mul_of_nonneg_left hβ1_lo (Nat.cast_nonneg _)
        dsimp [u0] at *; linarith
      by_cases hlepb : m0 ≤ min pbCap s
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0)]
        have hpart2 := hpb_sum m0 (by omega) hlepb
        have hnat : β₁ * 43000000 + (m0 - β₁) * 120000000 + 35000000 ≤ m0 * 83886080 := by
          rcases hcfg with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega
        have hR : (β₁ : ℝ) * 43000000 + ((m0 - β₁ : Nat) : ℝ) * 120000000 + 35000000 ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0),
            ← Finset.sum_Ico_consecutive u0 (by omega : β₁ ≤ m0 - 1) (by omega : m0 - 1 ≤ m0)]
        have hsing : Finset.Ico (m0 - 1) m0 = {m0 - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]
        have hpart2 := hpb_sum (m0 - 1) (by omega) (by rcases hcfg with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega)
        have hlast := hneg_all (m0 - 1) (by omega)
        have hnat : β₁ * 43000000 + (m0 - 1 - β₁) * 120000000 + 35000000 + 156000000 ≤ m0 * 83886080 := by
          rcases hcfg with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega
        have hR : (β₁ : ℝ) * 43000000 + ((m0 - 1 - β₁ : Nat) : ℝ) * 120000000 + 35000000 + 156000000 ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
  refine ⟨?_, hgs_unscaled⟩
  intro scale hsc_lo hub hlb
  have hsc_pos : 0 < scale := lt_of_lt_of_le (by norm_num) hsc_lo
  have hln_eq137 : ∀ d, d ≤ 114 → lnGbCENat137 d = lnGbCENat114 d := fun d hd => by
    unfold lnGbCENat137 lnGbCENat132 lnGbCENat128
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hd]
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
    · have hgb1 : (1 : ℝ) ≤ (gammaBarRatCE137 m0 : ℝ) := by
        exact_mod_cast gammaBarRatCE137_ge_one (by omega) (by omega)
      have hprod_pos : 0 < ∏ j ∈ Finset.range m0, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hge1 : (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
        have hr_pos : 0 < (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
          Real.rpow_pos_of_pos hprod_pos _
        have hfac : (1 : ℝ) ≤ (1010 / 1000 : ℝ) * (gammaBarRatCE137 m0 : ℝ) := by nlinarith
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
  have hprof137 : SlideDualProfile137 s β₁ pbCap 6059441 slk (fun j => Real.log (g' j)) := {
    hβ := hprof.hβ, hβ128 := by omega, hpb_lo := hprof.hpb_lo, hpb_hi := hprof.hpb_hi,
    hs_lo := hs_lo, hs_hi := hs_hi, hs137 := hs137,
    hu0_lo := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_lo,
    hu0_hi := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_hi,
    hlll := fun j hj => by
      rw [hlog_g' j (by omega), hlog_g' (j + 1) (by omega)]
      have := hprof.hlll j hj; dsimp [u0]; linarith,
    htrim := by
      rw [hlog_g' (s - 1) (by omega), hlog_g' 0 (by omega)]
      have := hprof.htrim; dsimp [u0]; linarith,
    hp0 := fun m hm2 hmβ => by
      rw [hlog_g' 0 (by omega), hln_eq137 m (by omega)]
      have hsum : ∑ j ∈ Finset.Ico 1 m, Real.log (g' j) =
          (∑ j ∈ Finset.Ico 1 m, u0 j) + ((m - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [hsum]; dsimp [u0]
      have := hprof.hp0 m hm2 hmβ; linarith,
    hpb := fun m hm_gt hm_le => by
      dsimp only
      have hLb_le : m - (β₁ - 1) ≤ 114 := by omega
      rw [hlog_g' (β₁ - 1) (by omega), hln_eq137 (m - (β₁ - 1)) hLb_le]
      have hsum : ∑ j ∈ Finset.Ico β₁ m, Real.log (g' j) =
          (∑ j ∈ Finset.Ico β₁ m, u0 j) + ((m - (β₁ - 1) - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show m - (β₁ - 1) - 1 = m - β₁ by omega]
      rw [hsum]
      have := hprof.hpb m hm_gt hm_le; dsimp [u0]; linarith,
    hdual := fun ap i hcond => by
      dsimp only
      have hL_le : i + 1 - ap ≤ 114 := by rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [hlog_g' i (by rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega), hln_eq137 (i + 1 - ap) hL_le]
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
      have hlog := Real.log_le_log (div_pos one_pos hsc_pos) hubm
      rw [Real.log_div one_ne_zero hsc_pos.ne', Real.log_one, zero_sub,
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hprod_pos _).ne',
          Real.log_rpow hprod_pos,
          Real.log_prod (fun j hj => (hpos j (by have := Finset.mem_range.mp hj; omega)).ne')] at hlog
      have hcl_sp := lnClampNat137_spec hm2 (hms.trans hs137)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmul := mul_le_mul_of_nonneg_left (hlog.trans (add_le_add hcl_sp le_rfl)) hm_pos.le
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      have hcast : ((m * lnClampNat137 m : Nat) : ℝ) / 16777216 = (m : ℝ) * ((lnClampNat137 m : ℝ) / 16777216) := by
        rw [Nat.cast_mul]; ring
      rw [hcast]; dsimp [u0]; linarith
  }
  obtain ⟨⟨ch, hch_ub, _, hch_c, hch_f0⟩, _⟩ := hprov g' hg'_pos hprof137
  exact ⟨scale, ChernoffProfile.toRM ch, Or.inr ⟨rfl, hsc_150⟩, hch_ub, hch_c, hch_f0⟩

/-- Fixed-point Tail-Trim comparison (`999 * D[pivot] ≤ 1000 * D[j]`) implies `(993/1000) * gsSqR pivot ≤ gsSqR j`. -/
private theorem trim_cmp_ge_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hi : i < k) (hj : j < k)
    (hei : (9999999 / 10000000 : ℝ) * (gsSqQ R i hi : ℝ) ≤ (D i : ℝ) / (2 : ℝ) ^ FP_P)
    (hej : (D j : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R j hj : ℝ))
    (hge : 999 * D i ≤ 1000 * D j) :
    (993 / 1000 : ℝ) * gsSqR R i ≤ gsSqR R j := by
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
private theorem trim_cmp_lt_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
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

/-- Strict product drop on `bD[b1] * bD[b2] * bD[b3]` when all 3 are non-increasing and one drops `< dropNum/1000`. -/
theorem bD_triple_drop {k b1 b2 b3 dropNum : Nat} {R R' : Fin k → Fin k → Int}
    (hdropPos : 0 < dropNum)
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k)
    (hle1 : bD (gramMat R') b1 ≤ bD (gramMat R) b1)
    (hle2 : bD (gramMat R') b2 ≤ bD (gramMat R) b2)
    (hle3 : bD (gramMat R') b3 ≤ bD (gramMat R) b3)
    (hdrop : (1000 : Int) * bD (gramMat R') b1 < (dropNum : Int) * bD (gramMat R) b1 ∨
             (1000 : Int) * bD (gramMat R') b2 < (dropNum : Int) * bD (gramMat R) b2 ∨
             (1000 : Int) * bD (gramMat R') b3 < (dropNum : Int) * bD (gramMat R) b3) :
    (1000 : Int) * (bD (gramMat R') b1 * bD (gramMat R') b2 * bD (gramMat R') b3) <
      (dropNum : Int) * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
  have hp1 := bD_gram_pos R hdet hb1; have hp2 := bD_gram_pos R hdet hb2; have hp3 := bD_gram_pos R hdet hb3
  have hp1' := bD_gram_pos R' hdet' hb1; have hp2' := bD_gram_pos R' hdet' hb2; have hp3' := bD_gram_pos R' hdet' hb3
  have hdn : (0 : Int) < (dropNum : Int) := by exact_mod_cast hdropPos
  rcases hdrop with hd1 | hd2 | hd3
  · have h23 : bD (gramMat R') b2 * bD (gramMat R') b3 ≤ bD (gramMat R) b2 * bD (gramMat R) b3 :=
      mul_le_mul hle2 hle3 hp3'.le hp2.le
    have h1 : (1000 * bD (gramMat R') b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) <
        ((dropNum : Int) * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd1 (mul_pos hp2' hp3')
    have h2 : ((dropNum : Int) * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) ≤
        ((dropNum : Int) * bD (gramMat R) b1) * (bD (gramMat R) b2 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h23 (mul_pos hdn hp1).le
    linarith
  · have h13 : bD (gramMat R') b1 * bD (gramMat R') b3 ≤ bD (gramMat R) b1 * bD (gramMat R) b3 :=
      mul_le_mul hle1 hle3 hp3'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) <
        ((dropNum : Int) * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd2 (mul_pos hp1' hp3')
    have h2 : ((dropNum : Int) * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) ≤
        ((dropNum : Int) * bD (gramMat R) b2) * (bD (gramMat R) b1 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h13 (mul_pos hdn hp2).le
    linarith
  · have h12 : bD (gramMat R') b1 * bD (gramMat R') b2 ≤ bD (gramMat R) b1 * bD (gramMat R) b2 :=
      mul_le_mul hle1 hle2 hp2'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) <
        ((dropNum : Int) * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) :=
      mul_lt_mul_of_pos_right hd3 (mul_pos hp1' hp2')
    have h2 : ((dropNum : Int) * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) ≤
        ((dropNum : Int) * bD (gramMat R) b3) * (bD (gramMat R) b1 * bD (gramMat R) b2) :=
      mul_le_mul_of_nonneg_left h12 (mul_pos hdn hp3).le
    linarith

theorem powDrop_step {dropNum rem : Nat} {x y : Int} (hdropPos : 0 < dropNum)
    (hpow : (dropNum : Int) ^ (rem + 1) * x < (1000 : Int) ^ (rem + 1))
    (hdrop : (1000 : Int) * y < (dropNum : Int) * x) :
    (dropNum : Int) ^ rem * y < (1000 : Int) ^ rem := by
  have hdn : (0 : Int) < (dropNum : Int) := by exact_mod_cast hdropPos
  have hmul := mul_lt_mul_of_pos_left hdrop (pow_pos hdn rem)
  have hL : (dropNum : Int) ^ rem * ((1000 : Int) * y) = (1000 : Int) * ((dropNum : Int) ^ rem * y) := by ring
  have hR : (dropNum : Int) ^ rem * ((dropNum : Int) * x) = (dropNum : Int) ^ (rem + 1) * x := by rw [pow_succ]; ring
  have h1000 : (1000 : Int) ^ (rem + 1) = (1000 : Int) * (1000 : Int) ^ rem := by rw [pow_succ']
  linarith

-- =====================================================================
-- 2. `SlideRunMod`, `FrameHdr`, Stack & Cycle Bounds
-- =====================================================================

/-- Memory modified by `fp_slide_run` invoked at stack depth `sp`:
`DirectRunMod`, `sd_sp` (`db + 192`), and stack frames `slot ∈ [sp, 2)` (never ancestor frames `< sp`,
except their `dirty` flags already in `DirtyMod ⊆ DirectRunMod`). -/
def SlideRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  DirectRunMod dlay addr ∨
  addr = dlay.db + 192 ∨
  (∃ slot : Nat, sp ≤ slot ∧ slot < 3 ∧ InRange addr (dlay.frameAddr slot) (dlay.frameAddr slot + 80))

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
  have h1 : dlay.db + 496 ≤ dlay.dualSlot 20 := by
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
    (dlay : FPSlideDualLayout regions k inL outL) (hsl : slot < sp) (hsl2 : slot < 3) (hoff : off < 64) :
    ¬ SlideRunMod dlay sp (dlay.frameAddr slot + off) := by
  rintro (h | h | ⟨sl', hsl', _, hrg⟩)
  · rcases h with hds | h232 | h240
    · exact not_directStepMod_ctrl dlay
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold InRange FPSlideDualLayout.frameAddr; omega)
        (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h|h) <;> omega) hds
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
    (hsl : slot < sp) (hsl2 : slot < 3)
    (hhdr : FrameHdr dlay slot ret mode base stop b1 cut rep s)
    (hmem : MemExcept s s' (SlideRunMod dlay sp)) :
    FrameHdr dlay slot ret mode base stop b1 cut rep s' := by
  have hlt := dlay.db_lt_pow64
  have hkeep : ∀ off < 64, rdW s' (dlay.frameAddr slot + off) = rdW s (dlay.frameAddr slot + off) := fun off hoff =>
    hmem _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay hsl hsl2 hoff)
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

/-- 3-way split loop cycle budget:
- `2..q1` use `cySmall`,
- `q1+1..q2` use `cyMid`,
- `q2+1..` use `cyLarge`. -/
def cyLoopSplit3 (rem q1 q2 cySmall cyMid cyLarge : Nat) : Nat :=
  min rem (q1 - 1) * (75 + cySmall) +
    min (rem - min rem (q1 - 1)) (q2 - q1) * (75 + cyMid) +
    (rem - min rem (q1 - 1) - min (rem - min rem (q1 - 1)) (q2 - q1)) * (75 + cyLarge)

theorem cyLoopSplit3_zero (q1 q2 cySmall cyMid cyLarge : Nat) :
    cyLoopSplit3 0 q1 q2 cySmall cyMid cyLarge = 0 := by
  simp [cyLoopSplit3]

theorem cyLoopSplit3_succ (rem' q1 q2 cySmall cyMid cyLarge : Nat) (hq1 : 2 ≤ q1) (hq2 : q1 ≤ q2) :
    (75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) +
      cyLoopSplit3 rem' q1 q2 cySmall cyMid cyLarge =
      cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
  unfold cyLoopSplit3
  by_cases h1 : rem' + 2 ≤ q1
  · rw [ite_eq_left h1]
    have ha : min rem' (q1 - 1) = rem' := Nat.min_eq_left (by omega)
    have hb : min (rem' + 1) (q1 - 1) = rem' + 1 := Nat.min_eq_left (by omega)
    rw [ha, hb, Nat.sub_self, Nat.sub_self]
    simp only [Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, zero_mul, add_zero]; ring
  · rw [ite_eq_right h1]
    have ha : min rem' (q1 - 1) = q1 - 1 := Nat.min_eq_right (by omega)
    have hb : min (rem' + 1) (q1 - 1) = q1 - 1 := Nat.min_eq_right (by omega)
    by_cases h2 : rem' + 2 ≤ q2
    · rw [ite_eq_left h2, ha, hb]
      have hc : min (rem' - (q1 - 1)) (q2 - q1) = rem' - (q1 - 1) := Nat.min_eq_left (by omega)
      have hd : min (rem' + 1 - (q1 - 1)) (q2 - q1) = rem' + 1 - (q1 - 1) := Nat.min_eq_left (by omega)
      rw [hc, hd, Nat.sub_self, Nat.sub_self,
          show rem' + 1 - (q1 - 1) = (rem' - (q1 - 1)) + 1 by omega]
      simp only [zero_mul, add_zero]; ring
    · rw [ite_eq_right h2, ha, hb]
      have hc : min (rem' - (q1 - 1)) (q2 - q1) = q2 - q1 := Nat.min_eq_right (by omega)
      have hd : min (rem' + 1 - (q1 - 1)) (q2 - q1) = q2 - q1 := Nat.min_eq_right (by omega)
      rw [hc, hd, show rem' + 1 - (q1 - 1) - (q2 - q1) = (rem' - (q1 - 1) - (q2 - q1)) + 1 by omega]; ring

theorem cyLoopSplit3_single_le (rem' q1 q2 cySmall cyMid cyLarge : Nat) (hq1 : 2 ≤ q1) (hq2 : q1 ≤ q2) :
    (75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) ≤
      cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
  rw [← cyLoopSplit3_succ rem' q1 q2 cySmall cyMid cyLarge hq1 hq2]; omega

theorem cyLoopSplit3_mono_rem {r1 r2 q1 q2 cySmall cyMid cyLarge : Nat} (hq1 : 2 ≤ q1) (hq2 : q1 ≤ q2) (h : r1 ≤ r2) :
    cyLoopSplit3 r1 q1 q2 cySmall cyMid cyLarge ≤ cyLoopSplit3 r2 q1 q2 cySmall cyMid cyLarge := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [← cyLoopSplit3_succ m q1 q2 cySmall cyMid cyLarge hq1 hq2]; omega

theorem cyLoopSplit3_le_of_le_small {r1 r2 q1a q2a q1b q2b s1 m1 l1 s2 m2 l2 : Nat}
    (hr : r1 ≤ r2) (hs1 : s1 ≤ s2) (hm1 : m1 ≤ s2) (hl1 : l1 ≤ s2) (hsm2 : s2 ≤ m2) (hsl2 : s2 ≤ l2) :
    cyLoopSplit3 r1 q1a q2a s1 m1 l1 ≤ cyLoopSplit3 r2 q1b q2b s2 m2 l2 := by
  unfold cyLoopSplit3
  set c1a := min r1 (q1a - 1)
  set c2a := min (r1 - c1a) (q2a - q1a)
  set c1b := min r2 (q1b - 1)
  set c2b := min (r2 - c1b) (q2b - q1b)
  have hle1 : c1a * (75 + s1) + c2a * (75 + m1) + (r1 - c1a - c2a) * (75 + l1) ≤
      c1a * (75 + s2) + c2a * (75 + s2) + (r1 - c1a - c2a) * (75 + s2) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega))
  have hsum_a : c1a + c2a + (r1 - c1a - c2a) = r1 := by
    have h1 : c1a ≤ r1 := Nat.min_le_left _ _
    have h2 : c2a ≤ r1 - c1a := Nat.min_le_left _ _
    omega
  have heq_a : c1a * (75 + s2) + c2a * (75 + s2) + (r1 - c1a - c2a) * (75 + s2) = r1 * (75 + s2) := by
    rw [← Nat.add_mul, ← Nat.add_mul, hsum_a]
  have hr12 : r1 * (75 + s2) ≤ r2 * (75 + s2) := Nat.mul_le_mul_right _ hr
  have hsum_b : c1b + c2b + (r2 - c1b - c2b) = r2 := by
    have h1 : c1b ≤ r2 := Nat.min_le_left _ _
    have h2 : c2b ≤ r2 - c1b := Nat.min_le_left _ _
    omega
  have heq_b : r2 * (75 + s2) = c1b * (75 + s2) + c2b * (75 + s2) + (r2 - c1b - c2b) * (75 + s2) := by
    rw [← Nat.add_mul, ← Nat.add_mul, hsum_b]
  have hle2 : c1b * (75 + s2) + c2b * (75 + s2) + (r2 - c1b - c2b) * (75 + s2) ≤
      c1b * (75 + s2) + c2b * (75 + m2) + (r2 - c1b - c2b) * (75 + l2) :=
    Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
  exact hle1.trans (heq_a ▸ (hr12.trans (heq_b ▸ hle2)))

/-- Cycle budget for ONE inner pass `P0 + P1 + P2 + P3` at a frame of size `≤ maxS` with 3-way split `2 ≤ q1 ≤ q2 < b1`. -/
def cySDPass (k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 : Nat) : Nat :=
  220 + (75 + cyLarge) +
    cyLoopSplit3 (maxS - 1 - b1) q1 q2 cySmall cyMid cyLarge +
    cyLoopSplit3 (b1 - 1) q1 q2 cySmall cyMid cyLarge +
    cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3

/-- Cycle budget for ONE complete `Trim + Final` phase (excluding inner passes). -/
def cySDTail (k maxS maxSwaps BuP BuD nodeCapFinal : Nat) : Nat :=
  60 + cySDTrim maxS + cyDirectStep k maxS maxSwaps BuP BuD nodeCapFinal

/-- Cycle budget for a `SlideDual` frame (`rep = 0` executes `Final` AT MOST ONCE!). -/
def cySDFrame (k maxS b1 q1 q2 maxSwaps BuP BuD fuel1 fuel3 cySmall cyMid cyLarge nodeCapP3 nodeCapFinal rep : Nat) : Nat :=
  if rep = 0 then
    140 + (fuel3 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
  else
    120 + (fuel1 + 1) *
      (40 + (fuel3 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)

/-- Level-0 (`s ≤ 21`, `rep ∈ {0, 1}`): `lbl_fp_slide_run` jumps to `lbl_fp_direct_run`. -/
def cySlideLvl0 (k q maxSwaps BuP BuD fuel1 nodeCap rep : Nat) : Nat :=
  10 + cyDirectRun k q maxSwaps BuP BuD fuel1 nodeCap rep

-- =====================================================================
-- 3. Verified Tail-Trim Loops (`run_sd_trim_p` 2574..2610, `run_sd_trim_d` 2619..2656)
-- =====================================================================

/-- Memory modified by Tail-Trim: only `slot 16`, `slot 18`, and `frame[sp] + 56`. -/
def TrimMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W) ∨
  InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W) ∨
  addr = dlay.frameAddr sp + 56

theorem trimMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsp : sp < 3) {addr : Nat}
    (h : TrimMod dlay sp addr) : SlideRunMod dlay sp addr := by
  have hord : dlay.sb + 128 ≤ dlay.slot 16 ∧ dlay.slot 16 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.sb + 128 ≤ dlay.slot 18 ∧ dlay.slot 18 + 8 * FP_L_W ≤ dlay.slot 20 := by
    simp only [FPLayout.slot, FPLayout.tb]; omega
  rcases h with h | h | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)

theorem not_trimMod_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    ¬ TrimMod dlay sp (dlay.dAddr j + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.dAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

theorem not_trimMod_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ TrimMod dlay sp (dlay.bAddr r c + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.bAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

theorem not_trimMod_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    ¬ TrimMod dlay sp (dlay.muAddr i j + 8 * l) := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.muAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

theorem not_trimMod_db_ne56 {regions : MemoryRegions} {k inL outL sp addr : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hge : dlay.db ≤ addr) (hne : addr ≠ dlay.frameAddr sp + 56) :
    ¬ TrimMod dlay sp addr := by
  have he := dlay.enumEnd_eq
  rintro (h | h | h)
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · exact hne h

theorem not_eq_frameDirty_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    dlay.bAddr r c + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have h2 : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have h3 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

theorem not_eq_frameDirty_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have h2 : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase]; omega

theorem not_eq_frameDirty_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have h2 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega

theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

/-- Verified Primal Tail-Trim loop (`lbl_sd_trim_p = 2574..2610`). -/
theorem run_sd_trim_p {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 3) (hbase_cut : base < cut) (hstop : stop ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < k), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ)) :
    ∀ (rem : Nat) (s : State),
      cut + rem ≤ stop →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_p) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 0 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimStop : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut ≤ trimStop ∧ trimStop ≤ cut + rem ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimStop ∧
        (∀ j, trimStop ≤ j → j < cut + rem → (993 / 1000 : ℝ) * gsSqR R base ≤ gsSqR R j) ∧
        ((trimStop = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean) ∧
           sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp)) ∨
         (cut < trimStop ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_p) ∧
           gsSqR R (trimStop - 1) ≤ gsSqR R base)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha16] at hf_16r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3223) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3223
      (pc_jal_bwd (idx := 3223) (off := 2091940) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3224) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3224
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3225) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3225
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3226) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_3226
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3226) (off := 344) (target := 3312) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit3]) (by simp [cyLoopSplit3]),
      le_rfl, by omega, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v))⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut + (rem' + 1)
    have hcur_gt : cut < cur := by dsimp [cur]; omega
    have hcur_le : cur ≤ k := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3223) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3223
      (pc_jal_bwd (idx := 3223) (off := 2091940) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3224) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3224
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3225) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3225
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    -- 2577: BGE x29, x28 not taken (cut < cur)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3226) (target := 3227) (by omega) hpc3 dec_3226
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_gt, rfl⟩)
    -- 2578..2586: slot 16 := 1000 * D[cur - 1]
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3227) (a := cur) (off := 1)
      (by omega) hpc4 dec_3227 ((hr4 .x28).trans hx28_3) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 3228) (by omega) hpc5 dec_3228 hx7_5 ((hr5 .x18 (by decide)).trans hregs4.hx18) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3229) (by omega) hpc6 dec_3229
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans hregs4.hx23)) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans (hr5 r hne.1))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3230) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_3230 dec_3231 dec_3232
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3233) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_3233 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 3234) (by omega) hpc9 dec_3234
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3235) (target := lbl_bi_mul_small) (by omega) hpc10 dec_3235
      (pc_jal_bwd (idx := 3235) (off := 2087240) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (cur - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 3236) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : cur - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (cur - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (cur - 1) (by omega)
      have hge0 : 0 ≤ D (cur - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (cur - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (cur - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    -- 2587..2596: slot 18 := 999 * D[base]
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 3236) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_3236
      (pc_jal_bwd (idx := 3236) (off := 2091888) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 3237) (addr := dlay.frameAddr sp + 16) (by omega) hpc13 dec_3237
      (by rw [hx6_13v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 base := by
      rw [hx7_14, rdW_of_mem_eq hm13, hmem_s_12 _ (by unfold FPSlideDualLayout.frameAddr; omega)
        (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)), hhdr.hbase]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 3238) (by omega) hpc14 dec_3238 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3239) (by omega) hpc15 dec_3239
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3240) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_3240 dec_3241 dec_3242
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3243) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_3243 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 3244) (by omega) hpc18 dec_3244
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 3245) (target := lbl_bi_mul_small) (by omega) hpc19 dec_3245
      (pc_jal_bwd (idx := 3245) (off := 2087200) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_db : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr base := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 3246) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok (by omega : base < k)).toRead (Or.inr (Or.inl hsl18_lt_db)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D base := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdb20 : getS s20 (dlay.dAddr base) FP_L_W = D base := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok (by omega : base < k)).lt_pow64; omega)
          (not_trimMod_dAddr dlay (by omega) hl)).trans (hD base (by omega))
      rw [hdb20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err base (by omega)
      have hge0 : 0 ≤ D base := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D base * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D base * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    -- 2597..2604: bi_cmp_s(slot 16, slot 18, FP_L_W)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3246) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_3246 dec_3247 dec_3248
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3249) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_3249 dec_3250 dec_3251
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 3252) (by omega) hpc23 dec_3252
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 3253) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_3253
      (pc_jal_bwd (idx := 3253) (off := 2084864) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 3254)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := ((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    by_cases hlt : 1000 * D (cur - 1) < 999 * D base
    · -- Break to `lbl_sd_final_p (2611)`!
      have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3254) (target := lbl_sd_final_p) (by omega) hpc26 dec_3254
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 3254) (off := 24) (target := 3260) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      have hgs_le := trim_cmp_lt_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.2 (hD_err (cur - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        hcur_gt.le, le_rfl, hregs27, hmem_s_27, h56_27, fun _ h1 h2 => by omega,
        Or.inr ⟨hcur_gt, hpc27, hgs_le⟩⟩
    · -- Continue trimming: `fp[56] := cur - 1`, loop back to `2574`, apply `ih`!
      have hge : 999 * D base ≤ 1000 * D (cur - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3254) (target := 3255) (by omega) hpc26 dec_3254 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 3255) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_3255
        (pc_jal_bwd (idx := 3255) (off := 2091812) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 3256) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_3256
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3257) (a := cur) (off := 1)
        (by omega) hpc29 dec_3257 (by rw [hx28_29, rdW_of_mem_eq hm28, h56_27]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 3258) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_3258
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 3259) (target := lbl_sd_trim_p) (by omega) hpc31 dec_3259
        (pc_jal_bwd (idx := 3259) (off := 2097008) (target := 3223) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 0 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem') := by
        have hsub : cur - 1 = cut + rem' := rfl
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, hsub]
      obtain ⟨sf, trimStop, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_trimMod_dAddr dlay hj hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.1 (hD_err (cur - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimStop, (hiter.thenDo rf).mono hcy_all hcy_all, htlo, by omega, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_last : j = cut + rem'
      · subst hj_last; exact hgs_cur
      · exact htrf j hj1 (by omega)

/-- Verified Dual Tail-Trim loop (`lbl_sd_trim_d = 2619..2656`). -/
theorem run_sd_trim_d {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 3) (hcut_stop : cut < stop) (hstop : stop ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < k), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ)) :
    ∀ (rem : Nat) (s : State),
      rem ≤ cut →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_d) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 1 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimBase : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut - rem ≤ trimBase ∧ trimBase ≤ cut ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimBase ∧
        (∀ j, cut - rem ≤ j → j < trimBase → (993 / 1000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) ∧
        ((trimBase = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean) ∧
           sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp)) ∨
         (trimBase < cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_d) ∧
           gsSqR R (stop - 1) ≤ gsSqR R trimBase)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha24] at hf_24r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3268) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3268
      (pc_jal_bwd (idx := 3268) (off := 2091760) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3269) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3269
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3270) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3270
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x29) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.sub_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3271) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_3271
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3271) (off := 164) (target := 3312) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit3]) (by simp [cyLoopSplit3]),
      by omega, le_rfl, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v))⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut - (rem' + 1)
    have hcur_lt : cur < cut := by dsimp [cur]; omega
    have hcur_k : cur < k := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3268) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3268
      (pc_jal_bwd (idx := 3268) (off := 2091760) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3269) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3269
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3270) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3270
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    -- 2622: BGE x28, x29 not taken (cur < cut)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3271) (target := 3272) (by omega) hpc3 dec_3271
      (Or.inr ⟨by rw [hx28_3, hx29_3v]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_lt, rfl⟩)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    -- 2623..2632: slot 16 := 1000 * D[stop - 1]
    obtain ⟨s5a, r5a, hpc5a, hm5a, hx7_5a, hr5a⟩ := step_ld_ex (idx := 3272) (addr := dlay.frameAddr sp + 24) (by omega) hpc4 dec_3272
      (by rw [(hr4 .x6).trans hx6_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3273) (a := stop) (off := 1)
      (by omega) hpc5a dec_3273 (by rw [hx7_5a, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hstop])
      (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 3274) (by omega) hpc5 dec_3274 hx7_5
      ((hr5 .x18 (by decide)).trans ((hr5a .x18 (by decide)).trans hregs4.hx18)) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3275) (by omega) hpc6 dec_3275
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans ((hr5a .x23 (by decide)).trans hregs4.hx23))) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans (hr5a r hne.1)))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3276) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_3276 dec_3277 dec_3278
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3279) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_3279 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 3280) (by omega) hpc9 dec_3280
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3281) (target := lbl_bi_mul_small) (by omega) hpc10 dec_3281
      (pc_jal_bwd (idx := 3281) (off := 2087056) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm5a.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (stop - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 3282) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : stop - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (stop - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (stop - 1) (by omega)
      have hge0 : 0 ≤ D (stop - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (stop - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (stop - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    -- 2633..2642: slot 18 := 999 * D[cur]
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 3282) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_3282
      (pc_jal_bwd (idx := 3282) (off := 2091704) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 3283) (addr := dlay.frameAddr sp + 56) (by omega) hpc13 dec_3283
      (by rw [hx6_13v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    have h56_12 : rdW s12 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
        rdW_of_mem_eq hm11_s, h56]
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 cur := by rw [hx7_14, rdW_of_mem_eq hm13, h56_12]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 3284) (by omega) hpc14 dec_3284 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3285) (by omega) hpc15 dec_3285
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3286) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_3286 dec_3287 dec_3288
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3289) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_3289 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 3290) (by omega) hpc18 dec_3290
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 3291) (target := lbl_bi_mul_small) (by omega) hpc19 dec_3291
      (pc_jal_bwd (idx := 3291) (off := 2087016) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_dc : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr cur := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 3292) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok hcur_k).toRead (Or.inr (Or.inl hsl18_lt_dc)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D cur := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdc20 : getS s20 (dlay.dAddr cur) FP_L_W = D cur := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok hcur_k).lt_pow64; omega)
          (not_trimMod_dAddr dlay hcur_k hl)).trans (hD cur hcur_k)
      rw [hdc20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err cur hcur_k
      have hge0 : 0 ≤ D cur := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D cur * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D cur * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    -- 2643..2650: bi_cmp_s(slot 16, slot 18, FP_L_W)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3292) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_3292 dec_3293 dec_3294
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3295) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_3295 dec_3296 dec_3297
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 3298) (by omega) hpc23 dec_3298
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 3299) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_3299
      (pc_jal_bwd (idx := 3299) (off := 2084680) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 3300)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := (((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5a)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    have h56_26 : rdW s26 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega), h56_12]
    by_cases hlt : 1000 * D (stop - 1) < 999 * D cur
    · -- Break to `lbl_sd_final_d (2657)`!
      have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3300) (target := lbl_sd_final_d) (by omega) hpc26 dec_3300
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 3300) (off := 24) (target := 3306) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hgs_le := trim_cmp_lt_gsSqR hdet hcur_k (by omega : stop - 1 < k)
        (hD_err cur hcur_k).2.2.2 (hD_err (stop - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        le_rfl, hcur_lt.le, hregs27, hmem_s_26.trans (MemExcept.of_mem_eq hm27 _), (rdW_of_mem_eq hm27 _).trans h56_26,
        fun _ h1 h2 => by omega, Or.inr ⟨hcur_lt, hpc27, hgs_le⟩⟩
    · -- Continue trimming: `fp[56] := cur + 1`, loop back to `2619`, apply `ih`!
      have hge : 999 * D cur ≤ 1000 * D (stop - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3300) (target := 3301) (by omega) hpc26 dec_3300 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 3301) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_3301
        (pc_jal_bwd (idx := 3301) (off := 2091628) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 3302) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_3302
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_nat_ex (regions := regions) (idx := 3303) (rd := .x28) (off := 1)
        (by omega) hpc29 dec_3303 (by rw [hx28_29, rdW_of_mem_eq (hm28.trans hm27), h56_26]) (by decide) (by decide) (by decide)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 3304) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_3304
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 3305) (target := lbl_sd_trim_d) (by omega) hpc31 dec_3305
        (pc_jal_bwd (idx := 3305) (off := 2097004) (target := 3268) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 1 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem') := by
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, show cur + 1 = cut - rem' by dsimp [cur]; omega]
      obtain ⟨sf, trimBase, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_trimMod_dAddr dlay hj hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet hcur_k (by omega : stop - 1 < k)
        (hD_err cur hcur_k).2.2.1 (hD_err (stop - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimBase, (hiter.thenDo rf).mono hcy_all hcy_all, by omega, hthi, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_first : j = cur
      · subst hj_first; exact hgs_cur
      · exact htrf j (by dsimp [cur] at hj1 hj_first; omega) hj2


end HermiteSVP.Gen
