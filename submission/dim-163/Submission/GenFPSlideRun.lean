import Submission.GenFPDirectStep
import Submission.FPSlideDualCertsAll132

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
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut128 HermiteSVP.Gen.FPSlideDualCut132 HermiteSVP.Gen.FPSlideDualCerts21
open HermiteSVP.Gen.FPSlideDualCerts42A HermiteSVP.Gen.FPSlideDualCertsAll132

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
  | _ => 96351301

private def p3NegLSum : Nat → Nat
  | 0 => 0
  | n + 1 => p3NegLSum n + p3NegL n

private def p3NegLStepOk (j : Nat) : Bool :=
  if 2 ≤ j ∧ j ≤ 48 then
    decide (p3NegLSum j + j * (lnGbCENat114 j + 809523) ≤ (j - 1) * p3NegL j) &&
    decide (p3NegL j ≤ 96468992)
  else
    decide (p3NegL j ≤ 96468992)

private theorem p3NegL_check_all : (List.range 49).all p3NegLStepOk = true := by decide

private theorem p3NegLSum_eq_finset : ∀ n, p3NegLSum n = ∑ u ∈ Finset.Ico 1 n, p3NegL u
  | 0 => by simp [p3NegLSum]
  | 1 => by simp [p3NegLSum, p3NegL]
  | n + 2 => by
      rw [p3NegLSum, p3NegLSum_eq_finset (n + 1), Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]

/-- Per-level P3 node capacities (`[0] + Dual-HKZ[1..q-1]` with `LLL=6059441, SLK=809523`). -/
def nodeCapP3_L1 : Nat := 3 * 10 ^ 15
def nodeCapP3_L2 : Nat := 5 * 10 ^ 31
def nodeCapP3_L3 : Nat := 6 * 10 ^ 38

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
    (hq2 : 2 ≤ q) (hqMax : q ≤ qMax) (hqMax49 : qMax ≤ 49)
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
          simp only [hj2, show j ≤ 48 by omega, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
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
  have hd_ge5 : ∀ j < q, -(23 / 4 : ℝ) ≤ Real.log (gsRatio j) := fun j hj => by
    have hchk := List.all_eq_true.mp p3NegL_check_all j (List.mem_range.mpr (by omega))
    unfold p3NegLStepOk at hchk
    have hleN : p3NegL j ≤ 96468992 := by
      split_ifs at hchk
      · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hchk).2
      · exact of_decide_eq_true hchk
    have hleR : (p3NegL j : ℝ) ≤ 96468992 := by exact_mod_cast hleN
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

private theorem p3_dualHKZ_prof_L1 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq22 : q ≤ 22)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L1 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 22) (sumBound := 15) (qSqBound := 253) (nodeCap := nodeCapP3_L1)
    hq2 hq22 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

private theorem p3_dualHKZ_prof_L2 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq42 : q ≤ 42)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L2 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 42) (sumBound := 51) (qSqBound := 903) (nodeCap := nodeCapP3_L2)
    hq2 hq42 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

private theorem p3_dualHKZ_prof_L3 {q : Nat} {gsRatio : Nat → ℝ} (hq2 : 2 ≤ q) (hq49 : q ≤ 49)
    (hpos : ∀ j < q, 0 < gsRatio j) (hg0 : gsRatio 0 = 1)
    (hge : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j)
    (hdual : ∀ j, 2 ≤ j → j < q →
      (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
        ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) :
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3_L3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j) :=
  p3_dualHKZ_prof_gen (qMax := 49) (sumBound := 67) (qSqBound := 1225) (nodeCap := nodeCapP3_L3)
    hq2 hq49 (by decide) (by decide) (by decide) (by decide) hpos hg0 hge hdual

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
private theorem primalCleanFP_extend_of_trim_R {num k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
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
private theorem dualCleanFP_extend_of_trim_R {num k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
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

private def checkTrimCE (b1 s : Nat) : Bool :=
  (gammaBarCENum132 b1 ^ b1) * (100000 ^ (s - b1)) * (primalCEDen128 s ^ s) ≤
    (9529 ^ b1) * (9989 ^ (s - b1)) * (primalCENum132 s ^ s)

private theorem trim_ce_ok :
    (List.range 21).all (fun i => checkTrimCE 21 (22 + i)) = true ∧
    (List.range 42).all (fun i => checkTrimCE 42 (43 + i)) = true ∧
    (List.range 48).all (fun i => checkTrimCE 84 (85 + i)) = true := by
  decide

private theorem primalBlockCE_of_trim_to_cut {k base stop b1 : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hb1_lo : 2 ≤ b1) (hb1_lt : b1 < stop - base) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP 9529 10000 R base (base + b1))
    (htrim : ∀ j, base + b1 ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R base ≤ gsSqR R j)
    (hchk : checkTrimCE b1 (stop - base) = true) :
    PrimalBlockCE R R base stop := by
  intro ha2 hstop' hL128
  let s := stop - base
  have hs_pos : 0 < s := by dsimp [s]; omega
  -- Step 1: CE bound on `[base, base + b1)` from `PrimalCleanFP 9529 10000`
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
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular132 (by omega : 1 ≤ b1) (by omega : b1 ≤ 132) M hupper hdiag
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
      ((10000 / 9529 : ℝ) * (gammaBarRatCE132 b1 : ℝ)) ^ b1 * ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
    have h1 : gsSqR R base ≤
        ((10000 / 9529 : ℝ) * (gammaBarRatCE132 b1 : ℝ)) *
          (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ)) := by
      have ha : gsSqR R base ≤ (10000 / 9529 : ℝ) * (fpProjQForm R base b1 (by omega) z : ℝ) := by linarith
      calc _ ≤ (10000 / 9529 : ℝ) * ((gammaBarRatCE132 b1 : ℝ) *
            (∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ hgs_pos.le h1 b1
    have hrpow : ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) ^ ((1 : ℝ) / (b1 : ℝ))) ^ b1 =
        ∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod1_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  -- Step 2: Tail-trim bound on `[base + b1, stop)`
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
  have hconst_le : ((10000 / 9529 : ℝ) * (gammaBarRatCE132 b1 : ℝ)) ^ b1 * (10000 / 9989 : ℝ) ^ (s - b1) ≤
      (primalCEBound128 s : ℝ) ^ s := by
    have hN : (gammaBarCENum132 b1 ^ b1) * (100000 ^ (s - b1)) * (primalCEDen128 s ^ s) ≤
        (9529 ^ b1) * (9989 ^ (s - b1)) * (primalCENum132 s ^ s) := by
      simpa only [checkTrimCE, decide_eq_true_eq] using hchk
    have hR : ((gammaBarCENum132 b1 : ℝ) ^ b1) * ((100000 : ℝ) ^ (s - b1)) * ((primalCEDen128 s : ℝ) ^ s) ≤
        ((9529 : ℝ) ^ b1) * ((9989 : ℝ) ^ (s - b1)) * ((primalCENum132 s : ℝ) ^ s) := by exact_mod_cast hN
    have hgb1 : (gammaBarRatCE132 b1 : ℝ) = (gammaBarCENum132 b1 : ℝ) / 100000 := by
      unfold gammaBarRatCE132; push_cast; rfl
    have hgbs : (primalCEBound128 s : ℝ) = (primalCENum132 s : ℝ) / (10 * (primalCEDen128 s : ℝ)) := by
      unfold primalCEBound128; push_cast; rfl
    rw [hgb1, hgbs]
    have h1 : ((10000 / 9529 : ℝ) * ((gammaBarCENum132 b1 : ℝ) / 100000)) ^ b1 =
        (gammaBarCENum132 b1 : ℝ) ^ b1 / ((10 : ℝ) ^ b1 * (9529 : ℝ) ^ b1) := by
      rw [show (10000 / 9529 : ℝ) * ((gammaBarCENum132 b1 : ℝ) / 100000) =
          (gammaBarCENum132 b1 : ℝ) / (10 * 9529) by ring, div_pow, mul_pow]
    have h2 : ((primalCENum132 s : ℝ) / (10 * (primalCEDen128 s : ℝ))) ^ s =
        (primalCENum132 s : ℝ) ^ s / ((10 : ℝ) ^ s * (primalCEDen128 s : ℝ) ^ s) := by
      rw [div_pow, mul_pow]
    have h3 : (10000 / 9989 : ℝ) ^ (s - b1) = (10000 : ℝ) ^ (s - b1) / (9989 : ℝ) ^ (s - b1) := div_pow _ _ _
    rw [h1, h2, h3, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 : (10 : ℝ) ^ s = (10 : ℝ) ^ b1 * (10 : ℝ) ^ (s - b1) := by
      rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega]
    have h1000 : (10000 : ℝ) ^ (s - b1) * (10 : ℝ) ^ (s - b1) = (100000 : ℝ) ^ (s - b1) := by
      rw [← mul_pow]; norm_num
    calc (gammaBarCENum132 b1 : ℝ) ^ b1 * (10000 : ℝ) ^ (s - b1) * ((10 : ℝ) ^ s * (primalCEDen128 s : ℝ) ^ s)
        = (10 : ℝ) ^ b1 * ((gammaBarCENum132 b1 : ℝ) ^ b1 * (100000 : ℝ) ^ (s - b1) * (primalCEDen128 s : ℝ) ^ s) := by
            rw [h10, ← h1000]; ring
      _ ≤ (10 : ℝ) ^ b1 * ((9529 : ℝ) ^ b1 * (9989 : ℝ) ^ (s - b1) * (primalCENum132 s : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (primalCENum132 s : ℝ) ^ s * ((10 : ℝ) ^ b1 * (9529 : ℝ) ^ b1 * (9989 : ℝ) ^ (s - b1)) := by ring
  have hpos_a : (0 : ℝ) < (bD (gramMat R) base : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
  have hpos_s : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdet hstop
  have hpow_s : gsSqR R base ^ s ≤
      ((primalCEBound128 s : ℝ) *
        ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s := by
    have hgb1_nn : (0 : ℝ) ≤ (gammaBarRatCE132 b1 : ℝ) := (gammaBarRatCE132_pos_real (by omega) (by omega)).le
    have hmul := mul_le_mul hhead_le htail_le (by positivity)
      (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hgb1_nn) _) hprod1_pos.le)
    rw [← pow_add, show b1 + (s - b1) = s by dsimp [s]; omega] at hmul
    have hrpow : (((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
        (bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hpos_s hpos_a).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [mul_pow, hrpow]
    calc gsSqR R base ^ s
        ≤ (((10000 / 9529 : ℝ) * (gammaBarRatCE132 b1 : ℝ)) ^ b1 * (10000 / 9989 : ℝ) ^ (s - b1)) *
            ((∏ j ∈ Finset.Ico 0 b1, gsSqR R (base + j)) * (∏ j ∈ Finset.Ico b1 s, gsSqR R (base + j))) := by linarith
      _ = (((10000 / 9529 : ℝ) * (gammaBarRatCE132 b1 : ℝ)) ^ b1 * (10000 / 9989 : ℝ) ^ (s - b1)) *
            ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) := by rw [hprod_all]
      _ ≤ (primalCEBound128 s : ℝ) ^ s *
            ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst_le (div_pos hpos_s hpos_a).le
  have hgs_le : gsSqR R base ≤ (primalCEBound128 s : ℝ) *
      ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
    have hnn : 0 ≤ (primalCEBound128 s : ℝ) *
        ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) base : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) :=
      mul_nonneg ((mul_nonneg (by norm_num) (primalCERat132_pos_real (by omega) hL128).le).trans
        (ce_9919_le_primalCEBound128 (by omega) hL128)) (by positivity)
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

private theorem chernoffProfileProvider_congr {q nodeCap : Nat} {g1 g2 : Nat → ℝ}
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
      (1010 / 1000 : ℝ) * (gammaBarRatCE132 m0 : ℝ) *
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

private theorem sd128_chk_85M :
    (List.range 85).all (fun j => if 2 ≤ j then decide (2 * j * (lnGbCENat114 j + 809523) ≤ (j - 1) * 85000000) else true) = true := by decide

private theorem sd128_chk_70M :
    (List.range 50).all (fun j => if 2 ≤ j then decide (2 * j * (lnGbCENat114 j + 809523) ≤ (j - 1) * 70000000) else true) = true := by decide

private theorem sd128_chk_43M :
    (List.range 85).all (fun j => if 2 ≤ j then decide (lnGbCENat114 j + 809523 ≤ 43000000) else true) = true := by decide

private theorem sd128_chk_35M :
    (List.range 50).all (fun j => if 2 ≤ j then decide (lnGbCENat114 j + 809523 ≤ 35000000) else true) = true := by decide

/-- Unified bridge from unscaled `SlideDualProfile106` (`42 ≤ β₁ ≤ 84`, `β₁ < s ≤ min 132 (2 * β₁)`) +
a clamped `SlideDualProfile132` provider to BOTH `ChernoffProfileProvider s nodeCap gsRatio` AND
`∀ j < s, 1 / 122^2 ≤ gsRatio j`! -/
private theorem chernoffProvider128_of_profile106 {s β₁ pbCap nodeCap : Nat} {gsRatio : Nat → ℝ}
    (hβ_cases : β₁ = 42 ∨ β₁ = 84) (hpb_eq : pbCap = min (2 * β₁ - 1) 131)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hs128 : s ≤ 132)
    (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile106 s β₁ pbCap 6059441 809523 (fun j => Real.log (gsRatio j)))
    (hprov : ∀ (g' : Nat → ℝ), (∀ j < s, 0 < g' j) →
      SlideDualProfile132 s β₁ pbCap 6059441 809523 (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ g' j)) :
    ChernoffProfileProvider s nodeCap gsRatio ∧ (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  have hβ_lo : 42 ≤ β₁ := by omega
  have hβ_hi : β₁ ≤ 84 := by omega
  have hs_diff48 : s - β₁ ≤ 48 := by rcases hβ_cases with rfl | rfl <;> omega
  let u0 : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hln_le43 : ∀ m, 2 ≤ m → m ≤ 84 → ((lnGbCENat114 m + 809523 : Nat) : ℝ) ≤ 43000000 := fun m hm2 hm84 => by
    have h := List.all_eq_true.mp sd128_chk_43M m (List.mem_range.mpr (by omega))
    simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h; exact_mod_cast h
  have hln_le35 : ∀ m, 2 ≤ m → m ≤ 49 → ((lnGbCENat114 m + 809523 : Nat) : ℝ) ≤ 35000000 := fun m hm2 hm49 => by
    have h := List.all_eq_true.mp sd128_chk_35M m (List.mem_range.mpr (by omega))
    simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h; exact_mod_cast h
  have hneg_left : ∀ j, j ≤ β₁ → -u0 j ≤ (85000000 : ℝ) / 16777216 := fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0; have := hprof.hd0; dsimp [u0]; rw [this]; norm_num
    · by_cases hj1 : j = 1
      · subst hj1
        have h1 := hprof.hlll 0 (by omega); have h0 := hprof.hd0
        dsimp [u0] at *; linarith
      · have hj2 : 2 ≤ j := by omega
        have hp := hprof.hp0 j hj2 hj
        have hd := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hj⟩)
        have hL : j + 1 - 1 = j := by omega
        simp only [hL] at hd
        have hchk := List.all_eq_true.mp sd128_chk_85M j (List.mem_range.mpr (by omega))
        simp only [hj2, ↓reduceIte, decide_eq_true_eq] at hchk
        have hchkR : (2 : ℝ) * ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) ≤
            ((j - 1 : Nat) : ℝ) * 85000000 := by
          have : 2 * (j * (lnGbCENat114 j + 809523)) ≤ (j - 1) * 85000000 := by
            simpa [Nat.mul_assoc] using hchk
          exact_mod_cast this
        have hjm1 : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        dsimp [u0] at *; nlinarith
  have hneg_all : ∀ j < s, -u0 j ≤ (155000000 : ℝ) / 16777216 := fun j hj => by
    by_cases hle : j ≤ β₁
    · linarith [hneg_left j hle]
    · have hj_gt : β₁ < j := by omega
      have hLb_le : j - β₁ + 1 ≤ 49 := by omega
      have hpb := hprof.hpb j hj_gt (by rcases hβ_cases with rfl | rfl <;> omega)
      have hd := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_gt, hj⟩)
      have hLb1 : j - (β₁ - 1) = j + 1 - β₁ := by omega
      have hLb2 : j + 1 - β₁ = j - β₁ + 1 := by omega
      simp only [hLb1, hLb2] at hpb hd
      have hchk := List.all_eq_true.mp sd128_chk_70M (j - β₁ + 1) (List.mem_range.mpr (by omega))
      simp only [show 2 ≤ j - β₁ + 1 by omega, ↓reduceIte, decide_eq_true_eq] at hchk
      have hchkR : (2 : ℝ) * (((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + 809523) : Nat) : ℝ) ≤
          ((j - β₁ + 1 - 1 : Nat) : ℝ) * 70000000 := by
        have : 2 * ((j - β₁ + 1) * (lnGbCENat114 (j - β₁ + 1) + 809523)) ≤ (j - β₁ + 1 - 1) * 70000000 := by
          simpa [Nat.mul_assoc] using hchk
        exact_mod_cast this
      have hposL : (0 : ℝ) < ((j - β₁ + 1 - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < j - β₁ + 1 - 1 by omega)
      have hdiff : u0 (β₁ - 1) - u0 j ≤ (70000000 : ℝ) / 16777216 := by dsimp [u0] at *; nlinarith
      linarith [hneg_left (β₁ - 1) (by omega)]
  have h122_unscaled : ∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j := fun j hj => by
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
      have h43 := hln_le43 m0 hm2 (by omega)
      have hm_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg _
      have hmul : ((m0 * (lnGbCENat114 m0 + 809523) : Nat) : ℝ) ≤ (m0 : ℝ) * 43000000 := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 hm_nn
      dsimp [u0]; linarith
    · have hpart1 : -(∑ j ∈ Finset.Ico 1 β₁, u0 j) ≤ (β₁ : ℝ) * (43000000 / 16777216 : ℝ) := by
        have hp := hprof.hp0 β₁ (by omega) le_rfl
        have h43 := hln_le43 β₁ (by omega) hβ_hi
        have hmul : ((β₁ * (lnGbCENat114 β₁ + 809523) : Nat) : ℝ) ≤ (β₁ : ℝ) * 43000000 := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
        dsimp [u0]; linarith
      have hpb_sum : ∀ m, β₁ < m → m ≤ min pbCap s →
          -(∑ j ∈ Finset.Ico β₁ m, u0 j) ≤
            (((m - β₁ : Nat) : ℝ) * 120000000 + 35000000) / 16777216 := fun m hm_gt hm_le => by
        have hpb := hprof.hpb m hm_gt hm_le
        have hLb_eq : m - (β₁ - 1) = m - β₁ + 1 := by omega
        have hLb_m1 : m - (β₁ - 1) - 1 = m - β₁ := by omega
        simp only [hLb_m1] at hpb
        have hLb_le49 : m - (β₁ - 1) ≤ 49 := by omega
        have h35 := hln_le35 (m - (β₁ - 1)) (by omega) hLb_le49
        rw [hLb_eq] at h35
        have hmul35 : (((m - (β₁ - 1)) * (lnGbCENat114 (m - (β₁ - 1)) + 809523) : Nat) : ℝ) ≤
            (((m - β₁ : Nat) : ℝ) + 1) * 35000000 := by
          rw [Nat.cast_mul, hLb_eq, Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left h35 (by positivity)
        have hβ1_lo := hneg_left (β₁ - 1) (by omega)
        have hterm1 : ((m - β₁ : Nat) : ℝ) * (-u0 (β₁ - 1)) ≤ ((m - β₁ : Nat) : ℝ) * (85000000 / 16777216 : ℝ) :=
          mul_le_mul_of_nonneg_left hβ1_lo (Nat.cast_nonneg _)
        dsimp [u0] at *; linarith
      by_cases hlepb : m0 ≤ min pbCap s
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0)]
        have hpart2 := hpb_sum m0 (by omega) hlepb
        have hnat : β₁ * 43000000 + (m0 - β₁) * 120000000 + 35000000 ≤ m0 * 83886080 := by
          rcases hβ_cases with rfl | rfl <;> omega
        have hR : (β₁ : ℝ) * 43000000 + ((m0 - β₁ : Nat) : ℝ) * 120000000 + 35000000 ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
      · rw [← Finset.sum_Ico_consecutive u0 (by omega : 1 ≤ β₁) (by omega : β₁ ≤ m0),
            ← Finset.sum_Ico_consecutive u0 (by omega : β₁ ≤ m0 - 1) (by omega : m0 - 1 ≤ m0)]
        have hsing : Finset.Ico (m0 - 1) m0 = {m0 - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]
        have hpart2 := hpb_sum (m0 - 1) (by omega) (by rcases hβ_cases with rfl | rfl <;> omega)
        have hlast := hneg_all (m0 - 1) (by omega)
        have hnat : β₁ * 43000000 + (m0 - 1 - β₁) * 120000000 + 35000000 + 155000000 ≤ m0 * 83886080 := by
          rcases hβ_cases with rfl | rfl <;> omega
        have hR : (β₁ : ℝ) * 43000000 + ((m0 - 1 - β₁ : Nat) : ℝ) * 120000000 + 35000000 + 155000000 ≤ (m0 : ℝ) * 83886080 := by
          exact_mod_cast hnat
        linarith
  refine ⟨?_, h122_unscaled⟩
  intro scale hsc_lo hub hlb
  have hsc_pos : 0 < scale := lt_of_lt_of_le (by norm_num) hsc_lo
  have hln_eq128 : ∀ d, d ≤ 114 → lnGbCENat132 d = lnGbCENat114 d := fun d hd => by
    unfold lnGbCENat132 lnGbCENat128; rw [ite_eq_left (by omega), ite_eq_left hd]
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
    · have hgb1 : (1 : ℝ) ≤ (gammaBarRatCE132 m0 : ℝ) := by
        exact_mod_cast gammaBarRatCE132_ge_one (by omega) (by omega)
      have hprod_pos : 0 < ∏ j ∈ Finset.range m0, gsRatio j :=
        Finset.prod_pos fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega)
      have hge1 : (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
        have hr_pos : 0 < (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
          Real.rpow_pos_of_pos hprod_pos _
        have hfac : (1 : ℝ) ≤ (1010 / 1000 : ℝ) * (gammaBarRatCE132 m0 : ℝ) := by nlinarith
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
  have hprof128 : SlideDualProfile132 s β₁ pbCap 6059441 809523 (fun j => Real.log (g' j)) := {
    hβ := by omega, hβ128 := by omega, hpb_lo := by omega, hpb_hi := by omega,
    hs_lo := hs_lo, hs_hi := hs_hi, hs132 := hs128,
    hu0_lo := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_lo,
    hu0_hi := by rw [hlog_g' 0 (by omega)]; dsimp [u0]; rw [hprof.hd0, zero_add]; exact hu0_hi,
    hlll := fun j hj => by
      rw [hlog_g' j (by omega), hlog_g' (j + 1) (by omega)]
      have := hprof.hlll j hj; dsimp [u0]; linarith,
    htrim := by
      rw [hlog_g' (s - 1) (by omega), hlog_g' 0 (by omega)]
      have := hprof.htrim; have h0 := hprof.hd0; dsimp [u0]; linarith,
    hp0 := fun m hm2 hmβ => by
      rw [hlog_g' 0 (by omega), hln_eq128 m (by omega)]
      have hsum : ∑ j ∈ Finset.Ico 1 m, Real.log (g' j) =
          (∑ j ∈ Finset.Ico 1 m, u0 j) + ((m - 1 : Nat) : ℝ) * Real.log scale := by
        rw [Finset.sum_congr rfl (fun j hj => hlog_g' j (by have := (Finset.mem_Ico.mp hj).2; omega)),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [hsum]; dsimp [u0]; rw [hprof.hd0, zero_add]
      have := hprof.hp0 m hm2 hmβ; linarith,
    hpb := fun m hm_gt hm_le => by
      dsimp only
      have hLb_le : m - (β₁ - 1) ≤ 114 := by omega
      rw [hlog_g' (β₁ - 1) (by omega), hln_eq128 (m - (β₁ - 1)) hLb_le]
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
      rw [hlog_g' i (by rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega), hln_eq128 (i + 1 - ap) hL_le]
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
      have hcl_sp := lnClampNat132_spec hm2 (hms.trans hs128)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmul := mul_le_mul_of_nonneg_left (hlog.trans (add_le_add hcl_sp le_rfl)) hm_pos.le
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      have hcast : ((m * lnClampNat132 m : Nat) : ℝ) / 16777216 = (m : ℝ) * ((lnClampNat132 m : ℝ) / 16777216) := by
        rw [Nat.cast_mul]; ring
      rw [hcast]; dsimp [u0]; linarith
  }
  obtain ⟨⟨ch, hch_ub, _, hch_c, hch_f0⟩, _⟩ := hprov g' hg'_pos hprof128
  exact ⟨scale, ChernoffProfile.toRM ch, Or.inr ⟨rfl, hsc_150⟩, hch_ub, hch_c, hch_f0⟩

/-- Fixed-point Tail-Trim comparison (`999 * D[pivot] ≤ 1000 * D[j]`) implies `(9989/10000) * gsSqR pivot ≤ gsSqR j`. -/
private theorem trim_cmp_ge_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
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

/-- Strict product drop on `bD[b1] * bD[b2] * bD[b3]` when all 3 are non-increasing and one drops `< 993/1000`. -/
private theorem bD_triple_drop {k b1 b2 b3 : Nat} {R R' : Fin k → Fin k → Int}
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

private theorem pow954_step {rem : Nat} {x y : Int}
    (hpow : (954 : Int) ^ (rem + 1) * x < (1000 : Int) ^ (rem + 1))
    (hdrop : (1000 : Int) * y < (954 : Int) * x) :
    (954 : Int) ^ rem * y < (1000 : Int) ^ rem := by
  have hmul := mul_lt_mul_of_pos_left hdrop (by positivity : (0 : Int) < (954 : Int) ^ rem)
  have hL : (954 : Int) ^ rem * ((1000 : Int) * y) = (1000 : Int) * ((954 : Int) ^ rem * y) := by ring
  have hR : (954 : Int) ^ rem * ((954 : Int) * x) = (954 : Int) ^ (rem + 1) * x := by rw [pow_succ]; ring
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

/-- Split loop cycle budget: calls of size `2..qSplit` use `cySmall`, calls of size `qSplit+1..` use `cyLarge`. -/
def cyLoopSplit (rem qSplit cySmall cyLarge : Nat) : Nat :=
  min rem (qSplit - 1) * (75 + cySmall) + (rem - min rem (qSplit - 1)) * (75 + cyLarge)

private theorem cyLoopSplit_zero (qSplit cySmall cyLarge : Nat) :
    cyLoopSplit 0 qSplit cySmall cyLarge = 0 := by
  simp [cyLoopSplit]

private theorem cyLoopSplit_succ (rem' qSplit cySmall cyLarge : Nat) (hq : 2 ≤ qSplit) :
    (75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) + cyLoopSplit rem' qSplit cySmall cyLarge =
      cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
  unfold cyLoopSplit
  by_cases h : rem' + 2 ≤ qSplit
  · rw [ite_eq_left h]
    have h1 : min rem' (qSplit - 1) = rem' := Nat.min_eq_left (by omega)
    have h2 : min (rem' + 1) (qSplit - 1) = rem' + 1 := Nat.min_eq_left (by omega)
    rw [h1, h2, Nat.sub_self, Nat.sub_self]; ring
  · rw [ite_eq_right h]
    have h1 : min rem' (qSplit - 1) = qSplit - 1 := Nat.min_eq_right (by omega)
    have h2 : min (rem' + 1) (qSplit - 1) = qSplit - 1 := Nat.min_eq_right (by omega)
    rw [h1, h2, show rem' + 1 - (qSplit - 1) = (rem' - (qSplit - 1)) + 1 by omega]; ring

private theorem cyLoopSplit_single_le (rem' qSplit cySmall cyLarge : Nat) (hq : 2 ≤ qSplit) :
    (75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) ≤
      cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
  rw [← cyLoopSplit_succ rem' qSplit cySmall cyLarge hq]; omega

private theorem cyLoopSplit_mono_rem {r1 r2 qSplit cySmall cyLarge : Nat} (hq : 2 ≤ qSplit) (h : r1 ≤ r2) :
    cyLoopSplit r1 qSplit cySmall cyLarge ≤ cyLoopSplit r2 qSplit cySmall cyLarge := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [← cyLoopSplit_succ m qSplit cySmall cyLarge hq]; omega

/-- Cycle budget for ONE inner pass `P0 + P1 + P2 + P3` at a frame of size `≤ maxS` with split `qSplit < b1`. -/
def cySDPass (k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 : Nat) : Nat :=
  220 + (75 + cyLarge) +
    cyLoopSplit (maxS - 1 - b1) qSplit cySmall cyLarge +
    cyLoopSplit (b1 - 1) qSplit cySmall cyLarge +
    cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3

/-- Cycle budget for ONE complete `Trim + Final` phase (excluding inner passes). -/
def cySDTail (k maxS maxSwaps BuP BuD nodeCapFinal : Nat) : Nat :=
  60 + cySDTrim maxS + cyDirectStep k maxS maxSwaps BuP BuD nodeCapFinal

/-- Cycle budget for a `SlideDual` frame (`rep = 0` executes `Final` AT MOST ONCE!). -/
def cySDFrame (k maxS b1 qSplit maxSwaps BuP BuD fuel1 fuel3 cySmall cyLarge nodeCapP3 nodeCapFinal rep : Nat) : Nat :=
  if rep = 0 then
    140 + (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
  else
    120 + (fuel1 + 1) *
      (40 + (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)

/-- Level-0 (`s ≤ 21`, `rep ∈ {0, 1}`): `lbl_fp_slide_run` jumps to `lbl_fp_direct_run`. -/
def cySlideLvl0 (k q maxSwaps BuP BuD fuel1 nodeCap rep : Nat) : Nat :=
  10 + cyDirectRun k q maxSwaps BuP BuD fuel1 nodeCap rep

/-- Level-1 (`22 ≤ s ≤ 42`, `rep = 1`): `b1 = 21`, `pbCap = 41`, `qSplit = 20`, `nodeCap21`. -/
def cySlideLvl1 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 42 21 20 maxSwaps BuP BuD fuel1 fuel3
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    nodeCapP3_L1 nodeCap21 1

/-- Level-2 (`43 ≤ s ≤ 84`, `rep = 1`): `b1 = 42`, `pbCap = 83`, `qSplit = 21`, `nodeCap42_132`. -/
def cySlideLvl2 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 84 42 21 maxSwaps BuP BuD fuel1 fuel3
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21)
    nodeCapP3_L2 nodeCap42_132 1

/-- Level-3 (`85 ≤ s ≤ 132`, `rep = 0`): `b1 = 84`, `pbCap = 131`, `qSplit = 42`, `nodeCap84_132` (`Final` ONCE!). -/
def cySlideLvl3 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 132 84 42 maxSwaps BuP BuD fuel1 fuel3
    (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21)
    (cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21)
    nodeCapP3_L3 nodeCap84_132 0

theorem cySlideLvl0_le_lvl1 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 : Nat) :
    cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1 ≤
      cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 := by
  unfold cySlideLvl1 cySDFrame cySDPass
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  have h1 : 1 * (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) ≤
      (fuel3 + 1) * (220 + (75 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (42 - 1 - 21) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (21 - 1) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_L1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 * (40 + (fuel3 + 1) * (220 + (75 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (42 - 1 - 21) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (21 - 1) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_L1) +
      cySDTail k 42 maxSwaps BuP BuD nodeCap21) ≤
    (fuel1 + 1) * (40 + (fuel3 + 1) * (220 + (75 + cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (42 - 1 - 21) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyLoopSplit (21 - 1) 20 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) +
        cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_L1) +
      cySDTail k 42 maxSwaps BuP BuD nodeCap21) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem cySlideLvl1_le_lvl2 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 : Nat) :
    cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 ≤
      cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 := by
  unfold cySlideLvl2 cySDFrame cySDPass
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  have h1 : 1 * (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) ≤
      (fuel3 + 1) * (220 + (75 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (84 - 1 - 42) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (42 - 1) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyDirectStep k 84 maxSwaps BuP BuD nodeCapP3_L2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 * (40 + (fuel3 + 1) * (220 + (75 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (84 - 1 - 42) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (42 - 1) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyDirectStep k 84 maxSwaps BuP BuD nodeCapP3_L2) +
      cySDTail k 84 maxSwaps BuP BuD nodeCap42_132) ≤
    (fuel1 + 1) * (40 + (fuel3 + 1) * (220 + (75 + cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (84 - 1 - 42) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyLoopSplit (42 - 1) 21 (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
          (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) +
        cyDirectStep k 84 maxSwaps BuP BuD nodeCapP3_L2) +
      cySDTail k 84 maxSwaps BuP BuD nodeCap42_132) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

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
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) _)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h4 _) h1) h3) _)

theorem cyDirectRun_mono_q {k q₁ q₂ maxSwaps BuP BuD fuel1 nc rep : Nat} (h : q₁ ≤ q₂) :
    cyDirectRun k q₁ maxSwaps BuP BuD fuel1 nc rep ≤ cyDirectRun k q₂ maxSwaps BuP BuD fuel1 nc rep := by
  have h1 := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nc) h
  unfold cyDirectRun
  split_ifs
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) _

-- =====================================================================
-- 3. Verified Tail-Trim Loops (`run_sd_trim_p` 2574..2610, `run_sd_trim_d` 2619..2656)
-- =====================================================================

/-- Memory modified by Tail-Trim: only `slot 16`, `slot 18`, and `frame[sp] + 56`. -/
private def TrimMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W) ∨
  InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W) ∨
  addr = dlay.frameAddr sp + 56

private theorem trimMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsp : sp < 3) {addr : Nat}
    (h : TrimMod dlay sp addr) : SlideRunMod dlay sp addr := by
  have hord : dlay.sb + 128 ≤ dlay.slot 16 ∧ dlay.slot 16 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.sb + 128 ≤ dlay.slot 18 ∧ dlay.slot 18 + 8 * FP_L_W ≤ dlay.slot 20 := by
    simp only [FPLayout.slot, FPLayout.tb]; omega
  rcases h with h | h | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)

private theorem not_trimMod_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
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

private theorem not_trimMod_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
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

private theorem not_trimMod_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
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

private theorem not_trimMod_db_ne56 {regions : MemoryRegions} {k inL outL sp addr : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hge : dlay.db ≤ addr) (hne : addr ≠ dlay.frameAddr sp + 56) :
    ¬ TrimMod dlay sp addr := by
  have he := dlay.enumEnd_eq
  rintro (h | h | h)
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · exact hne h

private theorem not_eq_frameDirty_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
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

private theorem not_eq_frameDirty_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have h2 : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase]; omega

private theorem not_eq_frameDirty_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have h2 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega

private theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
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
private theorem run_sd_trim_p {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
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
        (∀ j, trimStop ≤ j → j < cut + rem → (9989 / 10000 : ℝ) * gsSqR R base ≤ gsSqR R j) ∧
        ((trimStop = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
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
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit]) (by simp [cyLoopSplit]),
      le_rfl, by omega, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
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
private theorem run_sd_trim_d {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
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
        (∀ j, cut - rem ≤ j → j < trimBase → (9989 / 10000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) ∧
        ((trimBase = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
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
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit]) (by simp [cyLoopSplit]),
      by omega, le_rfl, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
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

-- =====================================================================
-- 4. Parameterized Generic Frame Engine (`ChildRunner` & `run_sd_frame`)
-- =====================================================================

/-- Abstract specification for a child call to `lbl_fp_slide_run` (`rep = 1`) at stack depth `sp + 1`
on any sub-block of size `2 ≤ cstop - ca ≤ b1`. Instantiated by Level 0 for Level 1, and by Level 0/1 for Level 2! -/
def ChildRunner {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (b1 sp qSplit cySmall cyLarge : Nat) : Prop :=
  ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {cmode ca cstop cret : Nat} {frs : Fin 3 → SDBoundaries} {s : State},
    (cmode = 0 ∨ cmode = 1) → 2 ≤ cstop - ca → cstop - ca ≤ b1 → cstop ≤ k →
    4096 + 4 * cret < 2 ^ 64 →
    StackDisjoint cmode ca cstop (sp + 1) frs →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
    s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * cret) →
    s.getReg .x10 = BitVec.ofNat 64 cmode →
    s.getReg .x11 = BitVec.ofNat 64 ca →
    s.getReg .x12 = BitVec.ofNat 64 cstop →
    s.getReg .x13 = BitVec.ofNat 64 1 →
    FPRegs dlay.toFPLayout s →
    SDStatic dlay s →
    HasSDStack dlay (sp + 1) frs s →
    (sp = 0 → rdW s (dlay.db + 288) = BitVec.ofNat 64 b1) →
    (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
    (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
    (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (if cstop - ca ≤ qSplit then cySmall else cyLarge)
        (if cstop - ca ≤ qSplit then cySmall else cyLarge) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * cret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay (sp + 1) frs sf ∧
      MemExcept s sf (SlideRunMod dlay (sp + 1)) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 954 1000 (sp + 1) frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ ca ∨ cstop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ ca ∨ cstop ≤ m ∨ m = if cmode = 0 then ca + 1 else cstop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (cmode = 0 → PrimalCleanFP 9529 10000 Rf ca cstop) ∧
      (cmode = 1 → DualCleanFP 9529 10000 Rf ca cstop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j)

/-- Helper: compose `DirtyTrack` over a child step that preserves `bD` on ancestor frame boundaries. -/
private theorem dirtyTrack_compose_frame {regions : MemoryRegions} {k inL outL sp mode base stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 3 → SDBoundaries}
    {R0 R1 R2 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (hdisj : StackDisjoint mode base stop sp frs)
    (hdt1 : DirtyTrack dlay 954 1000 sp frs R0 R1 s0 s1)
    (hdt2 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s2)
    (hbD2 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    DirtyTrack dlay 954 1000 sp frs R0 R2 s0 s2 := fun slot hsl => by
  obtain ⟨h1a, h0a⟩ := hdt1 slot hsl
  obtain ⟨h1b, h0b⟩ := hdt2 slot hsl
  refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
  rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨h1_1, r, hr, hbd, hdrop1⟩
  · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨h1_2, r, hr, hbd, hdrop2⟩
    · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
    · exact Or.inr ⟨h1_2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
  · refine Or.inr ⟨h1b h1_1, r, hr, hbd, ?_⟩
    have hd_fr := hdisj slot hsl
    have hcase : r ≤ base ∨ stop ≤ r ∨ r = if mode = 0 then base + 1 else stop - 1 := by
      rcases hbd with rfl | rfl | rfl; exact hd_fr.1; exact hd_fr.2.1; exact hd_fr.2.2
    have := hbD2 r hr hcase; omega

/-- Helper: compose `SpanOrDropB 9501 10000` when second step never increases `bD` on outer indices. -/
private theorem spanOrDropB_compose_le {k m : Nat} {R0 R1 R2 : Fin k → Fin k → Int} (hm : m ≤ k)
    (hs1 : SpanOrDropB 9501 10000 R0 R1 m hm)
    (hs2 : SpanOrDropB 9501 10000 R1 R2 m hm)
    (hle2 : bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    SpanOrDropB 9501 10000 R0 R2 m hm := by
  rcases hs1 with ⟨heq1, hsp1⟩ | hdrop1
  · rcases hs2 with ⟨heq2, hsp2⟩ | hdrop2
    · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
    · exact Or.inr (by rwa [heq1] at hdrop2)
  · exact Or.inr (by omega)

/-- Helper: lift `StackDisjoint` from parent `(mode, base, stop)` at `sp` to child `(cmode, ca, cstop)` at `sp + 1`! -/
private theorem stackDisjoint_child {sp mode base stop cut cmode ca cstop : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hca_ge : base ≤ ca) (hcstop_le : cstop ≤ stop)
    (htgt_ok : (if mode = 0 then base + 1 else stop - 1) ≤ ca ∨
               cstop ≤ (if mode = 0 then base + 1 else stop - 1) ∨
               (if mode = 0 then base + 1 else stop - 1) = (if cmode = 0 then ca + 1 else cstop - 1))
    (hcut_ok : cut ≤ ca ∨ cstop ≤ cut ∨ cut = (if cmode = 0 then ca + 1 else cstop - 1)) :
    StackDisjoint cmode ca cstop (sp + 1) frs' := by
  intro sl hsl
  by_cases heq : sl.val = sp
  · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq
    rw [hsl_eq, hfrs_sp]
    exact ⟨Or.inl hca_ge, hcut_ok, Or.inr (Or.inl hcstop_le)⟩
  · have hsl_lt : sl.val < sp := by omega
    rw [hfrs_lt sl hsl_lt]
    have hp := hdisj_p sl hsl_lt
    have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = if mode = 0 then base + 1 else stop - 1) →
        x ≤ ca ∨ cstop ≤ x ∨ x = if cmode = 0 then ca + 1 else cstop - 1 := fun x hx => by
      rcases hx with h | h | rfl
      · exact Or.inl (le_trans h hca_ge)
      · exact Or.inr (Or.inl (le_trans hcstop_le h))
      · exact htgt_ok
    exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩

/-- Helper: extract strict `bD[base]*bD[cut]*bD[stop]` drop OR full cleanliness preservation from `dirty` flag! -/
private theorem dirty_branch_of_track {regions : MemoryRegions} {k inL outL sp base cut stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs' : Fin 3 → SDBoundaries}
    {R0 R1 : Fin k → Fin k → Int} {s0 s1 : State}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet1 : (Matrix.of R1).det ≠ 0)
    (hsp : sp < 3) (hb_le : base ≤ k) (hc_le : cut ≤ k) (hs_le : stop ≤ k)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdir0 : rdW s0 (dlay.frameDirty sp) = BitVec.ofNat 64 0)
    (hdt : DirtyTrack dlay 954 1000 (sp + 1) frs' R0 R1 s0 s1)
    (hleB : bD (gramMat R1) base ≤ bD (gramMat R0) base)
    (hleC : bD (gramMat R1) cut ≤ bD (gramMat R0) cut)
    (hleS : bD (gramMat R1) stop ≤ bD (gramMat R0) stop) :
    (rdW s1 (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (bD (gramMat R1) base = bD (gramMat R0) base ∧ PrefixSpanEqB R0 R1 base hb_le) ∧
      (bD (gramMat R1) cut = bD (gramMat R0) cut ∧ PrefixSpanEqB R0 R1 cut hc_le) ∧
      (bD (gramMat R1) stop = bD (gramMat R0) stop ∧ PrefixSpanEqB R0 R1 stop hs_le)) ∧
    (rdW s1 (dlay.frameDirty sp) ≠ BitVec.ofNat 64 0 →
      (1000 : Int) * (bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop) <
        (954 : Int) * (bD (gramMat R0) base * bD (gramMat R0) cut * bD (gramMat R0) stop)) := by
  have htr := (hdt ⟨sp, hsp⟩ (by simp)).2 hdir0
  rw [hfrs_sp] at htr
  constructor
  · intro hz
    rcases htr with ⟨_, hpres⟩ | ⟨h1, _⟩
    · exact ⟨hpres base hb_le (Or.inl rfl), hpres cut hc_le (Or.inr (Or.inl rfl)), hpres stop hs_le (Or.inr (Or.inr rfl))⟩
    · rw [hz] at h1; exact absurd h1 (by decide)
  · intro hne
    rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, hbd, hdrop⟩
    · exact absurd hz hne
    · refine bD_triple_drop hdet0 hdet1 hb_le hc_le hs_le hleB hleC hleS ?_
      rcases hbd with rfl | rfl | rfl
      · exact Or.inl hdrop
      · exact Or.inr (Or.inl hdrop)
      · exact Or.inr (Or.inr hdrop)

/-- Verified Phase 1 loop (`lbl_sd_p1_lp = 2495..2520`): runs child calls for `i = cur` down to `b1 + 1`. -/
private theorem run_sd_p1_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {sp ret mode base stop b1 cut rep qSplit cySmall cyLarge : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hqSplit_lo : 2 ≤ qSplit) (hqSplit_lt : qSplit < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp qSplit cySmall cyLarge) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      b1 + rem < stop - base →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9529 10000 R base cut ∧
        ∀ r, b1 + rem < r → r < stop - base → DualCleanFP 9529 10000 R cut (base + r + 1)) →
      (mode = 1 → DualCleanFP 9529 10000 R cut stop ∧
        ∀ r, b1 + rem < r → r < stop - base → PrimalCleanFP 9529 10000 R (stop - 1 - r) cut) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (32 + cyLoopSplit rem qSplit cySmall cyLarge) (32 + cyLoopSplit rem qSplit cySmall cyLarge) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) ∧
            sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
              ∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 Rf cut (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
              ∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - r) cut))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := lbl_sd_p2_init) (by omega) hpc3 dec_3146
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3146) (off := 92) (target := 3169) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit]) (by simp [cyLoopSplit]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)),
        (rdW_of_mem_eq hm4_s _).trans hdir0, by simpa only [Nat.add_zero] using hcl0, by simpa only [Nat.add_zero] using hcl1⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem' ih =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := b1 + (rem' + 1)
    have hi_gt : b1 < i := by dsimp [i]; omega
    have hi_lt : i < stop - base := hlt
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 b1 := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := 3147) (by omega) hpc3 dec_3146
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hi_gt, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3147) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3147
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p1_call (2512)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then cut else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else cut
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2500 not taken -> 2501..2506 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := 3149) (by omega) hpc5 dec_3148
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3149) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3149 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3150) (addr := dlay.frameAddr sp + 40) (by omega) hpct7 dec_3150
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_ld_ex (idx := 3151) (addr := dlay.frameAddr sp + 16) (by omega) hpct8 dec_3151
          (by rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_add_nat_ex (regions := regions) (idx := 3152) (by omega) hpct9 dec_3152
          (by rw [hx12_9, rdW_of_mem_eq (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))), hhdr.hbase])
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3153) (rd := .x12) (off := 1) (by omega) hpct10 dec_3153 hx12_10 (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3154) (target := lbl_sd_p1_call) (by omega) hpct11 dec_3154
          (pc_jal_fwd (idx := 3154) (off := 24) (target := 3160) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.2).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans (by dsimp [ca]; rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hcut])))),
          (hrt12 .x12).trans hx12_11⟩
      · -- mode = 1: 2500 taken -> 2507..2511 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := lbl_sd_p1_dual) (by omega) hpc5 dec_3148
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3148) (off := 28) (target := 3155) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3155) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3155 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3156) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3156
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3157) (a := stop) (off := 1) (by omega) hpct8 dec_3157
          (by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3158) (by omega) hpct9 dec_3158 hx11_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_ld_ex (idx := 3159) (addr := dlay.frameAddr sp + 40) (by omega) hpct10 dec_3159
          (by rw [hrt10 .x6 (by decide), hrt9 .x6 (by decide), hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5,
                  show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        have hregs11 : FPRegs dlay.toFPLayout t11 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt11 r hne.2.2).trans ((hrt10 r hne.2.1).trans ((hrt9 r hne.2.1).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r)))))) hregs5
        exact ⟨t11, ((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).mono (by omega) (by omega),
          hpct11, hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6)))), hregs11,
          (hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7))),
          (hrt11 .x11 (by decide)).trans hx11_10,
          by dsimp [cstop]; rw [hx12_11, rdW_of_mem_eq (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))))), hhdr.hcut]⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2512: ADDI x13, x0, 1; 2513: JAL x1, lbl_fp_slide_run (ret = 2514)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3160) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3160 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3161) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3161
      (pc_jal_bwd (idx := 3161) (off := 2096908) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3162) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm13_s]; exact hMU i j hi hij)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans h56
    -- 2514: call_load_fp; 2515: LD x7, 64(x6); 2516: BNE x7, x0, lbl_sd_frame_start
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3162) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3162
      (pc_jal_bwd (idx := 3162) (off := 2092184) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3163) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3163
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 954 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16 (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
        (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): 2516 not taken -> decrement `fp[56]` -> jump to `2495` -> apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := 3165) (by omega) hpc16 dec_3164
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3165) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3165
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3166) (a := i) (off := 1) (by omega) hpc18 dec_3166
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3167) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3167
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3168) (target := lbl_sd_p1_lp) (by omega) hpc20 dec_3168
        (pc_jal_bwd (idx := 3168) (off := 2097052) (target := 3143) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Apply Domino preservation for P0 and all earlier P1!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9529 10000 R1 base cut ∧
          ∀ r, b1 + rem' < r → r < stop - base → DualCleanFP 9529 10000 R1 cut (base + r + 1) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hdu⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        have hp0' := primalCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC
          (hbD1_all (base + 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0
        refine ⟨hp0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · have hdom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := base + i + 1) (rHi := stop)
            (by dsimp [i]; omega) (by dsimp [i]; omega) hstop hspC hspS
            (fun m hm1 hm2 => by
              have := hdu (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hdom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9529 10000 R1 cut stop ∧
          ∀ r, b1 + rem' < r → r < stop - base → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) cut := fun hm1 => by
        subst hm1; obtain ⟨hd0, hpr⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        have hd0' := dualCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) hstop hspC hspS
          (hbD1_all (stop - 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hd0
        refine ⟨hd0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hdom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := stop - 1 - i) (hi := cut)
            (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega) hspB hspC
            (fun m hm1 hm2 => by
              have := hpr (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hdom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem') := by
        have hsub : i - 1 = b1 + rem' := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 954 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
        (by omega : _ ≤ 75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
      have hcy_all : (75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) + (32 + cyLoopSplit rem' qSplit cySmall cyLarge) ≤
          32 + cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
        have hs := cyLoopSplit_succ rem' qSplit cySmall cyLarge hqSplit_lo; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2516 taken -> jump to `lbl_sd_frame_start (2477)` with strict drop!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3164
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3164) (off := 8036) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) + 1 ≤ 32 + cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
        have h1 := cyLoopSplit_single_le rem' qSplit cySmall cyLarge hqSplit_lo; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

/-- Verified Phase 2 loop (`lbl_sd_p2_lp = 2523..2547`): runs child calls for `i = rem + 1` down to `2`. -/
private theorem run_sd_p2_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {sp ret mode base stop b1 cut rep qSplit cySmall cyLarge : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hqSplit_lo : 2 ≤ qSplit) (hqSplit_lt : qSplit < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp qSplit cySmall cyLarge) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem + 1 ≤ b1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem + 1) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9529 10000 R base cut ∧
        (∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 R cut (base + r + 1)) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → DualCleanFP 9529 10000 R (base + 1) (base + r + 1))) →
      (mode = 1 → DualCleanFP 9529 10000 R cut stop ∧
        (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 R (stop - 1 - r) cut) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → PrimalCleanFP 9529 10000 R (stop - 1 - r) (stop - 1))) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (32 + cyLoopSplit rem qSplit cySmall cyLarge) (32 + cyLoopSplit rem qSplit cySmall cyLarge) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
              ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
              ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := lbl_sd_p3) (by omega) hpc3 dec_3174
      (Or.inl ⟨by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, hx29_3]; decide,
        pc_branch_fwd (idx := 3174) (off := 88) (target := 3196) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    refine ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit]) (by simp [cyLoopSplit]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (rdW_of_mem_eq hm4_s _).trans hdir0, ?_, ?_⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
    · intro hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 hm0
      refine ⟨hp0, fun r hr2 hrlt => ?_⟩
      by_cases hrb : r ≤ b1
      · simp only [hrb, ↓reduceIte]; exact hp2 r (by omega) hrb
      · simp only [hrb, ↓reduceIte]; rw [show base + b1 = cut by subst hm0; simp [hcut]]; exact hp1 r (by omega) hrlt
    · intro hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 hm1
      refine ⟨hd0, fun u hu2 hult => ?_⟩
      by_cases hub : u ≤ b1
      · simp only [hub, ↓reduceIte]; exact hp2 u (by omega) hub
      · simp only [hub, ↓reduceIte]; rw [show stop - b1 = cut by subst hm1; simp [hcut]]; exact hp1 u (by omega) hult
  | succ rem' ih =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := rem' + 2
    have hi_ge2 : 2 ≤ i := by dsimp [i]; omega
    have hi_le : i ≤ b1 := by dsimp [i]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := 3175) (by omega) hpc3 dec_3174
      (Or.inr ⟨by rw [hx28_3, hx29_3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3175) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3175
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p2_call (2539)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then base + 1 else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else stop - 1
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2528 not taken -> 2529..2534 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := 3177) (by omega) hpc5 dec_3176
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3177) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3177 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3178) (addr := dlay.frameAddr sp + 16) (by omega) hpct7 dec_3178
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        have hx11_8v : t8.getReg .x11 = BitVec.ofNat 64 base := by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hbase]
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_add_nat_ex (regions := regions) (idx := 3179) (by omega) hpct8 dec_3179 hx11_8v
          ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5))) (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_addi_nat_ex (regions := regions) (idx := 3180) (rd := .x12) (off := 1) (by omega) hpct9 dec_3180 hx12_9 (by decide) (by decide) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx11_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3181) (rd := .x11) (off := 1) (by omega) hpct10 dec_3181
          ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans hx11_8v)) (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3182) (target := lbl_sd_p2_call) (by omega) hpct11 dec_3182
          (pc_jal_fwd (idx := 3182) (off := 20) (target := 3187) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.1).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans hx11_11,
          (hrt12 .x12).trans ((hrt11 .x12 (by decide)).trans hx12_10)⟩
      · -- mode = 1: 2528 taken -> 2535..2538 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := lbl_sd_p2_dual) (by omega) hpc5 dec_3176
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3176) (off := 28) (target := 3183) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3183) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3183 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3184) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3184
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3185) (a := stop) (off := 1) (by omega) hpct8 dec_3185
          (by rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3186) (by omega) hpct9 dec_3186 hx12_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        have hregs10 : FPRegs dlay.toFPLayout t10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt10 r hne.2.1).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.2).trans ((hrt7 r hne.1).trans (hrt6 r))))) hregs5
        exact ⟨t10, (((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
          hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))), hregs10,
          (hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)),
          hx11_10, (hrt10 .x12 (by decide)).trans hx12_9⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2539: ADDI x13, x0, 1; 2540: JAL x1, lbl_fp_slide_run (ret = 2541)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3187) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3187 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3188) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3188
      (pc_jal_bwd (idx := 3188) (off := 2096800) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · by_cases heq : i = b1
              · right; right; omega
              · right; left; omega
            · by_cases heq : i = b1
              · right; right; omega
              · left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3189) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun r j hr hrj => by rw [getS_of_mem_eq hm13_s]; exact hMU r j hr hrj)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans (by simpa [i] using h56)
    -- 2541..2543: check dirty
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3189) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3189
      (pc_jal_bwd (idx := 3189) (off := 2092076) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3190) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3190
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 954 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16 (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
        (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): decrement `fp[56]`, loop back to `2523`, apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := 3192) (by omega) hpc16 dec_3191
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3192) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3192
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3193) (a := i) (off := 1) (by omega) hpc18 dec_3193
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3194) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3194
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3195) (target := lbl_sd_p2_lp) (by omega) hpc20 dec_3195
        (pc_jal_bwd (idx := 3195) (off := 2097056) (target := 3171) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Domino preservation for P0, P1, AND earlier P2!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9529 10000 R1 base cut ∧
          (∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 R1 cut (base + r + 1)) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → DualCleanFP 9529 10000 R1 (base + 1) (base + r + 1)) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        -- 1. P0 primal domino gives BOTH P0 preservation AND PrefixSpanEqB at `base + 1`!
        have hp0_dom := fp_primal_domino_step hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC hp0
          (hsod1 (base + 1) (by omega) (Or.inl (by simp only [ca, ↓reduceIte]; omega)))
        -- 2. P1 downward dual domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut + 1`!
        have hp1_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := cut + 1) (rHi := stop)
          (by omega) (by omega) hstop hspC hspS
          (fun m hm1 hm2 => by
            have := hp1 (m - base) (by omega) (by omega)
            simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
          (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; dsimp [i]; omega)))
        have hspC1 : PrefixSpanEqB R R1 (cut + 1) (by omega) := hp1_dom.1 (cut + 1) le_rfl (by omega)
        refine ⟨hp0_dom.2, fun r hr1 hr2 => hp1_dom.2 (base + r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · -- `i < r ≤ b1`, so `i < b1` and `base + i + 1 < cut + 1`!
          have hp2_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := base + 1) (rLo := base + i + 1) (rHi := cut + 1)
            (by omega) (by dsimp [i] at hr1 hri ⊢; omega) (by omega) hp0_dom.1.2 hspC1
            (fun m hm1 hm2 => by
              have := hp2 (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hp2_dom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9529 10000 R1 cut stop ∧
          (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) cut) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) (stop - 1)) := fun hm1 => by
        subst hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        -- 1. D0 dual domino gives BOTH D0 preservation AND PrefixSpanEqB at `stop - 1`!
        have hd0_dom := fp_dual_domino_step hinv.hdet hinv1.hdet (by omega) hstop hspC hspS hd0
          (hsod1 (stop - 1) (by omega) (Or.inr (by simp only [cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
        -- 2. P1 upward primal domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut - 1`!
        have hp1_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := cut - 1) (hi := cut)
          (by omega) (by omega) (by omega) hspB hspC
          (fun m hm1 hm2 => by
            have := hp1 (stop - 1 - m) (by omega) (by omega)
            simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
          (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; dsimp [i]; omega)))
        have hspCm1 : PrefixSpanEqB R R1 (cut - 1) (by omega) := hp1_dom.1 (cut - 1) (by omega) le_rfl
        refine ⟨hd0_dom.2, fun r hr1 hr2 => hp1_dom.2 (stop - 1 - r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hp2_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := cut - 1) (rHi := stop - 1 - i) (hi := stop - 1)
            (by dsimp [i] at hr1 hri ⊢; omega) (by omega) (by omega) hspCm1 hd0_dom.1.2
            (fun m hm1 hm2 => by
              have := hp2 (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hp2_dom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem' + 1) := by
        have hsub : i - 1 = rem' + 1 := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 954 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
        (by omega : _ ≤ 75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge)
      have hcy_all : (75 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) + (32 + cyLoopSplit rem' qSplit cySmall cyLarge) ≤
          32 + cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
        have hs := cyLoopSplit_succ rem' qSplit cySmall cyLarge hqSplit_lo; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2543 taken -> `lbl_sd_frame_start (2477)`
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3191
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3191) (off := 7928) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (69 + if rem' + 2 ≤ qSplit then cySmall else cyLarge) + 1 ≤ 32 + cyLoopSplit (rem' + 1) qSplit cySmall cyLarge := by
        have h1 := cyLoopSplit_single_le rem' qSplit cySmall cyLarge hqSplit_lo; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

private theorem lll_gsRatio_ge_200_287 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 287 / 200)
    (haq : a + q ≤ k) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hstepQ : gsSqQ R (a + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (a + j + 1) (by omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (a + j + 1) (by omega)).2.1.le)
    have hstepR : (200 / 287 : ℝ) * gsSqR R (a + j) ≤ gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have hR : (gsSqQ R (a + j) (by omega) : ℝ) ≤ (287 / 200 : ℝ) * (gsSqQ R (a + j + 1) (by omega) : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
      linarith
    rw [pow_succ']
    calc (200 / 287 : ℝ) * ((200 / 287 : ℝ) ^ j)
        ≤ (200 / 287 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = ((200 / 287 : ℝ) * gsSqR R (a + j)) / gsSqR R a := by ring
      _ ≤ gsSqR R (a + j + 1) / gsSqR R a := div_le_div_of_nonneg_right hstepR hga.le

private theorem lll_dualGsRatio_ge_200_287 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 287 / 200)
    (haq : a + q ≤ k) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    let p := a + (q - 1 - (j + 1))
    have hp1 : p + 1 = a + (q - 1 - j) := by dsimp [p]; omega
    have hlov := hinv.hlov p (by dsimp [p]; omega)
    have hstepQ : gsSqQ R p (by dsimp [p]; omega) ≤ (287 / 200 : ℚ) * gsSqQ R (p + 1) (by dsimp [p]; omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (p + 1) (by dsimp [p]; omega)).2.1.le)
    have hstepR : gsSqR R p ≤ (287 / 200 : ℝ) * gsSqR R (p + 1) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
    have hgp : 0 < gsSqR R p := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgl : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hdiv_step : (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) ≤ gsSqR R (a + (q - 1)) / gsSqR R p := by
      rw [show (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) =
          gsSqR R (a + (q - 1)) / ((287 / 200 : ℝ) * gsSqR R (p + 1)) by field_simp]
      exact div_le_div_of_nonneg_left hgl.le hgp hstepR
    rw [← hp1] at hprev
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Verified Inner Pass Loop (`2477..2570`): runs `P0 → P1 → P2 → P3` up to `rem3 + 1` passes until clean! -/
private theorem run_sd_inner_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    {sp ret mode base stop b1 maxS rep qSplit cySmall cyLarge nodeCapP3 : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hqSplit_lo : 2 ≤ qSplit) (hqSplit_lt : qSplit < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp qSplit cySmall cyLarge) :
    let cut := if mode = 0 then base + b1 else stop - b1
    ∀ (rem3 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (954 : Int) ^ rem3 * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) < (1000 : Int) ^ rem3 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          ((rem3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3)
          ((rem3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
          PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
          DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 8 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w; rw [ha64] at hf_64w hf_64r
  intro rem3
  induction rem3 with
  | zero =>
    intro R MU D s hpow _ hinv
    exfalso
    have h1 := bD_gram_pos R hinv.hdet (by omega : base ≤ k)
    have h2 := bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega : cut ≤ k)
    have h3 := bD_gram_pos R hinv.hdet hstop
    simp only [pow_zero, one_mul] at hpow
    have h12 : 1 ≤ bD (gramMat R) base * bD (gramMat R) cut := by nlinarith
    nlinarith
  | succ rem3' ih =>
    intro R MU D s hpow hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    -- 2477..2486: Clear dirty (`fp[64] := 0`), setup P0 `(mode, p0a, p0stop, 1)`, call `lbl_fp_slide_run`!
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3125) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3125
      (pc_jal_bwd (idx := 3125) (off := 2092332) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 3126) (addr := dlay.frameDirty sp) (by omega) hpc1 dec_3126
      (by rw [hx6_1v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64w.1 hf_64w.2.1 hf_64w.2.2
    have hmem_s_2 : MemExcept s s2 (fun a => a = dlay.frameDirty sp) := fun a ha hne => by rw [hsd2_ne a ha hne, rdW_of_mem_eq hm1]
    have hdir2 : rdW s2 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by rw [hsd2_eq, getReg_x0]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6).trans hx6_1v
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
    have hkeep_2 : ∀ off < 64, rdW s2 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
      hmem_s_2 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)
    have hhdr2 : FrameHdr dlay sp ret mode base stop b1 cut rep s2 :=
      ⟨(hkeep_2 0 (by decide)).trans hhdr.hret, (hkeep_2 8 (by decide)).trans hhdr.hmode,
       (hkeep_2 16 (by decide)).trans hhdr.hbase, (hkeep_2 24 (by decide)).trans hhdr.hstop,
       (hkeep_2 32 (by decide)).trans hhdr.hb1, (hkeep_2 40 (by decide)).trans hhdr.hcut,
       (hkeep_2 48 (by decide)).trans hhdr.hrep⟩
    have hst2 : SDStatic dlay s2 := sdStatic_of_loopMod hst (hmem_s_2.mono fun _ h => by
      rw [h]; exact dirtyMod_to_sdLoopMod dlay (by unfold DirtyMod; rcases (show sp = 0 ∨ sp = 1 ∨ sp = 2 by omega) with rfl | rfl | rfl <;> simp))
    have hstk2 : HasSDStack dlay (sp + 1) frs' s2 := by
      have hk : ∀ a, a ≠ dlay.frameDirty sp → a < 2 ^ 64 → rdW s2 a = rdW s a := fun a hne ha => hmem_s_2 a ha hne
      exact ⟨hstk.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩
    -- 2479..2486: Load mode/base/cut -> if mode≠0 set x11:=cut, x12:=stop -> x13:=1 -> JAL lbl_fp_slide_run
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_ld_ex (idx := 3127) (addr := dlay.frameAddr sp + 8) (by omega) hpc2 dec_3127
      (by rw [hx6_2, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (idx := 3128) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3128
      (by rw [hr3 .x6 (by decide), hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (idx := 3129) (addr := dlay.frameAddr sp + 40) (by omega) hpc4 dec_3129
      (by rw [hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 mode := by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hx10_3, hhdr2.hmode]
    have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 base := by rw [hr5 .x11 (by decide), hx11_4, rdW_of_mem_eq hm3, hhdr2.hbase]
    have hx12_5v : s5.getReg .x12 = BitVec.ofNat 64 cut := by rw [hx12_5, rdW_of_mem_eq (hm4.trans hm3), hhdr2.hcut]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans (hr3 r hne.1))) hregs2
    let p0a : Nat := if mode = 0 then base else cut
    let p0stop : Nat := if mode = 0 then cut else stop
    have hp0_setup : ∃ s8 : State, GuardedRunsLe regions s5 s8 4 4 ∧
        s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p0_call) ∧ s8.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s8 ∧
        s8.getReg .x10 = BitVec.ofNat 64 mode ∧
        s8.getReg .x11 = BitVec.ofNat 64 p0a ∧
        s8.getReg .x12 = BitVec.ofNat 64 p0stop := by
      rcases hmode with rfl | rfl
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := lbl_sd_p0_call) (by omega) hpc5 dec_3130
          (Or.inl ⟨by rw [hx10_5, getReg_x0], pc_branch_fwd (idx := 3130) (off := 12) (target := 3133) (by decide) (by omega)⟩)
        exact ⟨t6, (GuardedRunsLe.of_exact rt6).mono (by omega) (by omega), hpct6, hmt6,
          FPRegs.of_sregs (fun r _ => hrt6 r) hregs5, (hrt6 .x10).trans hx10_5, (hrt6 .x11).trans hx11_5, (hrt6 .x12).trans hx12_5v⟩
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := 3131) (by omega) hpc5 dec_3130
          (Or.inr ⟨by rw [hx10_5, getReg_x0]; decide, rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx11_7, hrt7⟩ := step_mv_bv_ex (idx := 3131) (by omega) hpct6 dec_3131 ((hrt6 .x12).trans hx12_5v) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3132) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3132
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        have hregs8 : FPRegs dlay.toFPLayout t8 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans (hrt6 r))) hregs5
        exact ⟨t8, (((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).mono (by omega) (by omega),
          hpct8, hmt8.trans (hmt7.trans hmt6), hregs8,
          (hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans ((hrt6 .x10).trans hx10_5)),
          (hrt8 .x11 (by decide)).trans hx11_7, by dsimp [p0stop]; rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_2)), hhdr2.hstop]⟩
    obtain ⟨s8, r_p0s, hpc8, hm8_5, hregs8, hx10_8, hx11_8, hx12_8⟩ := hp0_setup
    obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3133) (rd := .x13) (rd_nat := 1) (by omega) hpc8 dec_3133 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (idx := 3134) (target := lbl_fp_slide_run) (by omega) hpc9 dec_3134
      (pc_jal_bwd (idx := 3134) (off := 2097016) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8_5.trans hm5_2))
    have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r hne.1).trans (hr9 r hne.2)) hregs8
    have hdisj_p0 : StackDisjoint mode p0a p0stop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [p0a, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0a, p0stop]; right; right; rcases hmode with rfl | rfl <;> rfl)
        (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
    obtain ⟨s11, R1, MU1, D1, r11, hpc11, hregs11, hst11, hstk11, hmem11, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB11, hD11, hMU11⟩ :=
      hchild R MU D (cmode := mode) (ca := p0a) (cstop := p0stop) (cret := 3135) (frs := frs')
        hmode (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by omega) hdisj_p0 hlat hinv hpc10 hx1_10
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
        ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))
        ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))
        ((hr10 .x13 (by decide)).trans hx13_9) hregs10
        (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2)
        (fun hsp0 => by
          subst hsp0
          exact (rdW_of_mem_eq hm10_2 _).trans ((hmem_s_2 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans
            (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1)))
        (fun r c hr hc => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
            (not_eq_frameDirty_bAddr dlay hr hc hl)).trans (hB r c hr hc))
        (fun j hj => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_eq_frameDirty_dAddr dlay hj hl)).trans (hD j hj))
        (fun i j hi hij => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega)
            (not_eq_frameDirty_muAddr dlay hi hij hl)).trans (hMU i j hi hij))
    have hmem_s_11 : MemExcept s s11 (SlideRunMod dlay sp) :=
      (hmem_s_2.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange FPSlideDualLayout.frameDirty; omega⟩)).trans
        (((MemExcept.of_mem_eq hm10_2 _).trans hmem11).mono fun _ => slideRunMod_mono_sp dlay (by omega))
    have hhdr11 : FrameHdr dlay sp ret mode base stop b1 cut rep s11 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr2 ((MemExcept.of_mem_eq hm10_2 _).trans hmem11)
    have hdt_2_11 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s2 s11 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm10_2 _) hdt1
    have hdt_s_11_p : DirtyTrack dlay 954 1000 sp frs R R1 s s11 := fun sl hsl => by
      have hne : dlay.frameDirty sl.val ≠ dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
      have heq : rdW s2 (dlay.frameDirty sl.val) = rdW s (dlay.frameDirty sl.val) :=
        hmem_s_2 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
      have h := hdt_2_11 sl (by omega); rw [hfrs_lt sl hsl] at h
      exact ⟨fun h1 => h.1 (heq.trans h1), fun h0 => h.2 (heq.trans h0)⟩
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hc =>
      hbD1 m hm (by
        dsimp [p0a, p0stop, cut]
        rcases hmode with rfl | rfl <;> rcases hc with h | h | h | h <;>
          simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega)))
    have hdir_p0 := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega)
      (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) hstop
      hfrs_sp hdir2 hdt_2_11
      (hbD1_all base (by omega) (Or.inl le_rfl))
      (hbD1_all cut (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    -- 2487..2489: check dirty after P0
    obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx6_12, _⟩ := call_load_fp dlay (idx := 3135) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc11 dec_3135
      (pc_jal_bwd (idx := 3135) (off := 2092292) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs11 hstk11.hsp_w
    have hx6_12v : s12.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_12
    obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_ld_ex (idx := 3136) (addr := dlay.frameDirty sp) (by omega) hpc12 dec_3136
      (by rw [hx6_12v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm13_11 : s13.mem = s11.mem := hm13.trans hm12
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr =>
      hr13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
    have hp0_sz : p0stop - p0a = b1 := by
      dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
    have hrun_p0 : GuardedRunsLe regions s s13 (75 + cyLarge) (75 + cyLarge) := by
      rw [hp0_sz, ite_eq_right (show ¬(b1 ≤ qSplit) by omega)] at r11
      have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_p0s).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
      exact (((ha.thenDo r11).thenDo r12).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    -- Helper to close any restart at `lbl_sd_frame_start (2477)` via `ih`!
    have hrestart : ∀ (sr : State) (Rr : Fin k → Fin k → Int) (MUr : Nat → Nat → Int) (Dr : Nat → Int),
        GuardedRunsLe regions s sr (cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3)
          (cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3) →
        sr.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
        FPRegs dlay.toFPLayout sr → SDStatic dlay sr → HasSDStack dlay (sp + 1) frs' sr →
        FrameHdr dlay sp ret mode base stop b1 cut rep sr →
        MemExcept s sr (SlideRunMod dlay sp) → SameRowLat Rr B0 → FPCholeskyInv Rr MUr Dr k FP_P p.alpha →
        DirtyTrack dlay 954 1000 sp frs R Rr s sr →
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rr m hm) →
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rr) m ≤ bD (gramMat R) m) →
        (1000 : Int) * (bD (gramMat Rr) base * bD (gramMat Rr) cut * bD (gramMat Rr) stop) <
          (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) →
        (∀ r c (hr : r < k) (hc : c < k), getS sr (dlay.bAddr r c) FP_L_B = Rr ⟨r, hr⟩ ⟨c, hc⟩) →
        (∀ j < k, getS sr (dlay.dAddr j) FP_L_W = Dr j) →
        (∀ i j, i < k → j < i → getS sr (dlay.muAddr i j) FP_L_MU = MUr i j) →
        ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
          GuardedRunsLe regions s sf
            ((rem3' + 1 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3)
            ((rem3' + 1 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧ sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
          FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧ MemExcept s sf (SlideRunMod dlay sp) ∧
          SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
          DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
          (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
            PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
            ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
          (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
            DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
            ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
          (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
      intro sr Rr MUr Dr hrun_r hpcr hregsr hstr hstkr hhdrr hmemr hlatr hinvr hdtr hsodr hbDr hdropr hBr hDr hMUr
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
        ih Rr MUr Dr sr (pow954_step hpow hdropr) hlatr hinvr hpcr hregsr hstr hstkr hhdrr hBr hDr hMUr
      have hcy : cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 +
          (rem3' + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 ≤
          (rem3' + 1 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by ring_nf; omega
      exact ⟨sf, Rf, MUf, Df, (hrun_r.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemr.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdtr hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsodr m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbDr m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    by_cases hdz0 : rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- P0 clean (`dirty = 0`): 2489 not taken -> 2490..2494 (`fp[56] := s - 1`) -> run P1!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := 3138) (by omega) hpc13 dec_3137
        (Or.inr ⟨by rw [hx7_13, rdW_of_mem_eq hm12, hdz0, getReg_x0], rfl⟩)
      have hx6_14 : s14.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr14 .x6).trans ((hr13 .x6 (by decide)).trans hx6_12v)
      obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 3138) (addr := dlay.frameAddr sp + 24) (by omega) hpc14 dec_3138
        (by rw [hx6_14, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
      obtain ⟨s16, r16, hpc16, hm16, hx29_16, hr16⟩ := step_ld_ex (idx := 3139) (addr := dlay.frameAddr sp + 16) (by omega) hpc15 dec_3139
        (by rw [hr15 .x6 (by decide), hx6_14, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
      obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_sub_nat_ex (regions := regions) (idx := 3140) (by omega) hpc16 dec_3140
        (by rw [hr16 .x28 (by decide), hx28_15, rdW_of_mem_eq (hm14.trans hm13_11), hhdr11.hstop])
        (by rw [hx29_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_11)), hhdr11.hbase]) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3141) (a := stop - base) (off := 1)
        (by omega) hpc17 dec_3141 hx28_17 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s19, r19, hpc19, hsd19_eq, hsd19_ne, hr19⟩ := step_sd_ex (idx := 3142) (addr := dlay.frameAddr sp + 56) (by omega) hpc18 dec_3142
        (by rw [hr18 .x6 (by decide), hr17 .x6 (by decide), hr16 .x6 (by decide), hr15 .x6 (by decide), hx6_14,
                show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      have hm18_11 : s18.mem = s11.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_11))))
      have hmem_11_19 : MemExcept s11 s19 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [hsd19_ne a ha hne, rdW_of_mem_eq hm18_11]
      have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r hne.1).trans ((hr17 r hne.1).trans ((hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r)))))) hregs13
      have hst19 : SDStatic dlay s19 := sdStatic_of_loopMod hst11 (hmem_11_19.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk19 : HasSDStack dlay (sp + 1) frs' s19 := by
        have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s19 a = rdW s11 a := fun a hne ha => hmem_11_19 a ha hne
        exact ⟨hstk11.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk11.hsp_w,
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hbase sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hstop sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hcut sl hsl)⟩
      have hhdr19 : FrameHdr dlay sp ret mode base stop b1 cut rep s19 := by
        have hk : ∀ off < 56, rdW s19 (dlay.frameAddr sp + off) = rdW s11 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hk 0 (by decide)).trans hhdr11.hret, (hk 8 (by decide)).trans hhdr11.hmode,
               (hk 16 (by decide)).trans hhdr11.hbase, (hk 24 (by decide)).trans hhdr11.hstop,
               (hk 32 (by decide)).trans hhdr11.hb1, (hk 40 (by decide)).trans hhdr11.hcut,
               (hk 48 (by decide)).trans hhdr11.hrep⟩
      have hdir19 : rdW s19 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_11_19 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz0
      -- Run Phase 1 (`run_sd_p1_lp`, `rem = stop - base - 1 - b1`)!
      obtain ⟨s20, R2, MU2, D2, r20, hregs20, hst20, hstk20, hhdr20, hmem20, hlat2, hinv2, hdt2, hsod2, hbD2, hout20, hB20, hD20, hMU20⟩ :=
        run_sd_p1_lp dlay p B0 hsp hmode hb1_2 hqSplit_lo hqSplit_lt hs_lo (by omega) hstop rfl hfrs_lt hfrs_sp hdisj_p hchild
          (stop - base - 1 - b1) R1 MU1 D1 s19 (by omega) hlat1 hinv1 hpc19 hregs19 hst19 hstk19 hhdr19
          (by rw [hsd19_eq, hx28_18, show b1 + (stop - base - 1 - b1) = stop - base - 1 by omega]) hdir19
          (fun hm0 => ⟨by simpa only [p0a, p0stop, cut, hm0, ↓reduceIte] using hcl0_1 hm0, fun _ h1 h2 => by omega⟩)
          (fun hm1 => ⟨by simpa only [p0a, p0stop, cut, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl1_1 hm1, fun _ h1 h2 => by omega⟩)
          (fun r c hr hc => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB11 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD11 j hj))
          (fun i j hi hij => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU11 i j hi hij))
      have hmem_s_20 : MemExcept s s20 (SlideRunMod dlay sp) :=
        (hmem_s_11.trans (hmem_11_19.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem20
      have hdt_s_19_p : DirtyTrack dlay 954 1000 sp frs R R1 s s19 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun sl _ => by
          have heq := hmem_11_19 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hdt_s_20_p : DirtyTrack dlay 954 1000 sp frs R R2 s s20 :=
        dirtyTrack_compose_frame hdisj_p hdt_s_19_p hdt2 (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
      have hsod_s_20 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
        spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
          (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      have hbD_s_20 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc => (hbD2 m hm hc).trans (hbD1_all m hm hc)
      have hrun_s_20 : GuardedRunsLe regions s s20 (40 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge)
          (40 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge) := by
        have h1 := (((((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
          (GuardedRunsLe.of_exact r19)
        exact (h1.thenDo r20).mono (by omega) (by omega)
      rcases hout20 with ⟨hpc20_r, hdrop20⟩ | ⟨hpc20_p2, hx6_20, hdir20, hcl0_20, hcl1_20⟩
      · -- P1 restarted!
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul (hbD1_all base (by omega) (Or.inl le_rfl))
            (hbD1_all cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
            (bD_gram_pos R1 hinv1.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
            (hbD1_all stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R1 hinv1.hdet hstop).le
            (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
        have hcy_le : 40 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge ≤
            cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by
          unfold cySDPass
          have h1 := cyLoopSplit_mono_rem (cySmall := cySmall) (cyLarge := cyLarge) hqSplit_lo (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
          omega
        exact hrestart s20 R2 MU2 D2 (hrun_s_20.mono hcy_le hcy_le) hpc20_r hregs20 hst20 hstk20 hhdr20
          hmem_s_20 hlat2 hinv2 hdt_s_20_p hsod_s_20 hbD_s_20 (by linarith) hB20 hD20 hMU20
      · -- P1 finished cleanly at `lbl_sd_p2_init (2521)`!
        -- 2521: LD x28, 32(x6); 2522: SD x6, x28, 56
        obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := step_ld_ex (idx := 3169) (addr := dlay.frameAddr sp + 32) (by omega) hpc20_p2 dec_3169
          (by rw [hx6_20, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
        obtain ⟨s22, r22, hpc22, hsd22_eq, hsd22_ne, hr22⟩ := step_sd_ex (idx := 3170) (addr := dlay.frameAddr sp + 56) (by omega) hpc21 dec_3170
          (by rw [hr21 .x6 (by decide), hx6_20, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hmem_20_22 : MemExcept s20 s22 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
          rw [hsd22_ne a ha hne, rdW_of_mem_eq hm21]
        have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr22 r).trans (hr21 r hne)) hregs20
        have hst22 : SDStatic dlay s22 := sdStatic_of_loopMod hst20 (hmem_20_22.mono fun _ h => by
          rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
        have hstk22 : HasSDStack dlay (sp + 1) frs' s22 := by
          have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s22 a = rdW s20 a := fun a hne ha => hmem_20_22 a ha hne
          exact ⟨hstk20.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk20.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hcut sl hsl)⟩
        have hhdr22 : FrameHdr dlay sp ret mode base stop b1 cut rep s22 := by
          have hk : ∀ off < 56, rdW s22 (dlay.frameAddr sp + off) = rdW s20 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_20_22 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr20.hret, (hk 8 (by decide)).trans hhdr20.hmode,
                 (hk 16 (by decide)).trans hhdr20.hbase, (hk 24 (by decide)).trans hhdr20.hstop,
                 (hk 32 (by decide)).trans hhdr20.hb1, (hk 40 (by decide)).trans hhdr20.hcut,
                 (hk 48 (by decide)).trans hhdr20.hrep⟩
        have hdir22 : rdW s22 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
          (hmem_20_22 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdir20
        -- Run Phase 2 (`run_sd_p2_lp`, `rem = b1 - 1`)!
        obtain ⟨s23, R3, MU3, D3, r23, hregs23, hst23, hstk23, hhdr23, hmem23, hlat3, hinv3, hdt3, hsod3, hbD3, hout23, hB23, hD23, hMU23⟩ :=
          run_sd_p2_lp dlay p B0 hsp hmode hb1_2 hqSplit_lo hqSplit_lt hs_lo (by omega) hstop rfl hfrs_lt hfrs_sp hdisj_p hchild
            (b1 - 1) R2 MU2 D2 s22 (by omega) hlat2 hinv2 hpc22 hregs22 hst22 hstk22 hhdr22
            (by rw [hsd22_eq, hx28_21, hhdr20.hb1, show b1 - 1 + 1 = b1 by omega]) hdir22
            (fun hm0 => ⟨(hcl0_20 hm0).1, (hcl0_20 hm0).2, fun _ h1 h2 => by omega⟩)
            (fun hm1 => ⟨(hcl1_20 hm1).1, (hcl1_20 hm1).2, fun _ h1 h2 => by omega⟩)
            (fun r c hr hc => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
              have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB20 r c hr hc))
            (fun j hj => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
              have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD20 j hj))
            (fun i j hi hij => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
              have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU20 i j hi hij))
        have hmem_s_23 : MemExcept s s23 (SlideRunMod dlay sp) :=
          (hmem_s_20.trans (hmem_20_22.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem23
        have hdt_s_22_p : DirtyTrack dlay 954 1000 sp frs R R2 s s22 :=
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_20_p (fun sl _ => by
            have heq := hmem_20_22 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
        have hdt_s_23_p : DirtyTrack dlay 954 1000 sp frs R R3 s s23 :=
          dirtyTrack_compose_frame hdisj_p hdt_s_22_p hdt3 (fun m hm hc => hbD3 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
        have hsod_s_23 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R3 m hm := fun m hm ho =>
          spanOrDropB_compose_le hm (hsod_s_20 m hm ho) (hsod3 m hm ho) (hbD3 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        have hbD_s_23 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R3) m ≤ bD (gramMat R) m := fun m hm hc => (hbD3 m hm hc).trans (hbD_s_20 m hm hc)
        have hrun_s_23 : GuardedRunsLe regions s s23
            (75 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge + cyLoopSplit (b1 - 1) qSplit cySmall cyLarge)
            (75 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge + cyLoopSplit (b1 - 1) qSplit cySmall cyLarge) := by
          exact (((hrun_s_20.thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by omega) (by omega)
        rcases hout23 with ⟨hpc23_r, hdrop23⟩ | ⟨hpc23_p3, hdir23, hcl0_23, hcl1_23⟩
        · -- P2 restarted!
          have hprod2 : bD (gramMat R2) base * bD (gramMat R2) cut * bD (gramMat R2) stop ≤
              bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
            mul_le_mul (mul_le_mul (hbD_s_20 base (by omega) (Or.inl le_rfl))
              (hbD_s_20 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
              (bD_gram_pos R2 hinv2.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
              (hbD_s_20 stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R2 hinv2.hdet hstop).le
              (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
          have hcy_le : 75 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge + cyLoopSplit (b1 - 1) qSplit cySmall cyLarge ≤
              cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by
            unfold cySDPass
            have h1 := cyLoopSplit_mono_rem (cySmall := cySmall) (cyLarge := cyLarge) hqSplit_lo (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
            omega
          exact hrestart s23 R3 MU3 D3 (hrun_s_23.mono hcy_le hcy_le) hpc23_r hregs23 hst23 hstk23 hhdr23
            hmem_s_23 hlat3 hinv3 hdt_s_23_p hsod_s_23 hbD_s_23 (by linarith) hB23 hD23 hMU23
        · -- P2 finished cleanly at `lbl_sd_p3 (2548)`! Execute Phase 3 (`2548..2569`)!
          obtain ⟨s24, r24, hpc24, hm24, hregs24, _, hx6_24, _⟩ := call_load_fp dlay (idx := 3196) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc23_p3 dec_3196
            (pc_jal_bwd (idx := 3196) (off := 2092048) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs23 hstk23.hsp_w
          have hx6_24v : s24.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_24
          obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 3197) (addr := dlay.frameAddr sp + 8) (by omega) hpc24 dec_3197
            (by rw [hx6_24v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
          obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 3198) (addr := dlay.frameAddr sp + 16) (by omega) hpc25 dec_3198
            (by rw [hr25 .x6 (by decide), hx6_24v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_ld_ex (idx := 3199) (addr := dlay.frameAddr sp + 24) (by omega) hpc26 dec_3199
            (by rw [hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s28, r28, hpc28, hm28, hx30_28, hr28⟩ := step_ld_ex (idx := 3200) (addr := dlay.frameAddr sp + 32) (by omega) hpc27 dec_3200
            (by rw [hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
          obtain ⟨s29, r29, hpc29, hm29, hx31_29, hr29⟩ := step_ld_ex (idx := 3201) (addr := dlay.frameAddr sp + 40) (by omega) hpc28 dec_3201
            (by rw [hr28 .x6 (by decide), hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
          have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
          have hx10_29 : s29.getReg .x10 = BitVec.ofNat 64 mode := by
            rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24, hhdr23.hmode]
          have hx28_29 : s29.getReg .x28 = BitVec.ofNat 64 base := by
            rw [hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hx28_26, rdW_of_mem_eq (hm25.trans hm24), hhdr23.hbase]
          have hx29_29 : s29.getReg .x29 = BitVec.ofNat 64 stop := by
            rw [hr29 .x29 (by decide), hr28 .x29 (by decide), hx29_27, rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hhdr23.hstop]
          have hx30_29 : s29.getReg .x30 = BitVec.ofNat 64 b1 := by
            rw [hr29 .x30 (by decide), hx30_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans hm24))), hhdr23.hb1]
          have hx31_29v : s29.getReg .x31 = BitVec.ofNat 64 cut := by
            rw [hx31_29, rdW_of_mem_eq (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))), hhdr23.hcut]
          have hregs29 : FPRegs dlay.toFPLayout s29 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr29 r hne.2.2.2.2).trans ((hr28 r hne.2.2.2.1).trans ((hr27 r hne.2.2.1).trans ((hr26 r hne.2.1).trans (hr25 r hne.1))))) hregs24
          -- 2554..2558: `x7 := min (2*b1 - 1) (stop - base)`
          obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_sub_nat_ex (regions := regions) (idx := 3202) (by omega) hpc29 dec_3202 hx29_29 hx28_29 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
          obtain ⟨s31, r31, hpc31, hm31, hx30_31, hr31⟩ := step_slli1_nat_ex (regions := regions) (idx := 3203) (by omega) hpc30 dec_3203 ((hr30 .x30 (by decide)).trans hx30_29) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
          obtain ⟨s32, r32, hpc32, hm32, hx30_32, hr32⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3204) (a := 2 * b1) (off := 1) (by omega) hpc31 dec_3204 hx30_31 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
          let p3len : Nat := min (2 * b1 - 1) (stop - base)
          have hp3len_setup : ∃ s34 : State, GuardedRunsLe regions s32 s34 2 2 ∧
              s34.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_len_ok) ∧ s34.mem = s32.mem ∧
              s34.getReg .x7 = BitVec.ofNat 64 p3len ∧
              (∀ r, r ≠ .x7 → s34.getReg r = s32.getReg r) := by
            have hx7_32 : s32.getReg .x7 = BitVec.ofNat 64 (stop - base) := (hr32 .x7 (by decide)).trans ((hr31 .x7 (by decide)).trans hx7_30)
            by_cases hle : stop - base ≤ 2 * b1 - 1
            · have hge : ¬ BitVec.slt (s32.getReg .x30) (s32.getReg .x7) := by
                rw [hx30_32, hx7_32]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
              obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := lbl_sd_p3_len_ok) (by omega) hpc32 dec_3205
                (Or.inl ⟨hge, pc_branch_fwd (idx := 3205) (off := 8) (target := 3207) (by decide) (by omega)⟩)
              exact ⟨t33, (GuardedRunsLe.of_exact rt33).mono (by omega) (by omega), hpct33, hmt33,
                by rw [hrt33 .x7, hx7_32, show p3len = stop - base by dsimp [p3len]; omega], fun r _ => hrt33 r⟩
            · have hlt : BitVec.slt (s32.getReg .x30) (s32.getReg .x7) = true := by
                rw [hx30_32, hx7_32]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr (by omega)
              obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := 3206) (by omega) hpc32 dec_3205 (Or.inr ⟨hlt, rfl⟩)
              obtain ⟨t34, rt34, hpct34, hmt34, hx7_34, hrt34⟩ := step_mv_bv_ex (regions := regions) (idx := 3206) (by omega) hpct33 dec_3206 ((hrt33 .x30).trans hx30_32) (by decide)
              exact ⟨t34, ((GuardedRunsLe.of_exact rt33).thenDo (GuardedRunsLe.of_exact rt34)).mono (by omega) (by omega),
                hpct34, hmt34.trans hmt33, by rw [hx7_34, show p3len = 2 * b1 - 1 by dsimp [p3len]; omega], fun r hr => (hrt34 r hr).trans (hrt33 r)⟩
          obtain ⟨s34, r_p3len, hpc34, hm34_32, hx7_34, hr34⟩ := hp3len_setup
          have hm34_23 : s34.mem = s23.mem := hm34_32.trans (hm32.trans (hm31.trans (hm30.trans hm29_23)))
          have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 mode := (hr34 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_29)))
          have hx28_34 : s34.getReg .x28 = BitVec.ofNat 64 base := (hr34 .x28 (by decide)).trans ((hr32 .x28 (by decide)).trans ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans hx28_29)))
          have hx29_34 : s34.getReg .x29 = BitVec.ofNat 64 stop := (hr34 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans ((hr31 .x29 (by decide)).trans ((hr30 .x29 (by decide)).trans hx29_29)))
          have hx31_34 : s34.getReg .x31 = BitVec.ofNat 64 cut := (hr34 .x31 (by decide)).trans ((hr32 .x31 (by decide)).trans ((hr31 .x31 (by decide)).trans ((hr30 .x31 (by decide)).trans hx31_29v)))
          have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x7 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr34 r hne.1).trans ((hr32 r hne.2).trans ((hr31 r hne.2).trans (hr30 r hne.1)))) hregs29
          -- 2559..2564: setup `(p3a, p3stop)` -> `lbl_sd_p3_call (2565)`
          let p3a : Nat := if mode = 0 then cut - 1 else stop - p3len
          let p3stop : Nat := if mode = 0 then base + p3len else cut + 1
          have hp3_args : ∃ s37 : State, GuardedRunsLe regions s34 s37 4 4 ∧
              s37.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_call) ∧ s37.mem = s34.mem ∧
              FPRegs dlay.toFPLayout s37 ∧
              s37.getReg .x10 = BitVec.ofNat 64 mode ∧
              s37.getReg .x11 = BitVec.ofNat 64 p3a ∧
              s37.getReg .x12 = BitVec.ofNat 64 p3stop := by
            rcases hmode with rfl | rfl
            · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := 3208) (by omega) hpc34 dec_3207
                (Or.inr ⟨by rw [hx10_34, getReg_x0], rfl⟩)
              obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3208) (a := cut) (off := 1)
                (by omega) hpct35 dec_3208 ((hrt35 .x31).trans hx31_34) (by decide) rfl (by decide) (by decide) (by dsimp [cut]; omega) (by dsimp [cut]; have := dlay.hkN; omega)
              obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_add_nat_ex (regions := regions) (idx := 3209) (by omega) hpct36 dec_3209
                ((hrt36 .x28 (by decide)).trans ((hrt35 .x28).trans hx28_34)) ((hrt36 .x7 (by decide)).trans ((hrt35 .x7).trans hx7_34)) (by decide)
              obtain ⟨t38, rt38, hpct38, hmt38, hrt38⟩ := step_j_ex (regions := regions) (idx := 3210) (target := lbl_sd_p3_call) (by omega) hpct37 dec_3210
                (pc_jal_fwd (idx := 3210) (off := 12) (target := 3213) (by decide) (by omega))
              have hregs38 : FPRegs dlay.toFPLayout t38 := FPRegs.of_sregs (fun r hr => by
                have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                exact (hrt38 r).trans ((hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r)))) hregs34
              exact ⟨t38, ((((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).thenDo (GuardedRunsLe.of_exact rt38)).mono (by omega) (by omega),
                hpct38, hmt38.trans (hmt37.trans (hmt36.trans hmt35)), hregs38,
                (hrt38 .x10).trans ((hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34))),
                (hrt38 .x11).trans ((hrt37 .x11 (by decide)).trans hx11_36), (hrt38 .x12).trans hx12_37⟩
            · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := lbl_sd_p3_dual) (by omega) hpc34 dec_3207
                (Or.inl ⟨by rw [hx10_34, getReg_x0]; decide, pc_branch_fwd (idx := 3207) (off := 16) (target := 3211) (by decide) (by omega)⟩)
              obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_sub_nat_ex (regions := regions) (idx := 3211) (by omega) hpct35 dec_3211
                ((hrt35 .x29).trans hx29_34) ((hrt35 .x7).trans hx7_34) (by dsimp [p3len]; omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
              obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_addi_nat_ex (regions := regions) (idx := 3212) (rd := .x12) (off := 1)
                (by omega) hpct36 dec_3212 ((hrt36 .x31 (by decide)).trans ((hrt35 .x31).trans hx31_34)) (by decide) (by decide) (by decide)
              have hregs37 : FPRegs dlay.toFPLayout t37 := FPRegs.of_sregs (fun r hr => by
                have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                exact (hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r))) hregs34
              exact ⟨t37, (((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).mono (by omega) (by omega),
                hpct37, hmt37.trans (hmt36.trans hmt35), hregs37,
                (hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34)),
                (hrt37 .x11 (by decide)).trans hx11_36, hx12_37⟩
          obtain ⟨s37, r_p3a, hpc37, hm37_34, hregs37, hx10_37, hx11_37, hx12_37⟩ := hp3_args
          -- 3213: ADDI x13, x0, 0; 3214: JAL x1, lbl_fp_direct_step (ret = 3215)
          obtain ⟨s37a, r37a, hpc37a, hm37a, _, hr37a⟩ := step_li_nat_ex (regions := regions) (idx := 3213) (rd := .x13) (rd_nat := 0) (by omega) hpc37 dec_3213 (by decide) (by decide) (by decide)
          obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (idx := 3214) (target := lbl_fp_direct_step) (by omega) hpc37a dec_3214
            (pc_jal_bwd (idx := 3214) (off := 2096084) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm38_23 : s38.mem = s23.mem := hm38.trans (hm37a.trans (hm37_34.trans hm34_23))
          have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun r hr =>
            (hr38 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
              (hr37a r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs37
          have hp3q_eq : p3stop - p3a = p3len - (b1 - 1) := by
            dsimp [p3a, p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
          have hp3q_le_maxS : p3stop - p3a ≤ maxS := by rw [hp3q_eq]; dsimp [p3len]; omega
          have hdisj_p3 : StackDisjoint mode p3a p3stop (sp + 1) frs' :=
            stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
              (by dsimp [p3a, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
              (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
              (by dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp
                  · left; omega
                  · right; left; omega)
              (by dsimp [p3a, p3stop, cut]; right; right; rcases hmode with rfl | rfl <;> simp <;> omega)
          have hprof3 : (∃ ch : ChernoffProfile (p3stop - p3a)
                (if mode = 0 then (fun j => gsSqR R3 (p3a + j) / gsSqR R3 p3a)
                 else (fun j => gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j)))),
              ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
            (∀ j < p3stop - p3a, gsLoBound (p3stop - p3a) ≤
              if mode = 0 then gsSqR R3 (p3a + j) / gsSqR R3 p3a
              else gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j))) := by
            rcases hmode with rfl | rfl
            · rw [ite_eq_left rfl]; simp only [↓reduceIte]
              exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
                (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, p3len] at *; omega))
                  (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega)))
                (by rw [Nat.add_zero, div_self (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega)).ne'])
                (lll_gsRatio_ge_200_287 hinv3 hA.halpha_287_200 (by dsimp [p3a, p3stop, p3len] at *; omega))
                (fun j hj2 hjlt => by
                  have hcl_d := (hcl0_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
                  have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
                  simp only [hgt_b1, ↓reduceIte] at hcl_d
                  have hcl_d' : DualCleanFP 9529 10000 R3 (p3a + 1) (p3a + j + 1) := by
                    simpa only [show p3a + 1 = base + b1 by dsimp [p3a, cut]; omega,
                      show p3a + j + 1 = base + (b1 - 1 + j) + 1 by dsimp [p3a, cut]; omega] using hcl_d
                  have hlog := log_dual_of_cleanFP hinv3.hdet (base := p3a) (start := 1) (i := j)
                    (by dsimp [p3a, p3stop, cut, p3len] at *; omega) (by omega) (by omega)
                    (by dsimp [p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_104; omega)
                    hcl_d' (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega))
                    (fun u => Real.log (gsSqR R3 (p3a + u) / gsSqR R3 p3a)) (fun _ _ => rfl)
                  simpa only [show j + 1 - 1 = j by omega] using hlog)
            · rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
                (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
                  (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega)))
                (by rw [Nat.sub_zero, div_self (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega)).ne'])
                (lll_dualGsRatio_ge_200_287 hinv3 hA.halpha_287_200 (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
                (fun j hj2 hjlt => by
                  let q3 := p3stop - p3a
                  have hcLast : 0 < gsSqR R3 (p3a + (q3 - 1)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega)
                  let dFwd : Nat → ℝ := fun r => Real.log (gsSqR R3 (p3a + r) / gsSqR R3 (p3a + (q3 - 1)))
                  have hd_rev : ∀ t < q3, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - t))) = -dFwd (q3 - 1 - t) := fun t ht => by
                    have hp : 0 < gsSqR R3 (p3a + (q3 - 1 - t)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega)
                    dsimp only [dFwd]; rw [Real.log_div hcLast.ne' hp.ne', Real.log_div hp.ne' hcLast.ne']; ring
                  have hcl_p := (hcl1_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
                  have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
                  simp only [hgt_b1, ↓reduceIte] at hcl_p
                  have hcl_p' : PrimalCleanFP 9529 10000 R3 (p3a + (q3 - 1 - j)) (p3a + (q3 - 1)) := by
                    simpa only [show p3a + (q3 - 1 - j) = stop - 1 - (b1 - 1 + j) by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega,
                      show p3a + (q3 - 1) = stop - b1 by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega] using hcl_p
                  have hlogP := log_primal_of_cleanFP hinv3.hdet (base := p3a) (i := q3 - 1 - j) (stop := q3 - 1)
                    (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega) (by dsimp [q3] at *; omega)
                    (by dsimp [q3] at *; omega) (by dsimp [q3, p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_104; omega)
                    hcl_p' hcLast dFwd (fun _ _ => rfl)
                  have hL_eq : q3 - 1 - (q3 - 1 - j) = j := by dsimp [q3] at *; omega
                  dsimp only [] at hlogP; rw [hL_eq] at hlogP
                  have hsum_eq : (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) =
                      -(∑ r ∈ Finset.Ico (q3 - 1 - j + 1) (q3 - 1), dFwd r) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_bij (fun u _ => q3 - 1 - u)
                      (fun u hu => by simp only [Finset.mem_Ico] at hu ⊢; dsimp [q3] at *; omega)
                      (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; dsimp [q3] at *; omega)
                      (fun r hr => ⟨q3 - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [q3] at *; omega, by simp only [Finset.mem_Ico] at hr; dsimp [q3] at *; omega⟩)
                      (fun u hu => hd_rev u (by have := (Finset.mem_Ico.mp hu).2; dsimp [q3] at *; omega))
                  have hdj := hd_rev j hjlt
                  change (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) -
                      ((j - 1 : Nat) : ℝ) * Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - j))) ≤ _
                  rw [hsum_eq, hdj]; linarith)
          obtain ⟨s39, passed3, R4, MU4, D4, r39, hpc39, hx10_39, hregs39, hst39, hstk39, hmem39, _, _, _,
              hlat4, hinv4, hdt4, hsod4, hbD4, hcl4, hpass4, hB39, hD39, hMU39⟩ :=
            run_fp_direct_step dlay p B0 hA R3 MU3 D3 hmode (by rw [hp3q_eq]; dsimp [p3len]; omega) (by omega)
              (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (by omega) le_rfl hdisj_p3
              hlat3 hinv3 (chernoffProfileProvider_of_unclamped hprof3.1) hprof3.2 hpc38 hx1_38 ((hr38 .x10 (by decide)).trans ((hr37a .x10 (by decide)).trans hx10_37))
              ((hr38 .x11 (by decide)).trans ((hr37a .x11 (by decide)).trans hx11_37)) ((hr38 .x12 (by decide)).trans ((hr37a .x12 (by decide)).trans hx12_37)) hregs38
              (sdStatic_of_mem_eq hst23 hm38_23) (hasSDStack_of_mem_eq hstk23 hm38_23)
              (show SDThresh dlay (sp + 1) (p3stop - p3a) 953 s38 by
                by_cases hsp0 : sp = 0
                · subst hsp0
                  refine Or.inr ⟨rfl, Or.inr ⟨rfl, b1, by rw [hp3q_eq]; dsimp [p3len]; omega, by have := dlay.hkN; unfold FP_N at this; omega, ?_⟩⟩
                  exact (rdW_of_mem_eq hm38_23 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr23.hb1)
                · exact Or.inr ⟨rfl, Or.inl (by omega)⟩)
              (fun r c hr hc => by rw [getS_of_mem_eq hm38_23]; exact hB23 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm38_23]; exact hD23 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm38_23]; exact hMU23 i j hi hij)
          have hmem_23_39 : MemExcept s23 s39 (SlideRunMod dlay (sp + 1)) :=
            ((MemExcept.of_mem_eq hm38_23 _).trans hmem39).mono fun _ => directStepMod_to_slideRunMod dlay
          have hmem_s_39 : MemExcept s s39 (SlideRunMod dlay sp) :=
            hmem_s_23.trans (hmem_23_39.mono fun _ => slideRunMod_mono_sp dlay (by omega))
          have hhdr39 : FrameHdr dlay sp ret mode base stop b1 cut rep s39 :=
            FrameHdr.of_memExcept_slide (by omega) hsp hhdr23 hmem_23_39
          have hdt_23_39 : DirtyTrack dlay 954 1000 (sp + 1) frs' R3 R4 s23 s39 :=
            dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm38_23 _) hdt4
          have hdt_s_39_p : DirtyTrack dlay 954 1000 sp frs R R4 s s39 :=
            dirtyTrack_compose_frame hdisj_p hdt_s_23_p (fun sl hsl => by have h := hdt_23_39 sl (by omega); rwa [hfrs_lt sl hsl] at h)
              (fun m hm hc => hbD4 m hm (by
                dsimp [p3a, p3stop, cut, p3len]
                rcases hmode with rfl|rfl <;> rcases hc with h|h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inl (by omega)
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inl (by omega))))
          have hbD4_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
              bD (gramMat R4) m ≤ bD (gramMat R3) m := fun m hm hc =>
            hbD4 m hm (by
              rcases hmode with rfl|rfl <;> rcases hc with h|h|h|h <;>
                simp only [p3a, p3stop, cut, p3len, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inl (by omega)))
          have hsod_s_39 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R4 m hm := fun m hm ho =>
            spanOrDropB_compose_le hm (hsod_s_23 m hm ho)
              (hsod4 m hm (by
                dsimp [p3a, p3stop, cut, p3len]
                rcases hmode with rfl|rfl <;> rcases ho with h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)))
              (hbD4_all m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          have hbD_s_39 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
              bD (gramMat R4) m ≤ bD (gramMat R) m := fun m hm hc => (hbD4_all m hm hc).trans (hbD_s_23 m hm hc)
          have hrun_s_39 : GuardedRunsLe regions s s39
              (125 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge +
                cyLoopSplit (b1 - 1) qSplit cySmall cyLarge + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3)
              (125 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge +
                cyLoopSplit (b1 - 1) qSplit cySmall cyLarge + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) := by
            have h1 := ((((((((((hrun_s_23.thenDo r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo
              (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
              (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
              (GuardedRunsLe.of_exact r32)).thenDo r_p3len).thenDo r_p3a
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3) hp3q_le_maxS
            exact (((h1.thenDo (GuardedRunsLe.of_exact r37a)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39).mono (by omega) (by omega)
          have hcy_pass_le : (125 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge +
                cyLoopSplit (b1 - 1) qSplit cySmall cyLarge + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) + 30 ≤
              cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by
            unfold cySDPass
            have h1 := cyLoopSplit_mono_rem (cySmall := cySmall) (cyLarge := cyLarge) hqSplit_lo (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
            omega
          cases passed3
          · -- P3 CLEAN (`passed3 = false`): `R4 = R3`, `dirty` stays `0`, falls through to `2570`!
            obtain ⟨rfl, hcl3_0, hcl3_1⟩ := hcl4 rfl
            obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := 3216) (by omega) hpc39 dec_3215
              (Or.inr ⟨by rw [hx10_39, getReg_x0]; decide, rfl⟩)
            obtain ⟨s41, r41, hpc41, hm41, hregs41, _, hx6_41, _⟩ := call_load_fp dlay (idx := 3216) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc40 dec_3216
              (pc_jal_bwd (idx := 3216) (off := 2091968) (target := 1920) (by decide) (by decide) (by omega) (by omega))
              (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) ((rdW_of_mem_eq hm40 _).trans hstk39.hsp_w)
            have hx6_41v : s41.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_41
            obtain ⟨s42, r42, hpc42, hm42, hx7_42, hr42⟩ := step_ld_ex (idx := 3217) (addr := dlay.frameDirty sp) (by omega) hpc41 dec_3217
              (by rw [hx6_41v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
              hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
            have hdir39 : rdW s39 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by
              have htr := (hdt_23_39 ⟨sp, hsp⟩ (Nat.lt_succ_self sp)).2 hdir23
              rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, _, hdrop⟩
              · exact hz
              · exfalso; have hpos := bD_gram_pos R4 hinv3.hdet hr; norm_num at hdrop; linarith
            obtain ⟨s43, r43, hpc43, hm43, hr43⟩ := step_bne_ex (regions := regions) (idx := 3218) (target := 3219) (by omega) hpc42 dec_3218
              (Or.inr ⟨by rw [hx7_42, rdW_of_mem_eq (hm41.trans hm40), hdir39, getReg_x0], rfl⟩)
            have hm43_39 : s43.mem = s39.mem := hm43.trans (hm42.trans (hm41.trans hm40))
            have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr43 r).trans (hr42 r hne)) hregs41
            have hcy_fin : (125 + (75 + cyLarge) + cyLoopSplit (stop - base - 1 - b1) qSplit cySmall cyLarge +
                cyLoopSplit (b1 - 1) qSplit cySmall cyLarge + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) + 28 ≤
                (rem3' + 1 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by
              have h1 : 1 * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 ≤
                  (rem3' + 1 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := Nat.mul_le_mul_right _ (by omega)
              omega
            refine ⟨s43, R4, MU4, D4,
              ((((hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).mono (by omega) (by omega),
              hpc43, (hr43 .x6).trans ((hr42 .x6 (by decide)).trans hx6_41v), hregs43,
              sdStatic_of_mem_eq hst39 hm43_39, hasSDStack_of_mem_eq hstk39 hm43_39, hhdr39.of_mem_eq hm43_39,
              hmem_s_39.trans (MemExcept.of_mem_eq hm43_39 _), hlat4, hinv4,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm43_39 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm43_39 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
              hsod_s_39, hbD_s_39, ?_, ?_,
              fun r c hr hc => by rw [getS_of_mem_eq hm43_39]; exact hB39 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm43_39]; exact hD39 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm43_39]; exact hMU39 i j hi hij⟩
            · intro hm0; exact ⟨(hcl0_23 hm0).1, by simpa only [p3a, p3stop, p3len, hm0, ↓reduceIte] using hcl3_0 hm0, (hcl0_23 hm0).2⟩
            · intro hm1; exact ⟨(hcl1_23 hm1).1, by simpa only [p3a, p3stop, p3len, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl3_1 hm1, (hcl1_23 hm1).2⟩
          · -- P3 PROGRESS (`passed3 = true`): 2566 taken -> restart at `lbl_sd_frame_start (2477)` with strict `bD[cut]` drop!
            obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := lbl_sd_frame_start) (by omega) hpc39 dec_3215
              (Or.inl ⟨by rw [hx10_39, getReg_x0]; decide,
                pc_branch_bwd (idx := 3215) (off := 7832) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
            have hdrop_cut : (1000 : Int) * bD (gramMat R4) cut < (954 : Int) * bD (gramMat R3) cut := by
              have h1 := (hpass4 rfl).1
              have htgt_eq : (if mode = 0 then p3a + 1 else p3stop - 1) = cut := by
                dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
              rwa [htgt_eq] at h1
            have hdrop_all : (1000 : Int) * (bD (gramMat R4) base * bD (gramMat R4) cut * bD (gramMat R4) stop) <
                (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) := by
              have hc_le : bD (gramMat R3) cut ≤ bD (gramMat R) cut :=
                hbD_s_23 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl)))
              exact bD_triple_drop hinv.hdet hinv4.hdet (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop
                (hbD_s_39 base (by omega) (Or.inl le_rfl))
                (hbD_s_39 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
                (hbD_s_39 stop hstop (Or.inr (Or.inl le_rfl))) (Or.inr (Or.inl (by linarith)))
            exact hrestart s40 R4 MU4 D4 ((hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).mono (by omega) (by omega))
              hpc40 (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) (sdStatic_of_mem_eq hst39 hm40)
              (hasSDStack_of_mem_eq hstk39 hm40) (hhdr39.of_mem_eq hm40)
              (hmem_s_39.trans (MemExcept.of_mem_eq hm40 _)) hlat4 hinv4
              (DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm40 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm40 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩))
              hsod_s_39 hbD_s_39 hdrop_all
              (fun r c hr hc => by rw [getS_of_mem_eq hm40]; exact hB39 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm40]; exact hD39 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm40]; exact hMU39 i j hi hij)
    · -- P0 dirty (`dirty ≠ 0`): 2489 taken -> `lbl_sd_frame_start (2477)`!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := lbl_sd_frame_start) (by omega) hpc13 dec_3137
        (Or.inl ⟨by rw [hx7_13, rdW_of_mem_eq hm12, getReg_x0]; exact hdz0,
          pc_branch_bwd (idx := 3137) (off := 8144) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm14_11 : s14.mem = s11.mem := hm14.trans hm13_11
      have hcy_le : (75 + cyLarge) + 1 ≤ cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 := by
        unfold cySDPass; omega
      exact hrestart s14 R1 MU1 D1 ((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).mono hcy_le hcy_le) hpc14
        (FPRegs.of_sregs (fun r _ => hr14 r) hregs13) (sdStatic_of_mem_eq hst11 hm14_11)
        (hasSDStack_of_mem_eq hstk11 hm14_11) (hhdr11.of_mem_eq hm14_11)
        (hmem_s_11.trans (MemExcept.of_mem_eq hm14_11 _)) hlat1 hinv1
        (DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm14_11 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm14_11 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩))
        (fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
        hbD1_all (hdir_p0.2 hdz0)
        (fun r c hr hc => by rw [getS_of_mem_eq hm14_11]; exact hB11 r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm14_11]; exact hD11 j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm14_11]; exact hMU11 i j hi hij)

/-- Verified Frame Pop (`lbl_sd_pop = 2668..2673`). -/
private theorem run_sd_pop {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs frs' : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 3) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 cut rep s) :
    ∃ sf : State, GuardedRunsLe regions s sf 30 30 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (fun a => a = dlay.db + 192) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 62 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 62 by decide)
  have hf_0r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 0 < 62 by omega)
  have ha0 : dlay.db + 8 * (32 + 10 * sp + 0) = dlay.frameAddr sp + 0 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha0] at hf_0r
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx6_1, _⟩ := call_load_fp dlay (idx := 3317) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc dec_3317
    (pc_jal_bwd (idx := 3317) (off := 2091564) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
  have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
  obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (idx := 3318) (addr := dlay.frameAddr sp + 0) (by omega) hpc1 dec_3318
    (by rw [hx6_1v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) hf_0r.1 hf_0r.2.1 hf_0r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3319) (addr := dlay.db + 192) (by omega) hpc2 dec_3319
    (by rw [hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3320) (a := sp + 1) (off := 1) (by omega) hpc3 dec_3320
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]) (by decide) rfl (by decide) (by decide) (by omega) (by omega)
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3321) (addr := dlay.db + 192) (by omega) hpc4 dec_3321
    (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (regions := regions) (idx := 3322) (target := ret) (by omega) hpc5 dec_3322
    (by rw [hr5 .x1, hr4 .x1 (by decide), hr3 .x1 (by decide), hx1_2, rdW_of_mem_eq hm1, hhdr.hret]) hret
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem_s_6 : MemExcept s s6 (fun a => a = dlay.db + 192) := fun a ha hne => by
    rw [rdW_of_mem_eq hm6, hsd5_ne a ha hne, rdW_of_mem_eq hm4_s]
  have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 r).trans ((hr5 r).trans ((hr4 r hne.2).trans ((hr3 r hne.2).trans (hr2 r hne.1))))) hregs1
  have hstk6 : HasSDStack dlay sp frs s6 := by
    refine ⟨by omega, by rw [rdW_of_mem_eq hm6, hsd5_eq, hx7_4, show sp + 1 - 1 = sp by omega], ?_, ?_, ?_⟩
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  exact ⟨s6, (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
    hpc6, hregs6, sdStatic_of_loopMod hst (hmem_s_6.mono fun _ h => by rw [h]; exact slideRunMod_to_sdLoopMod dlay (sp := sp) (Or.inr (Or.inl rfl))),
    hstk6, hmem_s_6⟩

/-- Verified Outer Loop (`2477..2673`): runs `Inner → Tail-Trim → Final → AfterFinal` until clean (`rep = 1`)
or exits after at most ONE `Final` (`rep = 0`)! -/
private theorem run_sd_outer_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    {sp ret mode base stop b1 pbCap maxS rep qSplit cySmall cyLarge nodeCapP3 nodeCapFinal : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (htrim_ce : rep = 0 → checkTrimCE b1 (stop - base) = true)
    (hb1_2 : 2 ≤ b1) (hb1_106 : b1 ≤ 114) (hqSplit_lo : 2 ≤ qSplit) (hqSplit_lt : qSplit < b1) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcert : ∀ (s : Nat) (gsRatio : Nat → ℝ), b1 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfile106 s b1 pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCapFinal gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp qSplit cySmall cyLarge) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyOne := 40 + (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
    ∀ (rem1 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (rep = 1 → (954 : Int) ^ rem1 * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) < (1000 : Int) ^ rem1) →
      (rep = 0 → rem1 = 0) →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (30 + (rem1 + 1) * cyOne) (30 + (rem1 + 1) * cyOne) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay sp frs sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
        (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyOne
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_48r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 6 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha48 : dlay.db + 8 * (32 + 10 * sp + 6) = dlay.frameAddr sp + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha48] at hf_48r; rw [ha56] at hf_56w hf_56r
  intro rem1
  induction rem1 with
  | zero =>
    intro R MU D s hpow1 _ hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    by_cases hrep1 : rep = 1
    · exfalso
      have h1 := hpow1 hrep1; simp at h1
      have hidx_le : (if mode = 0 then base + 1 else stop - 1) ≤ k := by rcases hmode with rfl|rfl <;> simp <;> omega
      have hpos := bD_gram_pos R hinv.hdet hidx_le
      omega
    · have hrep0 : rep = 0 := by rcases hrep with h | h; exact h; exact absurd h hrep1
      -- Run `run_sd_inner_lp` -> `Trim` -> `Final` -> `lbl_sd_after_final (2664)` -> ALWAYS exits to `lbl_sd_pop (2668)` since `rep = 0`!
      obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
        run_sd_inner_lp dlay p B0 hA hsp hmode hb1_2 hqSplit_lo hqSplit_lt hs_lo hs_hi hmaxS_le hmaxS_104 hstop hp3_prof hfrs_lt hfrs_sp hdisj_p hchild
          fuel3 R MU D s (hA.hfuel3 R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
          hlat hinv hpc hregs hst hstk hhdr hB hD hMU
      -- 2570: LD x7, 8(x6)
      obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 3219) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_3219
        (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
      have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
      have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
      have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
        hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
      -- Execute Trim + Final reaching `lbl_sd_after_final (2664)` with `passed` in `x10`!
      have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
          GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
          sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
          sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
          FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
          MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
          DirtyTrack dlay 954 1000 sp frs R1 R2 s1 sa ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
          (mode = 0 → PrimalBlockCE R1 R2 base stop) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
          (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
        rcases hmode with rfl | rfl
        · -- PRIMAL (`mode = 0`): 2571 not taken -> 2572..2573 -> `run_sd_trim_p` -> `lbl_sd_trim_clean` or `lbl_sd_final_p`!
          obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := 3221) (by omega) hpc2 dec_3220
            (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
          obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3221) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_3221
            (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3222) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3222
            (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
          have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
          have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
          have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
          have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
            have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
            (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
          obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
            run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
              (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
              (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
              (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
                (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
          have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) :=
            (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
          have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
          have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
          have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
            have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
              hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
            exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
          have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
            have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
            have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
                (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
          have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
          have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
          have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
          have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
            htr6 j h1 (by dsimp [cut] at *; omega)
          have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
            unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
          rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
          · -- Trimmed all the way to `cut`: `2663: ADDI x10, x0, 0`!
            obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
            have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
            exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
              hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
              sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
              hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
              fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
              fun _ => primalBlockCE_of_trim_to_cut hinv1.hdet hb1_2 hs_lo hstop (hcl0_1 rfl).1 htrim_stop (htrim_ce hrep0),
              fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
          · -- `cut < trimStop ≤ stop`: run `lbl_sd_final_p (2611..2616)` with `hcert`!
            obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3260) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc6_fin dec_3260
              (pc_jal_bwd (idx := 3260) (off := 2091792) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
            have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
            obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_3261 (by decide) (by decide) (by decide)
            obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3262) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_3262
              (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
            obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3263) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_3263
              (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
            obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3264) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3264
              (pc_jal_bwd (idx := 3264) (off := 2095884) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
            have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
            -- Build `SlideDualProfileCap` on `[base, trimStop)` and extract ChernoffProfile from `hcert`!
            let s' := trimStop - base
            have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
            have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
            have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
            have hprof_sd := slideDualProfile106_of_cleanFP R1 hinv1.hdet base s' b1 pbCap hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
              (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
                (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
              (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
              (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
                (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
                (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
              (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
              (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
            obtain ⟨hch_prov, hch_73⟩ :=
              hcert s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
                (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
                hprof_sd
            have hprof_fin : ChernoffProfileProvider (trimStop - base) nodeCapFinal (fun j => gsSqR R1 (base + j) / gsSqR R1 base) ∧
              (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) :=
              ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
                fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
            have hdisj_fin : StackDisjoint 0 base trimStop sp frs := fun sl hsl => by
              have hp := hdisj_p sl hsl
              have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
                rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
              exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
            have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by rw [hfrs_lt sl hsl]; exact hdisj_fin sl hsl
            have hsp0 : sp = 0 := hsp_rep0 hrep0
            obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
                hlat2, hinv2, _hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
              run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
                (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
                ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
                ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
                ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
                (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
                (show SDThresh dlay (sp + 1) (trimStop - base) 999 s11 by
                  refine Or.inl ⟨rfl, Or.inr ⟨by omega, b1, by dsimp [cut] at *; omega, ?_⟩⟩
                  have hhb1 := hhdr6.hb1; rw [hsp0] at hhb1
                  exact (rdW_of_mem_eq hm11_6 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhb1))
                (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
                (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
                (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
            -- 2616: J lbl_sd_after_final (2664)
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3265) (target := lbl_sd_after_final) (by omega) hpc12 dec_3265
              (pc_jal_fwd (idx := 3265) (off := 192) (target := 3313) (by decide) (by omega))
            have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
              ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
            have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
              hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
            have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
              have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
                hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                  (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                    (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
              exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                     (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                     (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
            have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 := fun sl hsl => by
              rw [hsp0] at hsl; exact absurd hsl (Nat.not_lt_zero _)
            have hce_fin : PrimalBlockCE R1 R2 base stop := by
              cases passed
              · obtain ⟨rfl, hcl0, _⟩ := hcl2 rfl
                exact primalBlockCE_of_clean hinv1.hdet (primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop (hcl0 rfl) htrim_stop)
              · exact primalBlockCE_of_postMin hinv1.hdet (primalPostMin_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop ((hpass2 rfl).2 rfl) htrim_stop)
            have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
              have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
                r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).thenDo r12
              have h13 : GuardedRunsLe regions s12 s13 1 1 := GuardedRunsLe.of_exact r13
              have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
              dsimp only [s'] at hstep_le
              exact (h1.thenDo h13).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
            exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
              FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
              hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
              fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
              fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
              fun _ => hce_fin,
              fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
        · -- DUAL (`mode = 1`): 2571 taken -> 2617..2618 -> `run_sd_trim_d` -> `lbl_sd_trim_clean` or `lbl_sd_final_d`!
          obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_3220
            (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 3220) (off := 184) (target := 3266) (by decide) (by omega)⟩)
          obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3266) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3266
            (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3267) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3267
            (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
          have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
          have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
          have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
          have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
            have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
            (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
          obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, _, hout6⟩ :=
            run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
              (hA.hD_err R1 MU1 D1 hlat1 hinv1) (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
              (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
              (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
                (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
          have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
          have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
          have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
          have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
            have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
              hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
            exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
          have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
            have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
            have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
                (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
          have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
          have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
          have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
          have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
            unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
          rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
          · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
            have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
            exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
              hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
              sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
              hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
              fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl, fun h => by omega,
              fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
          · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3306) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc6_fin dec_3306
              (pc_jal_bwd (idx := 3306) (off := 2091608) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
            have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
            obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3307) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_3307 (by decide) (by decide) (by decide)
            obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3308) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_3308
              (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
            obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3309) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_3309
              (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
            obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3310) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3310
              (pc_jal_bwd (idx := 3310) (off := 2095700) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
            have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
            let s' := stop - trimBase
            have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
            have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
            have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
            have hprof_sd := slideDualProfile106_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
              (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega)).trans
                (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
              (by simpa only [show trimBase + (s' - b1) = cut by dsimp [s', cut]; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
              (by
                have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
                  (a' := trimBase + (s' - min pbCap s')) (stop := cut + 1)
                  (by dsimp [s']; omega) (by dsimp [s', cut]; omega) (by dsimp [cut]; omega) (hcl1_1 rfl).2.1
                simpa only [show trimBase + (s' - b1) + 1 = cut + 1 by dsimp [s', cut]; omega] using hdb)
              (fun u hu2 hus => by
                have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
                simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
                  show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
              (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
            obtain ⟨hch_prov, hch_73⟩ :=
              hcert s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
                (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
                hprof_sd
            have hprof_fin : ChernoffProfileProvider (stop - trimBase) nodeCapFinal (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) ∧
              (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) :=
              ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
                fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
            have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
              rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
              have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
                rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
              exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
            have hsp0 : sp = 0 := hsp_rep0 hrep0
            obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
                hlat2, hinv2, _hdt2, hsod2, hbD2, _, _, hB12, hD12, hMU12⟩ :=
              run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inr rfl) (by dsimp [cut] at *; omega) (by omega) hstop (by omega)
                (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
                ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
                ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
                ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
                (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
                (show SDThresh dlay (sp + 1) (stop - trimBase) 999 s11 by
                  refine Or.inl ⟨rfl, Or.inr ⟨by omega, b1, by dsimp [cut] at *; omega, ?_⟩⟩
                  have hhb1 := hhdr6.hb1; rw [hsp0] at hhb1
                  exact (rdW_of_mem_eq hm11_6 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhb1))
                (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
                (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
                (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3311) (target := lbl_sd_after_final) (by omega) hpc12 dec_3311
              (pc_jal_fwd (idx := 3311) (off := 8) (target := 3313) (by decide) (by omega))
            have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
              ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
            have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
              hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
            have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
              have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
                hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                  (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                    (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
              exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                     (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                     (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
            have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 := fun sl hsl => by
              rw [hsp0] at hsl; exact absurd hsl (Nat.not_lt_zero _)
            have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
              have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
                r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).thenDo r12
              have h13 : GuardedRunsLe regions s12 s13 1 1 := GuardedRunsLe.of_exact r13
              have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
              dsimp only [s'] at hstep_le
              exact (h1.thenDo h13).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
            exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
              FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
              hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
              fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
              fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
              fun h => by omega,
              fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
      obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hce2, hBa, hDa, hMUa⟩ := htail
      -- 2664..2667: since `rep = 0`, BOTH `passed = false` AND `passed = true` reach `lbl_sd_pop (2668)`!
      have hto_pop : ∃ spop : State, GuardedRunsLe regions sa spop 28 28 ∧
          spop.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop) ∧ spop.mem = sa.mem ∧ FPRegs dlay.toFPLayout spop := by
        cases passed
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
            (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
          exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1, FPRegs.of_sregs (fun r _ => hrt1 r) hregsa⟩
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
            (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
          obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpct1 dec_3314
            (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
            (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
          obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_3315
            (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                    show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 3316) (target := lbl_sd_pop) (by omega) hpct3 dec_3316
            (Or.inr ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep0, getReg_x0], rfl⟩)
          exact ⟨t4, ((((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).mono (by omega) (by omega),
            hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)),
            FPRegs.of_sregs (fun r hr => (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2⟩
      obtain ⟨spop, r_to_pop, hpc_pop, hm_pop, hregs_pop⟩ := hto_pop
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop hregs_pop (sdStatic_of_mem_eq hsta hm_pop)
          (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hmem_s_f : MemExcept s sf (SlideRunMod dlay sp) :=
        (hmem1.trans hmema).trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h))
      have hdt_s_f : DirtyTrack dlay 954 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) (dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2) (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_all : (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 28 + 30 ≤ 30 + (0 + 1) * cyOne := by
        dsimp [cyOne]; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo r_to_pop).thenDo r_pop).mono hcy_all hcy_all,
        hpcf, hregsf, hstf, hstkf, hmem_s_f, hlat2, hinv2, hdt_s_f,
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun h => absurd h hrep1,
        fun _ hm0 => primalBlockCE_of_pre_le hinv1.hdet (hbD1 base (by omega) (Or.inl le_rfl)) (hbD1 stop hstop (Or.inr (Or.inl le_rfl))) (hce2 hm0),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
  | succ rem1' ih =>
    intro R MU D s hpow1 hrep0_z hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    have hrep1 : rep = 1 := by rcases hrep with h | h; exact absurd (hrep0_z h) (by omega); exact h
    -- Run `run_sd_inner_lp` -> `Trim` -> `Final`: if `passed = false`, pop; if `passed = true`, loop back with strict `bD[tgt]` drop!
    obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
      run_sd_inner_lp dlay p B0 hA hsp hmode hb1_2 hqSplit_lo hqSplit_lt hs_lo hs_hi hmaxS_le hmaxS_104 hstop hp3_prof hfrs_lt hfrs_sp hdisj_p hchild
        fuel3 R MU D s (hA.hfuel3 R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
        hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 3219) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_3219
      (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
      hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
    -- Execute Trim + Final reaching `lbl_sd_after_final (2664)` with CleanFP (if `passed = false`) or strict `bD[tgt]` drop (if `passed = true`)!
    have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
        GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
        sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
        sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
        FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
        MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
        DirtyTrack dlay 954 1000 sp frs R1 R2 s1 sa ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
        (passed = false → (mode = 0 → PrimalCleanFP 9529 10000 R2 base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 R2 base stop)) ∧
        (passed = true → (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (954 : Int) * bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
        (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
      rcases hmode with rfl | rfl
      · -- PRIMAL (`mode = 0`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := 3221) (by omega) hpc2 dec_3220
          (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3221) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_3221
          (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3222) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3222
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
          htr6 j h1 (by dsimp [cut] at *; omega)
        have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
        · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
          have hcl_full := primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop (hcl0_1 rfl).1 htrim_stop
          have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
          exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
            sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
            hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
            fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
            fun _ => ⟨fun _ => hcl_full, fun h => by omega⟩, fun h => Bool.noConfusion h,
            fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3260) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_3260
            (pc_jal_bwd (idx := 3260) (off := 2091792) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_3261 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3262) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_3262
            (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3263) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_3263
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3264) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3264
            (pc_jal_bwd (idx := 3264) (off := 2095884) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := trimStop - base
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
          have hprof_sd := slideDualProfile106_of_cleanFP R1 hinv1.hdet base s' b1 pbCap hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
            (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
              (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
              (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
            (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
            (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨hch_prov, hch_73⟩ :=
            hcert s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
              hprof_sd
          have hprof_fin : ChernoffProfileProvider (trimStop - base) nodeCapFinal (fun j => gsSqR R1 (base + j) / gsSqR R1 base) ∧
            (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) :=
            ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
              fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          have hsp1 : 1 ≤ sp := hrep1_sp hrep1
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (show SDThresh dlay (sp + 1) (trimStop - base) 953 s11 from Or.inr ⟨rfl, Or.inl (by omega)⟩)
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3265) (target := lbl_sd_after_final) (by omega) hpc12 dec_3265
            (pc_jal_fwd (idx := 3265) (off := 192) (target := 3313) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
            fun hp0 => by obtain ⟨rfl, h0, _⟩ := hcl2 hp0; exact ⟨fun _ => primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop (h0 rfl) htrim_stop, fun h => by omega⟩,
            fun hp1 => (hpass2 hp1).1,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
      · -- DUAL (`mode = 1`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_3220
          (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 3220) (off := 184) (target := 3266) (by decide) (by omega)⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3266) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3266
          (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3267) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3267
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_base : ∀ j, base ≤ j → j < trimBase → (9989 / 10000 : ℝ) * gsSqR R1 j ≤ gsSqR R1 (stop - 1) := fun j h1 h2 =>
          htr6 j (by dsimp [cut] at *; omega) h2
        have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
        · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
          have hcl_full := dualCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop (hcl1_1 rfl).1 htrim_base
          have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
          exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
            sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
            hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
            fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
            fun _ => ⟨fun h => by omega, fun _ => hcl_full⟩, fun h => Bool.noConfusion h,
            fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3306) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_3306
            (pc_jal_bwd (idx := 3306) (off := 2091608) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3307) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_3307 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3308) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_3308
            (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3309) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_3309
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3310) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3310
            (pc_jal_bwd (idx := 3310) (off := 2095700) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := stop - trimBase
          have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hprof_sd := slideDualProfile106_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [show trimBase + (s' - b1) = cut by dsimp [s', cut]; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
            (by
              have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
                (a' := trimBase + (s' - min pbCap s')) (stop := cut + 1)
                (by dsimp [s']; omega) (by dsimp [s', cut]; omega) (by dsimp [cut]; omega) (hcl1_1 rfl).2.1
              simpa only [show trimBase + (s' - b1) + 1 = cut + 1 by dsimp [s', cut]; omega] using hdb)
            (fun u hu2 hus => by
              have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
              simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
                show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
            (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨hch_prov, hch_73⟩ :=
            hcert s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
              hprof_sd
          have hprof_fin : ChernoffProfileProvider (stop - trimBase) nodeCapFinal (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) ∧
            (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) :=
            ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
              fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          have hsp1 : 1 ≤ sp := hrep1_sp hrep1
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inr rfl) (by dsimp [cut] at *; omega) (by omega) hstop (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (show SDThresh dlay (sp + 1) (stop - trimBase) 953 s11 from Or.inr ⟨rfl, Or.inl (by omega)⟩)
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3311) (target := lbl_sd_after_final) (by omega) hpc12 dec_3311
            (pc_jal_fwd (idx := 3311) (off := 8) (target := 3313) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
            fun hp0 => by obtain ⟨rfl, _, h1⟩ := hcl2 hp0; exact ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim_R (by decide) hinv1.hdet htb_ge (by dsimp [cut] at *; omega) hstop (h1 rfl) htrim_base⟩,
            fun hp1 => (hpass2 hp1).1,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
    obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hdrop2, hBa, hDa, hMUa⟩ := htail
    have hmem_s_a : MemExcept s sa (SlideRunMod dlay sp) := hmem1.trans hmema
    have hdt_s_a : DirtyTrack dlay 954 1000 sp frs R R2 s sa := dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2
    have hsod_s_a : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
      spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
    have hbD_s_a : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc =>
      (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
    cases passed
    · -- Clean (`passed = false`): 2664 taken -> `run_sd_pop`!
      obtain ⟨spop, r_pop_br, hpc_pop, hm_pop, hr_pop_br⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
        (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop (FPRegs.of_sregs (fun r _ => hr_pop_br r) hregsa)
          (sdStatic_of_mem_eq hsta hm_pop) (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hdt_s_f : DirtyTrack dlay 954 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_fin : (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 1 + 30 ≤ 30 + (rem1' + 1 + 1) * cyOne := by
        have h1 : 1 * cyOne ≤ (rem1' + 1 + 1) * cyOne := Nat.mul_le_mul_right _ (by omega)
        dsimp [cyOne] at h1 ⊢; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact r_pop_br)).thenDo r_pop).mono hcy_fin hcy_fin,
        hpcf, hregsf, hstf, hstkf, hmem_s_a.trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h)),
        hlat2, hinv2, hdt_s_f, hsod_s_a, hbD_s_a, fun _ => hcl2 rfl,
        fun h => absurd h (by omega),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
    · -- Progress (`passed = true`, `rep = 1`): 2664 not taken -> 2665..2667 taken -> jump to `2477` -> apply `ih`!
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
        (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpct1 dec_3314
        (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_3315
        (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 3316) (target := lbl_sd_frame_start) (by omega) hpct3 dec_3316
        (Or.inl ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep1, getReg_x0]; decide,
          pc_branch_bwd (idx := 3316) (off := 7428) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hmt4_a : t4.mem = sa.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
      have hregs_t4 : FPRegs dlay.toFPLayout t4 := FPRegs.of_sregs (fun r hr =>
        (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2
      have hdrop_tgt : (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (954 : Int) * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) := by
        have h1 := hdrop2 rfl
        have h2 := hbD1 (if mode = 0 then base + 1 else stop - 1) (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))
        linarith
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
        ih R2 MU2 D2 t4 (fun _ => pow954_step (hpow1 hrep1) hdrop_tgt) (fun h => by omega) hlat2 hinv2 hpct4 hregs_t4
          (sdStatic_of_mem_eq hsta hmt4_a) (hasSDStack_of_mem_eq hstka hmt4_a) (hhdra.of_mem_eq hmt4_a)
          (fun r c hr hc => by rw [getS_of_mem_eq hmt4_a]; exact hBa r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hmt4_a]; exact hDa j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hmt4_a]; exact hMUa i j hi hij)
      have hrun_one : GuardedRunsLe regions s t4 cyOne cyOne := by
        have h1 := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact rt1)).thenDo rt2).thenDo
          (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)
        exact h1.mono (by dsimp [cyOne]; omega) (by dsimp [cyOne]; omega)
      have hcy_rec : cyOne + (30 + (rem1' + 1) * cyOne) ≤ 30 + (rem1' + 1 + 1) * cyOne := by ring_nf; omega
      have hdt_s_t4 : DirtyTrack dlay 954 1000 sp frs R R2 s t4 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hmt4_a _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hmt4_a _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      exact ⟨sf, Rf, MUf, Df, (hrun_one.thenDo rf).mono hcy_rec hcy_rec, hpcf, hregsf, hstf, hstkf,
        (hmem_s_a.trans (MemExcept.of_mem_eq hmt4_a _)).trans hmemf, hlatf, hinvf,
        dirtyTrack_compose_frame hdisj_p hdt_s_t4 hdtf hbDf,
        fun m hm ho => spanOrDropB_compose_le hm (hsod_s_a m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD_s_a m hm hc), hclf,
        fun h => absurd h (by omega),
        hBf, hDf, hMUf⟩

/-- Verified Frame Push + Outer Loop (`lbl_sd_cut_ok = 2462..2673`). -/
private theorem run_sd_push_and_frame {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {sp ret mode base stop b1 pbCap maxS rep qSplit cySmall cyLarge nodeCapP3 nodeCapFinal : Nat}
    {frs : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (htrim_ce : rep = 0 → checkTrimCE b1 (stop - base) = true)
    (hb1_2 : 2 ≤ b1) (hb1_106 : b1 ≤ 114) (hqSplit_lo : 2 ≤ qSplit) (hqSplit_lt : qSplit < b1) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcert : ∀ (s : Nat) (gsRatio : Nat → ℝ), b1 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfile106 s b1 pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCapFinal gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp qSplit cySmall cyLarge)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 b1)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySDFrame k maxS b1 qSplit maxSwaps BuP BuD fuel1 fuel3 cySmall cyLarge nodeCapP3 nodeCapFinal rep - 25)
        (cySDFrame k maxS b1 qSplit maxSwaps BuP BuD fuel1 fuel3 cySmall cyLarge nodeCapP3 nodeCapFinal rep - 25) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  let cut := if mode = 0 then base + b1 else stop - b1
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 62 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 62 by decide)
  have hf_w : ∀ off, off < 7 → (dlay.frameAddr sp + 8 * off) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 8 * off) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 8 * off) 8 true = true := fun off hoff => by
    have h := dlay.dbHdr_ok.word (show 32 + 10 * sp + off < 62 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + off) = dlay.frameAddr sp + 8 * off := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  -- 2462..2476: push frame at `sp`, set `sd_sp := sp + 1`
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 3110) (by omega) hpc dec_3110
    (pc_jal_bwd (idx := 3110) (off := 2092340) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3111) (addr := dlay.db + 192) (by omega) hpc1 dec_3111
    (by rw [hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_2, rdW_of_mem_eq hm1, hstk.hsp_w]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 3112) (rd := .x7) (off := 1) (by omega) hpc2 dec_3112 hx6_2v (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 3113) (addr := dlay.db + 192) (by omega) hpc3 dec_3113
    (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 3114) (rd := .x7) (rd_nat := 80) (by omega) hpc4 dec_3114 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_mul_nat_ex (idx := 3115) (by omega) hpc5 dec_3115 ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans hx6_2v))) hx7_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3116) (by omega) hpc6 dec_3116
    ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))) hx6_6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 3117) (rd := .x6) (off := 256) (by omega) hpc7 dec_3117 hx6_7 (by decide) (by decide) (by decide)
  have hx6_8v : s8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by
    rw [hx6_8]; congr 1; unfold FPSlideDualLayout.frameAddr; ring
  have hkeep_reg : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s8.getReg r = s.getReg r := fun r h3 h5 h6 h7 =>
    (hr8 r h6).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h3 h5 h6)))))))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hkeep_reg r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
  have hm8_4 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  -- 2470..2476: store 7 header words at `fp[0..48]`
  obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 3118) (addr := dlay.frameAddr sp + 0) (by omega) hpc8 dec_3118
    (by rw [hx6_8v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 0 (by decide)).1 (hf_w 0 (by decide)).2.1 (hf_w 0 (by decide)).2.2
  obtain ⟨s10, r10, hpc10, hsd10_eq, hsd10_ne, hr10⟩ := step_sd_ex (idx := 3119) (addr := dlay.frameAddr sp + 8) (by omega) hpc9 dec_3119
    (by rw [hr9 .x6, hx6_8v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 1 (by decide)).1 (hf_w 1 (by decide)).2.1 (hf_w 1 (by decide)).2.2
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 3120) (addr := dlay.frameAddr sp + 16) (by omega) hpc10 dec_3120
    (by rw [hr10 .x6, hr9 .x6, hx6_8v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 2 (by decide)).1 (hf_w 2 (by decide)).2.1 (hf_w 2 (by decide)).2.2
  obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 3121) (addr := dlay.frameAddr sp + 24) (by omega) hpc11 dec_3121
    (by rw [hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 3 (by decide)).1 (hf_w 3 (by decide)).2.1 (hf_w 3 (by decide)).2.2
  obtain ⟨s13, r13, hpc13, hsd13_eq, hsd13_ne, hr13⟩ := step_sd_ex (idx := 3122) (addr := dlay.frameAddr sp + 32) (by omega) hpc12 dec_3122
    (by rw [hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 4 (by decide)).1 (hf_w 4 (by decide)).2.1 (hf_w 4 (by decide)).2.2
  obtain ⟨s14, r14, hpc14, hsd14_eq, hsd14_ne, hr14⟩ := step_sd_ex (idx := 3123) (addr := dlay.frameAddr sp + 40) (by omega) hpc13 dec_3123
    (by rw [hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 5 (by decide)).1 (hf_w 5 (by decide)).2.1 (hf_w 5 (by decide)).2.2
  obtain ⟨s15, r15, hpc15, hsd15_eq, hsd15_ne, hr15⟩ := step_sd_ex (idx := 3124) (addr := dlay.frameAddr sp + 48) (by omega) hpc14 dec_3124
    (by rw [hr14 .x6, hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 6 (by decide)).1 (hf_w 6 (by decide)).2.1 (hf_w 6 (by decide)).2.2
  have hmem_s_15_tight : MemExcept s s15 (fun a => a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a ha hne => by
    have hnot : ∀ off, off ≤ 48 → a ≠ dlay.frameAddr sp + off := fun off ho heq => hne (Or.inr (by rw [heq]; unfold InRange; omega))
    rw [hsd15_ne a ha (hnot 48 (by omega)), hsd14_ne a ha (hnot 40 (by omega)), hsd13_ne a ha (hnot 32 (by omega)),
        hsd12_ne a ha (hnot 24 (by omega)), hsd11_ne a ha (hnot 16 (by omega)), hsd10_ne a ha (hnot 8 (by omega)),
        hsd9_ne a ha (hnot 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_ne a ha (fun h => hne (Or.inl h)),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have hmem_s_15 : MemExcept s s15 (SlideRunMod dlay sp) :=
    hmem_s_15_tight.mono fun a h => by
      rcases h with rfl | hrg
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange at hrg ⊢; omega⟩)
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun r _ =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans (hr9 r))))))) hregs8
  have hhdr15 : FrameHdr dlay sp ret mode base stop b1 cut rep s15 := by
    have hne : ∀ o1 o2 : Nat, o1 ≠ o2 → dlay.frameAddr sp + o1 ≠ dlay.frameAddr sp + o2 := fun _ _ h => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 16 (by decide)),
          hsd10_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 8 (by decide)),
          hsd9_eq, hkeep_reg .x1 (by decide) (by decide) (by decide) (by decide), hra]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 16 (by decide)),
          hsd10_eq, hr9 .x10, hkeep_reg .x10 (by decide) (by decide) (by decide) (by decide), hx10]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 24 (by decide)),
          hsd11_eq, hr10 .x11, hr9 .x11, hkeep_reg .x11 (by decide) (by decide) (by decide) (by decide), hx11]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 32 (by decide)),
          hsd12_eq, hr11 .x12, hr10 .x12, hr9 .x12, hkeep_reg .x12 (by decide) (by decide) (by decide) (by decide), hx12]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 40 (by decide)),
          hsd13_eq, hr12 .x30, hr11 .x30, hr10 .x30, hr9 .x30, hkeep_reg .x30 (by decide) (by decide) (by decide) (by decide), hx30]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 40 48 (by decide)),
          hsd14_eq, hr13 .x31, hr12 .x31, hr11 .x31, hr10 .x31, hr9 .x31, hkeep_reg .x31 (by decide) (by decide) (by decide) (by decide), hx31]
    · rw [hsd15_eq, hr14 .x13, hr13 .x13, hr12 .x13, hr11 .x13, hr10 .x13, hr9 .x13, hkeep_reg .x13 (by decide) (by decide) (by decide) (by decide), hx13]
  have hk63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 3 → SDBoundaries := fun sl =>
    if sl.val = sp then ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩
    else frs sl
  have hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl := fun sl hsl => by simp [frs', show sl.val ≠ sp by omega]
  have hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩ := by simp [frs']
  have hstk15 : HasSDStack dlay (sp + 1) frs' s15 := by
    have hsp15 : rdW s15 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) := by
      have hne : ∀ off, off ≤ 48 → dlay.db + 192 ≠ dlay.frameAddr sp + off := fun _ _ => by unfold FPSlideDualLayout.frameAddr; omega
      rw [hsd15_ne _ (by omega) (hne 48 (by omega)), hsd14_ne _ (by omega) (hne 40 (by omega)),
          hsd13_ne _ (by omega) (hne 32 (by omega)), hsd12_ne _ (by omega) (hne 24 (by omega)),
          hsd11_ne _ (by omega) (hne 16 (by omega)), hsd10_ne _ (by omega) (hne 8 (by omega)),
          hsd9_ne _ (by omega) (hne 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_eq, hx7_3]
    refine ⟨by omega, hsp15, ?_, ?_, ?_⟩
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hbase
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hstop
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hcut
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  have hst15 : SDStatic dlay s15 := sdStatic_of_loopMod hst (hmem_s_15.mono fun _ => slideRunMod_to_sdLoopMod dlay)
  have hlt_db : ∀ a < dlay.db, ¬ (a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a hlt h => by
    unfold InRange FPSlideDualLayout.frameAddr at h; rcases h with h | h <;> omega
  let rem1 := if rep = 0 then 0 else fuel1
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_outer_lp dlay p B0 hA hsp hmode hrep hsp_rep0 hrep1_sp htrim_ce hb1_2 hb1_106 hqSplit_lo hqSplit_lt hpb_lo hpb_hi hs_lo hs_hi hmaxS_le hmaxS_104 hstop hret
      hcert hp3_prof hfrs_lt hfrs_sp hdisj_p hchild rem1 R MU D s15
      (fun hr1 => by simp only [rem1, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hA.hfuel1 R MU D hlat hinv _ (by split_ifs <;> omega))
      (fun hr0 => by simp [rem1, hr0]) hlat hinv hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB r c hr hc))
      (fun j hj => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD j hj))
      (fun i j hi hij => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU i j hi hij))
  have hrun_push : GuardedRunsLe regions s s15 35 35 := by
    have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hb := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)
    exact (ha.thenDo hb).mono (by omega) (by omega)
  have hcy_all : 35 + (30 + (rem1 + 1) * (40 + (fuel3 + 1) * cySDPass k maxS b1 qSplit maxSwaps BuP BuD cySmall cyLarge nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)) ≤
      cySDFrame k maxS b1 qSplit maxSwaps BuP BuD fuel1 fuel3 cySmall cyLarge nodeCapP3 nodeCapFinal rep - 25 := by
    unfold cySDFrame; dsimp [rem1]; rcases hrep with rfl | rfl <;> simp <;> omega
  have hdt_s_f : DirtyTrack dlay 954 1000 sp frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun sl _ => hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)) hdtf
  exact ⟨sf, Rf, MUf, Df, (hrun_push.thenDo rf).mono hcy_all hcy_all, hpcf, hregsf, hstf, hstkf,
    hmem_s_15.trans hmemf, hlatf, hinvf, hdt_s_f,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

-- =====================================================================
-- 5. Level-0, Level-1, Level-2 & Unified 3-Level `run_fp_slide_run` (`3100..3322`)
-- =====================================================================

private theorem step_nop_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstr s (.ADDI .x0 .x0 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstr]; rw [pc_setPC, pc_setReg, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  · dsimp only [execInstr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstr]; rw [getReg_setPC]; cases r <;> rfl

/-- Helper for 3-level dispatch header `3100..3109` (calling `lbl_sd_b1 = 3532..3539`) when `22 ≤ stop - base ≤ 132`! -/
private theorem run_sd_dispatch_ge22 {regions : MemoryRegions} {k inL outL mode base stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hs22 : 22 ≤ stop - base) (hs128 : stop - base ≤ 132) (hstop : stop ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s) :
    let b1 := if stop - base ≤ 42 then 21 else if stop - base ≤ 84 then 42 else 84
    ∃ s' : State, GuardedRunsLe regions s s' 18 18 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x30 = BitVec.ofNat 64 b1 ∧
      s'.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro b1
  have hk63 : stop - base < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr2 .x28 (by decide)).trans hx28_1
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := 3103) (by omega) hpc2 dec_3102
    (Or.inr ⟨by rw [hx28_2, hx29_2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
  obtain ⟨s4, r4, hpc4, hm4, hx3_4, hr4⟩ := step_jal_ex (regions := regions) (idx := 3103) (target := lbl_sd_b1) (by omega) hpc3 dec_3103
    (pc_jal_fwd (idx := 3103) (off := 1716) (target := 3532) (by decide) (by omega)) (by decide)
  have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2)
  obtain ⟨t1, rt1, hpct1, hmt1, hx30_t1, hrt1⟩ := step_li_nat_ex (regions := regions) (idx := 3532) (rd := .x30) (rd_nat := 21) (by omega) hpc4 dec_3532 (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx29_t2, hrt2⟩ := step_li_nat_ex (regions := regions) (idx := 3533) (rd := .x29) (rd_nat := 43) (by omega) hpct1 dec_3533 (by decide) (by decide) (by decide)
  have hx28_t2 : t2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans hx28_4)
  have hb1_body : ∃ tfin : State, GuardedRunsLe regions t2 tfin 5 5 ∧
      tfin.pc = BitVec.ofNat 64 (4096 + 4 * 3539) ∧ tfin.mem = t2.mem ∧
      tfin.getReg .x30 = BitVec.ofNat 64 b1 ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → tfin.getReg r = t2.getReg r) := by
    by_cases h42 : stop - base ≤ 42
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3534) (target := 3539) (by omega) hpct2 dec_3534
        (Or.inl ⟨by rw [hx28_t2, hx29_t2]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
          pc_branch_fwd (idx := 3534) (off := 20) (target := 3539) (by decide) (by omega)⟩)
      exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega), hpcu1, hmu1,
        by rw [hru1 .x30, hrt2 .x30 (by decide), hx30_t1, show b1 = 21 by simp [b1, h42]], fun r _ _ => hru1 r⟩
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3534) (target := 3535) (by omega) hpct2 dec_3534
        (Or.inr ⟨by rw [hx28_t2, hx29_t2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx30_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3535) (rd := .x30) (rd_nat := 42) (by omega) hpcu1 dec_3535 (by decide) (by decide) (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx29_u3, hru3⟩ := step_li_nat_ex (regions := regions) (idx := 3536) (rd := .x29) (rd_nat := 85) (by omega) hpcu2 dec_3536 (by decide) (by decide) (by decide)
      have hx28_u3 : u3.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hru3 .x28 (by decide)).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28).trans hx28_t2))
      by_cases h84 : stop - base ≤ 84
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3537) (target := 3539) (by omega) hpcu3 dec_3537
          (Or.inl ⟨by rw [hx28_u3, hx29_u3]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
            pc_branch_fwd (idx := 3537) (off := 8) (target := 3539) (by decide) (by omega)⟩)
        exact ⟨u4, ((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).mono (by omega) (by omega),
          hpcu4, hmu4.trans (hmu3.trans (hmu2.trans hmu1)),
          by rw [hru4 .x30, hru3 .x30 (by decide), hx30_u2, show b1 = 42 by simp [b1, h42, h84]],
          fun r h29 h30 => (hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r)))⟩
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3537) (target := 3538) (by omega) hpcu3 dec_3537
          (Or.inr ⟨by rw [hx28_u3, hx29_u3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
        obtain ⟨u5, ru5, hpcu5, hmu5, hx30_u5, hru5⟩ := step_li_nat_ex (regions := regions) (idx := 3538) (rd := .x30) (rd_nat := 84) (by omega) hpcu4 dec_3538 (by decide) (by decide) (by decide)
        exact ⟨u5, (((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).mono (by omega) (by omega),
          hpcu5, hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))),
          by rw [hx30_u5, show b1 = 84 by simp [b1, h42, h84]],
          fun r h29 h30 => (hru5 r h30).trans ((hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r))))⟩
  obtain ⟨tfin, r_body, hpctfin, hmtfin, hx30_tfin, hrtfin⟩ := hb1_body
  obtain ⟨tret, rtret, hpctret, hmtret, hrtret⟩ := step_jalr_reg_ex (regions := regions) (idx := 3539) (rs1 := .x3) (target := 3104) (by omega) hpctfin dec_3539
    ((hrtfin .x3 (by decide) (by decide)).trans ((hrt2 .x3 (by decide)).trans ((hrt1 .x3 (by decide)).trans hx3_4))) (by decide)
  obtain ⟨n1, rn1, hpcn1, hmn1, hrn1⟩ := step_nop_ex (regions := regions) (idx := 3104) (by omega) hpctret dec_3104
  obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_nop_ex (regions := regions) (idx := 3105) (by omega) hpcn1 dec_3105
  obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ := step_nop_ex (regions := regions) (idx := 3106) (by omega) hpcn2 dec_3106
  have hkn3 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → n3.getReg r = s.getReg r := fun r h3 h28 h29 h30 =>
    (hrn3 r).trans ((hrn2 r).trans ((hrn1 r).trans ((hrtret r).trans ((hrtfin r h29 h30).trans
      ((hrt2 r h29).trans ((hrt1 r h30).trans ((hr4 r h3).trans ((hr3 r).trans ((hr2 r h29).trans (hr1 r h28))))))))))
  have hx30_n3 : n3.getReg .x30 = BitVec.ofNat 64 b1 :=
    (hrn3 .x30).trans ((hrn2 .x30).trans ((hrn1 .x30).trans ((hrtret .x30).trans hx30_tfin)))
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3107) (by omega) hpcn3 dec_3107
    ((hkn3 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11) hx30_n3 (by decide)
  have hcut_step : ∃ s9 : State, GuardedRunsLe regions s7 s9 2 2 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s9.mem = s7.mem ∧
      s9.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x31 → s9.getReg r = s7.getReg r) := by
    rcases hmode with rfl | rfl
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := lbl_sd_cut_ok) (by omega) hpc7 dec_3108
        (Or.inl ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0],
          pc_branch_fwd (idx := 3108) (off := 8) (target := 3110) (by decide) (by omega)⟩)
      exact ⟨t8, (GuardedRunsLe.of_exact rt8).mono (by omega) (by omega), hpct8, hmt8, (hrt8 .x31).trans hx31_7, fun r _ => hrt8 r⟩
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := 3109) (by omega) hpc7 dec_3108
        (Or.inr ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0]; decide, rfl⟩)
      obtain ⟨t9, rt9, hpct9, hmt9, hx31_9, hrt9⟩ := step_sub_nat_ex (regions := regions) (idx := 3109) (by omega) hpct8 dec_3109
        ((hrt8 .x12).trans ((hr7 .x12 (by decide)).trans ((hkn3 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)))
        ((hrt8 .x30).trans ((hr7 .x30 (by decide)).trans hx30_n3)) (by dsimp [b1]; split_ifs <;> omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      exact ⟨t9, ((GuardedRunsLe.of_exact rt8).thenDo (GuardedRunsLe.of_exact rt9)).mono (by omega) (by omega),
        hpct9, hmt9.trans hmt8, hx31_9, fun r hr => (hrt9 r hr).trans (hrt8 r)⟩
  obtain ⟨s9, r_cut, hpc9, hm9_7, hx31_9, hr9⟩ := hcut_step
  have hk9 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s9.getReg r = s.getReg r := fun r h3 h28 h29 h30 h31 =>
    (hr9 r h31).trans ((hr7 r h31).trans (hkn3 r h3 h28 h29 h30))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk9 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2) hregs
  have hrun := ((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact rt1)).thenDo (GuardedRunsLe.of_exact rt2)).thenDo
    r_body).thenDo (GuardedRunsLe.of_exact rtret)).thenDo (GuardedRunsLe.of_exact rn1)).thenDo
    (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r_cut
  exact ⟨s9, hrun.mono (by omega) (by omega), hpc9,
    hm9_7.trans (hm7.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmtret.trans (hmtfin.trans (hmt2.trans (hmt1.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))),
    hregs9, (hr9 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_n3), hx31_9, hk9⟩

/-- **Level-0 `run_fp_slide_run_lvl0`** (`2 ≤ stop - base ≤ 21`, `sp ≤ 3`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp kap : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hrep_kap : (rep = 0 → kap = 999) ∧ (rep = 1 → kap = 953))
    (hq2 : 2 ≤ stop - base) (hq21 : stop - base ≤ 21) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp (stop - base) kap s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 rep
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay (kap + 1) 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cy
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := lbl_fp_direct_run) (by omega) hpc2 dec_3102
    (Or.inl ⟨by rw [hr2 .x28 (by decide), hx28_1, hx29_2]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mpr (by omega),
      pc_branch_bwd (idx := 3102) (off := 8124) (target := 3085) (by decide) (by decide) (by omega) (by omega)⟩)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hk3 : ∀ r, r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h28 h29 => (hr3 r).trans ((hr2 r h29).trans (hr1 r h28))
  have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk3 r hne.1 hne.2) hregs
  obtain ⟨sf, _passed, Rf, MUf, Df, rf, hpcf, _hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, _hclp, _hpassp, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_fp_direct_run dlay p B0 hA R MU D hmode hrep hrep_kap hq2 (by omega) hstop hret le_rfl hdisj hlat hinv hpc3
      ((hk3 .x1 (by decide) (by decide)).trans hra) ((hk3 .x10 (by decide) (by decide)).trans hx10)
      ((hk3 .x11 (by decide) (by decide)).trans hx11) ((hk3 .x12 (by decide) (by decide)).trans hx12)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) hregs3
      (sdStatic_of_mem_eq hst hm3_s) (hasSDStack_of_mem_eq hstk hm3_s)
      (hkap.of_rdW_eq (rdW_of_mem_eq hm3_s _))
      (fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij)
  have hrun := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf
  have hcy_le : 1 + 1 + 1 + cyDirectRun k (stop - base) maxSwaps BuP BuD fuel1
      (if stop - base ≤ 21 then nodeCapLLL21 else nodeCapLLL22) rep ≤ cy := by
    simp only [cy, hq21, ↓reduceIte, cySlideLvl0]
    have h1 := cyDirectRun_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (fuel1 := fuel1) (nc := nodeCapLLL21) (rep := rep) hq21
    omega
  exact ⟨sf, Rf, MUf, Df, hrun.mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm3_s _).trans hmemf).mono fun _ => directRunMod_to_slideRunMod dlay,
    hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm3_s _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Level-1 `run_fp_slide_run_lvl1`** (`22 ≤ stop - base ≤ 42`, `sp < 3`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (hs22 : 22 ≤ stop - base) (hs42 : stop - base ≤ 42) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21)
        (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay hmode hs22 (by omega) hstop hpc hx10 hx11 hx12 hregs
  have hchild0 : ChildRunner dlay p B0 21 sp 20
      (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
      (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hq2 hq21 hst_c hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hb1_0 hBc hDc hMUc
    have hkap_c : SDThresh dlay (sp + 1) (cstop - ca) 953 s_c := by
      by_cases hsp0 : sp = 0
      · subst hsp0; exact Or.inr ⟨rfl, Or.inr ⟨rfl, 21, hq21, by decide, hb1_0 rfl⟩⟩
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc hm (Or.inr rfl) ⟨fun h => by omega, fun _ => rfl⟩ hq2 hq21 hst_c hret_c hdisj_c hlat_c hinv_c
        hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
    have hite : (if cstop - ca ≤ 20 then cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1
        else cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) =
        cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1 := ite_self _
    exact ⟨sf, Rf, MUf, Df, by simpa only [hite] using rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
  have hcert21 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 21 < s → s ≤ 42 → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfile106 s 21 41 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap21 gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr =>
    let ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider21_132.provide s g h1 h2 hp hpr
    ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩, fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
  have htrim_ce1 : rep = 0 → checkTrimCE 21 (stop - base) = true := fun _ => by
    have h := List.all_eq_true.mp trim_ce_ok.1 (stop - base - 22) (List.mem_range.mpr (by omega))
    simpa [show 22 + (stop - base - 22) = stop - base by omega] using h
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (b1 := 21) (pbCap := 41) (maxS := 42) (qSplit := 20)
      (nodeCapP3 := nodeCapP3_L1) (nodeCapFinal := nodeCap21) hsp hmode hrep hsp_rep0 hrep1_sp htrim_ce1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) hs42 (by decide) (by decide) hstop hret hcert21
      (fun q g hq2p hqle hpos hg0 hge hdu => p3_dualHKZ_prof_L1 hq2p (by omega) hpos hg0 hge hdu)
      hdisj hchild0 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hs42] using hx30_1) (by simpa [hs42] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k 42 21 20 maxSwaps BuP BuD fuel1 fuel3
      (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
      (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) nodeCapP3_L1 nodeCap21 rep - 25) ≤
      cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 := by
    unfold cySlideLvl1 cySDFrame
    rcases hrep with rfl | rfl
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      have h1 : 1 * (40 + (fuel3 + 1) * cySDPass k 42 21 20 maxSwaps BuP BuD
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) nodeCapP3_L1 +
          cySDTail k 42 maxSwaps BuP BuD nodeCap21) ≤
          (fuel1 + 1) * (40 + (fuel3 + 1) * cySDPass k 42 21 20 maxSwaps BuP BuD
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1) nodeCapP3_L1 +
          cySDTail k 42 maxSwaps BuP BuD nodeCap21) := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Level-2 `run_fp_slide_run_lvl2`** (`43 ≤ stop - base ≤ 84`, `sp < 2`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (hs43 : 43 ≤ stop - base) (hs84 : stop - base ≤ 84) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21)
        (cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay hmode (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1
  let cyL := cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
  have hchild1 : ChildRunner dlay p B0 42 sp 21 cyS cyL := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hq2c hq42c hst_c hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hb1_0 hBc hDc hMUc
    by_cases hc21 : cstop - ca ≤ 21
    · have hkap_c : SDThresh dlay (sp + 1) (cstop - ca) 953 s_c := by
        by_cases hsp0 : sp = 0
        · subst hsp0; exact Or.inr ⟨rfl, Or.inr ⟨rfl, 42, by omega, by decide, hb1_0 rfl⟩⟩
        · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc hm (Or.inr rfl) ⟨fun h => by omega, fun _ => rfl⟩ hq2c hc21 hst_c hret_c hdisj_c hlat_c hinv_c
          hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl1 dlay p B0 hA Rc MUc Dc (by omega) hm (Or.inr rfl) (fun h => by omega) (fun _ => by omega) (by omega) hq42c hst_c hret_c hdisj_c hlat_c hinv_c
          hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
  have hcert42 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 42 < s → s ≤ 84 → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfile106 s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap42_132 gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr => by
    by_cases hs76 : s ≤ 76
    · have hpr75 : SlideDualProfile106 s 42 75 6059441 809523 (fun j => Real.log (g j)) :=
        ⟨hpr.hβ, hpr.hβ106, by decide, by decide, hpr.hs_lo, hpr.hs_hi, hpr.hd0, hpr.hlll, hpr.htrim,
          hpr.hp0, fun m hm1 hm2 => hpr.hpb m hm1 (by omega), hpr.hdual⟩
      obtain ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider42_lo_132.provide s g h1 hs76 hp hpr75
      exact ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩,
        fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
    · obtain ⟨hprov, h122⟩ := chernoffProvider128_of_profile106 (Or.inl rfl) (by decide) h1 (by omega) (by omega) hp hpr
        (fun g' hg' hpr' => fpCertProvider42_hi_132 s g' (by omega) h2 hg' hpr')
      exact ⟨hprov, fun j hj => by unfold gsLoBound; rw [if_neg hs76]; exact h122 j hj⟩
  have hnot42 : ¬ stop - base ≤ 42 := by omega
  have htrim_ce2 : rep = 0 → checkTrimCE 42 (stop - base) = true := fun _ => by
    have h := List.all_eq_true.mp trim_ce_ok.2.1 (stop - base - 43) (List.mem_range.mpr (by omega))
    simpa [show 43 + (stop - base - 43) = stop - base by omega] using h
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (b1 := 42) (pbCap := 83) (maxS := 84) (qSplit := 21)
      (nodeCapP3 := nodeCapP3_L2) (nodeCapFinal := nodeCap42_132) (by omega) hmode hrep hsp_rep0 hrep1_sp htrim_ce2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) hs84 (by decide) (by decide) hstop hret hcert42
      (fun q g hq2p hqle hpos hg0 hge hdu => p3_dualHKZ_prof_L2 hq2p (by omega) hpos hg0 hge hdu)
      hdisj hchild1 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hnot42, hs84] using hx30_1) (by simpa [hnot42, hs84] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k 84 42 21 maxSwaps BuP BuD fuel1 fuel3 cyS cyL nodeCapP3_L2 nodeCap42_132 rep - 25) ≤
      cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 := by
    unfold cySlideLvl2 cySDFrame; dsimp only [cyS, cyL]
    rcases hrep with rfl | rfl
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      have h1 : 1 * (40 + (fuel3 + 1) * cySDPass k 84 42 21 maxSwaps BuP BuD
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
            (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) nodeCapP3_L2 +
          cySDTail k 84 maxSwaps BuP BuD nodeCap42_132) ≤
          (fuel1 + 1) * (40 + (fuel3 + 1) * cySDPass k 84 42 21 maxSwaps BuP BuD
            (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
            (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21) nodeCapP3_L2 +
          cySDTail k 84 maxSwaps BuP BuD nodeCap42_132) := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Unified 3-Level `run_fp_slide_run` (`3100..3322`)** at top level (`sp = 0`, `rep = 0`, `2 ≤ stop - base ≤ 132`)!
- `stop - base ≤ 21`: `cySlideLvl0 k 21 ... 0`
- `22 ≤ stop - base ≤ 42`: `cySlideLvl1`
- `43 ≤ stop - base ≤ 84`: `cySlideLvl2`
- `85 ≤ stop - base ≤ 132`: `cySlideLvl3` (executing Level-3 `Final` with `nodeCap84_132` AT MOST ONCE!). -/
theorem run_fp_slide_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hq128 : stop - base ≤ 132) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy :=
      if stop - base ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 0
      else if stop - base ≤ 42 then cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
      else if stop - base ≤ 84 then cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
      else cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cy
  have hdisj0 : StackDisjoint 0 base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  by_cases h21 : stop - base ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0 dlay p B0 hA R MU D (Or.inl rfl) (Or.inl rfl) ⟨fun _ => rfl, fun h => by omega⟩
        hq2 h21 hstop hret hdisj0 hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk
        (show SDThresh dlay 0 (stop - base) 999 s from Or.inl ⟨rfl, Or.inl rfl⟩) hB hD hMU
    exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21] using rf, hpcf, hregsf, hstf, hstkf,
      hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩
  · by_cases h42 : stop - base ≤ 42
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl1 dlay p B0 hA R MU D (by decide) (Or.inl rfl) (Or.inl rfl) (fun _ => rfl) (fun h => by omega)
          (by omega) h42 hstop hret hdisj0 hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
      exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21, h42] using rf, hpcf, hregsf, hstf, hstkf,
        hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩
    · by_cases h84 : stop - base ≤ 84
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl2 dlay p B0 hA R MU D (by decide) (Or.inl rfl) (Or.inl rfl) (fun _ => rfl) (fun h => by omega)
            (by omega) h84 hstop hret hdisj0 hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
        exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21, h42, h84] using rf, hpcf, hregsf, hstf, hstkf,
          hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩
      · -- Level-3 (`85 ≤ stop - base ≤ 132`, `sp = 0`, `rep = 0`, `b1 = 84`, `pbCap = 131`, `qSplit = 42`, `fpCertProvider84_132`)!
        obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
          run_sd_dispatch_ge22 dlay (Or.inl rfl) (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
        let cyS := cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
        let cyL := cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
        have hchild2 : ChildRunner dlay p B0 84 0 42 cyS cyL := by
          intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hq2c hq84c hst_c hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hb1_0 hBc hDc hMUc
          by_cases hc21 : cstop - ca ≤ 21
          · have hkap_c : SDThresh dlay 1 (cstop - ca) 953 s_c := Or.inr ⟨rfl, Or.inr ⟨rfl, 84, by omega, by decide, hb1_0 rfl⟩⟩
            obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc hm (Or.inr rfl) ⟨fun h => by omega, fun _ => rfl⟩ hq2c hc21 hst_c hret_c hdisj_c hlat_c hinv_c
                hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
            have hle := cySlideLvl0_le_lvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21
            have hc42 : cstop - ca ≤ 42 := by omega
            exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, ↓reduceIte, cyS] using (rf.mono hle hle), hpcf, hregsf, hstf, hstkf, hmemf,
              hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
          · by_cases hc42 : cstop - ca ≤ 42
            · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
                run_fp_slide_run_lvl1 dlay p B0 hA Rc MUc Dc (by decide) hm (Or.inr rfl) (fun h => by omega) (fun _ => by omega) (by omega) hc42 hst_c hret_c hdisj_c hlat_c hinv_c
                  hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
              exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
                hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
            · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
                run_fp_slide_run_lvl2 dlay p B0 hA Rc MUc Dc (by decide) hm (Or.inr rfl) (fun h => by omega) (fun _ => by omega) (by omega) hq84c hst_c hret_c hdisj_c hlat_c hinv_c
                  hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
              exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
                hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
        have hcert84 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 84 < s → s ≤ 132 → (∀ u < s, 0 < gsRatio u) →
            SlideDualProfile106 s 84 131 6059441 809523 (fun j => Real.log (gsRatio j)) →
            ChernoffProfileProvider s nodeCap84_132 gsRatio ∧
            (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr => by
          obtain ⟨hprov, h122⟩ := chernoffProvider128_of_profile106 (Or.inr rfl) (by decide) h1 (by omega) h2 hp hpr
            (fun g' hg' hpr' => fpCertProvider84_132.provide s g' h1 h2 hg' hpr')
          exact ⟨hprov, fun j hj => by unfold gsLoBound; rw [if_neg (by omega : ¬ s ≤ 76)]; exact h122 j hj⟩
        have htrim_ce3 : (0 : Nat) = 0 → checkTrimCE 84 (stop - base) = true := fun _ => by
          have h := List.all_eq_true.mp trim_ce_ok.2.2 (stop - base - 85) (List.mem_range.mpr (by omega))
          simpa [show 85 + (stop - base - 85) = stop - base by omega] using h
        obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
          run_sd_push_and_frame dlay p B0 hA R MU D (b1 := 84) (pbCap := 131) (maxS := 132) (qSplit := 42)
            (nodeCapP3 := nodeCapP3_L3) (nodeCapFinal := nodeCap84_132) (by decide) (Or.inl rfl) (Or.inl rfl)
            (fun _ => rfl) (fun h => by omega) htrim_ce3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hq128 (by decide) (by decide) hstop hret hcert84
            (fun q g hq2p hqle hpos hg0 hge hdu => p3_dualHKZ_prof_L3 hq2p (by omega) hpos hg0 hge hdu)
            hdisj0 hchild2 hlat hinv hpc1
            ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
            ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
            ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
            ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
            ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
            (by simpa [h42, h84] using hx30_1) (by simpa [h42, h84] using hx31_1)
            hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
            (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
            (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
            (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
        have hcy_eq : cy = cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL21 := by simp [cy, h21, h42, h84]
        have hcy_le : 18 + (cySDFrame k 132 84 42 maxSwaps BuP BuD fuel1 fuel3 cyS cyL nodeCapP3_L3 nodeCap84_132 0 - 25) ≤ cy := by
          rw [hcy_eq]; unfold cySlideLvl3 cySDFrame; dsimp only [cyS, cyL]; simp only [↓reduceIte]; omega
        exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
          (MemExcept.of_mem_eq hm1 _).trans hmemf,
          hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩

end HermiteSVP.Gen
