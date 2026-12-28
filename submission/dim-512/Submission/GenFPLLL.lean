import Submission.GenFPLLLSteps
import Submission.ProgressiveLLLMath

/-!
# Verified Fixed-Point Cholesky LLL Main Loop & Entrypoint (`GenFPLLL.lean`)

100% parameterized by `FP_N, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W,
FP_DELTA_NUM, FP_DELTA_DEN` and `FPParams` (reusable verbatim across `dim-512`, `dim-256`, ...).

Certifies:
1. `run_fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
2. `run_fl_swap` (`1254..1287` -> `983` `fl_lp`, including `fl_sw` row swap & `fl_sw1` `D[0]` refresh)
3. `run_fl_pass` (`1288..1318` -> `983` `fl_lp`, storing `MU[i][0..i-1]` & `D[i]`)
4. `run_fplll_run` (`967..1320`, complete LLL loop with exact swap-potential termination)
5. `run_fplll_main` (`0`, `1321..1405`, full ABI transpose -> LLL -> output -> `ECALL`)
-/

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP

set_option maxHeartbeats 4000000 in
private theorem tier_D_bound (b : Nat) :
    (((2 : Int) ^ (1 + muShift b) : Int) : ℚ) - 2 ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ b := by
  have hbase_all : ∀ t, 1 ≤ t → t ≤ 12 →
      (2 : ℚ) ^ (1 + 64 * t) - 2 ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ (39 * t + 3) := by
    intro t ht1 ht12
    have hA : (7 / 4 : ℚ) * (2 : ℚ) ^ 63 ≤ (311 / 100 : ℚ) ^ 39 := by norm_num
    have hAt := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (7 / 4 : ℚ) * (2 : ℚ) ^ 63) hA t
    have hAt' : ((7 / 4 : ℚ) * (2 : ℚ) ^ 63) ^ t ≤ (311 / 100 : ℚ) ^ (39 * t) := by
      rwa [← pow_mul] at hAt
    have hAt'' : (7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) ≤ (311 / 100 : ℚ) ^ (39 * t) := by
      have heq : ((7 / 4 : ℚ) * (2 : ℚ) ^ 63) ^ t = (7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) := by
        rw [mul_pow, ← pow_mul]
      rwa [heq] at hAt'
    have hle5 : (8 / 7 : ℚ) ^ t ≤ 5 := by
      have h12 : (8 / 7 : ℚ) ^ 12 ≤ 5 := by norm_num
      exact (pow_le_pow_right₀ (by norm_num) ht12).trans h12
    have hkey : 2 * (2 : ℚ) ^ t ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * (7 / 4 : ℚ) ^ t := by
      have hbase : (10 : ℚ) ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 := by norm_num
      have htwo : 2 * (8 / 7 : ℚ) ^ t ≤ 10 := by linarith
      have hrew : 2 * (2 : ℚ) ^ t = (2 * (8 / 7 : ℚ) ^ t) * (7 / 4 : ℚ) ^ t := by
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [hrew]
      have hp72 : (0 : ℚ) ≤ (7 / 4 : ℚ) ^ t := by positivity
      calc (2 * (8 / 7 : ℚ) ^ t) * (7 / 4 : ℚ) ^ t
          ≤ 10 * (7 / 4 : ℚ) ^ t := mul_le_mul_of_nonneg_right htwo hp72
        _ ≤ ((4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3) * (7 / 4 : ℚ) ^ t :=
            mul_le_mul_of_nonneg_right hbase hp72
    have hA3 : (0 : ℚ) ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 := by norm_num
    have hR1 : (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * ((7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t)) ≤
        (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * (311 / 100 : ℚ) ^ (39 * t) :=
      mul_le_mul_of_nonneg_left hAt'' hA3
    have hR2 : 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) ≤
        (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * ((7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t)) := by
      have h23 : (0 : ℚ) ≤ (2 : ℚ) ^ (63 * t) := by positivity
      have h := mul_le_mul_of_nonneg_right hkey h23
      calc 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) = (2 * (2 : ℚ) ^ t) * (2 : ℚ) ^ (63 * t) := by ring
        _ ≤ (((4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * (7 / 4 : ℚ) ^ t)) * (2 : ℚ) ^ (63 * t) := h
        _ = (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * ((7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t)) := by ring
    have hR3 : (2 : ℚ) ^ (1 + 64 * t) - 2 ≤ 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) := by
      have he : (2 : ℚ) ^ (1 + 64 * t) = 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) := by
        rw [show 1 + 64 * t = 1 + (t + 63 * t) by ring, pow_add, pow_add, pow_one]; ring
      rw [he]
      have hp : (0 : ℚ) ≤ (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) := by positivity
      nlinarith
    have hpowb : (311 / 100 : ℚ) ^ (39 * t + 3) = (311 / 100 : ℚ) ^ 3 * (311 / 100 : ℚ) ^ (39 * t) := by
      rw [show 39 * t + 3 = 3 + 39 * t by ring, pow_add]
    calc (2 : ℚ) ^ (1 + 64 * t) - 2
        ≤ 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ (63 * t) := hR3
      _ ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * ((7 / 4 : ℚ) ^ t * (2 : ℚ) ^ (63 * t)) := hR2
      _ ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ 3 * (311 / 100 : ℚ) ^ (39 * t) := hR1
      _ = (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ (39 * t + 3) := by rw [hpowb]; ring
  have ht12 : muTier b ≤ 12 := muTier_le12 b
  have ht_b : muTier b = 0 ∨ (1 ≤ muTier b ∧ 39 * muTier b + 3 ≤ b) := by
    unfold muTier
    split_ifs with h1 h2
    · left; rfl
    · right
      constructor
      · omega
      · have h13 : 13 ≤ (b - 3) / 39 := by omega
        have h39 : 13 * 39 ≤ b - 3 := (Nat.le_div_iff_mul_le (by decide : 0 < 39)).mp h13
        omega
    · by_cases ht0 : (b - 3) / 39 = 0
      · left; exact ht0
      · right
        constructor
        · omega
        · have hdiv : 39 * ((b - 3) / 39) ≤ b - 3 := by
            simpa [Nat.mul_comm] using Nat.div_mul_le_self (b - 3) 39
          omega
  have hpow : (2 : ℚ) ^ (1 + muShift b) - 2 ≤ (4 / 5 : ℚ) * (311 / 100 : ℚ) ^ b := by
    rw [show 1 + muShift b = 1 + 64 * muTier b by unfold muShift; ring]
    rcases ht_b with ht0 | ⟨ht1, hbge⟩
    · rw [ht0]
      have hz : (2 : ℚ) ^ (1 + 64 * 0) - 2 = 0 := by norm_num
      rw [hz]
      positivity
    · have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 311 / 100) hbge)
        (by norm_num : (0 : ℚ) ≤ 4 / 5)
      have hb := hbase_all (muTier b) ht1 ht12
      linarith
  have hcast : ((((2 : Int) ^ (1 + muShift b)) : Int) : ℚ) = (2 : ℚ) ^ (1 + muShift b) := by
    push_cast; norm_num
  rw [hcast]
  exact hpow

-- =====================================================================
-- 0. Appended constant-loading helpers (`1406..1417`)
-- =====================================================================

private theorem bv_shift11_481 :
    BitVec.ofNat 64 481 <<< (11 : BitVec 6).toNat = BitVec.ofNat 64 985088 := by
  decide

private theorem bv_shift11_488 :
    BitVec.ofNat 64 488 <<< (11 : BitVec 6).toNat = BitVec.ofNat 64 999424 := by
  decide

private theorem bv_shift11_487 :
    BitVec.ofNat 64 487 <<< (11 : BitVec 6).toNat = BitVec.ofNat 64 997376 := by
  decide

private theorem run_stage1_delta_num {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1)) :
    ∃ sf : State, GuardedRuns regions image s sf 5 5 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 985460 ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 2) ∧
      (∀ r, r ≠ .x1 → r ≠ .x5 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := 1) (target := 1406) (rd := .x1) (by omega) hpc dec_1 (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_li_nat_ex (regions := regions) (s := s1)
    (idx := 1406) (rd := .x5) (rd_nat := 481) (by omega) hpc1 dec_1406 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
    (idx := 1407) (instr := .SLLI .x5 .x5 (11 : BitVec 6)) (rd := .x5)
    (val := BitVec.ofNat 64 985088) (by omega) hpc2 dec_1407 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_2, bv_shift11_481]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1408) (rd := .x5) (rs1 := .x5) (a := 985088) (off := 372)
    (by omega) hpc3 dec_1408 hx5_3 (by decide) (by decide) (by decide)
  have hx1_s4 : s4.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 2) := by
    rw [hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s4)
    (idx := 1409) (target := 2) (by omega) hpc4 dec_1409 hx1_s4 (by decide)
  have hrun : GuardedRuns regions image s sf 5 5 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo rf)
  refine ⟨sf, hrun, hpcf, hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
    (hrf .x5).trans hx5_4, (hrf .x1).trans hx1_s4, ?_⟩
  intro r hr1' hr5'
  exact (hrf r).trans ((hr4 r hr5').trans ((hr3 r hr5').trans ((hr2 r hr5').trans (hr1 r hr1'))))

private theorem run_stage2_delta_num {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 4)) :
    ∃ sf : State, GuardedRuns regions image s sf 5 5 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 5) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 998650 ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 5) ∧
      (∀ r, r ≠ .x1 → r ≠ .x5 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := 4) (target := 1410) (rd := .x1) (by omega) hpc dec_4 (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_li_nat_ex (regions := regions) (s := s1)
    (idx := 1410) (rd := .x5) (rd_nat := 487) (by omega) hpc1 dec_1410 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
    (idx := 1411) (instr := .SLLI .x5 .x5 (11 : BitVec 6)) (rd := .x5)
    (val := BitVec.ofNat 64 997376) (by omega) hpc2 dec_1411 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_2, bv_shift11_487]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1412) (rd := .x5) (rs1 := .x5) (a := 997376) (off := 1274)
    (by omega) hpc3 dec_1412 hx5_3 (by decide) (by decide) (by decide)
  have hx1_s4 : s4.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 5) := by
    rw [hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s4)
    (idx := 1413) (target := 5) (by omega) hpc4 dec_1413 hx1_s4 (by decide)
  have hrun : GuardedRuns regions image s sf 5 5 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo rf)
  refine ⟨sf, hrun, hpcf, hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
    (hrf .x5).trans hx5_4, (hrf .x1).trans hx1_s4, ?_⟩
  intro r hr1' hr5'
  exact (hrf r).trans ((hr4 r hr5').trans ((hr3 r hr5').trans ((hr2 r hr5').trans (hr1 r hr1'))))

private theorem run_delta_den {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1213)) :
    ∃ sf : State, GuardedRuns regions image s sf 5 5 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1214) ∧ sf.mem = s.mem ∧
      sf.getReg .x11 = BitVec.ofNat 64 1000000 ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 1214) ∧
      (∀ r, r ≠ .x1 → r ≠ .x11 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := 1213) (target := 1414) (rd := .x1) (by omega) hpc dec_1213 (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_li_nat_ex (regions := regions) (s := s1)
    (idx := 1414) (rd := .x11) (rd_nat := 488) (by omega) hpc1 dec_1414 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
    (idx := 1415) (instr := .SLLI .x11 .x11 (11 : BitVec 6)) (rd := .x11)
    (val := BitVec.ofNat 64 999424) (by omega) hpc2 dec_1415 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx11_2, bv_shift11_488]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1416) (rd := .x11) (rs1 := .x11) (a := 999424) (off := 576)
    (by omega) hpc3 dec_1416 hx11_3 (by decide) (by decide) (by decide)
  have hx1_s4 : s4.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 1214) := by
    rw [hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s4)
    (idx := 1417) (target := 1214) (by omega) hpc4 dec_1417 hx1_s4 (by decide)
  have hrun : GuardedRuns regions image s sf 5 5 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo rf)
  refine ⟨sf, hrun, hpcf, hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
    (hrf .x11).trans hx11_4, (hrf .x1).trans hx1_s4, ?_⟩
  intro r hr1' hr11'
  exact (hrf r).trans ((hr4 r hr11').trans ((hr3 r hr11').trans ((hr2 r hr11').trans (hr1 r hr1'))))

-- =====================================================================
-- 1. Pure helpers & exact cycle bounds
-- =====================================================================

private theorem int_abs_lt_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by
  exact_mod_cast h

private theorem int_abs_le_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| ≤ (2 : ℚ) ^ n) :
    |x| ≤ (2 : Int) ^ n := by
  exact_mod_cast h

private theorem getS_of_rdW_eq' {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getS s' dst L = getS s src L := by
  unfold getS; rw [getU_eq_of_rdW_eq h]

/-- Dimension-only part of `fl_lovasz`. -/
def cyLovRest (k : Nat) : Nat :=
  124 +
  4 * (88 + 56 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) +
  (3 + 8 * FP_L_W) + (4 + 15 * FP_L_W) + 2 * (5 + 6 * FP_L_W) + (14 + 20 * FP_L_W)

/-- Exact cycle bound for `fl_lovasz` (`1162..1253`). -/
def cyLov (k : Nat) : Nat :=
  cyLovRest k + cyFPChol k

/-- Position-sharpened `fl_lovasz` bound at cursor `i`. -/
def cyLovAt (k i : Nat) : Nat :=
  cyLovRest k + cyFPCholAt k i 1

theorem cyLovAt_le {k i : Nat} (h : i < k) : cyLovAt k i ≤ cyLov k := by
  unfold cyLovAt cyLov
  exact Nat.add_le_add_left (cyFPCholAt_le (by omega)) _

/-- Exact cycle bound for `fl_swap` (`1254..1287`). -/
def cySwap (k : Nat) : Nat :=
  35 + 9 * (k * FP_L_B) + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS))

/-- Exact cycle bound for `fl_pass` (`1288..1318`). -/
def cyPass (k : Nat) : Nat :=
  25 + k * (25 + cyMuStoreShr1 FP_L_MU) + (3 + 8 * FP_L_W)

/-- Exact cycle bound for one full iteration of `fl_lp` (`983..983`). -/
def cyIter (k : Nat) : Nat :=
  12 + cyFPChol k + cyFPLdtmp k + cyFPSR k + cyFPSttmp k + cyLov k + max (cySwap k) (cyPass k)

/-- Position-sharpened iteration cost at cursor `i`. -/
def cyIterAt (k i : Nat) : Nat :=
  12 + cyFPCholAt k i 0 + cyFPLdtmp k + cyFPSRAt k i + cyFPSttmp k + cyLovAt k i +
    max (cySwap k) (cyPass k)

/-- Position-weighted remaining-cycle budget with per-position swap budgets `R`. -/
def loopBudget (k : Nat) (R : Nat → Nat) (i : Nat) : Nat :=
  (∑ j ∈ Finset.Ico i k, cyIterAt k j) +
  (∑ j ∈ Finset.Ico 1 k, (R j + R (j + 1)) * cyIterAt k j)

private lemma swap_budget_inv_step {a_num a_den n : Nat} {B1 B2 L : ℚ}
    (hden : 0 < a_den) (hn : 1 ≤ n)
    (hS : (a_num : ℚ) ^ n * B1 < (a_den : ℚ) ^ n * L)
    (hB1pos : 0 < B1) (hB2pos : 0 < B2)
    (hlow : (a_den : ℚ) * B2 < (a_num : ℚ) * B1) :
    (a_num : ℚ) ^ (n - 1) * B2 < (a_den : ℚ) ^ (n - 1) * L := by
  have hdenQ : (0 : ℚ) < (a_den : ℚ) := by exact_mod_cast hden
  have hB2posQ : (0 : ℚ) < B2 := by linarith
  have hnumpos : (0 : ℚ) < (a_num : ℚ) := by
    by_contra hle
    have hz : (a_num : ℚ) ≤ 0 := le_of_not_gt hle
    have hR : (a_num : ℚ) * B1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz hB1pos.le
    have hLq : 0 < (a_den : ℚ) * B2 := mul_pos hdenQ hB2posQ
    linarith
  have hn1 : n = (n - 1) + 1 := by omega
  have hstep := mul_lt_mul_of_pos_left hlow (pow_pos hnumpos (n - 1))
  have hrew : (a_num : ℚ) ^ (n - 1) * ((a_num : ℚ) * B1) =
      (a_num : ℚ) ^ n * B1 := by
    calc (a_num : ℚ) ^ (n - 1) * ((a_num : ℚ) * B1)
        = ((a_num : ℚ) ^ (n - 1) * (a_num : ℚ)) * B1 := by ring
      _ = (a_num : ℚ) ^ ((n - 1) + 1) * B1 := by rw [pow_succ]
      _ = (a_num : ℚ) ^ n * B1 := by rw [← hn1]
  rw [hrew] at hstep
  have hchain := hstep.trans hS
  have hre1 : (a_num : ℚ) ^ (n - 1) * ((a_den : ℚ) * B2) =
      (a_den : ℚ) * ((a_num : ℚ) ^ (n - 1) * B2) := by ring
  have hre2 : (a_den : ℚ) ^ n = (a_den : ℚ) * (a_den : ℚ) ^ (n - 1) := by
    calc (a_den : ℚ) ^ n = (a_den : ℚ) ^ ((n - 1) + 1) := by rw [← hn1]
      _ = ((a_den : ℚ) ^ (n - 1) * (a_den : ℚ)) := by rw [pow_succ]
      _ = (a_den : ℚ) * (a_den : ℚ) ^ (n - 1) := by ring
  rw [hre1, hre2, mul_assoc] at hchain
  exact lt_of_mul_lt_mul_left hchain hdenQ.le

lemma loopBudget_pass {k i : Nat} {R : Nat → Nat} (hi1 : 1 ≤ i) (hik : i < k) :
    loopBudget k R i = cyIterAt k i + loopBudget k R (i + 1) := by
  unfold loopBudget
  have hsplit : Finset.Ico i k = insert i (Finset.Ico (i + 1) k) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  omega

private lemma weighted_sum_update_i1 {k : Nat} {R : Nat → Nat} {c : Nat → Nat}
    (hik : 1 < k) (hSi : 1 ≤ R 1) :
    (∑ j ∈ Finset.Ico 1 k, (R j + R (j + 1)) * c j) =
      (∑ j ∈ Finset.Ico 1 k,
        (((fun j => if j = 1 then R 1 - 1 else R j) j) +
          ((fun j => if j = 1 then R 1 - 1 else R j) (j + 1))) * c j) + c 1 := by
  let R' : Nat → Nat := fun j => if j = 1 then R 1 - 1 else R j
  have hsplit : Finset.Ico 1 k = insert 1 (Finset.Ico 2 k) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnmem : (1 : Nat) ∉ Finset.Ico 2 k := by simp only [Finset.mem_Ico]; omega
  have htail : (∑ j ∈ Finset.Ico 2 k, (R' j + R' (j + 1)) * c j) =
      (∑ j ∈ Finset.Ico 2 k, (R j + R (j + 1)) * c j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have h1 : j ≠ 1 := by omega
    have h2 : j + 1 ≠ 1 := by omega
    have h0 : j ≠ 0 := by omega
    simp [R', h1, h2, h0]
  change (∑ j ∈ Finset.Ico 1 k, (R j + R (j + 1)) * c j) =
      (∑ j ∈ Finset.Ico 1 k, (R' j + R' (j + 1)) * c j) + c 1
  rw [hsplit]
  rw [Finset.sum_insert hnmem, Finset.sum_insert hnmem]
  rw [htail]
  simp [R']
  have hR : R 1 - 1 + 1 = R 1 := Nat.sub_add_cancel hSi
  nlinarith

private lemma weighted_sum_update_i2 {k i : Nat} {R : Nat → Nat} {c : Nat → Nat}
    (hi2 : 2 ≤ i) (hik : i < k) (hSi : 1 ≤ R i) :
    (∑ j ∈ Finset.Ico 1 k, (R j + R (j + 1)) * c j) =
      (∑ j ∈ Finset.Ico 1 k,
        (((fun j => if j = i then R i - 1 else R j) j) +
          ((fun j => if j = i then R i - 1 else R j) (j + 1))) * c j) +
        c (i - 1) + c i := by
  let R' : Nat → Nat := fun j => if j = i then R i - 1 else R j
  let F : (Nat → Nat) → Nat → Nat := fun S j => (S j + S (j + 1)) * c j
  have hsplit1 : Finset.Ico 1 k = Finset.Ico 1 (i - 1) ∪ Finset.Ico (i - 1) k := by
    ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.Ico 1 (i - 1)) (Finset.Ico (i - 1) k) :=
    Finset.Ico_disjoint_Ico_consecutive 1 (i - 1) k
  have hieq : i - 1 + 1 = i := by omega
  have hmidR : (∑ j ∈ Finset.Ico (i - 1) k, F R j) =
      F R (i - 1) + (F R i + ∑ j ∈ Finset.Ico (i + 1) k, F R j) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i - 1 < k)]
    congr 1
    rw [hieq, Finset.sum_eq_sum_Ico_succ_bot hik]
  have hmidR' : (∑ j ∈ Finset.Ico (i - 1) k, F R' j) =
      F R' (i - 1) + (F R' i + ∑ j ∈ Finset.Ico (i + 1) k, F R' j) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i - 1 < k)]
    congr 1
    rw [hieq, Finset.sum_eq_sum_Ico_succ_bot hik]
  have hpre : (∑ j ∈ Finset.Ico 1 (i - 1), F R' j) =
      (∑ j ∈ Finset.Ico 1 (i - 1), F R j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : j < i - 1 := (Finset.mem_Ico.mp hj).2
    have h1 : j ≠ i := by omega
    have h2 : j + 1 ≠ i := by omega
    simp [F, R', h1, h2]
  have htail : (∑ j ∈ Finset.Ico (i + 1) k, F R' j) =
      (∑ j ∈ Finset.Ico (i + 1) k, F R j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have h1 : j ≠ i := by omega
    have h2 : j + 1 ≠ i := by omega
    simp [F, R', h1, h2]
  have hRim1 : R' (i - 1) = R (i - 1) := by
    simp [R', show i - 1 ≠ i by omega]
  have hRi : R' i = R i - 1 := by simp [R']
  have hRip1 : R' (i + 1) = R (i + 1) := by
    simp [R', show i + 1 ≠ i by omega]
  have hsumR : (∑ j ∈ Finset.Ico 1 k, F R j) =
      (∑ j ∈ Finset.Ico 1 (i - 1), F R j) + (F R (i - 1) + (F R i +
        ∑ j ∈ Finset.Ico (i + 1) k, F R j)) := by
    rw [hsplit1, Finset.sum_union hdisj1, hmidR]
  have hsumR' : (∑ j ∈ Finset.Ico 1 k, F R' j) =
      (∑ j ∈ Finset.Ico 1 (i - 1), F R' j) + (F R' (i - 1) + (F R' i +
        ∑ j ∈ Finset.Ico (i + 1) k, F R' j)) := by
    rw [hsplit1, Finset.sum_union hdisj1, hmidR']
  change (∑ j ∈ Finset.Ico 1 k, F R j) =
      (∑ j ∈ Finset.Ico 1 k, F R' j) + c (i - 1) + c i
  rw [hsumR, hsumR', hpre, htail]
  simp only [F, hRim1, hRi, hRip1, hieq]
  have hRim1' : R (i - 1) + R i = (R (i - 1) + (R i - 1)) + 1 := by omega
  have hRi' : R i + R (i + 1) = ((R i - 1) + R (i + 1)) + 1 := by omega
  simp only [hRim1', hRi', Nat.add_mul, Nat.one_mul]
  omega

lemma loopBudget_swap {k i : Nat} {R : Nat → Nat} (hi1 : 1 ≤ i) (hik : i < k) (hSi : 1 ≤ R i) :
    loopBudget k R i = cyIterAt k i +
      loopBudget k (fun j => if j = i then R i - 1 else R j) (if i = 1 then 1 else i - 1) := by
  unfold loopBudget
  by_cases h1 : i = 1
  · subst h1
    simp only [ite_true]
    have hw := weighted_sum_update_i1 (R := R) (c := cyIterAt k) hik hSi
    rw [hw]
    dsimp only
    omega
  · have hi2 : 1 < i := by omega
    have hbase : (∑ j ∈ Finset.Ico (i - 1) k, cyIterAt k j) =
        cyIterAt k (i - 1) + ∑ j ∈ Finset.Ico i k, cyIterAt k j := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i - 1 < k)]
      congr 1
      rw [show i - 1 + 1 = i by omega]
    have hw := weighted_sum_update_i2 (R := R) (c := cyIterAt k) (by omega : 2 ≤ i) hik hSi
    simp only [ite_false, h1]
    rw [hbase, hw]
    dsimp only
    omega

/-- Exact cycle bound for `fplll_run` (`967..1320`) given `maxIters` loop steps. -/
def cyFPLLL (k maxIters : Nat) : Nat :=
  35 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)) + maxIters * cyIter k

/-- Position-weighted cycle bound for `fplll_run`. -/
def cyFPLLLRef (k : Nat) (R : Nat → Nat) : Nat :=
  35 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)) + loopBudget k R 1

/-- Per-position swap budget used for stage 1. -/
def swapBudget1 (j : Nat) : Nat := 14057 * j

/-- Per-position swap budget used for stage 2 (relative to the stored `bD`). -/
def swapBudget2 (k j : Nat) : Nat := (456 * (j * (k - j))) / 2 + 1

/-- Position-weighted cycle bound for two-stage progressive `fplll_main`. -/
def cyMainRef (k inL outL : Nat) : Nat :=
  108 + (5 + 6 * FP_L_W) +
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) +
  9 + cyFPLLLRef k swapBudget1 + cyFPLLLRef k (swapBudget2 k) +
  k * (20 + (7 + 9 * max FP_L_B outL))

/-- Exact cycle bound for two-stage progressive `fplll_main` (`0`, `1321..1412`). -/
def cyMain (k inL outL maxIters1 maxIters2 : Nat) : Nat :=
  108 + (5 + 6 * FP_L_W) +
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) +
  9 + cyFPLLL k maxIters1 + cyFPLLL k maxIters2 +
  k * (20 + (7 + 9 * max FP_L_B outL))

-- =====================================================================
-- 2. Memory frames & factored non-interference lemmas
-- =====================================================================

/-- Memory frame for `fl_lovasz` (`1162..1253`): preserves `B`, `D`, `MU`, `T_ONE`, `sb+0, 64, 96..120`. -/
def FPLovMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨ FPCholMod lay a ∨ MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120 ∨ off = 240) :
    ¬FPLovMod lay (lay.sb + off) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.muRowBase, FPLayout.muBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h | h
    · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rcases h with h|h|h|h|h|h|h|h|h
      · rcases h with h|h
        · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · rcases h with h|h|h|h|h|h
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpLovMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPLovMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.muRowBase, FPLayout.muBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPLovMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
  have hlo : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [FPLayout.bAddr]; omega
  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
    have heq : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
    have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
      simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
    omega
  have hbtmp_le : lay.btmpBase ≤ lay.muRowBase := by
    simp only [FPLayout.muRowBase, FPLayout.dBase, FPLayout.rBase]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬FPLovMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.muRowBase := by
    have h1 := Nat.mul_le_mul_right (8 * FP_L_W) hj
    rw [Nat.succ_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.muRowBase, FPLayout.dBase, FPLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.rBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.dBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.rBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo hslot_le hhi
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} (ha : a + 1 < k) (hb : b < a) (ht : t < muWidth b) :
    ¬FPLovMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hhi := lay.muAddr_hi ha hb
  have hw8 : 8 * t < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left ht (by decide)
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

/-- Loop-internal memory frame for `fl_lp` (same as `FPLLLMod` minus `lay.sb + 0`, so saved `ra` at `sb+0` is preserved!). -/
def FPLLPLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ FPCholMod lay a ∨ InRange a lay.bBase lay.sbEnd ∨
    InRange a lay.muLo lay.sb

private theorem fpllpLoopMod_to_fplllMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPLLPLoopMod lay a) :
    FPLLLMod lay a := Or.inr h

private theorem fpLovMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPLovMod lay a) :
    FPLLPLoopMod lay a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))

private theorem fpGramMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPGramMod lay a) :
    FPLLPLoopMod lay a :=
  Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))

private theorem not_fpllpLoopMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120 ∨ off = 240) :
    ¬FPLLPLoopMod lay (lay.sb + off) := by
  intro h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · exact not_fpLovMod_hdr lay (by
      rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (Or.inr (Or.inl h))
  · simp only [InRange, FPLayout.bBase, FPLayout.tb] at h
    rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Helper: `t1`, `mu2_d`, `R_i + mu2_d` bounds for Lovasz arithmetic (`1165..1253`). -/
private theorem lovasz_arith_bounds (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50001 / 100000) :
    let R_i := fpCholR B MU D i FP_P hi i
    let MU_im1 := fpCholMU B MU D i FP_P hi (i - 1)
    let t1 := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
    let mu2_d := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1)) := by
  intro R_i MU_im1 t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hP_posI : (0 : Int) < (2 : Int) ^ FP_P := by positivity
  have hfit := p.chol_red_fits hk hi inv hrows hmu_i
  have hMU_err := (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2
  have hRi_err := hfit.2.2.2.2.2.2 hi1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have h8i : (311 / 100 : ℚ) ^ i ≤ (311 / 100 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8im1 : (311 / 100 : ℚ) ^ (i - 1) ≤ (311 / 100 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps_i : (311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have heps_im1 : (311 / 100 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have hMU_abs : |(MU_im1 : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i (i - 1) hi (by omega))
      (gsMuQ B i (i - 1) hi (by omega))
    rw [sub_add_cancel] at htri
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith [hmu_i (i - 1) (by omega)]
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
    exact h1
  have hMU_sq : (MU_im1 : Int) * MU_im1 ≤ ((2 : Int) ^ FP_P) * ((2 : Int) ^ FP_P) := by
    have h2 : |MU_im1| ≤ (2 : Int) ^ FP_P := int_abs_le_pow2_of_rat' hMU_abs
    calc (MU_im1 : Int) * MU_im1 = |MU_im1| * |MU_im1| := (abs_mul_abs_self _).symm
      _ ≤ (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
  have ht1_nn : 0 ≤ t1 := Int.ediv_nonneg (mul_self_nonneg _) hP_posI.le
  have ht1_le : t1 ≤ (2 : Int) ^ FP_P := by
    have h := Int.ediv_le_ediv hP_posI hMU_sq
    rwa [Int.mul_ediv_cancel _ hP_posI.ne'] at h
  have h2P_lt_W : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    rw [p.hP_eq]
    exact pow_lt_pow_right₀ (by norm_num) (by have := p.hP_lt_W; omega)
  have ht1_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(t1 : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast ht1_nn)]
      have ht1Q : (t1 : ℚ) ≤ (2 : ℚ) ^ FP_P := by exact_mod_cast ht1_le
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hgs_le_S1 : ∀ a (ha : a < k), gsSqQ B a ha ≤ p.S1 ^ 2 := fun a ha => by
    have hsub : gsSqQ B a ha ≤ rowSqQ B a ha := by
      rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet ha]
      have : 0 ≤ ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
      linarith
    exact hsub.trans (hrows a ha)
  have hgs_im1_nn : 0 ≤ gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1.le
  have hgs_i_nn : 0 ≤ gsSqQ B i hi := (bStar_props B inv.hdet i hi).2.1.le
  have hD_pos : 0 < D (i - 1) := hfit.1 (i - 1) (by omega)
  have hD_le : (D (i - 1) : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : (D (i - 1) : ℚ) / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 := by
      have htri := (abs_le.mp hD_err).2
      have hgs := hgs_le_S1 (i - 1) (by omega)
      have hmul : (311 / 100 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_im1 hgs hgs_im1_nn (by norm_num)
      linarith
    rwa [div_le_iff₀ hP_pos] at h1
  have hmu2d_nn : 0 ≤ mu2_d := Int.ediv_nonneg (mul_nonneg ht1_nn hD_pos.le) hP_posI.le
  have hmu2d_le : (mu2_d : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : t1 * D (i - 1) ≤ (2 : Int) ^ FP_P * D (i - 1) := mul_le_mul_of_nonneg_right ht1_le hD_pos.le
    have h2 : mu2_d ≤ D (i - 1) := by
      have h := Int.ediv_le_ediv hP_posI h1
      rwa [Int.mul_ediv_cancel_left _ hP_posI.ne'] at h
    exact (show (mu2_d : ℚ) ≤ (D (i - 1) : ℚ) by exact_mod_cast h2).trans hD_le
  have hRi_abs : |(R_i : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi) (gsSqQ B i hi)
    rw [sub_add_cancel, abs_of_nonneg hgs_i_nn] at htri
    have h1 : |(R_i : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by
      have hgi := hgs_le_S1 i hi
      have hgim1 := hgs_le_S1 (i - 1) (by omega)
      have hRi_err' : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
          (1 / p.alpha) * (100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega))) := by
        simpa only [R_i, mul_assoc] using hRi_err
      have hmul : (311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_i hgim1 hgs_im1_nn (by norm_num)
      have hαpos : (0 : ℚ) < p.alpha := by linarith [inv.halpha_ge]
      have hαle : (1 : ℚ) / p.alpha ≤ 1 := (div_le_one hαpos).mpr inv.halpha_ge
      have hterm : (1 / p.alpha) * (100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega)))
          ≤ 1 * (100 * ((1 / 10000 : ℚ) * p.S1 ^ 2)) :=
        mul_le_mul hαle (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by positivity) (by norm_num)
      linarith [htri, hRi_err', hterm, hgi]
    rwa [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
  have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
  have h4_le : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    have hN1 : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
    have hmul : 4 * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) ≤ (4 * (FP_N : ℚ) + 2) * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have hre : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by linarith
    exact lt_of_le_of_lt hre p.hChol_R_fit
  have hmu2d_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(mu2_d : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast hmu2d_nn)]; linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hsum_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |((R_i + mu2_d : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      push_cast
      have htri := abs_add_le (R_i : ℚ) (mu2_d : ℚ)
      have hnn_q : (0 : ℚ) ≤ (mu2_d : ℚ) := by exact_mod_cast hmu2d_nn
      rw [abs_of_nonneg hnn_q] at htri
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  exact ⟨ht1_fit, hmu2d_fit, hsum_fit⟩

-- =====================================================================
-- 3. Verified `fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
-- =====================================================================

private abbrev FPLovPostCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovPostCholMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat} (hoff : off = 64 ∨ off = 240) :
    ¬FPLovPostCholMod lay (lay.sb + off) := by
  intro h
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases hoff with rfl | rfl <;> rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.rAddr j + 8 * t) := by
  intro h
  have hlo : lay.rBase ≤ lay.rAddr j + 8 * t := by simp only [FPLayout.rAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.muRowAddr j + 8 * t) := by
  intro h
  have hlo : lay.muRowBase ≤ lay.muRowAddr j + 8 * t := by simp only [FPLayout.muRowAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

/-- Full verified `fl_lovasz` (`1162..1253`): runs reduced Cholesky (`mode = 1`), evaluates the
fixed-point Lovasz inequality, and branches to `1254` (swap) or `1288` (`fl_pass`). -/
theorem run_fl_lovasz {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50001 / 100000)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → lay.muLoadVal s a b = MU a b)
    (h240 : rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num)
    (hden_eq : p.delta_den = FP_DELTA_DEN) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyLovAt k i) (cyLovAt k i) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLovMod lay) ∧
      getS sf (lay.rAddr i) FP_L_W = fpCholR B MU D i FP_P hi i ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 1254) ∧
          gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
            ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) ∧
          gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi ∧
          |((fpCholR B MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
            100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi ∧
          (∀ t (ht : t < i),
            |((fpCholMU B MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)| ≤
              (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot15_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot18_ok : BufOk regions (lay.slot 18) (2 * FP_L_W) true := lay.slot_ok (idx := 18) (w := 2) (by decide)
  have hslot16_sh_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
    (hslot16_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
  have hfit := p.chol_red_fits hkN hi inv hrows hmu_i
  have harith := lovasz_arith_bounds p hkN hi1 hi inv hrows hmu_i
  let R_i : Int := fpCholR B MU D i FP_P hi i
  let MU_im1 : Int := fpCholMU B MU D i FP_P hi (i - 1)
  let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
  let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
  -- 1162..1164: mode := 1; JAL fp_chol_row
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1162) (rd := .x5) (rd_nat := 1)
    (by omega) hpc dec_1162 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1163) (addr := lay.sb + 88) (by omega) hpc1 dec_1163
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 1164) (target := 850) (rd := .x1) (by omega) hpc2 dec_1164
    (pc_jal_bwd (idx := 1164) (off := 2095896) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r hne.2).trans ((hr2 r).trans (hr1 r hne.1))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 88) :=
    ((MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)).trans (MemExcept.of_mem_eq hm3 _)
  have hfitM := chol_red_RMU_fitM p hkN hi inv hrows hmu_i
  have hD36_m := chol_D_fitM p hkN hi inv hrows
  have hD23_m := chol_D_fitDiv p hkN hi inv hrows
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hR4, hMUr4⟩ :=
    run_fp_chol_row lay B MU D hi (Or.inr rfl) (by omega)
      (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
      hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1 hfit.2.2.2.2.1
      hD36_m hD23_m hfitM.1
      (fun j' hj' l hl => by
        have hlt : j' < i ∨ j' = i := by omega
        rcases hlt with hji | heq
        · rw [if_pos hji]
          exact p.inv_MU_fitM hkN hi inv j' l hji hl
        · subst heq
          rw [if_neg (by omega)]
          exact hfitM.2 l hl)
      hpc3 hx1_3 hregs3
      (by rw [hmem3 (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [rdW_of_mem_eq hm3 _, hwr2, hx5_1])
      (fun r c hr hc => by rw [hmem3.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hD_mem a ha)
      (fun a b ha hb => by
        rw [lay.muLoadVal_eq_of_getS (hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
          have hhi := lay.muAddr_hi (by omega) hb
          have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
          omega))]
        exact hMU_mem a b ha hb)
  have h64_4 : rdW s4 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem4 (lay.sb + 64) (by omega) (fun h => not_fpLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl h))),
        hmem3 (lay.sb + 64) (by omega) (by omega), h64]
  have hD_im1_4 : getS s4 (lay.dAddr (i - 1)) FP_L_W = D (i - 1) := by
    rw [hmem4.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => not_fpLovMod_dAddr lay (by omega) hw (Or.inr (Or.inl h))),
        hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        hD_mem (i - 1) (by omega)]
  -- 1165..1174: bi_mul_s(slot 16, muRowAddr (i - 1), muRowAddr (i - 1), FP_L_W)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1165) (addr := lay.sb + 64) (by omega) hpc4 dec_1165
    (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_addi_neg1_ex (idx := 1166) (rd := .x5)
    (by omega) hpcm1 dec_1166 (hx5_m1.trans h64_4) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_mul_nat_ex (idx := 1167) (rd := .x5)
    (by omega) hpcm2 dec_1167 hx5_m2 ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_add_nat_ex (idx := 1168) (rd := .x11)
    (by omega) hpcm3 dec_1168 ((hrm3 .x25 (by decide)).trans ((hrm2 .x25 (by decide)).trans ((hrm1 .x25 (by decide)).trans hregs4.hx25))) hx5_m3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_addi_nat_ex (idx := 1169) (rd := .x12) (off := 0)
    (by omega) hpcm4 dec_1169 hx11_m4 (by decide) (by decide) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx10_m6, hrm6⟩ := step_li_nat_ex (idx := 1170) (rd := .x10) (rd_nat := 16)
    (by omega) hpcm5 dec_1170 (by decide) (by decide) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx10_m7, hrm7⟩ := step_mul_nat_ex (idx := 1171) (rd := .x10)
    (by omega) hpcm6 dec_1171 hx10_m6
    ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)))))) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_add_nat_ex (idx := 1172) (rd := .x10)
    (by omega) hpcm7 dec_1172
    ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs4.hx22))))))) hx10_m7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx13_m9, hrm9⟩ := step_addi_nat_ex (idx := 1173) (rd := .x13) (off := 0)
    (by omega) hpcm8 dec_1173
    ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hregs4.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx1_m10, hrm10⟩ := step_jal_ex (regions := regions) (s := m9)
    (idx := 1174) (target := 269) (rd := .x1) (by omega) hpcm9 dec_1174
    (pc_jal_bwd (idx := 1174) (off := 2093532) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm_m10_4 : m10.mem = s4.mem :=
    hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))
  have hregs_m10 : FPRegs lay m10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm10 r hne.2.2.2.2.2).trans ((hrm9 r hne.2.2.2.2.1).trans ((hrm8 r hne.2.1).trans
        ((hrm7 r hne.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.2.2.1).trans
          ((hrm4 r hne.2.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1)))))))))) hregs4
  have hmur_im1_ok := (lay.muRowAddr_ok (by omega : i - 1 < k)).toRead
  have hmur_ge : lay.muRowBase ≤ lay.muRowAddr (i - 1) := by simp only [FPLayout.muRowAddr]; omega
  obtain ⟨m11, rm11, hpcm11, hreg_m11, hmem_m11, hmul_m11⟩ := run_bi_mul_s (regions := regions) (s := m10)
    (dst := lay.slot 16) (pa := lay.muRowAddr (i - 1)) (pb := lay.muRowAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1175)
    hslot16_ok hmur_im1_ok hmur_im1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hmur_ge ⊢; omega))
    hpcm10 hx1_m10
    ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8))
    ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4))))))
    (((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans hx12_m5))))) |>.trans (by simp [FPLayout.muRowAddr]))
    ((hrm10 .x13 (by decide)).trans (by simpa using hx13_m9))
    hregs_m10.hx18 hregs_m10.hx21 hregs_m10.hx22
  have hregs_m11 : FPRegs lay m11 := FPRegs.of_calleeSaved hreg_m11 hregs_m10
  have hmem_m11_4 : MemExcept s4 m11 (FPLovPostCholMod lay) :=
    (MemExcept.of_mem_eq hm_m10_4 _).trans (hmem_m11.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hsq_m11 : getS m11 (lay.slot 16) (2 * FP_L_W) = MU_im1 * MU_im1 := by
    rw [hmul_m11, getS_of_mem_eq hm_m10_4 _ _, hMUr4 (i - 1) (by omega)]
  -- 1175..1184: bi_copy(slot 14, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 14 = t1
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_li_nat_ex (idx := 1175) (rd := .x10) (rd_nat := 14)
    (by omega) hpcm11 dec_1175 (by decide) (by decide) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_mul_nat_ex (idx := 1176) (rd := .x10)
    (by omega) hpcc1 dec_1176 hx10_c1 ((hrc1 .x18 (by decide)).trans hregs_m11.hx18) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_add_nat_ex (idx := 1177) (rd := .x10)
    (by omega) hpcc2 dec_1177 ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22)) hx10_c2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx6_c4, hrc4⟩ := step_li_nat_ex (idx := 1178) (rd := .x6) (rd_nat := 16)
    (by omega) hpcc3 dec_1178 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx6_c5, hrc5⟩ := step_mul_nat_ex (idx := 1179) (rd := .x6)
    (by omega) hpcc4 dec_1179 hx6_c4
    ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hregs_m11.hx18)))) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx6_c6, hrc6⟩ := step_add_nat_ex (idx := 1180) (rd := .x6)
    (by omega) hpcc5 dec_1180
    ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22))))) hx6_c5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx7_c7, hrc7⟩ := step_li_nat_ex (idx := 1181) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpcc6 dec_1181 (by decide) (by decide) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_add_nat_ex (idx := 1182) (rd := .x11)
    (by omega) hpcc7 dec_1182 ((hrc7 .x6 (by decide)).trans hx6_c6) hx7_c7 (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_addi_nat_ex (idx := 1183) (rd := .x12) (off := 0)
    (by omega) hpcc8 dec_1183
    ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hregs_m11.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9)
    (idx := 1184) (target := 99) (rd := .x1) (by omega) hpcc9 dec_1184
    (pc_jal_bwd (idx := 1184) (off := 2092812) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmc10_m11 : c10.mem = m11.mem :=
    hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  have hregs_c10 : FPRegs lay c10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc10 r hne.2.2.2.2.2).trans ((hrc9 r hne.2.2.2.2.1).trans ((hrc8 r hne.2.2.2.1).trans
        ((hrc7 r hne.2.1).trans ((hrc6 r hne.1).trans ((hrc5 r hne.1).trans
          ((hrc4 r hne.1).trans ((hrc3 r hne.2.2.1).trans ((hrc2 r hne.2.2.1).trans (hrc1 r hne.2.2.1)))))))))) hregs_m11
  obtain ⟨c11, rc11, hpcc11, hreg_c11, hmem_c11, hcp_c11⟩ := run_bi_copy (regions := regions) (s := c10)
    (dst := lay.slot 14) (src := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1185)
    hslot14_ok hslot16_sh_ok (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpcc10 hx1_c10
    ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))))
    ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans hx11_c8))
    ((hrc10 .x12 (by decide)).trans (by simpa using hx12_c9))
  have hregs_c11 : FPRegs lay c11 := FPRegs.of_leaf hreg_c11 hregs_c10
  have hmem_c11_4 : MemExcept s4 c11 (FPLovPostCholMod lay) :=
    (hmem_m11_4.trans (MemExcept.of_mem_eq hmc10_m11 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_c11).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  have ht1_c11 : getS c11 (lay.slot 14) FP_L_W = t1 := by
    have hfl := getS_floor_div_pow2_eq (s := c10) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
    rw [getS_of_mem_eq hmc10_m11 (lay.slot 16) (2 * FP_L_W), hsq_m11, ← p.hP_eq] at hfl
    have htr := getS_trunc_eq (s := c10) (s' := c10) (dst := lay.slot 16 + 8 * FP_P_WORDS)
      (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
      hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.1.1) (by rw [hfl]; exact harith.1.2)
    rw [hcp_c11.2, htr, hfl]
  -- 1185..1196: bi_mul_s(slot 16, slot 14, dAddr (i - 1), FP_L_W) -> slot 16 = t1 * D (i - 1)
  have h64_c11 : rdW c11 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_c11_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inl rfl)), h64_4]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := c11)
    (idx := 1185) (addr := lay.sb + 64) (by omega) hpcc11 dec_1185
    (by rw [hregs_c11.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_addi_neg1_ex (idx := 1186) (rd := .x5)
    (by omega) hpcd1 dec_1186 (hx5_d1.trans h64_c11) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx5_d3, hrd3⟩ := step_mul_nat_ex (idx := 1187) (rd := .x5)
    (by omega) hpcd2 dec_1187 hx5_d2 ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx12_d4, hrd4⟩ := step_add_nat_ex (idx := 1188) (rd := .x12)
    (by omega) hpcd3 dec_1188 ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hregs_c11.hx23))) hx5_d3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_li_nat_ex (idx := 1189) (rd := .x10) (rd_nat := 16)
    (by omega) hpcd4 dec_1189 (by decide) (by decide) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx10_d6, hrd6⟩ := step_mul_nat_ex (idx := 1190) (rd := .x10)
    (by omega) hpcd5 dec_1190 hx10_d5
    ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18))))) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx10_d7, hrd7⟩ := step_add_nat_ex (idx := 1191) (rd := .x10)
    (by omega) hpcd6 dec_1191
    ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22)))))) hx10_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_li_nat_ex (idx := 1192) (rd := .x11) (rd_nat := 14)
    (by omega) hpcd7 dec_1192 (by decide) (by decide) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx11_d9, hrd9⟩ := step_mul_nat_ex (idx := 1193) (rd := .x11)
    (by omega) hpcd8 dec_1193 hx11_d8
    ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)))))))) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx11_d10, hrd10⟩ := step_add_nat_ex (idx := 1194) (rd := .x11)
    (by omega) hpcd9 dec_1194
    ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22))))))))) hx11_d9 (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx13_d11, hrd11⟩ := step_addi_nat_ex (idx := 1195) (rd := .x13) (off := 0)
    (by omega) hpcd10 dec_1195
    ((hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hregs_c11.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11)
    (idx := 1196) (target := 269) (rd := .x1) (by omega) hpcd11 dec_1196
    (pc_jal_bwd (idx := 1196) (off := 2093444) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmd12_c11 : d12.mem = c11.mem :=
    hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))))))
  have hregs_d12 : FPRegs lay d12 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrd12 r hne.2.2.2.2.2).trans ((hrd11 r hne.2.2.2.2.1).trans ((hrd10 r hne.2.2.1).trans
        ((hrd9 r hne.2.2.1).trans ((hrd8 r hne.2.2.1).trans ((hrd7 r hne.2.1).trans
          ((hrd6 r hne.2.1).trans ((hrd5 r hne.2.1).trans ((hrd4 r hne.2.2.2.1).trans
            ((hrd3 r hne.1).trans ((hrd2 r hne.1).trans (hrd1 r hne.1)))))))))))) hregs_c11
  have hdim1_ok := (lay.dAddr_ok (by omega : i - 1 < k)).toRead
  have hdim1_ge : lay.dBase ≤ lay.dAddr (i - 1) := by simp only [FPLayout.dAddr]; omega
  obtain ⟨d13, rd13, hpcd13, hreg_d13, hmem_d13, hmul_d13⟩ := run_bi_mul_s (regions := regions) (s := d12)
    (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.dAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1197)
    hslot16_ok hslot14_ok.toRead hdim1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hdim1_ge ⊢; omega))
    hpcd12 hx1_d12
    ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans ((hrd10 .x10 (by decide)).trans ((hrd9 .x10 (by decide)).trans ((hrd8 .x10 (by decide)).trans hx10_d7)))))
    ((hrd12 .x11 (by decide)).trans ((hrd11 .x11 (by decide)).trans hx11_d10))
    ((hrd12 .x12 (by decide)).trans ((hrd11 .x12 (by decide)).trans ((hrd10 .x12 (by decide)).trans ((hrd9 .x12 (by decide)).trans ((hrd8 .x12 (by decide)).trans ((hrd7 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans hx12_d4))))))))
    ((hrd12 .x13 (by decide)).trans (by simpa using hx13_d11))
    hregs_d12.hx18 hregs_d12.hx21 hregs_d12.hx22
  have hregs_d13 : FPRegs lay d13 := FPRegs.of_calleeSaved hreg_d13 hregs_d12
  have hmem_d13_4 : MemExcept s4 d13 (FPLovPostCholMod lay) :=
    (hmem_c11_4.trans (MemExcept.of_mem_eq hmd12_c11 _)).trans (hmem_d13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hprod_d13 : getS d13 (lay.slot 16) (2 * FP_L_W) = t1 * D (i - 1) := by
    rw [hmul_d13, getS_of_mem_eq hmd12_c11 _ _, ht1_c11, getS_of_mem_eq hmd12_c11 _ _,
        hmem_c11_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay), hD_im1_4]
  -- 1197..1209: bi_add(slot 15, rAddr i, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 15 = R_i + mu2_d
  have h64_d13 : rdW d13 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_d13_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inl rfl)), h64_4]
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := d13)
    (idx := 1197) (addr := lay.sb + 64) (by omega) hpcd13 dec_1197
    (by rw [hregs_d13.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_mul_nat_ex (idx := 1198) (rd := .x5)
    (by omega) hpce1 dec_1198 (hx5_e1.trans h64_d13) ((hre1 .x18 (by decide)).trans hregs_d13.hx18) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ := step_add_nat_ex (idx := 1199) (rd := .x11)
    (by omega) hpce2 dec_1199 ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans hregs_d13.hx24)) hx5_e2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx6_e4, hre4⟩ := step_li_nat_ex (idx := 1200) (rd := .x6) (rd_nat := 16)
    (by omega) hpce3 dec_1200 (by decide) (by decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (idx := 1201) (rd := .x6)
    (by omega) hpce4 dec_1201 hx6_e4
    ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18)))) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (idx := 1202) (rd := .x6)
    (by omega) hpce5 dec_1202
    ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22))))) hx6_e5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx7_e7, hre7⟩ := step_li_nat_ex (idx := 1203) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpce6 dec_1203 (by decide) (by decide) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx12_e8, hre8⟩ := step_add_nat_ex (idx := 1204) (rd := .x12)
    (by omega) hpce7 dec_1204 ((hre7 .x6 (by decide)).trans hx6_e6) hx7_e7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx10_e9, hre9⟩ := step_li_nat_ex (idx := 1205) (rd := .x10) (rd_nat := 15)
    (by omega) hpce8 dec_1205 (by decide) (by decide) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_mul_nat_ex (idx := 1206) (rd := .x10)
    (by omega) hpce9 dec_1206 hx10_e9
    ((hre9 .x18 (by decide)).trans ((hre8 .x18 (by decide)).trans ((hre7 .x18 (by decide)).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18))))))))) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx10_e11, hre11⟩ := step_add_nat_ex (idx := 1207) (rd := .x10)
    (by omega) hpce10 dec_1207
    ((hre10 .x22 (by decide)).trans ((hre9 .x22 (by decide)).trans ((hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22)))))))))) hx10_e10 (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx13_e12, hre12⟩ := step_addi_nat_ex (idx := 1208) (rd := .x13) (off := 0)
    (by omega) hpce11 dec_1208
    ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hregs_d13.hx9)))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ := step_jal_ex (regions := regions) (s := e12)
    (idx := 1209) (target := 133) (rd := .x1) (by omega) hpce12 dec_1209
    (pc_jal_bwd (idx := 1209) (off := 2092848) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hme13_d13 : e13.mem = d13.mem :=
    hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))
  have hregs_e13 : FPRegs lay e13 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hre13 r hne.2.2.2.2.2.2.2).trans ((hre12 r hne.2.2.2.2.2.2.1).trans ((hre11 r hne.2.2.2.1).trans
        ((hre10 r hne.2.2.2.1).trans ((hre9 r hne.2.2.2.1).trans ((hre8 r hne.2.2.2.2.2.1).trans
          ((hre7 r hne.2.2.1).trans ((hre6 r hne.2.1).trans ((hre5 r hne.2.1).trans
            ((hre4 r hne.2.1).trans ((hre3 r hne.2.2.2.2.1).trans ((hre2 r hne.1).trans (hre1 r hne.1))))))))))))) hregs_d13
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hri_ge : lay.rBase ≤ lay.rAddr i := by simp only [FPLayout.rAddr]; omega
  obtain ⟨e14, re14, hpce14, hreg_e14, hmem_e14, hadd_e14⟩ := run_bi_add (regions := regions) (s := e13)
    (dst := lay.slot 15) (pa := lay.rAddr i) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1210)
    hslot15_ok hri_ok hslot16_sh_ok
    (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hri_ge ⊢; omega)))
    (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpce13 hx1_e13
    ((hre13 .x10 (by decide)).trans ((hre12 .x10 (by decide)).trans hx10_e11))
    ((hre13 .x11 (by decide)).trans ((hre12 .x11 (by decide)).trans ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans hx11_e3))))))))))
    ((hre13 .x12 (by decide)).trans ((hre12 .x12 (by decide)).trans ((hre11 .x12 (by decide)).trans ((hre10 .x12 (by decide)).trans ((hre9 .x12 (by decide)).trans hx12_e8)))))
    ((hre13 .x13 (by decide)).trans (by simpa using hx13_e12))
  have hregs_e14 : FPRegs lay e14 := FPRegs.of_leaf hreg_e14 hregs_e13
  have hmem_e14_4 : MemExcept s4 e14 (FPLovPostCholMod lay) :=
    (hmem_d13_4.trans (MemExcept.of_mem_eq hme13_d13 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_e14).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  have hsf_e14 : getS e14 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    have hri_e13 : getS e13 (lay.rAddr i) FP_L_W = R_i := by
      rw [getS_of_mem_eq hme13_d13 _ _, hmem_d13_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay),
          hR4 i (by omega)]
    have hmu2_e13 : getS e13 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W = mu2_d := by
      have hfl := getS_floor_div_pow2_eq (s := e13) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
      rw [getS_of_mem_eq hme13_d13 (lay.slot 16) (2 * FP_L_W), hprod_d13, ← p.hP_eq] at hfl
      have htr := getS_trunc_eq (s := e13) (s' := e13) (dst := lay.slot 16 + 8 * FP_P_WORDS)
        (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
        hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.2.1.1) (by rw [hfl]; exact harith.2.1.2)
      rw [htr, hfl]
    have h := getS_add_of_bi_add hW_pos hadd_e14 (by rw [hri_e13, hmu2_e13]; exact harith.2.2.1) (by rw [hri_e13, hmu2_e13]; exact harith.2.2.2)
    rwa [hri_e13, hmu2_e13] at h
  -- 1210..1215: bi_set_i64(slot 14, FP_DELTA_DEN, FP_L_W)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_li_nat_ex (idx := 1210) (rd := .x10) (rd_nat := 14)
    (by omega) hpce14 dec_1210 (by decide) (by decide) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx10_f2, hrf2⟩ := step_mul_nat_ex (idx := 1211) (rd := .x10)
    (by omega) hpcf1 dec_1211 hx10_f1 ((hrf1 .x18 (by decide)).trans hregs_e14.hx18) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ := step_add_nat_ex (idx := 1212) (rd := .x10)
    (by omega) hpcf2 dec_1212 ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hregs_e14.hx22)) hx10_f2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx11_f4, hx1_f4, hrf4⟩ := run_delta_den (regions := regions) (s := f3) hpcf3
  obtain ⟨f5, rf5, hpcf5, hmf5, hx12_f5, hrf5⟩ := step_addi_nat_ex (idx := 1214) (rd := .x12) (off := 0)
    (by omega) hpcf4 dec_1214
    ((hrf4 .x9 (by decide) (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans hregs_e14.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx1_f6, hrf6⟩ := step_jal_ex (regions := regions) (s := f5)
    (idx := 1215) (target := 109) (rd := .x1) (by omega) hpcf5 dec_1215
    (pc_jal_bwd (idx := 1215) (off := 2092728) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmf6_e14 : f6.mem = e14.mem := hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have hregs_f6 : FPRegs lay f6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf6 r hne.2.2.2).trans ((hrf5 r hne.2.2.1).trans ((hrf4 r hne.2.2.2 hne.2.1).trans
        ((hrf3 r hne.1).trans ((hrf2 r hne.1).trans (hrf1 r hne.1)))))) hregs_e14
  obtain ⟨f7, rf7, hpcf7, hreg_f7, hmem_f7, hset_f7⟩ := run_bi_set_i64 (regions := regions) (s := f6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 1216) (val := BitVec.ofNat 64 FP_DELTA_DEN)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpcf6 hx1_f6
    ((hrf6 .x10 (by decide)).trans ((hrf5 .x10 (by decide)).trans ((hrf4 .x10 (by decide) (by decide)).trans hx10_f3)))
    ((hrf6 .x11 (by decide)).trans ((hrf5 .x11 (by decide)).trans hx11_f4))
    ((hrf6 .x12 (by decide)).trans (by simpa using hx12_f5))
  have hregs_f7 : FPRegs lay f7 := FPRegs.of_leaf hreg_f7 hregs_f6
  have hden_f7 : getS f7 (lay.slot 14) FP_L_W = (FP_DELTA_DEN : Int) := by
    rw [hset_f7]; exact by decide
  have hsf_f7 : getS f7 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    rw [hmem_f7.getS_eq hslot15_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hmf6_e14 _ _, hsf_e14]
  have hmem_f7_4 : MemExcept s4 f7 (FPLovPostCholMod lay) :=
    (hmem_e14_4.trans (MemExcept.of_mem_eq hmf6_e14 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_f7).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  -- 1216..1226: bi_mul_s(slot 16, slot 15, slot 14, FP_L_W) -> slot 16 = (R_i + mu2_d) * FP_DELTA_DEN
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 1216) (rd := .x10) (rd_nat := 16)
    (by omega) hpcf7 dec_1216 (by decide) (by decide) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx10_g2, hrg2⟩ := step_mul_nat_ex (idx := 1217) (rd := .x10)
    (by omega) hpcg1 dec_1217 hx10_g1 ((hrg1 .x18 (by decide)).trans hregs_f7.hx18) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx10_g3, hrg3⟩ := step_add_nat_ex (idx := 1218) (rd := .x10)
    (by omega) hpcg2 dec_1218 ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)) hx10_g2 (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx11_g4, hrg4⟩ := step_li_nat_ex (idx := 1219) (rd := .x11) (rd_nat := 15)
    (by omega) hpcg3 dec_1219 (by decide) (by decide) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx11_g5, hrg5⟩ := step_mul_nat_ex (idx := 1220) (rd := .x11)
    (by omega) hpcg4 dec_1220 hx11_g4
    ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18)))) (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx11_g6, hrg6⟩ := step_add_nat_ex (idx := 1221) (rd := .x11)
    (by omega) hpcg5 dec_1221
    ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22))))) hx11_g5 (by decide)
  obtain ⟨g7, rg7, hpcg7, hmg7, hx12_g7, hrg7⟩ := step_li_nat_ex (idx := 1222) (rd := .x12) (rd_nat := 14)
    (by omega) hpcg6 dec_1222 (by decide) (by decide) (by decide)
  obtain ⟨g8, rg8, hpcg8, hmg8, hx12_g8, hrg8⟩ := step_mul_nat_ex (idx := 1223) (rd := .x12)
    (by omega) hpcg7 dec_1223 hx12_g7
    ((hrg7 .x18 (by decide)).trans ((hrg6 .x18 (by decide)).trans ((hrg5 .x18 (by decide)).trans ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18))))))) (by decide)
  obtain ⟨g9, rg9, hpcg9, hmg9, hx12_g9, hrg9⟩ := step_add_nat_ex (idx := 1224) (rd := .x12)
    (by omega) hpcg8 dec_1224
    ((hrg8 .x22 (by decide)).trans ((hrg7 .x22 (by decide)).trans ((hrg6 .x22 (by decide)).trans ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)))))))) hx12_g8 (by decide)
  obtain ⟨g10, rg10, hpcg10, hmg10, hx13_g10, hrg10⟩ := step_addi_nat_ex (idx := 1225) (rd := .x13) (off := 0)
    (by omega) hpcg9 dec_1225
    ((hrg9 .x9 (by decide)).trans ((hrg8 .x9 (by decide)).trans ((hrg7 .x9 (by decide)).trans ((hrg6 .x9 (by decide)).trans ((hrg5 .x9 (by decide)).trans ((hrg4 .x9 (by decide)).trans ((hrg3 .x9 (by decide)).trans ((hrg2 .x9 (by decide)).trans ((hrg1 .x9 (by decide)).trans hregs_f7.hx9)))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨g11, rg11, hpcg11, hmg11, hx1_g11, hrg11⟩ := step_jal_ex (regions := regions) (s := g10)
    (idx := 1226) (target := 269) (rd := .x1) (by omega) hpcg10 dec_1226
    (pc_jal_bwd (idx := 1226) (off := 2093324) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmg11_f7 : g11.mem = f7.mem :=
    hmg11.trans (hmg10.trans (hmg9.trans (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))))))
  have hregs_g11 : FPRegs lay g11 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrg11 r hne.2.2.2.2).trans ((hrg10 r hne.2.2.2.1).trans ((hrg9 r hne.2.2.1).trans
        ((hrg8 r hne.2.2.1).trans ((hrg7 r hne.2.2.1).trans ((hrg6 r hne.2.1).trans
          ((hrg5 r hne.2.1).trans ((hrg4 r hne.2.1).trans ((hrg3 r hne.1).trans
            ((hrg2 r hne.1).trans (hrg1 r hne.1))))))))))) hregs_f7
  obtain ⟨g12, rg12, hpcg12, hreg_g12, hmem_g12, hmul_g12⟩ := run_bi_mul_s (regions := regions) (s := g11)
    (dst := lay.slot 16) (pa := lay.slot 15) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1227)
    hslot16_ok hslot15_ok.toRead hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpcg11 hx1_g11
    ((hrg11 .x10 (by decide)).trans ((hrg10 .x10 (by decide)).trans ((hrg9 .x10 (by decide)).trans ((hrg8 .x10 (by decide)).trans ((hrg7 .x10 (by decide)).trans ((hrg6 .x10 (by decide)).trans ((hrg5 .x10 (by decide)).trans ((hrg4 .x10 (by decide)).trans hx10_g3))))))))
    ((hrg11 .x11 (by decide)).trans ((hrg10 .x11 (by decide)).trans ((hrg9 .x11 (by decide)).trans ((hrg8 .x11 (by decide)).trans ((hrg7 .x11 (by decide)).trans hx11_g6)))))
    ((hrg11 .x12 (by decide)).trans ((hrg10 .x12 (by decide)).trans hx12_g9))
    ((hrg11 .x13 (by decide)).trans (by simpa using hx13_g10))
    hregs_g11.hx18 hregs_g11.hx21 hregs_g11.hx22
  have hregs_g12 : FPRegs lay g12 := FPRegs.of_calleeSaved hreg_g12 hregs_g11
  have hmem_g12_4 : MemExcept s4 g12 (FPLovPostCholMod lay) :=
    (hmem_f7_4.trans (MemExcept.of_mem_eq hmg11_f7 _)).trans (hmem_g12.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hlhs_g12 : getS g12 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmul_g12, getS_of_mem_eq hmg11_f7 _ _, hsf_f7, getS_of_mem_eq hmg11_f7 _ _, hden_f7]; ring
  -- 1227..1232: bi_set_i64(slot 14, LD x11,240(x21), FP_L_W)
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_li_nat_ex (idx := 1227) (rd := .x10) (rd_nat := 14)
    (by omega) hpcg12 dec_1227 (by decide) (by decide) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx10_h2, hrh2⟩ := step_mul_nat_ex (idx := 1228) (rd := .x10)
    (by omega) hpch1 dec_1228 hx10_h1 ((hrh1 .x18 (by decide)).trans hregs_g12.hx18) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx10_h3, hrh3⟩ := step_add_nat_ex (idx := 1229) (rd := .x10)
    (by omega) hpch2 dec_1229 ((hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hregs_g12.hx22)) hx10_h2 (by decide)
  have h240_g12 : rdW g12 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
    rw [hmem_g12_4 (lay.sb + 240) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inr rfl)),
        hmem4 (lay.sb + 240) (by omega) (fun h => not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (Or.inr (Or.inl h))),
        hmem3 (lay.sb + 240) (by omega) (by omega), h240]
  have hs240r := lay.hdr_ok.toRead.word (show 30 < 32 by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx11_h4, hrh4⟩ := step_ld_ex (regions := regions) (s := h3)
    (idx := 1230) (addr := lay.sb + 240) (by omega) hpch3 dec_1230
    (by rw [(hrh3 .x21 (by decide)).trans ((hrh2 .x21 (by decide)).trans ((hrh1 .x21 (by decide)).trans hregs_g12.hx21)),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240r.1 hs240r.2.1 hs240r.2.2 (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx12_h5, hrh5⟩ := step_addi_nat_ex (idx := 1231) (rd := .x12) (off := 0)
    (by omega) hpch4 dec_1231
    ((hrh4 .x9 (by decide)).trans ((hrh3 .x9 (by decide)).trans ((hrh2 .x9 (by decide)).trans ((hrh1 .x9 (by decide)).trans hregs_g12.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx1_h6, hrh6⟩ := step_jal_ex (regions := regions) (s := h5)
    (idx := 1232) (target := 109) (rd := .x1) (by omega) hpch5 dec_1232
    (pc_jal_bwd (idx := 1232) (off := 2092660) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmh6_g12 : h6.mem = g12.mem := hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1))))
  have h240_h3 : rdW h3 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
    rw [rdW_of_mem_eq (hmh3.trans (hmh2.trans hmh1)) _, h240_g12]
  have hregs_h6 : FPRegs lay h6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrh6 r hne.2.2.2).trans ((hrh5 r hne.2.2.1).trans ((hrh4 r hne.2.1).trans
        ((hrh3 r hne.1).trans ((hrh2 r hne.1).trans (hrh1 r hne.1)))))) hregs_g12
  obtain ⟨h7, rh7, hpch7, hreg_h7, hmem_h7, hset_h7⟩ := run_bi_set_i64 (regions := regions) (s := h6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 1233) (val := BitVec.ofNat 64 p.delta_num)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpch6 hx1_h6
    ((hrh6 .x10 (by decide)).trans ((hrh5 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans hx10_h3)))
    ((hrh6 .x11 (by decide)).trans ((hrh5 .x11 (by decide)).trans (hx11_h4.trans h240_h3)))
    ((hrh6 .x12 (by decide)).trans (by simpa using hx12_h5))
  have hregs_h7 : FPRegs lay h7 := FPRegs.of_leaf hreg_h7 hregs_h6
  have hnum_h7 : getS h7 (lay.slot 14) FP_L_W = (p.delta_num : Int) := by
    rw [hset_h7]
    have hlt63 : p.delta_num < 2 ^ 63 := by
      have h1 : p.delta_num ≤ 1000000 := by
        have := p.hdelta_le; rw [hden_eq] at this; exact this
      exact lt_of_le_of_lt h1 (by decide : 1000000 < 2 ^ 63)
    have hlt64 : p.delta_num < 2 ^ 64 := lt_of_lt_of_le hlt63 (by decide : 2 ^ 63 ≤ 2 ^ 64)
    have h2lt64 : 2 * p.delta_num < 2 ^ 64 := by omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, if_pos h2lt64]
  have hlhs_h7 : getS h7 (lay.slot 16) (2 * FP_L_W) = (p.delta_den : Int) * (R_i + mu2_d) := by
    rw [hmem_h7.getS_eq hslot16_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hmh6_g12 _ _, hlhs_g12, hden_eq]
  have hmem_h7_4 : MemExcept s4 h7 (FPLovPostCholMod lay) :=
    (hmem_g12_4.trans (MemExcept.of_mem_eq hmh6_g12 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_h7).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  -- 1233..1244: bi_mul_s(slot 18, dAddr (i - 1), slot 14, FP_L_W) -> slot 18 = FP_DELTA_NUM * D (i - 1)
  have h64_h7 : rdW h7 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_h7_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inl rfl)), h64_4]
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := h7)
    (idx := 1233) (addr := lay.sb + 64) (by omega) hpch7 dec_1233
    (by rw [hregs_h7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_addi_neg1_ex (idx := 1234) (rd := .x5)
    (by omega) hpcp1 dec_1234 (hx5_p1.trans h64_h7) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_mul_nat_ex (idx := 1235) (rd := .x5)
    (by omega) hpcp2 dec_1235 hx5_p2 ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_add_nat_ex (idx := 1236) (rd := .x11)
    (by omega) hpcp3 dec_1236 ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans hregs_h7.hx23))) hx5_p3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx10_p5, hrp5⟩ := step_li_nat_ex (idx := 1237) (rd := .x10) (rd_nat := 18)
    (by omega) hpcp4 dec_1237 (by decide) (by decide) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx10_p6, hrp6⟩ := step_mul_nat_ex (idx := 1238) (rd := .x10)
    (by omega) hpcp5 dec_1238 hx10_p5
    ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18))))) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_add_nat_ex (idx := 1239) (rd := .x10)
    (by omega) hpcp6 dec_1239
    ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22)))))) hx10_p6 (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx12_p8, hrp8⟩ := step_li_nat_ex (idx := 1240) (rd := .x12) (rd_nat := 14)
    (by omega) hpcp7 dec_1240 (by decide) (by decide) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx12_p9, hrp9⟩ := step_mul_nat_ex (idx := 1241) (rd := .x12)
    (by omega) hpcp8 dec_1241 hx12_p8
    ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)))))))) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_add_nat_ex (idx := 1242) (rd := .x12)
    (by omega) hpcp9 dec_1242
    ((hrp9 .x22 (by decide)).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22))))))))) hx12_p9 (by decide)
  obtain ⟨p11, rp11, hpcp11, hmp11, hx13_p11, hrp11⟩ := step_addi_nat_ex (idx := 1243) (rd := .x13) (off := 0)
    (by omega) hpcp10 dec_1243
    ((hrp10 .x9 (by decide)).trans ((hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans hregs_h7.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨p12, rp12, hpcp12, hmp12, hx1_p12, hrp12⟩ := step_jal_ex (regions := regions) (s := p11)
    (idx := 1244) (target := 269) (rd := .x1) (by omega) hpcp11 dec_1244
    (pc_jal_bwd (idx := 1244) (off := 2093252) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmp12_h7 : p12.mem = h7.mem :=
    hmp12.trans (hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))))
  have hregs_p12 : FPRegs lay p12 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrp12 r hne.2.2.2.2.2).trans ((hrp11 r hne.2.2.2.2.1).trans ((hrp10 r hne.2.2.2.1).trans
        ((hrp9 r hne.2.2.2.1).trans ((hrp8 r hne.2.2.2.1).trans ((hrp7 r hne.2.1).trans
          ((hrp6 r hne.2.1).trans ((hrp5 r hne.2.1).trans ((hrp4 r hne.2.2.1).trans
            ((hrp3 r hne.1).trans ((hrp2 r hne.1).trans (hrp1 r hne.1)))))))))))) hregs_h7
  obtain ⟨p13, rp13, hpcp13, hreg_p13, hmem_p13, hmul_p13⟩ := run_bi_mul_s (regions := regions) (s := p12)
    (dst := lay.slot 18) (pa := lay.dAddr (i - 1)) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1245)
    hslot18_ok hdim1_ok hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpcp12 hx1_p12
    ((hrp12 .x10 (by decide)).trans ((hrp11 .x10 (by decide)).trans ((hrp10 .x10 (by decide)).trans ((hrp9 .x10 (by decide)).trans ((hrp8 .x10 (by decide)).trans hx10_p7)))))
    ((hrp12 .x11 (by decide)).trans ((hrp11 .x11 (by decide)).trans ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans ((hrp6 .x11 (by decide)).trans ((hrp5 .x11 (by decide)).trans hx11_p4))))))))
    ((hrp12 .x12 (by decide)).trans ((hrp11 .x12 (by decide)).trans hx12_p10))
    ((hrp12 .x13 (by decide)).trans (by simpa using hx13_p11))
    hregs_p12.hx18 hregs_p12.hx21 hregs_p12.hx22
  have hregs_p13 : FPRegs lay p13 := FPRegs.of_calleeSaved hreg_p13 hregs_p12
  have hmem_p13_4 : MemExcept s4 p13 (FPLovPostCholMod lay) :=
    (hmem_h7_4.trans (MemExcept.of_mem_eq hmp12_h7 _)).trans (hmem_p13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hrhs_p13 : getS p13 (lay.slot 18) (2 * FP_L_W) = (p.delta_num : Int) * D (i - 1) := by
    rw [hmul_p13, getS_of_mem_eq hmp12_h7 _ _, hmem_h7_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay),
        hD_im1_4, getS_of_mem_eq hmp12_h7 _ _, hnum_h7]; ring
  have hlhs_p13 : getS p13 (lay.slot 16) (2 * FP_L_W) = (p.delta_den : Int) * (R_i + mu2_d) := by
    rw [hmem_p13.getS_eq hslot16_ok.lt_pow64 (fun t ht h => by
      simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb] at h
      rcases h with h|h|h <;> omega), getS_of_mem_eq hmp12_h7 _ _, hlhs_h7]
  -- 1245..1252: bi_cmp_s(slot 16, slot 18, 2 * FP_L_W)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_li_nat_ex (idx := 1245) (rd := .x10) (rd_nat := 16)
    (by omega) hpcp13 dec_1245 (by decide) (by decide) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_mul_nat_ex (idx := 1246) (rd := .x10)
    (by omega) hpcq1 dec_1246 hx10_q1 ((hrq1 .x18 (by decide)).trans hregs_p13.hx18) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_add_nat_ex (idx := 1247) (rd := .x10)
    (by omega) hpcq2 dec_1247 ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22)) hx10_q2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_li_nat_ex (idx := 1248) (rd := .x11) (rd_nat := 18)
    (by omega) hpcq3 dec_1248 (by decide) (by decide) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_mul_nat_ex (idx := 1249) (rd := .x11)
    (by omega) hpcq4 dec_1249 hx11_q4
    ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hregs_p13.hx18)))) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_add_nat_ex (idx := 1250) (rd := .x11)
    (by omega) hpcq5 dec_1250
    ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22))))) hx11_q5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_slli1_nat_ex (idx := 1251) (rd := .x12)
    (by omega) hpcq6 dec_1251
    ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hregs_p13.hx9))))))
    (by have := p.hW_lt; omega) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx1_q8, hrq8⟩ := step_jal_ex (regions := regions) (s := q7)
    (idx := 1252) (target := 181) (rd := .x1) (by omega) hpcq7 dec_1252
    (pc_jal_bwd (idx := 1252) (off := 2092868) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmq8_p13 : q8.mem = p13.mem :=
    hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))
  have hregs_q8 : FPRegs lay q8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrq8 r hne.2.2.2).trans ((hrq7 r hne.2.2.1).trans ((hrq6 r hne.2.1).trans
        ((hrq5 r hne.2.1).trans ((hrq4 r hne.2.1).trans ((hrq3 r hne.1).trans
          ((hrq2 r hne.1).trans (hrq1 r hne.1)))))))) hregs_p13
  obtain ⟨q9, rq9, hpcq9, hmq9, hreg_q9, hx10_q9⟩ := run_bi_cmp_s (regions := regions) (s := q8)
    (pa := lay.slot 16) (pb := lay.slot 18) (L := 2 * FP_L_W) (ret := 1253)
    hslot16_ok.toRead hslot18_ok.toRead (by omega) (by have := p.hW_lt; omega) (by omega) hpcq8 hx1_q8
    ((hrq8 .x10 (by decide)).trans ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3)))))
    ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans hx11_q6))
    ((hrq8 .x12 (by decide)).trans hx12_q7)
  have hregs_q9 : FPRegs lay q9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : IsNotLeafTemp r ∧ r ≠ .x10 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp [IsNotLeafTemp], by decide⟩
      exact hreg_q9 r hne.1 hne.2) hregs_q8
  have hmem_q9_4 : MemExcept s4 q9 (FPLovPostCholMod lay) :=
    hmem_p13_4.trans (MemExcept.of_mem_eq (hmq9.trans hmq8_p13) _)
  have hmem_q9_s : MemExcept s q9 (FPLovMod lay) :=
    ((hmem3.mono fun _ h => Or.inl h).trans (hmem4.mono fun _ h => Or.inr (Or.inl h))).trans
      (hmem_q9_4.mono fun _ h => Or.inr (Or.inr h))
  rw [getS_of_mem_eq hmq8_p13 _ _, hlhs_p13, getS_of_mem_eq hmq8_p13 _ _, hrhs_p13] at hx10_q9
  have hlov := fp_lovasz_sound inv hi1 hi (hmu_i (i - 1) (by omega))
    (hfit.2.2.2.2.2.2 hi1) (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2
    (delta_num := (p.delta_num : Int)) (delta_den := (p.delta_den : Int))
    (by exact_mod_cast p.hdelta_den_pos) (by exact_mod_cast p.hdelta_le) p.halpha_def
  -- Assemble prefix run up to q9 (1162..1252)
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3) |>.thenDo r4
  have hr_m := (((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10) |>.thenDo rm11
  have hr_c := (((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10) |>.thenDo rc11
  have hr_d := (((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12) |>.thenDo rd13
  have hr_e := ((((((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo (GuardedRunsLe.of_exact re10)).thenDo (GuardedRunsLe.of_exact re11)).thenDo (GuardedRunsLe.of_exact re12)).thenDo (GuardedRunsLe.of_exact re13) |>.thenDo re14
  have hr_f := (((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo (GuardedRunsLe.of_exact rf4)).thenDo (GuardedRunsLe.of_exact rf5)).thenDo (GuardedRunsLe.of_exact rf6) |>.thenDo rf7
  have hr_g := ((((((((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo (GuardedRunsLe.of_exact rg6)).thenDo (GuardedRunsLe.of_exact rg7)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo (GuardedRunsLe.of_exact rg9)).thenDo (GuardedRunsLe.of_exact rg10)).thenDo (GuardedRunsLe.of_exact rg11) |>.thenDo rg12
  have hr_h := (((((GuardedRunsLe.of_exact rh1).thenDo (GuardedRunsLe.of_exact rh2)).thenDo (GuardedRunsLe.of_exact rh3)).thenDo (GuardedRunsLe.of_exact rh4)).thenDo (GuardedRunsLe.of_exact rh5)).thenDo (GuardedRunsLe.of_exact rh6) |>.thenDo rh7
  have hr_p := (((((((((((GuardedRunsLe.of_exact rp1).thenDo (GuardedRunsLe.of_exact rp2)).thenDo (GuardedRunsLe.of_exact rp3)).thenDo (GuardedRunsLe.of_exact rp4)).thenDo (GuardedRunsLe.of_exact rp5)).thenDo (GuardedRunsLe.of_exact rp6)).thenDo (GuardedRunsLe.of_exact rp7)).thenDo (GuardedRunsLe.of_exact rp8)).thenDo (GuardedRunsLe.of_exact rp9)).thenDo (GuardedRunsLe.of_exact rp10)).thenDo (GuardedRunsLe.of_exact rp11)).thenDo (GuardedRunsLe.of_exact rp12) |>.thenDo rp13
  have hr_q := (((((((GuardedRunsLe.of_exact rq1).thenDo (GuardedRunsLe.of_exact rq2)).thenDo (GuardedRunsLe.of_exact rq3)).thenDo (GuardedRunsLe.of_exact rq4)).thenDo (GuardedRunsLe.of_exact rq5)).thenDo (GuardedRunsLe.of_exact rq6)).thenDo (GuardedRunsLe.of_exact rq7)).thenDo (GuardedRunsLe.of_exact rq8) |>.thenDo rq9
  have hr_all := ((((((((hr_pre.thenDo hr_m).thenDo hr_c).thenDo hr_d).thenDo hr_e).thenDo hr_f).thenDo hr_g).thenDo hr_h).thenDo hr_p).thenDo hr_q
  -- 1253: BGE x10, x0, fl_pass (1288)
  by_cases hlt : (p.delta_den : Int) * (R_i + mu2_d) < (p.delta_num : Int) * D (i - 1)
  · -- Swap branch: x10 = -1, BGE not taken -> pc = 1254
    have hlt_image : (p.delta_den : Int) * (R_i + mu2_d) < (p.delta_num : Int) * D (i - 1) := hlt
    have hx10_neg : q9.getReg .x10 = BitVec.ofInt 64 (-1) := by
      rw [hx10_q9, ite_eq_left_iff.mpr (fun h => (h hlt_image).elim)]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 1253) (target := 1254) (by omega) hpcq9 dec_1253
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_neg, getReg_x0, bv64_blt_neg1_zero, hpcq9, pc_add4]; rfl)
    have hsw_strict := hlov.1 hlt
    have hsw : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) := by
      have hpos := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
      have hle : ((p.delta_num : ℚ) / (p.delta_den : ℚ) + 1 / 10000000000000000) * gsSqQ B (i - 1) (by omega) ≤
          ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right p.hd_swap_ge hpos.le
      exact lt_of_lt_of_le hsw_strict hle
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLovAt cyLovRest; omega) (by unfold cyLovAt cyLovRest; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inl ⟨hpcf, hsw⟩⟩
  · -- Pass branch: x10 = 0 or 1, BGE taken -> pc = 1288 (fl_pass)
    have hge : (p.delta_num : Int) * D (i - 1) ≤ (p.delta_den : Int) * (R_i + mu2_d) := le_of_not_gt hlt
    have hge_image : (p.delta_num : Int) * D (i - 1) ≤ (p.delta_den : Int) * (R_i + mu2_d) := hge
    have hslt_false : (q9.getReg .x10).slt 0#64 = false := by
      rw [hx10_q9, ite_eq_right_iff.mpr (fun h => (hlt h).elim)]
      split_ifs <;> decide
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 1253) (target := 1288) (by omega) hpcq9 dec_1253
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [getReg_x0, hslt_false, hpcq9]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (q9.setPC) (pc_branch_fwd (idx := 1253) (off := 140) (target := 1288) (by decide) (by omega)))
    have hpass := hlov.2 hge
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLovAt cyLovRest; omega) (by unfold cyLovAt cyLovRest; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inr ⟨hpcf, hpass.1, hpass.2, fun t ht => (hfit.2.2.2.2.2.1 t ht).2⟩⟩

-- =====================================================================
-- 4. Prefix invariance of `FPCholeskyInv` & Verified `fl_swap` (`1254..1287`)
-- =====================================================================

private theorem bStar_eq_of_prefix_eq {k m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hm : m ≤ k) (hpref : ∀ a (ha : a < m), B1 ⟨a, by omega⟩ = B2 ⟨a, by omega⟩) :
    ∀ l (hl : l < m), bStar B1 l (by omega) = bStar B2 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    have hrow : B1 ⟨l, by omega⟩ c = B2 ⟨l, by omega⟩ c := congrFun (hpref l hl) c
    rw [hrow]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hbt := ih t.val t.isLt (by omega)
    have hdot : gsDot (fun r => (B1 ⟨l, by omega⟩ r : ℚ)) (bStar B1 t.val (by omega)) =
        gsDot (fun r => (B2 ⟨l, by omega⟩ r : ℚ)) (bStar B2 t.val (by omega)) := by
      unfold gsDot
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [congrFun (hpref l hl) r, hbt]
    rw [hdot, hbt]

private theorem fpCholeskyInv_of_prefix_eq {k m i P : Nat} {alpha : ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B1 MU D i P alpha) (hmi : m ≤ i)
    (hdet2 : (Matrix.of B2).det ≠ 0)
    (hpref : ∀ a (ha : a < m), B2 ⟨a, by have := inv.hi; omega⟩ = B1 ⟨a, by have := inv.hi; omega⟩) :
    FPCholeskyInv B2 MU D m P alpha := by
  have hik := inv.hi
  have hbs := bStar_eq_of_prefix_eq (m := m) (by omega) hpref
  have hgs : ∀ a (ha : a < m), gsSqQ B2 a (by omega) = gsSqQ B1 a (by omega) := fun a ha => by
    unfold gsSqQ; rw [hbs a ha]
  have hmu : ∀ a b (ha : a < m) (hb : b < a), gsMuQ B2 a b (by omega) (by omega) = gsMuQ B1 a b (by omega) (by omega) := by
    intro a b ha hb
    unfold gsMuQ gsDot
    have h1 : (∑ r : Fin k, (B2 ⟨a, by omega⟩ r : ℚ) * bStar B2 b (by omega) r) =
        ∑ r : Fin k, (B1 ⟨a, by omega⟩ r : ℚ) * bStar B1 b (by omega) r :=
      Finset.sum_congr rfl fun r _ => by rw [congrFun (hpref a ha) r, hbs b (by omega)]
    rw [h1, hbs b (by omega)]
  refine ⟨by omega, hdet2, inv.halpha_ge, inv.halpha_le, inv.hP_big, inv.hP_tight, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hmu a b (by omega) hb
  · intro a ha; rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact inv.hlov a (by omega)
  · intro a ha; rw [hgs a ha]; exact inv.hD_err a (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hMU_err a b (by omega) hb

/-- Helper: `rowSwap` preserves `rowSqQ` on all rows (just permutes `i-1` and `i`). -/
private theorem rowSqQ_rowSwap_le {k : Nat} {B : Fin k → Fin k → Int} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    {M : ℚ} (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ M) :
    ∀ r (hr : r < k), rowSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩) r hr ≤ M := by
  intro r hr
  unfold rowSqQ
  rw [gramMat_rowSwap]
  generalize Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hi⟩ ⟨r, hr⟩ = j
  rcases j with ⟨jv, hjv⟩
  exact hrows jv hjv

/-- Word-by-word row swap loop `fl_sw` (`1259..1267` -> `1268`). -/
private theorem fl_sw_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (s0 : State) :
    let rowA := lay.bBase + i * lay.bStride
    let rowB := lay.bBase + (i - 1) * lay.bStride
    ∀ (rem w : Nat) (s : State),
      (hwr : w + rem = k * FP_L_B) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sw) →
      FPRegs lay s →
      s.getReg .x6 = BitVec.ofNat 64 rowA →
      s.getReg .x7 = BitVec.ofNat 64 rowB →
      s.getReg .x28 = BitVec.ofNat 64 (8 * w) →
      (∀ t < w, rdW s (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) →
      (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * w) → ¬InRange a rowA (rowA + 8 * w) →
        rdW s a = rdW s0 a) →
      ∃ sf : State, GuardedRunsLe regions s sf (9 * rem + 1) (9 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_swd) ∧
        FPRegs lay sf ∧
        (∀ t < k * FP_L_B, rdW sf (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
          rdW sf (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) ∧
        (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + lay.bStride) → ¬InRange a rowA (rowA + lay.bStride) →
          rdW sf a = rdW s0 a) := by
  intro rowA rowB
  have hkN := lay.hkN
  have hstride_eq : lay.bStride = 8 * (k * FP_L_B) := by simp only [FPLayout.bStride]; ring
  have hstride_lt63 : lay.bStride < 2 ^ 63 := by
    rw [hstride_eq]
    have h1 : k * FP_L_B ≤ FP_N * FP_L_W := Nat.mul_le_mul hkN (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega)
    have h2 : FP_N * FP_L_W < 2 ^ 20 * 2 ^ 10 := Nat.mul_lt_mul_of_lt_of_lt p.hN_lt p.hW_lt
    omega
  have hrowB_lt_A : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  have hrowA_ok : BufOk regions rowA (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + i * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : (i + 1) * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      rw [Nat.add_mul, one_mul, hkk] at hmul; omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + i * (k * FP_L_B)) = rowA := by
      dsimp only [rowA]; simp only [FPLayout.bBase, FPLayout.tb, FPLayout.bStride]; ring
    rwa [haddr] at h1
  have hrowB_ok : BufOk regions rowB (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : i * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi.le
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      have h2 : (i - 1) * (k * FP_L_B) + k * FP_L_B = i * (k * FP_L_B) := by
        have := Nat.sub_add_cancel hi1
        calc (i - 1) * (k * FP_L_B) + k * FP_L_B = (i - 1 + 1) * (k * FP_L_B) := by ring
          _ = i * (k * FP_L_B) := by rw [this]
      omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) = rowB := by
      dsimp only [rowB]; simp only [FPLayout.bBase, FPLayout.tb, FPLayout.bStride]; ring
    rwa [haddr] at h1
  intro rem
  induction rem with
  | zero =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hweq : 8 * w = lay.bStride := by rw [hstride_eq]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1259) (target := 1268) (by omega) hpc dec_1259
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx28, hregs.hx27, bv64_bge_true_of_ge (i := 8 * w) (L := lay.bStride) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 1259) (off := 36) (target := 1268) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs,
      fun t ht => by
        rw [rdW_of_mem_eq hm1 _, rdW_of_mem_eq hm1 _]
        exact hsw t (by omega),
      fun a ha hnb hna => by
        rw [rdW_of_mem_eq hm1 _]
        exact hfr a ha (by rwa [hweq]) (by rwa [hweq])⟩
  | succ rem ih =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hw_lt : w < k * FP_L_B := by omega
    have h8w_lt : 8 * w < lay.bStride := by rw [hstride_eq]; omega
    have hwA := hrowA_ok.word hw_lt
    have hwAr := hrowA_ok.toRead.word hw_lt
    have hwB := hrowB_ok.word hw_lt
    have hwBr := hrowB_ok.toRead.word hw_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1259) (target := 1260) (by omega) hpc dec_1259
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hregs.hx27, bv64_bge_false_of_lt h8w_lt hstride_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_add_nat_ex (idx := 1260) (rd := .x29)
      (by omega) hpc1 dec_1260 ((hr1 .x6).trans hx6) ((hr1 .x28).trans hx28) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1261) (addr := rowA + 8 * w) (by omega) hpc2 dec_1261
      (by rw [hx29_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwAr.1 hwAr.2.1 hwAr.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_add_nat_ex (idx := 1262) (rd := .x31)
      (by omega) hpc3 dec_1262
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1263) (addr := rowB + 8 * w) (by omega) hpc4 dec_1263
      (by rw [hx31_4, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwBr.1 hwBr.2.1 hwBr.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 1264) (addr := rowA + 8 * w) (by omega) hpc5 dec_1264
      (by rw [(hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwA.1 hwA.2.1 hwA.2.2
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1265) (addr := rowB + 8 * w) (by omega) hpc6 dec_1265
      (by rw [(hr6 .x31).trans ((hr5 .x31 (by decide)).trans hx31_4),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwB.1 hwB.2.1 hwB.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 1266) (rd := .x28) (off := 8)
      (by omega) hpc7 dec_1266
      ((hr7 .x28).trans ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 1267) (target := 1259) (by omega) hpc8 dec_1267
      (pc_jal_bwd (idx := 1267) (off := 2097120) (target := 1259) (by decide) (by decide) (by omega) (by omega))
    have hregs9 : FPRegs lay s9 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 r).trans ((hr8 r hne.2.2.2.2).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r hne.2.2.2.1).trans
          ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r))))))))) hregs
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
    have hne_AB : rowA + 8 * w ≠ rowB + 8 * w := by omega
    have hmem_other : ∀ a < 2 ^ 64, a ≠ rowA + 8 * w → a ≠ rowB + 8 * w → rdW s9 a = rdW s a := by
      intro a ha hna hnb
      rw [rdW_of_mem_eq hm9_7 _, hfr7 a ha hnb, hfr6 a ha hna, rdW_of_mem_eq hm5_s _]
    have hA_orig : rdW s (rowA + 8 * w) = rdW s0 (rowA + 8 * w) :=
      hfr (rowA + 8 * w) (by have := hrowA_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hB_orig : rdW s (rowB + 8 * w) = rdW s0 (rowB + 8 * w) :=
      hfr (rowB + 8 * w) (by have := hrowB_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hsw_next : ∀ t < w + 1, rdW s9 (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s9 (rowB + 8 * t) = rdW s0 (rowA + 8 * t) := by
      intro t ht
      by_cases htw : t = w
      · subst htw
        constructor
        · rw [rdW_of_mem_eq hm9_7 _, hfr7 (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) hne_AB,
              hwr6, hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))) _, hB_orig]
        · rw [rdW_of_mem_eq hm9_7 _, hwr7,
              (hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans hx30_3)),
              rdW_of_mem_eq (hm2.trans hm1) _, hA_orig]
      · constructor
        · rw [hmem_other (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).1
        · rw [hmem_other (rowB + 8 * t) (by have := hrowB_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).2
    have hfr_next : ∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * (w + 1)) → ¬InRange a rowA (rowA + 8 * (w + 1)) →
        rdW s9 a = rdW s0 a := by
      intro a ha hnb hna
      have hnb1 : ¬InRange a rowB (rowB + 8 * w) := fun h => hnb (by simp only [InRange] at h ⊢; omega)
      have hna1 : ¬InRange a rowA (rowA + 8 * w) := fun h => hna (by simp only [InRange] at h ⊢; omega)
      have hneb : a ≠ rowB + 8 * w := fun h => hnb (by subst h; simp only [InRange]; omega)
      have hnea : a ≠ rowA + 8 * w := fun h => hna (by subst h; simp only [InRange]; omega)
      rw [hmem_other a ha hnea hneb, hfr a ha hnb1 hna1]
    obtain ⟨sf, rf, hpcf, hregsf, hswf, hfrf⟩ := ih (w + 1) s9 (by omega) hpc9 hregs9
      ((hr9 .x6).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6).trans ((hr6 .x6).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))))))
      ((hr9 .x7).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7).trans ((hr6 .x7).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))))
      (by rw [hr9 .x28, hx28_8]; exact congrArg (BitVec.ofNat 64) (by ring))
      hsw_next hfr_next
    have hr_body := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    exact ⟨sf, (hr_body.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hswf, hfrf⟩

/-- Full verified `fl_swap` (`1254..1287` -> `983` `fl_lp`): swaps rows `i` and `i-1`,
decrements `f_i` (or recomputes `D[0]` if `i = 1`), and re-establishes `FPCholeskyInv` at `i' = max 1 (i - 1)`! -/
theorem run_fl_swap {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hsw_cond : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1254))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → lay.muLoadVal s a b = MU a b) :
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    let i' := if i = 1 then 1 else i - 1
    ∃ (sf : State) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cySwap k) (cySwap k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      1 ≤ i' ∧ i' < k ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      SameRowLat B' B ∧
      FPCholeskyInv B' MU D' i' FP_P p.alpha ∧
      (∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2) ∧
      (p.d_swap_den : Int) * lllPhi (gramMat B') < (p.d_swap_num : Int) * lllPhi (gramMat B) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i', getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i' → b < a → lay.muLoadVal sf a b = MU a b) := by
  intro B' i'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hdet' : (Matrix.of B').det ≠ 0 := by
    have hne : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [show B' = rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩ from rfl, det_rowSwap B hne]
    exact neg_ne_zero.mpr inv.hdet
  have hlat' : SameRowLat B' B := (sameRowLat_rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩).symm
  have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2 := rowSqQ_rowSwap_le hi1 hi hrows
  have hphi' : (p.d_swap_den : Int) * lllPhi (gramMat B') < (p.d_swap_num : Int) * lllPhi (gramMat B) :=
    (fp_swap_decreases_phi_and_preserves_max B inv.hdet hi1 hi p.hd_swap_den_pos p.hd_swap_lt.le hsw_cond).1
  -- 1254..1258: rowA = bBase + i * bStride; rowB = rowA - bStride; x28 = 0
  let rowA := lay.bBase + i * lay.bStride
  let rowB := lay.bBase + (i - 1) * lay.bStride
  have hrowB_add : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1254) (addr := lay.sb + 64) (by omega) hpc dec_1254
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 1255) (rd := .x6)
    (by omega) hpc1 dec_1255 (hx5_1.trans h64) ((hr1 .x27 (by decide)).trans hregs.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_add_nat_ex (idx := 1256) (rd := .x6)
    (by omega) hpc2 dec_1256 ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hregs.hx19)) hx6_2 (by decide)
  have hrowA_lt64 : rowA < 2 ^ 64 := by
    have h1 : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi.le
    have h2 : lay.btmpBase ≤ lay.sbEnd := by
      simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
    have h3 := lay.sbEnd_lt_pow64
    dsimp only [rowA]; simp only [FPLayout.btmpBase] at h2; omega
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_sub_nat_ex (idx := 1257) (rd := .x7)
    (by omega) hpc3 dec_1257 hx6_3
    ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))
    (by dsimp only [rowA] at hrowB_add; omega) hrowA_lt64 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (idx := 1258) (rd := .x28) (rd_nat := 0)
    (by omega) hpc4 dec_1258 (by decide) (by decide) (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hregs5 : FPRegs lay s5 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 rowB := by
    rw [hr5 .x7 (by decide), hx7_4]
    exact congrArg (BitVec.ofNat 64) (Nat.sub_eq_of_eq_add hrowB_add.symm)
  obtain ⟨s6, r6, hpc6, hregs6, hsw6, hfr6⟩ := fl_sw_loop lay p hi1 hi s5 (k * FP_L_B) 0 s5 (by omega)
    hpc5 hregs5 ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)) hx7_5 hx28_5
    (fun _ ht => by omega) (fun _ _ _ _ => rfl)
  have hmem6_s : MemExcept s s6 (fun a => InRange a lay.bBase lay.btmpBase) :=
    (MemExcept.of_mem_eq hm5_s _).trans (fun a ha hnot => hfr6 a ha
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowB := by dsimp only [rowB]; omega
        have hhi : rowB + lay.bStride ≤ lay.btmpBase := by
          rw [hrowB_add]; dsimp only [rowA]; simp only [FPLayout.btmpBase]
          have : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi.le
          omega
        omega))
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowA := by dsimp only [rowA]; omega
        have hhi : rowA + lay.bStride ≤ lay.btmpBase := by
          dsimp only [rowA]; simp only [FPLayout.btmpBase]
          have : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at this; omega
        omega)))
  have hB_s6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro r c hr hc
    have hlo_c : c * FP_L_B + FP_L_B ≤ k * FP_L_B := by
      have := Nat.mul_le_mul_right FP_L_B hc; rw [Nat.succ_mul] at this; omega
    have hstride_eq : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
    by_cases hri : r = i
    · subst hri
      have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr (r - 1) c) FP_L_B := by
        apply getS_of_rdW_eq'; intro t ht
        have haddrA : lay.bAddr r c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
          dsimp only [rowA]; simp only [FPLayout.bAddr]; ring
        have haddrB : lay.bAddr (r - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
          dsimp only [rowB]; simp only [FPLayout.bAddr]; ring
        rw [haddrA, haddrB, (hsw6 (c * FP_L_B + t) (by omega)).1, rdW_of_mem_eq hm5_s _]
      rw [h1, hB_mem (r - 1) c (by omega) hc]
      dsimp only [B', rowSwap]; simp
    · by_cases hrim1 : r = i - 1
      · subst hrim1
        have h1 : getS s6 (lay.bAddr (i - 1) c) FP_L_B = getS s (lay.bAddr i c) FP_L_B := by
          apply getS_of_rdW_eq'; intro t ht
          have haddrA : lay.bAddr i c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
            dsimp only [rowA]; simp only [FPLayout.bAddr]; ring
          have haddrB : lay.bAddr (i - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
            dsimp only [rowB]; simp only [FPLayout.bAddr]; ring
          rw [haddrB, haddrA, (hsw6 (c * FP_L_B + t) (by omega)).2, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem i c hi hc]
        dsimp only [B', rowSwap]; simp
      · have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr r c) FP_L_B := by
          apply getS_congr; intro t ht
          have hlt64 : lay.bAddr r c + 8 * t < 2 ^ 64 := by have := (lay.bAddr_ok hr hc).lt_pow64; omega
          have hnb : ¬InRange (lay.bAddr r c + 8 * t) rowB (rowB + lay.bStride) := by
            intro h; simp only [InRange, FPLayout.bAddr] at h; dsimp only [rowB] at h
            by_cases hlt : r < i - 1
            · have hle : (r + 1) * lay.bStride ≤ (i - 1) * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : i * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              have hi_eq : i * lay.bStride = (i - 1) * lay.bStride + lay.bStride := by
                have := Nat.sub_add_cancel hi1
                calc i * lay.bStride = (i - 1 + 1) * lay.bStride := by rw [this]
                  _ = (i - 1) * lay.bStride + lay.bStride := by ring
              omega
          have hna : ¬InRange (lay.bAddr r c + 8 * t) rowA (rowA + lay.bStride) := by
            intro h; simp only [InRange, FPLayout.bAddr] at h; dsimp only [rowA] at h
            by_cases hlt : r < i
            · have hle : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hge; omega
          rw [hfr6 _ hlt64 hnb hna, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem r c hr hc]
        dsimp only [B', rowSwap]
        have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h64_6 : rdW s6 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem6_s (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h64]
  have htone_6 : getS s6 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
      (fun t ht => by simp only [InRange, FPLayout.slot, FPLayout.bBase]; omega), htone]
  -- 1268..1270: LD x5, 64(x21); LI x6, 1; BEQ x5, x6, fl_sw1 (1274)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1268) (addr := lay.sb + 64) (by omega) hpc6 dec_1268
    (by rw [hregs6.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (idx := 1269) (rd := .x6) (rd_nat := 1)
    (by omega) hpc7 dec_1269 (by decide) (by decide) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 i := (hr8 .x5 (by decide)).trans (hx5_7.trans h64_6)
  have hm8_6 : s8.mem = s6.mem := hm8.trans hm7
  have hregs8 : FPRegs lay s8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2).trans (hr7 r hne.1)) hregs6
  have hr_pre := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo ((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8))
  by_cases hi_eq1 : i = 1
  · -- Branch i = 1: BEQ taken -> 1274..1287: recompute D[0] = gram(0, 0) * 2^P; J fl_lp (983)
    have hi'_eq : i' = 1 := by dsimp only [i']; simp [hi_eq1]
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 1270) (target := 1274) (by omega) hpc8 dec_1270
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hi_eq1, hpc8]
        simp only [beq_self_eq_true, ite_true]
        exact congrArg (s8.setPC) (pc_branch_fwd (idx := 1270) (off := 16) (target := 1274) (by decide) (by omega)))
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_li_nat_ex (idx := 1274) (rd := .x10) (rd_nat := 0)
      (by omega) hpca1 dec_1274 (by decide) (by decide) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 1275) (rd := .x11) (rd_nat := 0)
      (by omega) hpca2 dec_1275 (by decide) (by decide) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3)
      (idx := 1276) (target := 792) (rd := .x1) (by omega) hpca3 dec_1276
      (pc_jal_bwd (idx := 1276) (off := 2095216) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hma4_s6 : a4.mem = s6.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans hm8_6)))
    have hregs_a4 : FPRegs lay a4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r hne.2.2).trans ((hra3 r hne.2.1).trans ((hra2 r hne.1).trans (hra1 r)))) hregs8
    obtain ⟨a5, ra5, hpca5, hregs_a5, hmem_a5, hgram_a5⟩ := run_fp_gram_dot lay B' (ra := 0) (rb := 0) (ret := 1277)
      (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows') (p.gram_sum_fit_k hkN) hpca4 hx1_a4
      ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
      ((hra4 .x11 (by decide)).trans hx11_a3) hregs_a4
      (fun r c hr hc => by rw [getS_of_mem_eq hma4_s6 _ _]; exact hB_s6 r c hr hc)
    -- 1277..1279: bi_zero(dAddr 0, FP_P_WORDS)
    obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_addi_nat_ex (idx := 1277) (rd := .x10) (off := 0)
      (by omega) hpca5 dec_1277 hregs_a5.hx23 (by decide) (by decide) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_li_nat_ex (idx := 1278) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hpca6 dec_1278 (by decide) (by decide) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7)
      (idx := 1279) (target := 91) (rd := .x1) (by omega) hpca7 dec_1279
      (pc_jal_bwd (idx := 1279) (off := 2092400) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
    have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
      simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    have hregs_a8 : FPRegs lay a8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra8 r hne.2.2).trans ((hra7 r hne.2.1).trans (hra6 r hne.1))) hregs_a5
    obtain ⟨a9, ra9, hpca9, hreg_a9, hmem_a9, hzero_a9⟩ := run_bi_zero (regions := regions) (s := a8)
      (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 1280) hd0_lo_ok
      (by have := p.hW_lt; omega) (by omega) hpca8 hx1_a8
      (((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)).trans (by simp [FPLayout.dAddr]))
      ((hra8 .x11 (by decide)).trans hx11_a7)
    have hregs_a9 : FPRegs lay a9 := FPRegs.of_leaf hreg_a9 hregs_a8
    have hma8_a5 : a8.mem = a5.mem := hma8.trans (hma7.trans hma6)
    -- 1280..1286: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_li_nat_ex (idx := 1280) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpca9 dec_1280 (by decide) (by decide) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_add_nat_ex (idx := 1281) (rd := .x10)
      (by omega) hpcb1 dec_1281 ((hrb1 .x23 (by decide)).trans hregs_a9.hx23) hx5_b1 (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_li_nat_ex (idx := 1282) (rd := .x11) (rd_nat := 15)
      (by omega) hpcb2 dec_1282 (by decide) (by decide) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_mul_nat_ex (idx := 1283) (rd := .x11)
      (by omega) hpcb3 dec_1283 hx11_b3
      ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hregs_a9.hx18))) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_add_nat_ex (idx := 1284) (rd := .x11)
      (by omega) hpcb4 dec_1284
      ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hregs_a9.hx22)))) hx11_b4 (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_li_nat_ex (idx := 1285) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpcb5 dec_1285 (by decide) (by decide) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6)
      (idx := 1286) (target := 99) (rd := .x1) (by omega) hpcb6 dec_1286
      (pc_jal_bwd (idx := 1286) (off := 2092404) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmb7_a9 : b7.mem = a9.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))
    have hregs_b7 : FPRegs lay b7 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrb7 r hne.2.2.2.2).trans ((hrb6 r hne.2.2.2.1).trans ((hrb5 r hne.2.2.1).trans
          ((hrb4 r hne.2.2.1).trans ((hrb3 r hne.2.2.1).trans ((hrb2 r hne.2.1).trans (hrb1 r hne.1))))))) hregs_a9
    have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
    have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
    have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
      simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
    obtain ⟨b8, rb8, hpcb8, hreg_b8, hmem_b8, hcp_b8⟩ := run_bi_copy (regions := regions) (s := b7)
      (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 1287)
      hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcb7 hx1_b7
      (((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans hx10_b2))))).trans (by simp [FPLayout.dAddr]))
      ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans hx11_b5))
      ((hrb7 .x12 (by decide)).trans hx12_b6)
    have hregs_b8 : FPRegs lay b8 := FPRegs.of_leaf hreg_b8 hregs_b7
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := b8)
      (idx := 1287) (target := 983) (by omega) hpcb8 dec_1287
      (pc_jal_bwd (idx := 1287) (off := 2095936) (target := 983) (by decide) (by decide) (by omega) (by omega))
    have hd0_val : getS sf (lay.dAddr 0) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
      have hlo : getU b8 (lay.dAddr 0) FP_P_WORDS = 0 := by
        rw [hmem_b8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
            getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hmb7_a9 _, hzero_a9]
      have hsf_b7 : getS b7 (lay.slot 15) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [getS_of_mem_eq hmb7_a9 _ _,
            hmem_a9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)),
            getS_of_mem_eq hma8_a5 _ _, hgram_a5]
      have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
          gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h1 := p.gramMat_abs_le hrows' ⟨0, by omega⟩ ⟨0, by omega⟩
        have h2 : |(gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          have h3 : (k : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
            unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
          exact lt_of_le_of_lt h1 h3
        have hI := int_abs_lt_pow2_of_rat' h2
        exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
      have hhi : getS b8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [hcp_b8.2, ← hsf_b7]
        exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_b7]; exact hg_fit.1) (by rw [hsf_b7]; exact hg_fit.2)
      rw [getS_of_mem_eq hmf _ _, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
    have hmem_s6_sf : MemExcept s6 sf (fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
      let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
      have h1 : MemExcept a4 a5 P1 := hmem_a5.mono fun _ h => Or.inl h
      have h2 : MemExcept a8 a9 P1 := (MemExcept.of_memOnlyIn_range hmem_a9).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      have h3 : MemExcept b7 b8 P1 := (MemExcept.of_memOnlyIn_range hmem_b8).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      exact (((MemExcept.of_mem_eq hma4_s6 _).trans h1).trans ((MemExcept.of_mem_eq hma8_a5 _).trans h2)).trans
        (((MemExcept.of_mem_eq hmb7_a9 _).trans h3).trans (MemExcept.of_mem_eq hmf _))
    have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
      (hmem6_s.mono fun a h => by
        right; right; right
        simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by
          rcases h with h | h
          · exact fpGramMod_to_fpllpLoopMod lay h
          · right; right; right
            have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
    let D' : Nat → Int := fun a => if a = 0 then gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P else D a
    have hinv' : FPCholeskyInv B' MU D' 1 FP_P p.alpha := {
      hi := by omega
      hdet := hdet'
      halpha_ge := inv.halpha_ge
      halpha_le := inv.halpha_le
      hP_big := inv.hP_big
      hP_tight := inv.hP_tight
      hmu := fun _ _ ha hb => by omega
      hlov := fun _ ha => by omega
      hD_err := fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0
        have hgs0 : gsSqQ B' 0 (by omega) = (gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
          rw [← gsR_self B' hdet' (by omega), gsR_eq_cholesky B' (by omega) (by omega)]
          simp
        dsimp only [D']; simp only [ite_true]
        push_cast
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0, sub_self, abs_zero, ← hgs0]
        have h0 := (bStar_props B' hdet' 0 (by omega)).2.1.le
        exact mul_nonneg (by positivity) h0
      hMU_err := fun _ _ ha hb => by omega }
    have hr_a := ((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo ra5
    have hr_a2 := (((GuardedRunsLe.of_exact ra6).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo ra9
    have hr_b := (((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo (GuardedRunsLe.of_exact rb7)).thenDo rb8 |>.thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D', (((hr_pre.thenDo hr_a).thenDo hr_a2).thenDo hr_b).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, FPRegs.of_sregs (fun r _ => hrf r) hregs_b8, hmem_all,
      by omega, by omega,
      by rw [hi'_eq, hmem_s6_sf (lay.sb + 64) (by omega) (fun h => by
            rcases h with h | h
            · exact not_fpLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega), h64_6, hi_eq1],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht h => by
            rcases h with h | h
            · exact not_fpLovMod_tone lay ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
          rcases h with h | h
          · exact not_fpLovMod_bAddr lay hr hc ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
          · have hrc : r * k + c + 1 ≤ k * k := by
              have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r c + 8 * t < lay.dBase := by
              have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                simp only [FPLayout.bAddr, FPLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
              simp only [FPLayout.dBase]; omega
            simp only [InRange, FPLayout.dAddr] at h; omega), hB_s6 r c hr hc],
      fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; dsimp only [D']; simp only [ite_true]; exact hd0_val,
      fun a b ha hb => by omega⟩
  · -- Branch i > 1: BEQ not taken -> 1271..1273: f_i := i - 1; J fl_lp (983)
    have hi'_eq : i' = i - 1 := by dsimp only [i']; simp [hi_eq1]
    have hne_bv : (BitVec.ofNat 64 i == BitVec.ofNat 64 1) = false := by
      cases h : (BitVec.ofNat 64 i == BitVec.ofNat 64 1)
      · rfl
      · exfalso
        have heq := eq_of_beq h
        have hv := congrArg BitVec.toNat heq
        rw [bv64_toNat_eq (by have := p.hN_lt; omega), bv64_toNat_eq (by decide)] at hv; omega
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 1270) (target := 1271) (by omega) hpc8 dec_1270
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hne_bv, hpc8, pc_add4]; rfl)
    obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_addi_neg1_ex (idx := 1271) (rd := .x5)
      (by omega) hpca1 dec_1271 ((hra1 .x5).trans hx5_8) (by omega) (by have := p.hN_lt; omega) (by decide)
    obtain ⟨a3, ra3, hpca3, hwr_a3, hfr_a3, hra3⟩ := step_sd_ex (regions := regions) (s := a2)
      (idx := 1272) (addr := lay.sb + 64) (by omega) hpca2 dec_1272
      (by rw [(hra2 .x21 (by decide)).trans ((hra1 .x21).trans hregs8.hx21),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := a3)
      (idx := 1273) (target := 983) (by omega) hpca3 dec_1273
      (pc_jal_bwd (idx := 1273) (off := 2095992) (target := 983) (by decide) (by decide) (by omega) (by omega))
    have hmem_s6_sf : MemExcept s6 sf (fun a => a = lay.sb + 64) :=
      ((MemExcept.of_mem_eq (hma2.trans (hma1.trans hm8_6)) _).trans
        (fun a ha hnot => hfr_a3 a ha hnot)).trans (MemExcept.of_mem_eq hmf _)
    have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
      (hmem6_s.mono fun a h => by
        right; right; right
        simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by left; exact h)
    have hinv' : FPCholeskyInv B' MU D (i - 1) FP_P p.alpha :=
      fpCholeskyInv_of_prefix_eq inv (by omega) hdet' (fun a ha => by
        funext c; dsimp only [B', rowSwap]
        have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2])
    have hr_tail := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D, (hr_pre.thenDo hr_tail).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrf r).trans ((hra3 r).trans ((hra2 r hne5).trans (hra1 r)))) hregs8,
      hmem_all, by omega, by omega,
      by rw [hi'_eq, rdW_of_mem_eq hmf _, hwr_a3, hx5_a2],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), hB_s6 r c hr hc],
      fun a ha => by
        rw [hmem_s6_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.dAddr, FPLayout.dBase]; omega),
            hD_mem a (by omega)],
      fun a b ha hb => by
        rw [lay.muLoadVal_eq_of_getS (hmem_s6_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
              have hhi := lay.muAddr_hi (by omega) hb
              have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
              omega)),
            lay.muLoadVal_eq_of_getS (hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
              have hhi := lay.muAddr_hi (by omega) hb
              have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
              simp only [InRange, FPLayout.bBase, FPLayout.tb, FPLayout.bStride] at hhi hw8 ⊢
              omega))]
        exact hMU_mem a b (by omega) hb⟩


-- =====================================================================
-- 5. Verified `fl_pass` (`1288..1318` -> `983` `fl_lp`)
-- =====================================================================

/-- Copy/shift loop `fl_cmu` (`1290..1308` -> `1309`): writes graded MU storage into `MU[i][0..i-1]`. -/
private theorem fl_cmu_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (MU_row : Nat → Int) {i : Nat} (hi1 : 1 ≤ i) (hi : i < k) (hi_lt : i + 1 < k)
    (hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU)) :
    ∀ (rem j : Nat) (s : State),
      (hjr : j + rem = i) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmu) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 j →
      (∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) →
      (∀ t < j, getS s (lay.muAddr i t) (muWidth t) = lay.muStoreVal t (MU_row t)) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (25 + cyMuStoreShr1 FP_L_MU) + 3) (rem * (25 + cyMuStoreShr1 FP_L_MU) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmud) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) ∧
        (∀ t < i, getS sf (lay.muAddr i t) (muWidth t) = lay.muStoreVal t (MU_row t)) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hi_lt63 : i < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hMU_pos : 0 < FP_L_MU := by have := p.hP_words_pos; have := p.hP_le_LMU; omega
  have hMU_le_W : FP_L_MU ≤ FP_L_W := p.hLMU_le_W
  have hmax : max FP_L_W FP_L_MU = FP_L_W := Nat.max_eq_left hMU_le_W
  intro rem
  induction rem with
  | zero =>
    intro j s hjr hpc hregs h64 h80 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1290) (addr := lay.sb + 80) (by omega) hpc dec_1290
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1291) (addr := lay.sb + 64) (by omega) hpc1 dec_1291
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1292) (target := 1309) (by omega) hpc2 dec_1292
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2, rdW_of_mem_eq hm1 _, h64,
          bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 1292) (off := 68) (target := 1309) (by decide) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs lay s3 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, MemExcept.of_mem_eq hm3_s _,
      fun t ht => by rw [getS_of_mem_eq hm3_s _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro j s hjr hpc hregs h64 h80 hMUr hdone
    have hji : j < i := by omega
    have hmu_ok := lay.muAddr_ok hi_lt hji
    have hmur_ok := (lay.muRowAddr_ok (by omega : j < k)).toRead
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1290) (addr := lay.sb + 80) (by omega) hpc dec_1290
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1291) (addr := lay.sb + 64) (by omega) hpc1 dec_1291
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 j := (hr2 .x5 (by decide)).trans (hx5_1.trans h80)
    have hx6_2' : s2.getReg .x6 = BitVec.ofNat 64 i := hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1292) (target := 1293) (by omega) hpc2 dec_1292
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2, hx6_2', bv64_bge_false_of_lt hji hi_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 1293) (rd := .x7)
      (by omega) hpc3 dec_1293 ((hr3 .x6).trans hx6_2') hi1 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 1294) (rd := .x7)
      (by omega) hpc4 dec_1294 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans hx6_2')) hx7_4 (by decide)
    have hprod_lt64 : i * (i - 1) < 2 ^ 64 := by
      have h1 : i < 2 ^ 20 := by have := lay.hkN; have := p.hN_lt; omega
      have : i * (i - 1) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 1295) (rd := .x7)
      (by omega) hpc5 dec_1295 hx7_5 hprod_lt64 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 1296) (rd := .x7)
      (by omega) hpc6 dec_1296 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 1297) (rd := .x10) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_1297 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 1298) (rd := .x7)
      (by omega) hpc8 dec_1298 ((hr8 .x7 (by decide)).trans hx7_7) hx10_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 1299) (rd := .x10)
      (by omega) hpc9 dec_1299
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_mul_nat_ex (idx := 1300) (rd := .x28)
      (by omega) hpc10 dec_1300
      ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2))))))))
      ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 1301) (rd := .x11)
      (by omega) hpc11 dec_1301
      ((hr11 .x25 (by decide)).trans ((hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hregs.hx25)))))))))))
      hx28_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_li_nat_ex (idx := 1302) (rd := .x12) (rd_nat := FP_L_W)
      (by omega) hpc12 dec_1302 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (idx := 1303) (rd := .x13) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_1303 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 1304) (target := 77) (rd := .x1) (by omega) hpc14 dec_1304
      (pc_jal_bwd (idx := 1304) (off := 2092244) (target := 77) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))
    have hregs15 : FPRegs lay s15 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr15 r hne.2.2.2.2.2.2.2.2).trans ((hr14 r hne.2.2.2.2.2.2.1).trans ((hr13 r hne.2.2.2.2.2.1).trans
          ((hr12 r hne.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans
            ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))))))))))))) hregs
    have hmur_hi : lay.muAddr i j + 8 * muWidth j ≤ lay.muRowAddr j := by
      have hhi := lay.muAddr_hi hi_lt hji
      simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hhi ⊢
      omega
    have hx11_s15 : s15.getReg .x11 = BitVec.ofNat 64 (lay.muRowAddr j) :=
      (((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12))).trans (by simp [FPLayout.muRowAddr]))
    have hx5_s15 : s15.getReg .x5 = BitVec.ofNat 64 j :=
      (hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans
      ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
      ((hr3 .x5).trans hx5_2))))))))))))
    have hx6_s15 : s15.getReg .x6 = BitVec.ofNat 64 i :=
      (hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans
      ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans
      ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
      ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
      ((hr3 .x6).trans hx6_2'))))))))))))
    have hx26_s15 : s15.getReg .x26 = BitVec.ofNat 64 lay.muLo :=
      (hr15 .x26 (by decide)).trans ((hr14 .x26 (by decide)).trans ((hr13 .x26 (by decide)).trans
      ((hr12 .x26 (by decide)).trans ((hr11 .x26 (by decide)).trans ((hr10 .x26 (by decide)).trans
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans
      ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans
      ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))))))))))))
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, hshr16⟩ := run_mu_store_shr1 (regions := regions) (s := s15)
      (lay := lay) (a := i) (b := j) (src := lay.muRowAddr j) (ret := 1305)
      hmu_ok hmur_ok (Or.inl hmur_hi) (by decide)
      hi_lt hji hpc15 hx1_15 hx11_s15 hx5_s15 hx6_s15 hx26_s15
      (by
        have hsrc : getS s15 (lay.muRowAddr j) FP_L_W = MU_row j := by
          rw [getS_of_mem_eq hm15_s _ _]; exact hMUr j hji
        rw [hsrc]; exact (hMU_fit j hji).1)
      (by
        have hsrc : getS s15 (lay.muRowAddr j) FP_L_W = MU_row j := by
          rw [getS_of_mem_eq hm15_s _ _]; exact hMUr j hji
        rw [hsrc]; exact (hMU_fit j hji).2)
    have hregs16 : FPRegs lay s16 :=
      FPRegs.of_sregs (fun r hr => by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hreg16 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)) hregs15
    have hmu_val16 : getS s16 (lay.muAddr i j) (muWidth j) = lay.muStoreVal j (MU_row j) := by
      rw [hshr16, getS_of_mem_eq hm15_s _ _, hMUr j hji]
    -- 1305..1308: f_j := j + 1; J fl_cmu (1290)
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 1305) (addr := lay.sb + 80) (by omega) hpc16 dec_1305
      (by rw [hregs16.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_16 : rdW s16 (lay.sb + 80) = BitVec.ofNat 64 j := by
      have hhi := lay.muAddr_hi hi_lt hji
      rw [hmem16.rdW_eq (by omega) (Or.inr (by omega)),
          rdW_of_mem_eq hm15_s _, h80]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (idx := 1306) (rd := .x5) (off := 1)
      (by omega) hpc17 dec_1306 (hx5_17.trans h80_16) (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (regions := regions) (s := s18)
      (idx := 1307) (addr := lay.sb + 80) (by omega) hpc18 dec_1307
      (by rw [(hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans hregs16.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_j_ex (regions := regions) (s := s19)
      (idx := 1308) (target := 1290) (by omega) hpc19 dec_1308
      (pc_jal_bwd (idx := 1308) (off := 2097080) (target := 1290) (by decide) (by decide) (by omega) (by omega))
    have hregs20 : FPRegs lay s20 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr20 r).trans ((hr19 r).trans ((hr18 r hne5).trans (hr17 r hne5)))) hregs16
    have hmem_step : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) := by
      have h1 : MemExcept s s16 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        (MemExcept.of_mem_eq hm15_s _).trans ((MemExcept.of_memOnlyIn_range hmem16).mono fun a ha => by
          right; simp only [InRange] at ha ⊢
          rw [lay.muAddr_succ]
          exact ha)
      have h2 : MemExcept s16 s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        ((MemExcept.of_mem_eq (hm18.trans hm17) _).trans
          (fun a halt hnot => hfr19 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm20 _)
      exact h1.trans h2
    have hmu_val20 : getS s20 (lay.muAddr i j) (muWidth j) = lay.muStoreVal j (MU_row j) := by
      have h1 : getS s20 (lay.muAddr i j) (muWidth j) = getS s16 (lay.muAddr i j) (muWidth j) := by
        apply getS_congr; intro w hw
        rw [rdW_of_mem_eq hm20 _, hfr19 (lay.muAddr i j + 8 * w) (by have := hmu_ok.lt_pow64; omega)
          (by
            have hhi := lay.muAddr_hi hi_lt hji
            have hw8 : 8 * w < 8 * muWidth j := Nat.mul_lt_mul_of_pos_left hw (by decide)
            omega),
          rdW_of_mem_eq (hm18.trans hm17) _]
      rw [h1, hmu_val16]
    have hmem_step_wide : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange] at ha ⊢
          have hle : lay.muAddr i (j + 1) ≤ lay.muAddr i i := lay.muAddr_mono_b (by omega)
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (j + 1) s20 (by omega) hpc20 hregs20
      (by
        have hhi := lay.muAddr_le_sb hi_lt (by omega : j + 1 ≤ i)
        rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange] at hhi ⊢; omega), h64])
      (by rw [rdW_of_mem_eq hm20 _, hwr19, hx5_18])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h | h
          · simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · have h1 : (t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            have hup := lay.muAddr_le_sb hi_lt (by omega : j + 1 ≤ i)
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.muRowAddr, FPLayout.muAddr, FPLayout.muLo,
              FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
              FPLayout.bBase, FPLayout.tb] at h hup
            omega)]
        exact hMUr t ht)
      (fun t ht => by
        by_cases htj : t = j
        · subst htj; exact hmu_val20
        · have h_tj : t < j := by omega
          rw [hmem_step.getS_eq (lay.muAddr_ok hi_lt (by omega : t < i)).lt_pow64 (fun w hw h => by
            have hhi := lay.muAddr_hi hi_lt (by omega : t < i)
            have hw8 : 8 * w < 8 * muWidth t := Nat.mul_lt_mul_of_pos_left hw (by decide)
            rcases h with h | h
            · omega
            · simp only [InRange] at h
              have hstep : lay.muAddr i t + 8 * w < lay.muAddr i (t + 1) := by
                rw [lay.muAddr_succ]; omega
              have hle : lay.muAddr i (t + 1) ≤ lay.muAddr i j := lay.muAddr_mono_b (by omega)
              omega)]
          exact hdone t h_tj)
    have hr1_15 := ((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)
    have hr17_20 := (((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)
    have hr_body := (hr1_15.thenDo r16).thenDo hr17_20
    refine ⟨sf, (hr_body.thenDo rf).mono (by unfold cyMuStoreShr1 FP_L_MU; omega) (by unfold cyMuStoreShr1 FP_L_MU; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange] at ha ⊢
          have hle : lay.muAddr i j ≤ lay.muAddr i (j + 1) := lay.muAddr_mono_b (by omega)
          omega),
      hdonef⟩

set_option maxHeartbeats 4000000 in
/-- Full verified `fl_pass` (`1288..1318` -> `983` `fl_lp`): stores `MU[i][0..i-1]`, copies `R[i] -> D[i]`,
advances `i -> i + 1`, and extends `FPCholeskyInv` to `i + 1`! -/
private theorem run_fl_pass_nonfinal {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k) (hi_lt : i + 1 < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50001 / 100000)
    (hlov_i : gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → lay.muLoadVal s a b = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then 2 * (MU_row b / (2 : Int) ^ (1 + muShift b)) * (2 : Int) ^ muShift b else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPass k) (cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i + 1 → a + 1 < k → b < a → lay.muLoadVal sf a b = MU' a b) := by
  intro MU' D'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU) := by
    intro t ht
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have h8 : (311 / 100 : ℚ) ^ t ≤ (311 / 100 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : 152 * ((311 / 100 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [← mul_div_assoc, div_le_iff₀ hP_pos]; linarith [p.hP_big]
    have hq : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| < 1 := by
      have h1 := hMUr_err t ht
      have h2 := hmu_i t ht
      have htri := abs_sub_abs_le_abs_sub ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B i t hi (by omega))
      linarith
    have hpm : (2 : ℚ) ^ (64 * FP_L_MU) = (2 : ℚ) ^ FP_P := by
      have hE : 64 * FP_L_MU = FP_P := by unfold FP_P FP_L_MU; decide
      rw [hE]
    have hlt : |(MU_row t : ℚ)| < (2 : ℚ) ^ (64 * FP_L_MU) := by
      rw [abs_div, abs_of_pos hP_pos, div_lt_one hP_pos] at hq
      rw [hpm]; linarith
    have hI := int_abs_lt_pow2_of_rat' hlt
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  -- Non-final path: 1288 JAL x0,51; 51 LD x5,64(x21); 52 ADDI x6,x8,-1;
  -- 53 BNE x5,x6,+8 (taken -> 55); 55 ADDI x5,x0,0; 56 JAL x0,1289;
  -- 1289 SD x5,80(x21).
  obtain ⟨u1, r1, hpc_u1, hm_u1, hret1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 1288) (target := 51) (by omega) hpc dec_1288
    (pc_jal_bwd (idx := 1288) (off := 2092204) (target := 51) (by decide) (by decide) (by omega) (by omega))
  obtain ⟨u2, r51, hpc_u2, hm_u2, hx5_u2raw, hret2⟩ := step_ld_ex (regions := regions) (s := u1)
    (idx := 51) (rd := .x5) (rs1 := .x21) (off := 64) (addr := lay.sb + 64)
    (by omega) hpc_u1 dec_51
    (by rw [hret1 .x21, hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have hx5_u2 : u2.getReg .x5 = BitVec.ofNat 64 i := by
    rw [hx5_u2raw, rdW_of_mem_eq hm_u1 _, h64]
  obtain ⟨u3, r52, hpc_u3, hm_u3, hx6_u3, hret3⟩ := step_addi_neg1_ex (regions := regions) (idx := 52) (rd := .x6) (rs1 := .x8)
    (by omega) hpc_u2 dec_52
    ((hret2 .x8 (by decide)).trans ((hret1 .x8).trans hregs.hx8))
    (by have := lay.hk1; omega) (by have := p.hN_lt; have := lay.hkN; omega) (by decide)
  obtain ⟨u4, r53, hpc_u4, hm_u4, hret4⟩ := step_br_ex (regions := regions) (s := u3)
    (idx := 53) (target := 55) (by omega) hpc_u3 dec_53
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      have hx5_u3 : u3.getReg .x5 = BitVec.ofNat 64 i := (hret3 .x5 (by decide)).trans hx5_u2
      rw [hx5_u3, hx6_u3]
      have hne : ¬ BitVec.ofNat 64 i = BitVec.ofNat 64 (k - 1) := by
        intro h
        have h2 := congrArg BitVec.toNat h
        have hi64 : i < 2 ^ 64 := by have := lay.hkN; have := p.hN_lt; omega
        have hk64 : k - 1 < 2 ^ 64 := by have := lay.hkN; have := p.hN_lt; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hk64] at h2
        omega
      simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, hpc_u3]
      exact congrArg (u3.setPC) (pc_branch_fwd (idx := 53) (off := 8) (target := 55) (by decide) (by decide)))
  obtain ⟨u5, r55, hpc_u5, hm_u5, hx5_u5, hret5⟩ := step_li_nat_ex (regions := regions) (s := u4) (idx := 55) (rd := .x5) (rd_nat := 0)
    (by omega) hpc_u4 dec_55 (by decide) (by decide) (by decide)
  obtain ⟨u6, r56, hpc_u6, hm_u6, hret6⟩ := step_j_ex (regions := regions) (s := u5)
    (idx := 56) (target := 1289) (by omega) hpc_u5 dec_56
    (pc_jal_fwd (idx := 56) (off := 4932) (target := 1289) (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := u6)
    (idx := 1289) (addr := lay.sb + 80) (by omega) hpc_u6 dec_1289
    (by rw [hret6 .x21, (hret5 .x21 (by decide)).trans ((hret4 .x21).trans ((hret3 .x21 (by decide)).trans
          ((hret2 .x21 (by decide)).trans (hret1 .x21)))),
        hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hx5_zero : u6.getReg .x5 = BitVec.ofNat 64 0 := (hret6 .x5).trans hx5_u5
  have hm_pre : u6.mem = s.mem := hm_u6.trans (hm_u5.trans (hm_u4.trans (hm_u3.trans (hm_u2.trans hm_u1))))
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans ((hret6 r).trans ((hret5 r hne5).trans ((hret4 r).trans
        ((hret3 r hne6).trans ((hret2 r hne5).trans (hret1 r))))))) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm_pre _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hMU_i3⟩ := fl_cmu_loop lay p MU_row hi1 hi hi_lt hMU_fit i 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
    (hwr2.trans hx5_zero)
    (fun t ht => by
      rw [hmem2.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
      exact hMUr_mem t ht)
    (fun t ht => by omega)
  have hmem3_s : MemExcept s s3 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem2.mono fun _ h => Or.inl h).trans hmem3
  -- 1309..1314: bi_copy(dAddr i, rAddr i, FP_L_W)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1309) (addr := lay.sb + 64) (by omega) hpc3 dec_1309
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_3 : rdW s3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem3_s (lay.sb + 64) (by omega) (by
      intro h
      rcases h with h | h
      · omega
      · simp only [InRange] at h
        have hle := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
        omega), h64]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4) (idx := 1310) (rd := .x5)
    (by omega) hpc4 dec_1310 (hx5_4.trans h64_3) ((hr4 .x18 (by decide)).trans hregs3.hx18) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5) (idx := 1311) (rd := .x10)
    (by omega) hpc5 dec_1311 ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans hregs3.hx23)) hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6) (idx := 1312) (rd := .x11)
    (by omega) hpc6 dec_1312 ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans hregs3.hx24)))
    ((hr6 .x5 (by decide)).trans hx5_5) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7) (idx := 1313) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_1313
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hregs3.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1314) (target := 99) (rd := .x1) (by omega) hpc8 dec_1314
    (pc_jal_bwd (idx := 1314) (off := 2092292) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm9_3 : s9.mem = s3.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))
  have hregs9 : FPRegs lay s9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans
        ((hr6 r hne.2.1).trans ((hr5 r hne.1).trans (hr4 r hne.1)))))) hregs3
  have hdi_ok := lay.dAddr_ok hi
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hri_lt_di : lay.rAddr i + 8 * FP_L_W ≤ lay.dAddr i := by
    have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rAddr, FPLayout.dBase, FPLayout.rBase]; omega
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hcp10⟩ := run_bi_copy (regions := regions) (s := s9)
    (dst := lay.dAddr i) (src := lay.rAddr i) (L := FP_L_W) (ret := 1315)
    hdi_ok hri_ok (Or.inr (Or.inr hri_lt_di)) (by have := p.hW_lt; omega) (by omega) hpc9 hx1_9
    (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6))).trans (by simp [FPLayout.dAddr]))
    (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)).trans (by simp [FPLayout.rAddr]))
    ((hr9 .x12 (by decide)).trans (by simpa using hx12_8))
  have hregs10 : FPRegs lay s10 := FPRegs.of_leaf hreg10 hregs9
  -- 1315..1318: f_i := i + 1; J fl_lp (983)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1315) (addr := lay.sb + 64) (by omega) hpc10 dec_1315
    (by rw [hregs10.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _, h64_3]
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11) (idx := 1316) (rd := .x5) (off := 1)
    (by omega) hpc11 dec_1316 (hx5_11.trans h64_10) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 1317) (addr := lay.sb + 64) (by omega) hpc12 dec_1317
    (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans hregs10.hx21),
      show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 1318) (target := 983) (by omega) hpc13 dec_1318
    (pc_jal_bwd (idx := 1318) (off := 2095812) (target := 983) (by decide) (by decide) (by omega) (by omega))
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr13 r).trans ((hr12 r hne5).trans (hr11 r hne5)))) hregs10
  have hmem_s3_sf : MemExcept s3 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) := by
    have h1 : MemExcept s3 s10 (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm9_3 _).trans ((MemExcept.of_memOnlyIn_range hmem10).mono fun _ ha => Or.inr ha)
    have h2 : MemExcept s10 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq (hm12.trans hm11) _).trans
        (fun a halt hnot => hfr13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
        (MemExcept.of_mem_eq hmf _)
    exact h1.trans h2
  have hmem_s_sf : MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 80 ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W) ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem3_s.mono fun a h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))).trans
      (hmem_s3_sf.mono fun a h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
  have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
    hmem_s_sf.mono fun a h => by
      rcases h with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · right; right; right
        have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
      · right; right; right; right
        have hle := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
        simp only [InRange, FPLayout.muAddr, FPLayout.muLo, FPLayout.muTriIdx] at h hle ⊢
        omega
  have hinv' : FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha := {
    hi := by omega
    hdet := inv.hdet
    halpha_ge := inv.halpha_ge
    halpha_le := inv.halpha_le
    hP_big := inv.hP_big
    hP_tight := inv.hP_tight
    hmu := fun a b ha hb => by
      by_cases hai : a = i
      · subst hai; exact hmu_i b hb
      · exact inv.hmu a b (by omega) hb
    hlov := fun a ha => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_i
      · exact inv.hlov a (by omega)
    hD_err := fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hR_err
      · simp only [hai, ite_false]; exact inv.hD_err a (by omega)
    hMU_err := fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        let A : ℚ := (311 / 100 : ℚ) ^ b
        let D : Int := (2 : Int) ^ (1 + muShift b)
        have hDpos : (0 : Int) < D := by dsimp only [D]; positivity
        have hDmul : (2 : Int) * (2 : Int) ^ muShift b = D := by
          dsimp only [D]
          rw [show 1 + muShift b = muShift b + 1 by omega, pow_succ']
        have hMUeq : (2 : Int) * (MU_row b / (2 : Int) ^ (1 + muShift b)) * (2 : Int) ^ muShift b =
            MU_row b - MU_row b % ((2 : Int) ^ (1 + muShift b)) := by
          have hdiv := Int.mul_ediv_add_emod (MU_row b) D
          change (2 : Int) * (MU_row b / D) * (2 : Int) ^ muShift b = MU_row b - MU_row b % D
          calc (2 : Int) * (MU_row b / D) * (2 : Int) ^ muShift b
              = ((2 : Int) * (2 : Int) ^ muShift b) * (MU_row b / D) := by ring
            _ = D * (MU_row b / D) := by rw [hDmul]
            _ = MU_row b - MU_row b % D := by linarith [hdiv]
        rw [hMUeq]
        have hdecomp : (((MU_row b - MU_row b % ((2 : Int) ^ (1 + muShift b)) : Int) : ℚ) /
              (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega)) =
            ((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) / (2 : ℚ) ^ FP_P) +
            ((MU_row b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega)) := by
          push_cast; ring
        rw [hdecomp]
        have hmod_nn : (0 : Int) ≤ MU_row b % ((2 : Int) ^ (1 + muShift b)) :=
          Int.emod_nonneg (MU_row b) hDpos.ne'
        have hmod_lt : MU_row b % ((2 : Int) ^ (1 + muShift b)) < ((2 : Int) ^ (1 + muShift b)) :=
          Int.emod_lt_of_pos (MU_row b) hDpos
        have hdiff : |((-(MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ)| ≤
            ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) := by
          have hmod_le : MU_row b % ((2 : Int) ^ (1 + muShift b)) ≤ ((2 : Int) ^ (1 + muShift b)) - 1 := by omega
          have habs : |(MU_row b % ((2 : Int) ^ (1 + muShift b)) : Int)| ≤ ((2 : Int) ^ (1 + muShift b)) - 1 := by
            rw [abs_of_nonneg hmod_nn]; exact hmod_le
          have hneg : |(-(MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int)| ≤
              ((2 : Int) ^ (1 + muShift b)) - 1 := by
            rw [abs_neg]; exact habs
          rw [← Int.cast_abs]
          exact_mod_cast hneg
        have hsmall : |((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) /
              (2 : ℚ) ^ FP_P)| ≤
            ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P := by
          rw [abs_div, abs_of_pos hP_pos]
          exact div_le_div_of_nonneg_right hdiff hP_pos.le
        have htri := abs_add_le ((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) /
            (2 : ℚ) ^ FP_P)
          ((MU_row b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega))
        have hM := hMUr_err b hb
        have hbound : (D : ℚ) - 2 ≤ (4 / 5 : ℚ) * A := by
          dsimp only [D, A]
          exact tier_D_bound b
        have htarget : (152 * (311 / 100 : ℚ) ^ b + 1) / (2 : ℚ) ^ FP_P =
            1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by ring
        rw [htarget]
        have hDcast : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) = (D : ℚ) - 1 := by
          dsimp only [D]; push_cast; ring
        have hcomb : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P +
            (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤
            1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by
          have hmain : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) + (756 / 5 : ℚ) * A ≤ 1 + 152 * A := by
            rw [hDcast]; linarith [hbound]
          have hdiv' := div_le_div_of_nonneg_right hmain hP_pos.le
          calc ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P +
                (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P)
              = (((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) + (756 / 5 : ℚ) * A) / (2 : ℚ) ^ FP_P := by ring
            _ ≤ (1 + 152 * A) / (2 : ℚ) ^ FP_P := hdiv'
            _ = 1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by ring
        exact htri.trans ((add_le_add hsmall hM).trans hcomb)
      · simp only [hai, false_and, ite_false]; exact inv.hMU_err a b (by omega) hb }
  have hdi_val : getS sf (lay.dAddr i) FP_L_W = R_i := by
    have h1 : getS sf (lay.dAddr i) FP_L_W = getS s10 (lay.dAddr i) FP_L_W := by
      apply getS_congr; intro w hw
      rw [rdW_of_mem_eq hmf _, hfr13 (lay.dAddr i + 8 * w) (by have := hdi_ok.lt_pow64; omega)
        (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm12.trans hm11) _]
    have hri_3 : getS s3 (lay.rAddr i) FP_L_W = R_i := by
      rw [hmem3_s.getS_eq hri_ok.lt_pow64 (fun w hw h => by
        rcases h with h|h
        · simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [InRange] at h
          have hhi := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
          have hr : lay.sb < lay.rAddr i := by
            simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
          omega),
        hRi_mem]
    rw [h1, hcp10.2, getS_of_mem_eq hm9_3 _ _, hri_3]
  have hr_pre := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r51)).thenDo (GuardedRunsLe.of_exact r52)).thenDo (GuardedRunsLe.of_exact r53)).thenDo (GuardedRunsLe.of_exact r55)).thenDo (GuardedRunsLe.of_exact r56)).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3
  have hr_mid := (((((((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10)
  have hr_post := (((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  have hi_le_k : i ≤ k := hi.le
  have hcy_i : i * (25 + cyMuStoreShr1 FP_L_MU) ≤ k * (25 + cyMuStoreShr1 FP_L_MU) := Nat.mul_le_mul_right _ hi_le_k
  refine ⟨sf, ((hr_pre.thenDo hr_mid).thenDo hr_post).mono (by unfold cyPass cyMuStoreShr1 FP_L_MU FP_L_W; omega) (by unfold cyPass cyMuStoreShr1 FP_L_MU FP_L_W; omega),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf _, hwr13, hx5_12],
    by rw [hmem_s_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega
          · simp only [InRange] at h
            have hle := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
            have hs : lay.sb < lay.slot 20 := by
              simp only [FPLayout.slot, FPLayout.tb]; omega
            omega), htone],
    hinv',
    fun r c hr hc => by
      rw [hmem_s_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
        have hrc : r * k + c + 1 ≤ k * k := by
          have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
          omega
        have h1 : (r * k + c) * FP_L_B + w < k * k * FP_L_B := by
          have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
        have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
          have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
            simp only [FPLayout.bAddr, FPLayout.bStride]; ring
          have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
            simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
          simp only [FPLayout.dBase]; omega
        rcases h with h|h|h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.dAddr] at h; omega
        · simp only [InRange] at h
          have hle := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
          have hb : lay.sb < lay.bAddr r c := by
            simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
          omega), hB_mem r c hr hc],
    fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hdi_val
      · simp only [hai, ite_false]
        rw [hmem_s_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.dAddr] at h
            have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          · simp only [InRange] at h
            have hle := lay.muAddr_le_sb hi_lt (le_rfl : i ≤ i)
            have hd : lay.sb < lay.dAddr a := by
              simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
            omega),
          hD_mem a (by omega)],
    fun a b ha ha2 hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        have hget : getS sf (lay.muAddr i b) (muWidth b) = getS s3 (lay.muAddr i b) (muWidth b) := by
          apply hmem_s3_sf.getS_eq (lay.muAddr_ok hi_lt hb).lt_pow64
          intro w hw h
          have hhi := lay.muAddr_hi hi_lt hb
          have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
          have hd : lay.sb < lay.dAddr i := by
            simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
          rcases h with h | h
          · omega
          · simp only [InRange] at h; omega
        rw [lay.muLoadVal_eq_of_getS hget]
        unfold FPLayout.muLoadVal
        rw [hMU_i3 b hb]
        simp [FPLayout.muStoreVal]
      · simp only [hai, false_and, ite_false]
        rw [lay.muLoadVal_eq_of_getS (hmem_s_sf.getS_eq (lay.muAddr_ok ha2 hb).lt_pow64 (fun w hw h => by
          have hhi := lay.muAddr_hi ha2 hb
          have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
          have hlti0 : lay.muAddr a b + 8 * muWidth b ≤ lay.muAddr i 0 :=
            lay.muAddr_add_width_le (by omega) (by omega)
          have hd : lay.sb < lay.dAddr i := by
            simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.rBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
          rcases h with h|h|h|h
          · omega
          · omega
          · simp only [InRange] at h; omega
          · simp only [InRange] at h; omega))]
        exact hMU_mem a b (by omega) hb⟩

-- Final-pass variant: skips the final-row `MU[k-1]` store and exits directly after copying `R[i] -> D[i]`.
private theorem run_fl_pass_final {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k) (hfin : i + 1 = k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50001 / 100000)
    (hlov_i : gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → lay.muLoadVal s a b = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then 2 * (MU_row b / (2 : Int) ^ (1 + muShift b)) * (2 : Int) ^ muShift b else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPass k) (cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i + 1 → a + 1 < k → b < a → lay.muLoadVal sf a b = MU' a b) := by
  intro MU' D'
  have hnk : i = k - 1 := by omega
  have hkN := lay.hkN
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  -- 1288: JAL x0, 51 (skip final-row MU store)
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 1288) (target := 51) (by omega) hpc dec_1288
    (pc_jal_bwd (idx := 1288) (off := 2092204) (target := 51) (by decide) (by decide) (by omega) (by omega))
  -- 51: LD x5, 64(x21)
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_t2raw, hrt2⟩ := step_ld_ex (regions := regions) (s := t1)
    (idx := 51) (rd := .x5) (rs1 := .x21) (off := 64) (addr := lay.sb + 64)
    (by omega) hpct1 dec_51
    (by rw [hrt1 .x21, hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have hx5_t2 : t2.getReg .x5 = BitVec.ofNat 64 i := by
    rw [hx5_t2raw, rdW_of_mem_eq hmt1 _, h64]
  -- 52: ADDI x6, x8, -1
  obtain ⟨t3, rt3, hpct3, hmt3, hx6_t3, hrt3⟩ := step_addi_neg1_ex (regions := regions) (idx := 52) (rd := .x6) (rs1 := .x8)
    (by omega) hpct2 dec_52
    ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hregs.hx8))
    (by have := lay.hk1; omega) (by have := p.hN_lt; have := lay.hkN; omega) (by decide)
  -- 53: BNE x5, x6, +8 (not taken since i = k - 1)
  obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_br_ex (regions := regions) (s := t3)
    (idx := 53) (target := 54) (by omega) hpct3 dec_53
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      have hx5_t3 : t3.getReg .x5 = BitVec.ofNat 64 i := (hrt3 .x5 (by decide)).trans hx5_t2
      rw [hx5_t3, hx6_t3, hnk]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [hpct3, pc_add4])
  -- 54: JAL x0, 1309
  obtain ⟨s3, r5, hpc3, hmt5, hrt5⟩ := step_j_ex (regions := regions) (s := t4)
    (idx := 54) (target := 1309) (by omega) hpct4 dec_54
    (pc_jal_fwd (idx := 54) (off := 5020) (target := 1309) (by decide) (by decide))
  have hmt_all : s3.mem = s.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt5 r).trans ((hrt4 r).trans ((hrt3 r hne6).trans ((hrt2 r hne5).trans (hrt1 r))))) hregs
  have hmem3_s : MemExcept s s3 (fun a => a = lay.sb + 80) := MemExcept.of_mem_eq hmt_all _
  have r_tramp : GuardedRunsLe regions s s3 5 5 :=
    ((((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo
      (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).thenDo
      (GuardedRunsLe.of_exact r5)
  -- 1309..1314: bi_copy(dAddr i, rAddr i, FP_L_W)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1309) (addr := lay.sb + 64) (by omega) hpc3 dec_1309
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_3 : rdW s3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem3_s (lay.sb + 64) (by omega) (by omega), h64]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4) (idx := 1310) (rd := .x5)
    (by omega) hpc4 dec_1310 (hx5_4.trans h64_3) ((hr4 .x18 (by decide)).trans hregs3.hx18) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5) (idx := 1311) (rd := .x10)
    (by omega) hpc5 dec_1311 ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans hregs3.hx23)) hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6) (idx := 1312) (rd := .x11)
    (by omega) hpc6 dec_1312 ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans hregs3.hx24)))
    ((hr6 .x5 (by decide)).trans hx5_5) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7) (idx := 1313) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_1313
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hregs3.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1314) (target := 99) (rd := .x1) (by omega) hpc8 dec_1314
    (pc_jal_bwd (idx := 1314) (off := 2092292) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm9_3 : s9.mem = s3.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))
  have hregs9 : FPRegs lay s9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans
        ((hr6 r hne.2.1).trans ((hr5 r hne.1).trans (hr4 r hne.1)))))) hregs3
  have hdi_ok := lay.dAddr_ok hi
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hri_lt_di : lay.rAddr i + 8 * FP_L_W ≤ lay.dAddr i := by
    have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rAddr, FPLayout.dBase, FPLayout.rBase]; omega
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hcp10⟩ := run_bi_copy (regions := regions) (s := s9)
    (dst := lay.dAddr i) (src := lay.rAddr i) (L := FP_L_W) (ret := 1315)
    hdi_ok hri_ok (Or.inr (Or.inr hri_lt_di)) (by have := p.hW_lt; omega) (by omega) hpc9 hx1_9
    (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6))).trans (by simp [FPLayout.dAddr]))
    (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)).trans (by simp [FPLayout.rAddr]))
    ((hr9 .x12 (by decide)).trans (by simpa using hx12_8))
  have hregs10 : FPRegs lay s10 := FPRegs.of_leaf hreg10 hregs9
  -- 1315..1318: f_i := i + 1; J fl_lp (983)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1315) (addr := lay.sb + 64) (by omega) hpc10 dec_1315
    (by rw [hregs10.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _, h64_3]
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11) (idx := 1316) (rd := .x5) (off := 1)
    (by omega) hpc11 dec_1316 (hx5_11.trans h64_10) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 1317) (addr := lay.sb + 64) (by omega) hpc12 dec_1317
    (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans hregs10.hx21),
      show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 1318) (target := 983) (by omega) hpc13 dec_1318
    (pc_jal_bwd (idx := 1318) (off := 2095812) (target := 983) (by decide) (by decide) (by omega) (by omega))
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr13 r).trans ((hr12 r hne5).trans (hr11 r hne5)))) hregs10
  have hmem_s3_sf : MemExcept s3 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) := by
    have h1 : MemExcept s3 s10 (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm9_3 _).trans ((MemExcept.of_memOnlyIn_range hmem10).mono fun _ ha => Or.inr ha)
    have h2 : MemExcept s10 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq (hm12.trans hm11) _).trans
        (fun a halt hnot => hfr13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
        (MemExcept.of_mem_eq hmf _)
    exact h1.trans h2
  have hmem_s_sf : MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 80 ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
    (hmem3_s.mono fun a h => Or.inr (Or.inl h)).trans
      (hmem_s3_sf.mono fun a h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr h))
  have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
    hmem_s_sf.mono fun a h => by
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · right; right; right
        have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
  have hinv' : FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha := {
    hi := by omega
    hdet := inv.hdet
    halpha_ge := inv.halpha_ge
    halpha_le := inv.halpha_le
    hP_big := inv.hP_big
    hP_tight := inv.hP_tight
    hmu := fun a b ha hb => by
      by_cases hai : a = i
      · subst hai; exact hmu_i b hb
      · exact inv.hmu a b (by omega) hb
    hlov := fun a ha => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_i
      · exact inv.hlov a (by omega)
    hD_err := fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hR_err
      · simp only [hai, ite_false]; exact inv.hD_err a (by omega)
    hMU_err := fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        let A : ℚ := (311 / 100 : ℚ) ^ b
        let D : Int := (2 : Int) ^ (1 + muShift b)
        have hDpos : (0 : Int) < D := by dsimp only [D]; positivity
        have hDmul : (2 : Int) * (2 : Int) ^ muShift b = D := by
          dsimp only [D]
          rw [show 1 + muShift b = muShift b + 1 by omega, pow_succ']
        have hMUeq : (2 : Int) * (MU_row b / (2 : Int) ^ (1 + muShift b)) * (2 : Int) ^ muShift b =
            MU_row b - MU_row b % ((2 : Int) ^ (1 + muShift b)) := by
          have hdiv := Int.mul_ediv_add_emod (MU_row b) D
          change (2 : Int) * (MU_row b / D) * (2 : Int) ^ muShift b = MU_row b - MU_row b % D
          calc (2 : Int) * (MU_row b / D) * (2 : Int) ^ muShift b
              = ((2 : Int) * (2 : Int) ^ muShift b) * (MU_row b / D) := by ring
            _ = D * (MU_row b / D) := by rw [hDmul]
            _ = MU_row b - MU_row b % D := by linarith [hdiv]
        rw [hMUeq]
        have hdecomp : (((MU_row b - MU_row b % ((2 : Int) ^ (1 + muShift b)) : Int) : ℚ) /
              (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega)) =
            ((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) / (2 : ℚ) ^ FP_P) +
            ((MU_row b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega)) := by
          push_cast; ring
        rw [hdecomp]
        have hmod_nn : (0 : Int) ≤ MU_row b % ((2 : Int) ^ (1 + muShift b)) :=
          Int.emod_nonneg (MU_row b) hDpos.ne'
        have hmod_lt : MU_row b % ((2 : Int) ^ (1 + muShift b)) < ((2 : Int) ^ (1 + muShift b)) :=
          Int.emod_lt_of_pos (MU_row b) hDpos
        have hdiff : |((-(MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ)| ≤
            ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) := by
          have hmod_le : MU_row b % ((2 : Int) ^ (1 + muShift b)) ≤ ((2 : Int) ^ (1 + muShift b)) - 1 := by omega
          have habs : |(MU_row b % ((2 : Int) ^ (1 + muShift b)) : Int)| ≤ ((2 : Int) ^ (1 + muShift b)) - 1 := by
            rw [abs_of_nonneg hmod_nn]; exact hmod_le
          have hneg : |(-(MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int)| ≤
              ((2 : Int) ^ (1 + muShift b)) - 1 := by
            rw [abs_neg]; exact habs
          rw [← Int.cast_abs]
          exact_mod_cast hneg
        have hsmall : |((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) /
              (2 : ℚ) ^ FP_P)| ≤
            ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P := by
          rw [abs_div, abs_of_pos hP_pos]
          exact div_le_div_of_nonneg_right hdiff hP_pos.le
        have htri := abs_add_le ((-((MU_row b % ((2 : Int) ^ (1 + muShift b))) : Int) : ℚ) /
            (2 : ℚ) ^ FP_P)
          ((MU_row b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega))
        have hM := hMUr_err b hb
        have hbound : (D : ℚ) - 2 ≤ (4 / 5 : ℚ) * A := by
          dsimp only [D, A]
          exact tier_D_bound b
        have htarget : (152 * (311 / 100 : ℚ) ^ b + 1) / (2 : ℚ) ^ FP_P =
            1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by ring
        rw [htarget]
        have hDcast : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) = (D : ℚ) - 1 := by
          dsimp only [D]; push_cast; ring
        have hcomb : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P +
            (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤
            1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by
          have hmain : ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) + (756 / 5 : ℚ) * A ≤ 1 + 152 * A := by
            rw [hDcast]; linarith [hbound]
          have hdiv' := div_le_div_of_nonneg_right hmain hP_pos.le
          calc ((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) / (2 : ℚ) ^ FP_P +
                (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P)
              = (((((2 : Int) ^ (1 + muShift b)) - 1 : Int) : ℚ) + (756 / 5 : ℚ) * A) / (2 : ℚ) ^ FP_P := by ring
            _ ≤ (1 + 152 * A) / (2 : ℚ) ^ FP_P := hdiv'
            _ = 1 / (2 : ℚ) ^ FP_P + 152 * ((311 / 100 : ℚ) ^ b / (2 : ℚ) ^ FP_P) := by ring
        exact htri.trans ((add_le_add hsmall hM).trans hcomb)
      · simp only [hai, false_and, ite_false]; exact inv.hMU_err a b (by omega) hb }
  have hdi_val : getS sf (lay.dAddr i) FP_L_W = R_i := by
    have h1 : getS sf (lay.dAddr i) FP_L_W = getS s10 (lay.dAddr i) FP_L_W := by
      apply getS_congr; intro w hw
      rw [rdW_of_mem_eq hmf _, hfr13 (lay.dAddr i + 8 * w) (by have := hdi_ok.lt_pow64; omega)
        (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm12.trans hm11) _]
    have hri_3 : getS s3 (lay.rAddr i) FP_L_W = R_i := by
      rw [hmem3_s.getS_eq hri_ok.lt_pow64 (fun w hw h => by
        simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega),
        hRi_mem]
    rw [h1, hcp10.2, getS_of_mem_eq hm9_3 _ _, hri_3]
  have hr_mid := (((((((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10)
  have hr_post := (((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  have hk2 : 2 ≤ k := by omega
  have hkcy : 2 * (25 + cyMuStoreShr1 FP_L_MU) ≤ k * (25 + cyMuStoreShr1 FP_L_MU) := Nat.mul_le_mul_right _ hk2
  refine ⟨sf, (r_tramp.thenDo (hr_mid.thenDo hr_post)).mono (by unfold cyPass cyMuStoreShr1 FP_L_MU FP_L_W; omega) (by unfold cyPass cyMuStoreShr1 FP_L_MU FP_L_W; omega),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf _, hwr13, hx5_12],
    by rw [hmem_s_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
          rcases h with h|h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega), htone],
    hinv',
    fun r c hr hc => by
      rw [hmem_s_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
        have hrc : r * k + c + 1 ≤ k * k := by
          have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
          omega
        have h1 : (r * k + c) * FP_L_B + w < k * k * FP_L_B := by
          have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
        have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
          have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
            simp only [FPLayout.bAddr, FPLayout.bStride]; ring
          have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
            simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
          simp only [FPLayout.dBase]; omega
        rcases h with h|h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.dAddr] at h; omega), hB_mem r c hr hc],
    fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hdi_val
      · simp only [hai, ite_false]
        rw [hmem_s_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.dAddr] at h
            have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega),
          hD_mem a (by omega)],
    fun a b ha ha2 hb => by
      dsimp only [MU']
      have hai : a ≠ i := by omega
      simp only [hai, false_and, ite_false]
      rw [lay.muLoadVal_eq_of_getS (hmem_s_sf.getS_eq (lay.muAddr_ok ha2 hb).lt_pow64 (fun w hw h => by
        have hhi := lay.muAddr_hi ha2 hb
        have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
        have hbase : lay.sb < lay.dBase := by
          simp only [FPLayout.dBase, FPLayout.rBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
        have hd : lay.dAddr i = lay.dBase + i * (8 * FP_L_W) := rfl
        rcases h with h|h|h
        · omega
        · omega
        · simp only [InRange, FPLayout.dAddr] at h; omega))]
      exact hMU_mem a b (by omega) hb⟩

/-- Full verified `fl_pass` (`1288..1318` -> `983` `fl_lp`): stores `MU[i][0..i-1]`
when `i + 1 < k` (the final cursor `i = k - 1` skips the last-row store), copies `R[i] -> D[i]`,
advances `i -> i + 1`, and extends `FPCholeskyInv` to `i + 1`. -/
theorem run_fl_pass {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50001 / 100000)
    (hlov_i : gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      100 * ((311 / 100 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        (756 / 5 : ℚ) * ((311 / 100 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → lay.muLoadVal s a b = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then 2 * (MU_row b / (2 : Int) ^ (1 + muShift b)) * (2 : Int) ^ muShift b else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPass k) (cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i + 1 → a + 1 < k → b < a → lay.muLoadVal sf a b = MU' a b) := by
  intro MU' D'
  by_cases hfin : i + 1 = k
  · exact run_fl_pass_final lay p B MU D R_i MU_row hi1 hi hfin inv hmu_i hlov_i hR_err hMUr_err
      hpc hregs h64 htone hB_mem hD_mem hMU_mem hRi_mem hMUr_mem
  · exact run_fl_pass_nonfinal lay p B MU D R_i MU_row hi1 hi (by omega) inv hmu_i hlov_i hR_err hMUr_err
      hpc hregs h64 htone hB_mem hD_mem hMU_mem hRi_mem hMUr_mem

-- =====================================================================
-- 6. Verified `fl_lp` & `fplll_run` (`967..1320`)
-- =====================================================================

private theorem fpllpLoopMod_of_srMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPSRMod lay a) : FPLLPLoopMod lay a := by
  have hslot20 : ∀ x, InRange x lay.tb (lay.slot 20) → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))))
  have hmuls : ∀ x, MulsHdr lay.sb x → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))))
  have h232 : ∀ x, x = lay.sb + 232 → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rcases h with h|h|h|h|h|h
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact h232 a h
    · exact hmuls a h
    · exact hslot20 a h
    · right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
    · right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega

private theorem swap_potential_step {d_num d_den : Nat} {s_rem : Nat} {phi phi' phiMinQ : ℚ}
    (hden : 0 < d_den) (hphi'_pos : 0 < phi')
    (hdrop : (d_den : ℚ) * phi' < (d_num : ℚ) * phi)
    (hbnd : (d_num : ℚ) ^ (s_rem + 1) * phi < (d_den : ℚ) ^ (s_rem + 1) * phiMinQ) :
    (d_num : ℚ) ^ s_rem * phi' < (d_den : ℚ) ^ s_rem * phiMinQ := by
  have hdenQ : (0 : ℚ) < d_den := by exact_mod_cast hden
  by_cases hnum0 : d_num = 0
  · subst hnum0
    cases s_rem with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hdrop
      nlinarith
    | succ m =>
      have hmin_pos : 0 < phiMinQ := by
        rw [Nat.cast_zero, zero_pow (by omega : m + 1 + 1 ≠ 0), zero_mul] at hbnd
        have hd : (0 : ℚ) < (d_den : ℚ) ^ (m + 2) := by positivity
        nlinarith
      rw [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul]
      positivity
  · have hnum_pos : (0 : ℚ) < (d_num : ℚ) ^ s_rem := by
      have : (0 : ℚ) < d_num := by exact_mod_cast (show 0 < d_num by omega)
      positivity
    have hmul : (d_den : ℚ) * ((d_num : ℚ) ^ s_rem * phi') < (d_den : ℚ) * ((d_den : ℚ) ^ s_rem * phiMinQ) := by
      have h1 : (d_num : ℚ) ^ s_rem * ((d_den : ℚ) * phi') < (d_num : ℚ) ^ s_rem * ((d_num : ℚ) * phi) :=
        mul_lt_mul_of_pos_left hdrop hnum_pos
      have hL : (d_num : ℚ) ^ s_rem * ((d_den : ℚ) * phi') = (d_den : ℚ) * ((d_num : ℚ) ^ s_rem * phi') := by ring
      have hR : (d_num : ℚ) ^ s_rem * ((d_num : ℚ) * phi) = (d_num : ℚ) ^ (s_rem + 1) * phi := by
        rw [pow_succ]; ring
      have hD : (d_den : ℚ) ^ (s_rem + 1) * phiMinQ = (d_den : ℚ) * ((d_den : ℚ) ^ s_rem * phiMinQ) := by
        rw [pow_succ]; ring
      linarith
    exact lt_of_mul_lt_mul_left hmul hdenQ.le

/-- Main LLL loop `fl_lp` (`983..1319`), proved by induction on `budget ≥ 2 * swaps_rem + (k - i)`. -/
private theorem fl_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (phiMinQ : ℚ)
    (hphi_min : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ))
    (L : Nat → ℚ)
    (hL : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      ∀ j, 1 ≤ j → j < k → L j ≤ (bD (gramMat Bf) j : ℚ))
    (hden_eq : p.delta_den = FP_DELTA_DEN) :
    ∀ (budget swaps_rem i : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      1 ≤ i → i ≤ k →
      2 * swaps_rem + (k - i) ≤ budget →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num →
      getS s (lay.slot 20) FP_L_W = 1 →
      SameRowLat B B0 →
      FPCholeskyInv B MU D i FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ B r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) →
      (p.d_swap_num : ℚ) ^ swaps_rem * (lllPhi (gramMat B) : ℚ) < (p.d_swap_den : ℚ) ^ swaps_rem * phiMinQ →
      (∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ a < i, getS s (lay.dAddr a) FP_L_W = D a) →
      (∀ a b, a < i → a + 1 < k → b < a → lay.muLoadVal s a b = MU a b) →
      (S : Nat → Nat) →
      (∀ j, 1 ≤ j → j < k →
        (p.d_swap_num : ℚ) ^ (S j) * (bD (gramMat B) j : ℚ) <
          (p.d_swap_den : ℚ) ^ (S j) * L j) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (loopBudget k S i + 2) (loopBudget k S i + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPLLPLoopMod lay) ∧
        SameRowLat Bf B0 ∧
        FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
  have hS1_nnI : (0 : Int) ≤ (p.S1_nat : Int) := by exact_mod_cast (show 0 ≤ p.S1_nat by omega)
  intro budget
  induction budget with
  | zero =>
    intro swaps_rem i B MU D s hi1 hik hbud hpc hregs h64 _ _ hlat inv _ _ hphi _ _ _ S hS_inv
    have hsw0 : swaps_rem = 0 := by omega
    subst hsw0
    have hge := hphi_min B hlat inv.hdet
    simp only [pow_zero, one_mul] at hphi
    linarith
  | succ budget ih =>
    intro swaps_rem i B MU D s hi1 hik hbud hpc hregs h64 h240 htone hlat inv hgs_le hrows hphi hB_mem hD_mem hMU_mem S hS_inv
    by_cases hik_eq : i = k
    · -- Termination: i = k -> BGE taken -> lbl_fl_done (1319)
      subst hik_eq
      obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
        (idx := 983) (addr := lay.sb + 64) (by omega) hpc dec_983
        (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 984) (target := 1319) (by omega) hpc1 dec_984
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8,
            bv64_bge_true_of_ge (i := i) (L := i) le_rfl hk_lt63, hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg (s1.setPC) (pc_branch_fwd (idx := 984) (off := 1340) (target := 1319) (by decide) (by omega)))
      have hm2_s : s2.mem = s.mem := hm2.trans hm1
      have hregs2 : FPRegs lay s2 :=
        FPRegs.of_sregs (fun r hr => by
          have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr2 r).trans (hr1 r hne5)) hregs
      refine ⟨s2, B, MU, D, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono
          (by have := Nat.zero_le (loopBudget i S i); omega)
          (by have := Nat.zero_le (loopBudget i S i); omega),
        hpc2, hregs2, MemExcept.of_mem_eq hm2_s _, hlat, inv, hgs_le,
        fun r c hr hc => by rw [getS_of_mem_eq hm2_s _ _]; exact hB_mem r c hr hc⟩
    · -- Loop body: i < k
      have hi : i < k := by omega
      have hsw_pos : 1 ≤ swaps_rem := by
        by_contra h0
        have hsw0 : swaps_rem = 0 := by omega
        subst hsw0
        have hge := hphi_min B hlat inv.hdet
        simp only [pow_zero, one_mul] at hphi
        linarith
      -- 983..987: BGE not taken; sb+88 := 0; JAL fp_chol_row(ret=988)
      obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
        (idx := 983) (addr := lay.sb + 64) (by omega) hpc dec_983
        (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 984) (target := 985) (by omega) hpc1 dec_984
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hi hk_lt63, hpc1, pc_add4]; rfl)
      obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_li_nat_ex (idx := 985) (rd := .x5) (rd_nat := 0)
        (by omega) hpc2 dec_985 (by decide) (by decide) (by decide)
      obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
        (idx := 986) (addr := lay.sb + 88) (by omega) hpc3 dec_986
        (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)),
          show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
        hs88w.1 hs88w.2.1 hs88w.2.2
      obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
        (idx := 987) (target := 850) (rd := .x1) (by omega) hpc4 dec_987
        (pc_jal_bwd (idx := 987) (off := 2096604) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hregs5 : FPRegs lay s5 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r hne.2).trans ((hr4 r).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.1))))) hregs
      have hmem5_s : MemExcept s s5 (fun a => a = lay.sb + 88) :=
        ((MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans (fun a halt hnot => hfr4 a halt hnot)).trans
          (MemExcept.of_mem_eq hm5 _)
      -- Unreduced Cholesky row (mode = 0)
      have hfit0 := p.chol_unred_fits hkN hi inv hrows
      have hfit0M := chol_unred_RMU_fitM p hkN hi inv hrows
      have hD36_0 := chol_D_fitM p hkN hi inv hrows
      have hD23_0 := chol_D_fitDiv p hkN hi inv hrows
      obtain ⟨s6, r6, hpc6, hregs6, hmem6, _, hMUr6⟩ := run_fp_chol_row lay B MU D hi (mode := 0) (ret := 988)
        (Or.inl rfl) (by omega) hS1_nnI (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
        hfit0.1 hfit0.2.1 hfit0.2.2.1 hfit0.2.2.2.1 hfit0.2.2.2.2.1
        hD36_0 hD23_0 hfit0M.1
        (fun j' hj' l hl => by
          have hj'lt : j' < i := by simpa using hj'
          rw [if_pos hj'lt]
          exact p.inv_MU_fitM hkN hi inv j' l hj'lt hl)
        hpc5 hx1_5 hregs5
        (by rw [hmem5_s (lay.sb + 64) (by omega) (by omega), h64])
        (by rw [rdW_of_mem_eq hm5 _, hwr4, hx5_3])
        (fun r c hr hc => by rw [hmem5_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
        (fun a ha => by rw [hmem5_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hD_mem a ha)
        (fun a b ha hb => by
          rw [lay.muLoadVal_eq_of_getS (hmem5_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
            have hhi := lay.muAddr_hi (by omega) hb
            have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
            intro h
            omega))]
          exact hMU_mem a b ha (by omega) hb)
      have hmem6_s : MemExcept s s6 (FPLovMod lay) :=
        (hmem5_s.mono fun _ h => Or.inl h).trans (hmem6.mono fun _ h => Or.inr (Or.inl h))
      -- fl_ldtmp (988..1007 -> 1008)
      obtain ⟨s7, r7, hpc7, hregs7, hmem7, hbtmp7⟩ := run_fl_ldtmp lay p B hi hpc6 hregs6
        (by rw [hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
        (fun r c hr hc => by rw [hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht)]; exact hB_mem r c hr hc)
      -- fl_sr (1008..1141 -> 1142)
      obtain ⟨s8, B1, r8, hpc8, hregs8, hmem8, hlat1, hdet1, hpref1, htail1, hbD1, hred1, hbtmp8⟩ :=
        run_fl_sr lay p B MU D (fpCholMU B MU D i FP_P hi) hi1 hi inv hrows
          (fun l hl => (hfit0.2.2.2.2.2 l hl).2) hpc7 hregs7
          (by rw [hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                  hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
          (by rw [hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                  hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone])
          (fun r c hr hc => by
            rw [hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
              rcases h with h|h
              · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
              · have hrc : r * k + c + 1 ≤ k * k := by
                  have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                  omega
                have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
                  have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
                  have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                    simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                  have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                    simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                  omega
                simp only [InRange] at h; omega),
              hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht)]
            exact hB_mem r c hr hc)
          (fun a b ha hb => by
            rw [lay.muLoadVal_eq_of_getS (hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
                  have hhi := lay.muAddr_hi (by omega) hb
                  have hw8 : 8 * w < 8 * muWidth b := Nat.mul_lt_mul_of_pos_left hw (by decide)
                  intro h
                  rcases h with h | h
                  · omega
                  · simp only [InRange] at h
                    have hb : lay.sb < lay.btmpBase := by
                      simp only [FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
                    omega)),
                lay.muLoadVal_eq_of_getS (hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpLovMod_muAddr lay (by omega) hb hw))]
            exact hMU_mem a b ha (by omega) hb)
          hbtmp7
          (fun t ht => by
            rw [hmem7.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
            exact hMUr6 t ht)
      -- Properties of B1 after size-reduction of row i
      have hdet1_nz : (Matrix.of B1).det ≠ 0 := by rw [hdet1]; exact inv.hdet
      have hlat1_B0 : SameRowLat B1 B0 := sameRowLat_trans hlat1 hlat
      have hinv1 : FPCholeskyInv B1 MU D i FP_P p.alpha :=
        fpCholeskyInv_of_prefix_eq inv le_rfl hdet1_nz hpref1
      have hgs1_eq : ∀ r (hr : r < k), gsSqQ B1 r hr = gsSqQ B r hr := fun r hr => by
        rw [gsSqQ_eq_bD_div B1 hdet1_nz hr, gsSqQ_eq_bD_div B inv.hdet hr, hbD1 (r + 1) (by omega), hbD1 r (by omega)]
      have hgs1_le : ∀ r (hr : r < k), gsSqQ B1 r hr ≤ p.M_sq_0 := fun r hr => by
        rw [hgs1_eq r hr]; exact hgs_le r hr
      have hphi1_eq : lllPhi (gramMat B1) = lllPhi (gramMat B) :=
        Finset.prod_congr rfl fun m hm => hbD1 m (by have := (Finset.mem_Ico.mp hm).2; omega)
      have hrows1 : ∀ r (hr : r < k), rowSqQ B1 r hr ≤ p.S1 ^ 2 := by
        intro r hr
        by_cases hri : r = i
        · subst hri
          have h1 := rowSqQ_reduced_le B1 hdet1_nz hr p.hM_pos.le hgs1_le hred1
          have h2 : (1 + (r : ℚ)) * p.M_sq_0 ≤ (1 + (FP_N : ℚ)) * p.M_sq_0 :=
            mul_le_mul_of_nonneg_right (by have : (r : ℚ) ≤ (FP_N : ℚ) := Nat.cast_le.mpr (by omega); linarith) p.hM_pos.le
          exact (h1.trans h2).trans p.hM_S1
        · unfold rowSqQ gramMat; simp only [Matrix.of_apply]
          have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
            by_cases hlt : r < i
            · exact hpref1 r hlt
            · exact htail1 r (by omega) hr
          have hsum_eq : ∑ c : Fin k, B1 ⟨r, hr⟩ c * B1 ⟨r, hr⟩ c = ∑ c : Fin k, B ⟨r, hr⟩ c * B ⟨r, hr⟩ c :=
            Finset.sum_congr rfl fun c _ => by rw [congrFun hrow_eq c]
          rw [hsum_eq]; exact hrows r hr
      have hB1_fit_B : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B1 ⟨i, hi⟩ c ∧ B1 ⟨i, hi⟩ c < 2 ^ (64 * FP_L_B - 1) := by
        intro c
        have h1 := p.entry_abs_le hrows1 ⟨i, hi⟩ c
        have h2 : |B1 ⟨i, hi⟩ c| < 2 ^ (64 * FP_L_B - 1) := lt_of_le_of_lt h1 p.hS1_fit_B
        exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2⟩
      -- fl_sttmp (1142..1161 -> 1162)
      obtain ⟨s9, r9, hpc9, hregs9, hmem9, hBi9⟩ := run_fl_sttmp lay p (B1 ⟨i, hi⟩) hi hB1_fit_B hpc8 hregs8
        (by rw [hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
                hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
        hbtmp8
      have hmem8_6 : MemExcept s6 s8 (FPLLPLoopMod lay) :=
        (hmem7.mono fun a h => by
          rcases h with rfl | h
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · right; right; right
            simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega).trans
          (hmem8.mono fun _ h => fpllpLoopMod_of_srMod lay h)
      have hmem9_s : MemExcept s s9 (FPLLPLoopMod lay) :=
        ((hmem6_s.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h).trans hmem8_6).trans
          (hmem9.mono fun a h => by
            rcases h with rfl | h
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            · right; right; right
              have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
              simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
      have hB1_mem9 : ∀ r c (hr : r < k) (hc : c < k), getS s9 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := by
        intro r c hr hc
        by_cases hri : r = i
        · subst hri; exact hBi9 c hc
        · have hne_row : ∀ t < FP_L_B, ¬(lay.bAddr r c + 8 * t = lay.sb + 232 ∨
              InRange (lay.bAddr r c + 8 * t) (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) := by
            intro t ht h
            rcases h with h | h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.bAddr] at h
              by_cases hlt : r < i
              · have h1 : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, one_mul] at h1
                have h2 : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                  have h3 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                  have h4 : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
                  rw [Nat.add_mul, one_mul] at h3; omega
                omega
              · have h1 : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
                omega
          rw [hmem9.getS_eq (lay.bAddr_ok hr hc).lt_pow64 hne_row,
              hmem8.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpSRMod_bAddr lay hr hc ht),
              hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
                rcases h with h|h
                · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
                · have hrc : r * k + c + 1 ≤ k * k := by
                    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                    omega
                  have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
                    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
                    have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                    have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                      simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                    omega
                  simp only [InRange] at h; omega),
              hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht),
              hB_mem r c hr hc]
          have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
            by_cases hlt : r < i; · exact hpref1 r hlt
            · exact htail1 r (by omega) hr
          exact (congrFun hrow_eq ⟨c, hc⟩).symm
      have h64_9 : rdW s9 (lay.sb + 64) = BitVec.ofNat 64 i := by
        rw [hmem9 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega),
            hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
            hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64]
      have htone_9 : getS s9 (lay.slot 20) FP_L_W = 1 := by
        rw [hmem9.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb]; omega),
            hmem8.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpSRMod_tone lay ht),
            hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone]
      have hD_mem9 : ∀ a < i, getS s9 (lay.dAddr a) FP_L_W = D a := fun a ha => by
        have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.dAddr a := by
          have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
          simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega
        rw [hmem9.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange] at h; omega),
            hmem8.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpSRMod_dAddr lay (by omega) ht),
            hmem7.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange, FPLayout.dAddr] at h; omega),
            hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht),
            hD_mem a ha]
      have hMU_mem9 : ∀ a b, a < i → b < a → lay.muLoadVal s9 a b = MU a b := fun a b ha hb => by
        have hhi := lay.muAddr_hi (by omega) hb
        have hw8 : ∀ w, w < muWidth b → 8 * w < 8 * muWidth b := fun w hw => Nat.mul_lt_mul_of_pos_left hw (by decide)
        rw [lay.muLoadVal_eq_of_getS (hmem9.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw h => by
              have := hw8 w hw
              rcases h with h|h
              · omega
              · simp only [InRange] at h
                have hbb : lay.bBase ≤ lay.bBase + i * lay.bStride := Nat.le_add_right _ _
                have hb : lay.sb < lay.bBase := by simp only [FPLayout.bBase, FPLayout.tb]; omega
                omega)),
            lay.muLoadVal_eq_of_getS (hmem8.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpSRMod_muAddr lay (by omega) hb hw)),
            lay.muLoadVal_eq_of_getS (hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw h => by
              have := hw8 w hw
              rcases h with h|h
              · omega
              · simp only [InRange] at h
                have hb : lay.sb < lay.btmpBase := by
                  simp only [FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
                omega)),
            lay.muLoadVal_eq_of_getS (hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpLovMod_muAddr lay (by omega) hb hw))]
        exact hMU_mem a b ha (by omega) hb
      -- fl_lovasz (1162..1253 -> 1254 or 1288)
      have h240_9 : rdW s9 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
        rw [hmem9_s (lay.sb + 240) (by omega)
          (not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h240]
      obtain ⟨s10, r10, hregs10, hmem10, hRi10, hMUr10, hbr⟩ :=
        run_fl_lovasz lay p B1 MU D hi1 hi hinv1 hrows1 hred1 hpc9 hregs9 h64_9 hB1_mem9 hD_mem9 hMU_mem9 h240_9 hden_eq
      have hmem10_s : MemExcept s s10 (FPLLPLoopMod lay) :=
        hmem9_s.trans (hmem10.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h)
      have h240_10 : rdW s10 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
        rw [hmem10_s (lay.sb + 240) (by omega)
          (not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h240]
      have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
        rw [hmem10 (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64_9]
      have htone_10 : getS s10 (lay.slot 20) FP_L_W = 1 := by
        rw [hmem10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone_9]
      have hB1_mem10 : ∀ r c (hr : r < k) (hc : c < k), getS s10 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc => by
        rw [hmem10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht), hB1_mem9 r c hr hc]
      have hD_mem10 : ∀ a < i, getS s10 (lay.dAddr a) FP_L_W = D a := fun a ha => by
        rw [hmem10.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht), hD_mem9 a ha]
      have hMU_mem10 : ∀ a b, a < i → b < a → lay.muLoadVal s10 a b = MU a b := fun a b ha hb => by
        rw [lay.muLoadVal_eq_of_getS (hmem10.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpLovMod_muAddr lay (by omega) hb hw)), hMU_mem9 a b ha hb]
      have hr_pre := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6
      have hr_mid := (((hr_pre.thenDo r7).thenDo r8).thenDo r9).thenDo r10
      have hS_inv1 : ∀ j, 1 ≤ j → j < k →
          (p.d_swap_num : ℚ) ^ (S j) * (bD (gramMat B1) j : ℚ) <
            (p.d_swap_den : ℚ) ^ (S j) * L j := by
        intro j hj1 hjk
        have hb := hbD1 j (by omega)
        have h := hS_inv j hj1 hjk
        rwa [← hb] at h
      rcases hbr with ⟨hpc_sw, hsw_cond⟩ | ⟨hpc_pa, hlov_i, hR_err, hMUr_err⟩
      · -- SWAP branch -> run_fl_swap -> ih with swaps_rem - 1
        obtain ⟨s11, D2, r11, hpc11, hregs11, hmem11, hi2_1, hi2_lt, h64_11, htone_11, hlat2, hinv2, hrows2, hphi_drop, hB2_mem, hD2_mem, hMU2_mem⟩ :=
          run_fl_swap lay p B1 MU D hi1 hi hinv1 hrows1 hsw_cond hpc_sw hregs10 h64_10 htone_10 hB1_mem10 hD_mem10 hMU_mem10
        let B2 := rowSwap B1 ⟨i - 1, by omega⟩ ⟨i, hi⟩
        let i2 := if i = 1 then 1 else i - 1
        let S' : Nat → Nat := fun j => if j = i then S i - 1 else S j
        have hfail := fp_swap_cond_to_bD B1 hdet1_nz hi1 hi p.hd_swap_den_pos hsw_cond
        have hbD2_lt := lll_swap_decreases_bD B1 hdet1_nz hi1 hi p.hd_swap_den_pos hfail
        have hltQ : (p.d_swap_den : ℚ) * (bD (gramMat B2) i : ℚ) <
            (p.d_swap_num : ℚ) * (bD (gramMat B1) i : ℚ) := by
          exact_mod_cast hbD2_lt
        have hS_inv' : ∀ j, 1 ≤ j → j < k →
            (p.d_swap_num : ℚ) ^ (S' j) * (bD (gramMat B2) j : ℚ) <
              (p.d_swap_den : ℚ) ^ (S' j) * L j := by
          intro j hj1 hjk
          by_cases hji : j = i
          · subst hji
            have hSi1 := hS_inv1 j hj1 hjk
            have hbD1pos : (0 : ℚ) < (bD (gramMat B1) j : ℚ) := by
              have h : (0 : ℤ) < bD (gramMat B1) j :=
                bD_gram_pos B1 hdet1_nz (m := j) (by omega)
              exact_mod_cast h
            have hbD2pos : (0 : ℚ) < (bD (gramMat B2) j : ℚ) := by
              have h : (0 : ℤ) < bD (gramMat B2) j :=
                bD_gram_pos B2 hinv2.hdet (m := j) (by omega)
              exact_mod_cast h
            have hSpos : 1 ≤ S j := by
              by_contra h0
              have hz : S j = 0 := by omega
              have h := hSi1
              rw [hz] at h
              simp only [pow_zero, one_mul] at h
              have hLle1 : L j ≤ (bD (gramMat B1) j : ℚ) :=
                hL B1 hlat1_B0 hdet1_nz j hj1 hjk
              linarith
            have hstep := swap_budget_inv_step p.hd_swap_den_pos hSpos hSi1
              hbD1pos hbD2pos hltQ
            simpa [S'] using hstep
          · have hbD := bD_rowSwap_adj_ne B1 hi1 hi (by omega) hji
            have hS'eq : S' j = S j := by simp [S', hji]
            rw [hS'eq, hbD]
            exact hS_inv1 j hj1 hjk
        have hgs2_le : ∀ r (hr : r < k), gsSqQ B2 r hr ≤ p.M_sq_0 := fun r hr => by
          have h1 := (fp_swap_decreases_phi_and_preserves_max B1 hdet1_nz hi1 hi p.hd_swap_den_pos p.hd_swap_lt.le hsw_cond).2 r hr
          exact h1.trans (max_le (hgs1_le (i - 1) (by omega)) (hgs1_le r hr))
        have hphi_dropQ : (p.d_swap_den : ℚ) * (lllPhi (gramMat B2) : ℚ) < (p.d_swap_num : ℚ) * (lllPhi (gramMat B1) : ℚ) := by
          exact_mod_cast hphi_drop
        have hphi1_bnd : (p.d_swap_num : ℚ) ^ (swaps_rem - 1 + 1) * (lllPhi (gramMat B1) : ℚ) <
            (p.d_swap_den : ℚ) ^ (swaps_rem - 1 + 1) * phiMinQ := by
          rw [Nat.sub_add_cancel hsw_pos, hphi1_eq]
          exact hphi
        have hphi2 : (p.d_swap_num : ℚ) ^ (swaps_rem - 1) * (lllPhi (gramMat B2) : ℚ) < (p.d_swap_den : ℚ) ^ (swaps_rem - 1) * phiMinQ :=
          swap_potential_step p.hd_swap_den_pos (by exact_mod_cast lllPhi_pos B2 hinv2.hdet) hphi_dropQ hphi1_bnd
        have h240_11 : rdW s11 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
          rw [hmem11 (lay.sb + 240) (by omega)
            (not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h240_10]
        have hbud2 : 2 * (swaps_rem - 1) + (k - i2) ≤ budget := by dsimp only [i2]; split_ifs <;> omega
        have hSi_pos : 1 ≤ S i := by
          by_contra h0
          have hz : S i = 0 := by omega
          have h := hS_inv1 i hi1 hi
          rw [hz] at h
          simp only [pow_zero, one_mul] at h
          have hLle1 : L i ≤ (bD (gramMat B1) i : ℚ) :=
            hL B1 hlat1_B0 hdet1_nz i hi1 hi
          linarith
        have hMU2_mem' : ∀ a b, a < i2 → a + 1 < k → b < a → lay.muLoadVal s11 a b = MU a b :=
          fun a b ha _ hb => hMU2_mem a b ha hb
        obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hlatf, hinvf, hgsf, hBf⟩ :=
          ih (swaps_rem - 1) i2 B2 MU D2 s11 hi2_1 (by omega) hbud2 hpc11 hregs11 h64_11 h240_11 htone_11
            (sameRowLat_trans hlat2 hlat1_B0) hinv2 hgs2_le hrows2 hphi2 hB2_mem hD2_mem hMU2_mem' S' hS_inv'
        have hmax_sw : cySwap k ≤ max (cySwap k) (cyPass k) := le_max_left _ _
        refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono
          (by
            dsimp only [S', i2] at *
            rw [loopBudget_swap (R := S) hi1 hi hSi_pos]
            unfold cyIterAt at *
            omega)
          (by
            dsimp only [S', i2] at *
            rw [loopBudget_swap (R := S) hi1 hi hSi_pos]
            unfold cyIterAt at *
            omega),
          hpcf, hregsf, (hmem10_s.trans hmem11).trans hmemf, hlatf, hinvf, hgsf, hBf⟩
      · -- PASS branch -> run_fl_pass -> ih with i + 1
        obtain ⟨s11, r11, hpc11, hregs11, hmem11, h64_11, htone_11, hinv2, hB2_mem, hD2_mem, hMU2_mem⟩ :=
          run_fl_pass lay p B1 MU D (fpCholR B1 MU D i FP_P hi i) (fpCholMU B1 MU D i FP_P hi)
            hi1 hi hinv1 hred1 hlov_i hR_err hMUr_err hpc_pa hregs10 h64_10 htone_10 hB1_mem10 hD_mem10 hMU_mem10 hRi10 hMUr10
        have h240_11 : rdW s11 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
          rw [hmem11 (lay.sb + 240) (by omega)
            (not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h240_10]
        have hbud2 : 2 * swaps_rem + (k - (i + 1)) ≤ budget := by omega
        have hphi_pass : (p.d_swap_num : ℚ) ^ swaps_rem * (lllPhi (gramMat B1) : ℚ) <
            (p.d_swap_den : ℚ) ^ swaps_rem * phiMinQ := by
          rw [hphi1_eq]; exact hphi
        obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hlatf, hinvf, hgsf, hBf⟩ :=
          ih swaps_rem (i + 1) B1 _ _ s11 (by omega) (by omega) hbud2 hpc11 hregs11 h64_11 h240_11 htone_11
            hlat1_B0 hinv2 hgs1_le hrows1 hphi_pass hB2_mem hD2_mem hMU2_mem S hS_inv1
        have hmax_pa : cyPass k ≤ max (cySwap k) (cyPass k) := le_max_right _ _
        refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono
          (by
            rw [loopBudget_pass (R := S) hi1 hi]
            unfold cyIterAt at *
            omega)
          (by
            rw [loopBudget_pass (R := S) hi1 hi]
            unfold cyIterAt at *
            omega),
          hpcf, hregsf, (hmem10_s.trans hmem11).trans hmemf, hlatf, hinvf, hgsf, hBf⟩

/-- Full verified `fplll_run` (`967..1320`): initializes `D[0]` & `i = 1`, runs `fl_lp`, returns `p.alpha`-LLL reduced `Bf`. -/
theorem run_fplll_run {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (phiMinQ : ℚ)
    (hphi_min : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ))
    (hden_eq : p.delta_den = FP_DELTA_DEN)
    {s : State} {maxSwaps ret : Nat} (hk2 : 2 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hphi0 : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhi (gramMat B0) : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps * phiMinQ)
    (S_init : Nat → Nat) (L : Nat → ℚ)
    (hL : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      ∀ j, 1 ≤ j → j < k → L j ≤ (bD (gramMat Bf) j : ℚ))
    (hS_init : ∀ j, 1 ≤ j → j < k →
      (p.d_swap_num : ℚ) ^ (S_init j) * (bD (gramMat B0) j : ℚ) <
        (p.d_swap_den : ℚ) ^ (S_init j) * L j)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fplll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s)
    (h240 : rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cyFPLLLRef k S_init) (cyFPLLLRef k S_init) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLLMod lay) ∧
      SameRowLat Bf B0 ∧
      FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs0w := hhdr.word (show 0 < 32 by decide)
  have hs0r := hhdr.toRead.word (show 0 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hrows0_S1 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.S1 ^ 2 := fun r hr => by
    have h1 : p.M_sq_0 ≤ (1 + (FP_N : ℚ)) * p.M_sq_0 :=
      le_mul_of_one_le_left p.hM_pos.le (by have hN_nn : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _; linarith)
    exact ((hrows0 r hr).trans h1).trans p.hM_S1
  have hgs0_le : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p.M_sq_0 := fun r hr => by
    have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 hr
    have hsum_nn : 0 ≤ ∑ l : Fin r, (gsMuQ B0 r l.val hr (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
    linarith [hrows0 r hr]
  -- 967..970: SD x1, 0(x21); fp_gram_dot(0, 0)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 967) (addr := lay.sb + 0) (by omega) hpc dec_967
    (by rw [hregs.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0w.1 hs0w.2.1 hs0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_li_nat_ex (idx := 968) (rd := .x10) (rd_nat := 0)
    (by omega) hpc1 dec_968 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 969) (rd := .x11) (rd_nat := 0)
    (by omega) hpc2 dec_969 (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := s3)
    (idx := 970) (target := 792) (rd := .x1) (by omega) hpc3 dec_970
    (pc_jal_bwd (idx := 970) (off := 2096440) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs4 : FPRegs lay s4 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r hne.2.2).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r)))) hregs
  have hmem4_s : MemExcept s s4 (fun a => a = lay.sb + 0) := by
    have h1 : MemExcept s s1 (fun a => a = lay.sb + 0) := fun a halt hnot => hfr1 a halt hnot
    exact h1.trans (MemExcept.of_mem_eq (hm4.trans (hm3.trans hm2)) _)
  have h0_4 : rdW s4 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq (hm4.trans (hm3.trans hm2)) _, hwr1, hra]
  obtain ⟨s5, r5, hpc5, hregs5, hmem5, hgram5⟩ := run_fp_gram_dot lay B0 (ra := 0) (rb := 0) (ret := 971)
    (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
    (p.entry_abs_le hrows0_S1) (p.gram_sum_fit_k hkN) hpc4 hx1_4
    ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))
    ((hr4 .x11 (by decide)).trans hx11_3) hregs4
    (fun r c hr hc => by rw [hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
  -- 971..973: bi_zero(dAddr 0, FP_P_WORDS)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_addi_nat_ex (idx := 971) (rd := .x10) (off := 0)
    (by omega) hpc5 dec_971 hregs5.hx23 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_li_nat_ex (idx := 972) (rd := .x11) (rd_nat := FP_P_WORDS)
    (by omega) hpc6 dec_972 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 973) (target := 91) (rd := .x1) (by omega) hpc7 dec_973
    (pc_jal_bwd (idx := 973) (off := 2093624) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
  have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
    simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
  have hregs8 : FPRegs lay s8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
  obtain ⟨s9, r9, hpc9, hreg9, hmem9, hzero9⟩ := run_bi_zero (regions := regions) (s := s8)
    (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 974) hd0_lo_ok (by have := p.hW_lt; omega) (by omega) hpc8 hx1_8
    (((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)).trans (by simp [FPLayout.dAddr]))
    ((hr8 .x11 (by decide)).trans hx11_7)
  have hregs9 : FPRegs lay s9 := FPRegs.of_leaf hreg9 hregs8
  have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
  -- 974..980: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li_nat_ex (idx := 974) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc9 dec_974 (by decide) (by decide) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_add_nat_ex (idx := 975) (rd := .x10)
    (by omega) hpca1 dec_975 ((hra1 .x23 (by decide)).trans hregs9.hx23) hx5_a1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 976) (rd := .x11) (rd_nat := 15)
    (by omega) hpca2 dec_976 (by decide) (by decide) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_mul_nat_ex (idx := 977) (rd := .x11)
    (by omega) hpca3 dec_977 hx11_a3
    ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hregs9.hx18))) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_add_nat_ex (idx := 978) (rd := .x11)
    (by omega) hpca4 dec_978
    ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hregs9.hx22)))) hx11_a4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_li_nat_ex (idx := 979) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpca5 dec_979 (by decide) (by decide) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6)
    (idx := 980) (target := 99) (rd := .x1) (by omega) hpca6 dec_980
    (pc_jal_bwd (idx := 980) (off := 2093628) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hma7_9 : a7.mem = s9.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
  have hregs_a7 : FPRegs lay a7 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra7 r hne.2.2.2.2).trans ((hra6 r hne.2.2.2.1).trans ((hra5 r hne.2.2.1).trans
        ((hra4 r hne.2.2.1).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r hne.1))))))) hregs9
  have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
    hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
  have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
    simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
  obtain ⟨a8, ra8, hpca8, hreg_a8, hmem_a8, hcp_a8⟩ := run_bi_copy (regions := regions) (s := a7)
    (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 981)
    hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpca7 hx1_a7
    (((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))))).trans (by simp [FPLayout.dAddr]))
    ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans hx11_a5))
    ((hra7 .x12 (by decide)).trans hx12_a6)
  have hregs_a8 : FPRegs lay a8 := FPRegs.of_leaf hreg_a8 hregs_a7
  -- 981..982: sb+64 := 1
  obtain ⟨a9, ra9, hpca9, hma9, hx5_a9, hra9⟩ := step_li_nat_ex (idx := 981) (rd := .x5) (rd_nat := 1)
    (by omega) hpca8 dec_981 (by decide) (by decide) (by decide)
  obtain ⟨a10, ra10, hpca10, hwr_a10, hfr_a10, hra10⟩ := step_sd_ex (regions := regions) (s := a9)
    (idx := 982) (addr := lay.sb + 64) (by omega) hpca9 dec_982
    (by rw [(hra9 .x21 (by decide)).trans hregs_a8.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs_a10 : FPRegs lay a10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra10 r).trans (hra9 r hne5)) hregs_a8
  have hmem_s4_a10 : MemExcept s4 a10 (fun a => FPGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
    let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
    have h1 : MemExcept s4 s5 P1 := hmem5.mono fun _ h => Or.inl h
    have h2 : MemExcept s8 s9 P1 := (MemExcept.of_memOnlyIn_range hmem9).mono fun a ha => by
      right; right; simp only [InRange] at ha ⊢; omega
    have h3 : MemExcept a7 a8 P1 := (MemExcept.of_memOnlyIn_range hmem_a8).mono fun a ha => by
      right; right; simp only [InRange] at ha ⊢; omega
    have h4 : MemExcept a8 a10 P1 := (MemExcept.of_mem_eq hma9 _).trans
      (fun a halt hnot => hfr_a10 a halt (fun heq => hnot (by subst heq; right; left; rfl)))
    exact ((h1.trans ((MemExcept.of_mem_eq hm8_5 _).trans h2)).trans ((MemExcept.of_mem_eq hma7_9 _).trans h3)).trans h4
  have hmem_s_a10 : MemExcept s a10 (FPLLLMod lay) :=
    (hmem4_s.mono fun a h => Or.inl (by simpa using h)).trans (hmem_s4_a10.mono fun a h => by
      rcases h with h | h | h
      · exact fpllpLoopMod_to_fplllMod lay (fpGramMod_to_fpllpLoopMod lay h)
      · exact Or.inr (Or.inl h)
      · right; right; right; right
        have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
  have hd0_val : getS a10 (lay.dAddr 0) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
    have hlo : getU a8 (lay.dAddr 0) FP_P_WORDS = 0 := by
      rw [hmem_a8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
          getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hma7_9 _, hzero9]
    have hsf_a7 : getS a7 (lay.slot 15) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [getS_of_mem_eq hma7_9 _ _,
          hmem9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)),
          getS_of_mem_eq hm8_5 _ _, hgram5]
    have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
        gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
      have h1 := p.gramMat_abs_le hrows0_S1 ⟨0, by omega⟩ ⟨0, by omega⟩
      have h2 : |(gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h3 : (k : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
        exact lt_of_le_of_lt h1 h3
      have hI := int_abs_lt_pow2_of_rat' h2
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hhi : getS a8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [hcp_a8.2, ← hsf_a7]
      exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_a7]; exact hg_fit.1) (by rw [hsf_a7]; exact hg_fit.2)
    have heq_a10 : getS a10 (lay.dAddr 0) FP_L_W = getS a8 (lay.dAddr 0) FP_L_W := by
      apply getS_congr; intro w hw
      rw [hfr_a10 (lay.dAddr 0 + 8 * w) (by have := hd0_ok.lt_pow64; omega)
        (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq hma9 _]
    rw [heq_a10, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
  let D0 : Nat → Int := fun _ => gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P
  let MU0 : Nat → Nat → Int := fun _ _ => 0
  have hinv0 : FPCholeskyInv B0 MU0 D0 1 FP_P p.alpha := {
    hi := by omega
    hdet := hdet0
    halpha_ge := p.halpha_ge
    halpha_le := p.halpha_le
    hP_big := p.hP_big_k hkN
    hP_tight := p.hP_tight_k hkN
    hmu := fun _ _ ha hb => by omega
    hlov := fun _ ha => by omega
    hD_err := fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0
      have hgs0 : gsSqQ B0 0 (by omega) = (gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
        rw [← gsR_self B0 hdet0 (by omega), gsR_eq_cholesky B0 (by omega) (by omega)]; simp
      dsimp only [D0]; push_cast
      have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
      rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0, sub_self, abs_zero, ← hgs0]
      have h0 := (bStar_props B0 hdet0 0 (by omega)).2.1.le
      exact mul_nonneg (by positivity) h0
    hMU_err := fun _ _ ha hb => by omega }
  -- Run fl_lp_loop with budget = 2 * maxSwaps + k
  have h240_a10 : rdW a10 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
    rw [hmem_s_a10 (lay.sb + 240) (by omega)
      (fun h => by
        rcases h with h|h
        · omega
        · exact not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h), h240]
  obtain ⟨b1, Bf, MUf, Df, rb1, hpcb1, hregs_b1, hmem_b1, hlatf, hinvf, hgsf, hBf⟩ :=
    fl_lp_loop lay p B0 phiMinQ hphi_min L hL hden_eq (2 * maxSwaps + k) maxSwaps 1 B0 MU0 D0 a10 le_rfl (by omega) (by omega)
      hpca10 hregs_a10 (hwr_a10.trans hx5_a9) h240_a10
      (by rw [hmem_s4_a10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
            rcases h with h|h|h
            · exact not_fpLovMod_tone lay hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [FPLayout.slot, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega),
            hmem4_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone])
      (sameRowLat_refl B0) hinv0 hgs0_le hrows0_S1 hphi0
      (fun r c hr hc => by
        rw [hmem_s4_a10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
              rcases h with h|h|h
              · exact not_fpLovMod_bAddr lay hr hc hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
              · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
              · have hrc : r * k + c + 1 ≤ k * k := by
                  have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                  omega
                have h1 : (r * k + c) * FP_L_B + w < k * k * FP_L_B := by
                  have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
                  have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
                    simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                  have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                    simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                  simp only [FPLayout.dBase]; omega
                simp only [InRange, FPLayout.dAddr] at h; omega),
            hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
            hB_mem r c hr hc])
      (fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; exact hd0_val)
      (fun a b ha _ hb => by omega) S_init hS_init
  -- 1319..1320: LD x1, 0(x21); RET
  obtain ⟨b2, rb2, hpcb2, hmb2, hx1_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1)
    (idx := 1319) (addr := lay.sb + 0) (by omega) hpcb1 dec_1319
    (by rw [hregs_b1.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0r.1 hs0r.2.1 hs0r.2.2 (by decide)
  have h0_b1 : rdW b1 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_b1 (lay.sb + 0) (by omega) (not_fpllpLoopMod_hdr lay (Or.inl rfl)),
        hmem_s4_a10 (lay.sb + 0) (by omega) (fun h => by
          rcases h with h|h|h
          · exact not_fpLovMod_hdr lay (Or.inl rfl) (Or.inr (Or.inl (Or.inr (Or.inl h))))
          · omega
          · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega),
        h0_4]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := b2)
    (idx := 1320) (target := ret) (by omega) hpcb2 dec_1320 (hx1_b2.trans h0_b1) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hrb2 r hne1)) hregs_b1
  have hr_init1 := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5)
  have hr_init2 := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
  have hr_init3 := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo ra8).thenDo ((GuardedRunsLe.of_exact ra9).thenDo (GuardedRunsLe.of_exact ra10)))
  have hr_all := (((hr_init1.thenDo hr_init2).thenDo hr_init3).thenDo rb1).thenDo ((GuardedRunsLe.of_exact rb2).thenDo (GuardedRunsLe.of_exact rf))
  refine ⟨sf, Bf, MUf, Df, hr_all.mono (by unfold cyFPLLLRef; omega) (by unfold cyFPLLLRef; omega),
    hpcf, hregs_f,
    (hmem_s_a10.trans (hmem_b1.mono fun _ h => fpllpLoopMod_to_fplllMod lay h)).trans (MemExcept.of_mem_eq (hmf.trans hmb2) _),
    hlatf, hinvf, hgsf,
    fun r c hr hc => by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact hBf r c hr hc⟩

/-- A fully reduced Stage-1 basis in dimension at most 512 has row norm below `2^305`
    when every Gram--Schmidt squared norm is at most `2^297`. -/
private theorem stage1_rowSqQ_le_pow563 {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hk : k ≤ 512)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 297)
    (hmu : ∀ a b (ha : a < k) (hb : b < a),
      |gsMuQ B a b (by omega) (by omega)| ≤ 50001 / 100000) :
    ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 305 := by
  intro r hr
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet hr]
  have hterm : ∀ l : Fin r,
      (gsMuQ B r l.val hr (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
        (50001 / 100000 : ℚ) ^ 2 * (2 : ℚ) ^ 297 := by
    intro l
    have hmu' := hmu r l.val hr (by omega)
    have hmu_sq : (gsMuQ B r l.val hr (by omega)) ^ 2 ≤ (50001 / 100000 : ℚ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hmu' 2
    have hgs_nn : 0 ≤ gsSqQ B l.val (by omega) :=
      (bStar_props B hdet l.val (by omega)).2.1.le
    exact (mul_le_mul hmu_sq (hgs l.val (by omega)) hgs_nn (sq_nonneg _))
  have hsum : (∑ l : Fin r, (gsMuQ B r l.val hr (by omega)) ^ 2 * gsSqQ B l.val (by omega)) ≤
      ∑ _l : Fin r, (50001 / 100000 : ℚ) ^ 2 * (2 : ℚ) ^ 297 :=
    Finset.sum_le_sum fun l _ => hterm l
  have hsum_const : (∑ _l : Fin r, (50001 / 100000 : ℚ) ^ 2 * (2 : ℚ) ^ 297) =
      (r : ℚ) * (50001 / 100000 : ℚ) ^ 2 * (2 : ℚ) ^ 297 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hgsr := hgs r hr
  rw [hsum_const] at hsum
  have hr_le : (r : ℚ) ≤ 512 := by exact_mod_cast (by omega : r ≤ 512)
  have hcoef : (r : ℚ) * (50001 / 100000 : ℚ) ^ 2 ≤ 129 := by
    calc (r : ℚ) * (50001 / 100000 : ℚ) ^ 2
        ≤ 512 * (50001 / 100000 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
      _ ≤ 129 := by norm_num
  have hpow : (2 : ℚ) ^ 297 * (1 + 129) ≤ (2 : ℚ) ^ 305 := by norm_num
  have hsum_le : (∑ l : Fin r, (gsMuQ B r l.val hr (by omega)) ^ 2 * gsSqQ B l.val (by omega)) ≤
      129 * (2 : ℚ) ^ 297 := by
    calc (∑ l : Fin r, (gsMuQ B r l.val hr (by omega)) ^ 2 * gsSqQ B l.val (by omega))
        ≤ (r : ℚ) * (50001 / 100000 : ℚ) ^ 2 * (2 : ℚ) ^ 297 := hsum
      _ ≤ 129 * (2 : ℚ) ^ 297 := mul_le_mul_of_nonneg_right hcoef (by positivity)
  nlinarith [hgsr, hsum_le]


-- =====================================================================
-- 7. Full Entrypoint & ABI Loops (`0`, `1321..1405` -> `ECALL`)
-- =====================================================================

/-- Inner input transpose loop `in_c` (`1356..1377` -> `1378`): copies column `i` of input into row `i` of `B`. -/
private theorem in_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_in_c) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (lay.sb + 112) = BitVec.ofNat 64 lay.inBase →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (lay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_in_inext) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs96r := hhdr.toRead.word (show 12 < 32 by decide)
  have hs112r := hhdr.toRead.word (show 14 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hinL_lt60 : inL < 2 ^ 60 := by have := lay.hinLB; have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs _ _ _ h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1356) (addr := lay.sb + 232) (by omega) hpc dec_1356
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1357) (target := 1378) (by omega) hpc1 dec_1357
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx6_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8,
          bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1357) (off := 84) (target := 1378) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne6)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h96 h112 h232 hin_mem hdone
    have hck : c < k := by omega
    have hdst_ok := lay.bAddr_ok hi hck
    have hslot_le : (k * c + i) * inL + inL ≤ k * k * inL := by
      have h1 : k * c + i + 1 ≤ k * k := by
        have : k * c + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hck
        omega
      have h2 := Nat.mul_le_mul_right inL h1
      rw [Nat.add_mul, one_mul] at h2; exact h2
    have hsrc_ok : BufOk regions (lay.inBase + 8 + 8 * ((k * c + i) * inL)) inL false :=
      lay.hin_ok.sub (off := (k * c + i) * inL) (n := inL) hslot_le
    -- 1356..1373: compute src = inBase + 8 + 8*((k*c + i)*inL), dst = bAddr i c, call bi_sext
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1356) (addr := lay.sb + 232) (by omega) hpc dec_1356
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 c := hx6_1.trans h232
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1357) (target := 1358) (by omega) hpc1 dec_1357
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1358) (addr := lay.sb + 64) (by omega) hpc2 dec_1358
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_3' : s3.getReg .x5 = BitVec.ofNat 64 i := hx5_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h64)
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 c := (hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 1359) (rd := .x7)
      (by omega) hpc3 dec_1359 hx6_3 ((hr3 .x8 (by decide)).trans ((hr2 .x8).trans ((hr1 .x8 (by decide)).trans hregs.hx8))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1360) (rd := .x7)
      (by omega) hpc4 dec_1360 hx7_4 ((hr4 .x5 (by decide)).trans hx5_3') (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1361) (addr := lay.sb + 96) (by omega) hpc5 dec_1361
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
        show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hs96r.1 hs96r.2.1 hs96r.2.2 (by decide)
    have hx12_6' : s6.getReg .x12 = BitVec.ofNat 64 inL := hx12_6.trans (by rw [rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))) _]; exact h96)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_slli3_nat_ex (idx := 1362) (rd := .x28)
      (by omega) hpc6 dec_1362 hx12_6' (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_mul_nat_ex (idx := 1363) (rd := .x7)
      (by omega) hpc7 dec_1363 ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)) hx28_7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
      (idx := 1364) (addr := lay.sb + 112) (by omega) hpc8 dec_1364
      (by rw [(hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21))))))),
        show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      hs112r.1 hs112r.2.1 hs112r.2.2 (by decide)
    have hx28_9' : s9.getReg .x28 = BitVec.ofNat 64 lay.inBase :=
      hx28_9.trans (by rw [rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))) _]; exact h112)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_nat_ex (idx := 1365) (rd := .x28) (off := 8)
      (by omega) hpc9 dec_1365 hx28_9' (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 1366) (rd := .x11)
      (by omega) hpc10 dec_1366 hx28_10 ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_mul_nat_ex (idx := 1367) (rd := .x7)
      (by omega) hpc11 dec_1367
      ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3'))))))))
      ((hr11 .x27 (by decide)).trans ((hr10 .x27 (by decide)).trans ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))))))))))) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_add_nat_ex (idx := 1368) (rd := .x7)
      (by omega) hpc12 dec_1368
      ((hr12 .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))))))))
      hx7_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx28_14, hr14⟩ := step_li_nat_ex (idx := 1369) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc13 dec_1369 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_mul_nat_ex (idx := 1370) (rd := .x28)
      (by omega) hpc14 dec_1370
      ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)))))))))))
      hx28_14 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_add_nat_ex (idx := 1371) (rd := .x10)
      (by omega) hpc15 dec_1371 ((hr15 .x7 (by decide)).trans ((hr14 .x7 (by decide)).trans hx7_13)) hx28_15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx13_17, hr17⟩ := step_li_nat_ex (idx := 1372) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc16 dec_1372 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx1_18, hr18⟩ := step_jal_ex (regions := regions) (s := s17)
      (idx := 1373) (target := 773) (rd := .x1) (by omega) hpc17 dec_1373
      (pc_jal_bwd (idx := 1373) (off := 2094752) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm18_s : s18.mem = s.mem :=
      hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))))
    have hregs18 : FPRegs lay s18 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr18 r hne.2.2.2.2.2.2.2.2).trans ((hr17 r hne.2.2.2.2.2.2.1).trans ((hr16 r hne.2.2.2.1).trans
          ((hr15 r hne.2.2.2.2.2.2.2.1).trans ((hr14 r hne.2.2.2.2.2.2.2.1).trans ((hr13 r hne.2.2.1).trans
            ((hr12 r hne.2.2.1).trans ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.2.2.1).trans
              ((hr9 r hne.2.2.2.2.2.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.1).trans
                ((hr6 r hne.2.2.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans
                  ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.2.1)))))))))))))))))) hregs
    have hsrc_le_dst : lay.inBase + 8 + 8 * ((k * c + i) * inL) + 8 * inL ≤ lay.bAddr i c := by
      have h1 := lay.hin_sb
      simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s19, r19, hpc19, hreg19, hmem19, _, hsext19_le, _⟩ := run_bi_sext (regions := regions) (s := s18)
      (dst := lay.bAddr i c) (src := lay.inBase + 8 + 8 * ((k * c + i) * inL)) (Ls := inL) (Ld := FP_L_B) (ret := 1374)
      hdst_ok hsrc_ok (Or.inr (Or.inr hsrc_le_dst)) lay.hinL1 p.hLB_pos hinL_lt60 hLB_lt60 (by omega)
      hpc18 hx1_18
      (((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16)).trans (by simp [FPLayout.bAddr]))
      (((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))))))).trans (by congr 1; ring))
      ((hr18 .x12 (by decide)).trans ((hr17 .x12 (by decide)).trans ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6'))))))))))))
      ((hr18 .x13 (by decide)).trans hx13_17)
    have hregs19 : FPRegs lay s19 := FPRegs.of_leaf hreg19 hregs18
    have hb_val19 : getS s19 (lay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
      rw [hsext19_le lay.hinLB, getS_of_mem_eq hm18_s _ _, hin_mem i c hi hck]
    -- 1374..1377: c := c + 1; J in_c (1356)
    obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
      (idx := 1374) (addr := lay.sb + 232) (by omega) hpc19 dec_1374
      (by rw [hregs19.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_19 : rdW s19 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem19.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm18_s _, h232]
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_addi_nat_ex (idx := 1375) (rd := .x6) (off := 1)
      (by omega) hpc20 dec_1375 (hx6_20.trans h232_19) (by decide) (by decide) (by decide)
    obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (regions := regions) (s := s21)
      (idx := 1376) (addr := lay.sb + 232) (by omega) hpc21 dec_1376
      (by rw [(hr21 .x21 (by decide)).trans ((hr20 .x21 (by decide)).trans hregs19.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_j_ex (regions := regions) (s := s22)
      (idx := 1377) (target := 1356) (by omega) hpc22 dec_1377
      (pc_jal_bwd (idx := 1377) (off := 2097068) (target := 1356) (by decide) (by decide) (by omega) (by omega))
    have hregs23 : FPRegs lay s23 :=
      FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr23 r).trans ((hr22 r).trans ((hr21 r hne6).trans (hr20 r hne6)))) hregs19
    have hmem_step : MemExcept s s23 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) := by
      have h1 : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        (MemExcept.of_mem_eq hm18_s _).trans ((MemExcept.of_memOnlyIn_range hmem19).mono fun a ha => by
          right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s19 s23 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        ((MemExcept.of_mem_eq (hm21.trans hm20) _).trans
          (fun a halt hnot => hfr22 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm23 _)
      exact h1.trans h2
    have hmem_step_wide : MemExcept s s23 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, FPLayout.bStride] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : lay.bBase + (i + 1) * (8 * FP_L_B * k) = lay.bBase + i * (8 * FP_L_B * k) + k * (8 * FP_L_B) := by ring
          omega
    have hb_val23 : getS s23 (lay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
      have h1 : getS s23 (lay.bAddr i c) FP_L_B = getS s19 (lay.bAddr i c) FP_L_B := by
        apply getS_congr; intro w hw
        rw [rdW_of_mem_eq hm23 _, hfr22 (lay.bAddr i c + 8 * w) (by have := hdst_ok.lt_pow64; omega)
          (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), rdW_of_mem_eq (hm21.trans hm20) _]
      rw [h1, hb_val19]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s23 (by omega) hpc23 hregs23
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [hmem_step (lay.sb + 96) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h96])
      (by rw [hmem_step (lay.sb + 112) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h112])
      (by rw [rdW_of_mem_eq hm23 _, hwr22, hx6_21])
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2
          have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem_step.getS_eq hok_ru.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · omega
          · simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega)]
        exact hin_mem r u hr hu)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hb_val23
        · rw [hmem_step.getS_eq (lay.bAddr_ok hi (by omega)).lt_pow64 (fun w hw h => by
            rcases h with h|h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.bAddr] at h
              have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_9 := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo ((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9))
    have hr10_18 := (((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo ((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18))
    have hr20_23 := (((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)
    have hr_body := ((hr1_9.thenDo hr10_18).thenDo r19).thenDo hr20_23
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Outer input transpose loop `in_i` (`1352..1381` -> `1382`). -/
private theorem in_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int) :
    ∀ (rem i : Nat) (s : State),
      (hir : i + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_in_i) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (lay.sb + 112) = BitVec.ofNat 64 lay.inBase →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ r c (hr : r < i) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2)
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_in_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) lay.btmpBase) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hir hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1352) (addr := lay.sb + 64) (by omega) hpc dec_1352
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1353) (target := 1382) (by omega) hpc1 dec_1353
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8,
          bv64_bge_true_of_ge (i := i) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1353) (off := 116) (target := 1382) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun r c hr hc => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone r c (by omega) hc⟩
  | succ rem ih =>
    intro i s hir hpc hregs h64 h96 h112 hin_mem hdone
    have hi : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1352) (addr := lay.sb + 64) (by omega) hpc dec_1352
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1353) (target := 1354) (by omega) hpc1 dec_1353
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hi hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 1354) (rd := .x6) (rd_nat := 0)
      (by omega) hpc2 dec_1354 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
      (idx := 1355) (addr := lay.sb + 232) (by omega) hpc3 dec_1355
      (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    have hregs4 : FPRegs lay s4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 r).trans ((hr3 r hne.2).trans ((hr2 r).trans (hr1 r hne.1)))) hregs
    have hmem4_s : MemExcept s s4 (fun a => a = lay.sb + 232) :=
      (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans (fun a halt hnot => hfr4 a halt hnot)
    obtain ⟨s5, r5, hpc5, hregs5, hmem5, hrow_i⟩ := in_c_loop lay p B0 hi k 0 s4 (by omega) hpc4 hregs4
      (by rw [hmem4_s (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [hmem4_s (lay.sb + 96) (by omega) (by omega), h96])
      (by rw [hmem4_s (lay.sb + 112) (by omega) (by omega), h112])
      (hwr4.trans hx6_3)
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem4_s.getS_eq hok_ru.lt_pow64 (fun w hw => by omega)]
        exact hin_mem r u hr hu)
      (fun t ht => by omega)
    -- 1378..1381: i := i + 1; J in_i (1352)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1378) (addr := lay.sb + 64) (by omega) hpc5 dec_1378
      (by rw [hregs5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_5 : rdW s5 (lay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem5 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
          hmem4_s (lay.sb + 64) (by omega) (by omega), h64]
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_addi_nat_ex (idx := 1379) (rd := .x5) (off := 1)
      (by omega) hpc6 dec_1379 (hx5_6.trans h64_5) (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
      (idx := 1380) (addr := lay.sb + 64) (by omega) hpc7 dec_1380
      (by rw [(hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans hregs5.hx21),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 1381) (target := 1352) (by omega) hpc8 dec_1381
      (pc_jal_bwd (idx := 1381) (off := 2097036) (target := 1352) (by decide) (by decide) (by omega) (by omega))
    have hregs9 : FPRegs lay s9 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 r).trans ((hr8 r).trans ((hr7 r hne5).trans (hr6 r hne5)))) hregs5
    have hmem_step : MemExcept s s9 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 232 ∨
        InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) := by
      have h1 : MemExcept s s5 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 232 ∨
          InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
        (hmem4_s.mono fun _ h => Or.inr (Or.inl h)).trans (hmem5.mono fun a h => by
          rcases h with h|h; exact Or.inr (Or.inl h); right; right; simpa only [FPLayout.bAddr, zero_mul, add_zero] using h)
      have h2 : MemExcept s5 s9 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 232 ∨
          InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
        ((MemExcept.of_mem_eq (hm7.trans hm6) _).trans
          (fun a halt hnot => hfr8 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm9 _)
      exact h1.trans h2
    have hmem_step_wide : MemExcept s s9 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 232 ∨
        InRange a (lay.bBase + i * lay.bStride) lay.btmpBase) :=
      hmem_step.mono fun a ha => by
        rcases ha with h|h|h
        · left; exact h
        · right; left; exact h
        · right; right; simp only [InRange, FPLayout.btmpBase] at h ⊢
          have : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (i + 1) s9 (by omega) hpc9 hregs9
      (by rw [rdW_of_mem_eq hm9 _, hwr8, hx5_7])
      (by rw [hmem_step (lay.sb + 96) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h96])
      (by rw [hmem_step (lay.sb + 112) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h112])
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1
          rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem_step.getS_eq hok_ru.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · omega
          · omega
          · simp only [InRange, FPLayout.bBase, FPLayout.tb] at h; omega)]
        exact hin_mem r u hr hu)
      (fun r c hr hc => by
        by_cases hri : r = i
        · subst hri
          have h1 : getS s9 (lay.bAddr r c) FP_L_B = getS s5 (lay.bAddr r c) FP_L_B := by
            apply getS_congr; intro w hw
            rw [rdW_of_mem_eq hm9 _, hfr8 (lay.bAddr r c + 8 * w) (by have := (lay.bAddr_ok hi hc).lt_pow64; omega)
              (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), rdW_of_mem_eq (hm7.trans hm6) _]
          rw [h1]; exact hrow_i c hc
        · rw [hmem_step.getS_eq (lay.bAddr_ok (by omega) hc).lt_pow64 (fun w hw h => by
            rcases h with h|h|h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.bAddr] at h
              have h1 : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : c * (8 * FP_L_B) + 8 * w < lay.bStride := by
                have h3 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                have h4 : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
                rw [Nat.add_mul, one_mul] at h3; omega
              omega)]
          exact hdone r c (by omega) hc)
    have hr1_4 := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
    have hr6_9 := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    have hr_body := (hr1_4.thenDo r5).thenDo hr6_9
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with h|h|h
        · left; exact h
        · right; left; exact h
        · right; right; simp only [InRange] at h ⊢
          have : i * lay.bStride ≤ (i + 1) * lay.bStride := Nat.mul_le_mul_right _ (by omega)
          omega),
      hdonef⟩

/-- Output loop `out_c` (`1387..1402` -> `1403`): writes `B_fin[0][0..k-1]` to `outBase` (`outL` limbs per entry). -/
private theorem out_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (v : Fin k → Int)
    (hv_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ v c ∧ v c < 2 ^ (64 * outL - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_c) →
      FPRegs lay s →
      rdW s (lay.sb + 104) = BitVec.ofNat 64 outL →
      rdW s (lay.sb + 120) = BitVec.ofNat 64 lay.outBase →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ t (ht : t < k), getS s (lay.bAddr 0 t) FP_L_B = v ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.outBase + 8 * (t * outL)) outL = v ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (20 + (7 + 9 * max FP_L_B outL)) + 2) (rem * (20 + (7 + 9 * max FP_L_B outL)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_done) ∧
        FPRegs lay sf ∧
        (∀ t (ht : t < k), getS sf (lay.outBase + 8 * (t * outL)) outL = v ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have houtL_lt60 : outL < 2 ^ 60 := by have := lay.houtL_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs _ _ h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1387) (addr := lay.sb + 232) (by omega) hpc dec_1387
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1388) (target := 1403) (by omega) hpc1 dec_1388
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8,
          bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1388) (off := 60) (target := 1403) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h104 h120 h232 hB0 hdone
    have hck : c < k := by omega
    have hout_c_ok : BufOk regions (lay.outBase + 8 * (c * outL)) outL true :=
      lay.hout_ok.sub (off := c * outL) (n := outL) (by
        have h1 := Nat.mul_le_mul_right outL hck; rw [Nat.succ_mul] at h1; exact h1)
    have hsrc_ok := (lay.bAddr_ok (r := 0) (by have := lay.hk1; omega) hck).toRead
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1387) (addr := lay.sb + 232) (by omega) hpc dec_1387
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have hx5_1' : s1.getReg .x5 = BitVec.ofNat 64 c := hx5_1.trans h232
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1388) (target := 1389) (by omega) hpc1 dec_1388
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1389) (addr := lay.sb + 104) (by omega) hpc2 dec_1389
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
    have hx13_3' : s3.getReg .x13 = BitVec.ofNat 64 outL := hx13_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h104)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 c := (hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1')
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_slli3_nat_ex (idx := 1390) (rd := .x6)
      (by omega) hpc3 dec_1390 hx13_3' (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 1391) (rd := .x6)
      (by omega) hpc4 dec_1391 ((hr4 .x5 (by decide)).trans hx5_3) hx6_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1392) (addr := lay.sb + 120) (by omega) hpc5 dec_1392
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
        show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
    have hx7_6' : s6.getReg .x7 = BitVec.ofNat 64 lay.outBase :=
      hx7_6.trans (by rw [rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))) _]; exact h120)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 1393) (rd := .x10)
      (by omega) hpc6 dec_1393 hx7_6' ((hr6 .x6 (by decide)).trans hx6_5) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (idx := 1394) (rd := .x6) (rd_nat := 8 * FP_L_B)
      (by omega) hpc7 dec_1394 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_mul_nat_ex (idx := 1395) (rd := .x6)
      (by omega) hpc8 dec_1395
      ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3)))))
      hx6_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 1396) (rd := .x11)
      (by omega) hpc9 dec_1396
      ((hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))))))))
      hx6_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (idx := 1397) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc10 dec_1397 (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 1398) (target := 773) (rd := .x1) (by omega) hpc11 dec_1398
      (pc_jal_bwd (idx := 1398) (off := 2094652) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs12 : FPRegs lay s12 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.1).trans
          ((hr9 r hne.2.1).trans ((hr8 r hne.2.1).trans ((hr7 r hne.2.2.2.1).trans
            ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans
              ((hr3 r hne.2.2.2.2.2.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))) hregs
    have hout_le_sb : lay.outBase + 8 * (c * outL) + 8 * outL ≤ lay.sb := by
      have h1 := Nat.mul_le_mul_right outL hck; rw [Nat.succ_mul] at h1
      have := lay.hout_sb; omega
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13_le, hsext13_lt⟩ := run_bi_sext (regions := regions) (s := s12)
      (dst := lay.outBase + 8 * (c * outL)) (src := lay.bAddr 0 c) (Ls := FP_L_B) (Ld := outL) (ret := 1399)
      hout_c_ok hsrc_ok
      (Or.inr (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)))
      p.hLB_pos lay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpc12 hx1_12
      (((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))))).trans (by congr 1; ring))
      (((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)).trans (by simp [FPLayout.bAddr]))
      ((hr12 .x12 (by decide)).trans hx12_11)
      ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans hx13_3')))))))))
    have hregs13 : FPRegs lay s13 := FPRegs.of_leaf hreg13 hregs12
    have hout_val13 : getS s13 (lay.outBase + 8 * (c * outL)) outL = v ⟨c, hck⟩ := by
      have hsrc : getS s12 (lay.bAddr 0 c) FP_L_B = v ⟨c, hck⟩ := by rw [getS_of_mem_eq hm12_s _ _]; exact hB0 c hck
      by_cases hle : FP_L_B ≤ outL
      · rw [hsext13_le hle, hsrc]
      · rw [hsext13_lt (by omega) (by rw [hsrc]; exact (hv_fit ⟨c, hck⟩).1) (by rw [hsrc]; exact (hv_fit ⟨c, hck⟩).2), hsrc]
    -- 1399..1402: c := c + 1; J out_c (1387)
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 1399) (addr := lay.sb + 232) (by omega) hpc13 dec_1399
      (by rw [hregs13.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_13 : rdW s13 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem13.rdW_eq (by omega) (Or.inr (by omega)), rdW_of_mem_eq hm12_s _, h232]
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_addi_nat_ex (idx := 1400) (rd := .x5) (off := 1)
      (by omega) hpc14 dec_1400 (hx5_14.trans h232_13) (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (regions := regions) (s := s15)
      (idx := 1401) (addr := lay.sb + 232) (by omega) hpc15 dec_1401
      (by rw [(hr15 .x21 (by decide)).trans ((hr14 .x21 (by decide)).trans hregs13.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_j_ex (regions := regions) (s := s16)
      (idx := 1402) (target := 1387) (by omega) hpc16 dec_1402
      (pc_jal_bwd (idx := 1402) (off := 2097092) (target := 1387) (by decide) (by decide) (by omega) (by omega))
    have hregs17 : FPRegs lay s17 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr17 r).trans ((hr16 r).trans ((hr15 r hne5).trans (hr14 r hne5)))) hregs13
    have hmem_step : MemExcept s s17 (fun a => a = lay.sb + 232 ∨ InRange a (lay.outBase + 8 * (c * outL)) (lay.outBase + 8 * (c * outL) + 8 * outL)) :=
      ((MemExcept.of_mem_eq hm12_s _).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun _ h => Or.inr h)).trans
        (((MemExcept.of_mem_eq (hm15.trans hm14) _).trans
          (fun a halt hnot => hfr16 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm17 _))
    have hout_val17 : getS s17 (lay.outBase + 8 * (c * outL)) outL = v ⟨c, hck⟩ := by
      have h1 : getS s17 (lay.outBase + 8 * (c * outL)) outL = getS s13 (lay.outBase + 8 * (c * outL)) outL := by
        apply getS_congr; intro w hw
        rw [rdW_of_mem_eq hm17 _, hfr16 (lay.outBase + 8 * (c * outL) + 8 * w) (by have := hout_c_ok.lt_pow64; omega) (by omega),
            rdW_of_mem_eq (hm15.trans hm14) _]
      rw [h1, hout_val13]
    obtain ⟨sf, rf, hpcf, hregsf, hdonef⟩ := ih (c + 1) s17 (by omega) hpc17 hregs17
      (by rw [hmem_step (lay.sb + 104) (by omega) (by simp only [InRange]; omega), h104])
      (by rw [hmem_step (lay.sb + 120) (by omega) (by simp only [InRange]; omega), h120])
      (by rw [rdW_of_mem_eq hm17 _, hwr16, hx5_15])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.bAddr_ok (by have := lay.hk1; omega) ht).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega)]
        exact hB0 t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hout_val17
        · have hok_t := lay.hout_ok.sub (off := t * outL) (n := outL) (by
            have h1 := Nat.mul_le_mul_right outL (by omega : t < k); rw [Nat.succ_mul] at h1; exact h1)
          rw [hmem_step.getS_eq hok_t.lt_pow64 (fun w hw h => by
            have ht_le_sb : lay.outBase + 8 * (t * outL) + 8 * outL ≤ lay.sb := by
              have h1 := Nat.mul_le_mul_right outL (by omega : t < k); rw [Nat.succ_mul] at h1
              have := lay.hout_sb; omega
            rcases h with h|h
            · omega
            · simp only [InRange] at h
              have h1 : (t + 1) * outL ≤ c * outL := Nat.mul_le_mul_right outL (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_6 := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    have hr7_12 := (((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    have hr14_17 := (((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)
    have hr_body := ((hr1_6.thenDo hr7_12).thenDo r13).thenDo hr14_17
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hdonef⟩

/-- Complete end-to-end verified RV64IM execution of two-stage progressive `fplll_main`
(`0`, `1321..1412` -> `ECALL`)! Handles BOTH `k = 1` and `2 ≤ k ≤ FP_N`. -/
theorem run_fplll_main {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p1 p2 : FPParams) (B0 : Fin k → Fin k → Int)
    {s0 : State} {maxSwaps1 maxSwaps2 : Nat}
    (hden1_eq : p1.delta_den = FP_DELTA_DEN)
    (hden2_eq : p2.delta_den = FP_DELTA_DEN)
    (hdelta1_eq : p1.delta_num = 985460)
    (hdelta2_eq : p2.delta_num = 998650)
    (hM1_eq : p1.M_sq_0 = (2 : ℚ) ^ 297)
    (hM2_eq : p2.M_sq_0 = (2 : ℚ) ^ 305)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p1.M_sq_0)
    (hphi0_1 : 2 ≤ k → (p1.d_swap_num : ℚ) ^ maxSwaps1 * (lllPhi (gramMat B0) : ℚ) < (p1.d_swap_den : ℚ) ^ maxSwaps1 * 1)
    (hstage2_phi : ∀ B1 : Fin k → Fin k → Int, 2 ≤ k → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ p1.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ phiMinQ : ℚ,
        (∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B1 → (Matrix.of Bf).det ≠ 0 →
          phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ)) ∧
        (p2.d_swap_num : ℚ) ^ maxSwaps2 * (lllPhi (gramMat B1) : ℚ) < (p2.d_swap_den : ℚ) ^ maxSwaps2 * phiMinQ)
    (hswap1 : ∀ j, 1 ≤ j → j < k →
      (p1.d_swap_num : ℚ) ^ (swapBudget1 j) * (bD (gramMat B0) j : ℚ) <
        (p1.d_swap_den : ℚ) ^ (swapBudget1 j))
    (hswap2 : ∀ j, 1 ≤ j → j < k →
      (p2.d_swap_num : ℚ) ^ (swapBudget2 k j) * (p1.alpha : ℚ) ^ (j * (k - j)) <
        (p2.d_swap_den : ℚ) ^ (swapBudget2 k j))
    (hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ Bf ⟨0, by have := lay.hk1; omega⟩ c ∧
        Bf ⟨0, by have := lay.hk1; omega⟩ c < 2 ^ (64 * outL - 1))
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 lay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 lay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 sf
        (cyMainRef k inL outL)
        (cyMainRef k inL outL) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) ∧
      (∀ c (hc : c < k), getS sf (lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by have := lay.hk1; omega⟩ ⟨c, hc⟩) := by
  let p := p2
  have hsb_lt := lay.sb_lt_pow64
  have hk1 := lay.hk1
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs96w := hhdr.word (show 12 < 32 by decide)
  have hs104w := hhdr.word (show 13 < 32 by decide)
  have hs112w := hhdr.word (show 14 < 32 by decide)
  have hs120w := hhdr.word (show 15 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hs240w := hhdr.word (show 30 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hW_lt : FP_L_W < 2 ^ 10 := p.hW_lt
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  -- 0: J stub (37); 37..43 set x21 = inBase + 8 * PREFIX (MU low band size), then J fplll_main
  obtain ⟨st1, rst1, hpc_st1, hmm_st1, hrm_st1⟩ := step_j_ex (regions := regions) (s := s0)
    (idx := 0) (target := 37) (by omega) hpc dec_0
    (pc_jal_fwd (idx := 0) (off := 148) (target := 37) (by decide) (by decide))
  obtain ⟨st2, rst2, hpc_st2, hmm_st2, hx5_st2, hrm_st2⟩ := step_li_nat_ex (regions := regions)
    (idx := 37) (rd := .x5) (rd_nat := 3) (by omega) hpc_st1 dec_37 (by decide) (by decide) (by decide)
  obtain ⟨st3, rst3, hpc_st3, hmm_st3, hx5_st3, hrm_st3⟩ := step_slli11_nat_ex (regions := regions)
    (idx := 38) (rd := .x5) (rs1 := .x5) (a := 3) (by omega) hpc_st2 dec_38 hx5_st2 (by decide) (by decide)
  obtain ⟨st4, rst4, hpc_st4, hmm_st4, hx5_st4, hrm_st4⟩ := step_addi_nat_ex (regions := regions)
    (idx := 39) (rd := .x5) (rs1 := .x5) (a := 2048 * 3) (off := 1081) (by omega) hpc_st3 dec_39 hx5_st3
    (by decide) (by decide) (by decide)
  obtain ⟨st5, rst5, hpc_st5, hmm_st5, hx5_st5, hrm_st5⟩ := step_slli11_nat_ex (regions := regions)
    (idx := 40) (rd := .x5) (rs1 := .x5) (a := 2048 * 3 + 1081) (by omega) hpc_st4 dec_40 hx5_st4 (by decide) (by decide)
  obtain ⟨st6, rst6, hpc_st6, hmm_st6, hx5_st6, hrm_st6⟩ := step_addi_nat_ex (regions := regions)
    (idx := 41) (rd := .x5) (rs1 := .x5) (a := 2048 * (2048 * 3 + 1081)) (off := 352) (by omega) hpc_st5 dec_41 hx5_st5
    (by decide) (by decide) (by decide)
  have hx10_st6 : st6.getReg .x10 = BitVec.ofNat 64 lay.inBase := by
    rw [hrm_st6 .x10 (by decide), hrm_st5 .x10 (by decide), hrm_st4 .x10 (by decide),
      hrm_st3 .x10 (by decide), hrm_st2 .x10 (by decide), hrm_st1 .x10]
    exact hx10
  obtain ⟨st7, rst7, hpc_st7, hmm_st7, hx21_st7, hrm_st7⟩ := step_add_nat_ex (regions := regions)
    (idx := 42) (rd := .x21) (by omega) hpc_st6 dec_42 hx10_st6 hx5_st6 (by decide)
  have hx21_st7v : st7.getReg .x21 = BitVec.ofNat 64 (lay.inBase + 14797152) := by
    simpa using hx21_st7
  obtain ⟨m0, rm0, hpcm0, hmm0, hrm0⟩ := step_j_ex (regions := regions) (s := st7)
    (idx := 43) (target := 1321) (by omega) hpc_st7 dec_43
    (pc_jal_fwd (idx := 43) (off := 5112) (target := 1321) (by decide) (by decide))
  have hval_sb : lay.inBase + 14797152 = lay.sb := by
    rw [lay.hsb_eq]; unfold muPrefixWords; norm_num
  have hx21_m0 : m0.getReg .x21 = BitVec.ofNat 64 lay.sb := by
    rw [hrm0 .x21, hx21_st7v, hval_sb]
  have hm0_s0 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x21 → m0.getReg r = s0.getReg r := by
    intro r h5 h6 h21
    rw [hrm0 r, hrm_st7 r h21, hrm_st6 r h5, hrm_st5 r h5, hrm_st4 r h5,
      hrm_st3 r h5, hrm_st2 r h5, hrm_st1 r]
  have hmem_m0_s0 : m0.mem = s0.mem :=
    hmm0.trans (hmm_st7.trans (hmm_st6.trans (hmm_st5.trans (hmm_st4.trans
      (hmm_st3.trans (hmm_st2.trans hmm_st1))))))
  -- 1321..1324: save inBase, outBase, inL, outL into sb + 112, 120, 96, 104
  obtain ⟨m1, rm1, hpcm1, hwr_m1, hfr_m1, hrm1⟩ := step_sd_ex (regions := regions) (s := m0)
    (idx := 1321) (addr := lay.sb + 112) (by omega) hpcm0 dec_1321
    (by rw [hx21_m0, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m2, rm2, hpcm2, hwr_m2, hfr_m2, hrm2⟩ := step_sd_ex (regions := regions) (s := m1)
    (idx := 1322) (addr := lay.sb + 120) (by omega) hpcm1 dec_1322
    (by rw [(hrm1 .x21).trans hx21_m0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr_m3, hfr_m3, hrm3⟩ := step_sd_ex (regions := regions) (s := m2)
    (idx := 1323) (addr := lay.sb + 96) (by omega) hpcm2 dec_1323
    (by rw [(hrm2 .x21).trans ((hrm1 .x21).trans hx21_m0), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m4, rm4, hpcm4, hwr_m4, hfr_m4, hrm4⟩ := step_sd_ex (regions := regions) (s := m3)
    (idx := 1324) (addr := lay.sb + 104) (by omega) hpcm3 dec_1324
    (by rw [(hrm3 .x21).trans ((hrm2 .x21).trans ((hrm1 .x21).trans hx21_m0)), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104w.1 hs104w.2.1 hs104w.2.2
  have hrm4_m0 : ∀ r, m4.getReg r = m0.getReg r := fun r =>
    (hrm4 r).trans ((hrm3 r).trans ((hrm2 r).trans (hrm1 r)))
  have hrm4_s0 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x21 → m4.getReg r = s0.getReg r := fun r h5 h6 h21 =>
    (hrm4_m0 r).trans (hm0_s0 r h5 h6 h21)
  have hmem_m4_s0 : MemExcept s0 m4 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) := by
    have h1 : MemExcept m0 m1 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m1 a ha (fun heq => hn (by subst heq; right; right; left; rfl))
    have h2 : MemExcept m1 m2 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m2 a ha (fun heq => hn (by subst heq; right; right; right; rfl))
    have h3 : MemExcept m2 m3 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m3 a ha (fun heq => hn (by subst heq; left; rfl))
    have h4 : MemExcept m3 m4 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m4 a ha (fun heq => hn (by subst heq; right; left; rfl))
    exact (((MemExcept.of_mem_eq hmem_m0_s0 _).trans h1).trans h2).trans (h3.trans h4)
  have h96_m4 : rdW m4 (lay.sb + 96) = BitVec.ofNat 64 inL := by
    rw [hfr_m4 (lay.sb + 96) (by omega) (by omega), hwr_m3,
      (hrm2 .x13).trans ((hrm1 .x13).trans ((hm0_s0 .x13 (by decide) (by decide) (by decide)).trans hx13))]
  have h104_m4 : rdW m4 (lay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hwr_m4, (hrm3 .x14).trans ((hrm2 .x14).trans ((hrm1 .x14).trans
      ((hm0_s0 .x14 (by decide) (by decide) (by decide)).trans hx14)))]
  have h112_m4 : rdW m4 (lay.sb + 112) = BitVec.ofNat 64 lay.inBase := by
    rw [hfr_m4 (lay.sb + 112) (by omega) (by omega), hfr_m3 (lay.sb + 112) (by omega) (by omega),
        hfr_m2 (lay.sb + 112) (by omega) (by omega), hwr_m1,
        (hm0_s0 .x10 (by decide) (by decide) (by decide)).trans hx10]
  have h120_m4 : rdW m4 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase := by
    rw [hfr_m4 (lay.sb + 120) (by omega) (by omega), hfr_m3 (lay.sb + 120) (by omega) (by omega),
        hwr_m2, (hrm1 .x11).trans ((hm0_s0 .x11 (by decide) (by decide) (by decide)).trans hx11)]
  -- 1325..1343: initialize all 12 FPRegs
  obtain ⟨r1, rr1, hpcr1, hmr1, hx8_r1, hrr1⟩ := step_addi_nat_ex (regions := regions) (idx := 1325) (rd := .x8) (off := 0)
    (by omega) hpcm4 dec_1325 ((hrm4_s0 .x12 (by decide) (by decide) (by decide)).trans hx12) (by decide) (by decide) (by decide)
  obtain ⟨r2, rr2, hpcr2, hmr2, hx9_r2, hrr2⟩ := step_li_nat_ex (regions := regions) (idx := 1326) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcr1 dec_1326 (by decide) (by decide) (by decide)
  obtain ⟨r3, rr3, hpcr3, hmr3, hx18_r3, hrr3⟩ := step_slli3_nat_ex (regions := regions) (idx := 1327) (rd := .x18)
    (by omega) hpcr2 dec_1327 hx9_r2 (by omega) (by decide)
  have hx21_m4 : m4.getReg .x21 = BitVec.ofNat 64 lay.sb :=
    (hrm4_m0 .x21).trans hx21_m0
  obtain ⟨r4, rr4, hpcr4, hmr4, hx21_r4, hrr4⟩ := step_addi_nat_ex (regions := regions) (idx := 1328) (rd := .x21) (off := 0)
    (by omega) hpcr3 dec_1328 ((hrr3 .x21 (by decide)).trans ((hrr2 .x21 (by decide)).trans ((hrr1 .x21 (by decide)).trans hx21_m4)))
    (by decide) (by decide) (by decide)
  obtain ⟨r5, rr5, hpcr5, hmr5, hx22_r5, hrr5⟩ := step_addi_nat_ex (regions := regions) (idx := 1329) (rd := .x22) (off := 256)
    (by omega) hpcr4 dec_1329 (by simpa using hx21_r4) (by decide) (by decide) (by decide)
  obtain ⟨r6, rr6, hpcr6, hmr6, hx5_r6, hrr6⟩ := step_li_nat_ex (regions := regions) (idx := 1330) (rd := .x5) (rd_nat := 21)
    (by omega) hpcr5 dec_1330 (by decide) (by decide) (by decide)
  have hx18_r6 : r6.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr6 .x18 (by decide)).trans ((hrr5 .x18 (by decide)).trans ((hrr4 .x18 (by decide)).trans hx18_r3))
  obtain ⟨r7, rr7, hpcr7, hmr7, hx5_r7, hrr7⟩ := step_mul_nat_ex (regions := regions) (idx := 1331) (rd := .x5)
    (by omega) hpcr6 dec_1331 hx5_r6 hx18_r6 (by decide)
  obtain ⟨r8, rr8, hpcr8, hmr8, hx19_r8, hrr8⟩ := step_add_nat_ex (regions := regions) (idx := 1332) (rd := .x19)
    (by omega) hpcr7 dec_1332 ((hrr7 .x22 (by decide)).trans ((hrr6 .x22 (by decide)).trans hx22_r5)) hx5_r7 (by decide)
  obtain ⟨r9, rr9, hpcr9, hmr9, hx5_r9, hrr9⟩ := step_li_nat_ex (regions := regions) (idx := 1333) (rd := .x5) (rd_nat := 8 * FP_L_B)
    (by omega) hpcr8 dec_1333 (by decide) (by decide) (by decide)
  have hx8_r9 : r9.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr9 .x8 (by decide)).trans ((hrr8 .x8 (by decide)).trans ((hrr7 .x8 (by decide)).trans ((hrr6 .x8 (by decide)).trans
      ((hrr5 .x8 (by decide)).trans ((hrr4 .x8 (by decide)).trans ((hrr3 .x8 (by decide)).trans ((hrr2 .x8 (by decide)).trans (by simpa using hx8_r1))))))))
  obtain ⟨r10, rr10, hpcr10, hmr10, hx27_r10, hrr10⟩ := step_mul_nat_ex (regions := regions) (idx := 1334) (rd := .x27)
    (by omega) hpcr9 dec_1334 hx8_r9 hx5_r9 (by decide)
  obtain ⟨r11, rr11, hpcr11, hmr11, hx5_r11, hrr11⟩ := step_mul_nat_ex (regions := regions) (idx := 1335) (rd := .x5)
    (by omega) hpcr10 dec_1335 ((hrr10 .x8 (by decide)).trans hx8_r9) hx27_r10 (by decide)
  obtain ⟨r12, rr12, hpcr12, hmr12, hx20_r12, hrr12⟩ := step_add_nat_ex (regions := regions) (idx := 1336) (rd := .x20)
    (by omega) hpcr11 dec_1336 ((hrr11 .x19 (by decide)).trans ((hrr10 .x19 (by decide)).trans ((hrr9 .x19 (by decide)).trans hx19_r8))) hx5_r11 (by decide)
  have hx20_r12' : r12.getReg .x20 = BitVec.ofNat 64 lay.btmpBase := by
    have h := hx20_r12
    exact h.trans (by congr 1; simp only [FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
  have hx8_r12 : r12.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr12 .x8 (by decide)).trans ((hrr11 .x8 (by decide)).trans ((hrr10 .x8 (by decide)).trans hx8_r9))
  have hx18_r12 : r12.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr12 .x18 (by decide)).trans ((hrr11 .x18 (by decide)).trans ((hrr10 .x18 (by decide)).trans ((hrr9 .x18 (by decide)).trans
      ((hrr8 .x18 (by decide)).trans ((hrr7 .x18 (by decide)).trans hx18_r6)))))
  obtain ⟨r13, rr13, hpcr13, hmr13, hx5_r13, hrr13⟩ := step_mul_nat_ex (regions := regions) (idx := 1337) (rd := .x5)
    (by omega) hpcr12 dec_1337 hx8_r12 hx18_r12 (by decide)
  have hx8_r13 : r13.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr13 .x8 (by decide)).trans hx8_r12
  have hx18_r13 : r13.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr13 .x18 (by decide)).trans hx18_r12
  obtain ⟨r14, rr14, hpcr14, hmr14, hx23_r14, hrr14⟩ := step_add_nat_ex (regions := regions) (idx := 1338) (rd := .x23)
    (by omega) hpcr13 dec_1338 ((hrr13 .x20 (by decide)).trans hx20_r12') hx5_r13 (by decide)
  have hx20_r14 : r14.getReg .x20 = BitVec.ofNat 64 lay.btmpBase :=
    (hrr14 .x20 (by decide)).trans ((hrr13 .x20 (by decide)).trans hx20_r12')
  have hx23_r14' : r14.getReg .x23 = BitVec.ofNat 64 lay.dBase := by
    simpa only [FPLayout.dBase] using hx23_r14
  obtain ⟨r15, rr15, hpcr15, hmr15, hx24_r15, hrr15⟩ := step_addi_nat_ex (regions := regions) (idx := 1339) (rd := .x24) (off := 0)
    (by omega) hpcr14 dec_1339 hx20_r14 (by decide) (by decide) (by decide)
  have hx24_r15' : r15.getReg .x24 = BitVec.ofNat 64 lay.rBase := by
    simpa only [Nat.add_zero, FPLayout.rBase] using hx24_r15
  obtain ⟨r16, rr16, hpcr16, hmr16, hx25_r16, hrr16⟩ := step_add_nat_ex (regions := regions) (idx := 1340) (rd := .x25)
    (by omega) hpcr15 dec_1340 ((hrr15 .x23 (by decide)).trans hx23_r14')
      ((hrr15 .x5 (by decide)).trans ((hrr14 .x5 (by decide)).trans hx5_r13)) (by decide)
  have hx25_r16' : r16.getReg .x25 = BitVec.ofNat 64 lay.muRowBase := by
    simpa only [FPLayout.muRowBase] using hx25_r16
  obtain ⟨r17, rr17, hpcr17, hmr17, hx5_r17, hrr17⟩ := step_li_nat_ex (regions := regions) (idx := 1341) (rd := .x5) (rd_nat := 0)
    (by omega) hpcr16 dec_1341 (by decide) (by decide) (by decide)
  obtain ⟨r18, rr18, hpcr18, hmr18, hx5_r18, hrr18⟩ := step_li_nat_ex (regions := regions) (idx := 1342) (rd := .x5) (rd_nat := 0)
    (by omega) hpcr17 dec_1342 (by decide) (by decide) (by decide)
  have hx10_r18 : r18.getReg .x10 = BitVec.ofNat 64 lay.inBase := by
    rw [hrr18 .x10 (by decide), hrr17 .x10 (by decide), hrr16 .x10 (by decide),
      hrr15 .x10 (by decide), hrr14 .x10 (by decide), hrr13 .x10 (by decide),
      hrr12 .x10 (by decide), hrr11 .x10 (by decide), hrr10 .x10 (by decide),
      hrr9 .x10 (by decide), hrr8 .x10 (by decide), hrr7 .x10 (by decide),
      hrr6 .x10 (by decide), hrr5 .x10 (by decide), hrr4 .x10 (by decide),
      hrr3 .x10 (by decide), hrr2 .x10 (by decide), hrr1 .x10 (by decide)]
    exact (hrm4_m0 .x10).trans ((hm0_s0 .x10 (by decide) (by decide) (by decide)).trans hx10)
  obtain ⟨r19, rr19, hpcr19, hmr19, hx26_r19, hrr19⟩ := step_addi_nat_ex (regions := regions) (idx := 1343) (rd := .x26) (off := 0)
    (by omega) hpcr18 dec_1343 hx10_r18 (by decide) (by decide) (by decide)
  have hmr19_m4 : r19.mem = m4.mem :=
    hmr19.trans (hmr18.trans (hmr17.trans (hmr16.trans (hmr15.trans (hmr14.trans (hmr13.trans (hmr12.trans (hmr11.trans
      (hmr10.trans (hmr9.trans (hmr8.trans (hmr7.trans (hmr6.trans (hmr5.trans (hmr4.trans (hmr3.trans (hmr2.trans hmr1)))))))))))))))))
  have hregs_r19 : FPRegs lay r19 := {
    hx8  := (hrr19 .x8 (by decide)).trans ((hrr18 .x8 (by decide)).trans ((hrr17 .x8 (by decide)).trans ((hrr16 .x8 (by decide)).trans ((hrr15 .x8 (by decide)).trans ((hrr14 .x8 (by decide)).trans hx8_r13)))))
    hx9  := (hrr19 .x9 (by decide)).trans ((hrr18 .x9 (by decide)).trans ((hrr17 .x9 (by decide)).trans ((hrr16 .x9 (by decide)).trans ((hrr15 .x9 (by decide)).trans ((hrr14 .x9 (by decide)).trans ((hrr13 .x9 (by decide)).trans ((hrr12 .x9 (by decide)).trans ((hrr11 .x9 (by decide)).trans ((hrr10 .x9 (by decide)).trans ((hrr9 .x9 (by decide)).trans ((hrr8 .x9 (by decide)).trans ((hrr7 .x9 (by decide)).trans ((hrr6 .x9 (by decide)).trans ((hrr5 .x9 (by decide)).trans ((hrr4 .x9 (by decide)).trans ((hrr3 .x9 (by decide)).trans hx9_r2))))))))))))))))
    hx18 := (hrr19 .x18 (by decide)).trans ((hrr18 .x18 (by decide)).trans ((hrr17 .x18 (by decide)).trans ((hrr16 .x18 (by decide)).trans ((hrr15 .x18 (by decide)).trans ((hrr14 .x18 (by decide)).trans hx18_r13)))))
    hx19 := ((hrr19 .x19 (by decide)).trans ((hrr18 .x19 (by decide)).trans ((hrr17 .x19 (by decide)).trans ((hrr16 .x19 (by decide)).trans ((hrr15 .x19 (by decide)).trans ((hrr14 .x19 (by decide)).trans ((hrr13 .x19 (by decide)).trans ((hrr12 .x19 (by decide)).trans ((hrr11 .x19 (by decide)).trans ((hrr10 .x19 (by decide)).trans ((hrr9 .x19 (by decide)).trans hx19_r8))))))))))).trans (by simp [FPLayout.bBase, FPLayout.tb])
    hx20 := (hrr19 .x20 (by decide)).trans ((hrr18 .x20 (by decide)).trans ((hrr17 .x20 (by decide)).trans ((hrr16 .x20 (by decide)).trans ((hrr15 .x20 (by decide)).trans hx20_r14))))
    hx21 := ((hrr19 .x21 (by decide)).trans ((hrr18 .x21 (by decide)).trans ((hrr17 .x21 (by decide)).trans ((hrr16 .x21 (by decide)).trans ((hrr15 .x21 (by decide)).trans ((hrr14 .x21 (by decide)).trans ((hrr13 .x21 (by decide)).trans ((hrr12 .x21 (by decide)).trans ((hrr11 .x21 (by decide)).trans ((hrr10 .x21 (by decide)).trans ((hrr9 .x21 (by decide)).trans ((hrr8 .x21 (by decide)).trans ((hrr7 .x21 (by decide)).trans ((hrr6 .x21 (by decide)).trans ((hrr5 .x21 (by decide)).trans hx21_r4))))))))))))))).trans (by simp)
    hx22 := ((hrr19 .x22 (by decide)).trans ((hrr18 .x22 (by decide)).trans ((hrr17 .x22 (by decide)).trans ((hrr16 .x22 (by decide)).trans ((hrr15 .x22 (by decide)).trans ((hrr14 .x22 (by decide)).trans ((hrr13 .x22 (by decide)).trans ((hrr12 .x22 (by decide)).trans ((hrr11 .x22 (by decide)).trans ((hrr10 .x22 (by decide)).trans ((hrr9 .x22 (by decide)).trans ((hrr8 .x22 (by decide)).trans ((hrr7 .x22 (by decide)).trans ((hrr6 .x22 (by decide)).trans hx22_r5)))))))))))))).trans (by simp [FPLayout.tb])
    hx23 := (hrr19 .x23 (by decide)).trans ((hrr18 .x23 (by decide)).trans ((hrr17 .x23 (by decide)).trans ((hrr16 .x23 (by decide)).trans ((hrr15 .x23 (by decide)).trans hx23_r14'))))
    hx24 := (hrr19 .x24 (by decide)).trans ((hrr18 .x24 (by decide)).trans ((hrr17 .x24 (by decide)).trans ((hrr16 .x24 (by decide)).trans hx24_r15')))
    hx25 := (hrr19 .x25 (by decide)).trans ((hrr18 .x25 (by decide)).trans ((hrr17 .x25 (by decide)).trans hx25_r16'))
    hx26 := (by simpa [FPLayout.muLo] using hx26_r19)
    hx27 := ((hrr19 .x27 (by decide)).trans ((hrr18 .x27 (by decide)).trans ((hrr17 .x27 (by decide)).trans ((hrr16 .x27 (by decide)).trans ((hrr15 .x27 (by decide)).trans ((hrr14 .x27 (by decide)).trans ((hrr13 .x27 (by decide)).trans ((hrr12 .x27 (by decide)).trans ((hrr11 .x27 (by decide)).trans hx27_r10))))))))).trans (by congr 1; simp only [FPLayout.bStride]; ring) }
  -- 1344..1349: bi_set_i64(slot 20, 1, FP_L_W) -> T_ONE := 1
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_li_nat_ex (regions := regions) (idx := 1344) (rd := .x10) (rd_nat := 20)
    (by omega) hpcr19 dec_1344 (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_mul_nat_ex (regions := regions) (idx := 1345) (rd := .x10)
    (by omega) hpct1 dec_1345 hx10_t1 ((hrt1 .x18 (by decide)).trans hregs_r19.hx18) (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx10_t3, hrt3⟩ := step_add_nat_ex (regions := regions) (idx := 1346) (rd := .x10)
    (by omega) hpct2 dec_1346 ((hrt2 .x22 (by decide)).trans ((hrt1 .x22 (by decide)).trans hregs_r19.hx22)) hx10_t2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_li_nat_ex (regions := regions) (idx := 1347) (rd := .x11) (rd_nat := 1)
    (by omega) hpct3 dec_1347 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx12_t5, hrt5⟩ := step_addi_nat_ex (regions := regions) (idx := 1348) (rd := .x12) (off := 0)
    (by omega) hpct4 dec_1348
    ((hrt4 .x9 (by decide)).trans ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans hregs_r19.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx1_t6, hrt6⟩ := step_jal_ex (regions := regions) (s := t5)
    (idx := 1349) (target := 109) (rd := .x1) (by omega) hpct5 dec_1349
    (pc_jal_bwd (idx := 1349) (off := 2092192) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmt6_m4 : t6.mem = m4.mem := (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))).trans hmr19_m4
  have hregs_t6 : FPRegs lay t6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt6 r hne.2.2.2).trans ((hrt5 r hne.2.2.1).trans ((hrt4 r hne.2.1).trans
        ((hrt3 r hne.1).trans ((hrt2 r hne.1).trans (hrt1 r hne.1)))))) hregs_r19
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  obtain ⟨t7, rt7, hpct7, hreg_t7, hmem_t7, hset_t7⟩ := run_bi_set_i64 (regions := regions) (s := t6)
    (dst := lay.slot 20) (L := FP_L_W) (ret := 1350) (val := BitVec.ofNat 64 1)
    hslot20_ok hW_pos (by omega) (by omega) hpct6 hx1_t6
    (((hrt6 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans hx10_t3))).trans (by simp [FPLayout.slot]))
    ((hrt6 .x11 (by decide)).trans ((hrt5 .x11 (by decide)).trans hx11_t4))
    ((hrt6 .x12 (by decide)).trans (by simpa using hx12_t5))
  have hregs_t7 : FPRegs lay t7 := FPRegs.of_leaf hreg_t7 hregs_t6
  have htone_t7 : getS t7 (lay.slot 20) FP_L_W = 1 := by rw [hset_t7]; decide
  -- 1350..1351: sb + 64 := 0; run in_i_loop
  obtain ⟨t8, rt8, hpct8, hmt8, hx5_t8, hrt8⟩ := step_li_nat_ex (regions := regions) (idx := 1350) (rd := .x5) (rd_nat := 0)
    (by omega) hpct7 dec_1350 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hpct9, hwr_t9, hfr_t9, hrt9⟩ := step_sd_ex (regions := regions) (s := t8)
    (idx := 1351) (addr := lay.sb + 64) (by omega) hpct8 dec_1351
    (by rw [(hrt8 .x21 (by decide)).trans hregs_t7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs_t9 : FPRegs lay t9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt9 r).trans (hrt8 r hne5)) hregs_t7
  have hmem_t9_m4 : MemExcept m4 t9 (fun a => a = lay.sb + 64 ∨ InRange a (lay.slot 20) (lay.slot 20 + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hmt6_m4 _).trans ((MemExcept.of_memOnlyIn_range hmem_t7).mono fun _ h => Or.inr h)).trans
      ((MemExcept.of_mem_eq hmt8 _).trans (fun a ha hn => hfr_t9 a ha (fun heq => hn (by subst heq; left; rfl))))
  obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hB0_u1⟩ := in_i_loop lay p B0 k 0 t9 (by omega) hpct9 hregs_t9
    (hwr_t9.trans hx5_t8)
    (by rw [hmem_t9_m4 (lay.sb + 96) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h96_m4])
    (by rw [hmem_t9_m4 (lay.sb + 112) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h112_m4])
    (fun r u hr hu => by
      have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1
        rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
      have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1
        rw [Nat.add_mul, one_mul] at h2; exact h2)
      rw [hmem_t9_m4.getS_eq hok_ru.lt_pow64 (fun w hw h => by
            rcases h with h|h
            · omega
            · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega),
          hmem_m4_s0.getS_eq hok_ru.lt_pow64 (fun w hw h => by rcases h with h|h|h|h <;> omega)]
      exact hin_mem r u hr hu)
    (fun r c hr hc => by omega)
  have h104_u1 : rdW u1 (lay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hmem_u1 (lay.sb + 104) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega),
        hmem_t9_m4 (lay.sb + 104) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h104_m4]
  have h120_u1 : rdW u1 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase := by
    rw [hmem_u1 (lay.sb + 120) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega),
        hmem_t9_m4 (lay.sb + 120) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h120_m4]
  have htone_u1 : getS u1 (lay.slot 20) FP_L_W = 1 := by
    have h_t9_t7 : getS t9 (lay.slot 20) FP_L_W = getS t7 (lay.slot 20) FP_L_W :=
      getS_congr fun w hw => by
        rw [hfr_t9 (lay.slot 20 + 8 * w) (by have := hslot20_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
            rdW_of_mem_eq hmt8 _]
    rw [hmem_u1.getS_eq hslot20_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.bBase] at h; omega),
        h_t9_t7, htone_t7]
  -- 1382..1384: if k < 2 skip fplll_run, else JAL fplll_run (967)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 1382) (rd := .x5) (rd_nat := 2)
    (by omega) hpcu1 dec_1382 (by decide) (by decide) (by decide)
  have hx8_u2 : u2.getReg .x8 = BitVec.ofNat 64 k := (hru2 .x8 (by decide)).trans hregs_u1.hx8
  have hregs_u2 : FPRegs lay u2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hru2 r hne5) hregs_u1
  -- Merge k = 1 and k ≥ 2 into post-LLL state v1 at pc = 1385 (lbl_out_start)
  have hpost_lll : ∃ (v1 : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions u2 v1
        (17 + cyFPLLLRef k swapBudget1 + cyFPLLLRef k (swapBudget2 k))
        (17 + cyFPLLLRef k swapBudget1 + cyFPLLLRef k (swapBudget2 k)) ∧
      v1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_start) ∧
      FPRegs lay v1 ∧
      rdW v1 (lay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW v1 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) ∧
      (∀ c (hc : c < k), getS v1 (lay.bAddr 0 c) FP_L_B = Bf ⟨0, by omega⟩ ⟨c, hc⟩) := by
    by_cases hk2 : 2 ≤ k
    · -- Branch k ≥ 2: BLT not taken -> 1384 JAL x0, 1406 (2-stage trampoline)
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1384) (by omega) hpcu2 dec_1383
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx8_u2, hx5_u2, bv64_bge_true_of_ge (i := k) (L := 2) hk2 hk_lt63, hpcu2, pc_add4]; rfl)
      obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_j_ex (regions := regions) (s := u3)
        (idx := 1384) (target := 1) (by omega) hpcu3 dec_1384
        (pc_jal_bwd (idx := 1384) (off := 2091620) (target := 1) (by decide) (by decide) (by omega) (by omega))
      -- 1..3: sb+240 := 1931; JAL x1, fplll_run (967), ret = 4
      obtain ⟨t1, rtr1, hpct1, hmt1, hx5_t1, hx1_t1, hrt1⟩ := run_stage1_delta_num (regions := regions) (s := u4) hpcu4
      obtain ⟨t2, rtr2, hpct2, hwr_t2, hfr_t2, hrt2⟩ := step_sd_ex (regions := regions) (s := t1)
        (idx := 2) (addr := lay.sb + 240) (by omega) hpct1 dec_2
        (by rw [(hrt1 .x21 (by decide) (by decide)).trans ((hru4 .x21).trans ((hru3 .x21).trans hregs_u2.hx21)),
                show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hs240w.1 hs240w.2.1 hs240w.2.2
      obtain ⟨t3, rtr3, hpct3, hmt3, hx1_t3, hrt3⟩ := step_jal_ex (regions := regions) (s := t2)
        (idx := 3) (target := 967) (rd := .x1) (by omega) hpct2 dec_3
        (pc_jal_fwd (idx := 3) (off := 3856) (target := 967) (by decide) (by decide)) (by decide)
      have hmt3_u1 : MemExcept u1 t3 (fun a => a = lay.sb + 240) :=
        ((MemExcept.of_mem_eq (hmt1.trans (hmu4.trans (hmu3.trans hmu2))) _).trans
          (fun a ha hn => hfr_t2 a ha hn)).trans (MemExcept.of_mem_eq hmt3 _)
      have hregs_t3 : FPRegs lay t3 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x1 ∧ r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt3 r hne.1).trans ((hrt2 r).trans ((hrt1 r hne.1 hne.2).trans ((hru4 r).trans (hru3 r))))) hregs_u2
      have h240_t3 : rdW t3 (lay.sb + 240) = BitVec.ofNat 64 p1.delta_num := by
        rw [rdW_of_mem_eq hmt3 _, hwr_t2, hx5_t1, hdelta1_eq]
      -- Stage 1: fplll_run with p1 (delta = 966/1000, phiMinQ = 1)
      have hphi_min1 : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
          (1 : ℚ) ≤ (lllPhi (gramMat Bf) : ℚ) := fun Bf _ hdetf => by
        exact_mod_cast lllPhi_pos Bf hdetf
      have hS_init1 : ∀ j, 1 ≤ j → j < k →
          (p1.d_swap_num : ℚ) ^ (swapBudget1 j) * (bD (gramMat B0) j : ℚ) <
            (p1.d_swap_den : ℚ) ^ (swapBudget1 j) * (fun _ : Nat => (1 : ℚ)) j := by
        intro j hj1 hjk
        simpa using hswap1 j hj1 hjk
      have hL1 : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
          ∀ j, 1 ≤ j → j < k → (fun _ : Nat => (1 : ℚ)) j ≤ (bD (gramMat Bf) j : ℚ) := by
        intro Bf _ hdetB j _ hjk
        have hI : (1 : Int) ≤ bD (gramMat Bf) j := by
          have h : (0 : Int) < bD (gramMat Bf) j :=
            bD_gram_pos Bf hdetB (m := j) (by omega)
          omega
        change (1 : ℚ) ≤ (bD (gramMat Bf) j : ℚ)
        exact_mod_cast hI
      obtain ⟨w1, B1, MU1, D1, rw1, hpcw1, hregs_w1, hmem_w1, hlat1, hinv1, hgs1, hB1_mem⟩ :=
        run_fplll_run lay p1 B0 1 hphi_min1 hden1_eq (maxSwaps := maxSwaps1) (ret := 4) hk2 (by omega)
          hdet0 hrows0 (hphi0_1 hk2) swapBudget1 (fun _ : Nat => (1 : ℚ)) hL1 hS_init1
          hpct3 hx1_t3 hregs_t3 h240_t3
          (by rw [hmt3_u1.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
                (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega)]; exact htone_u1)
          (fun r c hr hc => by
            rw [hmt3_u1.getS_eq (lay.bAddr_ok hr hc).lt_pow64
              (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]
            exact hB0_u1 r c hr hc)
      -- Bridge Stage 1 output to Stage 2 input bounds
      have hk512 : k ≤ 512 := hkN
      have hrows1 : ∀ r (hr : r < k), rowSqQ B1 r hr ≤ p2.M_sq_0 := by
        rw [hM2_eq]
        exact stage1_rowSqQ_le_pow563 hinv1.hdet hk512 (fun r hr => by simpa [hM1_eq] using hgs1 r hr) hinv1.hmu
      obtain ⟨phiMinQ2, hphi_min2, hphi0_2⟩ :=
        hstage2_phi B1 hk2 hinv1.hdet (fun a ha => hinv1.hlov a ha)
      -- 4..6: sb+240 := 1977; JAL x1, fplll_run (967), ret = 7
      obtain ⟨w2, rw2, hpcw2, hmw2, hx5_w2, hx1_w2, hrw2⟩ := run_stage2_delta_num (regions := regions) (s := w1) hpcw1
      obtain ⟨w3, rw3, hpcw3, hwr_w3, hfr_w3, hrw3⟩ := step_sd_ex (regions := regions) (s := w2)
        (idx := 5) (addr := lay.sb + 240) (by omega) hpcw2 dec_5
        (by rw [(hrw2 .x21 (by decide) (by decide)).trans hregs_w1.hx21,
                show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hs240w.1 hs240w.2.1 hs240w.2.2
      obtain ⟨w4, rw4, hpcw4, hmw4, hx1_w4, hrw4⟩ := step_jal_ex (regions := regions) (s := w3)
        (idx := 6) (target := 967) (rd := .x1) (by omega) hpcw3 dec_6
        (pc_jal_fwd (idx := 6) (off := 3844) (target := 967) (by decide) (by decide)) (by decide)
      have hmw4_w1 : MemExcept w1 w4 (fun a => a = lay.sb + 240) :=
        ((MemExcept.of_mem_eq hmw2 _).trans (fun a ha hn => hfr_w3 a ha hn)).trans (MemExcept.of_mem_eq hmw4 _)
      have hregs_w4 : FPRegs lay w4 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x1 ∧ r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrw4 r hne.1).trans ((hrw3 r).trans (hrw2 r hne.1 hne.2))) hregs_w1
      have h240_w4 : rdW w4 (lay.sb + 240) = BitVec.ofNat 64 p2.delta_num := by
        rw [rdW_of_mem_eq hmw4 _, hwr_w3, hx5_w2, hdelta2_eq]
      have htone_w1 : getS w1 (lay.slot 20) FP_L_W = 1 := by
        rw [hmem_w1.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
              (fun t ht h => by
                rcases h with h|h
                · simp only [FPLayout.slot, FPLayout.tb] at h; omega
                · rcases h with h|h|h|h
                  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
                  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
                  · exact not_fpLovMod_tone lay ht (Or.inr (Or.inl h))
                  · simp only [InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb] at h; omega),
            hmt3_u1.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
              (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone_u1]
      let L2 : Nat → ℚ := fun j => (bD (gramMat B1) j : ℚ) / (p1.alpha : ℚ) ^ (j * (k - j))
      have halpha1_pos : (0 : ℚ) < (p1.alpha : ℚ) := by linarith [p1.halpha_ge]
      have hL2 : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B1 → (Matrix.of Bf).det ≠ 0 →
          ∀ j, 1 ≤ j → j < k → L2 j ≤ (bD (gramMat Bf) j : ℚ) := by
        intro Bf hlatB hdetf j hj1 hjk
        have hdetB1 : (Matrix.of B1).det ≠ 0 := hinv1.hdet
        obtain ⟨U, hUdet, hUB⟩ := ProgressiveLLL.sameRowLat_exists_unimodular hdetB1 hdetf hlatB
        have hle := ProgressiveLLL.bD_ratio_le_of_ratio (α := p1.alpha) B1 Bf U p1.halpha_ge hdetB1
          (fun a ha => hinv1.hlov a ha) hUdet hUB hj1 hjk
        have hpowpos : 0 < (p1.alpha : ℚ) ^ (j * (k - j)) := pow_pos halpha1_pos _
        dsimp only [L2]
        rw [div_le_iff₀ hpowpos]
        linarith [hle, mul_comm ((p1.alpha : ℚ) ^ (j * (k - j))) (bD (gramMat Bf) j : ℚ)]
      have hS_init2' : ∀ j, 1 ≤ j → j < k →
          (p2.d_swap_num : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ) <
            (p2.d_swap_den : ℚ) ^ (swapBudget2 k j) * L2 j := by
        intro j hj1 hjk
        have hpos : 0 < (bD (gramMat B1) j : ℚ) := by
          have h : (0 : ℤ) < bD (gramMat B1) j :=
            bD_gram_pos B1 hinv1.hdet (m := j) (by omega)
          exact_mod_cast h
        have hpowpos : 0 < (p1.alpha : ℚ) ^ (j * (k - j)) := pow_pos halpha1_pos _
        have hgiven := hswap2 j hj1 hjk
        have hA : (p2.d_swap_num : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ) *
            (p1.alpha : ℚ) ^ (j * (k - j)) <
            (p2.d_swap_den : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ) := by
          have h1 := mul_lt_mul_of_pos_right hgiven hpos
          calc ((p2.d_swap_num : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ)) *
                (p1.alpha : ℚ) ^ (j * (k - j))
              = ((p2.d_swap_num : ℚ) ^ (swapBudget2 k j) * (p1.alpha : ℚ) ^ (j * (k - j))) *
                  (bD (gramMat B1) j : ℚ) := by ring
            _ < (p2.d_swap_den : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ) := h1
        dsimp only [L2]
        rw [show (p2.d_swap_den : ℚ) ^ (swapBudget2 k j) *
              ((bD (gramMat B1) j : ℚ) / (p1.alpha : ℚ) ^ (j * (k - j))) =
            ((p2.d_swap_den : ℚ) ^ (swapBudget2 k j) * (bD (gramMat B1) j : ℚ)) /
              (p1.alpha : ℚ) ^ (j * (k - j)) by ring]
        exact (lt_div_iff₀ hpowpos).mpr hA
      -- Stage 2: fplll_run with p2 (delta = 993/1000, phiMinQ = phiMinQ2)
      obtain ⟨w5, Bf, MUf, Df, rw5, hpcw5, hregs_w5, hmem_w5, hlat2, hinv2, _, hBf⟩ :=
        run_fplll_run lay p2 B1 phiMinQ2 hphi_min2 hden2_eq (maxSwaps := maxSwaps2) (ret := 7) hk2 (by omega)
          hinv1.hdet hrows1 hphi0_2 (swapBudget2 k) L2 hL2 hS_init2'
          hpcw4 hx1_w4 hregs_w4 h240_w4
          (by rw [hmw4_w1.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
                (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega)]; exact htone_w1)
          (fun r c hr hc => by
            rw [hmw4_w1.getS_eq (lay.bAddr_ok hr hc).lt_pow64
              (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]
            exact hB1_mem r c hr hc)
      -- 7: JAL x0, 1385 (lbl_out_start)
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_j_ex (regions := regions) (s := w5)
        (idx := 7) (target := 1385) (by omega) hpcw5 dec_7
        (pc_jal_fwd (idx := 7) (off := 5512) (target := 1385) (by decide) (by decide))
      have hrun_all :=
        ((((((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact ru4)).thenDo
          (GuardedRunsLe.of_exact rtr1)).thenDo (GuardedRunsLe.of_exact rtr2)).thenDo
          (GuardedRunsLe.of_exact rtr3)).thenDo rw1).thenDo
        (((((GuardedRunsLe.of_exact rw2).thenDo (GuardedRunsLe.of_exact rw3)).thenDo
          (GuardedRunsLe.of_exact rw4)).thenDo rw5).thenDo (GuardedRunsLe.of_exact rv1))
      have hnot_104_loop := not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))
      have hnot_120_loop := not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      refine ⟨v1, Bf, hrun_all.mono (by omega) (by omega),
        hpcv1, FPRegs.of_sregs (fun r _ => hrv1 r) hregs_w5,
        by rw [rdW_of_mem_eq hmv1 _,
               hmem_w5 (lay.sb + 104) (by omega) (fun h => by rcases h with h|h; omega; exact hnot_104_loop h),
               hmw4_w1 (lay.sb + 104) (by omega) (by omega),
               hmem_w1 (lay.sb + 104) (by omega) (fun h => by rcases h with h|h; omega; exact hnot_104_loop h),
               hmt3_u1 (lay.sb + 104) (by omega) (by omega), h104_u1],
        by rw [rdW_of_mem_eq hmv1 _,
               hmem_w5 (lay.sb + 120) (by omega) (fun h => by rcases h with h|h; omega; exact hnot_120_loop h),
               hmw4_w1 (lay.sb + 120) (by omega) (by omega),
               hmem_w1 (lay.sb + 120) (by omega) (fun h => by rcases h with h|h; omega; exact hnot_120_loop h),
               hmt3_u1 (lay.sb + 120) (by omega) (by omega), h120_u1],
        sameRowLat_trans hlat2 hlat1, hinv2.hdet, fun a ha => hinv2.hlov a ha,
        fun c hc => by rw [getS_of_mem_eq hmv1 _ _]; exact hBf 0 c (by omega) hc⟩
    · -- Branch k = 1: BLT taken -> 1385 (lbl_out_start)
      have hk_eq1 : k = 1 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1385) (by omega) hpcu2 dec_1383
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx8_u2, hx5_u2, hk_eq1, show (BitVec.ofNat 64 1).slt (BitVec.ofNat 64 2) = true by decide, hpcu2]
          simp only [ite_true]
          exact congrArg (u2.setPC) (pc_branch_fwd (idx := 1383) (off := 8) (target := 1385) (by decide) (by omega)))
      have hmv1_u1 : v1.mem = u1.mem := hmv1.trans hmu2
      refine ⟨v1, B0, (GuardedRunsLe.of_exact rv1).mono (by omega) (by omega),
        hpcv1, FPRegs.of_sregs (fun r _ => hrv1 r) hregs_u2,
        by rw [rdW_of_mem_eq hmv1_u1 _, h104_u1],
        by rw [rdW_of_mem_eq hmv1_u1 _, h120_u1],
        sameRowLat_refl B0, hdet0, fun a ha => by omega,
        fun c hc => by rw [getS_of_mem_eq hmv1_u1 _ _]; exact hB0_u1 0 c (by omega) hc⟩
  obtain ⟨v1, Bf, rv1, hpcv1, hregs_v1, h104_v1, h120_v1, hlatf, hdetf, hlovf, hBf0⟩ := hpost_lll
  -- 1385..1386: sb + 232 := 0; out_c_loop; 1403..1405: LI x5 1; LI x10 0; ECALL
  obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ := step_li_nat_ex (regions := regions) (idx := 1385) (rd := .x5) (rd_nat := 0)
    (by omega) hpcv1 dec_1385 (by decide) (by decide) (by decide)
  obtain ⟨v3, rv3, hpcv3, hwr_v3, hfr_v3, hrv3⟩ := step_sd_ex (regions := regions) (s := v2)
    (idx := 1386) (addr := lay.sb + 232) (by omega) hpcv2 dec_1386
    (by rw [(hrv2 .x21 (by decide)).trans hregs_v1.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs_v3 : FPRegs lay v3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrv3 r).trans (hrv2 r hne5)) hregs_v1
  have hmem_v3_v1 : MemExcept v1 v3 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hmv2 _).trans (fun a ha hn => hfr_v3 a ha hn)
  obtain ⟨v4, rv4, hpcv4, _, hout_v4⟩ := out_c_loop lay p (Bf ⟨0, by omega⟩) (hout_fit Bf hlatf hdetf hlovf)
    k 0 v3 (by omega) hpcv3 hregs_v3
    (by rw [hmem_v3_v1 (lay.sb + 104) (by omega) (by omega), h104_v1])
    (by rw [hmem_v3_v1 (lay.sb + 120) (by omega) (by omega), h120_v1])
    (hwr_v3.trans hx5_v2)
    (fun t ht => by rw [hmem_v3_v1.getS_eq (lay.bAddr_ok (by omega) ht).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hBf0 t ht)
    (fun t ht => by omega)
  -- 1403..1404: LI x5, 1; LI x10, 0 -> pc = 1405 (ECALL)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx5_v5, hrv5⟩ := step_li_nat_ex (regions := regions) (idx := 1403) (rd := .x5) (rd_nat := 1)
    (by omega) hpcv4 dec_1403 (by decide) (by decide) (by decide)
  obtain ⟨sf, rvf, hpcf, hmf, hx10_f, hrf⟩ := step_li_nat_ex (regions := regions) (idx := 1404) (rd := .x10) (rd_nat := 0)
    (by omega) hpcv5 dec_1404 (by decide) (by decide) (by decide)
  have hr_pref := ((((((GuardedRunsLe.of_exact rst1).thenDo (GuardedRunsLe.of_exact rst2)).thenDo (GuardedRunsLe.of_exact rst3)).thenDo (GuardedRunsLe.of_exact rst4)).thenDo (GuardedRunsLe.of_exact rst5)).thenDo (GuardedRunsLe.of_exact rst6)).thenDo (GuardedRunsLe.of_exact rst7)
  have hr_m := ((((GuardedRunsLe.of_exact rm0).thenDo (GuardedRunsLe.of_exact rm1)).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)
  have hr_r1 := (((((((((GuardedRunsLe.of_exact rr1).thenDo (GuardedRunsLe.of_exact rr2)).thenDo (GuardedRunsLe.of_exact rr3)).thenDo (GuardedRunsLe.of_exact rr4)).thenDo (GuardedRunsLe.of_exact rr5)).thenDo (GuardedRunsLe.of_exact rr6)).thenDo (GuardedRunsLe.of_exact rr7)).thenDo (GuardedRunsLe.of_exact rr8)).thenDo (GuardedRunsLe.of_exact rr9)).thenDo (GuardedRunsLe.of_exact rr10)
  have hr_r2 := ((((((((GuardedRunsLe.of_exact rr11).thenDo (GuardedRunsLe.of_exact rr12)).thenDo (GuardedRunsLe.of_exact rr13)).thenDo (GuardedRunsLe.of_exact rr14)).thenDo (GuardedRunsLe.of_exact rr15)).thenDo (GuardedRunsLe.of_exact rr16)).thenDo (GuardedRunsLe.of_exact rr17)).thenDo (GuardedRunsLe.of_exact rr18)).thenDo (GuardedRunsLe.of_exact rr19)
  have hr_t := (((((((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)).thenDo rt7).thenDo ((GuardedRunsLe.of_exact rt8).thenDo (GuardedRunsLe.of_exact rt9))
  have hr_u := (((hr_m.thenDo (hr_r1.thenDo hr_r2)).thenDo hr_t).thenDo ru1).thenDo (GuardedRunsLe.of_exact ru2)
  have hr_v := ((rv1.thenDo ((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3))).thenDo rv4).thenDo ((GuardedRunsLe.of_exact rv5).thenDo (GuardedRunsLe.of_exact rvf))
  refine ⟨sf, Bf, (hr_pref.thenDo (hr_u.thenDo hr_v)).mono
      (by unfold cyMainRef; omega) (by unfold cyMainRef; omega),
    fetch_of_code image sf 1405 (.base .ECALL) (by omega) hpcf dec_1405,
    (hrf .x5 (by decide)).trans hx5_v5, hx10_f, hlatf, hdetf, hlovf,
    fun c hc => by rw [getS_of_mem_eq (hmf.trans hmv5) _ _]; exact hout_v4 c hc⟩

end HermiteSVP.Gen
