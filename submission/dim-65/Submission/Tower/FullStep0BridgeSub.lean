import Submission.Tower.FullStep0UVec28
import Submission.Step0.Step0Run

/-!
# Step 0 Bridge Math, Certificates & Wide Post-LLL Helpers (`FullStep0BridgeSub`)

Pure-math certificates and wide tight-op helpers used by `FullStep0Bridge.lean`:
1. **Kernel-verified certificates (`decide`):**
   - `blichfeldt_le_230_of_le_28`: `∀ q ∈ [2..28]`, Blichfeldt constant `≤ 230000 / 100000`
     (giving both `≤ GAMMA_NUM / GAMMA_DEN` for `small28` AND `≤ exp(bmaxLogBound 40 / SCALE)`
     after `32`-fold prefix-drop slack for `j_s8p28`!).
   - `cert_step0_bmax_sub`: `∀ m ∈ [40..65], ∀ n ∈ [29..m]`, `evalPrunedDBKZ 28 4 ... n = some v`
     with `v + (if n = m then 0 else 2 * LOG_SLACK_UB) ≤ bmaxLogBound m`.
   - `bmaxLogBound_mono`, `bCap_le_two_pow_78`.
2. **Prefix-drop suffix geometric mean & memory decoding:**
   - `suffix_det2m_of_no_drop`: exact `(∏_{i=j}^{m-1} gsSqR B i)^{1/(m-j)} ≤ (10001/10000)^{2*j/(m-j)} * det2m`.
   - `getU_d0_hi2_eq_sqNorm`: extracts `∑ c, (B 0 c)^2` from `D[0][6..7]` when `gsSqQ B 0 < 2^128`.
   - `rdW_toInt_eq_getS4_of_abs_lt`: recovers signed `int64` word from 4-limb signed `PB0` entry.
   - `rowSqQ_le_two_pow_83_of_sr`: size-reduced rows with `gsSqQ ≤ 2^78` have `rowSqQ ≤ 2^83`.
3. **Wide `j_postLLL(0, m)` with prefix-cap preservation (`step0_postLLL_cap_wide`) & `step0_fpCholRefresh_lo0`:**
   - Wraps `lllTightContract` (`M_sq = 2^213, S1 = 2^110, G = fun _ => 1`) preserving
     `∀ t ≤ jCap, (gsSqQ B t _ : ℝ) ≤ B_cap` across every Lovász swap!
   - `step0_fpCholRefresh_lo0`: refreshes `D[0..m-1], MU[0..m-1]` requiring ONLY `1 ≤ gsSqQ B 0`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP HermiteSVP.Blichfeldt
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Kernel-Verified Blichfeldt & `bmaxLogBound` Certificates
-- =====================================================================

private def checkBlich2To28 : Bool :=
  (List.range 27).all fun i => blichfeldtCheck (2 + i) 230000 100000

private theorem checkBlich2To28_eq_true : checkBlich2To28 = true := by decide

/-- For ALL `2 ≤ q ≤ 28`, the Blichfeldt constant is `≤ 230000 / 100000 = 2.30`. -/
theorem blichfeldt_sqrt_le_230 {q : Nat} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) ≤
      (230000 : ℝ) / 100000 := by
  have hchk : blichfeldtCheck q 230000 100000 = true := by
    have h := List.all_eq_true.mp checkBlich2To28_eq_true (q - 2) (List.mem_range.mpr (by omega))
    simpa only [show 2 + (q - 2) = q by omega] using h
  have hb := blichfeldt_bound_of_check (k := q) (gNum := 230000) (gDen := 100000)
    (by omega) (by decide) hchk
  calc Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ)))
      ≤ Real.sqrt (((230000 : ℝ) / 100000) ^ 2) := Real.sqrt_le_sqrt hb
    _ = (230000 : ℝ) / 100000 := Real.sqrt_sq (by norm_num)

/-- Blichfeldt(`2 ≤ q ≤ 28`) with Cholesky slack `√((1+1/1001)/(1-1/1001))` is `≤ 231/100`. -/
theorem blichfeldt_eff_le_231 {q : Nat} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (231 : ℝ) / 100 := by
  have h1 := blichfeldt_sqrt_le_230 hq2 hq28
  have h2 : Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (1002 : ℝ) / 1000 := by
    calc Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))
        ≤ Real.sqrt (((1002 : ℝ) / 1000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = (1002 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
  calc _ ≤ ((230000 : ℝ) / 100000) * ((1002 : ℝ) / 1000) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ (231 : ℝ) / 100 := by norm_num

/-- Step-0 per-suffix bound `R_step0(r)` (definitionally equal to `step0SuffixR r`). -/
noncomputable def step0SufR (r : Nat) : ℝ :=
  ((suffixBound10000Table.getD (r - 1) 60088 : Nat) : ℝ) / 10000

/-- Prefix suffix-product bound invariant preserved across every Step-0 `j` iteration AND
across every Lovász swap in `j_postLLL`! -/
def Step0SufProdBound {k : Nat} (m len : Nat) (B : Fin k → Fin k → Int) : Prop :=
  ∀ T : ℝ, 0 < T →
    let det2m := (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))
    (∏ t ∈ Finset.range len, (1 + Real.sqrt (gsSqR B t) / (Real.sqrt det2m * T))) ≤
      ∏ t ∈ Finset.range len, (1 + (step0SufR (m - t) * (10065 / 10000 : ℝ)) / T)

private def checkBlichSuffix2To28 : Bool :=
  (List.range 27).all fun i =>
    let q := 2 + i
    let s := suffixBound10000Table.getD (q - 1) 60088
    let gNum := (s * 100000) / 10011
    blichfeldtCheck q gNum 100000

private theorem checkBlichSuffix2To28_eq_true : checkBlichSuffix2To28 = true := by decide

/-- For ALL `2 ≤ q ≤ 28`, Blichfeldt(`q`) * Cholesky slack `√((1+1/1001)/(1-1/1001))` ≤ `step0SufR q`! -/
theorem blichfeldt_eff_le_step0SufR {q : Nat} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ step0SufR q := by
  set s := suffixBound10000Table.getD (q - 1) 60088
  set gNum := (s * 100000) / 10011
  have hchk : blichfeldtCheck q gNum 100000 = true := by
    have h := List.all_eq_true.mp checkBlichSuffix2To28_eq_true (q - 2) (List.mem_range.mpr (by omega))
    simpa only [show 2 + (q - 2) = q by omega] using h
  have hb := blichfeldt_bound_of_check (k := q) (gNum := gNum) (gDen := 100000) (by omega) (by decide) hchk
  have h1 : Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) ≤ (gNum : ℝ) / 100000 := by
    calc _ ≤ Real.sqrt (((gNum : ℝ) / 100000) ^ 2) := Real.sqrt_le_sqrt hb
      _ = (gNum : ℝ) / 100000 := Real.sqrt_sq (by positivity)
  have h2 : Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (10011 : ℝ) / 10000 := by
    calc _ ≤ Real.sqrt (((10011 : ℝ) / 10000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = (10011 : ℝ) / 10000 := Real.sqrt_sq (by norm_num)
  have hdiv : gNum * 10011 ≤ s * 100000 := Nat.div_mul_le_self (s * 100000) 10011
  have hdivR : (gNum : ℝ) * 10011 ≤ (s : ℝ) * 100000 := by exact_mod_cast hdiv
  unfold step0SufR
  calc _ ≤ ((gNum : ℝ) / 100000) * ((10011 : ℝ) / 10000) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (s : ℝ) / 10000 := by linarith only [hdivR]

private def checkUVec28Suffix : Bool :=
  (List.range 37).all fun i =>
    let q := 29 + i
    let s := suffixBound10000Table.getD (q - 1) 60088
    match evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB q with
    | some v =>
      let vHi := (v + 10 ^ 6 - 1) / 10 ^ 6
      let D := 4 * 10 ^ 6
      let euNum := 720 * D ^ 6 + 720 * vHi * D ^ 5 + 360 * vHi ^ 2 * D ^ 4 +
        120 * vHi ^ 3 * D ^ 3 + 30 * vHi ^ 4 * D ^ 2 + 6 * vHi ^ 5 * D + 2 * vHi ^ 6
      let euDen := 720 * D ^ 6
      decide (vHi ≤ D) && decide (10000 * euNum ^ 4 ≤ s * euDen ^ 4)
    | none => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
private theorem checkUVec28Suffix_eq_true : checkUVec28Suffix = true := by decide

/-- For ALL `29 ≤ q ≤ 65`, `evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB q = some v` with
`exp(v / SCALE) ≤ step0SufR q`! -/
theorem exp_uvec28_le_step0SufR {q : Nat} (hq29 : 29 ≤ q) (hq65 : q ≤ 65) :
    ∃ v : Nat, evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB q = some v ∧
      Real.exp ((v : ℝ) / (SCALE : ℝ)) ≤ step0SufR q := by
  have h := List.all_eq_true.mp checkUVec28Suffix_eq_true (q - 29) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show 29 + (q - 29) = q by omega] at h
  cases he : evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB q with
  | none => rw [he] at h; cases h
  | some v =>
    rw [he] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hvD, hpow4⟩
    refine ⟨v, rfl, ?_⟩
    set s := suffixBound10000Table.getD (q - 1) 60088
    set vHi := (v + 10 ^ 6 - 1) / 10 ^ 6
    set D : Nat := 4 * 10 ^ 6
    set xQ : ℚ := (vHi : ℚ) / (D : ℚ)
    have hx0 : 0 ≤ xQ := by positivity
    have hx1 : xQ ≤ 1 := by dsimp only [xQ]; rw [div_le_one (by positivity)]; exact_mod_cast hvD
    have heu := exp_le_expUpperQ hx0 hx1 (n := 6) (by decide)
    have h4x : (v : ℝ) / (SCALE : ℝ) ≤ 4 * (xQ : ℝ) := by
      have hv_le : v ≤ vHi * 10 ^ 6 := by
        have := Nat.div_add_mod (v + 10 ^ 6 - 1) (10 ^ 6)
        have := Nat.mod_lt (v + 10 ^ 6 - 1) (by decide : 0 < 10 ^ 6)
        omega
      have hvR : (v : ℝ) ≤ (vHi : ℝ) * (10 ^ 6 : ℝ) := by exact_mod_cast hv_le
      dsimp only [xQ, D]; unfold SCALE; push_cast; linarith only [hvR]
    have heu_le : (expUpperQ xQ 6 : ℝ) ≤
        ((720 * D ^ 6 + 720 * vHi * D ^ 5 + 360 * vHi ^ 2 * D ^ 4 +
          120 * vHi ^ 3 * D ^ 3 + 30 * vHi ^ 4 * D ^ 2 + 6 * vHi ^ 5 * D + 2 * vHi ^ 6 : Nat) : ℝ) /
        ((720 * D ^ 6 : Nat) : ℝ) := by
      have hq : expUpperQ xQ 6 ≤
          ((720 * D ^ 6 + 720 * vHi * D ^ 5 + 360 * vHi ^ 2 * D ^ 4 +
            120 * vHi ^ 3 * D ^ 3 + 30 * vHi ^ 4 * D ^ 2 + 6 * vHi ^ 5 * D + 2 * vHi ^ 6 : Nat) : ℚ) /
          ((720 * D ^ 6 : Nat) : ℚ) := by
        simp only [expUpperQ, expLowerQ, Nat.factorial, xQ, D]
        push_cast
        have hnn : (0 : ℚ) ≤ (vHi : ℚ) ^ 6 := pow_nonneg (Nat.cast_nonneg vHi) 6
        linarith only [hnn]
      simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq
    have hpowR : (10000 : ℝ) * ((720 * D ^ 6 + 720 * vHi * D ^ 5 + 360 * vHi ^ 2 * D ^ 4 +
          120 * vHi ^ 3 * D ^ 3 + 30 * vHi ^ 4 * D ^ 2 + 6 * vHi ^ 5 * D + 2 * vHi ^ 6 : Nat) : ℝ) ^ 4 ≤
        (s : ℝ) * ((720 * D ^ 6 : Nat) : ℝ) ^ 4 := by exact_mod_cast hpow4
    have h4le : (expUpperQ xQ 6 : ℝ) ^ 4 ≤ step0SufR q := by
      have hpow_le := pow_le_pow_left₀ (le_trans (Real.exp_pos _).le heu) heu_le 4
      refine hpow_le.trans ?_
      rw [div_pow]; unfold step0SufR
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hpowR]
    calc Real.exp ((v : ℝ) / (SCALE : ℝ))
        ≤ Real.exp (4 * (xQ : ℝ)) := Real.exp_le_exp.mpr h4x
      _ = (Real.exp (xQ : ℝ)) ^ 4 := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ (expUpperQ xQ 6 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le heu 4
      _ ≤ step0SufR q := h4le

private theorem pow64_10001_le_10065' : ((10001 : ℝ) / 10000) ^ 64 ≤ 10065 / 10000 := by
  have h : (10001 : Nat) ^ 64 * 10000 ≤ 10065 * 10000 ^ 64 := by decide
  have hR : ((10001 : ℝ) ^ 64) * 10000 ≤ 10065 * ((10000 : ℝ) ^ 64) := by exact_mod_cast h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; exact hR

private theorem prod_gsSqR_eq_of_sameRowBlock' {k a n : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B1) :
    ∏ i ∈ Finset.range (a + n), gsSqR B1 i = ∏ i ∈ Finset.range (a + n), gsSqR B0 i := by
  have hR0 : (rowToCol B0).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR0
  have hR1 : (rowToCol B1).det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR0
  have hdet1 : (Matrix.of B1).det ≠ 0 := by rw [← Matrix.det_transpose]; exact hR1
  have hconv : ∀ (B : Fin k → Fin k → Int), (Matrix.of B).det ≠ 0 →
      ∏ i ∈ Finset.range (a + n), gsSqR B i = vol (rowToCol B) (a + n) := fun B hB => by
    have hRB : (rowToCol B).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hB
    have hv := vol_div_eq_prod_gsSq hRB 0 (a + n)
    rw [vol_zero, div_one, Nat.zero_add] at hv
    rw [hv]; refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < k := by have := Finset.mem_range.mp hi; omega
    rw [Nat.zero_add, gsSq_rowToCol_eq_gsSqQ B hB hi']
    unfold gsSqR; rw [dite_eq_left hi']
  rw [hconv B1 hdet1, hconv B0 hdet0, hEq, hU.vol_eq_of_ge (rowToCol B0) le_rfl]

private theorem gsSqQ_eq_of_sameRowBlock_lt' {k a n l : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet1 : (Matrix.of B1).det ≠ 0)
    (hblk : SameRowBlock a n B0 B1) (hl : l < a) (hlk : l < k) :
    gsSqQ B1 l hlk = gsSqQ B0 l hlk :=
  step0_gsSq_congr_prefix hdet0 hdet1 hlk fun j hj hjl => hblk.fixLeft ⟨j, hj⟩ (by dsimp only; omega)

/-- Pointwise extension helper for `Step0SufProdBound` from `len = j` to `len = j + 1`. -/
theorem step0SufProd_extend {k m j : Nat} {B0 Bf : Fin k → Fin k → Int}
    (hjm : j < m) (hmk : m ≤ k) (hdet0 : (Matrix.of B0).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hblk : SameRowBlock j (m - j) B0 Bf)
    (hprod0 : Step0SufProdBound m j B0)
    (hpt : let det2m := (∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))
      Real.sqrt (gsSqR Bf j) ≤ step0SufR (m - j) * (10065 / 10000 : ℝ) * Real.sqrt det2m) :
    Step0SufProdBound m (j + 1) Bf := fun T hT => by
  have hblk0m : SameRowBlock 0 m B0 Bf := step0_sameRowBlock_of_sub (by omega) (by omega) hblk
  have hdet_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
    simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock' hdet0 (by omega : 0 + m ≤ k) hblk0m
  have hdet_pos : 0 < Real.sqrt ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hdetf i) _)
  dsimp only
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have hpref_eq : ∏ t ∈ Finset.range j, (1 + Real.sqrt (gsSqR Bf t) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) * T)) =
      ∏ t ∈ Finset.range j, (1 + Real.sqrt (gsSqR B0 t) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B0 i) ^ ((1 : ℝ) / (m : ℝ))) * T)) :=
    Finset.prod_congr rfl fun t ht => by
      have htj := Finset.mem_range.mp ht
      rw [hdet_eq]; congr 2; congr 1
      unfold gsSqR; rw [dite_eq_left (by omega), dite_eq_left (by omega),
        gsSqQ_eq_of_sameRowBlock_lt' hdet0 hdetf hblk htj (by omega)]
  have hfac_le : 1 + Real.sqrt (gsSqR Bf j) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) * T) ≤
      1 + (step0SufR (m - j) * (10065 / 10000 : ℝ)) / T := by
    have hdiv : Real.sqrt (gsSqR Bf j) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) * T) ≤
        (step0SufR (m - j) * (10065 / 10000 : ℝ)) / T := by
      rw [div_le_div_iff₀ (mul_pos hdet_pos hT) hT]
      nlinarith only [hpt, hT]
    linarith only [hdiv]
  have hnn1 : 0 ≤ ∏ t ∈ Finset.range j, (1 + Real.sqrt (gsSqR Bf t) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) * T)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ 1 + (step0SufR (m - j) * (10065 / 10000 : ℝ)) / T := by unfold step0SufR; positivity
  exact mul_le_mul (hpref_eq.le.trans (hprod0 T hT)) hfac_le (by positivity) (Finset.prod_nonneg fun _ _ => by unfold step0SufR; positivity)

private def checkBmaxStep : Bool :=
  (List.range 25).all fun i =>
    decide (bmaxLogBound (40 + i) + LOG_SLACK_UB ≤ bmaxLogBound (41 + i))

private theorem checkBmaxStep_eq_true : checkBmaxStep = true := by decide

private def checkUVec28T4Small : Bool :=
  (List.range 11).all fun i =>
    match evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB (29 + i) with
    | some v => decide (v + 2 * LOG_SLACK_UB ≤ bmaxLogBound 40)
    | none => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
private theorem checkUVec28T4Small_eq_true : checkUVec28T4Small = true := by decide

theorem bmaxLogBound_step_le {n : Nat} (hn40 : 40 ≤ n) (hn64 : n ≤ 64) :
    bmaxLogBound n + LOG_SLACK_UB ≤ bmaxLogBound (n + 1) := by
  have h := List.all_eq_true.mp checkBmaxStep_eq_true (n - 40) (List.mem_range.mpr (by omega))
  simpa only [show 40 + (n - 40) = n by omega, show 41 + (n - 40) = n + 1 by omega] using
    of_decide_eq_true h

theorem bmaxLogBound_mono {m1 m2 : Nat} (h1 : 40 ≤ m1) (h12 : m1 ≤ m2) (h2 : m2 ≤ 65) :
    bmaxLogBound m1 ≤ bmaxLogBound m2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := bmaxLogBound_step_le (n := m1 + d) (by omega) (by omega)
    rw [← Nat.add_assoc]; omega

theorem cert_step0_bmax_sub {m n : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hn29 : 29 ≤ n) (hnm : n ≤ m) :
    ∃ v : Nat, evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB n = some v ∧
      v + (if n = m then 0 else 2 * LOG_SLACK_UB) ≤ bmaxLogBound m := by
  by_cases hnm_eq : n = m
  · subst hnm_eq
    obtain ⟨v, hev, hle⟩ := cert_step0_bmax hm40 hm65
    exact ⟨v, hev, by simp only [↓reduceIte, Nat.add_zero]; omega⟩
  · rw [if_neg hnm_eq]
    by_cases hn39 : n ≤ 39
    · have h := List.all_eq_true.mp checkUVec28T4Small_eq_true (n - 29) (List.mem_range.mpr (by omega))
      rw [show 29 + (n - 29) = n by omega] at h
      cases he : evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB n with
      | none => rw [he] at h; cases h
      | some v =>
        rw [he] at h
        have h40 : v + 2 * LOG_SLACK_UB ≤ bmaxLogBound 40 := of_decide_eq_true h
        exact ⟨v, rfl, h40.trans (bmaxLogBound_mono le_rfl hm40 hm65)⟩
    · obtain ⟨v, hev, hle⟩ := cert_step0_bmax (by omega : 40 ≤ n) (by omega : n ≤ 65)
      have hstep := bmaxLogBound_step_le (n := n) (by omega) (by omega)
      have hmono := bmaxLogBound_mono (by omega : 40 ≤ n + 1) (by omega : n + 1 ≤ m) hm65
      exact ⟨v, hev, by omega⟩

theorem gamma_le_exp_bmax {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) ≤ Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) := by
  have h40 : 1086 * (SCALE / 1000) ≤ bmaxLogBound 40 := by decide
  have hm : (1086 : ℝ) / 1000 ≤ (bmaxLogBound m : ℝ) / (SCALE : ℝ) := by
    have hle : 1086 * SCALE ≤ 1000 * bmaxLogBound m := by
      have hmono := bmaxLogBound_mono le_rfl hm40 hm65
      have hsc : SCALE = 1000 * (SCALE / 1000) := by decide
      omega
    rw [div_le_div_iff₀ (by norm_num) (by unfold SCALE; positivity)]
    exact_mod_cast (by omega : 1086 * SCALE ≤ bmaxLogBound m * 1000)
  have hlow : ((GAMMA_NUM : ℚ) / (GAMMA_DEN : ℚ)) ≤ expLowerQ (1086 / 1000) 7 := by
    norm_num [GAMMA_NUM, GAMMA_DEN, expLowerQ, Nat.factorial]
  have hlowR : (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) ≤ (expLowerQ (1086 / 1000) 7 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hlow
  have h1086 : ((1086 / 1000 : ℚ) : ℝ) = (1086 : ℝ) / 1000 := by push_cast; rfl
  exact hlowR.trans ((expLowerQ_le_exp (by norm_num) 7).trans (Real.exp_le_exp.mpr (h1086 ▸ hm)))

/-- Step-0 suffix-freezing cap `bCap m det2m = exp(2 * bmaxLogBound m / SCALE) * det2m`. -/
noncomputable def bCap (m : Nat) (det2m : ℝ) : ℝ :=
  Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) * det2m

theorem bCap_le_two_pow_78 {m : Nat} {det2m : ℝ} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (hdet0 : 0 ≤ det2m) (hdet_le : det2m ≤ (65 : ℝ) * (2 : ℝ) ^ 66) :
    bCap m det2m ≤ (2 : ℝ) ^ 78 := by
  unfold bCap
  have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
  have hexp_m : Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) ≤ (600881 : ℝ) / 100000 := by
    have hmono : (bmaxLogBound m : ℝ) / (SCALE : ℝ) ≤ (bmaxLogBound 65 : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast bmaxLogBound_mono hm40 hm65 le_rfl) hS.le
    exact (Real.exp_le_exp.mpr hmono).trans exp_bmax65_le
  have hexp2 : Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) ≤ ((600881 : ℝ) / 100000) ^ 2 := by
    rw [show 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) =
      (bmaxLogBound m : ℝ) / (SCALE : ℝ) + (bmaxLogBound m : ℝ) / (SCALE : ℝ) by ring,
      Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_m 2
  calc Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) * det2m
      ≤ ((600881 : ℝ) / 100000) ^ 2 * ((65 : ℝ) * (2 : ℝ) ^ 66) :=
        mul_le_mul hexp2 hdet_le hdet0 (by positivity)
    _ ≤ (2 : ℝ) ^ 78 := by
        have hconst : ((600881 : ℝ) / 100000) ^ 2 * 65 ≤ (2 : ℝ) ^ 12 := by norm_num
        calc ((600881 : ℝ) / 100000) ^ 2 * ((65 : ℝ) * (2 : ℝ) ^ 66)
            = (((600881 : ℝ) / 100000) ^ 2 * 65) * (2 : ℝ) ^ 66 := by ring
          _ ≤ (2 : ℝ) ^ 12 * (2 : ℝ) ^ 66 := mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = (2 : ℝ) ^ 78 := by rw [← pow_add]

-- =====================================================================
-- Section 2: Prefix-Drop Suffix Geometric Mean & Memory Decoders
-- =====================================================================

/-- From no-prefix-drop at `j` (`1 ≤ j < m`):
`(∏_{i < m} r_sq i)^j ≤ (10001/10000)^{2*m*j} * (∏_{i < j} r_sq i)^m` implies the suffix
geometric mean `(∏_{r < m - j} r_sq (j + r))^{1/(m-j)} ≤ (10001/10000)^{2*j/(m-j)} * det2m`! -/
theorem suffix_det2m_of_no_drop_ineq {m j : Nat} {r_sq : Nat → ℝ}
    (hj1 : 1 ≤ j) (hjm : j < m) (hr : ∀ i < m, 0 < r_sq i)
    (hno : (∏ i ∈ Finset.range m, r_sq i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, r_sq i) ^ m) :
    (∏ r ∈ Finset.range (m - j), r_sq (j + r)) ^ ((1 : ℝ) / ((m - j : Nat) : ℝ)) ≤
      ((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / ((m - j : Nat) : ℝ)) *
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) := by
  set P_full := ∏ i ∈ Finset.range m, r_sq i
  set P_pref := ∏ i ∈ Finset.range j, r_sq i
  set P_suf := ∏ r ∈ Finset.range (m - j), r_sq (j + r)
  have hPf_pos : 0 < P_full := Finset.prod_pos fun i hi => hr i (Finset.mem_range.mp hi)
  have hPs_pos : 0 < P_suf := Finset.prod_pos fun r hr' => hr (j + r) (by have := Finset.mem_range.mp hr'; omega)
  have hsplit : P_full = P_pref * P_suf := by
    dsimp only [P_full, P_pref, P_suf]
    conv_lhs => rw [show m = j + (m - j) by omega, Finset.prod_range_add]
  have hpow_suf : P_suf ^ m ≤ ((10001 : ℝ) / 10000) ^ (2 * m * j) * P_full ^ (m - j) := by
    have hmul : P_full ^ j * P_suf ^ m ≤ ((10001 : ℝ) / 10000) ^ (2 * m * j) * P_full ^ m := by
      calc P_full ^ j * P_suf ^ m
          ≤ (((10001 : ℝ) / 10000) ^ (2 * m * j) * P_pref ^ m) * P_suf ^ m :=
            mul_le_mul_of_nonneg_right hno (pow_nonneg hPs_pos.le m)
        _ = ((10001 : ℝ) / 10000) ^ (2 * m * j) * (P_pref * P_suf) ^ m := by rw [mul_assoc, ← mul_pow]
        _ = ((10001 : ℝ) / 10000) ^ (2 * m * j) * P_full ^ m := by rw [← hsplit]
    have hPf_pow : P_full ^ m = P_full ^ j * P_full ^ (m - j) := by
      rw [← pow_add, show j + (m - j) = m by omega]
    rw [hPf_pow] at hmul
    exact le_of_mul_le_mul_left (by linarith only [hmul]) (pow_pos hPf_pos j)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmj_pos : (0 : ℝ) < ((m - j : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) * ((m - j : Nat) : ℝ)) := by positivity
  have hrp := Real.rpow_le_rpow (pow_nonneg hPs_pos.le m) hpow_suf hexp_nn
  rw [Real.mul_rpow (by positivity) (pow_nonneg hPf_pos.le _),
      ← Real.rpow_natCast P_suf m, ← Real.rpow_mul hPs_pos.le,
      ← Real.rpow_natCast ((10001 : ℝ) / 10000) (2 * m * j), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast P_full (m - j), ← Real.rpow_mul hPf_pos.le] at hrp
  have he1 : (m : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m - j : Nat) : ℝ))) = (1 : ℝ) / ((m - j : Nat) : ℝ) := by
    field_simp [hm_pos.ne', hmj_pos.ne']
  have he2 : ((2 * m * j : Nat) : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m - j : Nat) : ℝ))) =
      (2 * j : ℝ) / ((m - j : Nat) : ℝ) := by
    push_cast; field_simp [hm_pos.ne', hmj_pos.ne']
  have he3 : ((m - j : Nat) : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m - j : Nat) : ℝ))) = (1 : ℝ) / (m : ℝ) := by
    field_simp [hm_pos.ne', hmj_pos.ne']
  rwa [he1, he2, he3] at hrp

/-- Suffix-factor bound `√((∏_{r < m - j} gsSqR B (j+r))^{1/(m-j)}) ≤ (10065/10000) * √det2m` from no-prefix-drop. -/
theorem sqrt_suffix_det2m_le_10065 {k m j : Nat} {B : Fin k → Fin k → Int}
    (hm65 : m ≤ 65) (hjm : j < m) (hdet : (Matrix.of B).det ≠ 0)
    (hno : 0 < j → (∏ i ∈ Finset.range m, gsSqR B i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, gsSqR B i) ^ m) :
    Real.sqrt ((∏ r ∈ Finset.range (m - j), gsSqR B (j + r)) ^ ((1 : ℝ) / ((m - j : Nat) : ℝ))) ≤
      (10065 / 10000 : ℝ) * Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := by
  by_cases hj0 : j = 0
  · subst hj0
    have hpeq : ∏ r ∈ Finset.range (m - 0), gsSqR B (0 + r) = ∏ i ∈ Finset.range m, gsSqR B i := by
      rw [Nat.sub_zero]; exact Finset.prod_congr rfl fun r _ => by rw [Nat.zero_add]
    rw [hpeq, Nat.sub_zero]
    have hnn := Real.sqrt_nonneg ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))
    linarith only [hnn]
  · have hsuf := suffix_det2m_of_no_drop_ineq (by omega) hjm (fun i _ => gsSqR_pos hdet i) (hno (by omega))
    have hsq := Real.sqrt_le_sqrt hsuf
    rw [Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _)] at hsq
    have hrp_sq : Real.sqrt (((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / ((m - j : Nat) : ℝ))) =
        ((10001 : ℝ) / 10000) ^ ((j : ℝ) / ((m - j : Nat) : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hrp_sq] at hsq
    have hexp : (j : ℝ) / ((m - j : Nat) : ℝ) ≤ 64 := by
      have hden : (1 : ℝ) ≤ ((m - j : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ m - j by omega)
      have hj64 : (j : ℝ) ≤ 64 := by exact_mod_cast (show j ≤ 64 by omega)
      rw [div_le_iff₀ (by linarith only [hden])]; nlinarith only [hden, hj64]
    have hpow : ((10001 : ℝ) / 10000) ^ ((j : ℝ) / ((m - j : Nat) : ℝ)) ≤ 10065 / 10000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
        ((Real.rpow_natCast _ 64).le.trans pow64_10001_le_10065')
    exact hsq.trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))

/-- Extracts exact `∑ c, (B 0 c).natAbs ^ 2` from `getU s (dEntryAddr sb 0 + 48) 2` when
`D[0] = (∑ c, (B 0 c)^2) * 2^384` and `gsSqQ B 0 < 2^128`. -/
theorem getU_d0_hi2_eq_sqNorm {k sb : Nat} {B : Fin k → Fin k → Int} {s : State}
    (hk1 : 1 ≤ k) (hdet : (Matrix.of B).det ≠ 0)
    (hD0_exact : (getS s (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B 0 hk1 0)
    (hgs0_lt : gsSqQ B 0 hk1 < (2 : ℚ) ^ 128) :
    getU s (dEntryAddr sb 0 + 48) 2 = ∑ c : Fin k, (B ⟨0, hk1⟩ c).natAbs ^ 2 := by
  have hgs0_eq : gsSqS B 0 hk1 0 = ((∑ c : Fin k, (B ⟨0, hk1⟩ c).natAbs ^ 2 : Nat) : ℚ) := by
    unfold gsSqS; rw [pow_zero, div_one, ← gsR_self B hdet hk1, gsR_eq_cholesky B hk1 hk1]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, gramMat, Matrix.of_apply]
    push_cast; refine Finset.sum_congr rfl fun c _ => ?_
    have hsq : ((B ⟨0, hk1⟩ c).natAbs : ℚ) ^ 2 = (B ⟨0, hk1⟩ c : ℚ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [hsq, sq]
  set N : Nat := ∑ c : Fin k, (B ⟨0, hk1⟩ c).natAbs ^ 2
  have hN_lt : N < 2 ^ 128 := by
    have hQ : (N : ℚ) < (2 : ℚ) ^ 128 := by
      have h1 : gsSqQ B 0 hk1 = gsSqS B 0 hk1 0 := by unfold gsSqS; rw [pow_zero, div_one]
      rw [← hgs0_eq, ← h1]; exact hgs0_lt
    exact_mod_cast hQ
  have hD0_Z : getS s (dEntryAddr sb 0) 14 = (N : Int) * (2 : Int) ^ 384 := by
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    have h1 := (div_eq_iff hP_pos.ne').mp (hD0_exact.trans hgs0_eq)
    exact_mod_cast h1
  have hD0_U : getU s (dEntryAddr sb 0) 14 = N * 2 ^ 384 := by
    have hnn : 0 ≤ getS s (dEntryAddr sb 0) 14 := by rw [hD0_Z]; positivity
    have htop : (rdW s (dEntryAddr sb 0 + 8 * 13)).toNat < 2 ^ 63 := by
      by_contra hge
      have h1 := getS_eq_getU_sub_sign s (dEntryAddr sb 0) 14 (by decide)
      rw [show 14 - 1 = 13 by decide, if_neg hge] at h1
      have hlt : (getU s (dEntryAddr sb 0) 14 : Int) < (2 : Int) ^ 896 := by
        exact_mod_cast getU_lt s (dEntryAddr sb 0) 14
      omega
    have heq := getS_eq_getU_sub_sign s (dEntryAddr sb 0) 14 (by decide)
    rw [show 14 - 1 = 13 by decide, if_pos htop, Int.sub_zero, hD0_Z] at heq
    exact_mod_cast heq.symm
  have hsplit1 : getU s (dEntryAddr sb 0) 14 =
      getU s (dEntryAddr sb 0) 6 + getU s (dEntryAddr sb 0 + 48) 8 * 2 ^ 384 := by
    unfold getU
    rw [show (14 : Nat) = 6 + 8 by decide, Finset.sum_range_add, Finset.sum_mul]
    apply congrArg (_ + ·); refine Finset.sum_congr rfl fun t _ => ?_
    rw [show dEntryAddr sb 0 + 8 * (6 + t) = dEntryAddr sb 0 + 48 + 8 * t by omega,
        show 64 * (6 + t) = 64 * t + 384 by omega, Nat.pow_add, Nat.mul_assoc]
  have hlo6 := getU_lt s (dEntryAddr sb 0) 6
  have hhi8 : getU s (dEntryAddr sb 0 + 48) 8 = N := by
    have heq : getU s (dEntryAddr sb 0) 6 + getU s (dEntryAddr sb 0 + 48) 8 * 2 ^ 384 = N * 2 ^ 384 :=
      hsplit1.symm.trans hD0_U
    have hdiv := congrArg (· / 2 ^ 384) heq
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo6, Nat.zero_add,
        Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at hdiv
    exact hdiv
  have hsplit2 : getU s (dEntryAddr sb 0 + 48) 8 =
      getU s (dEntryAddr sb 0 + 48) 2 + getU s (dEntryAddr sb 0 + 64) 6 * 2 ^ 128 := by
    unfold getU
    rw [show (8 : Nat) = 2 + 6 by decide, Finset.sum_range_add, Finset.sum_mul]
    apply congrArg (_ + ·); refine Finset.sum_congr rfl fun t _ => ?_
    rw [show dEntryAddr sb 0 + 48 + 8 * (2 + t) = dEntryAddr sb 0 + 64 + 8 * t by omega,
        show 64 * (2 + t) = 64 * t + 128 by omega, Nat.pow_add, Nat.mul_assoc]
  rw [hsplit2] at hhi8
  have hhi6_zero : getU s (dEntryAddr sb 0 + 64) 6 = 0 := by
    by_contra hne
    have hge : 2 ^ 128 ≤ getU s (dEntryAddr sb 0 + 64) 6 * 2 ^ 128 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  omega

/-- If a 4-limb signed value `getS s ptr 4` fits in signed `int64` (`|v| < 2^63`), then
its low word `(rdW s ptr).toInt` equals `getS s ptr 4`! -/
theorem rdW_toInt_eq_getS4_of_abs_lt {s : State} {ptr : Nat} {v : Int}
    (hv : getS s ptr 4 = v) (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < 2 ^ 63) :
    (rdW s ptr).toInt = v := by
  have hsp : getU s ptr 4 = (rdW s ptr).toNat + getU s (ptr + 8) 3 * 2 ^ 64 := by
    unfold getU
    rw [show (4 : Nat) = 1 + 3 by decide, Finset.sum_range_add, Finset.sum_range_one,
        Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Finset.sum_mul]
    apply congrArg (_ + ·); refine Finset.sum_congr rfl fun t _ => ?_
    rw [show ptr + 8 * (1 + t) = ptr + 8 + 8 * t by omega,
        show 64 * (1 + t) = 64 * t + 64 by omega, Nat.pow_add, Nat.mul_assoc]
  have h256 : (2 : Int) ^ 256 = (2 ^ 64 : Int) * (2 ^ 192 : Int) := by decide
  have hmod : (getS s ptr 4) % (2 ^ 64 : Int) = ((rdW s ptr).toNat : Int) := by
    rw [getS_eq_getU_sub_sign s ptr 4 (by decide)]
    split_ifs
    · rw [Int.sub_zero, hsp]
      push_cast; rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
        (by exact_mod_cast (rdW s ptr).isLt)]
    · rw [hsp, h256]
      have heq : (((rdW s ptr).toNat + getU s (ptr + 8) 3 * 2 ^ 64 : Nat) : Int) - (2 ^ 64 : Int) * (2 ^ 192 : Int) =
          ((rdW s ptr).toNat : Int) + ((getU s (ptr + 8) 3 : Int) - (2 ^ 192 : Int)) * (2 ^ 64 : Int) := by
        push_cast; ring
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
        (by exact_mod_cast (rdW s ptr).isLt)]
  rw [hv] at hmod
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases hnn : 0 ≤ v
  · have hlt64 : v < (2 ^ 64 : Int) := by omega
    have hnat : ((rdW s ptr).toNat : Int) = v := by
      rw [← hmod, Int.emod_eq_of_lt hnn hlt64]
    have hlt63 : (rdW s ptr).toNat < 2 ^ 63 := by omega
    rw [if_pos (by omega), hnat]
  · have hpos : 0 ≤ v + (2 ^ 64 : Int) := by omega
    have hlt64 : v + (2 ^ 64 : Int) < (2 ^ 64 : Int) := by omega
    have hnat : ((rdW s ptr).toNat : Int) = v + (2 ^ 64 : Int) := by
      rw [← hmod]
      conv_lhs => rw [show v = (v + (2 ^ 64 : Int)) + (-1) * (2 ^ 64 : Int) by ring]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hpos hlt64]
    have hge63 : ¬(2 * (rdW s ptr).toNat < 2 ^ 64) := by omega
    rw [if_neg hge63]; omega

/-- Any size-reduced prefix `[0, m)` (`m ≤ 65`, `|μ| ≤ 501/1000`, `gsSqQ ≤ 2^78`) has
`rowSqQ B r ≤ 2^83` for every `r < m`! -/
theorem rowSqQ_le_two_pow_83_of_sr {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm65 : m ≤ 65) (hmk : m ≤ k)
    (hmu : ∀ a b (ha : a < m) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000)
    (hgs : ∀ l (hl : l < m), gsSqQ B l (by omega) ≤ (2 : ℚ) ^ 78) :
    ∀ r (hr : r < m), rowSqQ B r (by omega) ≤ (2 : ℚ) ^ 83 := by
  intro r hr
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet (by omega)]
  have hsum : ∑ u : Fin r, gsMuQ B r u.val (by omega) (by omega) ^ 2 * gsSqQ B u.val (by omega) ≤
      (r : ℚ) * ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ 78) := by
    calc ∑ u : Fin r, gsMuQ B r u.val (by omega) (by omega) ^ 2 * gsSqQ B u.val (by omega)
        ≤ ∑ _u : Fin r, ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ 78) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hm_sq : gsMuQ B r u.val (by omega) (by omega) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmu r u.val hr u.isLt) 2
          exact mul_le_mul hm_sq (hgs u.val (by omega)) (bStar_props B hdet u.val (by omega)).2.1.le (by positivity)
      _ = (r : ℚ) * ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ 78) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr64 : (r : ℚ) ≤ 64 := by exact_mod_cast (by omega : r ≤ 64)
  have hfac : (1 : ℚ) + 64 * (501 / 1000 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 5 := by norm_num
  have hgs_r := hgs r hr
  calc gsSqQ B r (by omega) + ∑ u : Fin r, gsMuQ B r u.val (by omega) (by omega) ^ 2 * gsSqQ B u.val (by omega)
      ≤ (2 : ℚ) ^ 78 + (64 : ℚ) * ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ 78) := by
        have h1 := mul_le_mul_of_nonneg_right hr64 (by positivity : (0 : ℚ) ≤ (501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ 78)
        linarith only [hgs_r, hsum, h1]
    _ = ((1 : ℚ) + 64 * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 78 := by ring
    _ ≤ (2 : ℚ) ^ 5 * (2 : ℚ) ^ 78 := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (2 : ℚ) ^ 83 := by rw [← pow_add]

-- =====================================================================
-- Section 3: Wide `j_postLLL(0, m)` Preserving Prefix Cap (`step0_postLLL_cap_wide`)
-- =====================================================================

private theorem lllPot_mono {x y : Nat} (h : x ≤ y) : lllPot x ≤ lllPot y := by
  unfold lllPot
  refine Nat.find_min' (exists_lllPot x) ?_
  have hy := Nat.find_spec (exists_lllPot y)
  exact (Nat.mul_le_mul_right _ h).trans hy

private theorem srLoopFn_row_comb {k : Nat} (B : Fin k → Fin k → Int) (Bmat MU : Nat → Nat → Int)
    (psi : Nat → Nat) (p trackPsi i : Nat) (hi : i < k)
    (hBmat : ∀ r (hr : r < i), ∀ c (hc : c < k), Bmat r c = B ⟨r, by omega⟩ ⟨c, hc⟩) :
    ∀ rem ≤ i, ∀ (st : SRState),
      (∃ coeff : Fin k → Int, coeff ⟨i, hi⟩ = 1 ∧ (∀ u : Fin k, i < u.val → coeff u = 0) ∧
        ∀ c (hc : c < k), st.row c = ∑ u : Fin k, coeff u * B u ⟨c, hc⟩) →
      ∃ coeff' : Fin k → Int, coeff' ⟨i, hi⟩ = 1 ∧ (∀ u : Fin k, i < u.val → coeff' u = 0) ∧
        ∀ c (hc : c < k), (srLoopFn Bmat MU psi p trackPsi rem st).row c = ∑ u : Fin k, coeff' u * B u ⟨c, hc⟩ := by
  intro rem
  induction rem with
  | zero => intro _ st h; exact h
  | succ j ih =>
    intro hj1 st ⟨coeff, hci, hgt, hrow⟩
    set q : Int := (st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
    let coeff1 : Fin k → Int := fun u => if u.val = j then coeff u - q else coeff u
    have hst1 : ∃ coeff' : Fin k → Int, coeff' ⟨i, hi⟩ = 1 ∧ (∀ u : Fin k, i < u.val → coeff' u = 0) ∧
        ∀ c (hc : c < k), (srStepFn Bmat MU psi p trackPsi j st).row c = ∑ u : Fin k, coeff' u * B u ⟨c, hc⟩ := by
      by_cases hq : q = 0
      · refine ⟨coeff, hci, hgt, fun c hc => ?_⟩
        unfold srStepFn; dsimp only; rw [if_pos hq]; exact hrow c hc
      · refine ⟨coeff1, by dsimp only [coeff1]; rw [if_neg (by omega)]; exact hci,
          fun u hu => by dsimp only [coeff1]; rw [if_neg (by omega)]; exact hgt u hu, fun c hc => ?_⟩
        unfold srStepFn; dsimp only; rw [if_neg hq]; dsimp only
        rw [hrow c hc, hBmat j (by omega) c hc]
        have hdiff : ∑ u : Fin k, coeff1 u * B u ⟨c, hc⟩ =
            (∑ u : Fin k, coeff u * B u ⟨c, hc⟩) - q * B ⟨j, by omega⟩ ⟨c, hc⟩ := by
          have hsub : ∑ u : Fin k, coeff1 u * B u ⟨c, hc⟩ - ∑ u : Fin k, coeff u * B u ⟨c, hc⟩ =
              -(q * B ⟨j, by omega⟩ ⟨c, hc⟩) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨j, by omega⟩]
            · dsimp only [coeff1]; simp only [↓reduceIte]; ring
            · intro u _ hne
              have hne' : u.val ≠ j := fun h => hne (Fin.ext h)
              dsimp only [coeff1]; rw [if_neg hne', sub_self]
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith only [hsub]
        rw [hdiff]
    exact ih (by omega) (srStepFn Bmat MU psi p trackPsi j st) hst1

/-- If `bD (gramMat B') i ≤ bD (gramMat B) i` for `B' = rowSwap B (i-1) i`, then
`∀ t ≤ jCap, gsSqQ B' t ≤ B_cap` whenever `∀ t ≤ jCap, gsSqQ B t ≤ B_cap`! -/
private theorem swap_preserves_prefix_cap_of_bD_le {k i jCap : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hi : 1 ≤ i) (hik : i < k)
    {B_cap : ℝ} (hcap : ∀ t (ht : t ≤ jCap) (htk : t < k), (gsSqQ B t htk : ℝ) ≤ B_cap)
    (hbD_le : bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i ≤ bD (gramMat B) i) :
    ∀ t (ht : t ≤ jCap) (htk : t < k),
      (gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t htk : ℝ) ≤ B_cap := by
  set B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  intro t ht htk
  by_cases h1 : t = i - 1
  · subst h1
    have hleQ : gsSqQ B' (i - 1) htk ≤ gsSqQ B (i - 1) (by omega) := by
      have hb_im1 : bD (gramMat B') (i - 1) = bD (gramMat B) (i - 1) :=
        bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
      rw [gsSqQ_eq_bD_div B' hdet' htk, gsSqQ_eq_bD_div B hdet (by omega),
          show i - 1 + 1 = i by omega, hb_im1]
      have hpos : (0 : ℚ) < (bD (gramMat B) (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hbQ : (bD (gramMat B') i : ℚ) ≤ (bD (gramMat B) i : ℚ) := by exact_mod_cast hbD_le
      exact div_le_div_of_nonneg_right hbQ hpos.le
    exact ((Rat.cast_le (K := ℝ)).mpr hleQ).trans (hcap (i - 1) ht (by omega))
  · by_cases h2 : t = i
    · subst t
      have hleQ : gsSqQ B' i htk ≤ gsSqQ B (i - 1) (by omega) := by
        have hb_ip1 : bD (gramMat B') (i + 1) = bD (gramMat B) (i + 1) :=
          bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
        rw [gsSqQ_eq_bD_div B' hdet' htk, gsSqQ_eq_bD_div B hdet (by omega),
            show i - 1 + 1 = i by omega, hb_ip1]
        have hd_i'_pos : (0 : ℚ) < (bD (gramMat B') i : ℚ) := by exact_mod_cast bD_gram_pos B' hdet' (by omega)
        have hd_im1_pos : (0 : ℚ) < (bD (gramMat B) (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
        have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun a b => by simp only [gramMat, Matrix.of_apply, mul_comm]
        have hstep := bareiss_step (gramMat B) (m := i - 1) (i := i) (j := i) (by omega) hik hik
          (bD_gram_pos B hdet (by omega)).ne'
        rw [show i - 1 + 1 = i by omega, minorB_diag _ hik, minorB_symm _ hsym (i - 1) (i - 1) i,
            ← bD_rowSwap_adj_eq B hi hik] at hstep
        have hge : bD (gramMat B) (i - 1) * bD (gramMat B) (i + 1) ≤ bD (gramMat B) i * bD (gramMat B') i := by
          have := sq_nonneg (minorB (gramMat B) (i - 1) i (i - 1)); nlinarith
        rw [div_le_div_iff₀ hd_i'_pos hd_im1_pos]
        exact_mod_cast (by linarith only [hge] : bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1) ≤ bD (gramMat B) i * bD (gramMat B') i)
      exact ((Rat.cast_le (K := ℝ)).mpr hleQ).trans (hcap (i - 1) (by omega) (by omega))
    · have heqQ : gsSqQ B' t htk = gsSqQ B t htk := by
        rw [gsSqQ_eq_bD_div B' hdet' htk, gsSqQ_eq_bD_div B hdet htk,
            bD_rowSwap_adj_ne B hi hik (by omega) (by omega),
            bD_rowSwap_adj_ne B hi hik (by omega) (by omega)]
      rw [heqQ]; exact hcap t ht htk

/-- If `bD (gramMat B') i ≤ bD (gramMat B) i` for `B' = rowSwap B (i-1) i`, then for EVERY `T > 0`,
`∏ t ∈ Finset.range (jCap + 1), (1 + √(gsSqR B' t) / T) ≤ ∏ t ∈ Finset.range (jCap + 1), (1 + √(gsSqR B t) / T)`! -/
private theorem swap_preserves_suffix_prod_of_bD_le {k i jCap : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hi : 1 ≤ i) (hik : i < k) (hjCap : jCap < k)
    (hbD_le : bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i ≤ bD (gramMat B) i)
    {T : ℝ} (hT : 0 < T) :
    (∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t) / T)) ≤
      ∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR B t) / T) := by
  set B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  have hb_im1 : bD (gramMat B') (i - 1) = bD (gramMat B) (i - 1) :=
    bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
  have hb_ip1 : bD (gramMat B') (i + 1) = bD (gramMat B) (i + 1) :=
    bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
  have hgs_other : ∀ t (ht : t < k), t ≠ i - 1 → t ≠ i → gsSqR B' t = gsSqR B t := fun t ht h1 h2 => by
    unfold gsSqR; rw [dite_eq_left ht, dite_eq_left ht]
    congr 1; rw [gsSqQ_eq_bD_div B' hdet' ht, gsSqQ_eq_bD_div B hdet ht,
      bD_rowSwap_adj_ne B hi hik (by omega) (by omega), bD_rowSwap_adj_ne B hi hik (by omega) (by omega)]
  have ha'_le_a : gsSqR B' (i - 1) ≤ gsSqR B (i - 1) := by
    unfold gsSqR; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    refine (Rat.cast_le (K := ℝ)).mpr ?_
    rw [gsSqQ_eq_bD_div B' hdet' (by omega), gsSqQ_eq_bD_div B hdet (by omega), show i - 1 + 1 = i by omega, hb_im1]
    have hpos : (0 : ℚ) < (bD (gramMat B) (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbD_le) hpos.le
  by_cases hi_le : i ≤ jCap
  · -- Both `i - 1` and `i` lie in `Finset.range (jCap + 1)`
    have hmi : i ∈ Finset.range (jCap + 1) := Finset.mem_range.mpr (by omega)
    have hmim1 : i - 1 ∈ (Finset.range (jCap + 1)).erase i :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.mul_prod_erase _ _ hmi, ← Finset.mul_prod_erase _ _ hmim1]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ hmi, ← Finset.mul_prod_erase _ _ hmim1]
    rw [← mul_assoc, ← mul_assoc]
    have hrest_eq : ∏ t ∈ ((Finset.range (jCap + 1)).erase i).erase (i - 1), (1 + Real.sqrt (gsSqR B' t) / T) =
        ∏ t ∈ ((Finset.range (jCap + 1)).erase i).erase (i - 1), (1 + Real.sqrt (gsSqR B t) / T) :=
      Finset.prod_congr rfl fun t ht => by
        have h1 : t ≠ i - 1 := (Finset.mem_erase.mp ht).1
        have h2 : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have htk : t < k := by have := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2; omega
        rw [hgs_other t htk h1 h2]
    rw [hrest_eq]
    set a := gsSqR B (i - 1); set b := gsSqR B i
    set a' := gsSqR B' (i - 1); set b' := gsSqR B' i
    have ha_pos : 0 < a := gsSqR_pos hdet (i - 1)
    have hb_pos : 0 < b := gsSqR_pos hdet i
    have ha'_pos : 0 < a' := gsSqR_pos hdet' (i - 1)
    have hb'_pos : 0 < b' := gsSqR_pos hdet' i
    have hprod_ab : a' * b' = a * b := by
      have hQ : gsSqQ B' (i - 1) (by omega) * gsSqQ B' i hik = gsSqQ B (i - 1) (by omega) * gsSqQ B i hik := by
        rw [gsSqQ_eq_bD_div B' hdet' (by omega), gsSqQ_eq_bD_div B' hdet' hik,
            gsSqQ_eq_bD_div B hdet (by omega), gsSqQ_eq_bD_div B hdet hik,
            show i - 1 + 1 = i by omega, hb_im1, hb_ip1]
        have h1 : (bD (gramMat B') i : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B' hdet' (by omega)).ne'
        have h2 : (bD (gramMat B) i : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
        field_simp [h1, h2]
      dsimp only [a, b, a', b']; unfold gsSqR
      rw [dite_eq_left (by omega), dite_eq_left hik, dite_eq_left (by omega), dite_eq_left hik]
      exact_mod_cast hQ
    have hb'_le_a : b' ≤ a := by
      dsimp only [b', a]; unfold gsSqR; rw [dite_eq_left hik, dite_eq_left (by omega)]
      refine (Rat.cast_le (K := ℝ)).mpr ?_
      rw [gsSqQ_eq_bD_div B' hdet' hik, gsSqQ_eq_bD_div B hdet (by omega), show i - 1 + 1 = i by omega, hb_ip1]
      have hd_i'_pos : (0 : ℚ) < (bD (gramMat B') i : ℚ) := by exact_mod_cast bD_gram_pos B' hdet' (by omega)
      have hd_im1_pos : (0 : ℚ) < (bD (gramMat B) (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun x y => by simp only [gramMat, Matrix.of_apply, mul_comm]
      have hstep := bareiss_step (gramMat B) (m := i - 1) (i := i) (j := i) (by omega) hik hik
        (bD_gram_pos B hdet (by omega)).ne'
      rw [show i - 1 + 1 = i by omega, minorB_diag _ hik, minorB_symm _ hsym (i - 1) (i - 1) i,
          ← bD_rowSwap_adj_eq B hi hik] at hstep
      have hge : bD (gramMat B) (i - 1) * bD (gramMat B) (i + 1) ≤ bD (gramMat B) i * bD (gramMat B') i := by
        have := sq_nonneg (minorB (gramMat B) (i - 1) i (i - 1)); nlinarith
      rw [div_le_div_iff₀ hd_i'_pos hd_im1_pos]
      exact_mod_cast (by linarith only [hge] : bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1) ≤ bD (gramMat B) i * bD (gramMat B') i)
    have hsum_le : a' + b' ≤ a + b := by
      have hmul : 0 ≤ (a - a') * (a - b') := mul_nonneg (by linarith only [ha'_le_a]) (by linarith only [hb'_le_a])
      have hid : a * ((a + b) - (a' + b')) = (a - a') * (a - b') := by nlinarith only [hprod_ab]
      nlinarith only [hmul, hid, ha_pos]
    have hsqrt_prod : Real.sqrt a' * Real.sqrt b' = Real.sqrt a * Real.sqrt b := by
      rw [← Real.sqrt_mul ha'_pos.le, ← Real.sqrt_mul ha_pos.le, hprod_ab]
    have hsqrt_sum : Real.sqrt a' + Real.sqrt b' ≤ Real.sqrt a + Real.sqrt b := by
      have hsq : (Real.sqrt a' + Real.sqrt b') ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
        have h1 : (Real.sqrt a' + Real.sqrt b') ^ 2 = a' + b' + 2 * (Real.sqrt a' * Real.sqrt b') := by
          rw [add_sq, Real.sq_sqrt ha'_pos.le, Real.sq_sqrt hb'_pos.le]; ring
        have h2 : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
          rw [add_sq, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]; ring
        rw [h1, h2, hsqrt_prod]; linarith only [hsum_le]
      nlinarith only [hsq, Real.sqrt_nonneg a', Real.sqrt_nonneg b', Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hpair : (1 + Real.sqrt b' / T) * (1 + Real.sqrt a' / T) ≤ (1 + Real.sqrt b / T) * (1 + Real.sqrt a / T) := by
      have h1 : (1 + Real.sqrt b' / T) * (1 + Real.sqrt a' / T) =
          1 + (Real.sqrt a' + Real.sqrt b') / T + (Real.sqrt a' * Real.sqrt b') / T ^ 2 := by ring
      have h2 : (1 + Real.sqrt b / T) * (1 + Real.sqrt a / T) =
          1 + (Real.sqrt a + Real.sqrt b) / T + (Real.sqrt a * Real.sqrt b) / T ^ 2 := by ring
      rw [h1, h2, hsqrt_prod]
      have hdiv := div_le_div_of_nonneg_right hsqrt_sum hT.le
      linarith only [hdiv]
    exact mul_le_mul_of_nonneg_right hpair (Finset.prod_nonneg fun _ _ => by positivity)
  · by_cases hi_eq : i = jCap + 1
    · -- `i - 1 = jCap` is in range, `i` is outside
      have hm_j : jCap ∈ Finset.range (jCap + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.mul_prod_erase _ _ hm_j]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ hm_j]
      have hrest_eq : ∏ t ∈ (Finset.range (jCap + 1)).erase jCap, (1 + Real.sqrt (gsSqR B' t) / T) =
          ∏ t ∈ (Finset.range (jCap + 1)).erase jCap, (1 + Real.sqrt (gsSqR B t) / T) :=
        Finset.prod_congr rfl fun t ht => by
          have hne : t ≠ jCap := (Finset.mem_erase.mp ht).1
          have hlt : t < jCap + 1 := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
          rw [hgs_other t (by omega) (by omega) (by omega)]
      rw [hrest_eq]
      have hfac : 1 + Real.sqrt (gsSqR B' jCap) / T ≤ 1 + Real.sqrt (gsSqR B jCap) / T := by
        have hjeq : jCap = i - 1 := by omega
        rw [hjeq]
        have hdiv := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ha'_le_a) hT.le
        linarith only [hdiv]
      exact mul_le_mul_of_nonneg_right hfac (Finset.prod_nonneg fun _ _ => by positivity)
    · -- Neither `i - 1` nor `i` lies in `Finset.range (jCap + 1)`
      exact le_of_eq (Finset.prod_congr rfl fun t ht => by
        have hlt := Finset.mem_range.mp ht
        rw [hgs_other t (by omega) (by omega) (by omega)])

private theorem bD_le_of_lllPhi_lt {k i : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hi : 1 ≤ i) (hik : i < k)
    (hphi : lllPhi (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) < lllPhi (gramMat B)) :
    bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i ≤ bD (gramMat B) i := by
  set B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  unfold lllPhi at hphi
  have hmem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi, hik⟩
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem] at hphi
  have hrest_eq : ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B') t =
      ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) t :=
    Finset.prod_congr rfl fun t ht => by
      have hne := (Finset.mem_erase.mp ht).1
      have htk := (Finset.mem_Ico.mp (Finset.mem_erase.mp ht).2).2
      exact bD_rowSwap_adj_ne B hi hik (by omega) hne
  have hrest_pos : 0 < ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) t :=
    Finset.prod_pos fun t ht =>
      bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp ht).2).2; omega)
  rw [hrest_eq] at hphi
  exact (lt_of_mul_lt_mul_right hphi hrest_pos.le).le

private theorem step0_postLLL_tightParams {k m : Nat} {B_init : Fin k → Fin k → Int}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hmk : m ≤ k) :
    LLLTightParams m 0 m B_init ((2 : ℚ) ^ 213) ((2 : ℚ) ^ 110) 1 1 (fun _ => 1) where
  hk1 := hk1
  hk65 := hk65
  hlo_hi := Nat.zero_le m
  hhi_m := le_rfl
  hm_k := hmk
  hM_nn := by positivity
  hM_le := pow_le_pow_right₀ (by norm_num) (by decide)
  hM_S1 := by
    have h65 : (65 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
    calc (65 : ℚ) * (2 : ℚ) ^ 213 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 213 :=
          mul_le_mul_of_nonneg_right h65 (by positivity)
      _ = ((2 : ℚ) ^ 110) ^ 2 := by rw [← pow_add, ← pow_mul]
  hM_156 := by
    have h65 : (65 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
    calc (65 : ℚ) * (2 : ℚ) ^ 213 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 213 :=
          mul_le_mul_of_nonneg_right h65 (by positivity)
      _ = (2 : ℚ) ^ 220 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 312 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((2 : ℚ) ^ 156) ^ 2 := by rw [← pow_mul]
  hS1_ge := one_le_pow₀ (by norm_num)
  hS1_le := pow_le_pow_right₀ (by norm_num) (by decide)
  hGsq_ge := le_rfl
  hGsq_sq := by norm_num
  hG_const := fun _ _ => rfl
  hP_unred := by
    have h92 : (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 143 := by
      have h1 : (9 / 2 : ℚ) ^ k ≤ (9 / 2 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      have h5 : (9 / 2 : ℚ) ^ 5 ≤ (2 : ℚ) ^ 11 := by norm_num
      have h65 : ((9 / 2 : ℚ) ^ 5) ^ 13 ≤ ((2 : ℚ) ^ 11) ^ 13 := pow_le_pow_left₀ (by positivity) h5 13
      rw [← pow_mul, ← pow_mul] at h65
      exact h1.trans h65
    have h6000 : (6000 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
    calc (6000 : ℚ) * 1 * 1 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 110
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 143 * (2 : ℚ) ^ 110 := by
          simp only [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h6000 h92 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 266 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
  hS1_sr := by
    have h48 : (48 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ 65 :=
      (pow_le_pow_right₀ (by norm_num) hk65).trans (pow_le_pow_left₀ (by positivity) (by norm_num) 65)
    have h3 : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
    calc (3 : ℚ) * (48 / 25 : ℚ) ^ k * 1 * (2 : ℚ) ^ 110
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 110 := by
          simp only [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h48 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 177 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 254 := pow_le_pow_right₀ (by norm_num) (by decide)
  hlo_gap := fun h => absurd h (Nat.lt_irrefl 0)

/-- Wide `j_postLLL(0, m)` (`M_sq = 2^213, S1 = 2^110, G = 1`) preserving
`∀ t ≤ jCap, (gsSqQ B t _ : ℝ) ≤ B_cap` across every Lovász swap in `≤ 10^18` cycles! -/
theorem step0_postLLL_cap_wide {regions : MemoryRegions} {image : Image}
    {myBase sb k m jCap ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {B_cap : ℝ} {P_cap : ℝ → ℝ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hmk : m ≤ k) (hjCap : jCap < k)
    (hdet0 : (Matrix.of B_init).det ≠ 0)
    (hBm0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hcap0 : ∀ t (ht : t ≤ jCap) (htk : t < k), (gsSqQ B_init t htk : ℝ) ≤ B_cap)
    (hprod0 : ∀ T : ℝ, 0 < T → (∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR B_init t) / T)) ≤ P_cap T)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = 0#64) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 m)
    (hx14 : s0.getReg .x14 = 0#64) (hx15 : s0.getReg .x15 = 0#64) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k 0 m 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock 0 m B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      (∀ t (ht : t ≤ jCap) (htk : t < k), (gsSqQ Bf t htk : ℝ) ≤ B_cap) ∧
      (∀ T : ℝ, 0 < T → (∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR Bf t) / T)) ≤ P_cap T) ∧
      FPCholeskyInvTight Bf (fun a b => getS sf (muTriAddr sb a b) 7)
        (fun a => getS sf (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1) := by
  have hsb := mem.hsb_lt
  have P := step0_postLLL_tightParams (B_init := B_init) hk1 hk65 hmk
  let C0 : LLLLoopContract sb k 0 m 0 0 := lllTightContract mem P
  let C : LLLLoopContract sb k 0 m 0 0 :=
    { Inv := fun i s => C0.Inv i s ∧
        (∀ t (ht : t ≤ jCap) (htk : t < k), (gsSqQ (stateToMat sb m B_init s) t htk : ℝ) ≤ B_cap) ∧
        (∀ T : ℝ, 0 < T → (∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR (stateToMat sb m B_init s) t) / T)) ≤ P_cap T)
      pot := C0.pot
      Early := fun _ => False
      step_valid := fun i s h0i him ⟨hInv0, hcap, hprod⟩ => by
        obtain ⟨G0, MU0, D0, hG0, hMU0, hD0, hDp, hG0f, hT0f, hP0f, hM0f, hcont0⟩ :=
          C0.step_valid i s h0i him hInv0
        refine ⟨G0, MU0, D0, hG0, hMU0, hD0, hDp, hG0f, hT0f, hP0f, hM0f, fun s_c0 hme0 hmu0 => ?_⟩
        obtain ⟨Bmat, psi, p, sr0, hBmat, hpsi, hsr0r, hsr0m, hsr0p, hsrfit, hcont1⟩ :=
          hcont0 s_c0 hme0 hmu0
        refine ⟨Bmat, psi, p, sr0, hBmat, hpsi, hsr0r, hsr0m, hsr0p, hsrfit, fun s_sr hs0 hs1 => ?_⟩
        obtain ⟨G1, hG1, hG1f, hT1f, hP1f, hM1f, hcont2⟩ := hcont1 s_sr hs0 hs1
        refine ⟨G1, hG1, hG1f, hT1f, hP1f, hM1f, fun s_c1 hme1 hr1 hm1 => ?_⟩
        obtain ⟨hlovf, hM447, hD0nn, hsw0, hst0⟩ := hcont2 s_c1 hme1 hr1 hm1
        set B0 := stateToMat sb m B_init s
        set Bc1 := stateToMat sb m B_init s_c1
        have hdetB0 : (Matrix.of B0).det ≠ 0 := hInv0.2.2.2.2.2.2.1.hdet
        have hBc1_oth : ∀ r (hr : r < k), r ≠ i → Bc1 ⟨r, hr⟩ = B0 ⟨r, hr⟩ := fun r hr hne => by
          by_cases hrm : r < m
          · funext c; dsimp only [Bc1, B0, stateToMat]; rw [ite_eq_left hrm, ite_eq_left hrm]
            have hmul : r * k + c.val < 65 * 65 := by
              have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
            have h1 : getS s_c1 (bEntryAddr sb k r c.val) 4 = getS s_sr (bEntryAddr sb k r c.val) 4 :=
              getS_congr fun w hw => hme1.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
                (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1]
            by_cases hi0 : i = 0
            · rw [hs0 hi0]
            · obtain ⟨hme_sr, _, _⟩ := hs1 (by omega)
              have h2 : getS s_sr (bEntryAddr sb k r c.val) 4 = getS s_c0 (bEntryAddr sb k r c.val) 4 :=
                getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                  unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP Step0.OFF_PSI_ARR
                  rintro (h | h | h | h | h | ⟨_, h⟩) <;> try omega
                  · by_cases hlt : r < i
                    · have hmul1 : (r + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; have hc := c.isLt; omega
                    · have hmul1 : (i + 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; omega)
              have h3 : getS s_c0 (bEntryAddr sb k r c.val) 4 = getS s (bEntryAddr sb k r c.val) 4 :=
                getS_congr fun w hw => hme0.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
                  (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
              rw [h2, h3]
          · funext c; dsimp only [Bc1, B0, stateToMat]; rw [ite_eq_right hrm, ite_eq_right hrm]
        have hBc1_rowi : ∃ coeff : Fin k → Int, coeff ⟨i, by omega⟩ = 1 ∧
            (∀ u : Fin k, i < u.val → coeff u = 0) ∧
            ∀ c : Fin k, Bc1 ⟨i, by omega⟩ c = ∑ u : Fin k, coeff u * B0 u c := by
          by_cases hi0 : i = 0
          · refine ⟨fun u => if u = ⟨i, by omega⟩ then 1 else 0, by simp only [↓reduceIte],
              fun u hu => if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), fun c => ?_⟩
            rw [Finset.sum_eq_single ⟨i, by omega⟩ (fun u _ hne => by dsimp only; rw [if_neg hne, zero_mul])
              (fun h => absurd (Finset.mem_univ _) h)]
            dsimp only; rw [if_pos rfl, one_mul]
            dsimp only [Bc1, B0, stateToMat]; rw [ite_eq_left him, ite_eq_left him]
            have hmul : i * k + c.val < 65 * 65 := by
              have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [getS_congr fun w hw => hme1.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
              (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega), hs0 hi0]
          · obtain ⟨_, hrow_sr, _⟩ := hs1 (by omega)
            have hBmat0 : ∀ r (hr : r < i), ∀ c (hc : c < k), Bmat r c = B0 ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
              have hmul : r * k + c < 65 * 65 := by
                have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
              rw [← hBmat r (by omega) c hc]
              dsimp only [B0, stateToMat]; rw [ite_eq_left (by omega : r < m)]
              exact getS_congr fun w hw => hme0.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
                (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            have hsr0_init : ∃ coeff : Fin k → Int, coeff ⟨i, by omega⟩ = 1 ∧
                (∀ u : Fin k, i < u.val → coeff u = 0) ∧
                ∀ c (hc : c < k), sr0.row c = ∑ u : Fin k, coeff u * B0 u ⟨c, hc⟩ := by
              refine ⟨fun u => if u = ⟨i, by omega⟩ then 1 else 0, by simp only [↓reduceIte],
                fun u hu => if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), fun c hc => ?_⟩
              rw [Finset.sum_eq_single ⟨i, by omega⟩ (fun u _ hne => by dsimp only; rw [if_neg hne, zero_mul])
                (fun h => absurd (Finset.mem_univ _) h)]
              dsimp only; rw [if_pos rfl, one_mul, hsr0r c hc, ← hBmat i le_rfl c hc]
              have hmul : i * k + c < 65 * 65 := by
                have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
              dsimp only [B0, stateToMat]; rw [ite_eq_left him]
              exact getS_congr fun w hw => hme0.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
                (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            obtain ⟨coeff, hci, hgt, hcomb⟩ :=
              srLoopFn_row_comb B0 Bmat MU0 psi p 0 i (by omega) hBmat0 i le_rfl sr0 hsr0_init
            refine ⟨coeff, hci, hgt, fun c => ?_⟩
            have hmul : i * k + c.val < 65 * 65 := by
              have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
            dsimp only [Bc1, stateToMat]; rw [ite_eq_left him]
            have h1 : getS s_c1 (bEntryAddr sb k i c.val) 4 = getS s_sr (bEntryAddr sb k i c.val) 4 :=
              getS_congr fun w hw => hme1.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
                (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1, hrow_sr c.val c.isLt, hcomb c.val c.isLt]
        obtain ⟨coeff_i, hci1, hgt_i, hcomb_i⟩ := hBc1_rowi
        let M : Fin k → Fin k → Int := fun r u =>
          if r.val = i then coeff_i u else if u = r then 1 else 0
        have hBc1_lt : ∀ r (hr : r < k), (∀ u : Fin k, r < u.val → M ⟨r, hr⟩ u = 0) ∧
            M ⟨r, hr⟩ ⟨r, hr⟩ = 1 ∧ ∀ c : Fin k, Bc1 ⟨r, hr⟩ c = ∑ u : Fin k, M ⟨r, hr⟩ u * B0 u c := fun r hr => by
          by_cases hri : r = i
          · subst hri; refine ⟨fun u hu => by dsimp only [M]; rw [if_pos rfl]; exact hgt_i u hu,
              by dsimp only [M]; rw [if_pos rfl]; exact hci1,
              fun c => by rw [hcomb_i c]; exact Finset.sum_congr rfl fun u _ => by dsimp only [M]; rw [if_pos rfl]⟩
          · refine ⟨fun u hu => by dsimp only [M]; rw [if_neg hri, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)],
              by dsimp only [M]; rw [if_neg hri, if_pos rfl],
              fun c => ?_⟩
            rw [congrFun (hBc1_oth r hr hri) c, Finset.sum_eq_single ⟨r, hr⟩]
            · dsimp only [M]; rw [if_neg hri, if_pos rfl, one_mul]
            · intro u _ hne; dsimp only [M]; rw [if_neg hri, if_neg hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hM_det : (Matrix.of M).det = 1 := by
          have htri : (Matrix.of M).IsLowerTriangular := fun r u hlt =>
            (hBc1_lt r.val r.isLt).1 u (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hlt))
          rw [Matrix.det_of_isLowerTriangular (Matrix.of M) htri]
          exact Finset.prod_eq_one fun r _ => (hBc1_lt r.val r.isLt).2.1
        have hdetBc1_eq : (Matrix.of Bc1).det = (Matrix.of B0).det := by
          have hmul : Matrix.of Bc1 = Matrix.of M * Matrix.of B0 := by
            ext r c; simp only [Matrix.mul_apply, Matrix.of_apply]; exact (hBc1_lt r.val r.isLt).2.2 c
          rw [hmul, Matrix.det_mul, hM_det, one_mul]
        have hdetBc1 : (Matrix.of Bc1).det ≠ 0 := by rw [hdetBc1_eq]; exact hdetB0
        have hgs_Bc1 : ∀ t (ht : t < k), gsSqQ Bc1 t ht = gsSqQ B0 t ht :=
          step0_gsSq_eq_of_lowerTri hdetB0 (by rw [hdetBc1_eq])
            (fun r => ⟨M r, (hBc1_lt r.val r.isLt).1, (hBc1_lt r.val r.isLt).2.2⟩)
        have hphi_Bc1 : lllPhi (gramMat Bc1) = lllPhi (gramMat B0) := by
          unfold lllPhi; refine Finset.prod_congr rfl fun t ht => ?_
          have htk := (Finset.mem_Ico.mp ht).2
          have hQ : (bD (gramMat Bc1) t : ℚ) = (bD (gramMat B0) t : ℚ) := by
            rw [bD_eq_prod_gsSqQ Bc1 hdetBc1 (by omega), bD_eq_prod_gsSqQ B0 hdetB0 (by omega)]
            exact Finset.prod_congr rfl fun u _ => hgs_Bc1 u.val (by omega)
          exact_mod_cast hQ
        refine ⟨hlovf, hM447, hD0nn, fun s_sw hi0 hsw hme_sw hrows_sw hpsi_sw => ?_,
          fun s_st hpass hme_st hMU_st hD_st => ?_⟩
        · obtain ⟨hInv_sw, hpot_sw⟩ := hsw0 s_sw hi0 hsw hme_sw hrows_sw hpsi_sw
          have hBsw_eq : stateToMat sb m B_init s_sw = rowSwap Bc1 ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := by
            funext r c
            by_cases hrm : r.val < m
            · dsimp only [stateToMat, rowSwap, Bc1]
              rw [ite_eq_left hrm]
              by_cases hr1 : r = ⟨i - 1, by omega⟩
              · rw [hr1, Equiv.swap_apply_left, ite_eq_left him]; exact (hrows_sw c.val c.isLt).1
              · by_cases hr2 : r = ⟨i, by omega⟩
                · rw [hr2, Equiv.swap_apply_right, ite_eq_left (by omega : i - 1 < m)]; exact (hrows_sw c.val c.isLt).2
                · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2, ite_eq_left hrm]
                  have hmul : r.val * k + c.val < 65 * 65 := by
                    have := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
                  have hne1 : r.val ≠ i - 1 := fun h => hr1 (Fin.ext h)
                  have hne2 : r.val ≠ i := fun h => hr2 (Fin.ext h)
                  exact getS_congr fun w hw => hme_sw _ (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                    unfold LovTestMod SwapRowsMod fpSlotAddr bEntryAddr Step0.OFF_PB0 OFF_DIVTMP OFF_FP_TB
                    rintro ((h | h) | h | h | ⟨h0, _⟩) <;> try omega
                    · by_cases hlt : r.val < i - 1
                      · have := Nat.mul_le_mul_right k (show r.val + 1 ≤ i - 1 by omega)
                        rw [Nat.add_mul, Nat.one_mul] at this; have hc := c.isLt; omega
                      · have := Nat.mul_le_mul_right k (show (i - 1) + 1 ≤ r.val by omega)
                        rw [Nat.add_mul, Nat.one_mul] at this; omega
                    · by_cases hlt : r.val < i
                      · have := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega)
                        rw [Nat.add_mul, Nat.one_mul] at this; have hc := c.isLt; omega
                      · have := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega)
                        rw [Nat.add_mul, Nat.one_mul] at this; omega)
            · dsimp only [stateToMat, rowSwap, Bc1]
              have hr1 : r ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hr2 : r ≠ ⟨i, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              rw [ite_eq_right hrm, Equiv.swap_apply_of_ne_of_ne hr1 hr2, ite_eq_right hrm]
          have hphi_lt : lllPhi (gramMat (rowSwap Bc1 ⟨i - 1, by omega⟩ ⟨i, by omega⟩)) < lllPhi (gramMat Bc1) := by
            have hnat_lt : (lllPhi (gramMat (rowSwap Bc1 ⟨i - 1, by omega⟩ ⟨i, by omega⟩))).toNat <
                (lllPhi (gramMat Bc1)).toNat := by
              by_contra hge
              have hle := lllPot_mono (Nat.le_of_not_lt hge)
              dsimp only [C0, lllTightContract] at hpot_sw
              rw [hBsw_eq, ← hphi_Bc1] at hpot_sw
              omega
            have hpos1 : 0 ≤ lllPhi (gramMat (rowSwap Bc1 ⟨i - 1, by omega⟩ ⟨i, by omega⟩)) :=
              Finset.prod_nonneg fun t ht => (bD_gram_pos _ (by
                rw [det_rowSwap Bc1 (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
                exact neg_ne_zero.mpr hdetBc1) (by have := (Finset.mem_Ico.mp ht).2; omega)).le
            have hpos2 : 0 ≤ lllPhi (gramMat Bc1) :=
              Finset.prod_nonneg fun t ht => (bD_gram_pos Bc1 hdetBc1 (by have := (Finset.mem_Ico.mp ht).2; omega)).le
            omega
          have hbD_le := bD_le_of_lllPhi_lt hdetBc1 (by omega) (by omega) hphi_lt
          have hprod_Bc1 : ∀ T : ℝ, 0 < T →
              (∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR Bc1 t) / T)) ≤ P_cap T := fun T hT => by
            have heq : ∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR Bc1 t) / T) =
                ∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR B0 t) / T) :=
              Finset.prod_congr rfl fun t ht => by
                have htk : t < k := by have := Finset.mem_range.mp ht; omega
                congr 2; congr 1; unfold gsSqR; rw [dite_eq_left htk, dite_eq_left htk, hgs_Bc1 t htk]
            rw [heq]; exact hprod T hT
          refine ⟨⟨hInv_sw, fun t ht htk => ?_, fun T hT => ?_⟩, hpot_sw⟩
          · rw [hBsw_eq]
            exact swap_preserves_prefix_cap_of_bD_le hdetBc1 (by omega) (by omega)
              (fun u hu huk => by rw [hgs_Bc1 u huk]; exact hcap u hu huk) hbD_le t ht htk
          · rw [hBsw_eq]
            exact (swap_preserves_suffix_prod_of_bD_le hdetBc1 (by omega) (by omega) hjCap hbD_le hT).trans (hprod_Bc1 T hT)
        · obtain ⟨hEarly, hCont⟩ := hst0 s_st hpass hme_st hMU_st hD_st
          refine ⟨fun h => (h.2.1 rfl).elim, fun hnot => ?_⟩
          obtain ⟨hInv_st, hpot_st⟩ := hCont hnot
          have hBst_eq : stateToMat sb m B_init s_st = Bc1 := by
            funext r c; dsimp only [stateToMat, Bc1]; split_ifs with hrm
            · have hmul : r.val * k + c.val < 65 * 65 := by
                have := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
              exact getS_congr fun w hw => hme_st _ (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                unfold LovTestMod StoreRowMod fpSlotAddr bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_DIVTMP OFF_FP_TB OFF_MU OFF_D
                rintro ((h | h) | h | ⟨j, hj, h⟩ | h) <;> omega)
            · rfl
          refine ⟨⟨hInv_st, fun t ht htk => by rw [hBst_eq, hgs_Bc1 t htk]; exact hcap t ht htk, fun T hT => ?_⟩, hpot_st⟩
          rw [hBst_eq]
          have heq : ∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR Bc1 t) / T) =
              ∏ t ∈ Finset.range (jCap + 1), (1 + Real.sqrt (gsSqR B0 t) / T) :=
            Finset.prod_congr rfl fun t ht => by
              have htk : t < k := by have := Finset.mem_range.mp ht; omega
              congr 2; congr 1; unfold gsSqR; rw [dite_eq_left htk, dite_eq_left htk, hgs_Bc1 t htk]
          rw [heq]; exact hprod T hT }
  have hB0_eq : stateToMat sb m B_init s0 = B_init := by
    funext r c; dsimp only [stateToMat]; split_ifs with hrm
    · exact hBm0 r.val r.isLt c.val c.isLt
    · rfl
  have hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ 72000000 := by
    have hphi_Q : (lllPhi (gramMat B_init) : ℚ) ≤ (2 : ℚ) ^ (213 * 4160) := by
      have hbD_le : ∀ t (ht : t ≤ k), (bD (gramMat B_init) t : ℚ) ≤ ((2 : ℚ) ^ 213) ^ t := fun t ht => by
        rw [bD_eq_prod_gsSqQ B_init hdet0 ht]
        calc ∏ i : Fin t, gsSqQ B_init i.val (by omega)
            ≤ ∏ _i : Fin t, (2 : ℚ) ^ 213 :=
              Finset.prod_le_prod₀ (fun i _ => (bStar_props B_init hdet0 i.val (by omega)).2.1.le)
                (fun i _ => hgs0 i.val (by omega))
          _ = ((2 : ℚ) ^ 213) ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      unfold lllPhi; rw [Int.cast_prod]
      calc ∏ t ∈ Finset.Ico 1 k, (bD (gramMat B_init) t : ℚ)
          ≤ ∏ _t ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 213) ^ 65 := by
            refine Finset.prod_le_prod₀ (fun t ht => by
              have := (Finset.mem_Ico.mp ht).2
              exact_mod_cast (bD_gram_pos B_init hdet0 (by omega)).le) fun t ht => ?_
            have htk := (Finset.mem_Ico.mp ht).2
            exact (hbD_le t (by omega)).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
        _ = (((2 : ℚ) ^ 213) ^ 65) ^ (k - 1) := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ (((2 : ℚ) ^ 213) ^ 65) ^ 64 := pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))) (by omega)
        _ = (2 : ℚ) ^ (213 * 4160) := by rw [← pow_mul, ← pow_mul]
    have hphi_N : (lllPhi (gramMat B_init)).toNat ≤ 2 ^ (213 * 4160) := by
      have hpos : 0 ≤ lllPhi (gramMat B_init) :=
        Finset.prod_nonneg fun t ht => (bD_gram_pos B_init hdet0 (by have := (Finset.mem_Ico.mp ht).2; omega)).le
      have hZ : lllPhi (gramMat B_init) ≤ (2 : Int) ^ (213 * 4160) := by exact_mod_cast hphi_Q
      omega
    have hlog_le : Nat.log2 (lllPhi (gramMat B_init)).toNat ≤ 213 * 4160 := by
      by_cases h0 : (lllPhi (gramMat B_init)).toNat = 0
      · rw [h0]; decide
      · have hlt : (lllPhi (gramMat B_init)).toNat < 2 ^ (213 * 4160 + 1) :=
          Nat.lt_of_le_of_lt hphi_N (Nat.pow_lt_pow_right (by decide) (by omega))
        have hlt2 := (Nat.log2_lt h0).mpr hlt
        omega
    have h1 := lllPot_le (lllPhi (gramMat B_init)).toNat
    omega
  have hinit_ok : ∀ st, (∀ a < 2 ^ 64, ¬(sb + OFF_S0_STK ≤ a ∧ a < sb + OFF_S0_STK + 72) → rdW st a = rdW s0 a) →
      C.Inv 0 st ∧ C.pot st ≤ 72000000 := fun st hst => by
    have hBst : stateToMat sb m B_init st = B_init := by
      rw [← hB0_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by
          have := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        exact getS_congr fun w hw => hst _ (by unfold bEntryAddr Step0.OFF_PB0; omega)
          (by unfold bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
      · rfl
    refine ⟨⟨?_, fun t ht htk => by rw [hBst]; exact hcap0 t ht htk, fun T hT => by rw [hBst]; exact hprod0 T hT⟩,
      by dsimp only [C, C0, lllTightContract]; rw [hBst]; exact hpot0⟩
    dsimp only [C0, lllTightContract, LLLMathInvTight]; rw [hBst]
    exact ⟨sameRowLat_refl B_init, rfl, fun _ _ _ => rfl, hgs0, fun r _ hrk => hrow0 r hrk,
      fun r _ hrk c => hB156_0 r hrk c,
      fpCholeskyInvTight_zero hk65 hdet0 (fun _ => le_rfl) (fun _ _ => le_rfl) (one_le_pow₀ (by norm_num)),
      fun r hr _ _ => ⟨fun u => if u = ⟨r, hr⟩ then 1 else 0,
        fun u hu => ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
        fun t => by
          rw [Finset.sum_eq_single ⟨r, hr⟩]
          · simp only [↓reduceIte, one_mul]
          · intro u _ hne; simp only [hne, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim⟩,
      fun _ _ => le_rfl⟩
  have hI_mono : ∀ st1 st2, st1.mem = st2.mem → C.Inv m st1 → C.Inv m st2 := fun st1 st2 hmem ⟨hI, hcp, hpr⟩ => by
    have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hMU : (fun a b => getS st2 (muTriAddr sb a b) 7) = fun a b => getS st1 (muTriAddr sb a b) 7 :=
      funext fun a => funext fun b => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS st2 (dEntryAddr sb a) 14) = fun a => getS st1 (dEntryAddr sb a) 14 :=
      funext fun a => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    refine ⟨?_, fun t ht htk => by rw [hB]; exact hcp t ht htk, fun T hT => by rw [hB]; exact hpr T hT⟩
    dsimp only [C0, lllTightContract, LLLMathInvTight] at hI ⊢; rw [hB, hMU, hD]; exact hI
  obtain ⟨sf, hrun, hpc', hme', hcs', hpost⟩ :=
    fpLLLRange_spec_gen hslice hL hmy mem hk1 hk65 (Nat.zero_le m) hmk (Nat.zero_le 384) (Nat.zero_le 1) hret C
      hinit_ok (fun _ _ _ h => h) hI_mono hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  rcases hpost with ⟨_, hInvf, hcapf, hprodf⟩ | ⟨_, _, hE⟩
  · dsimp only [C0, lllTightContract, LLLMathInvTight] at hInvf
    obtain ⟨hlatf, hdetf, hfixf, hgsf, hrowf, hB156f, hcholf, hspanf, _⟩ := hInvf
    set Bf := stateToMat sb m B_init sf
    have hBm_f : ∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩ := fun r hr c hc => by
      dsimp only [Bf, stateToMat]; split_ifs with hrm
      · rfl
      · have hmul : r * k + c < 65 * 65 := by
          have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hneq : ∀ w < 4, ¬LLLRangeMod sb k 0 m 0 (bEntryAddr sb k r c + 8 * w) := fun w hw hm' => by
          unfold LLLRangeMod at hm'
          rcases hm' with hS | hB
          · unfold bEntryAddr Step0.OFF_PB0 OFF_S0_STK at hS; omega
          · rcases hB with hc | hl | ⟨i', hi1, hi2, hs | hst | ⟨_, hsw⟩⟩
            · unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP at hc; omega
            · unfold LovTestMod fpSlotAddr bEntryAddr Step0.OFF_PB0 OFF_DIVTMP OFF_FP_TB at hl; omega
            · unfold SizeRedMod fpSlotAddr psiEntryAddr bEntryAddr Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP Step0.OFF_PSI_ARR at hs
              rcases hs with h | h | h | h | h | ⟨h0, _⟩ <;> try omega
              · have hle1 : (i' + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hle1
                have hge1 : m * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
                omega
            · unfold StoreRowMod muTriAddr dEntryAddr bEntryAddr Step0.OFF_PB0 OFF_DIVTMP OFF_MU OFF_D at hst
              rcases hst with h | ⟨j, hj, h⟩ | h <;> omega
            · unfold SwapRowsMod bEntryAddr Step0.OFF_PB0 at hsw
              rcases hsw with h | h | ⟨h0, _⟩ <;> try omega
              · have hle1 : (i' - 1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hle1
                have hge1 : m * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
                omega
              · have hle1 : (i' + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hle1
                have hge1 : m * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
                omega
        exact (getS_congr fun w hw => hme'.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (hneq w hw)).trans (hBm0 r hr c hc)
    have hblkf : SameRowBlock 0 m B_init Bf :=
      ⟨hlatf.symm, fun r hr => absurd hr (Nat.not_lt_zero _), fun r hr => hfixf r.val r.isLt (Or.inr (by omega)),
       fun r _ hrm => by simpa only [Nat.zero_add] using hspanf r.val r.isLt (Nat.zero_le _) (by omega)⟩
    have hrowf_all : ∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2 := fun r hr => by
      by_cases hrm : r < m
      · exact hrowf r hrm hr
      · have hreq : rowSqQ Bf r hr = rowSqQ B_init r hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hfixf r hr (Or.inr (by omega))) c]
        unfold rowSqS; rw [hreq]; exact hrow0 r hr
    have hB156f_all : ∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun r hr c => by
      by_cases hrm : r < m
      · exact hB156f r hrm hr c
      · rw [congrFun (hfixf r hr (Or.inr (by omega))) c]; exact hB156_0 r hr c
    have hcy : (2 * 72000000 + (m - 0)) * LLL_ITER_CYC + 100 ≤ 10 ^ 18 := by
      unfold LLL_ITER_CYC; omega
    exact ⟨sf, Bf, hrun.mono hcy hcy, hpc', hme', hcs', hblkf, hdetf, hBm_f, hgsf, hrowf_all, hB156f_all,
      hcapf, hprodf, hcholf⟩
  · exact False.elim hE

-- =====================================================================
-- Section 4: Tight `fpCholRefresh(0, m)` Requiring ONLY `1 ≤ gsSqQ B 0`
-- =====================================================================

/-- Exact tight `fpCholRefresh(0, m)` requiring ONLY `hlow0 : 0 < m → 1 ≤ gsSqS B 0 _ 0`
(always true for any nonzero integer vector `B 0`!). -/
theorem step0_fpCholRefresh_lo0 {regions : MemoryRegions} {image : Image}
    {myBase sb k m ret : Nat} {S : S8SubBases} {s0 : State}
    {B_init : Fin k → Fin k → Int}
    (hslice : SliceAt image myBase (fpCholRefreshCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 32 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hmk : m ≤ k)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hdet : (Matrix.of B_init).det ≠ 0)
    (hgs : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 302)
    (hrow : ∀ r (hr : r < m), rowSqS B_init r (by omega) 0 ≤ ((2 : ℚ) ^ 156) ^ 2)
    (hmu : ∀ a b (ha : a < m) (hb : b < a), |gsMuQ B_init a b (by omega) (by omega)| ≤ 501 / 1000)
    (hlov : ∀ a (ha : a + 1 < m), gsSqS B_init a (by omega) 0 ≤ (136 / 100 : ℚ) * gsSqS B_init (a + 1) (by omega) 0)
    (hlow0 : 0 < m → (1 : ℚ) ≤ gsSqS B_init 0 (by omega) 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = 0#64) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 m) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (CholRefreshMod sb 0 m) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ r (hr : r < m) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩) ∧
      FPCholeskyInvTight B_init (fun a b => getS sf (muTriAddr sb a b) 7)
        (fun a => getS sf (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1) := by
  have hsb := mem.hsb_lt
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  let Inv : Nat → State → Prop := fun i s =>
    i ≤ m ∧
    (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩) ∧
    FPCholeskyInvTight B_init (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) (fun _ => 1)
  have htri_lt : ∀ {a b i j : Nat}, a < i → b < a → a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
    intro a b i j ha hb
    have h1 : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_comm (i - 1) i] at h1
    have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
      rcases a with _ | a'; · decide
      · obtain ⟨u, hu⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
        rw [show a' + 1 - 1 = a' by omega] at hu
        have hmul : (a' + 1) * (a' + 2) = 2 * (u + (a' + 1)) := by
          calc (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
            _ = 2 * u + (a' + 1) * 2 := by rw [hu]
            _ = 2 * (u + (a' + 1)) := by ring
        rw [show a' + 1 - 1 = a' by omega, show a' + 1 + 1 = a' + 2 by omega,
            hu, hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := Nat.div_le_div_right h1
    omega
  let C : CholRefreshContract sb k 0 m :=
    { Inv := Inv
      inv_mem := fun i s1 s2 hmem hI => ⟨hI.1, fun r hr c hc =>
        (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.1 r hr c hc),
        by
          have hM : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 :=
            funext fun a => funext fun b => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 :=
            funext fun a => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          rw [hM, hD]; exact hI.2.2⟩
      step_fit := fun i s _ him hI => by
        obtain ⟨_, hBm, hchol⟩ := hI
        have hik : i < k := by omega
        set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7
        set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
        set G1 : Nat → Nat → Int := fun a b =>
          if ha : a < k then if hb : b < k then gramMat B_init ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
        have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
          dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
          have hB_s : stateToMat sb m B_init s = B_init := by
            funext r c; dsimp only [stateToMat]; split_ifs with hrm
            · exact hBm r hrm c c.isLt
            · rfl
          rw [stateToMat_gram_eq him (by omega) hmk, hB_s]
        have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
          have herr := hchol.hD_err j hj
          have hgp := gsSqS_pos B_init hdet (by omega : j < k) 0
          have hsm : (1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
            rw [div_le_div_iff₀ hP_pos (by norm_num)]
            have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
            linarith only [hmul, hchol.hG_big]
          have hlo : (9999 / 10000 : ℚ) * gsSqS B_init j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
            linarith only [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hsm hgp.le]
          exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
        have hred1 := fp_cholesky_reduced_err_tight hchol hik (by decide : 0 ≤ 384)
          (fun j hj => hmu i j him hj)
          (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
          (fun j hj => by
            rw [fpCholRShift_eq]; congr 1
            dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte])
          (fun _ _ => rfl)
        have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
          have herr := (hred1.1 j hj).2
          have hsm : (27 / 20 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
            rw [one_mul, mul_div_assoc', div_le_div_iff₀ hP_pos (by norm_num)]
            have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
            have hbig := hchol.hG_big; rw [one_mul] at hbig
            calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j * 1000
                ≤ (37 / 10 : ℚ) ^ k * 10000 := by
                  have h1 : (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j ≤ (37 / 10 : ℚ) ^ k * 10 := by
                    calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j
                        ≤ 10 * (37 / 10 : ℚ) ^ j := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                      _ ≤ 10 * (37 / 10 : ℚ) ^ k := mul_le_mul_of_nonneg_left hmul (by norm_num)
                      _ = (37 / 10 : ℚ) ^ k * 10 := mul_comm _ _
                  exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans_eq (by ring)
              _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact hbig
          have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_init i j hik (by omega))
            (gsMuQ B_init i j hik (by omega))
          rw [sub_add_cancel] at htri
          linarith only [htri, herr, hsm, hmu i j him hj]
        have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
          have h1 := hM1_one j hj
          rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
          have h2 : |fpCholMUShift G1 MU0 D0 i j| ≤ (2 : Int) ^ 384 := by exact_mod_cast h1
          have h3 : (2 : Int) ^ 384 < (2 : Int) ^ 447 := pow_lt_pow_right₀ (by decide) (by decide)
          have := abs_le.mp h2; omega
        have hsm_one : ∀ j (hj : j < i), (1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := fun j hj => by
          rw [one_mul, div_le_one hP_pos]
          have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
          have hbig := hchol.hG_big; rw [one_mul] at hbig
          calc (37 / 10 : ℚ) ^ j ≤ (37 / 10 : ℚ) ^ k := hmul
            _ ≤ (37 / 10 : ℚ) ^ k * 10000 := le_mul_of_one_le_right (by positivity) (by norm_num)
            _ ≤ (2 : ℚ) ^ 384 := hbig
        obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ :=
          fpChol_all_fit_tight hchol hik hk65 le_rfl (by decide : 0 ≤ 384)
            (one_le_pow₀ (by norm_num) : (1 : ℚ) ≤ (2 : ℚ) ^ 156) le_rfl
            (fun r hr => hrow r (by omega))
            (fun l hl => by
              unfold gsSqS; rw [pow_zero, div_one]
              exact (hgs l (by omega)).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)))
            G1
            (fun j hj => by dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte, Nat.sub_zero])
            (fun j hj => (hred1.1 j hj).1.trans (by
              have hgp := (gsSqS_pos B_init hdet (by omega : j < k) 0).le
              have h1 := mul_le_mul_of_nonneg_right (hsm_one j hj) hgp
              linarith only [h1, hgp]))
            (fun j hj => (hred1.1 j hj).2.trans (by
              have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
              have hbig := hchol.hG_big; rw [one_mul] at hbig
              rw [one_mul, mul_div_assoc', div_le_one hP_pos]
              calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j
                  ≤ 10000 * (37 / 10 : ℚ) ^ j := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                _ ≤ 10000 * (37 / 10 : ℚ) ^ k := mul_le_mul_of_nonneg_left hmul (by norm_num)
                _ = (37 / 10 : ℚ) ^ k * 10000 := mul_comm _ _
                _ ≤ (2 : ℚ) ^ 384 := hbig))
            (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
        refine ⟨G1, MU0, D0, hG1_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
          hG1_fit, hT1_fit, hP1_fit, hM1_447, fun s' hme hMU_new hD_new => ?_⟩
        have hMU_old : ∀ a < i, ∀ b < a, getS s' (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
          have ha_tri : a * (a - 1) / 2 + b < 2080 := by
            have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
          exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
            rintro (h | h | ⟨j, hj, h⟩ | h) <;> try omega
            · have := htri_lt (j := j) ha hb; omega)
        have hD_old : ∀ a < i, getS s' (dEntryAddr sb a) 14 = D0 a := fun a ha =>
          getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP
            rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
        have hD0_new : i = 0 → (getS s' (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B_init 0 (by omega) 0 := fun hi0 => by
          subst hi0; rw [hD_new, fpCholRShift_eq]
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
          have hG00 : G1 0 0 = gramMat B_init ⟨0, hik⟩ ⟨0, hik⟩ * (2 : Int) ^ 384 := by
            dsimp only [G1]; simp only [hik, ↓reduceDIte]
          rw [hG00]
          have hgs0 : gsSqS B_init 0 hik 0 = (gramMat B_init ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
            unfold gsSqS; rw [pow_zero, div_one, ← gsR_self B_init hdet hik, gsR_eq_cholesky B_init hik hik]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
          rw [hgs0, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ hP_pos.ne']
        have hDi_err : |(getS s' (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_init i hik 0| ≤
            ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0 := by
          by_cases hi0 : i = 0
          · subst hi0; rw [hD0_new rfl, sub_self, abs_zero]
            exact mul_nonneg (by positivity) (gsSqS_pos B_init hdet hik 0).le
          · rw [hD_new]
            have hRi := hred1.2.2 (by omega : 1 ≤ i)
            have hlov_i : gsSqS B_init (i - 1) (by omega) 0 ≤ (136 / 100 : ℚ) * gsSqS B_init i hik 0 := by
              simpa only [show i - 1 + 1 = i by omega] using hlov (i - 1) (by omega)
            calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_init i hik 0|
                ≤ (73 / 100 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init (i - 1) (by omega) 0 := hRi
              _ ≤ (73 / 100 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_init i hik 0) :=
                  mul_le_mul_of_nonneg_left hlov_i (by positivity)
              _ = (73 / 100 * 136 / 100 : ℚ) * (((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0) := by ring
              _ ≤ 1 * (((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) (gsSqS_pos B_init hdet hik 0).le)
              _ = _ := one_mul _
        have hchol_next : FPCholeskyInvTight B_init (fun a b => getS s' (muTriAddr sb a b) 7)
            (fun a => getS s' (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) (fun _ => 1) :=
          { hi := by omega, hdet := hdet, halpha_ge := by norm_num, halpha_le := by norm_num
            hG_ge1 := fun _ => le_rfl, hG_le := fun _ _ => le_rfl, hG_big := hchol.hG_big
            hlow0 := fun _ => by rw [one_mul]; exact hlow0 (by omega)
            hD0_exact := fun _ => by
              by_cases hi0 : i = 0
              · exact hD0_new hi0
              · rw [hD_old 0 (by omega)]; exact hchol.hD0_exact (by omega)
            hmu := fun a b ha hb => by
              by_cases hai : a < i
              · exact hchol.hmu a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; exact hmu a b him hb
            hlov := fun a ha => by
              have := hlov a (by omega); simpa only [mul_one] using this
            hD_err := fun a ha => by
              by_cases hai : a < i
              · rw [hD_old a hai]; exact hchol.hD_err a hai
              · have heq : a = i := by omega
                exact by subst heq; exact hDi_err
            hMU_err := fun a b ha hb => by
              by_cases hai : a < i
              · rw [hMU_old a hai b hb]; exact hchol.hMU_err a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new b hb]; exact (hred1.1 b hb).2
            hMU0_err := fun a ha ha0 => by
              by_cases hai : a < i
              · rw [hMU_old a hai 0 ha0]; exact hchol.hMU0_err a hai ha0
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new 0 ha0]; exact hred1.2.1 ha0 }
        refine ⟨by omega, fun r hr c hc => ?_, hchol_next⟩
        have hmul : r * k + c < 65 * 65 := by
          have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)).trans (hBm r hr c hc) }
  have hInv0 : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304)) → C.Inv 0 s1 := fun s1 hme =>
    ⟨Nat.zero_le m, fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by
        have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h0 : getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩ := by
        have := congrFun (congrFun hB0_eq ⟨r, by omega⟩) ⟨c, hc⟩
        dsimp only [stateToMat] at this; rw [ite_eq_left hr] at this; exact this
      exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
        unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans h0,
      fpCholeskyInvTight_zero hk65 hdet (fun _ => le_rfl) (fun _ _ => le_rfl) (one_le_pow₀ (by norm_num))⟩
  obtain ⟨sf, r, hpcf, hmf, hcsf, hInvf⟩ :=
    fpCholRefresh_spec hslice hS hmy mem hk1 hk65 (Nat.zero_le m) (by omega) hret C hInv0 hpc hra hx10 hx11 hx12 hx13
  exact ⟨sf, r.mono (by omega) (by omega), hpcf, hmf, hcsf, hInvf.2.1, hInvf.2.2⟩

end Submission.Tower
