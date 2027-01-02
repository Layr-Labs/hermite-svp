import Submission.Compressor.Dual.Log2BinSq

/-!
# Suffix & Prefix Log-Table Scans and Mode C Trichotomy Bridge (`Compressor.Dual.SuffixScan`)

Relocatable RV64IM log-table scans and math bridges:
- `suffixSelectFromLogsCode` (25 instrs): largest maximizer `s₀ ∈ [0, t)` of `sufSum(s) / (t - s)`.
- `prefixSelectFromLogsCode` (18 instrs): smallest minimizer `k_pref ∈ [1, t]` of `prefSum(j) / j`.
- `modeC_rv64_trichotomy`: exact Mode C self-dual trichotomy `(k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀`.
- `dualSelectSuffix_spread_transfer`: exact transfer to `Compressor.Dual.max_suffix_spread_of_isMax`.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure Log-Sum Helpers & Mathlib Correspondence
-- =====================================================================

/-- Suffix sum of 64-bit log table `logs[s .. t-1]`. -/
def logSufSum (logs : Nat → Nat) (s t : Nat) : Nat :=
  ∑ i ∈ Finset.Ico s t, logs i

/-- Prefix sum of 64-bit log table `logs[0 .. j-1]`. -/
def logPrefSum (logs : Nat → Nat) (j : Nat) : Nat :=
  ∑ i ∈ Finset.range j, logs i

/-- Log-quantized diagonal profile `r_q i = 2^(logs i / 2^25)` corresponding to `D_i ≈ r_i^2`. -/
noncomputable def logQuantDiag {t : Nat} (logs : Nat → Nat) : Fin t → ℝ :=
  fun i => (2 : ℝ) ^ ((logs i.val : ℝ) / ((2 ^ 25 : Nat) : ℝ))

theorem logQuantDiag_pos {t : Nat} (logs : Nat → Nat) (i : Fin t) :
    0 < logQuantDiag logs i :=
  Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _

theorem suffixProd_logQuantDiag {t : Nat} (logs : Nat → Nat) {s : Nat} (_hs : s ≤ t) :
    suffixProd (logQuantDiag (t := t) logs) s =
      (2 : ℝ) ^ ((logSufSum logs s t : ℝ) / ((2 ^ 25 : Nat) : ℝ)) := by
  unfold suffixProd logSufSum
  have hcongr : (∏ i ∈ Finset.Ico s t, if h : i < t then logQuantDiag (t := t) logs ⟨i, h⟩ else 1) =
      ∏ i ∈ Finset.Ico s t, (2 : ℝ) ^ ((logs i : ℝ) / ((2 ^ 25 : Nat) : ℝ)) :=
    Finset.prod_congr rfl fun i hi => by
      have hit : i < t := (Finset.mem_Ico.mp hi).2
      simp only [hit, ↓reduceDIte]; rfl
  rw [hcongr, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_div]
  congr 2; push_cast; rfl

theorem suffixScale_logQuantDiag {t : Nat} (logs : Nat → Nat) {s : Nat} (hs : s < t) :
    suffixScale (logQuantDiag (t := t) logs) s =
      (2 : ℝ) ^ ((logSufSum logs s t : ℝ) / (((t - s : Nat) : ℝ) * ((2 ^ 25 : Nat) : ℝ))) := by
  unfold suffixScale rootDet
  rw [suffixProd_logQuantDiag logs hs.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; field_simp

theorem prefixProd_logQuantDiag {t : Nat} (logs : Nat → Nat) {j : Nat} (hj : j ≤ t) :
    prefixProd (logQuantDiag (t := t) logs) j =
      (2 : ℝ) ^ ((logPrefSum logs j : ℝ) / ((2 ^ 25 : Nat) : ℝ)) := by
  unfold prefixProd logPrefSum
  have hcongr : (∏ i ∈ Finset.range j, if h : i < t then logQuantDiag (t := t) logs ⟨i, h⟩ else 1) =
      ∏ i ∈ Finset.range j, (2 : ℝ) ^ ((logs i : ℝ) / ((2 ^ 25 : Nat) : ℝ)) :=
    Finset.prod_congr rfl fun i hi => by
      have hit : i < t := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hj
      simp only [hit, ↓reduceDIte]; rfl
  rw [hcongr, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_div]
  congr 2; push_cast; rfl

theorem prefixScale_logQuantDiag {t : Nat} (logs : Nat → Nat) {j : Nat} (_hj1 : 1 ≤ j) (hjt : j ≤ t) :
    prefixScale (logQuantDiag (t := t) logs) j =
      (2 : ℝ) ^ ((logPrefSum logs j : ℝ) / ((j : ℝ) * ((2 ^ 25 : Nat) : ℝ))) := by
  unfold prefixScale rootDet
  rw [prefixProd_logQuantDiag logs hjt, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; field_simp

theorem suffixScale_logQuantDiag_le_iff {t : Nat} (logs : Nat → Nat)
    {s₁ s₂ : Nat} (hs₁ : s₁ < t) (hs₂ : s₂ < t) :
    suffixScale (logQuantDiag (t := t) logs) s₁ ≤ suffixScale (logQuantDiag (t := t) logs) s₂ ↔
      logSufSum logs s₁ t * (t - s₂) ≤ logSufSum logs s₂ t * (t - s₁) := by
  rw [suffixScale_logQuantDiag logs hs₁, suffixScale_logQuantDiag logs hs₂,
      Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  set P25 : ℝ := ((2 ^ 25 : Nat) : ℝ)
  have h25 : (0 : ℝ) < P25 := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have h1 : (0 : ℝ) < ((t - s₁ : Nat) : ℝ) * P25 := mul_pos (by exact_mod_cast (show 0 < t - s₁ by omega)) h25
  have h2 : (0 : ℝ) < ((t - s₂ : Nat) : ℝ) * P25 := mul_pos (by exact_mod_cast (show 0 < t - s₂ by omega)) h25
  rw [div_le_div_iff₀ h1 h2]
  constructor <;> intro h
  · have hR : (logSufSum logs s₁ t : ℝ) * ((t - s₂ : Nat) : ℝ) ≤
        (logSufSum logs s₂ t : ℝ) * ((t - s₁ : Nat) : ℝ) := by
      apply le_of_mul_le_mul_right _ h25
      linarith
    exact_mod_cast hR
  · have hR : (logSufSum logs s₁ t : ℝ) * ((t - s₂ : Nat) : ℝ) ≤
        (logSufSum logs s₂ t : ℝ) * ((t - s₁ : Nat) : ℝ) := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hR h25.le
    linarith

theorem suffixScale_logQuantDiag_lt_iff {t : Nat} (logs : Nat → Nat)
    {s₁ s₂ : Nat} (hs₁ : s₁ < t) (hs₂ : s₂ < t) :
    suffixScale (logQuantDiag (t := t) logs) s₁ < suffixScale (logQuantDiag (t := t) logs) s₂ ↔
      logSufSum logs s₁ t * (t - s₂) < logSufSum logs s₂ t * (t - s₁) := by
  rw [lt_iff_not_ge, lt_iff_not_ge, suffixScale_logQuantDiag_le_iff logs hs₂ hs₁]

theorem prefixScale_logQuantDiag_le_iff {t : Nat} (logs : Nat → Nat)
    {j₁ j₂ : Nat} (h1 : 1 ≤ j₁) (h1t : j₁ ≤ t) (h2 : 1 ≤ j₂) (h2t : j₂ ≤ t) :
    prefixScale (logQuantDiag (t := t) logs) j₁ ≤ prefixScale (logQuantDiag (t := t) logs) j₂ ↔
      logPrefSum logs j₁ * j₂ ≤ logPrefSum logs j₂ * j₁ := by
  rw [prefixScale_logQuantDiag logs h1 h1t, prefixScale_logQuantDiag logs h2 h2t,
      Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  set P25 : ℝ := ((2 ^ 25 : Nat) : ℝ)
  have h25 : (0 : ℝ) < P25 := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hj1 : (0 : ℝ) < (j₁ : ℝ) * P25 := mul_pos (by exact_mod_cast (show 0 < j₁ by omega)) h25
  have hj2 : (0 : ℝ) < (j₂ : ℝ) * P25 := mul_pos (by exact_mod_cast (show 0 < j₂ by omega)) h25
  rw [div_le_div_iff₀ hj1 hj2]
  constructor <;> intro h
  · have hR : (logPrefSum logs j₁ : ℝ) * (j₂ : ℝ) ≤ (logPrefSum logs j₂ : ℝ) * (j₁ : ℝ) := by
      apply le_of_mul_le_mul_right _ h25
      linarith
    exact_mod_cast hR
  · have hR : (logPrefSum logs j₁ : ℝ) * (j₂ : ℝ) ≤ (logPrefSum logs j₂ : ℝ) * (j₁ : ℝ) := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hR h25.le
    linarith

theorem prefixScale_logQuantDiag_lt_iff {t : Nat} (logs : Nat → Nat)
    {j₁ j₂ : Nat} (h1 : 1 ≤ j₁) (h1t : j₁ ≤ t) (h2 : 1 ≤ j₂) (h2t : j₂ ≤ t) :
    prefixScale (logQuantDiag (t := t) logs) j₁ < prefixScale (logQuantDiag (t := t) logs) j₂ ↔
      logPrefSum logs j₁ * j₂ < logPrefSum logs j₂ * j₁ := by
  rw [lt_iff_not_ge, lt_iff_not_ge, prefixScale_logQuantDiag_le_iff logs h2 h2t h1 h1t]

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

-- =====================================================================
-- Section 2: `suffixSelectFromLogsCode` (25 instrs)
-- =====================================================================

/-- Relocatable max-covolume suffix selector on a precomputed `u64` log table (25 instrs).
Args: `x10 = logBuf`, `x11 = t` (`0 < t < 2^32`).
Returns `x10 = s₀` (largest maximizer), `x11 = t - s₀`. Preserves `IsCalleeSaved` and memory. -/
def suffixSelectFromLogsCode : List Instruction :=
  [ .base (.ADDI .x15 .x11 (BitVec.ofInt 12 (-1)))   -- 0:  s = t - 1
  , .base (.ADDI .x12 .x15 (0 : BitVec 12))          -- 1:  best_s = t - 1
  , .base (.SLLI .x5  .x15 (3 : BitVec 6))           -- 2:  8 * (t - 1)
  , .base (.ADD  .x5  .x10 .x5)                      -- 3:  logBuf + 8 * (t - 1)
  , .base (.LD   .x16 .x5  (0 : BitVec 12))          -- 4:  cur_sum = logBuf[t - 1]
  , .base (.ADDI .x13 .x16 (0 : BitVec 12))          -- 5:  best_sum = cur_sum
  , .base (.ADDI .x17 .x0  (1 : BitVec 12))          -- 6:  cur_len = 1
  , .base (.ADDI .x14 .x0  (1 : BitVec 12))          -- 7:  best_len = 1
  , .base (.BEQ  .x15 .x0  (relBranchOff 8 22))      -- 8:  if s == 0 goto 22
  , .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))   -- 9:  s--
  , .base (.SLLI .x5  .x15 (3 : BitVec 6))           -- 10: 8 * s
  , .base (.ADD  .x5  .x10 .x5)                      -- 11: logBuf + 8 * s
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 12: val = logBuf[s]
  , .base (.ADD  .x16 .x16 .x6)                      -- 13: cur_sum += val
  , .base (.ADDI .x17 .x17 (1 : BitVec 12))          -- 14: cur_len++
  , .base (.MUL  .x7  .x13 .x17)                     -- 15: lhs = best_sum * cur_len
  , .base (.MUL  .x28 .x16 .x14)                     -- 16: rhs = cur_sum * best_len
  , .base (.BGEU .x7  .x28 (relBranchOff 17 21))     -- 17: if lhs >= rhs goto 21
  , .base (.ADDI .x12 .x15 (0 : BitVec 12))          -- 18: best_s = s
  , .base (.ADDI .x13 .x16 (0 : BitVec 12))          -- 19: best_sum = cur_sum
  , .base (.ADDI .x14 .x17 (0 : BitVec 12))          -- 20: best_len = cur_len
  , .base (.JAL  .x0  (relJalOff 21 8))              -- 21: goto 8
  , .base (.ADDI .x10 .x12 (0 : BitVec 12))          -- 22: a0 = best_s
  , .base (.ADDI .x11 .x14 (0 : BitVec 12))          -- 23: a1 = best_len
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 24: ret
  ]

theorem suffixSelectFromLogsCode_encodable : suffixSelectFromLogsCode.all isEncodable = true := by decide

private theorem logSufSum_cons (logs : Nat → Nat) {s t : Nat} (hst : s < t) :
    logSufSum logs s t = logs s + logSufSum logs (s + 1) t := by
  unfold logSufSum
  rw [← Finset.add_sum_erase _ _ (Finset.left_mem_Ico.mpr hst)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega

private theorem logSufSum_last (logs : Nat → Nat) {t : Nat} (ht : 0 < t) :
    logSufSum logs (t - 1) t = logs (t - 1) := by
  unfold logSufSum
  rw [show Finset.Ico (t - 1) t = {t - 1} by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
  exact Finset.sum_singleton _ _

private theorem logSufSum_le_mul (logs : Nat → Nat) (s t B : Nat)
    (hB : ∀ i, i < t → logs i ≤ B) : logSufSum logs s t ≤ (t - s) * B := by
  unfold logSufSum
  calc ∑ i ∈ Finset.Ico s t, logs i
      ≤ ∑ _i ∈ Finset.Ico s t, B := Finset.sum_le_sum fun i hi => hB i (Finset.mem_Ico.mp hi).2
    _ = (t - s) * B := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]

private theorem suffixSelect_strict_update (logs : Nat → Nat) {rem best_s t : Nat}
    (_hbest_hi : best_s < t)
    (hmax : ∀ u, rem + 1 ≤ u → u < t → logSufSum logs u t * (t - best_s) ≤ logSufSum logs best_s t * (t - u))
    (hupd : logSufSum logs best_s t * (t - rem) < logSufSum logs rem t * (t - best_s)) :
    (∀ u, rem ≤ u → u < t → logSufSum logs u t * (t - rem) ≤ logSufSum logs rem t * (t - u)) ∧
    (∀ u, rem < u → u < t → logSufSum logs u t * (t - rem) < logSufSum logs rem t * (t - u)) := by
  have hstr : ∀ u, rem < u → u < t → logSufSum logs u t * (t - rem) < logSufSum logs rem t * (t - u) :=
    fun u hu hut => by
      have h1 := hmax u (by omega) hut
      have hmul : logSufSum logs u t * (t - rem) * (t - best_s) <
          logSufSum logs rem t * (t - u) * (t - best_s) := by
        calc logSufSum logs u t * (t - rem) * (t - best_s)
            = (logSufSum logs u t * (t - best_s)) * (t - rem) := by ring
          _ ≤ (logSufSum logs best_s t * (t - u)) * (t - rem) := Nat.mul_le_mul_right _ h1
          _ = (logSufSum logs best_s t * (t - rem)) * (t - u) := by ring
          _ < (logSufSum logs rem t * (t - best_s)) * (t - u) := Nat.mul_lt_mul_of_pos_right hupd (by omega)
          _ = logSufSum logs rem t * (t - u) * (t - best_s) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨fun u hu hut => (eq_or_lt_of_le hu).elim (fun h => h ▸ le_rfl) (fun h => (hstr u h hut).le), hstr⟩

private theorem suffixSelect_body_step {regions : MemoryRegions} {image : Image}
    {base logBuf t B rem best_s : Nat} {s : State}
    (hslice : SliceAt image base suffixSelectFromLogsCode)
    (hbuf : BufOk regions image logBuf t false)
    (ht : t < 2 ^ 32) (hrem : rem + 1 < t)
    (hB : ∀ i, i < t → (rdW s (logBuf + 8 * i)).toNat ≤ B)
    (hprod_lt : t * t * B < 2 ^ 64)
    (hbest_lo : rem + 1 ≤ best_s) (hbest_hi : best_s < t)
    (hmax : ∀ u, rem + 1 ≤ u → u < t →
      logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u t * (t - best_s) ≤
        logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s t * (t - u))
    (hstrict : ∀ u, best_s < u → u < t →
      logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u t * (t - best_s) <
        logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s t * (t - u))
    (hpc : s.pc = pcAt (base + 8))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 logBuf)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 best_s)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s t))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (t - best_s))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (rem + 1))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) (rem + 1) t))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (t - (rem + 1))) :
    ∃ (s' : State) (best_s' : Nat),
      GuardedRunsLe regions image s s' 14 16 ∧
      s'.pc = pcAt (base + 8) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 logBuf ∧
      rem ≤ best_s' ∧ best_s' < t ∧
      s'.getReg .x12 = BitVec.ofNat 64 best_s' ∧
      s'.getReg .x13 = BitVec.ofNat 64 (logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s' t) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (t - best_s') ∧
      s'.getReg .x15 = BitVec.ofNat 64 rem ∧
      s'.getReg .x16 = BitVec.ofNat 64 (logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) rem t) ∧
      s'.getReg .x17 = BitVec.ofNat 64 (t - rem) ∧
      (∀ u, rem ≤ u → u < t →
        logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u t * (t - best_s') ≤
          logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s' t * (t - u)) ∧
      (∀ u, best_s' < u → u < t →
        logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u t * (t - best_s') <
          logSufSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_s' t * (t - u)) := by
  set logs : Nat → Nat := fun i => (rdW s (logBuf + 8 * i)).toNat
  have hne0 : s.getReg .x15 ≠ s.getReg .x0 := by
    rw [hx15, getReg_x0]; intro h
    have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc) hpc hne0
  obtain ⟨t2, rt2, hpct2, hmt2, hx15_2, hrt2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct1) hpct1 (by decide)
  have hx15_val : t2.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hx15_2, hrt1 .x15, hx15, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct3) hpct3 (by decide)
  have haddr : t4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (logBuf + 8 * rem) := by
    rw [sext12_zero, BitVec.add_zero, hx5_4, hrt3 .x10 (by decide), hrt2 .x10 (by decide),
        hrt1 .x10, hx10, hx5_3, hx15_val, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct4)
      hpct4 hbuf (by omega) haddr (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx16_6, hrt6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx17_7, hrt7⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct6)
      hpct6 (by decide) ((hrt6 .x17 (by decide)).trans ((hrt5 .x17 (by decide)).trans
        ((hrt4 .x17 (by decide)).trans ((hrt3 .x17 (by decide)).trans
          ((hrt2 .x17 (by decide)).trans ((hrt1 .x17).trans hx17)))))) (by decide)
  have hx6_val : t5.getReg .x6 = BitVec.ofNat 64 (logs rem) := by
    rw [hx6_5]; unfold logs
    have hm4 : rdW t4 (logBuf + 8 * rem) = rdW s (logBuf + 8 * rem) := by
      unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1]
    rw [hm4]; exact BitVec.eq_of_toNat_eq (bv64_toNat_eq (rdW s _).isLt).symm
  have hx16_val : t6.getReg .x16 = BitVec.ofNat 64 (logSufSum logs rem t) := by
    rw [hx16_6, hrt5 .x16 (by decide), hrt4 .x16 (by decide), hrt3 .x16 (by decide),
        hrt2 .x16 (by decide), hrt1 .x16, hx16, hx6_val, bv64_add,
        Nat.add_comm (logSufSum logs (rem + 1) t), ← logSufSum_cons logs (by omega)]
  have hx17_val : t7.getReg .x17 = BitVec.ofNat 64 (t - rem) := by
    rw [hx17_7, show t - (rem + 1) + 1 = t - rem by omega]
  obtain ⟨t8, rt8, hpct8, hmt8, hx7_8, hrt8⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx28_9, hrt9⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct8) hpct8 (by decide)
  have hcur_le : logSufSum logs rem t ≤ t * B :=
    (logSufSum_le_mul logs rem t B hB).trans (Nat.mul_le_mul_right B (by omega))
  have hbest_le : logSufSum logs best_s t ≤ t * B :=
    (logSufSum_le_mul logs best_s t B hB).trans (Nat.mul_le_mul_right B (by omega))
  have hlhs_lt : logSufSum logs best_s t * (t - rem) < 2 ^ 64 :=
    ((Nat.mul_le_mul hbest_le (show t - rem ≤ t by omega)).trans_eq (by ring)).trans_lt hprod_lt
  have hrhs_lt : logSufSum logs rem t * (t - best_s) < 2 ^ 64 :=
    ((Nat.mul_le_mul hcur_le (show t - best_s ≤ t by omega)).trans_eq (by ring)).trans_lt hprod_lt
  have hkeep9 : ∀ r, (r = .x10 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ IsCalleeSaved r) → t9.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x15 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
      rcases hr with rfl | rfl | rfl | rfl | hcs
      · decide
      · decide
      · decide
      · decide
      · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt9 r hne.2.2.2.2.2.2).trans ((hrt8 r hne.2.2.2.2.2.1).trans
      ((hrt7 r hne.2.2.2.2.1).trans ((hrt6 r hne.2.2.2.1).trans ((hrt5 r hne.2.2.1).trans
        ((hrt4 r hne.2.1).trans ((hrt3 r hne.2.1).trans ((hrt2 r hne.1).trans (hrt1 r))))))))
  have hx15_t9 : t9.getReg .x15 = BitVec.ofNat 64 rem :=
    (hrt9 .x15 (by decide)).trans ((hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans
      ((hrt6 .x15 (by decide)).trans ((hrt5 .x15 (by decide)).trans ((hrt4 .x15 (by decide)).trans
        ((hrt3 .x15 (by decide)).trans hx15_val))))))
  have hx16_t8 : t8.getReg .x16 = BitVec.ofNat 64 (logSufSum logs rem t) :=
    (hrt8 .x16 (by decide)).trans ((hrt7 .x16 (by decide)).trans hx16_val)
  have hx16_t9 : t9.getReg .x16 = BitVec.ofNat 64 (logSufSum logs rem t) := (hrt9 .x16 (by decide)).trans hx16_t8
  have hx17_t9 : t9.getReg .x17 = BitVec.ofNat 64 (t - rem) :=
    (hrt9 .x17 (by decide)).trans ((hrt8 .x17 (by decide)).trans hx17_val)
  have hx7_t9 : t9.getReg .x7 = BitVec.ofNat 64 (logSufSum logs best_s t * (t - rem)) := by
    rw [hrt9 .x7 (by decide), hx7_8,
        show t7.getReg .x13 = BitVec.ofNat 64 (logSufSum logs best_s t) from
          (hrt7 .x13 (by decide)).trans ((hrt6 .x13 (by decide)).trans ((hrt5 .x13 (by decide)).trans
            ((hrt4 .x13 (by decide)).trans ((hrt3 .x13 (by decide)).trans
              ((hrt2 .x13 (by decide)).trans ((hrt1 .x13).trans hx13)))))),
        hx17_val, BitVec.ofNat_mul]
  have hx28_t9 : t9.getReg .x28 = BitVec.ofNat 64 (logSufSum logs rem t * (t - best_s)) := by
    rw [hx28_9, hx16_t8,
        show t8.getReg .x14 = BitVec.ofNat 64 (t - best_s) from
          (hrt8 .x14 (by decide)).trans ((hrt7 .x14 (by decide)).trans ((hrt6 .x14 (by decide)).trans
            ((hrt5 .x14 (by decide)).trans ((hrt4 .x14 (by decide)).trans ((hrt3 .x14 (by decide)).trans
              ((hrt2 .x14 (by decide)).trans ((hrt1 .x14).trans hx14))))))),
        BitVec.ofNat_mul]
  have hm_t9 : t9.mem = s.mem :=
    hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))
  have r1_9 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9)
  by_cases hupd : logSufSum logs best_s t * (t - rem) < logSufSum logs rem t * (t - best_s)
  · have hlt_bv : (t9.getReg .x7).toNat < (t9.getReg .x28).toNat := by
      rw [hx7_t9, hx28_t9, bv64_toNat_eq hlhs_lt, bv64_toNat_eq hrhs_lt]; exact hupd
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct9) hpct9 hlt_bv
    obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct10) hpct10 (by decide)
    obtain ⟨t12, rt12, hpct12, hmt12, hx13_12, hrt12⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct11) hpct11 (by decide)
    obtain ⟨t13, rt13, hpct13, hmt13, hx14_13, hrt13⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct12) hpct12 (by decide)
    obtain ⟨t14, rt14, hpct14, hmt14, hrt14⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct13) hpct13
        (pcAt_jl base (by omega) (by decide) (by decide))
    obtain ⟨hmax', hstrict'⟩ := suffixSelect_strict_update logs hbest_hi hmax hupd
    refine ⟨t14, rem,
      (GuardedRunsLe.of_exact (((((r1_9.thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14)).mono (by omega) (by omega),
      hpct14, hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans hm_t9)))),
      fun r hr => by
        have hne : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt14 r).trans ((hrt13 r hne.2.2).trans ((hrt12 r hne.2.1).trans
          ((hrt11 r hne.1).trans ((hrt10 r).trans (hkeep9 r (Or.inr (Or.inr (Or.inr (Or.inr hr))))))))),
      (hrt14 .x10).trans ((hrt13 .x10 (by decide)).trans ((hrt12 .x10 (by decide)).trans
        ((hrt11 .x10 (by decide)).trans ((hrt10 .x10).trans ((hkeep9 .x10 (Or.inl rfl)).trans hx10))))),
      le_rfl, by omega,
      (hrt14 .x12).trans ((hrt13 .x12 (by decide)).trans ((hrt12 .x12 (by decide)).trans
        (hx12_11.trans ((hrt10 .x15).trans hx15_t9)))),
      (hrt14 .x13).trans ((hrt13 .x13 (by decide)).trans
        (hx13_12.trans ((hrt11 .x16 (by decide)).trans ((hrt10 .x16).trans hx16_t9)))),
      (hrt14 .x14).trans (hx14_13.trans ((hrt12 .x17 (by decide)).trans
        ((hrt11 .x17 (by decide)).trans ((hrt10 .x17).trans hx17_t9)))),
      (hrt14 .x15).trans ((hrt13 .x15 (by decide)).trans ((hrt12 .x15 (by decide)).trans
        ((hrt11 .x15 (by decide)).trans ((hrt10 .x15).trans hx15_t9)))),
      (hrt14 .x16).trans ((hrt13 .x16 (by decide)).trans ((hrt12 .x16 (by decide)).trans
        ((hrt11 .x16 (by decide)).trans ((hrt10 .x16).trans hx16_t9)))),
      (hrt14 .x17).trans ((hrt13 .x17 (by decide)).trans ((hrt12 .x17 (by decide)).trans
        ((hrt11 .x17 (by decide)).trans ((hrt10 .x17).trans hx17_t9)))),
      hmax', hstrict'⟩
  · have hge_bv : (t9.getReg .x28).toNat ≤ (t9.getReg .x7).toNat := by
      rw [hx7_t9, hx28_t9, bv64_toNat_eq hlhs_lt, bv64_toNat_eq hrhs_lt]; omega
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct9) hpct9 hge_bv
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct10) hpct10
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t11, best_s,
      (GuardedRunsLe.of_exact ((r1_9.thenDo rt10).thenDo rt11)).mono (by omega) (by omega),
      hpct11, hmt11.trans (hmt10.trans hm_t9),
      fun r hr => (hrt11 r).trans ((hrt10 r).trans (hkeep9 r (Or.inr (Or.inr (Or.inr (Or.inr hr)))))),
      (hrt11 .x10).trans ((hrt10 .x10).trans ((hkeep9 .x10 (Or.inl rfl)).trans hx10)),
      by omega, hbest_hi,
      (hrt11 .x12).trans ((hrt10 .x12).trans ((hkeep9 .x12 (Or.inr (Or.inl rfl))).trans hx12)),
      (hrt11 .x13).trans ((hrt10 .x13).trans ((hkeep9 .x13 (Or.inr (Or.inr (Or.inl rfl)))).trans hx13)),
      (hrt11 .x14).trans ((hrt10 .x14).trans ((hkeep9 .x14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx14)),
      (hrt11 .x15).trans ((hrt10 .x15).trans hx15_t9),
      (hrt11 .x16).trans ((hrt10 .x16).trans hx16_t9),
      (hrt11 .x17).trans ((hrt10 .x17).trans hx17_t9),
      fun u hu hut => (eq_or_lt_of_le hu).elim (fun h => by subst h; omega) (fun h => hmax u (by omega) hut),
      hstrict⟩

/-- Master relocatable theorem for `suffixSelectFromLogsCode` (25 instrs). -/
theorem suffixSelectFromLogs_spec {regions : MemoryRegions} {image : Image}
    {base logBuf t B ret : Nat} {s : State}
    (hslice : SliceAt image base suffixSelectFromLogsCode)
    (hbuf : BufOk regions image logBuf t false)
    (htpos : 0 < t) (ht : t < 2 ^ 32)
    (hB : ∀ i, i < t → (rdW s (logBuf + 8 * i)).toNat ≤ B)
    (hprod_lt : t * t * B < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 logBuf)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 t) :
    let logs : Nat → Nat := fun i => (rdW s (logBuf + 8 * i)).toNat
    ∃ (s' : State) (s₀ : Nat),
      GuardedRunsLe regions image s s' (12 + 14 * (t - 1)) (12 + 16 * (t - 1)) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x11 = BitVec.ofNat 64 (t - s₀) ∧
      (∀ u ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) u ≤
        suffixScale (logQuantDiag (t := t) logs) s₀) ∧
      (∀ u, s₀ < u → u < t → suffixScale (logQuantDiag (t := t) logs) u <
        suffixScale (logQuantDiag (t := t) logs) s₀) := by
  intro logs
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx15_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx15_v : s1.getReg .x15 = BitVec.ofNat 64 (t - 1) := by
    rw [hx15_1, hx11, bv64_sub_one htpos (by omega)]
  obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  have haddr : s4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (logBuf + 8 * (t - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_4, hr3 .x10 (by decide), hr2 .x10 (by decide),
        hr1 .x10 (by decide), hx10, hx5_3, hr2 .x15 (by decide), hx15_v, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4)
      hpc4 hbuf (by omega) haddr (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx13_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx17_7, hr7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  rw [sext12_one] at hx17_7 hx14_8
  have hm8_eq : s8.mem = s.mem :=
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hcs8 : ∀ r, IsCalleeSaved r → s8.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x15 ∧ r ≠ .x12 ∧ r ≠ .x5 ∧ r ≠ .x16 ∧ r ≠ .x13 ∧ r ≠ .x17 ∧ r ≠ .x14 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr8 r hne.2.2.2.2.2.2).trans ((hr7 r hne.2.2.2.2.2.1).trans
      ((hr6 r hne.2.2.2.2.1).trans ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.2.1).trans
        ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))))))
  have hlast_bv : rdW s4 (logBuf + 8 * (t - 1)) = BitVec.ofNat 64 (logSufSum logs (t - 1) t) := by
    rw [logSufSum_last logs htpos]; unfold logs
    have hm4_eq : rdW s4 (logBuf + 8 * (t - 1)) = rdW s (logBuf + 8 * (t - 1)) := by
      unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    rw [hm4_eq]; exact BitVec.eq_of_toNat_eq (bv64_toNat_eq (rdW s _).isLt).symm
  let Inv : Nat → State → Prop := fun rem st =>
    rem < t ∧
    ∃ best_s, rem ≤ best_s ∧ best_s < t ∧
      st.pc = pcAt (base + 8) ∧ st.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
      st.getReg .x10 = BitVec.ofNat 64 logBuf ∧
      st.getReg .x12 = BitVec.ofNat 64 best_s ∧
      st.getReg .x13 = BitVec.ofNat 64 (logSufSum logs best_s t) ∧
      st.getReg .x14 = BitVec.ofNat 64 (t - best_s) ∧
      st.getReg .x15 = BitVec.ofNat 64 rem ∧
      st.getReg .x16 = BitVec.ofNat 64 (logSufSum logs rem t) ∧
      st.getReg .x17 = BitVec.ofNat 64 (t - rem) ∧
      (∀ u, rem ≤ u → u < t → logSufSum logs u t * (t - best_s) ≤ logSufSum logs best_s t * (t - u)) ∧
      (∀ u, best_s < u → u < t → logSufSum logs u t * (t - best_s) < logSufSum logs best_s t * (t - u))
  have h0 : Inv (t - 1) s8 := ⟨by omega, t - 1, le_rfl, by omega, hpc8, hm8_eq, hcs8,
    (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans
      ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))))),
    (hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans
      ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans
        (hx12_2.trans hx15_v)))))),
    (hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans (hx13_6.trans (hx16_5.trans hlast_bv))),
    by rw [hx14_8, show t - (t - 1) = 1 by omega],
    (hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans
      ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans
        ((hr2 .x15 (by decide)).trans hx15_v)))))),
    (hr8 .x16 (by decide)).trans ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans (hx16_5.trans hlast_bv))),
    by rw [hr8 .x17 (by decide), hx17_7, show t - (t - 1) = 1 by omega],
    fun u hu hut => by
      have hu_eq : u = t - 1 := by omega
      rw [hu_eq],
    fun u hu hut => by omega⟩
  have hstep : ∀ k st, Inv (k + 1) st →
      ∃ st', GuardedRunsLe regions image st st' 14 16 ∧ True ∧ Inv k st' := by
    intro k st ⟨hk, best_s, hlo, hhi, hpc_k, hm_k, hcs_k, hx10_k, hx12_k, hx13_k, hx14_k, hx15_k, hx16_k, hx17_k, hmax_k, hstr_k⟩
    have hlogs_eq : (fun i => (rdW st (logBuf + 8 * i)).toNat) = logs := by
      funext i; unfold logs rdW MachineState.getMem; rw [hm_k]
    have hB_st : ∀ i, i < t → (rdW st (logBuf + 8 * i)).toNat ≤ B := fun i hi => by
      rw [congrFun hlogs_eq i]; exact hB i hi
    obtain ⟨st', best_s', rt', hpct', hmt', hcs', hx10', hlo', hhi', hx12', hx13', hx14', hx15', hx16', hx17', hmax', hstr'⟩ :=
      suffixSelect_body_step hslice hbuf ht hk hB_st hprod_lt hlo hhi
        (by rw [hlogs_eq]; exact hmax_k) (by rw [hlogs_eq]; exact hstr_k)
        hpc_k hx10_k hx12_k (by rw [hlogs_eq]; exact hx13_k) hx14_k hx15_k
        (by rw [hlogs_eq]; exact hx16_k) hx17_k
    rw [hlogs_eq] at hx13' hx16' hmax' hstr'
    exact ⟨st', rt', trivial, by omega, best_s', hlo', hhi', hpct', hmt'.trans hm_k,
      fun r hr => (hcs' r hr).trans (hcs_k r hr), hx10', hx12', hx13', hx14', hx15', hx16', hx17', hmax', hstr'⟩
  obtain ⟨sf, rloop, _, _, s₀, _, hs0_lt, hpcf, hmf, hcsf, _, hx12f, _, hx14f, hx15f, _, _, hmaxf, hstrf⟩ :=
    GuardedRunsLe.loop_down (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      hstep (t - 1) s8 h0
  have heq0 : sf.getReg .x15 = sf.getReg .x0 := by rw [hx15f, getReg_x0]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcf) hpcf heq0
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpce1) hpce1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpce2) hpce2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hre4⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpce3) hpce3
      ((hre3 .x1 (by decide)).trans ((hre2 .x1 (by decide)).trans ((hre1 .x1).trans ((hcsf .x1 (by decide)).trans hra)))) hret
  have rinit := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have hrun := ((GuardedRunsLe.of_exact rinit).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (((re1.thenDo re2).thenDo re3).thenDo re4))
  refine ⟨e4, s₀, hrun.mono (by omega) (by omega), hpce4,
    hme4.trans (hme3.trans (hme2.trans (hme1.trans hmf))),
    fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hre4 r).trans ((hre3 r hne.2).trans ((hre2 r hne.1).trans ((hre1 r).trans (hcsf r hr)))),
    hs0_lt,
    (hre4 .x10).trans ((hre3 .x10 (by decide)).trans (hx10_e2.trans ((hre1 .x12).trans hx12f))),
    (hre4 .x11).trans (hx11_e3.trans ((hre2 .x14 (by decide)).trans ((hre1 .x14).trans hx14f))),
    fun u hu => (suffixScale_logQuantDiag_le_iff logs (Finset.mem_range.mp hu) hs0_lt).mpr
      (hmaxf u (Nat.zero_le u) (Finset.mem_range.mp hu)),
    fun u hgt hut => (suffixScale_logQuantDiag_lt_iff logs hut hs0_lt).mpr (hstrf u hgt hut)⟩

-- =====================================================================
-- Section 3: `prefixSelectFromLogsCode` (18 instrs, for Mode C)
-- =====================================================================

/-- Relocatable min-covolume prefix selector on a precomputed `u64` log table (18 instrs).
Args: `x10 = logBuf`, `x11 = t` (`0 < t < 2^32`).
Returns `x10 = k_pref` (smallest minimizer in `[1, t]`). Preserves `IsCalleeSaved` and memory. -/
def prefixSelectFromLogsCode : List Instruction :=
  [ .base (.LD   .x16 .x10 (0 : BitVec 12))          -- 0:  cur_sum = logBuf[0]
  , .base (.ADDI .x13 .x16 (0 : BitVec 12))          -- 1:  best_sum = logBuf[0]
  , .base (.ADDI .x12 .x0  (1 : BitVec 12))          -- 2:  best_k = 1
  , .base (.ADDI .x15 .x0  (1 : BitVec 12))          -- 3:  j = 1
  , .base (.BGEU .x15 .x11 (relBranchOff 4 16))      -- 4:  if j >= t goto 16
  , .base (.SLLI .x5  .x15 (3 : BitVec 6))           -- 5:  8 * j
  , .base (.ADD  .x5  .x10 .x5)                      -- 6:  logBuf + 8 * j
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 7:  val = logBuf[j]
  , .base (.ADD  .x16 .x16 .x6)                      -- 8:  cur_sum += val
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))          -- 9:  j++
  , .base (.MUL  .x7  .x16 .x12)                     -- 10: lhs = cur_sum * best_k
  , .base (.MUL  .x28 .x13 .x15)                     -- 11: rhs = best_sum * j
  , .base (.BGEU .x7  .x28 (relBranchOff 12 15))     -- 12: if lhs >= rhs goto 15
  , .base (.ADDI .x12 .x15 (0 : BitVec 12))          -- 13: best_k = j
  , .base (.ADDI .x13 .x16 (0 : BitVec 12))          -- 14: best_sum = cur_sum
  , .base (.JAL  .x0  (relJalOff 15 4))              -- 15: goto 4
  , .base (.ADDI .x10 .x12 (0 : BitVec 12))          -- 16: a0 = best_k
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 17: ret
  ]

theorem prefixSelectFromLogsCode_encodable : prefixSelectFromLogsCode.all isEncodable = true := by decide

private theorem logPrefSum_succ (logs : Nat → Nat) (j : Nat) :
    logPrefSum logs (j + 1) = logPrefSum logs j + logs j :=
  Finset.sum_range_succ logs j

private theorem logPrefSum_one (logs : Nat → Nat) :
    logPrefSum logs 1 = logs 0 := by
  unfold logPrefSum; exact Finset.sum_range_one logs

private theorem logPrefSum_le_mul (logs : Nat → Nat) (j t B : Nat) (hj : j ≤ t)
    (hB : ∀ i, i < t → logs i ≤ B) : logPrefSum logs j ≤ j * B := by
  unfold logPrefSum
  calc ∑ i ∈ Finset.range j, logs i
      ≤ ∑ _i ∈ Finset.range j, B := Finset.sum_le_sum fun i hi => hB i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
    _ = j * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem prefixSelect_strict_update (logs : Nat → Nat) {j best_k : Nat}
    (hmin : ∀ u, 1 ≤ u → u ≤ j → logPrefSum logs best_k * u ≤ logPrefSum logs u * best_k)
    (hupd : logPrefSum logs (j + 1) * best_k < logPrefSum logs best_k * (j + 1)) :
    (∀ u, 1 ≤ u → u ≤ j + 1 → logPrefSum logs (j + 1) * u ≤ logPrefSum logs u * (j + 1)) ∧
    (∀ u, 1 ≤ u → u < j + 1 → logPrefSum logs (j + 1) * u < logPrefSum logs u * (j + 1)) := by
  have hstr : ∀ u, 1 ≤ u → u < j + 1 → logPrefSum logs (j + 1) * u < logPrefSum logs u * (j + 1) :=
    fun u hu1 huj => by
      have h1 := hmin u hu1 (by omega)
      have hmul : logPrefSum logs (j + 1) * u * best_k < logPrefSum logs u * (j + 1) * best_k := by
        calc logPrefSum logs (j + 1) * u * best_k
            = (logPrefSum logs (j + 1) * best_k) * u := by ring
          _ < (logPrefSum logs best_k * (j + 1)) * u := Nat.mul_lt_mul_of_pos_right hupd (by omega)
          _ = (logPrefSum logs best_k * u) * (j + 1) := by ring
          _ ≤ (logPrefSum logs u * best_k) * (j + 1) := Nat.mul_le_mul_right _ h1
          _ = logPrefSum logs u * (j + 1) * best_k := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨fun u hu1 huj => (eq_or_lt_of_le huj).elim (fun h => h ▸ le_rfl) (fun h => (hstr u hu1 h).le), hstr⟩

private theorem prefixSelect_body_step {regions : MemoryRegions} {image : Image}
    {base logBuf t B j best_k : Nat} {s : State}
    (hslice : SliceAt image base prefixSelectFromLogsCode)
    (hbuf : BufOk regions image logBuf t false)
    (ht : t < 2 ^ 32) (_hj1 : 1 ≤ j) (hjt : j < t)
    (hB : ∀ i, i < t → (rdW s (logBuf + 8 * i)).toNat ≤ B)
    (hprod_lt : t * t * B < 2 ^ 64)
    (hbest_lo : 1 ≤ best_k) (hbest_hi : best_k ≤ j)
    (hmin : ∀ u, 1 ≤ u → u ≤ j →
      logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k * u ≤
        logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u * best_k)
    (hstrict : ∀ u, 1 ≤ u → u < best_k →
      logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k * u <
        logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u * best_k)
    (hpc : s.pc = pcAt (base + 4))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 logBuf)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 t)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 best_k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 j)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) j)) :
    ∃ (s' : State) (best_k' : Nat),
      GuardedRunsLe regions image s s' 12 14 ∧
      s'.pc = pcAt (base + 4) ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 logBuf ∧
      s'.getReg .x11 = BitVec.ofNat 64 t ∧
      1 ≤ best_k' ∧ best_k' ≤ j + 1 ∧
      s'.getReg .x12 = BitVec.ofNat 64 best_k' ∧
      s'.getReg .x13 = BitVec.ofNat 64 (logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k') ∧
      s'.getReg .x15 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) (j + 1)) ∧
      (∀ u, 1 ≤ u → u ≤ j + 1 →
        logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k' * u ≤
          logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u * best_k') ∧
      (∀ u, 1 ≤ u → u < best_k' →
        logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) best_k' * u <
          logPrefSum (fun i => (rdW s (logBuf + 8 * i)).toNat) u * best_k') := by
  set logs : Nat → Nat := fun i => (rdW s (logBuf + 8 * i)).toNat
  have hlt_jt : (s.getReg .x15).toNat < (s.getReg .x11).toNat := by
    rw [hx15, hx11, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hjt
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc) hpc hlt_jt
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct2) hpct2 (by decide)
  have haddr : t3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (logBuf + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hrt2 .x10 (by decide), hrt1 .x10, hx10,
        hx5_2, hrt1 .x15, hx15, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx6_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct3)
      hpct3 hbuf hjt haddr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx16_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx15_6, hrt6⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct5)
      hpct5 (by decide) ((hrt5 .x15 (by decide)).trans ((hrt4 .x15 (by decide)).trans
        ((hrt3 .x15 (by decide)).trans ((hrt2 .x15 (by decide)).trans ((hrt1 .x15).trans hx15))))) (by decide)
  have hx6_val : t4.getReg .x6 = BitVec.ofNat 64 (logs j) := by
    rw [hx6_4]; unfold logs
    have hm3 : rdW t3 (logBuf + 8 * j) = rdW s (logBuf + 8 * j) := by
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
    rw [hm3]; exact BitVec.eq_of_toNat_eq (bv64_toNat_eq (rdW s _).isLt).symm
  have hx16_val : t5.getReg .x16 = BitVec.ofNat 64 (logPrefSum logs (j + 1)) := by
    rw [hx16_5, hrt4 .x16 (by decide), hrt3 .x16 (by decide), hrt2 .x16 (by decide),
        hrt1 .x16, hx16, hx6_val, bv64_add, ← logPrefSum_succ logs j]
  obtain ⟨t7, rt7, hpct7, hmt7, hx7_7, hrt7⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx28_8, hrt8⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct7) hpct7 (by decide)
  have hcur_le : logPrefSum logs (j + 1) ≤ t * B :=
    (logPrefSum_le_mul logs (j + 1) t B (by omega) hB).trans (Nat.mul_le_mul_right B (by omega))
  have hbest_le : logPrefSum logs best_k ≤ t * B :=
    (logPrefSum_le_mul logs best_k t B (by omega) hB).trans (Nat.mul_le_mul_right B (by omega))
  have hlhs_lt : logPrefSum logs (j + 1) * best_k < 2 ^ 64 :=
    ((Nat.mul_le_mul hcur_le (show best_k ≤ t by omega)).trans_eq (by ring)).trans_lt hprod_lt
  have hrhs_lt : logPrefSum logs best_k * (j + 1) < 2 ^ 64 :=
    ((Nat.mul_le_mul hbest_le (show j + 1 ≤ t by omega)).trans_eq (by ring)).trans_lt hprod_lt
  have hkeep8 : ∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ IsCalleeSaved r) → t8.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x16 ∧ r ≠ .x15 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
      rcases hr with rfl | rfl | rfl | rfl | hcs
      · decide
      · decide
      · decide
      · decide
      · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt8 r hne.2.2.2.2.2).trans ((hrt7 r hne.2.2.2.2.1).trans
      ((hrt6 r hne.2.2.2.1).trans ((hrt5 r hne.2.2.1).trans ((hrt4 r hne.2.1).trans
        ((hrt3 r hne.1).trans ((hrt2 r hne.1).trans (hrt1 r)))))))
  have hx16_t6 : t6.getReg .x16 = BitVec.ofNat 64 (logPrefSum logs (j + 1)) :=
    (hrt6 .x16 (by decide)).trans hx16_val
  have hx15_t8 : t8.getReg .x15 = BitVec.ofNat 64 (j + 1) :=
    (hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans hx15_6)
  have hx16_t8 : t8.getReg .x16 = BitVec.ofNat 64 (logPrefSum logs (j + 1)) :=
    (hrt8 .x16 (by decide)).trans ((hrt7 .x16 (by decide)).trans hx16_t6)
  have hx7_t8 : t8.getReg .x7 = BitVec.ofNat 64 (logPrefSum logs (j + 1) * best_k) := by
    rw [hrt8 .x7 (by decide), hx7_7, hx16_t6,
        show t6.getReg .x12 = BitVec.ofNat 64 best_k from
          (hrt6 .x12 (by decide)).trans ((hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans
            ((hrt3 .x12 (by decide)).trans ((hrt2 .x12 (by decide)).trans ((hrt1 .x12).trans hx12))))),
        BitVec.ofNat_mul]
  have hx28_t8 : t8.getReg .x28 = BitVec.ofNat 64 (logPrefSum logs best_k * (j + 1)) := by
    rw [hx28_8,
        show t7.getReg .x13 = BitVec.ofNat 64 (logPrefSum logs best_k) from
          (hrt7 .x13 (by decide)).trans ((hrt6 .x13 (by decide)).trans ((hrt5 .x13 (by decide)).trans
            ((hrt4 .x13 (by decide)).trans ((hrt3 .x13 (by decide)).trans ((hrt2 .x13 (by decide)).trans
              ((hrt1 .x13).trans hx13)))))),
        hrt7 .x15 (by decide), hx15_6, BitVec.ofNat_mul]
  have hm_t8 : t8.mem = s.mem :=
    hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))
  have r1_8 := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)
  by_cases hupd : logPrefSum logs (j + 1) * best_k < logPrefSum logs best_k * (j + 1)
  · have hlt_bv : (t8.getReg .x7).toNat < (t8.getReg .x28).toNat := by
      rw [hx7_t8, hx28_t8, bv64_toNat_eq hlhs_lt, bv64_toNat_eq hrhs_lt]; exact hupd
    obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct8) hpct8 hlt_bv
    obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct9) hpct9 (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hx13_11, hrt11⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct10) hpct10 (by decide)
    obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct11) hpct11
        (pcAt_jl base (by omega) (by decide) (by decide))
    obtain ⟨hmin', hstrict'⟩ := prefixSelect_strict_update logs hmin hupd
    refine ⟨t12, j + 1,
      (GuardedRunsLe.of_exact ((((r1_8.thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12)).mono (by omega) (by omega),
      hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans hm_t8))),
      fun r hr => by
        have hne : r ≠ .x12 ∧ r ≠ .x13 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt12 r).trans ((hrt11 r hne.2).trans ((hrt10 r hne.1).trans
          ((hrt9 r).trans (hkeep8 r (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))),
      (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans
        ((hrt9 .x10).trans ((hkeep8 .x10 (Or.inl rfl)).trans hx10)))),
      (hrt12 .x11).trans ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans
        ((hrt9 .x11).trans ((hkeep8 .x11 (Or.inr (Or.inl rfl))).trans hx11)))),
      by omega, le_rfl,
      (hrt12 .x12).trans ((hrt11 .x12 (by decide)).trans (hx12_10.trans ((hrt9 .x15).trans hx15_t8))),
      (hrt12 .x13).trans (hx13_11.trans ((hrt10 .x16 (by decide)).trans ((hrt9 .x16).trans hx16_t8))),
      (hrt12 .x15).trans ((hrt11 .x15 (by decide)).trans ((hrt10 .x15 (by decide)).trans ((hrt9 .x15).trans hx15_t8))),
      (hrt12 .x16).trans ((hrt11 .x16 (by decide)).trans ((hrt10 .x16 (by decide)).trans ((hrt9 .x16).trans hx16_t8))),
      hmin', hstrict'⟩
  · have hge_bv : (t8.getReg .x28).toNat ≤ (t8.getReg .x7).toNat := by
      rw [hx7_t8, hx28_t8, bv64_toNat_eq hlhs_lt, bv64_toNat_eq hrhs_lt]; omega
    obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct8) hpct8 hge_bv
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct9) hpct9
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t10, best_k,
      (GuardedRunsLe.of_exact ((r1_8.thenDo rt9).thenDo rt10)).mono (by omega) (by omega),
      hpct10, hmt10.trans (hmt9.trans hm_t8),
      fun r hr => (hrt10 r).trans ((hrt9 r).trans (hkeep8 r (Or.inr (Or.inr (Or.inr (Or.inr hr)))))),
      (hrt10 .x10).trans ((hrt9 .x10).trans ((hkeep8 .x10 (Or.inl rfl)).trans hx10)),
      (hrt10 .x11).trans ((hrt9 .x11).trans ((hkeep8 .x11 (Or.inr (Or.inl rfl))).trans hx11)),
      hbest_lo, by omega,
      (hrt10 .x12).trans ((hrt9 .x12).trans ((hkeep8 .x12 (Or.inr (Or.inr (Or.inl rfl)))).trans hx12)),
      (hrt10 .x13).trans ((hrt9 .x13).trans ((hkeep8 .x13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx13)),
      (hrt10 .x15).trans ((hrt9 .x15).trans hx15_t8),
      (hrt10 .x16).trans ((hrt9 .x16).trans hx16_t8),
      fun u hu1 huj => (eq_or_lt_of_le huj).elim (fun h => by subst h; omega) (fun h => hmin u hu1 (by omega)),
      hstrict⟩

/-- Master relocatable theorem for `prefixSelectFromLogsCode` (18 instrs). -/
theorem prefixSelectFromLogs_spec {regions : MemoryRegions} {image : Image}
    {base logBuf t B ret : Nat} {s : State}
    (hslice : SliceAt image base prefixSelectFromLogsCode)
    (hbuf : BufOk regions image logBuf t false)
    (htpos : 0 < t) (ht : t < 2 ^ 32)
    (hB : ∀ i, i < t → (rdW s (logBuf + 8 * i)).toNat ≤ B)
    (hprod_lt : t * t * B < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 logBuf)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 t) :
    let logs : Nat → Nat := fun i => (rdW s (logBuf + 8 * i)).toNat
    ∃ (s' : State) (k_pref : Nat),
      GuardedRunsLe regions image s s' (7 + 12 * (t - 1)) (7 + 14 * (t - 1)) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      1 ≤ k_pref ∧ k_pref ≤ t ∧
      s'.getReg .x10 = BitVec.ofNat 64 k_pref ∧
      (∀ j ∈ Finset.Icc 1 t, prefixScale (logQuantDiag (t := t) logs) k_pref ≤
        prefixScale (logQuantDiag (t := t) logs) j) ∧
      (∀ j, 1 ≤ j → j < k_pref → prefixScale (logQuantDiag (t := t) logs) k_pref <
        prefixScale (logQuantDiag (t := t) logs) j) := by
  intro logs
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  have haddr0 : s.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (logBuf + 8 * 0) := by
    rw [sext12_zero, BitVec.add_zero, hx10, Nat.mul_zero, Nat.add_zero]
  obtain ⟨s1, r1, hpc1, hm1, hx16_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
      hpc0 hbuf htpos haddr0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  rw [sext12_one] at hx12_3 hx15_4
  have hm4_eq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hcs4 : ∀ r, IsCalleeSaved r → s4.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x16 ∧ r ≠ .x13 ∧ r ≠ .x12 ∧ r ≠ .x15 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr4 r hne.2.2.2).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))
  have hfirst_bv : rdW s (logBuf + 8 * 0) = BitVec.ofNat 64 (logPrefSum logs 1) := by
    rw [logPrefSum_one]; unfold logs
    exact BitVec.eq_of_toNat_eq (bv64_toNat_eq (rdW s _).isLt).symm
  let Inv : Nat → State → Prop := fun step st =>
    let j := step + 1
    j ≤ t ∧
    ∃ best_k, 1 ≤ best_k ∧ best_k ≤ j ∧
      st.pc = pcAt (base + 4) ∧ st.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
      st.getReg .x10 = BitVec.ofNat 64 logBuf ∧
      st.getReg .x11 = BitVec.ofNat 64 t ∧
      st.getReg .x12 = BitVec.ofNat 64 best_k ∧
      st.getReg .x13 = BitVec.ofNat 64 (logPrefSum logs best_k) ∧
      st.getReg .x15 = BitVec.ofNat 64 j ∧
      st.getReg .x16 = BitVec.ofNat 64 (logPrefSum logs j) ∧
      (∀ u, 1 ≤ u → u ≤ j → logPrefSum logs best_k * u ≤ logPrefSum logs u * best_k) ∧
      (∀ u, 1 ≤ u → u < best_k → logPrefSum logs best_k * u < logPrefSum logs u * best_k)
  have h0 : Inv 0 s4 := ⟨htpos, 1, le_rfl, le_rfl, hpc4, hm4_eq, hcs4,
    (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))),
    (hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))),
    (hr4 .x12 (by decide)).trans hx12_3,
    (hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans (hx13_2.trans (hx16_1.trans hfirst_bv))),
    hx15_4,
    (hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans (hx16_1.trans hfirst_bv))),
    fun u hu1 hu2 => by
      have hu_eq : u = 1 := by omega
      rw [hu_eq],
    fun u hu1 hu2 => by omega⟩
  have hstep : ∀ k st, k < t - 1 → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 12 14 ∧ True ∧ Inv (k + 1) st' := by
    intro k st hk ⟨_, best_k, hlo, hhi, hpc_k, hm_k, hcs_k, hx10_k, hx11_k, hx12_k, hx13_k, hx15_k, hx16_k, hmin_k, hstr_k⟩
    have hlogs_eq : (fun i => (rdW st (logBuf + 8 * i)).toNat) = logs := by
      funext i; unfold logs rdW MachineState.getMem; rw [hm_k]
    have hB_st : ∀ i, i < t → (rdW st (logBuf + 8 * i)).toNat ≤ B := fun i hi => by
      rw [congrFun hlogs_eq i]; exact hB i hi
    obtain ⟨st', best_k', rt', hpct', hmt', hcs', hx10', hx11', hlo', hhi', hx12', hx13', hx15', hx16', hmin', hstr'⟩ :=
      prefixSelect_body_step hslice hbuf ht (by omega) (by omega) hB_st hprod_lt hlo hhi
        (by rw [hlogs_eq]; exact hmin_k) (by rw [hlogs_eq]; exact hstr_k)
        hpc_k hx10_k hx11_k hx12_k (by rw [hlogs_eq]; exact hx13_k) hx15_k (by rw [hlogs_eq]; exact hx16_k)
    rw [hlogs_eq] at hx13' hx16' hmin' hstr'
    exact ⟨st', rt', trivial, by omega, best_k', hlo', hhi', hpct', hmt'.trans hm_k,
      fun r hr => (hcs' r hr).trans (hcs_k r hr), hx10', hx11', hx12', hx13', hx15', hx16', hmin', hstr'⟩
  obtain ⟨sf, rloop, _, _, k_pref, hkp1, hkpt, hpcf, hmf, hcsf, _, hx11f, hx12f, _, hx15f, _, hminf, hstrf⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (t - 1) hstep h0
  have hge_t : (sf.getReg .x11).toNat ≤ (sf.getReg .x15).toNat := by
    rw [hx15f, hx11f, show t - 1 + 1 = t by omega]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcf) hpcf hge_t
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpce1) hpce1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hre3⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpce2) hpce2
      ((hre2 .x1 (by decide)).trans ((hre1 .x1).trans ((hcsf .x1 (by decide)).trans hra))) hret
  have hrun := ((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  have hkpt' : k_pref ≤ t := by omega
  refine ⟨e3, k_pref, hrun.mono (by omega) (by omega), hpce3,
    hme3.trans (hme2.trans (hme1.trans hmf)),
    fun r hr => by
      have hne : r ≠ .x10 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hre3 r).trans ((hre2 r hne).trans ((hre1 r).trans (hcsf r hr))),
    hkp1, hkpt',
    (hre3 .x10).trans (hx10_e2.trans ((hre1 .x12).trans hx12f)),
    fun j hj => by
      obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
      exact (prefixScale_logQuantDiag_le_iff logs hkp1 hkpt' hj1 hjt).mpr (hminf j hj1 (by omega)),
    fun j hj1 hlt => (prefixScale_logQuantDiag_lt_iff logs hkp1 hkpt' hj1 (by omega)).mpr (hstrf j hj1 hlt)⟩

-- =====================================================================
-- Section 4: Math Bridges (Self-Dual Trichotomy & Spread Transfer)
-- =====================================================================

/-- Exact Mode C Self-Dual Trichotomy bridge: directly invokes `Compressor.Dual.self_dual_trichotomy`
on the log-quantized diagonal profile `logQuantDiag logs`, proving the RV64IM outputs
`(k_pref, s₀)` unconditionally satisfy `(k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀`! -/
theorem modeC_rv64_trichotomy {t k_pref s₀ : Nat} (ht : 0 < t)
    (logs : Nat → Nat) (hkp1 : 1 ≤ k_pref) (hkpt : k_pref ≤ t) (hs0 : s₀ < t)
    (hmin : ∀ j ∈ Finset.Icc 1 t, prefixScale (logQuantDiag (t := t) logs) k_pref ≤
      prefixScale (logQuantDiag (t := t) logs) j)
    (hmin_s : ∀ j, 1 ≤ j → j < k_pref → prefixScale (logQuantDiag (t := t) logs) k_pref <
      prefixScale (logQuantDiag (t := t) logs) j)
    (hmax : ∀ s ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) s ≤
      suffixScale (logQuantDiag (t := t) logs) s₀)
    (hmax_s : ∀ s, s₀ < s → s < t → suffixScale (logQuantDiag (t := t) logs) s <
      suffixScale (logQuantDiag (t := t) logs) s₀) :
    (k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀ :=
  self_dual_trichotomy ht (logQuantDiag logs) (logQuantDiag_pos logs)
    hkp1 hkpt hs0 hmin hmin_s hmax hmax_s

/-- Exact suffix-spread & dual-covolume transfer from `intLog2BinSqSpec`-quantized diagonals
to true diagonals `r_i = √(D_i / 2^P)`, directly invoking `Compressor.Dual.max_suffix_spread_of_isMax`! -/
theorem dualSelectSuffix_spread_transfer {t s₀ : Nat} (ht : 0 < t) (hs₀ : s₀ < t)
    (D : Fin t → Nat) (hD_pos : ∀ i, 0 < D i)
    (P : Nat) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : Nat) (hi : i + 1 < t),
      Real.sqrt ((D ⟨i, by omega⟩ : ℝ) / ((2 : ℝ) ^ P)) ≤
        q * Real.sqrt ((D ⟨i + 1, hi⟩ : ℝ) / ((2 : ℝ) ^ P)))
    (hmax : ∀ s ∈ Finset.range t,
      suffixScale (logQuantDiag (t := t) (fun i => if h : i < t then intLog2BinSqSpec (D ⟨i, h⟩) else 0)) s ≤
      suffixScale (logQuantDiag (t := t) (fun i => if h : i < t then intLog2BinSqSpec (D ⟨i, h⟩) else 0)) s₀) :
    let δ : ℝ := 1 / ((2 ^ 25 : Nat) : ℝ) + 1 / ((2 ^ 61 : Nat) : ℝ)
    let r : Fin t → ℝ := fun i => Real.sqrt ((D i : ℝ) / ((2 : ℝ) ^ P))
    let r_q : Fin t → ℝ := logQuantDiag (t := t) (fun i => if h : i < t then intLog2BinSqSpec (D ⟨i, h⟩) else 0)
    (∀ i : Fin t, r_q i ≤ (2 : ℝ) ^ ((P : ℝ) / 2) * r i ∧
      (2 : ℝ) ^ ((P : ℝ) / 2) * r i ≤ (2 : ℝ) ^ δ * r_q i) ∧
    dualSuffixScale r s₀ ≤ (2 : ℝ) ^ δ * dualSuffixScale r 0 ∧
    (∀ a b : Fin t, s₀ ≤ a.val → s₀ ≤ b.val →
      r a / r b ≤ (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ * q) ^ (t - s₀ - 1)) := by
  intro δ r r_q
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h25_pos : (0 : ℝ) < ((2 ^ 25 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have h61_pos : (0 : ℝ) < ((2 ^ 61 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hδpos : 0 ≤ δ := add_nonneg (div_nonneg zero_le_one h25_pos.le) (div_nonneg zero_le_one h61_pos.le)
  have h2δ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδpos
  have h2δ_pos : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos h2pos _
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ ((P : ℝ) / 2) := Real.rpow_pos_of_pos h2pos _
  have h2P_sq : ((2 : ℝ) ^ ((P : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ P := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((P : ℝ) / 2)) 2, ← Real.rpow_mul h2pos.le]
    have : ((P : ℝ) / 2) * (2 : Nat) = (P : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hscaled : ∀ i : Fin t, (2 : ℝ) ^ ((P : ℝ) / 2) * r i = Real.sqrt (D i : ℝ) := fun i => by
    dsimp only [r]
    have hD_nn : (0 : ℝ) ≤ (D i : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_div hD_nn, ← h2P_sq, Real.sqrt_sq h2P_pos.le, mul_div_cancel₀ _ h2P_pos.ne']
  have h25_eq : ((2 ^ 25 : Nat) : ℝ) = ((2 : ℝ) ^ 24) * 2 := by
    have h : 2 ^ 25 = 2 ^ 24 * 2 := by decide
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h61_eq : ((2 ^ 61 : Nat) : ℝ) = ((2 : ℝ) ^ 60) * 2 := by
    have h : 2 ^ 61 = 2 ^ 60 * 2 := by decide
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpair : ∀ i : Fin t, r_q i ≤ (2 : ℝ) ^ ((P : ℝ) / 2) * r i ∧
      (2 : ℝ) ^ ((P : ℝ) / 2) * r i ≤ (2 : ℝ) ^ δ * r_q i := fun i => by
    rw [hscaled i]
    obtain ⟨hlo, hhi⟩ := intLog2BinSqSpec_bounds (hD_pos i)
    set res := intLog2BinSqSpec (D i)
    have hrq_eq : r_q i = (2 : ℝ) ^ ((res : ℝ) / ((2 ^ 25 : Nat) : ℝ)) := by
      dsimp only [r_q, logQuantDiag]; simp only [i.isLt, ↓reduceDIte, Fin.eta]; rfl
    have hsq1 : (r_q i) ^ 2 = (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ 24)) := by
      rw [hrq_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pos.le]
      congr 1; rw [h25_eq, Nat.cast_ofNat, ← div_div, div_mul_cancel₀ _ h2ne]
    have hsq2 : ((2 : ℝ) ^ δ * r_q i) ^ 2 =
        (2 : ℝ) ^ ((res : ℝ) / ((2 : ℝ) ^ 24) + 1 / ((2 : ℝ) ^ 24) + 1 / ((2 : ℝ) ^ 60)) := by
      rw [mul_pow, hsq1, ← Real.rpow_natCast ((2 : ℝ) ^ δ) 2, ← Real.rpow_mul h2pos.le,
          ← Real.rpow_add h2pos]
      congr 1; dsimp only [δ]
      rw [h25_eq, h61_eq, Nat.cast_ofNat, add_mul,
          ← div_div (1 : ℝ) ((2 : ℝ) ^ 24) 2, div_mul_cancel₀ _ h2ne,
          ← div_div (1 : ℝ) ((2 : ℝ) ^ 60) 2, div_mul_cancel₀ _ h2ne]
      abel
    have hrq_pos : 0 ≤ r_q i := (logQuantDiag_pos _ i).le
    constructor
    · rw [← Real.sqrt_sq hrq_pos]; exact Real.sqrt_le_sqrt (hsq1.symm ▸ hlo)
    · rw [← Real.sqrt_sq (mul_nonneg h2δ_pos.le hrq_pos)]
      exact Real.sqrt_le_sqrt (hsq2.symm ▸ hhi)
  have hstep_rq : ∀ (i : Nat) (hi : i + 1 < t),
      r_q ⟨i, by omega⟩ ≤ ((2 : ℝ) ^ δ * q) * r_q ⟨i + 1, hi⟩ := fun i hi => by
    have h1 := (hpair ⟨i, by omega⟩).1
    have h2 := (hpair ⟨i + 1, hi⟩).2
    have h3 := mul_le_mul_of_nonneg_left (hstep i hi) h2P_pos.le
    calc r_q ⟨i, by omega⟩ ≤ (2 : ℝ) ^ ((P : ℝ) / 2) * r ⟨i, by omega⟩ := h1
      _ ≤ (2 : ℝ) ^ ((P : ℝ) / 2) * (q * r ⟨i + 1, hi⟩) := h3
      _ = q * ((2 : ℝ) ^ ((P : ℝ) / 2) * r ⟨i + 1, hi⟩) := mul_left_comm _ _ _
      _ ≤ q * ((2 : ℝ) ^ δ * r_q ⟨i + 1, hi⟩) := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hq)
      _ = ((2 : ℝ) ^ δ * q) * r_q ⟨i + 1, hi⟩ := by rw [← mul_assoc, mul_comm q]
  obtain ⟨hdual_rq, hspread_rq⟩ := max_suffix_spread_of_isMax ht r_q (logQuantDiag_pos _)
    (one_le_mul_of_one_le_of_one_le h2δ_ge1 hq) hstep_rq hs₀ hmax
  have hr_pos : ∀ i, 0 < r i := fun i =>
    Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hD_pos i) (pow_pos h2pos P))
  have hscale_cmp : ∀ s < t,
      suffixScale r_q s ≤ (2 : ℝ) ^ ((P : ℝ) / 2) * suffixScale r s ∧
      (2 : ℝ) ^ ((P : ℝ) / 2) * suffixScale r s ≤ (2 : ℝ) ^ δ * suffixScale r_q s := fun s hs => by
    have hks : t - s ≠ 0 := by omega
    have hconst_P : ((2 : ℝ) ^ ((P : ℝ) / 2)) ^ (t - s) =
        ∏ _j : Fin (t - s), (2 : ℝ) ^ ((P : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hconst_δ : ((2 : ℝ) ^ δ) ^ (t - s) =
        ∏ _j : Fin (t - s), (2 : ℝ) ^ δ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod1 : suffixProd r_q s ≤ ((2 : ℝ) ^ ((P : ℝ) / 2)) ^ (t - s) * suffixProd r s := by
      rw [suffixProd_eq_fin_prod r_q hs.le, suffixProd_eq_fin_prod r hs.le,
          hconst_P, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ => (logQuantDiag_pos _ _).le) fun j _ => (hpair _).1
    have hprod2 : ((2 : ℝ) ^ ((P : ℝ) / 2)) ^ (t - s) * suffixProd r s ≤
        ((2 : ℝ) ^ δ) ^ (t - s) * suffixProd r_q s := by
      rw [suffixProd_eq_fin_prod r_q hs.le, suffixProd_eq_fin_prod r hs.le,
          hconst_P, hconst_δ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg h2P_pos.le (hr_pos _).le) fun j _ => (hpair _).2
    have h1 := rootDet_mono (suffixProd_pos r_q (logQuantDiag_pos _) s).le hprod1 (n := t - s)
    rw [rootDet_mul _ _ _ (pow_nonneg h2P_pos.le _) (suffixProd_pos r hr_pos s).le,
        rootDet_pow h2P_pos.le hks] at h1
    have h2 := rootDet_mono (mul_nonneg (pow_nonneg h2P_pos.le _) (suffixProd_pos r hr_pos s).le) hprod2 (n := t - s)
    rw [rootDet_mul _ _ _ (pow_nonneg h2P_pos.le _) (suffixProd_pos r hr_pos s).le,
        rootDet_pow h2P_pos.le hks,
        rootDet_mul _ _ _ (pow_nonneg h2δ_pos.le _) (suffixProd_pos r_q (logQuantDiag_pos _) s).le,
        rootDet_pow h2δ_pos.le hks] at h2
    exact ⟨h1, h2⟩
  refine ⟨hpair, ?_, ?_⟩
  · rw [dualSuffixScale_eq_inv r hr_pos s₀, dualSuffixScale_eq_inv r hr_pos 0]
    rw [dualSuffixScale_eq_inv r_q (logQuantDiag_pos _) s₀,
        dualSuffixScale_eq_inv r_q (logQuantDiag_pos _) 0] at hdual_rq
    have hscale_rq : suffixScale r_q 0 ≤ suffixScale r_q s₀ :=
      (inv_le_inv₀ (rootDet_pos _ (suffixProd_pos r_q (logQuantDiag_pos _) s₀))
        (rootDet_pos _ (suffixProd_pos r_q (logQuantDiag_pos _) 0))).mp hdual_rq
    have hsc_le : suffixScale r 0 ≤ (2 : ℝ) ^ δ * suffixScale r s₀ := by
      apply le_of_mul_le_mul_left _ h2P_pos
      calc (2 : ℝ) ^ ((P : ℝ) / 2) * suffixScale r 0
          ≤ (2 : ℝ) ^ δ * suffixScale r_q 0 := (hscale_cmp 0 ht).2
        _ ≤ (2 : ℝ) ^ δ * suffixScale r_q s₀ := mul_le_mul_of_nonneg_left hscale_rq h2δ_pos.le
        _ ≤ (2 : ℝ) ^ δ * ((2 : ℝ) ^ ((P : ℝ) / 2) * suffixScale r s₀) :=
              mul_le_mul_of_nonneg_left (hscale_cmp s₀ hs₀).1 h2δ_pos.le
        _ = (2 : ℝ) ^ ((P : ℝ) / 2) * ((2 : ℝ) ^ δ * suffixScale r s₀) := mul_left_comm _ _ _
    have hs0_pos : 0 < suffixScale r s₀ := rootDet_pos _ (suffixProd_pos r hr_pos s₀)
    have h0_pos : 0 < suffixScale r 0 := rootDet_pos _ (suffixProd_pos r hr_pos 0)
    rw [inv_le_iff_one_le_mul₀ hs0_pos, mul_assoc, mul_comm (suffixScale r 0)⁻¹,
        ← div_eq_mul_inv, ← mul_div_assoc, one_le_div h0_pos]
    exact hsc_le
  · intro a b ha hb
    have hsp := (hspread_rq a b ha hb).2
    have hdiv_eq : r a / r b = ((2 : ℝ) ^ ((P : ℝ) / 2) * r a) / ((2 : ℝ) ^ ((P : ℝ) / 2) * r b) :=
      (mul_div_mul_left _ _ h2P_pos.ne').symm
    rw [hdiv_eq]
    calc ((2 : ℝ) ^ ((P : ℝ) / 2) * r a) / ((2 : ℝ) ^ ((P : ℝ) / 2) * r b)
        ≤ ((2 : ℝ) ^ δ * r_q a) / r_q b :=
          div_le_div₀ (mul_nonneg h2δ_pos.le (logQuantDiag_pos _ a).le) (hpair a).2 (logQuantDiag_pos _ b) (hpair b).1
      _ = (2 : ℝ) ^ δ * (r_q a / r_q b) := mul_div_assoc _ _ _
      _ ≤ (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ * q) ^ (t - s₀ - 1) := mul_le_mul_of_nonneg_left hsp h2δ_pos.le


end Compressor.Dual
