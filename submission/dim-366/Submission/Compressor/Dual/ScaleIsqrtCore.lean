import Submission.Compressor.Dual.Layout
import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Common.BigIntMul
import Submission.Compressor.Common.BigIntIsqrt
import Submission.Compressor.Primal.BigIntDiv

/-!
# Relocatable Diagonal Scale Preparation Core (`Compressor.Dual.ScaleIsqrtCore`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`. Zero hardcoded addresses or PCs.

Provides:
1. Exact pure-math relative error theorem `isqrt_ratio_rel_err` for `Nat.sqrt (floor(2^(128*w) * N / M))`.
2. `dualFindExtremumCode` (33 instrs, leaf, ZERO memory writes): exact multi-limb unsigned
   `max` (`findMin = 0`, Mode A) or `min` (`findMin = 1`, Mode B) finder returning `(idx, ptr)`.
3. `ScaleCfg` / `ScaleMem` / `dualScalePrepCode` (366 instrs = 145 main + 221 shared BigInt
   subroutines `biZero`, `biCopy`, `biMulU`, `biIsqrt`, `biDivRemU`), plus `ScaleCtx`, `ScaleInv`,
   and verified prologue/epilogue lemmas (loop body & master specs live in `ScaleIsqrt.lean`).
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem sc_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem sc_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem sc_slli4_eq_mul16 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< (4#6).toNat = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

private theorem sc_sub_bv {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

/-- Prefix restriction of a valid `BufOk` buffer to its first `M ≤ L` dwords. -/
theorem bufTake {regions : MemoryRegions} {image : Image} {ptr L M : Nat} {w : Bool}
    (h : BufOk regions image ptr L w) (hM : M ≤ L) : BufOk regions image ptr M w := by
  simpa only [Nat.mul_zero, Nat.add_zero] using h.sub (off := 0) (by omega)

-- =====================================================================
-- Section 1: Pure-Math Relative Error of Fixed-Point Ratio `isqrt`
-- =====================================================================

/-- **Exact Relative Error of Fixed-Point `alpha = isqrt(floor(2^(128*w) * N / M))`:**
For any positive integers `0 < N ≤ M` and word precision `w ≥ 1`, letting
`Q := (2^(128 * w) * N) / M` and `a := Nat.sqrt Q`:
1. `a ≤ 2^(64 * w)`,
2. `Real.sqrt (N / M) - 1 / 2^(64 * w) < a / 2^(64 * w) ≤ Real.sqrt (N / M)`,
3. `|(a / 2^(64 * w)) / Real.sqrt (N / M) - 1| ≤ Real.sqrt (M / N) / 2^(64 * w)`. -/
theorem isqrt_ratio_rel_err {N M w : Nat} (hN : 0 < N) (hNM : N ≤ M) :
    let Q := (2 ^ (128 * w) * N) / M
    let a := Nat.sqrt Q
    let P : ℝ := (2 : ℝ) ^ (64 * w)
    a ≤ 2 ^ (64 * w) ∧
    Real.sqrt ((N : ℝ) / (M : ℝ)) - 1 / P < (a : ℝ) / P ∧
    (a : ℝ) / P ≤ Real.sqrt ((N : ℝ) / (M : ℝ)) ∧
    |((a : ℝ) / P) / Real.sqrt ((N : ℝ) / (M : ℝ)) - 1| ≤
      Real.sqrt ((M : ℝ) / (N : ℝ)) / P := by
  dsimp only
  set Q := (2 ^ (128 * w) * N) / M
  set a := Nat.sqrt Q
  set P : ℝ := (2 : ℝ) ^ (64 * w)
  have hMpos : 0 < M := lt_of_lt_of_le hN hNM
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hP2 : P * P = ((2 ^ (128 * w) : Nat) : ℝ) := by
    dsimp [P]; rw [← pow_add, show 64 * w + 64 * w = 128 * w by omega]; push_cast; rfl
  have hQ_le : Q ≤ 2 ^ (128 * w) := by
    apply Nat.div_le_of_le_mul
    calc 2 ^ (128 * w) * N ≤ 2 ^ (128 * w) * M := Nat.mul_le_mul_left _ hNM
      _ = M * 2 ^ (128 * w) := Nat.mul_comm _ _
  have ha_le : a ≤ 2 ^ (64 * w) := by
    have h1 : 2 ^ (128 * w) = 2 ^ (64 * w) * 2 ^ (64 * w) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc a = Nat.sqrt Q := rfl
      _ ≤ Nat.sqrt (2 ^ (64 * w) * 2 ^ (64 * w)) := Nat.sqrt_le_sqrt (by rw [← h1]; exact hQ_le)
      _ = 2 ^ (64 * w) := Nat.sqrt_eq _
  have hQ_mul_le : (Q : ℝ) * (M : ℝ) ≤ ((2 ^ (128 * w) : Nat) : ℝ) * (N : ℝ) := by
    have : Q * M ≤ 2 ^ (128 * w) * N := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hQ_mul_gt : ((2 ^ (128 * w) : Nat) : ℝ) * (N : ℝ) < ((Q + 1 : Nat) : ℝ) * (M : ℝ) := by
    have hrem : 2 ^ (128 * w) * N = M * Q + (2 ^ (128 * w) * N) % M := (Nat.div_add_mod _ _).symm
    have hlt : (2 ^ (128 * w) * N) % M < M := Nat.mod_lt _ hMpos
    have : 2 ^ (128 * w) * N < (Q + 1) * M := by nlinarith
    exact_mod_cast this
  have ha_sq_le : (a : ℝ) * (a : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sqrt_le Q
  have ha1_sq_gt : (Q : ℝ) + 1 ≤ ((a + 1 : Nat) : ℝ) * ((a + 1 : Nat) : ℝ) := by
    have : Q + 1 ≤ (a + 1) * (a + 1) := Nat.lt_succ_sqrt Q
    exact_mod_cast this
  have hhi : (a : ℝ) / P ≤ Real.sqrt ((N : ℝ) / (M : ℝ)) := by
    rw [div_le_iff₀ hPpos]
    have hsq : ((a : ℝ)) ^ 2 ≤ (Real.sqrt ((N : ℝ) / (M : ℝ)) * P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hNR.le hMR.le), sq, sq, hP2]
      have : (a : ℝ) * (a : ℝ) * (M : ℝ) ≤ ((2 ^ (128 * w) : Nat) : ℝ) * (N : ℝ) :=
        (mul_le_mul_of_nonneg_right ha_sq_le hMR.le).trans hQ_mul_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hMR]; linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hPpos.le)
  have hlo : Real.sqrt ((N : ℝ) / (M : ℝ)) - 1 / P < (a : ℝ) / P := by
    have hlt_sq : (Real.sqrt ((N : ℝ) / (M : ℝ)) * P) ^ 2 < ((a : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hNR.le hMR.le), sq, hP2, div_mul_eq_mul_div, div_lt_iff₀ hMR]
      have ha1' : ((Q + 1 : Nat) : ℝ) ≤ ((a : ℝ) + 1) * ((a : ℝ) + 1) := by
        push_cast at ha1_sq_gt ⊢; exact ha1_sq_gt
      have hmul : ((Q + 1 : Nat) : ℝ) * (M : ℝ) ≤ ((a : ℝ) + 1) ^ 2 * (M : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right ha1' hMR.le
      linarith
    have hlt_a1 : Real.sqrt ((N : ℝ) / (M : ℝ)) * P < (a : ℝ) + 1 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
    have hdiv : Real.sqrt ((N : ℝ) / (M : ℝ)) < ((a : ℝ) + 1) / P := (lt_div_iff₀ hPpos).mpr hlt_a1
    rw [add_div] at hdiv; linarith
  have hrt_pos : 0 < Real.sqrt ((N : ℝ) / (M : ℝ)) := Real.sqrt_pos.mpr (div_pos hNR hMR)
  have hrt_inv : (Real.sqrt ((N : ℝ) / (M : ℝ)))⁻¹ = Real.sqrt ((M : ℝ) / (N : ℝ)) := by
    rw [← Real.sqrt_inv, inv_div]
  have hrel : |((a : ℝ) / P) / Real.sqrt ((N : ℝ) / (M : ℝ)) - 1| ≤
      Real.sqrt ((M : ℝ) / (N : ℝ)) / P := by
    rw [abs_le]
    have hle1 : ((a : ℝ) / P) / Real.sqrt ((N : ℝ) / (M : ℝ)) ≤ 1 := (div_le_one hrt_pos).mpr hhi
    have hge1 : 1 - Real.sqrt ((M : ℝ) / (N : ℝ)) / P ≤ ((a : ℝ) / P) / Real.sqrt ((N : ℝ) / (M : ℝ)) := by
      rw [le_div_iff₀ hrt_pos, sub_mul, one_mul, div_mul_eq_mul_div, ← hrt_inv, inv_mul_cancel₀ hrt_pos.ne']
      linarith
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((M : ℝ) / (N : ℝ)), div_nonneg (Real.sqrt_nonneg ((M : ℝ) / (N : ℝ))) hPpos.le]⟩
  exact ⟨ha_le, hlo, hhi, hrel⟩

-- =====================================================================
-- Section 2: Leaf Extremum Finder `dualFindExtremumCode` (33 instrs)
-- =====================================================================

/-- Relocatable leaf RV64IM extremum finder (33 instrs, ZERO memory writes, preserves ALL `IsCalleeSaved`).
Args: `x10 = D_ptr` (`k` unsigned `L_D`-limb entries), `x11 = k` (`1 ≤ k`), `x12 = L_D`,
`x13 = findMin` (`0` = max for Mode A, `1` = min for Mode B).
Returns: `x10 = best_idx ∈ [0, k)`, `x11 = D_ptr + 8 * L_D * best_idx`. -/
def dualFindExtremumCode : List Instruction :=
  [ .base (.ADDI .x14 .x0  (0 : BitVec 12))          -- 0:  best_idx = 0
  , .base (.ADDI .x15 .x10 (0 : BitVec 12))          -- 1:  best_ptr = D_ptr
  , .base (.SLLI .x17 .x12 (3#6))                    -- 2:  stride = 8 * L_D
  , .base (.ADDI .x16 .x0  (1 : BitVec 12))          -- 3:  i = 1
  , .base (.BGEU .x16 .x11 (relBranchOff 4 30))      -- 4:  if i >= k goto 30 (done)
  , .base (.MUL  .x5  .x16 .x17)                     -- 5:  i * stride
  , .base (.ADD  .x28 .x10 .x5)                      -- 6:  cur_ptr = D_ptr + 8*L_D*i
  , .base (.ADDI .x29 .x0  (0 : BitVec 12))          -- 7:  cmp = 0
  , .base (.ADDI .x5  .x12 (0 : BitVec 12))          -- 8:  m = L_D
  , .base (.BEQ  .x5  .x0  (relBranchOff 9 22))      -- 9:  if m == 0 goto 22 (equal)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 10: m--
  , .base (.SLLI .x6  .x5  (3#6))                    -- 11: 8 * m
  , .base (.ADD  .x7  .x28 .x6)                      -- 12: cur_ptr + 8 * m
  , .base (.LD   .x30 .x7  (0 : BitVec 12))          -- 13: a = cur[m]
  , .base (.ADD  .x7  .x15 .x6)                      -- 14: best_ptr + 8 * m
  , .base (.LD   .x31 .x7  (0 : BitVec 12))          -- 15: b = best[m]
  , .base (.BLTU .x30 .x31 (relBranchOff 16 19))     -- 16: if a < b goto 19
  , .base (.BLTU .x31 .x30 (relBranchOff 17 21))     -- 17: if b < a goto 21
  , .base (.JAL  .x0  (relJalOff 18 9))              -- 18: goto 9
  , .base (.ADDI .x29 .x0  (BitVec.ofInt 12 (-1)))   -- 19: cmp = -1
  , .base (.JAL  .x0  (relJalOff 20 22))             -- 20: goto 22
  , .base (.ADDI .x29 .x0  (1 : BitVec 12))          -- 21: cmp = +1
  , .base (.BNE  .x13 .x0  (relBranchOff 22 25))     -- 22: if findMin != 0 goto 25
  , .base (.BGE  .x0  .x29 (relBranchOff 23 28))     -- 23: max: if 0 >= cmp skip
  , .base (.JAL  .x0  (relJalOff 24 26))             -- 24: max: update
  , .base (.BGE  .x29 .x0  (relBranchOff 25 28))     -- 25: min: if cmp >= 0 skip
  , .base (.ADDI .x14 .x16 (0 : BitVec 12))          -- 26: best_idx = i
  , .base (.ADDI .x15 .x28 (0 : BitVec 12))          -- 27: best_ptr = cur_ptr
  , .base (.ADDI .x16 .x16 (1 : BitVec 12))          -- 28: i++
  , .base (.JAL  .x0  (relJalOff 29 4))              -- 29: goto 4
  , .base (.ADDI .x10 .x14 (0 : BitVec 12))          -- 30: x10 = best_idx
  , .base (.ADDI .x11 .x15 (0 : BitVec 12))          -- 31: x11 = best_ptr
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 32: ret
  ]

theorem dualFindExtremumCode_length : dualFindExtremumCode.length = 33 := rfl
theorem dualFindExtremumCode_encodable : dualFindExtremumCode.all isEncodable = true := by decide

/-- Cycle budget for `dualFindExtremumCode`. -/
def findExtremumCyc (k L_D : Nat) : Nat :=
  8 + k * (15 + 10 * L_D)

private theorem findExt_cmp_loop {regions : MemoryRegions} {image : Image}
    {base pa pb L : Nat} {s0 : State}
    (hslice : SliceAt image base dualFindExtremumCode)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hL : L < 2 ^ 61) :
    ∀ m, m ≤ L → ∀ st : State,
      st.pc = pcAt (base + 9) → st.mem = s0.mem →
      st.getReg .x5 = BitVec.ofNat 64 m → st.getReg .x28 = BitVec.ofNat 64 pa →
      st.getReg .x15 = BitVec.ofNat 64 pb → st.getReg .x29 = 0#64 →
      ∃ st' : State, GuardedRunsLe regions image st st' (2 + 10 * m) (2 + 10 * m) ∧
        st'.pc = pcAt (base + 22) ∧ st'.mem = s0.mem ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → st'.getReg r = st.getReg r) ∧
        st'.getReg .x29 = (if getU s0 pa m < getU s0 pb m then BitVec.ofInt 64 (-1)
                           else if getU s0 pa m = getU s0 pb m then 0#64 else 1#64) := by
  intro m
  induction m with
  | zero =>
    intro _ st hpc hmem hx5 _ _ hx29
    have h0 : st.getReg .x5 = st.getReg .x0 := by rw [hx5, getReg_x0]
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc) hpc h0
        (sc_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hp1, hm1.trans hmem,
      fun r _ _ _ _ _ _ => hr1 r, ?_⟩
    rw [hr1 .x29, hx29, getU_zero, getU_zero]; decide
  | succ m ih =>
    intro hm st hpc hmem hx5 hx28 hx15 hx29
    have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
      rw [hx5, getReg_x0]; intro he
      have := congrArg BitVec.toNat he; rw [bv64_toNat_eq (by omega)] at this; simp at this
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc) hpc hne0
    obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp1) hp1 (by decide)
    have hx5_m : t2.getReg .x5 = BitVec.ofNat 64 m := by
      rw [hx5_2, hr1 .x5, hx5]
      have hneg : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
      rw [hneg]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨t3, rt3, hp3, hm3, hx6_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp2) hp2 (by decide)
    have hx6_val : t3.getReg .x6 = BitVec.ofNat 64 (8 * m) := by rw [hx6_3, hx5_m, slli3_eq_mul8' (by omega)]
    obtain ⟨t4, rt4, hp4, hm4, hx7_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp3) hp3 (by decide)
    have hpa_a : t4.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (pa + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_4, hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28, hx28, hx6_val, bv64_add]
    obtain ⟨t5, rt5, hp5, hm5, hx30_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hp4) hp4 hpa (by omega) hpa_a (by decide)
    obtain ⟨t6, rt6, hp6, hm6, hx7_6, hr6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp5) hp5 (by decide)
    have hpb_a : t6.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (pb + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_6, hr5 .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide),
          hr2 .x15 (by decide), hr1 .x15, hx15, hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_val, bv64_add]
    obtain ⟨t7, rt7, hp7, hm7, hx31_7, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp6) hp6 hpb (by omega) hpb_a (by decide)
    have hm7_s : t7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hmem))))))
    have ha_eq : t7.getReg .x30 = rdW s0 (pa + 8 * m) := by
      rw [hr7 .x30 (by decide), hr6 .x30 (by decide), hx30_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1, hmem]
    have hb_eq : t7.getReg .x31 = rdW s0 (pb + 8 * m) := by
      rw [hx31_7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1, hmem]
    have hkeep7 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → t7.getReg r = st.getReg r := fun r h5 h6 h7 h30 h31 =>
      (hr7 r h31).trans ((hr6 r h7).trans ((hr5 r h30).trans ((hr4 r h7).trans ((hr3 r h6).trans ((hr2 r h5).trans (hr1 r))))))
    have r1_7 := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
    by_cases hlt : (rdW s0 (pa + 8 * m)).toNat < (rdW s0 (pb + 8 * m)).toNat
    · obtain ⟨t8, rt8, hp8, hm8, hr8⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp7) hp7 (by rw [ha_eq, hb_eq]; exact hlt) (sc_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t9, rt9, hp9, hm9, hx29_9, hr9⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hp8) hp8 (by decide)
      obtain ⟨t10, rt10, hp10, hm10, hr10⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hp9) hp9 (sc_pcAt_jl base (by omega) (by decide) (by decide))
      have htot : getU s0 pa (m + 1) < getU s0 pb (m + 1) := by
        rw [getU_succ, getU_succ]; have := getU_lt s0 pa m; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * m)]
      refine ⟨t10, (GuardedRunsLe.of_exact (((r1_7.thenDo rt8).thenDo rt9).thenDo rt10)).mono (by omega) (by omega),
        hp10, hm10.trans (hm9.trans (hm8.trans hm7_s)),
        fun r h5 h6 h7 h29 h30 h31 => (hr10 r).trans ((hr9 r h29).trans ((hr8 r).trans (hkeep7 r h5 h6 h7 h30 h31))), ?_⟩
      rw [hr10 .x29, hx29_9, sext12_neg1]; simp only [htot, ↓reduceIte]
    · obtain ⟨t8, rt8, hp8, hm8, hr8⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp7) hp7 (by rw [ha_eq, hb_eq]; omega)
      by_cases hgt : (rdW s0 (pb + 8 * m)).toNat < (rdW s0 (pa + 8 * m)).toNat
      · obtain ⟨t9, rt9, hp9, hm9, hr9⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hp8) hp8 (by rw [hr8 .x31, hr8 .x30, ha_eq, hb_eq]; exact hgt) (sc_pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t10, rt10, hp10, hm10, hx29_10, hr10⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hp9) hp9 (by decide)
        have htot : getU s0 pb (m + 1) < getU s0 pa (m + 1) := by
          rw [getU_succ, getU_succ]; have := getU_lt s0 pb m; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * m)]
        refine ⟨t10, (GuardedRunsLe.of_exact (((r1_7.thenDo rt8).thenDo rt9).thenDo rt10)).mono (by omega) (by omega),
          hp10, hm10.trans (hm9.trans (hm8.trans hm7_s)),
          fun r h5 h6 h7 h29 h30 h31 => (hr10 r h29).trans ((hr9 r).trans ((hr8 r).trans (hkeep7 r h5 h6 h7 h30 h31))), ?_⟩
        rw [hx29_10, sext12_one]
        simp only [show ¬(getU s0 pa (m + 1) < getU s0 pb (m + 1)) by omega,
          show ¬(getU s0 pa (m + 1) = getU s0 pb (m + 1)) by omega, ↓reduceIte]
      · have heq_top : (rdW s0 (pa + 8 * m)).toNat = (rdW s0 (pb + 8 * m)).toNat := by omega
        obtain ⟨t9, rt9, hp9, hm9, hr9⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hp8) hp8 (by rw [hr8 .x31, hr8 .x30, ha_eq, hb_eq]; omega)
        obtain ⟨t10, rt10, hp10, hm10, hr10⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hp9) hp9 (sc_pcAt_jl base (by omega) (by decide) (by decide))
        have hx5_10 : t10.getReg .x5 = BitVec.ofNat 64 m := by
          rw [hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_m]
        have hkeep10 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → t10.getReg r = st.getReg r := fun r h5 h6 h7 h30 h31 =>
          (hr10 r).trans ((hr9 r).trans ((hr8 r).trans (hkeep7 r h5 h6 h7 h30 h31)))
        obtain ⟨sf, rf, hpf, hmf, hregf, hresf⟩ := ih (by omega) t10 hp10 (hm10.trans (hm9.trans (hm8.trans hm7_s)))
          hx5_10 ((hkeep10 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
          ((hkeep10 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15)
          ((hkeep10 .x29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29)
        refine ⟨sf, ((GuardedRunsLe.of_exact (((r1_7.thenDo rt8).thenDo rt9).thenDo rt10)).thenDo rf).mono (by omega) (by omega),
          hpf, hmf, fun r h5 h6 h7 h29 h30 h31 => (hregf r h5 h6 h7 h29 h30 h31).trans (hkeep10 r h5 h6 h7 h30 h31), ?_⟩
        rw [hresf, getU_succ, getU_succ, heq_top]
        have h1 : getU s0 pa m < getU s0 pb m ↔
            getU s0 pa m + (rdW s0 (pb + 8 * m)).toNat * 2 ^ (64 * m) < getU s0 pb m + (rdW s0 (pb + 8 * m)).toNat * 2 ^ (64 * m) := by omega
        have h2 : getU s0 pa m = getU s0 pb m ↔
            getU s0 pa m + (rdW s0 (pb + 8 * m)).toNat * 2 ^ (64 * m) = getU s0 pb m + (rdW s0 (pb + 8 * m)).toNat * 2 ^ (64 * m) := by omega
        simp only [h1, h2]

private theorem findExt_update_branch {regions : MemoryRegions} {image : Image}
    {base D_ptr L_D findMin i best : Nat} {s c1 : State}
    (hslice : SliceAt image base dualFindExtremumCode)
    (hf : findMin = 0 ∨ findMin = 1) (hblt : best < i)
    (hpc1 : c1.pc = pcAt (base + 22)) (hmc1 : c1.mem = s.mem)
    (h13 : c1.getReg .x13 = BitVec.ofNat 64 findMin) (h14 : c1.getReg .x14 = BitVec.ofNat 64 best)
    (h15 : c1.getReg .x15 = BitVec.ofNat 64 (D_ptr + 8 * L_D * best))
    (h16 : c1.getReg .x16 = BitVec.ofNat 64 i) (h28 : c1.getReg .x28 = BitVec.ofNat 64 (D_ptr + 8 * L_D * i))
    (hcmp : c1.getReg .x29 =
      if getU s (D_ptr + 8 * L_D * i) L_D < getU s (D_ptr + 8 * L_D * best) L_D then BitVec.ofInt 64 (-1)
      else if getU s (D_ptr + 8 * L_D * i) L_D = getU s (D_ptr + 8 * L_D * best) L_D then 0#64 else 1#64)
    (hmax_b : findMin = 0 → ∀ q < i, getU s (D_ptr + 8 * L_D * q) L_D ≤ getU s (D_ptr + 8 * L_D * best) L_D)
    (hmin_b : findMin = 1 → ∀ q < i, getU s (D_ptr + 8 * L_D * best) L_D ≤ getU s (D_ptr + 8 * L_D * q) L_D) :
    ∃ (u : State) (best' : Nat), GuardedRunsLe regions image c1 u 5 5 ∧ u.pc = pcAt (base + 28) ∧ u.mem = s.mem ∧
      (∀ r, r ≠ .x14 → r ≠ .x15 → u.getReg r = c1.getReg r) ∧ best' < i + 1 ∧
      u.getReg .x14 = BitVec.ofNat 64 best' ∧ u.getReg .x15 = BitVec.ofNat 64 (D_ptr + 8 * L_D * best') ∧
      (findMin = 0 → ∀ q < i + 1, getU s (D_ptr + 8 * L_D * q) L_D ≤ getU s (D_ptr + 8 * L_D * best') L_D) ∧
      (findMin = 1 → ∀ q < i + 1, getU s (D_ptr + 8 * L_D * best') L_D ≤ getU s (D_ptr + 8 * L_D * q) L_D) := by
  set vi := getU s (D_ptr + 8 * L_D * i) L_D; set vb := getU s (D_ptr + 8 * L_D * best) L_D
  rcases hf with rfl | rfl
  · have h13_0 : c1.getReg .x13 = c1.getReg .x0 := by rw [h13, getReg_x0]
    obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc1) hpc1 h13_0
    by_cases hgt : vb < vi
    · have h29_1 : u1.getReg .x29 = 1#64 := by rw [hru1 .x29, hcmp]; simp only [show ¬(vi < vb) by omega, show ¬(vi = vb) by omega, ↓reduceIte]
      obtain ⟨u2, ru2, hpu2, hmu2, hru2⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpu1) hpu1 (by rw [getReg_x0, h29_1]; decide)
      obtain ⟨u3, ru3, hpu3, hmu3, hru3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpu2) hpu2 (sc_pcAt_jl base (by omega) (by decide) (by decide))
      obtain ⟨u4, ru4, hpu4, hmu4, hx14_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpu3) hpu3 (by decide)
      obtain ⟨u5, ru5, hpu5, hmu5, hx15_5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpu4) hpu4 (by decide)
      exact ⟨u5, i, GuardedRunsLe.of_exact ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5), hpu5, hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmc1)))),
        fun r h14' h15' => (hru5 r h15').trans ((hru4 r h14').trans ((hru3 r).trans ((hru2 r).trans (hru1 r)))), by omega,
        (hru5 .x14 (by decide)).trans (hx14_4.trans ((hru3 .x16).trans ((hru2 .x16).trans ((hru1 .x16).trans h16)))),
        hx15_5.trans ((hru4 .x28 (by decide)).trans ((hru3 .x28).trans ((hru2 .x28).trans ((hru1 .x28).trans h28)))),
        fun _ q hq => if hqi : q = i then hqi ▸ le_rfl else (hmax_b rfl q (by omega)).trans hgt.le, fun h => absurd h (by decide)⟩
    · have hle : (u1.getReg .x29).toInt ≤ (u1.getReg .x0).toInt := by
        rw [hru1 .x29, hcmp, getReg_x0]; by_cases h1 : vi < vb
        · simp only [h1, ↓reduceIte]; exact (by decide : (BitVec.ofInt 64 (-1)).toInt ≤ (0#64).toInt)
        · have heq : vi = vb := (by omega)
          simp only [heq, lt_irrefl, ↓reduceIte]; exact (by decide : (0#64).toInt ≤ (0#64).toInt)
      obtain ⟨u2, ru2, hpu2, hmu2, hru2⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpu1) hpu1 hle (sc_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u2, best, (GuardedRunsLe.of_exact (ru1.thenDo ru2)).mono (by omega) (by omega), hpu2, hmu2.trans (hmu1.trans hmc1),
        fun r _ _ => (hru2 r).trans (hru1 r), by omega, (hru2 .x14).trans ((hru1 .x14).trans h14), (hru2 .x15).trans ((hru1 .x15).trans h15),
        fun _ q hq => if hqi : q = i then by subst hqi; omega else hmax_b rfl q (by omega), fun h => absurd h (by decide)⟩
  · have h13_1 : c1.getReg .x13 ≠ c1.getReg .x0 := by rw [h13, getReg_x0]; decide
    obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc1) hpc1 h13_1 (sc_pcAt_br base (by omega) (by decide) (by decide))
    by_cases hlt : vi < vb
    · have h29_m1 : u1.getReg .x29 = BitVec.ofInt 64 (-1) := by rw [hru1 .x29, hcmp]; simp only [hlt, ↓reduceIte]
      obtain ⟨u2, ru2, hpu2, hmu2, hru2⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpu1) hpu1 (by rw [getReg_x0, h29_m1]; decide)
      obtain ⟨u3, ru3, hpu3, hmu3, hx14_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpu2) hpu2 (by decide)
      obtain ⟨u4, ru4, hpu4, hmu4, hx15_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpu3) hpu3 (by decide)
      exact ⟨u4, i, (GuardedRunsLe.of_exact (((ru1.thenDo ru2).thenDo ru3).thenDo ru4)).mono (by omega) (by omega), hpu4, hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmc1))),
        fun r h14' h15' => (hru4 r h15').trans ((hru3 r h14').trans ((hru2 r).trans (hru1 r))), by omega,
        (hru4 .x14 (by decide)).trans (hx14_3.trans ((hru2 .x16).trans ((hru1 .x16).trans h16))),
        hx15_4.trans ((hru3 .x28 (by decide)).trans ((hru2 .x28).trans ((hru1 .x28).trans h28))),
        fun h => absurd h (by decide), fun _ q hq => if hqi : q = i then hqi ▸ le_rfl else hlt.le.trans (hmin_b rfl q (by omega))⟩
    · have hge : (u1.getReg .x0).toInt ≤ (u1.getReg .x29).toInt := by
        rw [hru1 .x29, hcmp, getReg_x0]; by_cases he : vi = vb
        · simp only [he, lt_irrefl, ↓reduceIte]; exact (by decide : (0#64).toInt ≤ (0#64).toInt)
        · simp only [hlt, he, ↓reduceIte]; exact (by decide : (0#64).toInt ≤ (1#64).toInt)
      obtain ⟨u2, ru2, hpu2, hmu2, hru2⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpu1) hpu1 hge (sc_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u2, best, (GuardedRunsLe.of_exact (ru1.thenDo ru2)).mono (by omega) (by omega), hpu2, hmu2.trans (hmu1.trans hmc1),
        fun r _ _ => (hru2 r).trans (hru1 r), by omega, (hru2 .x14).trans ((hru1 .x14).trans h14), (hru2 .x15).trans ((hru1 .x15).trans h15),
        fun h => absurd h (by decide), fun _ q hq => if hqi : q = i then by subst hqi; omega else hmin_b rfl q (by omega)⟩

/-- **Master Relocatable Spec for `dualFindExtremumCode` (33 instrs):**
Finds the exact index `best ∈ [0, k)` and pointer `D_ptr + 8 * L_D * best` maximizing (`findMin = 0`)
or minimizing (`findMin = 1`) `getU s (D_ptr + 8 * L_D * i) L_D` across `0 ≤ i < k`.
ZERO memory modifications (`sf.mem = s.mem`), preserves ALL `IsCalleeSaved`. -/
theorem dualFindExtremum_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr k L_D findMin ret : Nat} {s : State}
    (hslice : SliceAt image base dualFindExtremumCode)
    (hD : BufOk regions image D_ptr (k * L_D) false)
    (hk_pos : 0 < k) (hk_b : k ≤ 2 ^ 16) (hLD_pos : 0 < L_D) (hLD_b : L_D < 2 ^ 20)
    (hf : findMin = 0 ∨ findMin = 1) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_D) (hx13 : s.getReg .x13 = BitVec.ofNat 64 findMin) :
    ∃ (sf : State) (best : Nat),
      GuardedRunsLe regions image s sf (findExtremumCyc k L_D) (findExtremumCyc k L_D) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      best < k ∧
      sf.getReg .x10 = BitVec.ofNat 64 best ∧
      sf.getReg .x11 = BitVec.ofNat 64 (D_ptr + 8 * L_D * best) ∧
      (findMin = 0 → ∀ i < k, getU s (D_ptr + 8 * L_D * i) L_D ≤ getU s (D_ptr + 8 * L_D * best) L_D) ∧
      (findMin = 1 → ∀ i < k, getU s (D_ptr + 8 * L_D * best) L_D ≤ getU s (D_ptr + 8 * L_D * i) L_D) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hp1, hm1, hx14_1, hr1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx14_1
  obtain ⟨p2, rp2, hp2, hm2, hx15_2, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨p3, rp3, hp3, hm3, hx17_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨p4, rp4, hp4, hm4, hx16_4, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 (by decide)
  rw [sext12_one] at hx16_4
  let Inv : Nat → State → Prop := fun step st =>
    st.pc = pcAt (base + 4) ∧ st.mem = s.mem ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x10 = BitVec.ofNat 64 D_ptr ∧ st.getReg .x11 = BitVec.ofNat 64 k ∧
    st.getReg .x12 = BitVec.ofNat 64 L_D ∧ st.getReg .x13 = BitVec.ofNat 64 findMin ∧
    st.getReg .x16 = BitVec.ofNat 64 (1 + step) ∧ st.getReg .x17 = BitVec.ofNat 64 (8 * L_D) ∧
    ∃ best, best < 1 + step ∧
      st.getReg .x14 = BitVec.ofNat 64 best ∧ st.getReg .x15 = BitVec.ofNat 64 (D_ptr + 8 * L_D * best) ∧
      (findMin = 0 → ∀ i < 1 + step, getU s (D_ptr + 8 * L_D * i) L_D ≤ getU s (D_ptr + 8 * L_D * best) L_D) ∧
      (findMin = 1 → ∀ i < 1 + step, getU s (D_ptr + 8 * L_D * best) L_D ≤ getU s (D_ptr + 8 * L_D * i) L_D)
  have h0 : Inv 0 p4 := ⟨hp4, hm4.trans (hm3.trans (hm2.trans hm1)),
    fun r hr => by
      have hne : r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))),
    (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))),
    (hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))),
    (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))),
    (hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))),
    hx16_4, by rw [hr4 .x17 (by decide), hx17_3, hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, slli3_eq_mul8' (by omega)],
    ⟨0, by omega, (hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans hx14_1)),
      by rw [hr4 .x15 (by decide), hr3 .x15 (by decide), hx15_2, hr1 .x10 (by decide), hx10, Nat.mul_zero, Nat.add_zero],
      fun _ i hi => by have : i = 0 := (by omega); subst this; exact le_rfl,
      fun _ i hi => by have : i = 0 := (by omega); subst this; exact le_rfl⟩⟩
  have hstep : ∀ step st, step < k - 1 → Inv step st →
      ∃ st', GuardedRunsLe regions image st st' (15 + 10 * L_D) (15 + 10 * L_D) ∧ Inv (step + 1) st' := by
    intro step st hst ⟨hpc_s, hm_s, hcs_s, h10, h11, h12, h13, h16, h17, best, hblt, h14, h15, hmax_b, hmin_b⟩
    set i := 1 + step; have hik : i < k := by omega
    have hlt_ik : (st.getReg .x16).toNat < (st.getReg .x11).toNat := by
      rw [h16, h11, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hik
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc_s) hpc_s hlt_ik
    obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp1) hp1 (by decide)
    obtain ⟨t3, rt3, hp3, hm3, hx28_3, hr3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp2) hp2 (by decide)
    obtain ⟨t4, rt4, hp4, hm4, hx29_4, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp3) hp3 (by decide)
    rw [sext12_zero] at hx29_4
    obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp4) hp4 (by decide)
    have hm5_s : t5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm_s))))
    have hkeep5 : ∀ r, r ≠ .x5 → r ≠ .x28 → r ≠ .x29 → t5.getReg r = st.getReg r := fun r h5 h28 h29 =>
      (hr5 r h5).trans ((hr4 r h29).trans ((hr3 r h28).trans ((hr2 r h5).trans (hr1 r))))
    have hx28_5 : t5.getReg .x28 = BitVec.ofNat 64 (D_ptr + 8 * L_D * i) := by
      rw [hr5 .x28 (by decide), hr4 .x28 (by decide), hx28_3, hr2 .x10 (by decide), hr1 .x10, h10,
          hx5_2, hr1 .x16, h16, hr1 .x17, h17, ← BitVec.ofNat_mul, bv64_add, Nat.mul_comm i (8 * L_D)]
    have hbuf_i : BufOk regions image (D_ptr + 8 * L_D * i) L_D false := by
      have h1 : (i + 1) * L_D ≤ k * L_D := Nat.mul_le_mul_right L_D hik; rw [Nat.succ_mul] at h1
      have h2 := hD.sub (off := i * L_D) (by omega); rwa [show 8 * (i * L_D) = 8 * L_D * i by ring] at h2
    have hbuf_b : BufOk regions image (D_ptr + 8 * L_D * best) L_D false := by
      have h1 : (best + 1) * L_D ≤ k * L_D := Nat.mul_le_mul_right L_D (by omega); rw [Nat.succ_mul] at h1
      have h2 := hD.sub (off := best * L_D) (by omega); rwa [show 8 * (best * L_D) = 8 * L_D * best by ring] at h2
    obtain ⟨c1, rc1, hpc1, hmc1, hregc1, hcmp_c1⟩ :=
      findExt_cmp_loop hslice hbuf_i hbuf_b (by omega) L_D le_rfl t5 hp5 hm5_s
        (hx5_5.trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans h12)))))
        hx28_5 ((hkeep5 .x15 (by decide) (by decide) (by decide)).trans h15) ((hr5 .x29 (by decide)).trans hx29_4)
    have hkeep_c1 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        c1.getReg r = st.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hregc1 r h5 h6 h7 h29 h30 h31).trans (hkeep5 r h5 h28 h29)
    obtain ⟨u, best', ru, hpu, hmu, hregu, hblt', hu14, hu15, hmax', hmin'⟩ :=
      findExt_update_branch hslice hf hblt hpc1 hmc1
        ((hkeep_c1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13)
        ((hkeep_c1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14)
        ((hkeep_c1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
        ((hkeep_c1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16)
        ((hregc1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_5)
        hcmp_c1 hmax_b hmin_b
    obtain ⟨e1, re1, hpe1, hme1, hx16_e1, hre1⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpu) hpu (by decide)
        ((hregu .x16 (by decide) (by decide)).trans ((hkeep_c1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16)) (by decide)
    obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpe1) hpe1 (sc_pcAt_jl base (by omega) (by decide) (by decide))
    have hrun := (((GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)).thenDo rc1).thenDo ru).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
    refine ⟨e2, hrun.mono (by omega) (by omega), hpe2, hme2.trans (hme1.trans hmu),
      fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hre2 r).trans ((hre1 r hne.2.2.2.2.2.1).trans ((hregu r hne.2.2.2.1 hne.2.2.2.2.1).trans
          ((hkeep_c1 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2).trans (hcs_s r hr)))),
      (hre2 .x10).trans ((hre1 .x10 (by decide)).trans ((hregu .x10 (by decide) (by decide)).trans ((hkeep_c1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10))),
      (hre2 .x11).trans ((hre1 .x11 (by decide)).trans ((hregu .x11 (by decide) (by decide)).trans ((hkeep_c1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11))),
      (hre2 .x12).trans ((hre1 .x12 (by decide)).trans ((hregu .x12 (by decide) (by decide)).trans ((hkeep_c1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12))),
      (hre2 .x13).trans ((hre1 .x13 (by decide)).trans ((hregu .x13 (by decide) (by decide)).trans ((hkeep_c1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13))),
      by rw [hre2 .x16, hx16_e1]; exact congrArg (BitVec.ofNat 64) (by dsimp [i]; omega),
      (hre2 .x17).trans ((hre1 .x17 (by decide)).trans ((hregu .x17 (by decide) (by decide)).trans ((hkeep_c1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h17))),
      ⟨best', by omega, (hre2 .x14).trans ((hre1 .x14 (by decide)).trans hu14),
        (hre2 .x15).trans ((hre1 .x15 (by decide)).trans hu15),
        fun h0 q hq => hmax' h0 q (by omega), fun h1 q hq => hmin' h1 q (by omega)⟩⟩
  obtain ⟨q0, rloop, _, hpq0, hmq0, hcsq0, _, h11q0, _, _, h16q0, _, best, hblt, h14q0, h15q0, hmaxq, hminq⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (k - 1)
      (fun step st hst inv => by obtain ⟨st', r', inv'⟩ := hstep step st hst inv; exact ⟨st', r', trivial, inv'⟩) h0
  have hge_k : (q0.getReg .x11).toNat ≤ (q0.getReg .x16).toNat := by
    rw [h16q0, h11q0, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨q1, rq1, hpq1, hmq1, hrq1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpq0) hpq0 hge_k (sc_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨q2, rq2, hpq2, hmq2, hx10_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpq1) hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx11_q3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpq2) hpq2 (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpq3) hpq3
    ((hrq3 .x1 (by decide)).trans ((hrq2 .x1 (by decide)).trans ((hrq1 .x1).trans ((hcsq0 .x1 (by decide)).trans hra)))) hret
  have hcyc_le : (k - 1) * (15 + 10 * L_D) ≤ k * (15 + 10 * L_D) := Nat.mul_le_mul_right _ (by omega)
  have hrun := ((GuardedRunsLe.of_exact (((rp1.thenDo rp2).thenDo rp3).thenDo rp4)).thenDo rloop).thenDo (GuardedRunsLe.of_exact (((rq1.thenDo rq2).thenDo rq3).thenDo rsf))
  refine ⟨sf, best, hrun.mono (by unfold findExtremumCyc; omega) (by unfold findExtremumCyc; omega),
    hpf, hmf.trans (hmq3.trans (hmq2.trans (hmq1.trans hmq0))),
    fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrf r).trans ((hrq3 r hne.2).trans ((hrq2 r hne.1).trans ((hrq1 r).trans (hcsq0 r hr)))),
    by omega,
    (hrf .x10).trans ((hrq3 .x10 (by decide)).trans (hx10_q2.trans ((hrq1 .x14).trans h14q0))),
    (hrf .x11).trans (hx11_q3.trans ((hrq2 .x15 (by decide)).trans ((hrq1 .x15).trans h15q0))),
    fun h0 i hi => hmaxq h0 i (by omega), fun h1 i hi => hminq h1 i (by omega)⟩

-- =====================================================================
-- Section 3: `ScaleCfg`, `ScaleMem`, and `dualScalePrepCode` (366 instrs)
-- =====================================================================

/-- Limb & mode configuration for `dualScalePrepCode` (Mode A `modeB = 0`, Mode B `modeB = 1`). -/
structure ScaleCfg where
  k      : Nat
  L_D    : Nat
  L_Z    : Nat
  L_res  : Nat
  w_sqrt : Nat
  modeB  : Nat
  deriving DecidableEq, Repr

namespace ScaleCfg

def L_sq (c : ScaleCfg) : Nat := c.w_sqrt + 1
def L_n (c : ScaleCfg) : Nat := c.L_D + 2 * c.w_sqrt
def L_u0 (c : ScaleCfg) : Nat := c.L_Z + c.L_res
def L_mul (c : ScaleCfg) : Nat := max c.L_Z c.L_sq
def offNum (_ : ScaleCfg) : Nat := 21
def offQuot (c : ScaleCfg) : Nat := 21 + c.L_n
def offRem (c : ScaleCfg) : Nat := 21 + 2 * c.L_n
def offRad (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1)
def offAlpha (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1) + 2 * c.L_sq
def offHext (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1) + 4 * c.L_sq
def offAext (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1) + 4 * c.L_sq + c.L_mul
def offProd (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1) + 4 * c.L_sq + 2 * c.L_mul
def scratchWords (c : ScaleCfg) : Nat := 21 + 2 * c.L_n + (c.L_D + 1) + 4 * c.L_sq + 4 * c.L_mul

structure Valid (c : ScaleCfg) : Prop where
  hk_pos   : 1 ≤ c.k
  hk_bound : c.k ≤ 2 ^ 15
  hLD_pos  : 1 ≤ c.L_D
  hLD_b    : c.L_D < 2 ^ 12
  hLZ_pos  : 1 ≤ c.L_Z
  hLZ_b    : c.L_Z < 2 ^ 12
  hLr_pos  : 1 ≤ c.L_res
  hLr_b    : c.L_res < 2 ^ 12
  hw_pos   : 1 ≤ c.w_sqrt
  hw_le    : c.w_sqrt ≤ c.L_res
  hmode    : c.modeB = 0 ∨ c.modeB = 1

end ScaleCfg

/-- Memory descriptor (`11` dwords at `desc_ptr`) for `dualScalePrepCode`. -/
structure ScaleMem where
  desc_ptr    : Nat
  D_ptr       : Nat
  d_ref_ptr   : Nat
  H_ptr       : Nat
  d_out_ptr   : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace ScaleMem

def dEntry (m : ScaleMem) (c : ScaleCfg) (i : Nat) : Nat := m.D_ptr + 8 * (i * c.L_D)
def outEntry (m : ScaleMem) (c : ScaleCfg) (i : Nat) : Nat := m.d_out_ptr + 8 * (i * c.L_u0)
def numPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offNum
def quotPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offQuot
def remPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offRem
def radPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offRad
def alphaPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offAlpha
def hextPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offHext
def aextPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offAext
def prodPtr (m : ScaleMem) (c : ScaleCfg) : Nat := m.scratch_ptr + 8 * c.offProd

def ModRange (m : ScaleMem) (c : ScaleCfg) (a : Nat) : Prop :=
  InRange a m.d_out_ptr (m.d_out_ptr + 8 * (c.k * c.L_u0)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (m : ScaleMem) (c : ScaleCfg) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_D ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_Z ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_res ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.w_sqrt ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.modeB ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.D_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.d_ref_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.H_ptr ∧
  rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.d_out_ptr ∧
  rdW s (m.desc_ptr + 80) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (m : ScaleMem) (regions : MemoryRegions) (image : Image) (c : ScaleCfg) : Prop where
  hdesc     : BufOk regions image m.desc_ptr 11 false
  hD        : BufOk regions image m.D_ptr (c.k * c.L_D) false
  hdref     : BufOk regions image m.d_ref_ptr c.L_D false
  hH        : BufOk regions image m.H_ptr c.L_Z false
  hout      : BufOk regions image m.d_out_ptr (c.k * c.L_u0) true
  hscr      : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_od  : m.d_out_ptr + 8 * (c.k * c.L_u0) ≤ m.desc_ptr ∨ m.desc_ptr + 88 ≤ m.d_out_ptr
  hdisj_sd  : m.scratch_ptr + 8 * c.scratchWords ≤ m.desc_ptr ∨ m.desc_ptr + 88 ≤ m.scratch_ptr
  hdisj_oD  : m.d_out_ptr + 8 * (c.k * c.L_u0) ≤ m.D_ptr ∨ m.D_ptr + 8 * (c.k * c.L_D) ≤ m.d_out_ptr
  hdisj_sD  : m.scratch_ptr + 8 * c.scratchWords ≤ m.D_ptr ∨ m.D_ptr + 8 * (c.k * c.L_D) ≤ m.scratch_ptr
  hdisj_or  : m.d_out_ptr + 8 * (c.k * c.L_u0) ≤ m.d_ref_ptr ∨ m.d_ref_ptr + 8 * c.L_D ≤ m.d_out_ptr
  hdisj_sr  : m.scratch_ptr + 8 * c.scratchWords ≤ m.d_ref_ptr ∨ m.d_ref_ptr + 8 * c.L_D ≤ m.scratch_ptr
  hdisj_oH  : m.d_out_ptr + 8 * (c.k * c.L_u0) ≤ m.H_ptr ∨ m.H_ptr + 8 * c.L_Z ≤ m.d_out_ptr
  hdisj_sH  : m.scratch_ptr + 8 * c.scratchWords ≤ m.H_ptr ∨ m.H_ptr + 8 * c.L_Z ≤ m.scratch_ptr
  hdisj_os  : m.d_out_ptr + 8 * (c.k * c.L_u0) ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.d_out_ptr

end ScaleMem

-- Subroutine offsets inside `dualScalePrepCode`
def scaleOffZero  : Nat := 145
def scaleOffCopy  : Nat := 153
def scaleOffMulU  : Nat := 163
def scaleOffIsqrt : Nat := 204
def scaleOffDiv   : Nat := 277

def scalePrologueSaveCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (BitVec.ofNat 12 80))        -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (BitVec.ofNat 12 0))         -- 1:  save ra
  , .base (.SD   .x5  .x8  (BitVec.ofNat 12 8))         -- 2:  save s0
  , .base (.SD   .x5  .x9  (BitVec.ofNat 12 16))        -- 3:  save s1
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 24))        -- 4:  save s2
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 32))        -- 5:  save s3
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 40))        -- 6:  save s4
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 48))        -- 7:  save s5
  , .base (.SD   .x5  .x22 (BitVec.ofNat 12 56))        -- 8:  save s6
  , .base (.SD   .x5  .x23 (BitVec.ofNat 12 64))        -- 9:  save s7
  , .base (.SD   .x5  .x24 (BitVec.ofNat 12 72))        -- 10: save s8
  , .base (.SD   .x5  .x25 (BitVec.ofNat 12 80))        -- 11: save s9
  , .base (.SD   .x5  .x26 (BitVec.ofNat 12 88))        -- 12: save s10
  , .base (.SD   .x5  .x27 (BitVec.ofNat 12 96))        -- 13: save s11
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))             -- 14: s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))             -- 15: s1 = scratch_ptr
  , .base (.LD   .x18 .x8  (BitVec.ofNat 12 0))         -- 16: s2 = k
  , .base (.LD   .x19 .x8  (BitVec.ofNat 12 8))         -- 17: s3 = L_D
  , .base (.LD   .x20 .x8  (BitVec.ofNat 12 16))        -- 18: s4 = L_Z
  , .base (.LD   .x21 .x8  (BitVec.ofNat 12 24))        -- 19: s5 = L_res
  , .base (.LD   .x22 .x8  (BitVec.ofNat 12 32))        -- 20: s6 = w_sqrt
  , .base (.ADDI .x6  .x22 (1 : BitVec 12))             -- 21: x6 = L_sq
  , .base (.ADDI .x23 .x20 (0 : BitVec 12))             -- 22: s7 = L_Z
  , .base (.BGEU .x23 .x6  (relBranchOff 23 25))        -- 23: if L_Z >= L_sq skip
  , .base (.ADDI .x23 .x6  (0 : BitVec 12))             -- 24: s7 = L_sq
  , .base (.SLLI .x5  .x22 (1#6))                       -- 25: 2 * w_sqrt
  , .base (.ADD  .x27 .x19 .x5)                         -- 26: s11 = L_n
  ]

def scaleProloguePtrsCode : List Instruction :=
  [ .base (.ADDI .x5  .x9  (BitVec.ofNat 12 168))       -- 27: num_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 104))       -- 28: [104] = num_ptr
  , .base (.SLLI .x7  .x27 (3#6))                       -- 29: 8 * L_n
  , .base (.ADD  .x5  .x5  .x7)                         -- 30: quot_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 112))       -- 31: [112] = quot_ptr
  , .base (.ADD  .x5  .x5  .x7)                         -- 32: rem_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 120))       -- 33: [120] = rem_ptr
  , .base (.ADDI .x7  .x19 (1 : BitVec 12))             -- 34: L_D + 1
  , .base (.SLLI .x7  .x7  (3#6))                       -- 35: 8 * (L_D + 1)
  , .base (.ADD  .x5  .x5  .x7)                         -- 36: rad_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 128))       -- 37: [128] = rad_ptr
  , .base (.SLLI .x7  .x6  (4#6))                       -- 38: 16 * L_sq
  , .base (.ADD  .x5  .x5  .x7)                         -- 39: alpha_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 136))       -- 40: [136] = alpha_ptr
  , .base (.ADD  .x5  .x5  .x7)                         -- 41: hext_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 144))       -- 42: [144] = hext_ptr
  , .base (.SLLI .x7  .x23 (3#6))                       -- 43: 8 * L_mul
  , .base (.ADD  .x5  .x5  .x7)                         -- 44: aext_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 152))       -- 45: [152] = aext_ptr
  , .base (.ADD  .x5  .x5  .x7)                         -- 46: prod_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 160))       -- 47: [160] = prod_ptr
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 144))       -- 48: hext_ptr
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))             -- 49: L_mul
  , .base (.JAL  .x1  (relJalOff 50 scaleOffZero))      -- 50: biZero(hext_ptr, L_mul)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 144))       -- 51: hext_ptr
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 64))        -- 52: H_ptr
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))             -- 53: L_Z
  , .base (.JAL  .x1  (relJalOff 54 scaleOffCopy))      -- 54: biCopy(hext_ptr, H_ptr, L_Z)
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))             -- 55: s8 = i = 0
  ]

def scaleSelectCode : List Instruction :=
  [ .base (.BGEU .x24 .x18 (relBranchOff 56 131))       -- 56: if i >= k goto 131 (epilogue)
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 40))        -- 57: modeB
  , .base (.BNE  .x5  .x0  (relBranchOff 58 65))        -- 58: if modeB != 0 goto 65
  , .base (.MUL  .x6  .x24 .x19)                        -- 59: i * L_D
  , .base (.SLLI .x6  .x6  (3#6))                       -- 60: 8 * i * L_D
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 48))        -- 61: D_ptr
  , .base (.ADD  .x25 .x7  .x6)                         -- 62: num_src = D[i]
  , .base (.LD   .x26 .x8  (BitVec.ofNat 12 56))        -- 63: den_src = d_ref
  , .base (.JAL  .x0  (relJalOff 64 72))                -- 64: goto 72
  , .base (.ADDI .x6  .x18 (BitVec.ofInt 12 (-1)))      -- 65: k - 1
  , .base (.SUB  .x6  .x6  .x24)                        -- 66: k - 1 - i
  , .base (.MUL  .x6  .x6  .x19)                        -- 67: (k - 1 - i) * L_D
  , .base (.SLLI .x6  .x6  (3#6))                       -- 68: 8 * (k - 1 - i) * L_D
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 48))        -- 69: D_ptr
  , .base (.ADD  .x26 .x7  .x6)                         -- 70: den_src = D[k - 1 - i]
  , .base (.LD   .x25 .x8  (BitVec.ofNat 12 56))        -- 71: num_src = d_ref
  ]

def scaleDivIsqrtCode : List Instruction :=
  [ .base (.LD   .x10 .x9  (BitVec.ofNat 12 104))       -- 72: num_ptr
  , .base (.SLLI .x11 .x22 (1#6))                       -- 73: 2 * w_sqrt
  , .base (.JAL  .x1  (relJalOff 74 scaleOffZero))      -- 74: biZero(num_ptr, 2*w_sqrt)
  , .base (.LD   .x5  .x9  (BitVec.ofNat 12 104))       -- 75: num_ptr
  , .base (.SLLI .x6  .x22 (4#6))                       -- 76: 16 * w_sqrt
  , .base (.ADD  .x10 .x5  .x6)                         -- 77: num_ptr + 16*w_sqrt
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))             -- 78: num_src
  , .base (.ADDI .x12 .x19 (0 : BitVec 12))             -- 79: L_D
  , .base (.JAL  .x1  (relJalOff 80 scaleOffCopy))      -- 80: biCopy(num+16*w, num_src, L_D)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 112))       -- 81: quot_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 120))       -- 82: rem_ptr
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 104))       -- 83: num_ptr
  , .base (.ADDI .x13 .x26 (0 : BitVec 12))             -- 84: den_src
  , .base (.ADDI .x14 .x27 (0 : BitVec 12))             -- 85: L_n
  , .base (.ADDI .x15 .x19 (0 : BitVec 12))             -- 86: L_D
  , .base (.JAL  .x1  (relJalOff 87 scaleOffDiv))       -- 87: biDivRemU
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 128))       -- 88: rad_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 112))       -- 89: quot_ptr
  , .base (.SLLI .x12 .x22 (1#6))                       -- 90: 2 * w_sqrt
  , .base (.ADDI .x12 .x12 (1 : BitVec 12))             -- 91: 2 * w_sqrt + 1
  , .base (.JAL  .x1  (relJalOff 92 scaleOffCopy))      -- 92: biCopy(rad_ptr, quot_ptr, 2*w+1)
  , .base (.LD   .x5  .x9  (BitVec.ofNat 12 128))       -- 93: rad_ptr
  , .base (.SLLI .x6  .x22 (1#6))                       -- 94: 2 * w_sqrt
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))             -- 95: 2 * w_sqrt + 1
  , .base (.SLLI .x6  .x6  (3#6))                       -- 96: 8 * (2*w_sqrt + 1)
  , .base (.ADD  .x5  .x5  .x6)                         -- 97: rad_ptr + 8*(2*w_sqrt + 1)
  , .base (.SD   .x5  .x0  (0 : BitVec 12))             -- 98: rad[2*w_sqrt + 1] = 0
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 136))       -- 99: alpha_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 128))       -- 100: rad_ptr
  , .base (.ADDI .x12 .x22 (1 : BitVec 12))             -- 101: L_sq
  , .base (.JAL  .x1  (relJalOff 102 scaleOffIsqrt))    -- 102: biIsqrt
  ]

def scaleMulStoreCode : List Instruction :=
  [ .base (.LD   .x10 .x9  (BitVec.ofNat 12 152))       -- 103: aext_ptr
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))             -- 104: L_mul
  , .base (.JAL  .x1  (relJalOff 105 scaleOffZero))     -- 105: biZero(aext_ptr, L_mul)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 152))       -- 106: aext_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 136))       -- 107: alpha_ptr
  , .base (.ADDI .x12 .x22 (1 : BitVec 12))             -- 108: L_sq
  , .base (.JAL  .x1  (relJalOff 109 scaleOffCopy))     -- 109: biCopy(aext, alpha, L_sq)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 160))       -- 110: prod_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 144))       -- 111: hext_ptr
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 152))       -- 112: aext_ptr
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))             -- 113: L_mul
  , .base (.JAL  .x1  (relJalOff 114 scaleOffMulU))     -- 114: biMulU
  , .base (.ADD  .x5  .x20 .x21)                        -- 115: L_u0 = L_Z + L_res
  , .base (.MUL  .x5  .x24 .x5)                         -- 116: i * L_u0
  , .base (.SLLI .x5  .x5  (3#6))                       -- 117: 8 * i * L_u0
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 72))        -- 118: d_out_ptr
  , .base (.ADD  .x25 .x6  .x5)                         -- 119: s9 = outEntry(i)
  , .base (.ADDI .x10 .x25 (0 : BitVec 12))             -- 120: outEntry(i)
  , .base (.SUB  .x11 .x21 .x22)                        -- 121: sh = L_res - w_sqrt
  , .base (.JAL  .x1  (relJalOff 122 scaleOffZero))     -- 122: biZero(outEntry(i), sh)
  , .base (.SUB  .x5  .x21 .x22)                        -- 123: sh
  , .base (.SLLI .x5  .x5  (3#6))                       -- 124: 8 * sh
  , .base (.ADD  .x10 .x25 .x5)                         -- 125: outEntry(i) + 8*sh
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 160))       -- 126: prod_ptr
  , .base (.ADD  .x12 .x20 .x22)                        -- 127: L_Z + w_sqrt
  , .base (.JAL  .x1  (relJalOff 128 scaleOffCopy))     -- 128: biCopy(out+8*sh, prod, L_Z+w)
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))             -- 129: i++
  , .base (.JAL  .x0  (relJalOff 130 56))               -- 130: goto 56
  ]

def scaleEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x9  (BitVec.ofNat 12 0))         -- 131: restore ra
  , .base (.LD   .x8  .x9  (BitVec.ofNat 12 8))         -- 132: restore s0
  , .base (.LD   .x18 .x9  (BitVec.ofNat 12 24))        -- 133: restore s2
  , .base (.LD   .x19 .x9  (BitVec.ofNat 12 32))        -- 134: restore s3
  , .base (.LD   .x20 .x9  (BitVec.ofNat 12 40))        -- 135: restore s4
  , .base (.LD   .x21 .x9  (BitVec.ofNat 12 48))        -- 136: restore s5
  , .base (.LD   .x22 .x9  (BitVec.ofNat 12 56))        -- 137: restore s6
  , .base (.LD   .x23 .x9  (BitVec.ofNat 12 64))        -- 138: restore s7
  , .base (.LD   .x24 .x9  (BitVec.ofNat 12 72))        -- 139: restore s8
  , .base (.LD   .x25 .x9  (BitVec.ofNat 12 80))        -- 140: restore s9
  , .base (.LD   .x26 .x9  (BitVec.ofNat 12 88))        -- 141: restore s10
  , .base (.LD   .x27 .x9  (BitVec.ofNat 12 96))        -- 142: restore s11
  , .base (.LD   .x9  .x9  (BitVec.ofNat 12 16))        -- 143: restore s1 LAST!
  , .base (.JALR .x0  .x1  (0 : BitVec 12))             -- 144: ret
  ]

/-- Full relocatable Mode A / Mode B diagonal scale preparation kernel (366 instrs). -/
def dualScalePrepCode : List Instruction :=
  scalePrologueSaveCode ++ scaleProloguePtrsCode ++ scaleSelectCode ++
  scaleDivIsqrtCode ++ scaleMulStoreCode ++ scaleEpilogueCode ++
  biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode

theorem scalePrologueSaveCode_len : scalePrologueSaveCode.length = 27 := rfl
theorem scaleProloguePtrsCode_len : scaleProloguePtrsCode.length = 29 := rfl
theorem scaleSelectCode_len : scaleSelectCode.length = 16 := rfl
theorem scaleDivIsqrtCode_len : scaleDivIsqrtCode.length = 31 := rfl
theorem scaleMulStoreCode_len : scaleMulStoreCode.length = 28 := rfl
theorem scaleEpilogueCode_len : scaleEpilogueCode.length = 14 := rfl
theorem dualScalePrepCode_length : dualScalePrepCode.length = 366 := by
  simp only [dualScalePrepCode, List.length_append, scalePrologueSaveCode_len,
    scaleProloguePtrsCode_len, scaleSelectCode_len, scaleDivIsqrtCode_len,
    scaleMulStoreCode_len, scaleEpilogueCode_len,
    show biZeroCode.length = 8 from rfl, show biCopyCode.length = 10 from rfl,
    show biMulUCode.length = 41 from rfl, show biIsqrtCode.length = 73 from rfl,
    show biDivRemUCode.length = 89 from rfl]

theorem scalePrologueSaveCode_enc : scalePrologueSaveCode.all isEncodable = true := by decide
theorem scaleProloguePtrsCode_enc : scaleProloguePtrsCode.all isEncodable = true := by decide
theorem scaleSelectCode_enc : scaleSelectCode.all isEncodable = true := by decide
theorem scaleDivIsqrtCode_enc : scaleDivIsqrtCode.all isEncodable = true := by decide
theorem scaleMulStoreCode_enc : scaleMulStoreCode.all isEncodable = true := by decide
theorem scaleEpilogueCode_enc : scaleEpilogueCode.all isEncodable = true := by decide
theorem dualScalePrepCode_encodable : dualScalePrepCode.all isEncodable = true := by
  unfold dualScalePrepCode
  simp only [List.all_append, scalePrologueSaveCode_enc, scaleProloguePtrsCode_enc,
    scaleSelectCode_enc, scaleDivIsqrtCode_enc, scaleMulStoreCode_enc, scaleEpilogueCode_enc,
    biZeroCode_encodable, biCopyCode_encodable, biMulUCode_encodable, biIsqrtCode_encodable,
    biDivRemUCode_encodable, Bool.and_self]

-- =====================================================================
-- Section 4: `ScaleCtx`, `ScaleInv`, & Verified Prologue / Epilogue
-- =====================================================================

structure ScaleCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : ScaleCfg) (m : ScaleMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualScalePrepCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 366) < 2 ^ 64

namespace ScaleCtx

private theorem sl_rest1 {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 27) (scaleProloguePtrsCode ++ scaleSelectCode ++ scaleDivIsqrtCode ++
      scaleMulStoreCode ++ scaleEpilogueCode ++ biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h : dualScalePrepCode = scalePrologueSaveCode ++ (scaleProloguePtrsCode ++ scaleSelectCode ++
      scaleDivIsqrtCode ++ scaleMulStoreCode ++ scaleEpilogueCode ++ biZeroCode ++ biCopyCode ++
      biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by simp only [dualScalePrepCode, List.append_assoc]
  have hr := (h ▸ ctx.hslice).right; rwa [scalePrologueSaveCode_len] at hr

theorem sl_save {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image base scalePrologueSaveCode := by
  have h : dualScalePrepCode = scalePrologueSaveCode ++ (scaleProloguePtrsCode ++ scaleSelectCode ++
      scaleDivIsqrtCode ++ scaleMulStoreCode ++ scaleEpilogueCode ++ biZeroCode ++ biCopyCode ++
      biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by simp only [dualScalePrepCode, List.append_assoc]
  exact (h ▸ ctx.hslice).left

theorem sl_ptrs {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 27) scaleProloguePtrsCode := by
  have h := ctx.sl_rest1; simp only [List.append_assoc] at h; exact h.left

private theorem sl_rest2 {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 56) (scaleSelectCode ++ scaleDivIsqrtCode ++ scaleMulStoreCode ++
      scaleEpilogueCode ++ biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h := ctx.sl_rest1; simp only [List.append_assoc] at h
  have hr := h.right; rw [scaleProloguePtrsCode_len, Nat.add_assoc] at hr; exact hr

theorem sl_sel {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 56) scaleSelectCode := by
  have h := ctx.sl_rest2; simp only [List.append_assoc] at h; exact h.left

private theorem sl_rest3 {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 72) (scaleDivIsqrtCode ++ scaleMulStoreCode ++ scaleEpilogueCode ++
      biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h := ctx.sl_rest2; simp only [List.append_assoc] at h
  have hr := h.right; rw [scaleSelectCode_len, Nat.add_assoc] at hr; exact hr

theorem sl_divisqrt {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 72) scaleDivIsqrtCode := by
  have h := ctx.sl_rest3; simp only [List.append_assoc] at h; exact h.left

private theorem sl_rest4 {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 103) (scaleMulStoreCode ++ scaleEpilogueCode ++
      biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h := ctx.sl_rest3; simp only [List.append_assoc] at h
  have hr := h.right; rw [scaleDivIsqrtCode_len, Nat.add_assoc] at hr; exact hr

theorem sl_mulst {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 103) scaleMulStoreCode := by
  have h := ctx.sl_rest4; simp only [List.append_assoc] at h; exact h.left

private theorem sl_rest5 {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 131) (scaleEpilogueCode ++ biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h := ctx.sl_rest4; simp only [List.append_assoc] at h
  have hr := h.right; rw [scaleMulStoreCode_len, Nat.add_assoc] at hr; exact hr

theorem sl_epi {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 131) scaleEpilogueCode := by
  have h := ctx.sl_rest5; simp only [List.append_assoc] at h; exact h.left

private theorem sl_subs {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 145) (biZeroCode ++ biCopyCode ++ biMulUCode ++ biIsqrtCode ++ biDivRemUCode) := by
  have h := ctx.sl_rest5; simp only [List.append_assoc] at h
  have hr := h.right; rw [scaleEpilogueCode_len, Nat.add_assoc] at hr; exact hr

theorem sl_zero {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 145) biZeroCode := by
  have h := ctx.sl_subs; simp only [List.append_assoc] at h; exact h.left

theorem sl_copy {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 153) biCopyCode := by
  have h := ctx.sl_subs; simp only [List.append_assoc] at h
  have hr := h.right; rw [show biZeroCode.length = 8 from rfl, Nat.add_assoc] at hr; exact hr.left

theorem sl_mulU {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 163) biMulUCode := by
  have h := ctx.sl_subs; simp only [List.append_assoc] at h
  have hr1 := h.right; rw [show biZeroCode.length = 8 from rfl, Nat.add_assoc] at hr1
  have hr2 := hr1.right; rw [show biCopyCode.length = 10 from rfl, Nat.add_assoc] at hr2; exact hr2.left

theorem sl_isqrt {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 204) biIsqrtCode := by
  have h := ctx.sl_subs; simp only [List.append_assoc] at h
  have hr1 := h.right; rw [show biZeroCode.length = 8 from rfl, Nat.add_assoc] at hr1
  have hr2 := hr1.right; rw [show biCopyCode.length = 10 from rfl, Nat.add_assoc] at hr2
  have hr3 := hr2.right; rw [show biMulUCode.length = 41 from rfl, Nat.add_assoc] at hr3; exact hr3.left

theorem sl_div {regions image base c m s0} (ctx : ScaleCtx regions image base c m s0) :
    SliceAt image (base + 277) biDivRemUCode := by
  have h := ctx.sl_subs; simp only [List.append_assoc] at h
  have hr1 := h.right; rw [show biZeroCode.length = 8 from rfl, Nat.add_assoc] at hr1
  have hr2 := hr1.right; rw [show biCopyCode.length = 10 from rfl, Nat.add_assoc] at hr2
  have hr3 := hr2.right; rw [show biMulUCode.length = 41 from rfl, Nat.add_assoc] at hr3
  have hr4 := hr3.right; rw [show biIsqrtCode.length = 73 from rfl, Nat.add_assoc] at hr4; exact hr4

end ScaleCtx

/-- Loop-body invariant for `dualScalePrepCode` (`s0..s7, s11`, saved regs, scratch ptr table, `hext`). -/
structure ScaleInv (c : ScaleCfg) (m : ScaleMem) (s0 st : State) : Prop where
  hmod   : MemExcept s0 st (m.ModRange c)
  hs0    : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1    : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2    : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3    : st.getReg .x19 = BitVec.ofNat 64 c.L_D
  hs4    : st.getReg .x20 = BitVec.ofNat 64 c.L_Z
  hs5    : st.getReg .x21 = BitVec.ofNat 64 c.L_res
  hs6    : st.getReg .x22 = BitVec.ofNat 64 c.w_sqrt
  hs7    : st.getReg .x23 = BitVec.ofNat 64 c.L_mul
  hs11   : st.getReg .x27 = BitVec.ofNat 64 c.L_n
  hsave  : rdW st (m.scratch_ptr + 0)  = s0.getReg .x1  ∧ rdW st (m.scratch_ptr + 8)  = s0.getReg .x8  ∧
           rdW st (m.scratch_ptr + 16) = s0.getReg .x9  ∧ rdW st (m.scratch_ptr + 24) = s0.getReg .x18 ∧
           rdW st (m.scratch_ptr + 32) = s0.getReg .x19 ∧ rdW st (m.scratch_ptr + 40) = s0.getReg .x20 ∧
           rdW st (m.scratch_ptr + 48) = s0.getReg .x21 ∧ rdW st (m.scratch_ptr + 56) = s0.getReg .x22 ∧
           rdW st (m.scratch_ptr + 64) = s0.getReg .x23 ∧ rdW st (m.scratch_ptr + 72) = s0.getReg .x24 ∧
           rdW st (m.scratch_ptr + 80) = s0.getReg .x25 ∧ rdW st (m.scratch_ptr + 88) = s0.getReg .x26 ∧
           rdW st (m.scratch_ptr + 96) = s0.getReg .x27
  hptrs  : rdW st (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.numPtr c) ∧
           rdW st (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.quotPtr c) ∧
           rdW st (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.remPtr c) ∧
           rdW st (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.radPtr c) ∧
           rdW st (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.alphaPtr c) ∧
           rdW st (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.hextPtr c) ∧
           rdW st (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.aextPtr c) ∧
           rdW st (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.prodPtr c)
  hhext  : getU st (m.hextPtr c) c.L_mul = getU s0 m.H_ptr c.L_Z

/-- Helper: preserve `ScaleInv` across a step modifying only `P ⊆ m.ModRange c`, disjoint from
`scratch[0..21)` and `hextPtr`. -/
theorem ScaleInv.preserve {c m s0 st st'} {P : Nat → Prop}
    (inv : ScaleInv c m s0 st) (hscr64 : m.scratch_ptr + 8 * c.scratchWords ≤ 2 ^ 64)
    (hm : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hdisj_hdr : ∀ idx < 21, ¬P (m.scratch_ptr + 8 * idx))
    (hdisj_hext : ∀ j < c.L_mul, ¬P (m.hextPtr c + 8 * j))
    (hreg : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x27 →
      st'.getReg r = st.getReg r) : ScaleInv c m s0 st' := by
  have hhdr : ∀ idx < 21, rdW st' (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hm.rdW_eq (by unfold ScaleCfg.scratchWords at hscr64; omega) (hdisj_hdr idx hi)
  refine ⟨inv.hmod.trans (hm.mono hsub),
    (hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6, (hreg .x23 (by decide)).trans inv.hs7,
    (hreg .x27 (by decide)).trans inv.hs11,
    ⟨(hhdr 0 (by decide)).trans inv.hsave.1, (hhdr 1 (by decide)).trans inv.hsave.2.1,
     (hhdr 2 (by decide)).trans inv.hsave.2.2.1, (hhdr 3 (by decide)).trans inv.hsave.2.2.2.1,
     (hhdr 4 (by decide)).trans inv.hsave.2.2.2.2.1, (hhdr 5 (by decide)).trans inv.hsave.2.2.2.2.2.1,
     (hhdr 6 (by decide)).trans inv.hsave.2.2.2.2.2.2.1, (hhdr 7 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.1,
     (hhdr 8 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.2.1, (hhdr 9 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.2.2.1,
     (hhdr 10 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.1, (hhdr 11 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.2.1,
     (hhdr 12 (by decide)).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨(hhdr 13 (by decide)).trans inv.hptrs.1, (hhdr 14 (by decide)).trans inv.hptrs.2.1,
     (hhdr 15 (by decide)).trans inv.hptrs.2.2.1, (hhdr 16 (by decide)).trans inv.hptrs.2.2.2.1,
     (hhdr 17 (by decide)).trans inv.hptrs.2.2.2.2.1, (hhdr 18 (by decide)).trans inv.hptrs.2.2.2.2.2.1,
     (hhdr 19 (by decide)).trans inv.hptrs.2.2.2.2.2.2.1, (hhdr 20 (by decide)).trans inv.hptrs.2.2.2.2.2.2.2⟩, ?_⟩
  refine (getU_congr fun j hj => hm.rdW_eq ?_ (hdisj_hext j hj)).trans inv.hhext
  unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at *; omega

theorem ScaleInv.desc_rdW {regions image base c m s0 st}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st) {idx : Nat} (hidx : idx < 11) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_od with h | h <;> omega
    · rcases ctx.hm.hdisj_sd with h | h <;> omega)

/-- Epilogue (`131..144`, 14 cycles): restores all 13 `IsCalleeSaved` registers and returns. -/
theorem dualScale_epilogue {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hra : s0.getReg .x1 = pcAt ret)
    (hpc : st.pc = pcAt (base + 131)) :
    ∃ sf : State, GuardedRunsLe regions image st sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = st.mem ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hsl := ctx.sl_epi
  have hscr : BufOk regions image m.scratch_ptr 21 false :=
    bufTake ctx.hm.hscr.toRead (by unfold ScaleCfg.scratchWords; omega)
  have hld : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → idx < 13 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by
      interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  have hpc0 : st.pc = pcAt (base + 131 + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hscr (by decide) (hld st 0 inv.hs1 (by decide)) (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx8, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hscr (by decide) (hld t1 1 ((hr1 .x9 (by decide)).trans inv.hs1) (by decide)) (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx18, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hscr (by decide) (hld t2 3 ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)) (by decide)) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx19, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 hscr (by decide) (hld t3 4 ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1))) (by decide)) (by decide)
  obtain ⟨t5, r5, hp5, hm5, hx20, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 hscr (by decide) (hld t4 5 ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)))) (by decide)) (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx21, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 hscr (by decide) (hld t5 6 ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1))))) (by decide)) (by decide)
  obtain ⟨t7, r7, hp7, hm7, hx22, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 hscr (by decide) (hld t6 7 ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)))))) (by decide)) (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx23, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 hscr (by decide) (hld t7 8 ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1))))))) (by decide)) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx24, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 hscr (by decide) (hld t8 9 ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)))))))) (by decide)) (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx25, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 hscr (by decide) (hld t9 10 ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1))))))))) (by decide)) (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx26, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 hscr (by decide) (hld t10 11 ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)))))))))) (by decide)) (by decide)
  obtain ⟨t12, r12, hp12, hm12, hx27, hr12⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 hscr (by decide) (hld t11 12 ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1))))))))))) (by decide)) (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx9, hr13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 hscr (by decide) (hld t12 2 ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans inv.hs1)))))))))))) (by decide)) (by decide)
  have hx1_13 : t13.getReg .x1 = pcAt ret := by
    rw [hr13 .x1 (by decide), hr12 .x1 (by decide), hr11 .x1 (by decide), hr10 .x1 (by decide),
        hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide),
        hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1]
    exact inv.hsave.1.trans hra
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 hx1_13 hret
  have hrun := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo rsf
  refine ⟨sf, GuardedRunsLe.of_exact hrun, hpf,
    hmf.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))), ?_⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (hx1_13.trans hra.symm)
  · rw [hrf .x8, hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hx8]
    exact (by unfold rdW MachineState.getMem; rw [hm1] : rdW t1 _ = rdW st _).trans inv.hsave.2.1
  · rw [hrf .x9, hx9]
    exact (by unfold rdW MachineState.getMem; rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t12 _ = rdW st _).trans inv.hsave.2.2.1
  · rw [hrf .x18, hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18]
    exact (by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW st _).trans inv.hsave.2.2.2.1
  · rw [hrf .x19, hr13 .x19 (by decide), hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19]
    exact (by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW st _).trans inv.hsave.2.2.2.2.1
  · rw [hrf .x20, hr13 .x20 (by decide), hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hx20]
    exact (by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1] : rdW t4 _ = rdW st _).trans inv.hsave.2.2.2.2.2.1
  · rw [hrf .x21, hr13 .x21 (by decide), hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21]
    exact (by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1] : rdW t5 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.1
  · rw [hrf .x22, hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), hx22]
    exact (by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1] : rdW t6 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.1
  · rw [hrf .x23, hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hr9 .x23 (by decide), hx23]
    exact (by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t7 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.2.1
  · rw [hrf .x24, hr13 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hr10 .x24 (by decide), hx24]
    exact (by unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t8 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.2.2.1
  · rw [hrf .x25, hr13 .x25 (by decide), hr12 .x25 (by decide), hr11 .x25 (by decide), hx25]
    exact (by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t9 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.1
  · rw [hrf .x26, hr13 .x26 (by decide), hr12 .x26 (by decide), hx26]
    exact (by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t10 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hrf .x27, hr13 .x27 (by decide), hx27]
    exact (by unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t11 _ = rdW st _).trans inv.hsave.2.2.2.2.2.2.2.2.2.2.2.2

/-- Prologue Part 1 (`0..26`, ≤ 27 cycles): saves 13 callee-saved regs and loads `s0..s7, s11, x6 = L_sq`. -/
theorem dualScale_prologue1 {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 : State}
    (ctx : ScaleCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ p : State, GuardedRunsLe regions image s0 p 27 27 ∧
      p.pc = pcAt (base + 27) ∧ MemExcept s0 p (m.ModRange c) ∧
      p.getReg .x8 = BitVec.ofNat 64 m.desc_ptr ∧ p.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr ∧
      p.getReg .x18 = BitVec.ofNat 64 c.k ∧ p.getReg .x19 = BitVec.ofNat 64 c.L_D ∧
      p.getReg .x20 = BitVec.ofNat 64 c.L_Z ∧ p.getReg .x21 = BitVec.ofNat 64 c.L_res ∧
      p.getReg .x22 = BitVec.ofNat 64 c.w_sqrt ∧ p.getReg .x23 = BitVec.ofNat 64 c.L_mul ∧
      p.getReg .x27 = BitVec.ofNat 64 c.L_n ∧ p.getReg .x6 = BitVec.ofNat 64 c.L_sq ∧
      (rdW p (m.scratch_ptr + 0)  = s0.getReg .x1  ∧ rdW p (m.scratch_ptr + 8)  = s0.getReg .x8  ∧
       rdW p (m.scratch_ptr + 16) = s0.getReg .x9  ∧ rdW p (m.scratch_ptr + 24) = s0.getReg .x18 ∧
       rdW p (m.scratch_ptr + 32) = s0.getReg .x19 ∧ rdW p (m.scratch_ptr + 40) = s0.getReg .x20 ∧
       rdW p (m.scratch_ptr + 48) = s0.getReg .x21 ∧ rdW p (m.scratch_ptr + 56) = s0.getReg .x22 ∧
       rdW p (m.scratch_ptr + 64) = s0.getReg .x23 ∧ rdW p (m.scratch_ptr + 72) = s0.getReg .x24 ∧
       rdW p (m.scratch_ptr + 80) = s0.getReg .x25 ∧ rdW p (m.scratch_ptr + 88) = s0.getReg .x26 ∧
       rdW p (m.scratch_ptr + 96) = s0.getReg .x27) := by
  have hsl := ctx.sl_save
  have hscr : BufOk regions image m.scratch_ptr 21 true :=
    bufTake ctx.hm.hscr (by unfold ScaleCfg.scratchWords; omega)
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  have had80 : s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 80) = BitVec.ofNat 64 (m.desc_ptr + 8 * 10) := by
    rw [hx10, show signExtend12 (BitVec.ofNat 12 80) = BitVec.ofNat 64 80 by decide, bv64_add]
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) had80 (by decide)
  have hx5_sc : t1.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_1.trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2
  have hsd_a : ∀ (u : State) (idx : Nat), u.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr → idx < 13 →
      u.getReg .x5 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h5 hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by
      interval_cases idx <;> decide
    rw [h5, hse, bv64_add]
  obtain ⟨t2, r2, hp2, hs0, ho0, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hscr (by decide) (hsd_a t1 0 hx5_sc (by decide))
  obtain ⟨t3, r3, hp3, hs1, ho1, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hscr (by decide) (hsd_a t2 1 ((hr2 .x5).trans hx5_sc) (by decide))
  obtain ⟨t4, r4, hp4, hs2, ho2, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 hscr (by decide) (hsd_a t3 2 ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)) (by decide))
  obtain ⟨t5, r5, hp5, hs3, ho3, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 hscr (by decide) (hsd_a t4 3 ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))) (by decide))
  obtain ⟨t6, r6, hp6, hs4, ho4, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 hscr (by decide) (hsd_a t5 4 ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)))) (by decide))
  obtain ⟨t7, r7, hp7, hs5, ho5, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 hscr (by decide) (hsd_a t6 5 ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))))) (by decide))
  obtain ⟨t8, r8, hp8, hs6, ho6, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 hscr (by decide) (hsd_a t7 6 ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)))))) (by decide))
  obtain ⟨t9, r9, hp9, hs7, ho7, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 hscr (by decide) (hsd_a t8 7 ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))))))) (by decide))
  obtain ⟨t10, r10, hp10, hs8, ho8, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 hscr (by decide) (hsd_a t9 8 ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)))))))) (by decide))
  obtain ⟨t11, r11, hp11, hs9, ho9, hr11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 hscr (by decide) (hsd_a t10 9 ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))))))))) (by decide))
  obtain ⟨t12, r12, hp12, hs10, ho10, hr12⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 hscr (by decide) (hsd_a t11 10 ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)))))))))) (by decide))
  obtain ⟨t13, r13, hp13, hs11, ho11, hr13⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 hscr (by decide) (hsd_a t12 11 ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))))))))))) (by decide))
  obtain ⟨t14, r14, hp14, hs12, ho12, hr14⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 hscr (by decide) (hsd_a t13 12 ((hr13 .x5).trans ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc)))))))))))) (by decide))
  have hme14 : MemExcept s0 t14 (m.ModRange c) := fun a ha hnot => by
    have hn : ∀ idx < 13, a ≠ m.scratch_ptr + 8 * idx := fun idx hi he =>
      hnot (Or.inr ⟨by omega, by unfold ScaleCfg.scratchWords; omega⟩)
    exact (ho12 a ha (hn 12 (by decide))).trans ((ho11 a ha (hn 11 (by decide))).trans ((ho10 a ha (hn 10 (by decide))).trans
      ((ho9 a ha (hn 9 (by decide))).trans ((ho8 a ha (hn 8 (by decide))).trans ((ho7 a ha (hn 7 (by decide))).trans
        ((ho6 a ha (hn 6 (by decide))).trans ((ho5 a ha (hn 5 (by decide))).trans ((ho4 a ha (hn 4 (by decide))).trans
          ((ho3 a ha (hn 3 (by decide))).trans ((ho2 a ha (hn 2 (by decide))).trans ((ho1 a ha (hn 1 (by decide))).trans
            ((ho0 a ha (hn 0 (by decide))).trans (by unfold rdW MachineState.getMem; rw [hm1])))))))))))))
  have hreg14 : ∀ r, r ≠ .x5 → t14.getReg r = s0.getReg r := fun r h5 =>
    (hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans
      ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5)))))))))))))
  have hx5_14 : t14.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr :=
    (hr14 .x5).trans ((hr13 .x5).trans ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans
      ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sc))))))))))))
  have hdesc14 : ∀ idx < 11, rdW t14 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hme14.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ctx.hm.hdisj_od with h | h <;> omega
      · rcases ctx.hm.hdisj_sd with h | h <;> omega)
  obtain ⟨t15, r15, hp15, hm15, hx8_15, hr15⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp14) hp14 (by decide)
  obtain ⟨t16, r16, hp16, hm16, hx9_16, hr16⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp15) hp15 (by decide)
  have hx8_16 : t16.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr16 .x8 (by decide)).trans (hx8_15.trans ((hreg14 .x10 (by decide)).trans hx10))
  have hx9_16' : t16.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := hx9_16.trans ((hr15 .x5 (by decide)).trans hx5_14)
  have hda : ∀ (u : State) (idx : Nat), u.getReg .x8 = BitVec.ofNat 64 m.desc_ptr → idx < 5 →
      u.getReg .x8 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.desc_ptr + 8 * idx) := fun u idx h8 hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by
      interval_cases idx <;> decide
    rw [h8, hse, bv64_add]
  obtain ⟨t17, r17, hp17, hm17, hx18_17, hr17⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hp16) hp16 ctx.hm.hdesc (by decide) (hda t16 0 hx8_16 (by decide)) (by decide)
  obtain ⟨t18, r18, hp18, hm18, hx19_18, hr18⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp17) hp17 ctx.hm.hdesc (by decide) (hda t17 1 ((hr17 .x8 (by decide)).trans hx8_16) (by decide)) (by decide)
  obtain ⟨t19, r19, hp19, hm19, hx20_19, hr19⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp18) hp18 ctx.hm.hdesc (by decide) (hda t18 2 ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans hx8_16)) (by decide)) (by decide)
  obtain ⟨t20, r20, hp20, hm20, hx21_20, hr20⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp19) hp19 ctx.hm.hdesc (by decide) (hda t19 3 ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans hx8_16))) (by decide)) (by decide)
  obtain ⟨t21, r21, hp21, hm21, hx22_21, hr21⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp20) hp20 ctx.hm.hdesc (by decide) (hda t20 4 ((hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans hx8_16)))) (by decide)) (by decide)
  have hm21_14 : t21.mem = t14.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))))
  have hx18_21 : t21.getReg .x18 = BitVec.ofNat 64 c.k := by
    rw [hr21 .x18 (by decide), hr20 .x18 (by decide), hr19 .x18 (by decide), hr18 .x18 (by decide), hx18_17]
    exact (by unfold rdW MachineState.getMem; rw [hm16, hm15] : rdW t16 _ = rdW t14 _).trans ((hdesc14 0 (by decide)).trans ctx.hdesc.1)
  have hx19_21 : t21.getReg .x19 = BitVec.ofNat 64 c.L_D := by
    rw [hr21 .x19 (by decide), hr20 .x19 (by decide), hr19 .x19 (by decide), hx19_18]
    exact (by unfold rdW MachineState.getMem; rw [hm17, hm16, hm15] : rdW t17 _ = rdW t14 _).trans ((hdesc14 1 (by decide)).trans ctx.hdesc.2.1)
  have hx20_21 : t21.getReg .x20 = BitVec.ofNat 64 c.L_Z := by
    rw [hr21 .x20 (by decide), hr20 .x20 (by decide), hx20_19]
    exact (by unfold rdW MachineState.getMem; rw [hm18, hm17, hm16, hm15] : rdW t18 _ = rdW t14 _).trans ((hdesc14 2 (by decide)).trans ctx.hdesc.2.2.1)
  have hx21_21 : t21.getReg .x21 = BitVec.ofNat 64 c.L_res := by
    rw [hr21 .x21 (by decide), hx21_20]
    exact (by unfold rdW MachineState.getMem; rw [hm19, hm18, hm17, hm16, hm15] : rdW t19 _ = rdW t14 _).trans ((hdesc14 3 (by decide)).trans ctx.hdesc.2.2.2.1)
  have hx22_21 : t21.getReg .x22 = BitVec.ofNat 64 c.w_sqrt := by
    rw [hx22_21]
    exact (by unfold rdW MachineState.getMem; rw [hm20, hm19, hm18, hm17, hm16, hm15] : rdW t20 _ = rdW t14 _).trans ((hdesc14 4 (by decide)).trans ctx.hdesc.2.2.2.2.1)
  have hx8_21 : t21.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hr21 .x8 (by decide)).trans ((hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans hx8_16))))
  have hx9_21 : t21.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr :=
    (hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hx9_16'))))
  -- 21..26: L_sq, L_mul = max(L_Z, L_sq), L_n = L_D + 2*w_sqrt
  obtain ⟨t22, r22, hp22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp21) hp21 (by decide) hx22_21 (by decide)
  obtain ⟨t23, r23, hp23, hm23, hx23_23, hr23⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp22) hp22 (by decide)
  have hx6_23 : t23.getReg .x6 = BitVec.ofNat 64 c.L_sq := (hr23 .x6 (by decide)).trans hx6_22
  have hx23_23' : t23.getReg .x23 = BitVec.ofNat 64 c.L_Z := hx23_23.trans ((hr22 .x20 (by decide)).trans hx20_21)
  have hmax_step : ∃ u : State, GuardedRunsLe regions image t23 u 2 2 ∧ u.pc = pcAt (base + 25) ∧ u.mem = t23.mem ∧
      u.getReg .x23 = BitVec.ofNat 64 c.L_mul ∧ (∀ r, r ≠ .x23 → u.getReg r = t23.getReg r) := by
    have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
    by_cases hge : c.L_sq ≤ c.L_Z
    · have hge' : (t23.getReg .x6).toNat ≤ (t23.getReg .x23).toNat := by
        rw [hx6_23, hx23_23', bv64_toNat_eq (by unfold ScaleCfg.L_sq; omega), bv64_toNat_eq (by omega)]; exact hge
      obtain ⟨u, ru, hpu, hmu, hru⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp23) hp23 hge' (sc_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpu, hmu,
        by rw [hru .x23, hx23_23', ScaleCfg.L_mul, Nat.max_eq_left hge], fun r _ => hru r⟩
    · have hlt' : (t23.getReg .x23).toNat < (t23.getReg .x6).toNat := by
        rw [hx6_23, hx23_23', bv64_toNat_eq (by omega), bv64_toNat_eq (by unfold ScaleCfg.L_sq; omega)]; omega
      obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp23) hp23 hlt'
      obtain ⟨u2, ru2, hpu2, hmu2, hx23_u2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpu1) hpu1 (by decide)
      exact ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpu2, hmu2.trans hmu1,
        by rw [hx23_u2, hru1 .x6, hx6_23, ScaleCfg.L_mul, Nat.max_eq_right (by omega)],
        fun r hr => (hru2 r hr).trans (hru1 r)⟩
  obtain ⟨t25, r25, hp25, hm25, hx23_25, hr25⟩ := hmax_step
  have hp25' : t25.pc = pcAt (base + 0 + 25) := by rw [hp25, Nat.add_zero]
  obtain ⟨t26, r26, hp26, hm26, hx5_26, hr26⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp25') hp25' (by decide)
  obtain ⟨t27, r27, hp27, hm27, hx27_27, hr27⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hp26) hp26 (by decide)
  have hm27_14 : t27.mem = t14.mem := hm27.trans (hm26.trans (hm25.trans (hm23.trans (hm22.trans hm21_14))))
  have hkeep_21_27 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x23 → r ≠ .x27 → t27.getReg r = t21.getReg r := fun r h5 h6 h23 h27 =>
    (hr27 r h27).trans ((hr26 r h5).trans ((hr25 r h23).trans ((hr23 r h23).trans (hr22 r h6))))
  have hx27_val : t27.getReg .x27 = BitVec.ofNat 64 c.L_n := by
    have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
    rw [hx27_27, hr26 .x19 (by decide), hr25 .x19 (by decide), hr23 .x19 (by decide), hr22 .x19 (by decide), hx19_21,
        hx5_26, hr25 .x22 (by decide), hr23 .x22 (by decide), hr22 .x22 (by decide), hx22_21,
        slli1_eq_mul2' (by omega), bv64_add]; rfl
  have r1_14 := (((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14)
  have r15_23 := ((((((((r15.thenDo r16).thenDo r17).thenDo r18).thenDo r19).thenDo r20).thenDo r21).thenDo r22).thenDo r23)
  have hrun := ((GuardedRunsLe.of_exact (r1_14.thenDo r15_23)).thenDo r25).thenDo (GuardedRunsLe.of_exact (r26.thenDo r27))
  have hlt64 := ctx.hm.hscr.lt_pow64
  have hsw : 21 ≤ c.scratchWords := by unfold ScaleCfg.scratchWords; omega
  refine ⟨t27, hrun.mono (by omega) (by omega), by rw [hp27],
    hme14.trans (MemExcept.of_mem_eq hm27_14 _),
    (hkeep_21_27 .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8_21,
    (hkeep_21_27 .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9_21,
    (hkeep_21_27 .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18_21,
    (hkeep_21_27 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_21,
    (hkeep_21_27 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20_21,
    (hkeep_21_27 .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21_21,
    (hkeep_21_27 .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22_21,
    (hr27 .x23 (by decide)).trans ((hr26 .x23 (by decide)).trans hx23_25),
    hx27_val,
    (hr27 .x6 (by decide)).trans ((hr26 .x6 (by decide)).trans ((hr25 .x6 (by decide)).trans hx6_23)), ?_⟩
  have hrw : ∀ a, rdW t27 a = rdW t14 a := fun a => by unfold rdW MachineState.getMem; rw [hm27_14]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans ((ho5 _ (by omega) (by omega)).trans ((ho4 _ (by omega) (by omega)).trans ((ho3 _ (by omega) (by omega)).trans ((ho2 _ (by omega) (by omega)).trans ((ho1 _ (by omega) (by omega)).trans (hs0.trans (hr1 .x1 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans ((ho5 _ (by omega) (by omega)).trans ((ho4 _ (by omega) (by omega)).trans ((ho3 _ (by omega) (by omega)).trans ((ho2 _ (by omega) (by omega)).trans (hs1.trans ((hr2 .x8).trans (hr1 .x8 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans ((ho5 _ (by omega) (by omega)).trans ((ho4 _ (by omega) (by omega)).trans ((ho3 _ (by omega) (by omega)).trans (hs2.trans ((hr3 .x9).trans ((hr2 .x9).trans (hr1 .x9 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans ((ho5 _ (by omega) (by omega)).trans ((ho4 _ (by omega) (by omega)).trans (hs3.trans ((hr4 .x18).trans ((hr3 .x18).trans ((hr2 .x18).trans (hr1 .x18 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans ((ho5 _ (by omega) (by omega)).trans (hs4.trans ((hr5 .x19).trans ((hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans (hr1 .x19 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans ((ho6 _ (by omega) (by omega)).trans (hs5.trans ((hr6 .x20).trans ((hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans (hr1 .x20 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans ((ho7 _ (by omega) (by omega)).trans (hs6.trans ((hr7 .x21).trans ((hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans (hr1 .x21 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans ((ho8 _ (by omega) (by omega)).trans (hs7.trans ((hr8 .x22).trans ((hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans (hr1 .x22 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans ((ho9 _ (by omega) (by omega)).trans (hs8.trans ((hr9 .x23).trans ((hr8 .x23).trans ((hr7 .x23).trans ((hr6 .x23).trans ((hr5 .x23).trans ((hr4 .x23).trans ((hr3 .x23).trans ((hr2 .x23).trans (hr1 .x23 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans ((ho10 _ (by omega) (by omega)).trans (hs9.trans ((hr10 .x24).trans ((hr9 .x24).trans ((hr8 .x24).trans ((hr7 .x24).trans ((hr6 .x24).trans ((hr5 .x24).trans ((hr4 .x24).trans ((hr3 .x24).trans ((hr2 .x24).trans (hr1 .x24 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans ((ho11 _ (by omega) (by omega)).trans (hs10.trans ((hr11 .x25).trans ((hr10 .x25).trans ((hr9 .x25).trans ((hr8 .x25).trans ((hr7 .x25).trans ((hr6 .x25).trans ((hr5 .x25).trans ((hr4 .x25).trans ((hr3 .x25).trans ((hr2 .x25).trans (hr1 .x25 (by decide)))))))))))))))
  · exact (hrw _).trans ((ho12 _ (by omega) (by omega)).trans (hs11.trans ((hr12 .x26).trans ((hr11 .x26).trans ((hr10 .x26).trans ((hr9 .x26).trans ((hr8 .x26).trans ((hr7 .x26).trans ((hr6 .x26).trans ((hr5 .x26).trans ((hr4 .x26).trans ((hr3 .x26).trans ((hr2 .x26).trans (hr1 .x26 (by decide)))))))))))))))
  · exact (hrw _).trans (hs12.trans ((hr13 .x27).trans ((hr12 .x27).trans ((hr11 .x27).trans ((hr10 .x27).trans ((hr9 .x27).trans ((hr8 .x27).trans ((hr7 .x27).trans ((hr6 .x27).trans ((hr5 .x27).trans ((hr4 .x27).trans ((hr3 .x27).trans ((hr2 .x27).trans (hr1 .x27 (by decide)))))))))))))))

private theorem dualScale_prologue_ptrs {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 q0 : State}
    (ctx : ScaleCtx regions image base c m s0)
    (hpq0 : q0.pc = pcAt (base + 27))
    (hs1 : q0.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr)
    (hs3 : q0.getReg .x19 = BitVec.ofNat 64 c.L_D)
    (hs7 : q0.getReg .x23 = BitVec.ofNat 64 c.L_mul)
    (hs11 : q0.getReg .x27 = BitVec.ofNat 64 c.L_n)
    (hx6_q0 : q0.getReg .x6 = BitVec.ofNat 64 c.L_sq) :
    ∃ t21 : State,
      GuardedRunsLe regions image q0 t21 21 21 ∧ t21.pc = pcAt (base + 48) ∧
      (∀ r, r ≠ .x5 → r ≠ .x7 → t21.getReg r = q0.getReg r) ∧
      MemExcept q0 t21 (fun a => InRange a (m.scratch_ptr + 104) (m.scratch_ptr + 168)) ∧
      rdW t21 (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.numPtr c) ∧
      rdW t21 (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.quotPtr c) ∧
      rdW t21 (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.remPtr c) ∧
      rdW t21 (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.radPtr c) ∧
      rdW t21 (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.alphaPtr c) ∧
      rdW t21 (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.hextPtr c) ∧
      rdW t21 (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.aextPtr c) ∧
      rdW t21 (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.prodPtr c) := by
  have hsl := ctx.sl_ptrs
  have hscr : BufOk regions image m.scratch_ptr 21 true := bufTake ctx.hm.hscr (by unfold ScaleCfg.scratchWords; omega)
  have hLD_b := ctx.hc.hLD_b; have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hLn_b : c.L_n < 2 ^ 14 := by unfold ScaleCfg.L_n; omega
  have hLsq_b : c.L_sq < 2 ^ 13 := by unfold ScaleCfg.L_sq; omega
  have hLm_b : c.L_mul < 2 ^ 13 := by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega
  have hsd_p : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  have hpq0' : q0.pc = pcAt (base + 27 + 0) := hpq0
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpq0') hpq0' (by decide)
  have hx5_num : t1.getReg .x5 = BitVec.ofNat 64 (m.numPtr c) := by
    rw [hx5_1, hs1, show signExtend12 (BitVec.ofNat 12 168) = BitVec.ofNat 64 168 by decide, bv64_add]; rfl
  obtain ⟨t2, r2, hp2, hp104, ho104, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hscr (by decide) (hsd_p t1 13 ((hr1 .x9 (by decide)).trans hs1) (by decide) (by decide))
  obtain ⟨t3, r3, hp3, hm3, hx7_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx5_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  have hx7_Ln : t3.getReg .x7 = BitVec.ofNat 64 (8 * c.L_n) := by
    rw [hx7_3, hr2 .x27, hr1 .x27 (by decide), hs11, slli3_eq_mul8' (by omega)]
  have hx5_quot : t4.getReg .x5 = BitVec.ofNat 64 (m.quotPtr c) := by
    rw [hx5_4, hr3 .x5 (by decide), hr2 .x5, hx5_num, hx7_Ln, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.numPtr ScaleMem.quotPtr ScaleCfg.offNum ScaleCfg.offQuot; omega)
  obtain ⟨t5, r5, hp5, hp112, ho112, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 hscr (by decide) (hsd_p t4 14 ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hs1)))) (by decide) (by decide))
  obtain ⟨t6, r6, hp6, hm6, hx5_6, hr6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  have hx5_rem : t6.getReg .x5 = BitVec.ofNat 64 (m.remPtr c) := by
    rw [hx5_6, hr5 .x5, hx5_quot, hr5 .x7, hr4 .x7 (by decide), hx7_Ln, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.quotPtr ScaleMem.remPtr ScaleCfg.offQuot ScaleCfg.offRem; omega)
  obtain ⟨t7, r7, hp7, hp120, ho120, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 hscr (by decide) (hsd_p t6 15 ((hr6 .x9 (by decide)).trans ((hr5 .x9).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hs1)))))) (by decide) (by decide))
  have hkeep7 : ∀ r, r ≠ .x5 → r ≠ .x7 → t7.getReg r = q0.getReg r := fun r h5 h7 =>
    (hr7 r).trans ((hr6 r h5).trans ((hr5 r).trans ((hr4 r h5).trans ((hr3 r h7).trans ((hr2 r).trans (hr1 r h5))))))
  obtain ⟨t8, r8, hp8, hm8, hx7_8, hr8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (by decide) ((hkeep7 .x19 (by decide) (by decide)).trans hs3) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx7_9, hr9⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx5_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 (by decide)
  have hx5_rad : t10.getReg .x5 = BitVec.ofNat 64 (m.radPtr c) := by
    have hx7_8' : t8.getReg .x7 = BitVec.ofNat 64 (c.L_D + 1) := hx7_8
    rw [hx5_10, hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5, hx5_rem, hx7_9, hx7_8', slli3_eq_mul8' (by omega), bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.remPtr ScaleMem.radPtr ScaleCfg.offRem ScaleCfg.offRad; omega)
  obtain ⟨t11, r11, hp11, hp128, ho128, hr11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 hscr (by decide) (hsd_p t10 16 ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hkeep7 .x9 (by decide) (by decide)).trans hs1)))) (by decide) (by decide))
  obtain ⟨t12, r12, hp12, hm12, hx7_12, hr12⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 (by decide)
  have hx7_16sq : t12.getReg .x7 = BitVec.ofNat 64 (16 * c.L_sq) := by
    rw [hx7_12, hr11 .x6, hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide), hkeep7 .x6 (by decide) (by decide), hx6_q0, sc_slli4_eq_mul16 (by omega)]
  obtain ⟨t13, r13, hp13, hm13, hx5_13, hr13⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 (by decide)
  have hx5_alpha : t13.getReg .x5 = BitVec.ofNat 64 (m.alphaPtr c) := by
    rw [hx5_13, hr12 .x5 (by decide), hr11 .x5, hx5_rad, hx7_16sq, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.radPtr ScaleMem.alphaPtr ScaleCfg.offRad ScaleCfg.offAlpha; omega)
  obtain ⟨t14, r14, hp14, hp136, ho136, hr14⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 hscr (by decide) (hsd_p t13 17 ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hkeep7 .x9 (by decide) (by decide)).trans hs1))))))) (by decide) (by decide))
  obtain ⟨t15, r15, hp15, hm15, hx5_15, hr15⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp14) hp14 (by decide)
  have hx5_hext : t15.getReg .x5 = BitVec.ofNat 64 (m.hextPtr c) := by
    rw [hx5_15, hr14 .x5, hx5_alpha, hr14 .x7, hr13 .x7 (by decide), hx7_16sq, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.alphaPtr ScaleMem.hextPtr ScaleCfg.offAlpha ScaleCfg.offHext; omega)
  obtain ⟨t16, r16, hp16, hp144, ho144, hr16⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp15) hp15 hscr (by decide) (hsd_p t15 18 ((hr15 .x9 (by decide)).trans ((hr14 .x9).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hkeep7 .x9 (by decide) (by decide)).trans hs1))))))))) (by decide) (by decide))
  have hkeep16 : ∀ r, r ≠ .x5 → r ≠ .x7 → t16.getReg r = q0.getReg r := fun r h5 h7 =>
    (hr16 r).trans ((hr15 r h5).trans ((hr14 r).trans ((hr13 r h5).trans ((hr12 r h7).trans ((hr11 r).trans
      ((hr10 r h5).trans ((hr9 r h7).trans ((hr8 r h7).trans (hkeep7 r h5 h7)))))))))
  obtain ⟨t17, r17, hp17, hm17, hx7_17, hr17⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hp16) hp16 (by decide)
  have hx7_Lm : t17.getReg .x7 = BitVec.ofNat 64 (8 * c.L_mul) := by
    rw [hx7_17, hkeep16 .x23 (by decide) (by decide), hs7, slli3_eq_mul8' (by omega)]
  obtain ⟨t18, r18, hp18, hm18, hx5_18, hr18⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp17) hp17 (by decide)
  have hx5_aext : t18.getReg .x5 = BitVec.ofNat 64 (m.aextPtr c) := by
    rw [hx5_18, hr17 .x5 (by decide), hr16 .x5, hx5_hext, hx7_Lm, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.hextPtr ScaleMem.aextPtr ScaleCfg.offHext ScaleCfg.offAext; omega)
  obtain ⟨t19, r19, hp19, hp152, ho152, hr19⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp18) hp18 hscr (by decide) (hsd_p t18 19 ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans ((hkeep16 .x9 (by decide) (by decide)).trans hs1))) (by decide) (by decide))
  obtain ⟨t20, r20, hp20, hm20, hx5_20, hr20⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp19) hp19 (by decide)
  have hx5_prod : t20.getReg .x5 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hx5_20, hr19 .x5, hx5_aext, hr19 .x7, hr18 .x7 (by decide), hx7_Lm, bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold ScaleMem.aextPtr ScaleMem.prodPtr ScaleCfg.offAext ScaleCfg.offProd; omega)
  obtain ⟨t21, r21, hp21, hp160, ho160, hr21⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp20) hp20 hscr (by decide) (hsd_p t20 20 ((hr20 .x9 (by decide)).trans ((hr19 .x9).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans ((hkeep16 .x9 (by decide) (by decide)).trans hs1))))) (by decide) (by decide))
  have hlt64 := ctx.hm.hscr.lt_pow64; have hsw : 21 ≤ c.scratchWords := by unfold ScaleCfg.scratchWords; omega
  have r1_11 := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
  have r12_21 := (((((((((r12.thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19).thenDo r20).thenDo r21)
  refine ⟨t21, (GuardedRunsLe.of_exact (r1_11.thenDo r12_21)).mono (by omega) (by omega), by rw [hp21],
    fun r h5 h7 => (hr21 r).trans ((hr20 r h5).trans ((hr19 r).trans ((hr18 r h5).trans ((hr17 r h7).trans (hkeep16 r h5 h7))))),
    fun a ha hnot => by
      have hn : ∀ idx, 13 ≤ idx → idx < 21 → a ≠ m.scratch_ptr + 8 * idx := fun idx h1 h2 he => hnot ⟨by omega, by omega⟩
      exact (ho160 a ha (hn 20 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 a = rdW t19 a).trans
        ((ho152 a ha (hn 19 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 a = rdW t16 a).trans
          ((ho144 a ha (hn 18 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 a = rdW t14 a).trans
            ((ho136 a ha (hn 17 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm13, hm12] : rdW t13 a = rdW t11 a).trans
              ((ho128 a ha (hn 16 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8] : rdW t10 a = rdW t7 a).trans
                ((ho120 a ha (hn 15 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm6] : rdW t6 a = rdW t5 a).trans
                  ((ho112 a ha (hn 14 (by decide) (by decide))).trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3] : rdW t4 a = rdW t2 a).trans
                    ((ho104 a ha (hn 13 (by decide) (by decide))).trans (by unfold rdW MachineState.getMem; rw [hm1]))))))))))))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans ((ho144 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW t14 _).trans ((ho136 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm13, hm12] : rdW t13 _ = rdW t11 _).trans ((ho128 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8] : rdW t10 _ = rdW t7 _).trans ((ho120 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm6] : rdW t6 _ = rdW t5 _).trans ((ho112 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3] : rdW t4 _ = rdW t2 _).trans (hp104.trans hx5_num)))))))))))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans ((ho144 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW t14 _).trans ((ho136 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm13, hm12] : rdW t13 _ = rdW t11 _).trans ((ho128 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8] : rdW t10 _ = rdW t7 _).trans ((ho120 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm6] : rdW t6 _ = rdW t5 _).trans (hp112.trans hx5_quot)))))))))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans ((ho144 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW t14 _).trans ((ho136 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm13, hm12] : rdW t13 _ = rdW t11 _).trans ((ho128 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8] : rdW t10 _ = rdW t7 _).trans (hp120.trans hx5_rem)))))))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans ((ho144 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW t14 _).trans ((ho136 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm13, hm12] : rdW t13 _ = rdW t11 _).trans (hp128.trans hx5_rad)))))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans ((ho144 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW t14 _).trans (hp136.trans hx5_alpha)))))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans ((ho152 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm18, hm17] : rdW t18 _ = rdW t16 _).trans (hp144.trans hx5_hext)))),
    (ho160 _ (by omega) (by omega)).trans ((by unfold rdW MachineState.getMem; rw [hm20] : rdW t20 _ = rdW t19 _).trans (hp152.trans hx5_aext)),
    hp160.trans hx5_prod⟩

/-- Prologue Part 2 (`27..55`): fills scratch pointer table `[104..160]`, zero-extends `H` into
`hextPtr`, and sets `i = 0`, establishing `ScaleInv`. -/
theorem dualScale_prologue {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 : State}
    (ctx : ScaleCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ p : State,
      GuardedRunsLe regions image s0 p (62 + 6 * c.L_mul + 8 * c.L_Z) (62 + 6 * c.L_mul + 8 * c.L_Z) ∧
      p.pc = pcAt (base + 56) ∧ ScaleInv c m s0 p ∧ p.getReg .x24 = BitVec.ofNat 64 0 := by
  obtain ⟨q0, rq0, hpq0, hmeq0, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs11, hx6_q0, hsave_q0⟩ :=
    dualScale_prologue1 ctx hpc hx10
  obtain ⟨t21, rt21, hp21, hkeep21, hme21, hptrs21⟩ :=
    dualScale_prologue_ptrs ctx hpq0 hs1 hs3 hs7 hs11 hx6_q0
  have hsl := ctx.sl_ptrs
  have hscr : BufOk regions image m.scratch_ptr 21 true := bufTake ctx.hm.hscr (by unfold ScaleCfg.scratchWords; omega)
  have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hLm_b : c.L_mul < 2 ^ 13 := by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega
  have hlt64 := ctx.hm.hscr.lt_pow64; have hsw : 21 ≤ c.scratchWords := by unfold ScaleCfg.scratchWords; omega
  have hsd_p : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  have hp21' : t21.pc = pcAt (base + 27 + 21) := hp21
  obtain ⟨z1, rz1, hpz1, hmz1, hx10_z1, hrz1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp21') hp21' hscr.toRead (by decide) (hsd_p t21 18 ((hkeep21 .x9 (by decide) (by decide)).trans hs1) (by decide) (by decide)) (by decide)
  obtain ⟨z2, rz2, hpz2, hmz2, hx11_z2, hrz2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpz1) hpz1 (by decide)
  obtain ⟨z3, rz3, hpz3, hmz3, hx1_z3, hrz3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpz2) hpz2 (sc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hhext_buf : BufOk regions image (m.hextPtr c) c.L_mul true := ctx.hm.hscr.sub (off := c.offHext) (by unfold ScaleCfg.offHext ScaleCfg.scratchWords; omega)
  obtain ⟨z4, rz4, hpz4, hnt_z4, hmz4, hzero_z4⟩ :=
    biZero_spec (ret := base + 51) ctx.sl_zero hhext_buf (by omega) (by have := ctx.hbase; omega) hpz3
      (by rw [hx1_z3])
      ((hrz3 .x10 (by decide)).trans ((hrz2 .x10 (by decide)).trans (hx10_z1.trans hptrs21.2.2.2.2.2.1)))
      ((hrz3 .x11 (by decide)).trans (hx11_z2.trans ((hrz1 .x23 (by decide)).trans ((hkeep21 .x23 (by decide) (by decide)).trans hs7))))
  have hpz4' : z4.pc = pcAt (base + 27 + 24) := by rw [hpz4]
  have hkeep_z4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z4.getReg r = q0.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_z4 r hne.1).trans ((hrz3 r h1).trans ((hrz2 r hne.2.2.2.2).trans ((hrz1 r hne.2.2.2.1).trans (hkeep21 r hne.2.1 hne.2.2.1))))
  have hme_z4 : MemExcept s0 z4 (m.ModRange c) :=
    ((hmeq0.trans (hme21.mono fun a ⟨h1, h2⟩ => Or.inr ⟨by omega, by omega⟩)).trans
      (MemExcept.of_mem_eq (hmz3.trans (hmz2.trans hmz1)) _)).trans
      (MemExcept.of_memOnlyIn hmz4 fun a h1 h2 => Or.inr ⟨by unfold ScaleMem.hextPtr ScaleCfg.offHext at h1; omega, by unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at *; omega⟩)
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpz4') hpz4' hscr.toRead (by decide) (hsd_p z4 18 ((hkeep_z4 .x9 (by decide) (by decide)).trans hs1) (by decide) (by decide)) (by decide)
  have had64 : c1.getReg .x8 + signExtend12 (BitVec.ofNat 12 64) = BitVec.ofNat 64 (m.desc_ptr + 8 * 8) := by
    rw [hrc1 .x8 (by decide), hkeep_z4 .x8 (by decide) (by decide), hs0, show signExtend12 (BitVec.ofNat 12 64) = BitVec.ofNat 64 64 by decide, bv64_add]
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpc1) hpc1 ctx.hm.hdesc (by decide) had64 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpc3) hpc3 (sc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hLZ_m : c.L_Z ≤ c.L_mul := Nat.le_max_left _ _
  have hhext_pref : BufOk regions image (m.hextPtr c) c.L_Z true := bufTake hhext_buf hLZ_m
  have hdisj_hH : m.hextPtr c + 8 * c.L_Z ≤ m.H_ptr ∨ m.H_ptr + 8 * c.L_Z ≤ m.hextPtr c := by
    rcases ctx.hm.hdisj_sH with h | h <;> [left; right] <;> unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at * <;> omega
  have hx10_c4 : c4.getReg .x10 = BitVec.ofNat 64 (m.hextPtr c) := by
    rw [hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1]
    exact (hmz4.rdW_eq (by omega) (by left; unfold ScaleMem.hextPtr ScaleCfg.offHext; omega)).trans
      ((by unfold rdW MachineState.getMem; rw [hmz3, hmz2, hmz1] : rdW z3 _ = rdW t21 _).trans hptrs21.2.2.2.2.2.1)
  have hx11_c4 : c4.getReg .x11 = BitVec.ofNat 64 m.H_ptr := by
    rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2]
    exact (by unfold rdW MachineState.getMem; rw [hmc1] : rdW c1 _ = rdW z4 _).trans
      ((hme_z4.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases ctx.hm.hdisj_od with h | h <;> omega
        · rcases ctx.hm.hdisj_sd with h | h <;> omega)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1)
  have hx12_c4 : c4.getReg .x12 = BitVec.ofNat 64 c.L_Z :=
    (hrc4 .x12 (by decide)).trans (hx12_c3.trans ((hrc2 .x20 (by decide)).trans ((hrc1 .x20 (by decide)).trans ((hkeep_z4 .x20 (by decide) (by decide)).trans hs4))))
  obtain ⟨c5, rc5, hpc5, hnt_c5, hmc5, hcpy_c5⟩ :=
    biCopy_spec (ret := base + 55) ctx.sl_copy hhext_pref ctx.hm.hH (Or.inr hdisj_hH) (by omega) (by have := ctx.hbase; omega) hpc4
      (by rw [hx1_c4]) hx10_c4 hx11_c4 hx12_c4
  have hpc5' : c5.pc = pcAt (base + 27 + 28) := by rw [hpc5]
  obtain ⟨pf, rpf, hppf, hmpf, hx24_pf, hrpf⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpc5') hpc5' (by decide)
  rw [sext12_zero] at hx24_pf
  have hkeep_pf : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → pf.getReg r = q0.getReg r := fun r hr h1 h24 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrpf r h24).trans ((hnt_c5 r hne.1).trans ((hrc4 r h1).trans ((hrc3 r hne.2.2.2).trans
      ((hrc2 r hne.2.2.1).trans ((hrc1 r hne.2.1).trans (hkeep_z4 r hr h1))))))
  have hme_pf : MemExcept s0 pf (m.ModRange c) :=
    ((hme_z4.trans (MemExcept.of_mem_eq (hmc4.trans (hmc3.trans (hmc2.trans hmc1))) _)).trans
      (MemExcept.of_memOnlyIn hmc5 fun a h1 h2 => Or.inr ⟨by unfold ScaleMem.hextPtr ScaleCfg.offHext at h1; omega, by unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at *; omega⟩)).trans
      (MemExcept.of_mem_eq hmpf _)
  have hhdr_pf : ∀ idx < 21, rdW pf (m.scratch_ptr + 8 * idx) = rdW t21 (m.scratch_ptr + 8 * idx) := fun idx hi => by
    have h1 : rdW pf (m.scratch_ptr + 8 * idx) = rdW c5 (m.scratch_ptr + 8 * idx) := by unfold rdW MachineState.getMem; rw [hmpf]
    have h2 : rdW c5 (m.scratch_ptr + 8 * idx) = rdW c4 (m.scratch_ptr + 8 * idx) := hmc5.rdW_eq (by omega) (by left; unfold ScaleMem.hextPtr ScaleCfg.offHext; omega)
    have h3 : rdW c4 (m.scratch_ptr + 8 * idx) = rdW z4 (m.scratch_ptr + 8 * idx) := by unfold rdW MachineState.getMem; rw [hmc4, hmc3, hmc2, hmc1]
    have h4 : rdW z4 (m.scratch_ptr + 8 * idx) = rdW z3 (m.scratch_ptr + 8 * idx) := hmz4.rdW_eq (by omega) (by left; unfold ScaleMem.hextPtr ScaleCfg.offHext; omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans (by unfold rdW MachineState.getMem; rw [hmz3, hmz2, hmz1]))))
  have hsave_pf : ∀ idx < 13, rdW pf (m.scratch_ptr + 8 * idx) = rdW q0 (m.scratch_ptr + 8 * idx) := fun idx hi =>
    (hhdr_pf idx (by omega)).trans (hme21.rdW_eq (by omega) (by rintro ⟨h1, _⟩; omega))
  have hhext_pf : getU pf (m.hextPtr c) c.L_mul = getU s0 m.H_ptr c.L_Z := by
    rw [getU_split_at pf (m.hextPtr c) c.L_mul c.L_Z hLZ_m]
    have hlo : getU pf (m.hextPtr c) c.L_Z = getU s0 m.H_ptr c.L_Z := getU_congr_ptr fun j hj =>
      ((by unfold rdW MachineState.getMem; rw [hmpf] : rdW pf _ = rdW c5 _).trans (hcpy_c5 j hj)).trans
        ((by unfold rdW MachineState.getMem; rw [hmc4, hmc3, hmc2, hmc1] : rdW c4 _ = rdW z4 _).trans
          (hme_z4.rdW_eq (by have := ctx.hm.hH.lt_pow64; omega) (by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rcases ctx.hm.hdisj_oH with h | h <;> omega
            · rcases ctx.hm.hdisj_sH with h | h <;> omega)))
    have hhi : getU pf (m.hextPtr c + 8 * c.L_Z) (c.L_mul - c.L_Z) = 0 := by
      unfold getU; refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      have hrw : rdW pf (m.hextPtr c + 8 * c.L_Z + 8 * j) = 0#64 := by
        rw [show m.hextPtr c + 8 * c.L_Z + 8 * j = m.hextPtr c + 8 * (c.L_Z + j) by omega]
        exact ((by unfold rdW MachineState.getMem; rw [hmpf] : rdW pf _ = rdW c5 _).trans
          (hmc5.rdW_eq (by unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at *; omega) (by right; omega))).trans
          ((by unfold rdW MachineState.getMem; rw [hmc4, hmc3, hmc2, hmc1] : rdW c4 _ = rdW z4 _).trans
            ((getU_eq_zero_iff z4 (m.hextPtr c) c.L_mul).mp hzero_z4 (c.L_Z + j) (by omega)))
      rw [hrw, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    rw [hlo, hhi, Nat.zero_mul, Nat.add_zero]
  have hrun := ((((((rq0.thenDo rt21).thenDo (GuardedRunsLe.of_exact ((rz1.thenDo rz2).thenDo rz3))).thenDo rz4).thenDo
    (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo rc5).thenDo (GuardedRunsLe.of_exact rpf))
  refine ⟨pf, hrun.mono (by omega) (by omega), by rw [hppf],
    ⟨hme_pf, (hkeep_pf .x8 (by decide) (by decide) (by decide)).trans hs0,
     (hkeep_pf .x9 (by decide) (by decide) (by decide)).trans hs1,
     (hkeep_pf .x18 (by decide) (by decide) (by decide)).trans hs2,
     (hkeep_pf .x19 (by decide) (by decide) (by decide)).trans hs3,
     (hkeep_pf .x20 (by decide) (by decide) (by decide)).trans hs4,
     (hkeep_pf .x21 (by decide) (by decide) (by decide)).trans hs5,
     (hkeep_pf .x22 (by decide) (by decide) (by decide)).trans hs6,
     (hkeep_pf .x23 (by decide) (by decide) (by decide)).trans hs7,
     (hkeep_pf .x27 (by decide) (by decide) (by decide)).trans hs11,
     ⟨(hsave_pf 0 (by decide)).trans hsave_q0.1, (hsave_pf 1 (by decide)).trans hsave_q0.2.1,
      (hsave_pf 2 (by decide)).trans hsave_q0.2.2.1, (hsave_pf 3 (by decide)).trans hsave_q0.2.2.2.1,
      (hsave_pf 4 (by decide)).trans hsave_q0.2.2.2.2.1, (hsave_pf 5 (by decide)).trans hsave_q0.2.2.2.2.2.1,
      (hsave_pf 6 (by decide)).trans hsave_q0.2.2.2.2.2.2.1, (hsave_pf 7 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.1,
      (hsave_pf 8 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.2.1, (hsave_pf 9 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.2.2.1,
      (hsave_pf 10 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.2.2.2.1, (hsave_pf 11 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsave_pf 12 (by decide)).trans hsave_q0.2.2.2.2.2.2.2.2.2.2.2.2⟩,
     ⟨(hhdr_pf 13 (by decide)).trans hptrs21.1, (hhdr_pf 14 (by decide)).trans hptrs21.2.1,
      (hhdr_pf 15 (by decide)).trans hptrs21.2.2.1, (hhdr_pf 16 (by decide)).trans hptrs21.2.2.2.1,
      (hhdr_pf 17 (by decide)).trans hptrs21.2.2.2.2.1, (hhdr_pf 18 (by decide)).trans hptrs21.2.2.2.2.2.1,
      (hhdr_pf 19 (by decide)).trans hptrs21.2.2.2.2.2.2.1, (hhdr_pf 20 (by decide)).trans hptrs21.2.2.2.2.2.2.2⟩,
     hhext_pf⟩, hx24_pf⟩

end Compressor.Dual
