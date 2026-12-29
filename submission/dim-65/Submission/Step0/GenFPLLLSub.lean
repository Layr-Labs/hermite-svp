import Submission.Step0.GenFPChol

/-!
# Relocatable Fixed-Point LLL Building Blocks (`GenFPLLLSub`)

100% relocatable RV64IM subroutines for `GenFPLLL` over `SliceAt`, `Step0LeafBases`, and `Step0Mem`,
preserving ALL `IsCalleeSaved` registers, zero hardcoded PCs, zero bare `by simp`:
1. **`fpSwapRowsCode` (31 instrs, pure leaf):**
   Swaps row `i - 1 ↔ i` of `B` (`OFF_PB0`, `4 * k` words) and, when `trackPsi ≠ 0`,
   swaps `psi[i - 1] ↔ psi[i]` (`OFF_PSI_ARR`, `4` words).
2. **`fpStoreRowCode` (35 instrs):**
   Stores `MU[i, j] := trunc_7(MU_row[j])` for `0 ≤ j < i` and `D[i] := R_row[i]` (`14` limbs).
3. **`fpLovaszTestCode` (65 instrs):**
   Evaluates the exact `0.99-LLL` fixed-point Lovász condition
   `100 * (R_row[i] + ((MU_row[i-1]^2 / 2^384) * D[i-1]) / 2^384) < 99 * D[i-1]`,
   returning `a0 = 1#64` (swap) or `0#64` (pass).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Local Relocatable Helpers
-- =====================================================================

private theorem lll_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem lll_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem lll_cs_notTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lll_cs_mulPres {r : Reg} (h : IsCalleeSaved r) : MulPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bv64_mul {a b : Nat} :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

theorem getU_congr_ptr {s s' : State} {p1 p2 L : Nat}
    (h : ∀ i, i < L → rdW s' (p1 + 8 * i) = rdW s (p2 + 8 * i)) :
    getU s' p1 L = getU s p2 L := by
  unfold getU; exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem getS_congr_ptr {s s' : State} {p1 p2 L : Nat}
    (h : ∀ i, i < L → rdW s' (p1 + 8 * i) = rdW s (p2 + 8 * i)) :
    getS s' p1 L = getS s p2 L := by
  unfold getS; rw [getU_congr_ptr h]

private theorem lll_lui_001 : ((BitVec.ofNat 20 0x001).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide
private theorem lll_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem lll_lui_055 : ((BitVec.ofNat 20 0x055).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_R_ROW := by decide
private theorem lll_lui_057 : ((BitVec.ofNat 20 0x057).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU_ROW := by decide
private theorem lll_lui_059 : ((BitVec.ofNat 20 0x059).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU := by decide
private theorem lui_val_0B0' : ((BitVec.ofNat 20 0x0B0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide
private theorem lui_val_464 : ((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_P_LIMBS := by decide

-- =====================================================================
-- Section 1: Pure Leaf `fpSwapRowsCode` (31 instrs)
-- =====================================================================

/-- Modified region of `fpSwapRowsCode`: rows `i-1, i` of `B`, plus `psi[i-1], psi[i]` if `trackPsi ≠ 0`. -/
def SwapRowsMod (sb k i trackPsi a : Nat) : Prop :=
  (bEntryAddr sb k (i - 1) 0 ≤ a ∧ a < bEntryAddr sb k (i - 1) 0 + 32 * k) ∨
  (bEntryAddr sb k i 0 ≤ a ∧ a < bEntryAddr sb k i 0 + 32 * k) ∨
  (trackPsi ≠ 0 ∧ (psiEntryAddr sb (i - 1) ≤ a ∧ a < psiEntryAddr sb (i - 1) + 32 ∨
                   psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32))

/-- Pure leaf row-swap routine (31 instrs): swaps `B[i-1][0..k-1] ↔ B[i][0..k-1]` (`4*k` words),
and if `a3 (trackPsi) ≠ 0`, swaps `psi[i-1] ↔ psi[i]` (`4` words).
Args: `x10 = sb`, `x11 = k`, `x12 = i` (`1 ≤ i < 65`), `x13 = trackPsi`, `x1 = pcAt ret`.
Preserves ALL `IsCalleeSaved`! -/
def fpSwapRowsCode : List Instruction :=
  -- Compute pA = bEntryAddr sb k (i-1) 0 in x5, pB = bEntryAddr sb k i 0 in x6, count = 4*k in x7 (0..8)
  [ .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))  -- 0:  i - 1
  , .base (.MUL  .x5  .x5  .x11)                    -- 1:  (i - 1) * k
  , .base (.SLLI .x5  .x5  (5 : BitVec 6))          -- 2:  32 * (i - 1) * k
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x001))      -- 3:  OFF_PB0
  , .base (.ADD  .x6  .x10 .x6)                     -- 4:  sb + OFF_PB0
  , .base (.ADD  .x5  .x6  .x5)                     -- 5:  pA = bEntryAddr sb k (i-1) 0
  , .base (.SLLI .x7  .x11 (5 : BitVec 6))          -- 6:  stride = 32 * k
  , .base (.ADD  .x6  .x5  .x7)                     -- 7:  pB = pA + 32*k = bEntryAddr sb k i 0
  , .base (.SLLI .x7  .x11 (2 : BitVec 6))          -- 8:  n = 4 * k
  -- Swap loop for B rows (9..17): while n != 0 swap *pA, *pB
  , .base (.BEQ  .x7  .x0  (relBranchOff 9 18))     -- 9:  if n == 0 goto 18
  , .base (.LD   .x28 .x5  (0 : BitVec 12))         -- 10: a = *pA
  , .base (.LD   .x29 .x6  (0 : BitVec 12))         -- 11: b = *pB
  , .base (.SD   .x5  .x29 (0 : BitVec 12))         -- 12: *pA = b
  , .base (.SD   .x6  .x28 (0 : BitVec 12))         -- 13: *pB = a
  , .base (.ADDI .x5  .x5  (8 : BitVec 12))         -- 14: pA += 8
  , .base (.ADDI .x6  .x6  (8 : BitVec 12))         -- 15: pB += 8
  , .base (.ADDI .x7  .x7  (BitVec.ofInt 12 (-1)))  -- 16: n -= 1
  , .base (.JAL  .x0  (relJalOff 17 9))             -- 17: goto 9
  -- Optional psi swap (18..30)
  , .base (.BEQ  .x13 .x0  (relBranchOff 18 30))    -- 18: if trackPsi == 0 goto 30
  , .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))  -- 19: i - 1
  , .base (.SLLI .x5  .x5  (5 : BitVec 6))          -- 20: 32 * (i - 1)
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x464))      -- 21: 0x464000
  , .base (.ADD  .x6  .x10 .x6)                     -- 22: sb + 0x464000
  , .base (.ADDI .x6  .x6  (32 : BitVec 12))        -- 23: sb + OFF_PSI_ARR
  , .base (.ADD  .x5  .x6  .x5)                     -- 24: pA = psiEntryAddr sb (i - 1)
  , .base (.ADDI .x6  .x5  (32 : BitVec 12))        -- 25: pB = psiEntryAddr sb i
  , .base (.ADDI .x7  .x0  (4 : BitVec 12))         -- 26: n = 4
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))         -- 27: trackPsi = 0 (so next exit skips psi!)
  , .base (.JAL  .x0  (relJalOff 28 9))             -- 28: reuse swap loop at 9!
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))         -- 29: nop (unused padding)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))         -- 30: ret
  ]

theorem fpSwapRowsCode_len : fpSwapRowsCode.length = 31 := rfl

private theorem slli5_eq_mul32 {n : Nat} (hn : 32 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (5 : BitVec 6).toNat = 5 by decide,
      bv64_toNat_eq (by omega), bv64_toNat_eq hn, Nat.shiftLeft_eq]
  have : 2 ^ 5 = 32 := by decide
  rw [this, Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem slli2_eq_mul4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (2 : BitVec 6).toNat = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (2 : BitVec 6).toNat = 2 by decide,
      bv64_toNat_eq (by omega), bv64_toNat_eq hn, Nat.shiftLeft_eq]
  have : 2 ^ 2 = 4 := by decide
  rw [this, Nat.mul_comm, Nat.mod_eq_of_lt hn]

/-- Reusable exact swap-loop lemma for lines `9..17` (exiting to `18`). -/
private theorem swap_loop_spec {regions : MemoryRegions} {image : Image}
    {base pA pB n : Nat} {s0 : State}
    (hslice : SliceAt image base fpSwapRowsCode)
    (hA : BufOk regions image pA n true) (hB : BufOk regions image pB n true)
    (hdisj : pA + 8 * n ≤ pB ∨ pB + 8 * n ≤ pA)
    (hn : n < 2 ^ 56)
    (hpc : s0.pc = pcAt (base + 9))
    (hx5 : s0.getReg .x5 = BitVec.ofNat 64 pA)
    (hx6 : s0.getReg .x6 = BitVec.ofNat 64 pB)
    (hx7 : s0.getReg .x7 = BitVec.ofNat 64 n) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (9 * n + 1) (9 * n + 1) ∧
      sf.pc = pcAt (base + 18) ∧
      (∀ t < n, rdW sf (pA + 8 * t) = rdW s0 (pB + 8 * t) ∧
                rdW sf (pB + 8 * t) = rdW s0 (pA + 8 * t)) ∧
      MemExcept s0 sf (fun a => (pA ≤ a ∧ a < pA + 8 * n) ∨ (pB ≤ a ∧ a < pB + 8 * n)) ∧
      (∀ r, IsNotTemp r → sf.getReg r = s0.getReg r) := by
  have hA_lt := hA.lt_pow64
  have hB_lt := hB.lt_pow64
  have hinv : ∀ k ≤ n, ∃ sk : State, GuardedRunsLe regions image s0 sk (9 * k) (9 * k) ∧
      sk.pc = pcAt (base + 9) ∧
      sk.getReg .x5 = BitVec.ofNat 64 (pA + 8 * k) ∧
      sk.getReg .x6 = BitVec.ofNat 64 (pB + 8 * k) ∧
      sk.getReg .x7 = BitVec.ofNat 64 (n - k) ∧
      (∀ t < k, rdW sk (pA + 8 * t) = rdW s0 (pB + 8 * t) ∧
                rdW sk (pB + 8 * t) = rdW s0 (pA + 8 * t)) ∧
      MemExcept s0 sk (fun a => (pA ≤ a ∧ a < pA + 8 * k) ∨ (pB ≤ a ∧ a < pB + 8 * k)) ∧
      (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s0, GuardedRunsLe.zero _ _ _, hpc,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hx5,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hx6,
        by simpa only [Nat.sub_zero] using hx7,
        fun _ ht => absurd ht (Nat.not_lt_zero _),
        MemExcept.refl _ _, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, hx6k, hx7k, hswk, hmek, hregk⟩ := ih (by omega)
      have hne0 : sk.getReg .x7 ≠ sk.getReg .x0 := by
        rw [hx7k, getReg_x0]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpck) hpck hne0
      have ha_k : t1.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pA + 8 * k) := by
        rw [hrt1 .x5, hx5k, sext12_zero, BitVec.add_zero]
      obtain ⟨t2, rt2, hpct2, hmt2, hx28_2, hrt2⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct1) hpct1
          hA.toRead (by omega) ha_k (by decide)
      have hb_k : t2.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pB + 8 * k) := by
        rw [hrt2 .x6 (by decide), hrt1 .x6, hx6k, sext12_zero, BitVec.add_zero]
      obtain ⟨t3, rt3, hpct3, hmt3, hx29_3, hrt3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct2) hpct2
          hB.toRead (by omega) hb_k (by decide)
      have ha_3 : t3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pA + 8 * k) := by
        rw [hrt3 .x5 (by decide), hrt2 .x5 (by decide), ha_k]
      obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct3) hpct3
          hA (by omega) ha_3
      have hb_4 : t4.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pB + 8 * k) := by
        rw [hrt4 .x6, hrt3 .x6 (by decide), hb_k]
      obtain ⟨t5, rt5, hpct5, hwr5, hfr5, hrt5⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct4) hpct4
          hB (by omega) hb_4
      obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
        step_addi_nat_ex (regions := regions) (off := 8) (fetch_of_slice hslice (k := 14) (by decide) hpct5) hpct5
          (by decide) (by rw [hrt5 .x5, hrt4 .x5, hrt3 .x5 (by decide), hrt2 .x5 (by decide), hrt1 .x5, hx5k]) (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx6_7, hrt7⟩ :=
        step_addi_nat_ex (regions := regions) (off := 8) (fetch_of_slice hslice (k := 15) (by decide) hpct6) hpct6
          (by decide) (by rw [hrt6 .x6 (by decide), hrt5 .x6, hrt4 .x6, hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6, hx6k]) (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hx7_8, hrt8⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct7) hpct7 (by decide)
      obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct8) hpct8
          (lll_pcAt_jl base (by omega) (by decide) (by decide))
      have hm_3k : t3.mem = sk.mem := hmt3.trans (hmt2.trans hmt1)
      have hm_95 : t9.mem = t5.mem := hmt9.trans (hmt8.trans (hmt7.trans hmt6))
      have hvalA : t4.getReg .x28 = rdW s0 (pA + 8 * k) := by
        rw [hrt4 .x28, hrt3 .x28 (by decide), hx28_2]
        have : rdW t1 (pA + 8 * k) = rdW sk (pA + 8 * k) := by unfold rdW MachineState.getMem; rw [hmt1]
        rw [this]; exact hmek (pA + 8 * k) (by omega) (by rcases hdisj with h | h <;> omega)
      have hvalB : t3.getReg .x29 = rdW s0 (pB + 8 * k) := by
        rw [hx29_3]
        have : rdW t2 (pB + 8 * k) = rdW sk (pB + 8 * k) := by unfold rdW MachineState.getMem; rw [hmt2, hmt1]
        rw [this]; exact hmek (pB + 8 * k) (by omega) (by rcases hdisj with h | h <;> omega)
      have hrd_t9 : ∀ a, a < 2 ^ 64 →
          a ≠ pA + 8 * k → a ≠ pB + 8 * k → rdW t9 a = rdW sk a := fun a ha hna hnb => by
        have : rdW t9 a = rdW t5 a := by unfold rdW MachineState.getMem; rw [hm_95]
        rw [this, hfr5 a ha hnb, hfr4 a ha hna]; unfold rdW MachineState.getMem; rw [hm_3k]
      have hsw_k : rdW t9 (pA + 8 * k) = rdW s0 (pB + 8 * k) ∧
                   rdW t9 (pB + 8 * k) = rdW s0 (pA + 8 * k) := by
        have h95 : ∀ a, rdW t9 a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm_95]
        constructor
        · rw [h95, hfr5 _ (by omega) (by rcases hdisj with h | h <;> omega), hwr4, hvalB]
        · rw [h95, hwr5, hvalA]
      have rstep := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9
      refine ⟨t9, (rk.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega),
        hpct9,
        by rw [hrt9 .x5, hrt8 .x5 (by decide), hrt7 .x5 (by decide), hx5_6, show pA + 8 * k + 8 = pA + 8 * (k + 1) by omega],
        by rw [hrt9 .x6, hrt8 .x6 (by decide), hx6_7, show pB + 8 * k + 8 = pB + 8 * (k + 1) by omega],
        by rw [hrt9 .x7, hx7_8, hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7, hrt4 .x7,
               hrt3 .x7 (by decide), hrt2 .x7 (by decide), hrt1 .x7, hx7k]
           simpa only [show n - k - 1 = n - (k + 1) by omega] using bv64_sub_one (a := n - k) (by omega) (by omega),
        fun t ht => if htk : t = k then htk ▸ hsw_k else by
          rw [hrd_t9 (pA + 8 * t) (by omega) (by omega) (by rcases hdisj with h | h <;> omega),
              hrd_t9 (pB + 8 * t) (by omega) (by rcases hdisj with h | h <;> omega) (by omega)]
          exact hswk t (by omega),
        fun a ha hnot => by
          rw [hrd_t9 a ha (by omega) (by omega)]
          exact hmek a ha (by omega),
        fun r hr => (hrt9 r).trans ((hrt8 r hr.2.2.1).trans ((hrt7 r hr.2.1).trans ((hrt6 r hr.1).trans
          ((hrt5 r).trans ((hrt4 r).trans ((hrt3 r hr.2.2.2.2.1).trans ((hrt2 r hr.2.2.2.1).trans
            ((hrt1 r).trans (hregk r hr)))))))))⟩
  obtain ⟨sn, rn, hpcn, _, _, hx7n, hswn, hmen, hregn⟩ := hinv n le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcn) hpcn
      (by rw [hx7n, Nat.sub_self, getReg_x0])
      (lll_pcAt_br base (by omega) (by decide) (by decide))
  refine ⟨sf, (rn.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega), hpcf,
    fun t ht => by
      have : ∀ a, rdW sf a = rdW sn a := fun a => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, this]; exact hswn t ht,
    fun a ha hnot => by
      have : rdW sf a = rdW sn a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmen a ha hnot,
    fun r hr => (hrf r).trans (hregn r hr)⟩

/-- Complete relocatable specification of `fpSwapRowsCode` (31 instrs, pure leaf). -/
theorem fpSwapRows_spec {regions : MemoryRegions} {image : Image}
    {base sb k i trackPsi ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpSwapRowsCode)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi1 : 1 ≤ i) (hi65 : i < 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 i)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 trackPsi)
    (htp : trackPsi ≤ 1) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (36 * k + 65) (36 * k + 65) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SwapRowsMod sb k i trackPsi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, getS sf (bEntryAddr sb k (i - 1) c) 4 = getS s0 (bEntryAddr sb k i c) 4 ∧
                getS sf (bEntryAddr sb k i c) 4 = getS s0 (bEntryAddr sb k (i - 1) c) 4) ∧
      (trackPsi ≠ 0 →
        getU sf (psiEntryAddr sb (i - 1)) 4 = getU s0 (psiEntryAddr sb i) 4 ∧
        getU sf (psiEntryAddr sb i) 4 = getU s0 (psiEntryAddr sb (i - 1)) 4) := by
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  -- 0..8: compute pA, pB, n = 4*k
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  have hreg9 : ∀ r, IsNotTemp r → s9.getReg r = s0.getReg r := fun r hr =>
    (hr9 r hr.2.2.1).trans ((hr8 r hr.2.1).trans ((hr7 r hr.2.2.1).trans ((hr6 r hr.1).trans
      ((hr5 r hr.2.1).trans ((hr4 r hr.2.1).trans ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r hr.1))))))))
  have hm9_0 : s9.mem = s0.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have h5_1 : s1.getReg .x5 = BitVec.ofNat 64 (i - 1) := by rw [hx5_1, hx12]; exact bv64_sub_one hi1 (by omega)
  have h5_2 : s2.getReg .x5 = BitVec.ofNat 64 ((i - 1) * k) := by
    rw [hx5_2, h5_1, hr1 .x11 (by decide), hx11]; exact bv64_mul
  have h5_3 : s3.getReg .x5 = BitVec.ofNat 64 (32 * ((i - 1) * k)) := by
    rw [hx5_3, h5_2]; have : (i - 1) * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65; exact slli5_eq_mul32 (by omega)
  have h6_5 : s5.getReg .x6 = BitVec.ofNat 64 (sb + OFF_PB0) := by
    rw [hx6_5, hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
        hx10, hx6_4, lll_lui_001, bv64_add]
  have h5_6 : s6.getReg .x5 = BitVec.ofNat 64 (bEntryAddr sb k (i - 1) 0) := by
    rw [hx5_6, h6_5, hr5 .x5 (by decide), hr4 .x5 (by decide), h5_3, bv64_add]
    unfold bEntryAddr; congr 1; try omega
  have h7_7 : s7.getReg .x7 = BitVec.ofNat 64 (32 * k) := by
    rw [hx7_7, hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide),
        hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]; exact slli5_eq_mul32 (by omega)
  have h6_8 : s8.getReg .x6 = BitVec.ofNat 64 (bEntryAddr sb k i 0) := by
    rw [hx6_8, hr7 .x5 (by decide), h5_6, h7_7, bv64_add]
    unfold bEntryAddr; congr 1
    have : (i - 1) * k + k = i * k := by cases i with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have h7_9 : s9.getReg .x7 = BitVec.ofNat 64 (4 * k) := by
    rw [hx7_9, hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
    exact slli2_eq_mul4 (by omega)
  have hrowA : BufOk regions image (bEntryAddr sb k (i - 1) 0) (4 * k) true := by
    have hmul : (i - 1) * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
    have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * ((i - 1) * k)) (words := 4 * k)
      (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_PB0 + 32 * ((i - 1) * k)) = bEntryAddr sb k (i - 1) 0 by unfold bEntryAddr; omega] at h
  have hrowB : BufOk regions image (bEntryAddr sb k i 0) (4 * k) true := by
    have hmul : i * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
    have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (i * k)) (words := 4 * k)
      (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_PB0 + 32 * (i * k)) = bEntryAddr sb k i 0 by unfold bEntryAddr; omega] at h
  have hdisj_AB : bEntryAddr sb k (i - 1) 0 + 8 * (4 * k) ≤ bEntryAddr sb k i 0 ∨
      bEntryAddr sb k i 0 + 8 * (4 * k) ≤ bEntryAddr sb k (i - 1) 0 := by
    left; unfold bEntryAddr
    have : (i - 1) * k + k = i * k := by cases i with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  obtain ⟨s18, rswB, hpc18, hswB, hme18, hreg18⟩ :=
    swap_loop_spec hslice hrowA hrowB hdisj_AB (by omega) hpc9
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans h5_6)))
      ((hr9 .x6 (by decide)).trans h6_8) h7_9
  have rpre := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hswB_getS : ∀ c < k,
      getS s18 (bEntryAddr sb k (i - 1) c) 4 = getS s0 (bEntryAddr sb k i c) 4 ∧
      getS s18 (bEntryAddr sb k i c) 4 = getS s0 (bEntryAddr sb k (i - 1) c) 4 := fun c hc => by
    have haddr : ∀ r t, bEntryAddr sb k r c + 8 * t = bEntryAddr sb k r 0 + 8 * (4 * c + t) := fun r t => by
      unfold bEntryAddr; omega
    constructor
    · exact getS_congr_ptr fun t ht => by
        rw [haddr (i - 1) t, haddr i t, (hswB (4 * c + t) (by omega)).1]
        unfold rdW MachineState.getMem; rw [hm9_0]
    · exact getS_congr_ptr fun t ht => by
        rw [haddr i t, haddr (i - 1) t, (hswB (4 * c + t) (by omega)).2]
        unfold rdW MachineState.getMem; rw [hm9_0]
  by_cases htp0 : trackPsi = 0
  · obtain ⟨s30, r30, hpc30, hm30, hr30⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc18) hpc18
        (by rw [hreg18 .x13 (by decide), hreg9 .x13 (by decide), hx13, htp0, getReg_x0])
        (lll_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc30) hpc30
        (by rw [hr30 .x1, hreg18 .x1 (by decide), hreg9 .x1 (by decide), hra]) hret
    have hm_f18 : sf.mem = s18.mem := hmf.trans hm30
    refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rswB).thenDo (GuardedRunsLe.of_exact (r30.thenDo rf)) |>.mono (by omega) (by omega),
      hpcf,
      fun a ha hnot => by
        have : rdW sf a = rdW s18 a := by unfold rdW MachineState.getMem; rw [hm_f18]
        rw [this, hme18 a ha (by unfold SwapRowsMod at hnot; omega)]
        unfold rdW MachineState.getMem; rw [hm9_0],
      fun r hcs => (hrf r).trans ((hr30 r).trans ((hreg18 r (lll_cs_notTemp hcs)).trans (hreg9 r (lll_cs_notTemp hcs)))),
      fun c hc => by
        have h1 : ∀ a, getS sf a 4 = getS s18 a 4 := fun a => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_f18]
        rw [h1, h1]; exact hswB_getS c hc,
      fun hne => absurd htp0 hne⟩
  · have hne0 : s18.getReg .x13 ≠ s18.getReg .x0 := by
      rw [hreg18 .x13 (by decide), hreg9 .x13 (by decide), hx13, getReg_x0]; intro h
      have h1 := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
    obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc18) hpc18 hne0
    obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpcp2) hpcp2 (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx6_p4, hrp4⟩ :=
      step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpcp3) hpcp3 (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx6_p5, hrp5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcp4) hpcp4 (by decide)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx6_p6, hrp6⟩ :=
      step_addi_nat_ex (regions := regions) (a := sb + OFF_P_LIMBS) (off := 32) (fetch_of_slice hslice (k := 23) (by decide) hpcp5) hpcp5
        (by decide)
        (by rw [hx6_p5, hrp4 .x10 (by decide), hrp3 .x10 (by decide), hrp2 .x10 (by decide), hrp1 .x10,
                hreg18 .x10 (by decide), hreg9 .x10 (by decide), hx10, hx6_p4, lui_val_464, bv64_add])
        (by decide)
    obtain ⟨p7, rp7, hpcp7, hmp7, hx5_p7, hrp7⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcp6) hpcp6 (by decide)
    have h5_p7 : p7.getReg .x5 = BitVec.ofNat 64 (psiEntryAddr sb (i - 1)) := by
      have h5_p2 : p2.getReg .x5 = BitVec.ofNat 64 (i - 1) := by
        rw [hx5_p2, hrp1 .x12, hreg18 .x12 (by decide), hreg9 .x12 (by decide), hx12]; exact bv64_sub_one hi1 (by omega)
      have h5_p3 : p3.getReg .x5 = BitVec.ofNat 64 (32 * (i - 1)) := by
        rw [hx5_p3, h5_p2]; exact slli5_eq_mul32 (by omega)
      rw [hx5_p7, hx6_p6, hrp6 .x5 (by decide), hrp5 .x5 (by decide), hrp4 .x5 (by decide), h5_p3, bv64_add]
      unfold psiEntryAddr OFF_P_LIMBS OFF_PSI_ARR; congr 1; try omega
    obtain ⟨p8, rp8, hpcp8, hmp8, hx6_p8, hrp8⟩ :=
      step_addi_nat_ex (regions := regions) (off := 32) (fetch_of_slice hslice (k := 25) (by decide) hpcp7) hpcp7
        (by decide) h5_p7 (by decide)
    obtain ⟨p9, rp9, hpcp9, hmp9, hx7_p9, hrp9⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcp8) hpcp8 (by decide)
    obtain ⟨p10, rp10, hpcp10, hmp10, hx13_p10, hrp10⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpcp9) hpcp9 (by decide)
    obtain ⟨p11, rp11, hpcp11, hmp11, hrp11⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpcp10) hpcp10
        (lll_pcAt_jl base (by omega) (by decide) (by decide))
    have hmp_18 : p11.mem = s18.mem :=
      hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans
        (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))))))
    have hreg_p11 : ∀ r, IsCalleeSaved r → p11.getReg r = s0.getReg r := fun r hcs => by
      have hnt := lll_cs_notTemp hcs
      have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrp11 r).trans ((hrp10 r h13).trans ((hrp9 r hnt.2.2.1).trans ((hrp8 r hnt.2.1).trans
        ((hrp7 r hnt.1).trans ((hrp6 r hnt.2.1).trans ((hrp5 r hnt.2.1).trans ((hrp4 r hnt.2.1).trans
          ((hrp3 r hnt.1).trans ((hrp2 r hnt.1).trans ((hrp1 r).trans
            ((hreg18 r hnt).trans (hreg9 r hnt))))))))))))
    have hpsiA : BufOk regions image (psiEntryAddr sb (i - 1)) 4 true := mem.psiEntry_ok (by omega)
    have hpsiB : BufOk regions image (psiEntryAddr sb i) 4 true := mem.psiEntry_ok hi65
    have hdisj_psi : psiEntryAddr sb (i - 1) + 8 * 4 ≤ psiEntryAddr sb i ∨
        psiEntryAddr sb i + 8 * 4 ≤ psiEntryAddr sb (i - 1) := by left; unfold psiEntryAddr; omega
    obtain ⟨s18', rswP, hpc18', hswP, hme18', hreg18'⟩ :=
      swap_loop_spec hslice hpsiA hpsiB hdisj_psi (by decide) hpcp11
        ((hrp11 .x5).trans ((hrp10 .x5 (by decide)).trans ((hrp9 .x5 (by decide)).trans ((hrp8 .x5 (by decide)).trans h5_p7))))
        (by rw [hrp11 .x6, hrp10 .x6 (by decide), hrp9 .x6 (by decide), hx6_p8]; unfold psiEntryAddr; congr 1; omega)
        (by rw [hrp11 .x7, hrp10 .x7 (by decide), hx7_p9]; decide)
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc18') hpc18'
        (by rw [hreg18' .x13 (by decide), hrp11 .x13, hx13_p10, sext12_zero, getReg_x0])
        (lll_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc30) hpc30
        (by rw [hr30 .x1, hreg18' .x1 (by decide), hreg_p11 .x1 (by decide), hra]) hret
    have hm_f18' : sf.mem = s18'.mem := hmf.trans hm30
    have rmid := (((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11
    have rtot := ((((GuardedRunsLe.of_exact rpre).thenDo rswB).thenDo (GuardedRunsLe.of_exact rmid)).thenDo rswP).thenDo (GuardedRunsLe.of_exact (r30.thenDo rf))
    have hB_psi_disj : ∀ a, (bEntryAddr sb k (i - 1) 0 ≤ a ∧ a < bEntryAddr sb k (i - 1) 0 + 32 * k ∨
        bEntryAddr sb k i 0 ≤ a ∧ a < bEntryAddr sb k i 0 + 32 * k) →
        ¬((psiEntryAddr sb (i - 1) ≤ a ∧ a < psiEntryAddr sb (i - 1) + 32) ∨
          (psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)) := fun a hB => by
      unfold bEntryAddr psiEntryAddr OFF_PB0 OFF_PSI_ARR at *
      have h1 : (i - 1) * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
      have h2 : i * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
      omega
    refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
      fun a ha hnot => by
        have : rdW sf a = rdW s18' a := by unfold rdW MachineState.getMem; rw [hm_f18']
        rw [this, hme18' a ha (by unfold SwapRowsMod at hnot; tauto)]
        have : rdW p11 a = rdW s18 a := by unfold rdW MachineState.getMem; rw [hmp_18]
        rw [this, hme18 a ha (by unfold SwapRowsMod at hnot; omega)]
        unfold rdW MachineState.getMem; rw [hm9_0],
      fun r hcs => (hrf r).trans ((hr30 r).trans ((hreg18' r (lll_cs_notTemp hcs)).trans (hreg_p11 r hcs))),
      fun c hc => by
        have hpres : ∀ r, r = i - 1 ∨ r = i → getS sf (bEntryAddr sb k r c) 4 = getS s18 (bEntryAddr sb k r c) 4 := fun r hr =>
          getS_congr fun t ht => by
            have : rdW sf (bEntryAddr sb k r c + 8 * t) = rdW s18' (bEntryAddr sb k r c + 8 * t) := by
              unfold rdW MachineState.getMem; rw [hm_f18']
            have hmul_rk : r * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
            rw [this, hme18' _ (by unfold bEntryAddr OFF_PB0; omega)
              (hB_psi_disj _ (by rcases hr with rfl | rfl <;> [left; right] <;> (unfold bEntryAddr; omega)))]
            unfold rdW MachineState.getMem; rw [hmp_18]
        rw [hpres (i - 1) (Or.inl rfl), hpres i (Or.inr rfl)]; exact hswB_getS c hc,
      fun _ => by
        have hpsi_not_B : ∀ r t, r < 65 → t < 4 → rdW p11 (psiEntryAddr sb r + 8 * t) = rdW s0 (psiEntryAddr sb r + 8 * t) := fun r t hr ht => by
          have : rdW p11 (psiEntryAddr sb r + 8 * t) = rdW s18 (psiEntryAddr sb r + 8 * t) := by unfold rdW MachineState.getMem; rw [hmp_18]
          rw [this, hme18 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
            unfold bEntryAddr psiEntryAddr OFF_PB0 OFF_PSI_ARR
            have h1 : (i - 1) * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
            have h2 : i * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
            omega)]
          unfold rdW MachineState.getMem; rw [hm9_0]
        constructor
        · exact getU_congr_ptr fun t ht => by
            have : rdW sf (psiEntryAddr sb (i - 1) + 8 * t) = rdW s18' (psiEntryAddr sb (i - 1) + 8 * t) := by
              unfold rdW MachineState.getMem; rw [hm_f18']
            rw [this, (hswP t ht).1, hpsi_not_B i t hi65 ht]
        · exact getU_congr_ptr fun t ht => by
            have : rdW sf (psiEntryAddr sb i + 8 * t) = rdW s18' (psiEntryAddr sb i + 8 * t) := by
              unfold rdW MachineState.getMem; rw [hm_f18']
            rw [this, (hswP t ht).2, hpsi_not_B (i - 1) t (by omega) ht]⟩

-- =====================================================================
-- Section 2: `fpStoreRowCode` (35 instrs)
-- =====================================================================

/-- Modified region of `fpStoreRowCode`: `DIVTMP[0..48)`, `MU[i, 0..i-1]`, and `D[i]`. -/
def StoreRowMod (sb i a : Nat) : Prop :=
  (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 48) ∨
  (∃ j < i, muTriAddr sb i j ≤ a ∧ a < muTriAddr sb i j + 56) ∨
  (dEntryAddr sb i ≤ a ∧ a < dEntryAddr sb i + 112)

/-- Relocatable Cholesky row commit (35 instrs): copies `MU_row[j]` low 7 limbs into `MU[i, j]`
for `0 ≤ j < i`, and copies `R_row[i]` (14 limbs) into `D[i]`.
Args: `x10 = sb`, `x11 = i` (`i < 65`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def fpStoreRowCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Save ra, x18..x22 at sb + OFF_DIVTMP + 0..40 (0..13)
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                -- 0:  OFF_DIVTMP
  , .base (.ADD  .x5  .x10 .x5)                               -- 1:  sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0 : BitVec 12))                   -- 2:  save ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))                   -- 3:  save x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))                  -- 4:  save x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))                  -- 5:  save x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))                  -- 6:  save x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))                  -- 7:  save x22
  , .base (.ADDI .x18 .x10 (0 : BitVec 12))                   -- 8:  x18 = sb
  , .base (.ADDI .x19 .x11 (0 : BitVec 12))                   -- 9:  x19 = i
  -- Compute muBase = muTriAddr sb i 0 in x20, muRowCur = muRowAddr sb 0 in x21, j = 0 in x22 (10..18)
  , .base (.ADDI .x5  .x19 (BitVec.ofInt 12 (-1)))            -- 10: i - 1
  , .base (.MUL  .x5  .x19 .x5)                               -- 11: i * (i - 1)
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))                    -- 12: i*(i-1)/2
  , .base (.ADDI .x6  .x0  (56 : BitVec 12))                  -- 13: 56
  , .base (.MUL  .x5  .x5  .x6)                               -- 14: 56 * (i*(i-1)/2)
  , .base (.LUI  .x20 (BitVec.ofNat 20 0x059))                -- 15: OFF_MU
  , .base (.ADD  .x20 .x18 .x20)                              -- 16: sb + OFF_MU
  , .base (.ADD  .x20 .x20 .x5)                               -- 17: x20 = muTriAddr sb i 0
  , .base (.LUI  .x21 (BitVec.ofNat 20 0x057))                -- 18: OFF_MU_ROW
  , .base (.ADD  .x21 .x18 .x21)                              -- 19: x21 = muRowAddr sb 0
  , .base (.ADDI .x22 .x0  (0 : BitVec 12))                   -- 20: j = 0
  -- Loop j = 0..i-1: biCopy(x20, x21, 7) (21..29)
  , .base (.BGEU .x22 .x19 (relBranchOff 21 30))              -- 21: if j >= i goto 30
  , .base (.ADDI .x10 .x20 (0 : BitVec 12))                   -- 22: dst = muTriAddr sb i j
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                   -- 23: src = muRowAddr sb j
  , .base (.ADDI .x12 .x0  (7 : BitVec 12))                   -- 24: L = 7
  , .base (.JAL  .x1  (relJalOff (myBase + 25) B.bCopy))      -- 25: biCopy
  , .base (.ADDI .x20 .x20 (56 : BitVec 12))                  -- 26: dst += 56
  , .base (.ADDI .x21 .x21 (112 : BitVec 12))                 -- 27: src += 112
  , .base (.ADDI .x22 .x22 (1 : BitVec 12))                   -- 28: j += 1
  , .base (.JAL  .x0  (relJalOff 29 21))                      -- 29: goto 21
  -- Copy R_row[i] (14 limbs) -> D[i] (30..39)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))                 -- 30: 112
  , .base (.MUL  .x5  .x19 .x5)                               -- 31: 112 * i
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x053))                -- 32: OFF_D
  , .base (.ADD  .x10 .x18 .x10)                              -- 33: sb + OFF_D
  , .base (.ADD  .x10 .x10 .x5)                               -- 34: dst = dEntryAddr sb i
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x055))                -- 35: OFF_R_ROW
  , .base (.ADD  .x11 .x18 .x11)                              -- 36: sb + OFF_R_ROW
  , .base (.ADD  .x11 .x11 .x5)                               -- 37: src = rRowAddr sb i
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))                  -- 38: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 39) B.bCopy))      -- 39: biCopy(D[i], R_row[i], 14)
  -- Epilogue (40..48): restore ra, x18..x22 & ret
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                -- 40: OFF_DIVTMP
  , .base (.ADD  .x5  .x18 .x5)                               -- 41: sb + OFF_DIVTMP
  , .base (.LD   .x1  .x5  (0 : BitVec 12))                   -- 42: ra
  , .base (.LD   .x22 .x5  (40 : BitVec 12))                  -- 43: x22
  , .base (.LD   .x21 .x5  (32 : BitVec 12))                  -- 44: x21
  , .base (.LD   .x20 .x5  (24 : BitVec 12))                  -- 45: x20
  , .base (.LD   .x19 .x5  (16 : BitVec 12))                  -- 46: x19
  , .base (.LD   .x18 .x5  (8 : BitVec 12))                   -- 47: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                   -- 48: ret
  ]

theorem fpStoreRowCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpStoreRowCode myBase B).length = 49 := rfl

private theorem tri_idx_bv64 {i : Nat} (hi : i < 65) :
    (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 (BitVec.ofInt 12 (-1)))) >>>
      (1 : BitVec 6).toNat = BitVec.ofNat 64 (i * (i - 1) / 2) := by
  cases i with
  | zero => decide
  | succ m =>
    have hsub : BitVec.ofNat 64 (m + 1) + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 m := by
      simpa only [Nat.add_sub_cancel] using bv64_sub_one (a := m + 1) (by omega) (by omega)
    rw [hsub, bv64_mul]
    apply BitVec.eq_of_toNat_eq
    have hprod : (m + 1) * m < 2 ^ 64 := by nlinarith
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide,
        bv64_toNat_eq hprod, bv64_toNat_eq (by rw [Nat.add_sub_cancel]; omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]
    simp only [Nat.add_sub_cancel]

/-- Complete relocatable specification of `fpStoreRowCode` (49 instrs). -/
theorem fpStoreRow_spec {regions : MemoryRegions} {image : Image}
    {myBase sb i ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpStoreRowCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 49 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hi : i < 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hMU_fit : ∀ j < i, -(2 ^ 447 : Int) ≤ getS s0 (muRowAddr sb j) 14 ∧ getS s0 (muRowAddr sb j) 14 < 2 ^ 447)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (80 * i + 180) (80 * i + 180) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (StoreRowMod sb i) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ j < i, getS sf (muTriAddr sb i j) 7 = getS s0 (muRowAddr sb j) 14) ∧
      getS sf (dEntryAddr sb i) 14 = getS s0 (rRowAddr sb i) 14 := by
  have hfl : ∀ k < 49, k < (fpStoreRowCode myBase B).length := fun k hk => by rw [fpStoreRowCode_len]; exact hk
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hdt_buf : BufOk regions image (sb + OFF_DIVTMP) 6 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  -- Prologue 0..7: save ra, x18..x22
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, lui_val_0B0', bv64_add]
  have ha_dt : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpcp1) hpcp1 hdt_buf (by decide) (by rw [h5_p1]; exact ha_dt 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc1) hpc1 hdt_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact ha_dt 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2)
    (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc2) hpc2 hdt_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3)
    (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc3) hpc3 hdt_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4)
    (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc4) hpc4 hdt_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5)
    (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc5) hpc5 hdt_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 40 (by decide) (by decide))
  have hr_s6 : ∀ r, r ≠ .x5 → s6.getReg r = s0.getReg r := fun r hr =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans ((hr1 r).trans ((hrp1 r hr).trans (hrp0 r hr)))))))
  have hme_s6 : MemExcept s0 s6 (fun a => sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 48) := fun a ha hnot => by
    rw [hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega),
        hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  have hsave_s6 : rdW s6 (sb + OFF_DIVTMP + 0) = s0.getReg .x1 ∧
      rdW s6 (sb + OFF_DIVTMP + 8) = s0.getReg .x18 ∧ rdW s6 (sb + OFF_DIVTMP + 16) = s0.getReg .x19 ∧
      rdW s6 (sb + OFF_DIVTMP + 24) = s0.getReg .x20 ∧ rdW s6 (sb + OFF_DIVTMP + 32) = s0.getReg .x21 ∧
      rdW s6 (sb + OFF_DIVTMP + 40) = s0.getReg .x22 := by
    have hdt_lt := hdt_buf.lt_pow64
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show sb + OFF_DIVTMP + 0 = sb + OFF_DIVTMP + 8 * 0 by omega, hw1, hrp1 .x1 (by decide), hrp0 .x1 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), show sb + OFF_DIVTMP + 8 = sb + OFF_DIVTMP + 8 * 1 by omega, hw2, hr1 .x18, hrp1 .x18 (by decide), hrp0 .x18 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 16 = sb + OFF_DIVTMP + 8 * 2 by omega, hw3, hr2 .x19, hr1 .x19, hrp1 .x19 (by decide), hrp0 .x19 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 24 = sb + OFF_DIVTMP + 8 * 3 by omega, hw4, hr3 .x20, hr2 .x20, hr1 .x20, hrp1 .x20 (by decide), hrp0 .x20 (by decide)]
    · rw [hf6 _ (by omega) (by omega), show sb + OFF_DIVTMP + 32 = sb + OFF_DIVTMP + 8 * 4 by omega,
          hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hrp1 .x21 (by decide), hrp0 .x21 (by decide)]
    · rw [show sb + OFF_DIVTMP + 40 = sb + OFF_DIVTMP + 8 * 5 by omega,
          hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hrp1 .x22 (by decide), hrp0 .x22 (by decide)]
  -- Setup 8..20: x18 = sb, x19 = i, x20 = muTriAddr sb i 0, x21 = muRowAddr sb 0, x22 = 0
  obtain ⟨u1, ru1, hpcu1, hmu1, hx18_u1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc6) hpc6 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx19_u2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx5_u3, hru3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx5_u4, hru4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx5_u5, hru5⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx6_u6, hru6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcu5) hpcu5 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx5_u7, hru7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcu6) hpcu6 (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx20_u8, hru8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx20_u9, hru9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcu8) hpcu8 (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx20_u10, hru10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcu9) hpcu9 (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx21_u11, hru11⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcu10) hpcu10 (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx21_u12, hru12⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpcu11) hpcu11 (by decide)
  obtain ⟨u13, ru13, hpcu13, hmu13, hx22_u13, hru13⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpcu12) hpcu12 (by decide)
  have hmu13_6 : u13.mem = s6.mem :=
    hmu13.trans (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans
      (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))))))
  have hx18_13 : u13.getReg .x18 = BitVec.ofNat 64 sb := by
    rw [hru13 .x18 (by decide), hru12 .x18 (by decide), hru11 .x18 (by decide), hru10 .x18 (by decide),
        hru9 .x18 (by decide), hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide),
        hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide),
        hx18_u1, hr_s6 .x10 (by decide), hx10]
  have hx19_13 : u13.getReg .x19 = BitVec.ofNat 64 i := by
    rw [hru13 .x19 (by decide), hru12 .x19 (by decide), hru11 .x19 (by decide), hru10 .x19 (by decide),
        hru9 .x19 (by decide), hru8 .x19 (by decide), hru7 .x19 (by decide), hru6 .x19 (by decide),
        hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hx19_u2,
        hru1 .x11 (by decide), hr_s6 .x11 (by decide), hx11]
  have hx20_13 : u13.getReg .x20 = BitVec.ofNat 64 (muTriAddr sb i 0) := by
    have h19_u2 : u2.getReg .x19 = BitVec.ofNat 64 i := by rw [hx19_u2, hru1 .x11 (by decide), hr_s6 .x11 (by decide), hx11]
    have h5_u5 : u5.getReg .x5 = BitVec.ofNat 64 (i * (i - 1) / 2) := by
      rw [hx5_u5, hx5_u4, hru3 .x19 (by decide), h19_u2, hx5_u3, h19_u2]; exact tri_idx_bv64 hi
    have h5_u7 : u7.getReg .x5 = BitVec.ofNat 64 (56 * (i * (i - 1) / 2)) := by
      rw [hx5_u7, hru6 .x5 (by decide), h5_u5, hx6_u6, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
    have h18_u8 : u8.getReg .x18 = BitVec.ofNat 64 sb := by
      rw [hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide),
          hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_u1, hr_s6 .x10 (by decide), hx10]
    rw [hru13 .x20 (by decide), hru12 .x20 (by decide), hru11 .x20 (by decide), hx20_u10,
        hx20_u9, h18_u8, hx20_u8, lll_lui_059, bv64_add, hru9 .x5 (by decide), hru8 .x5 (by decide),
        h5_u7, bv64_add]
    unfold muTriAddr; simp only [Nat.add_zero, Nat.add_assoc]
  have hx21_13 : u13.getReg .x21 = BitVec.ofNat 64 (muRowAddr sb 0) := by
    have h18_u11 : u11.getReg .x18 = BitVec.ofNat 64 sb := by
      rw [hru11 .x18 (by decide), hru10 .x18 (by decide), hru9 .x18 (by decide), hru8 .x18 (by decide),
          hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide),
          hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_u1, hr_s6 .x10 (by decide), hx10]
    rw [hru13 .x21 (by decide), hx21_u12, h18_u11, hx21_u11, lll_lui_057, bv64_add]
    unfold muRowAddr; simp only [Nat.mul_zero, Nat.add_zero]
  have hreg_u13 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
      u13.getReg r = s0.getReg r := fun r hcs _ h18 h19 h20 h21 h22 => by
    have hnt := lll_cs_notTemp hcs
    exact (hru13 r h22).trans ((hru12 r h21).trans ((hru11 r h21).trans ((hru10 r h20).trans
      ((hru9 r h20).trans ((hru8 r h20).trans ((hru7 r hnt.1).trans ((hru6 r hnt.2.1).trans
        ((hru5 r hnt.1).trans ((hru4 r hnt.1).trans ((hru3 r hnt.1).trans ((hru2 r h19).trans
          ((hru1 r h18).trans (hr_s6 r hnt.1)))))))))))))
  -- Loop j = 0..i-1 at pc = myBase + 21
  have hloop : ∀ j ≤ i, ∃ sj : State, GuardedRunsLe regions image u13 sj (80 * j) (80 * j) ∧
      sj.pc = pcAt (myBase + 21) ∧
      sj.getReg .x18 = BitVec.ofNat 64 sb ∧ sj.getReg .x19 = BitVec.ofNat 64 i ∧
      sj.getReg .x20 = BitVec.ofNat 64 (muTriAddr sb i j) ∧
      sj.getReg .x21 = BitVec.ofNat 64 (muRowAddr sb j) ∧
      sj.getReg .x22 = BitVec.ofNat 64 j ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
        sj.getReg r = s0.getReg r) ∧
      MemExcept u13 sj (fun a => ∃ t < j, muTriAddr sb i t ≤ a ∧ a < muTriAddr sb i t + 56) ∧
      (∀ t < j, getS sj (muTriAddr sb i t) 7 = getS s0 (muRowAddr sb t) 14) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨u13, GuardedRunsLe.zero _ _ _, hpcu13, hx18_13, hx19_13, hx20_13, hx21_13,
        by rw [hx22_u13, sext12_zero],
        hreg_u13, MemExcept.refl _ _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨sj, rj, hpcj, h18j, h19j, h20j, h21j, h22j, hregj, hmej, hmuj⟩ := ih (by omega)
      have hlt : (sj.getReg .x22).toNat < (sj.getReg .x19).toNat := by
        rw [h22j, h19j, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpcj) hpcj hlt
      obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx11_3, hrt3⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx12_4, hrt4⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpct3) hpct3 (by decide)
      obtain ⟨tc, rjc, hpcc, hmc, hx1c, hrc⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpct4) hpct4
          (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
      have hmc_j : tc.mem = sj.mem := hmc.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
      have hsrc_buf : BufOk regions image (muRowAddr sb j) 7 false := by
        have h := (mem.muRow_ok (j := j) (by omega)).toRead.sub (off := 0) (n := 7) (by decide)
        rwa [Nat.mul_zero, Nat.add_zero] at h
      obtain ⟨t5, rcp, hpct5, hreg5, hmem5, hcp5⟩ :=
        biCopy_spec hB.hCopy (mem.muTri_ok (i := i) (j := j) hi (by omega)) hsrc_buf
          (by right; unfold muRowAddr muTriAddr OFF_MU_ROW OFF_MU; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
          (by decide) (by omega) hpcc hx1c
          (by rw [hrc .x10 (by decide), hrt4 .x10 (by decide), hrt3 .x10 (by decide), hx10_2, hrt1 .x20, h20j])
          (by rw [hrc .x11 (by decide), hrt4 .x11 (by decide), hx11_3, hrt2 .x21 (by decide), hrt1 .x21, h21j])
          (by rw [hrc .x12 (by decide), hx12_4]; decide)
      have hreg_tc : ∀ r, IsCalleeSaved r → r ≠ .x1 → tc.getReg r = sj.getReg r := fun r hcs h1 => by
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrc r h1).trans ((hrt4 r h12).trans ((hrt3 r h11).trans ((hrt2 r h10).trans (hrt1 r))))
      obtain ⟨t6, rt6, hpct6, hmt6, hx20_6, hrt6⟩ :=
        step_addi_nat_ex (regions := regions) (off := 56) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpct5) hpct5
          (by decide) (by rw [hreg5 .x20 (by decide), hreg_tc .x20 (by decide) (by decide), h20j]) (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx21_7, hrt7⟩ :=
        step_addi_nat_ex (regions := regions) (off := 112) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpct6) hpct6
          (by decide) (by rw [hrt6 .x21 (by decide), hreg5 .x21 (by decide), hreg_tc .x21 (by decide) (by decide), h21j]) (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hx22_8, hrt8⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpct7) hpct7
          (by decide) (by rw [hrt7 .x22 (by decide), hrt6 .x22 (by decide), hreg5 .x22 (by decide), hreg_tc .x22 (by decide) (by decide), h22j]) (by decide)
      obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpct8) hpct8
          (lll_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_95 : t9.mem = t5.mem := hmt9.trans (hmt8.trans (hmt7.trans hmt6))
      have hsrc_s0 : ∀ w < 14, rdW tc (muRowAddr sb j + 8 * w) = rdW s0 (muRowAddr sb j + 8 * w) := fun w hw => by
        have : rdW tc (muRowAddr sb j + 8 * w) = rdW sj (muRowAddr sb j + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc_j]
        rw [this, hmej _ (by unfold muRowAddr OFF_MU_ROW; omega) (by rintro ⟨t, ht, h1, h2⟩; unfold muRowAddr muTriAddr OFF_MU_ROW OFF_MU at *; omega)]
        have : rdW u13 (muRowAddr sb j + 8 * w) = rdW s6 (muRowAddr sb j + 8 * w) := by unfold rdW MachineState.getMem; rw [hmu13_6]
        rw [this]; exact hme_s6 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)
      have hmu_j_eq : getS t9 (muTriAddr sb i j) 7 = getS s0 (muRowAddr sb j) 14 :=
        getS_trunc_eq (L1 := 7) (L2 := 14) (by decide) (by decide)
          (fun w hw => by
            have : rdW t9 (muTriAddr sb i j + 8 * w) = rdW t5 (muTriAddr sb i j + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_95]
            rw [this, hcp5 w hw, hsrc_s0 w (by omega)])
          (hMU_fit j (by omega)).1 (hMU_fit j (by omega)).2
      have rpre := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rjc
      have rpost := ((rt6.thenDo rt7).thenDo rt8).thenDo rt9
      refine ⟨t9, ((rj.thenDo (GuardedRunsLe.of_exact rpre)).thenDo rcp).thenDo (GuardedRunsLe.of_exact rpost) |>.mono (by omega) (by omega),
        hpct9,
        (hrt9 .x18).trans ((hrt8 .x18 (by decide)).trans ((hrt7 .x18 (by decide)).trans ((hrt6 .x18 (by decide)).trans
          ((hreg5 .x18 (by decide)).trans ((hreg_tc .x18 (by decide) (by decide)).trans h18j))))),
        (hrt9 .x19).trans ((hrt8 .x19 (by decide)).trans ((hrt7 .x19 (by decide)).trans ((hrt6 .x19 (by decide)).trans
          ((hreg5 .x19 (by decide)).trans ((hreg_tc .x19 (by decide) (by decide)).trans h19j))))),
        by rw [hrt9 .x20, hrt8 .x20 (by decide), hrt7 .x20 (by decide), hx20_6]; unfold muTriAddr; congr 1; try omega,
        by rw [hrt9 .x21, hrt8 .x21 (by decide), hx21_7]; unfold muRowAddr; congr 1; try omega,
        (hrt9 .x22).trans hx22_8,
        fun r hcs h1 h18 h19 h20 h21 h22 => (hrt9 r).trans ((hrt8 r h22).trans ((hrt7 r h21).trans ((hrt6 r h20).trans
          ((hreg5 r (lll_cs_notTemp hcs)).trans ((hreg_tc r hcs h1).trans (hregj r hcs h1 h18 h19 h20 h21 h22)))))),
        fun a ha hnot => by
          have : rdW t9 a = rdW t5 a := by unfold rdW MachineState.getMem; rw [hm_95]
          rw [this, hmem5 a ha (by
            by_contra hc; push_neg at hc
            exact hnot ⟨j, by omega, by omega, by omega⟩)]
          have : rdW tc a = rdW sj a := by unfold rdW MachineState.getMem; rw [hmc_j]
          rw [this]; exact hmej a ha (by rintro ⟨t, ht, h1, h2⟩; exact hnot ⟨t, by omega, h1, h2⟩),
        fun t ht => if htj : t = j then htj ▸ hmu_j_eq else by
          have : getS t9 (muTriAddr sb i t) 7 = getS sj (muTriAddr sb i t) 7 := getS_congr fun w hw => by
            have : rdW t9 (muTriAddr sb i t + 8 * w) = rdW t5 (muTriAddr sb i t + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_95]
            rw [this, hmem5 _ (by unfold muTriAddr OFF_MU; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
              (by unfold muTriAddr; omega)]
            unfold rdW MachineState.getMem; rw [hmc_j]
          rw [this]; exact hmuj t (by omega)⟩
  obtain ⟨si, rloop, hpci, h18i, h19i, _, _, h22i, hregi, hmei, hmui⟩ := hloop i le_rfl
  obtain ⟨d0, rd0, hpcd0, hmd0, hrd0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpci) hpci
      (by rw [h22i, h19i]) (lll_pcAt_br myBase (by omega) (by decide) (by decide))
  -- Copy R_row[i] -> D[i] (30..39)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcd0) hpcd0 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx10_d4, hrd4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcd3) hpcd3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcd4) hpcd4 (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx11_d6, hrd6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcd5) hpcd5 (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx11_d7, hrd7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcd6) hpcd6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcd7) hpcd7 (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx12_d9, hrd9⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcd8) hpcd8 (by decide)
  obtain ⟨dc, rjdc, hpcdc, hmdc, hx1dc, hrdc⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcd9) hpcd9
      (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hmdc_i : dc.mem = si.mem :=
    hmdc.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))))))))
  have h5_d2 : d2.getReg .x5 = BitVec.ofNat 64 (112 * i) := by
    rw [hx5_d2, hrd1 .x19 (by decide), hrd0 .x19, h19i, hx5_d1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
  have hreg_dc : ∀ r, IsCalleeSaved r → r ≠ .x1 → dc.getReg r = si.getReg r := fun r hcs h1 => by
    have hnt := lll_cs_notTemp hcs
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrdc r h1).trans ((hrd9 r h12).trans ((hrd8 r h11).trans ((hrd7 r h11).trans ((hrd6 r h11).trans
      ((hrd5 r h10).trans ((hrd4 r h10).trans ((hrd3 r h10).trans ((hrd2 r hnt.1).trans ((hrd1 r hnt.1).trans (hrd0 r))))))))))
  have hx10_dc : dc.getReg .x10 = BitVec.ofNat 64 (dEntryAddr sb i) := by
    rw [hrdc .x10 (by decide), hrd9 .x10 (by decide), hrd8 .x10 (by decide), hrd7 .x10 (by decide), hrd6 .x10 (by decide),
        hx10_d5, hx10_d4, hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), hrd0 .x18, h18i,
        hx10_d3, lll_lui_053, bv64_add, hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_d2, bv64_add]
  have hx11_dc : dc.getReg .x11 = BitVec.ofNat 64 (rRowAddr sb i) := by
    rw [hrdc .x11 (by decide), hrd9 .x11 (by decide), hx11_d8, hx11_d7,
        hrd6 .x18 (by decide), hrd5 .x18 (by decide), hrd4 .x18 (by decide), hrd3 .x18 (by decide),
        hrd2 .x18 (by decide), hrd1 .x18 (by decide), hrd0 .x18, h18i, hx11_d6, lll_lui_055, bv64_add,
        hrd7 .x5 (by decide), hrd6 .x5 (by decide), hrd5 .x5 (by decide), hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_d2, bv64_add]
  obtain ⟨e0, rcpD, hpce0, hrege0, hmeme0, hcpD⟩ :=
    biCopy_spec (L := 14) hB.hCopy (mem.dEntry_ok (j := i) hi) (mem.rRow_ok (j := i) hi).toRead
      (by right; left; unfold dEntryAddr rRowAddr OFF_D OFF_R_ROW; omega)
      (by decide) (by omega) hpcdc hx1dc hx10_dc hx11_dc (by rw [hrdc .x12 (by decide), hx12_d9]; decide)
  -- Epilogue 40..48
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpce0) hpce0 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpce1) hpce1 (by decide)
  have h5_e2 : e2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_e2, hre1 .x18 (by decide), hrege0 .x18 (by decide), hreg_dc .x18 (by decide) (by decide), h18i, hx5_e1, lui_val_0B0', bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpce2) hpce2 hdt_buf.toRead (by decide) (by rw [h5_e2]; exact ha_dt 0 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx22_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpce3) hpce3 hdt_buf.toRead (by decide) (by rw [hre3 .x5 (by decide), h5_e2]; exact ha_dt 40 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx21_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpce4) hpce4 hdt_buf.toRead (by decide) (by rw [hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 32 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx20_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpce5) hpce5 hdt_buf.toRead (by decide) (by rw [hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 24 (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx19_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpce6) hpce6 hdt_buf.toRead (by decide) (by rw [hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 16 (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx18_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpce7) hpce7 hdt_buf.toRead (by decide) (by rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 8 (by decide) (by decide)) (by decide)
  have hdt_pres : ∀ off < 48, rdW e0 (sb + OFF_DIVTMP + off) = rdW s6 (sb + OFF_DIVTMP + off) := fun off hoff => by
    rw [hmeme0 _ (by unfold OFF_DIVTMP; omega) (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)]
    have : rdW dc (sb + OFF_DIVTMP + off) = rdW si (sb + OFF_DIVTMP + off) := by unfold rdW MachineState.getMem; rw [hmdc_i]
    rw [this, hmei _ (by unfold OFF_DIVTMP; omega) (by
      rintro ⟨t, ht, h1, h2⟩; unfold muTriAddr OFF_MU OFF_DIVTMP at *
      have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)]
    unfold rdW MachineState.getMem; rw [hmu13_6]
  have hx1_e8 : e8.getReg .x1 = pcAt ret := by
    rw [hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hx1_e3]
    have : rdW e2 (sb + OFF_DIVTMP + 8 * 0) = rdW e0 (sb + OFF_DIVTMP + 0) := by unfold rdW MachineState.getMem; rw [hme2, hme1, Nat.mul_zero]
    rw [this, hdt_pres 0 (by decide), hsave_s6.1, hra]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpce8) hpce8 hx1_e8 hret
  have hmf_e0 : sf.mem = e0.mem := hmf.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))
  have rd_e0 : ∀ st : State, st.mem = e0.mem → ∀ a, rdW st a = rdW e0 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpro := (((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
  have rset := (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13
  have rmid := ((((((((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rjdc)
  have repi := (((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo rf
  have rtot := ((((GuardedRunsLe.of_exact (rpro.thenDo rset)).thenDo rloop).thenDo (GuardedRunsLe.of_exact rmid)).thenDo rcpD).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnot => by
      rw [rd_e0 sf hmf_e0 a, hmeme0 a ha (by unfold StoreRowMod at hnot; omega)]
      have : rdW dc a = rdW si a := by unfold rdW MachineState.getMem; rw [hmdc_i]
      rw [this, hmei a ha (by rintro ⟨t, ht, h1, h2⟩; exact hnot (Or.inr (Or.inl ⟨t, ht, h1, h2⟩)))]
      have : rdW u13 a = rdW s6 a := by unfold rdW MachineState.getMem; rw [hmu13_6]
      rw [this]; exact hme_s6 a ha (by unfold StoreRowMod at hnot; omega),
    fun r hcs => by
      by_cases h1 : r = .x1
      · subst h1; rw [hrf .x1, hx1_e8, hra]
      · by_cases h18 : r = .x18
        · subst h18; rw [hrf .x18, hx18_e8, rd_e0 e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))),
            show sb + OFF_DIVTMP + 8 * 1 = sb + OFF_DIVTMP + 8 by omega, hdt_pres 8 (by decide), hsave_s6.2.1]
        · by_cases h19 : r = .x19
          · subst h19; rw [hrf .x19, hre8 .x19 (by decide), hx19_e7, rd_e0 e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))),
              show sb + OFF_DIVTMP + 8 * 2 = sb + OFF_DIVTMP + 16 by omega, hdt_pres 16 (by decide), hsave_s6.2.2.1]
          · by_cases h20 : r = .x20
            · subst h20; rw [hrf .x20, hre8 .x20 (by decide), hre7 .x20 (by decide), hx20_e6, rd_e0 e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))),
                show sb + OFF_DIVTMP + 8 * 3 = sb + OFF_DIVTMP + 24 by omega, hdt_pres 24 (by decide), hsave_s6.2.2.2.1]
            · by_cases h21 : r = .x21
              · subst h21; rw [hrf .x21, hre8 .x21 (by decide), hre7 .x21 (by decide), hre6 .x21 (by decide), hx21_e5, rd_e0 e4 (hme4.trans (hme3.trans (hme2.trans hme1))),
                  show sb + OFF_DIVTMP + 8 * 4 = sb + OFF_DIVTMP + 32 by omega, hdt_pres 32 (by decide), hsave_s6.2.2.2.2.1]
              · by_cases h22 : r = .x22
                · subst h22; rw [hrf .x22, hre8 .x22 (by decide), hre7 .x22 (by decide), hre6 .x22 (by decide), hre5 .x22 (by decide), hx22_e4, rd_e0 e3 (hme3.trans (hme2.trans hme1)),
                    show sb + OFF_DIVTMP + 8 * 5 = sb + OFF_DIVTMP + 40 by omega, hdt_pres 40 (by decide), hsave_s6.2.2.2.2.2]
                · exact (hrf r).trans ((hre8 r h18).trans ((hre7 r h19).trans ((hre6 r h20).trans
                    ((hre5 r h21).trans ((hre4 r h22).trans ((hre3 r h1).trans ((hre2 r (lll_cs_notTemp hcs).1).trans
                      ((hre1 r (lll_cs_notTemp hcs).1).trans ((hrege0 r (lll_cs_notTemp hcs)).trans
                        ((hreg_dc r hcs h1).trans (hregi r hcs h1 h18 h19 h20 h21 h22))))))))))),
    fun j hj => by
      have : getS sf (muTriAddr sb i j) 7 = getS si (muTriAddr sb i j) 7 := getS_congr fun w hw => by
        rw [rd_e0 sf hmf_e0 _, hmeme0 _ (by unfold muTriAddr OFF_MU; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
          (by unfold muTriAddr dEntryAddr OFF_MU OFF_D; omega)]
        unfold rdW MachineState.getMem; rw [hmdc_i]
      rw [this]; exact hmui j hj,
    by
      exact getS_congr_ptr fun w hw => by
        rw [rd_e0 sf hmf_e0 _, hcpD w hw]
        have : rdW dc (rRowAddr sb i + 8 * w) = rdW si (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_i]
        rw [this, hmei _ (by unfold rRowAddr OFF_R_ROW; omega) (by
          rintro ⟨t, ht, h1, h2⟩; unfold rRowAddr muTriAddr OFF_R_ROW OFF_MU at *; omega)]
        have : rdW u13 (rRowAddr sb i + 8 * w) = rdW s6 (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmu13_6]
        rw [this]; exact hme_s6 _ (by unfold rRowAddr OFF_R_ROW; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)⟩

end Submission.Step0
