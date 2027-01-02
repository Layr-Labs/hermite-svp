import Submission.Compressor.Dual.Layout
import Submission.Compressor.Primal.CompRoundHelpers

/-!
# Verified Relocatable Matrix Preparation Kernels (`Compressor.Dual.MatrixPrep`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`. Zero hardcoded addresses or PCs.

Provides the three matrix-preparation kernels connecting Cholesky `MU` (`t × t` dense row-major)
to Mode A, Mode B (`dualWtuSolveCode`), and shared `Compressor.Primal.CompRound.compRoundTriCode`:
1. `dualExtractSuffixUCode` (31 instrs, leaf, 0 scratch): copies strictly upper suffix
   `U_hi[i, j] = MU[s₀ + i, s₀ + j]` (`0 ≤ i < j < k = t - s₀`) for Mode A.
2. `dualReverseWCode` (32 instrs, leaf, 0 scratch): builds strictly upper reversed suffix
   `W_fp[i, j] = MU[(t - 1) - j, (t - 1) - i]` (`0 ≤ i < j < k = t - s₀`) for Mode B `W T = U`.
3. `dualPrepULoCode` (63 instrs = 42 main + 21 `biRoundShiftWordsCode`, 7-word save area):
   rounds strictly upper `U_hi` (`L_hi`, scale `2^(64*w_hi)`) down to `U_lo` (`L_lo`, scale
   `2^(64*w_lo)`) with `sh = w_hi - w_lo` for shared `compRoundTriCode`.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem mp_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem mp_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem mp_mul_bv (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  rw [← BitVec.ofNat_mul]

private theorem mp_sub_bv {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem mp_addi_neg1_bv {a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (a - 1) := by
  have hneg : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hneg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

-- =====================================================================
-- Section 0: Shared Inline Multi-Limb Copy Loop Lemma (9 instructions)
-- =====================================================================

/-- Inline 9-instruction limb copy loop copying `L` dwords from `x28` to `x29`.
Preserves every register outside `{x5, x6, x7, x30}`. -/
def mpInlineCopyCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))                     -- 0: m = 0
  , .base (.BGEU .x5  .x14 (relBranchOff 1 9))                  -- 1: if m >= L goto 9
  , .base (.SLLI .x6  .x5  (3#6))                               -- 2: 8 * m
  , .base (.ADD  .x7  .x28 .x6)                                 -- 3: src + 8*m
  , .base (.LD   .x30 .x7  (0 : BitVec 12))                     -- 4: w = src[m]
  , .base (.ADD  .x7  .x29 .x6)                                 -- 5: dst + 8*m
  , .base (.SD   .x7  .x30 (0 : BitVec 12))                     -- 6: dst[m] = w
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))                     -- 7: m++
  , .base (.JAL  .x0  (relJalOff 8 1))                          -- 8: goto 1
  ]

private theorem mp_inline_copy_spec {regions : MemoryRegions} {image : Image}
    {base off dst src L : Nat} {s : State}
    (hsl : SliceAt image (base + off) mpInlineCopyCode)
    (hdst : BufOk regions image dst L true) (hsrc : BufOk regions image src L false)
    (hdisj : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 61)
    (hpc : s.pc = pcAt (base + off))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 src)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 dst) :
    ∃ s' : State, GuardedRunsLe regions image s s' (2 + 8 * L) (2 + 8 * L) ∧
      s'.pc = pcAt (base + off + 9) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (∀ m, m < L → rdW s' (dst + 8 * m) = rdW s (src + 8 * m)) := by
  have hpc0 : s.pc = pcAt (base + off + 0) := hpc
  obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  let Keep : Reg → Prop := fun r => r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x30
  let Inv : Nat → State → Prop := fun m st =>
    st.pc = pcAt (base + off + 1) ∧ st.getReg .x5 = BitVec.ofNat 64 m ∧
    (∀ r, Keep r → st.getReg r = s.getReg r) ∧
    (∀ q, q < m → rdW st (dst + 8 * q) = rdW s (src + 8 * q)) ∧
    (∀ q, q < L → rdW st (src + 8 * q) = rdW s (src + 8 * q))
  have h0 : Inv 0 s1 := ⟨hp1, hx5_1, fun r hr => hr1 r hr.1,
    fun _ hq => absurd hq (Nat.not_lt_zero _),
    fun _ _ => by unfold rdW MachineState.getMem; rw [hm1]⟩
  have hstep : ∀ m st, m < L → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 8 8 ∧
        MemOnlyIn st st' dst (dst + 8 * L) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨hp_m, hx5_m, hreg_m, hdst_m, hsrc_m⟩
    have hlt_m : (st.getReg .x5).toNat < (st.getReg .x14).toNat := by
      rw [hx5_m, hreg_m .x14 (by decide), hx14, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hm
    obtain ⟨t1, rt1, hpt1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp_m) hp_m hlt_m
    obtain ⟨t2, rt2, hpt2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hpt1) hpt1 (by decide)
    obtain ⟨t3, rt3, hpt3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpt2) hpt2 (by decide)
    have hx6_val : t2.getReg .x6 = BitVec.ofNat 64 (8 * m) := by
      rw [hx6_2, hrt1 .x5, hx5_m, slli3_eq_mul8' (by omega)]
    have hsrc_addr : t3.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (src + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x28 (by decide), hrt1 .x28,
          hreg_m .x28 (by decide), hx28, hx6_val, bv64_add]
    obtain ⟨t4, rt4, hpt4, hmt4, hx30_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpt3) hpt3 hsrc hm hsrc_addr (by decide)
    obtain ⟨t5, rt5, hpt5, hmt5, hx7_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpt4) hpt4 (by decide)
    have hdst_addr : t5.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_5, hrt4 .x29 (by decide), hrt3 .x29 (by decide),
          hrt2 .x29 (by decide), hrt1 .x29, hreg_m .x29 (by decide), hx29,
          hrt4 .x6 (by decide), hrt3 .x6 (by decide), hx6_val, bv64_add]
    obtain ⟨t6, rt6, hpt6, hsd_eq, hsd_other, hrt6⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpt5) hpt5 hdst hm hdst_addr
    obtain ⟨t7, rt7, hpt7, hmt7, hx5_7, hrt7⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpt6) hpt6 (by decide)
        ((hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
          ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5_m)))))) (by decide)
    obtain ⟨t8, rt8, hpt8, hmt8, hrt8⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpt7) hpt7
        (mp_pcAt_jl (base + off) (by omega) (by decide) (by decide))
    have hm_pre : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
    have hmem_only : MemOnlyIn st t8 dst (dst + 8 * L) := fun a ha hnot => by
      have ha_ne : a ≠ dst + 8 * m := by rcases hnot with h | h <;> omega
      unfold rdW MachineState.getMem at *
      rw [hmt8, hmt7]
      exact (hsd_other a ha ha_ne).trans (by rw [hm_pre])
    have hw_val : t5.getReg .x30 = rdW s (src + 8 * m) := by
      rw [hrt5 .x30 (by decide), hx30_4]
      have : rdW t3 (src + 8 * m) = rdW st (src + 8 * m) := by
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
      exact this.trans (hsrc_m m hm)
    have hrun := ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8
    refine ⟨t8, GuardedRunsLe.of_exact hrun, hmem_only, hpt8, (hrt8 .x5).trans hx5_7,
      fun r hr => (hrt8 r).trans ((hrt7 r hr.1).trans ((hrt6 r).trans ((hrt5 r hr.2.2.1).trans
        ((hrt4 r hr.2.2.2).trans ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_m r hr)))))))),
      fun q hq => ?_, fun q hq => ?_⟩
    · by_cases hqm : q = m
      · subst hqm
        exact (by unfold rdW MachineState.getMem; rw [hmt8, hmt7] : rdW t8 _ = rdW t6 _).trans (hsd_eq.trans hw_val)
      · have hne : dst + 8 * q ≠ dst + 8 * m := by omega
        exact ((by unfold rdW MachineState.getMem; rw [hmt8, hmt7] : rdW t8 _ = rdW t6 _).trans
          ((hsd_other _ (by have := hdst.lt_pow64; omega) hne).trans
            (by unfold rdW MachineState.getMem; rw [hm_pre]))).trans (hdst_m q (by omega))
    · have hne : src + 8 * q ≠ dst + 8 * m := by rcases hdisj with h | h <;> omega
      exact ((by unfold rdW MachineState.getMem; rw [hmt8, hmt7] : rdW t8 _ = rdW t6 _).trans
        ((hsd_other _ (by have := hsrc.lt_pow64; omega) hne).trans
          (by unfold rdW MachineState.getMem; rw [hm_pre]))).trans (hsrc_m q hq)
  obtain ⟨s2, rloop, hmloop, hp2, hx5_2, hreg2, hdst2, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge_L : (s2.getReg .x14).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, hreg2 .x14 (by decide), hx14, bv64_toNat_eq (by omega)]
  obtain ⟨s3, r3, hp3, hm3, hr3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp2) hp2 hge_L
      (mp_pcAt_br (base + off) (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact r3)
  refine ⟨s3, hrun.mono (by omega) (by omega), hp3,
    fun r h5 h6 h7 h30 => (hr3 r).trans (hreg2 r ⟨h5, h6, h7, h30⟩),
    ((MemOnlyIn.of_mem_eq hm1 _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hm3 _ _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hm3] : rdW s3 _ = rdW s2 _).trans (hdst2 m hm)⟩

-- =====================================================================
-- Section 1: Mode A Suffix Extraction (`dualExtractSuffixUCode`, 31 instrs)
-- =====================================================================

/-- Relocatable leaf RV64IM kernel (31 instrs, 0 scratch) copying strictly upper suffix
`dst[i, j] := src[s₀ + i, s₀ + j]` (`0 ≤ i < j < k = t - s₀`) from dense `t × t` row-major
`MU` to dense `k × k` row-major `U_hi` (`L` limbs per entry).
Args: `x10 = dst`, `x11 = src`, `x12 = t`, `x13 = s₀`, `x14 = L`. Preserves ALL `IsCalleeSaved`. -/
def dualExtractSuffixUCode : List Instruction :=
  [ .base (.SUB  .x15 .x12 .x13)                   -- 0:  k = t - s0
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))        -- 1:  i = 0
  , .base (.BGEU .x16 .x15 (relBranchOff 2 30))    -- 2:  if i >= k goto 30 (ret)
  , .base (.ADDI .x17 .x16 (1 : BitVec 12))        -- 3:  j = i + 1
  , .base (.BGEU .x17 .x15 (relBranchOff 4 28))    -- 4:  if j >= k goto 28 (next i)
  , .base (.ADD  .x5  .x13 .x16)                   -- 5:  s0 + i
  , .base (.MUL  .x5  .x5  .x12)                   -- 6:  (s0 + i) * t
  , .base (.ADD  .x6  .x13 .x17)                   -- 7:  s0 + j
  , .base (.ADD  .x5  .x5  .x6)                    -- 8:  (s0 + i) * t + (s0 + j)
  , .base (.MUL  .x5  .x5  .x14)                   -- 9:  * L
  , .base (.SLLI .x5  .x5  (3#6))                  -- 10: * 8
  , .base (.ADD  .x28 .x11 .x5)                    -- 11: src_entry
  , .base (.MUL  .x5  .x16 .x15)                   -- 12: i * k
  , .base (.ADD  .x5  .x5  .x17)                   -- 13: i * k + j
  , .base (.MUL  .x5  .x5  .x14)                   -- 14: * L
  , .base (.SLLI .x5  .x5  (3#6))                  -- 15: * 8
  , .base (.ADD  .x29 .x10 .x5)                    -- 16: dst_entry
  ] ++ mpInlineCopyCode ++
  [ .base (.ADDI .x17 .x17 (1 : BitVec 12))        -- 26: j++
  , .base (.JAL  .x0  (relJalOff 27 4))            -- 27: goto 4
  , .base (.ADDI .x16 .x16 (1 : BitVec 12))        -- 28: i++
  , .base (.JAL  .x0  (relJalOff 29 2))            -- 29: goto 2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))        -- 30: ret
  ]

theorem dualExtractSuffixUCode_length : dualExtractSuffixUCode.length = 31 := rfl
theorem dualExtractSuffixUCode_encodable : dualExtractSuffixUCode.all isEncodable = true := by decide

/-- Cycle budget for `dualExtractSuffixUCode` on suffix rank `k = t - s₀` and `L` limbs/entry. -/
def extractSuffixUCyc (k L : Nat) : Nat :=
  4 + k * (5 + k * (21 + 8 * L))

private theorem dualExtract_inner_step {regions : MemoryRegions} {image : Image}
    {base dst src t s0 L i j : Nat} {s st : State}
    (hslice : SliceAt image base dualExtractSuffixUCode)
    (hdst : BufOk regions image dst ((t - s0) * (t - s0) * L) true)
    (hsrc : BufOk regions image src (t * t * L) false)
    (hdisj : dst + 8 * ((t - s0) * (t - s0) * L) ≤ src ∨ src + 8 * (t * t * L) ≤ dst)
    (hs0 : s0 < t) (ht : t ≤ 2 ^ 16) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hi : i < t - s0) (_hij : i < j) (hj : j < t - s0)
    (hpc : st.pc = pcAt (base + 4))
    (hcs : ∀ r, IsCalleeSaved r → st.getReg r = s.getReg r)
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : st.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : st.getReg .x12 = BitVec.ofNat 64 t) (hx13 : st.getReg .x13 = BitVec.ofNat 64 s0)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 L) (hx15 : st.getReg .x15 = BitVec.ofNat 64 (t - s0))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 i) (hx17 : st.getReg .x17 = BitVec.ofNat 64 j)
    (hsrc_mem : ∀ a, InRange a src (src + 8 * (t * t * L)) → rdW st a = rdW s a) :
    let k := t - s0
    let dstE := dst + 8 * ((i * k + j) * L)
    let srcE := src + 8 * (((s0 + i) * t + (s0 + j)) * L)
    ∃ st' : State, GuardedRunsLe regions image st st' (21 + 8 * L) (21 + 8 * L) ∧
      st'.pc = pcAt (base + 4) ∧
      (∀ r, IsCalleeSaved r → st'.getReg r = s.getReg r) ∧
      st'.getReg .x10 = BitVec.ofNat 64 dst ∧ st'.getReg .x11 = BitVec.ofNat 64 src ∧
      st'.getReg .x12 = BitVec.ofNat 64 t ∧ st'.getReg .x13 = BitVec.ofNat 64 s0 ∧
      st'.getReg .x14 = BitVec.ofNat 64 L ∧ st'.getReg .x15 = BitVec.ofNat 64 k ∧
      st'.getReg .x16 = BitVec.ofNat 64 i ∧ st'.getReg .x17 = BitVec.ofNat 64 (j + 1) ∧
      MemOnlyIn st st' dstE (dstE + 8 * L) ∧
      (∀ m, m < L → rdW st' (dstE + 8 * m) = rdW s (srcE + 8 * m)) := by
  dsimp only
  set k := t - s0
  have hk_le : k ≤ t := Nat.sub_le t s0
  have hsi_t : (s0 + i) * t + (s0 + j) < t * t := by
    have h1 : (s0 + i + 1) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    rw [Nat.succ_mul] at h1; omega
  have hik_j : i * k + j < k * k := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.succ_mul] at h1; omega
  have hsrc_idx : (((s0 + i) * t + (s0 + j)) + 1) * L ≤ t * t * L := Nat.mul_le_mul_right L hsi_t
  rw [Nat.succ_mul] at hsrc_idx
  have hdst_idx : ((i * k + j) + 1) * L ≤ k * k * L := Nat.mul_le_mul_right L hik_j
  rw [Nat.succ_mul] at hdst_idx
  have httL : t * t * L < 2 ^ 54 := by
    have : t * t ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul ht ht
    have : t * t * L < (2 ^ 16 * 2 ^ 16) * 2 ^ 20 := Nat.mul_lt_mul_of_le_of_lt this hL (by positivity)
    omega
  have hkkL : k * k * L < 2 ^ 54 := by
    have : k * k ≤ t * t := Nat.mul_le_mul hk_le hk_le
    have : k * k * L ≤ t * t * L := Nat.mul_le_mul_right L this
    omega
  have hlt_jk : (st.getReg .x17).toNat < (st.getReg .x15).toNat := by
    rw [hx17, hx15, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc) hpc hlt_jk
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx6_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx5_6, hr6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx5_7, hr7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hm8, hx28_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp7) hp7 (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx5_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, rt11, hp11, hm11, hx5_11, hr11⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx5_12, hr12⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, rt13, hp13, hm13, hx29_13, hr13⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp12) hp12 (by decide)
  have hkeep13 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x28 → r ≠ .x29 → t13.getReg r = st.getReg r := fun r h5 h6 h28 h29 =>
    (hr13 r h29).trans ((hr12 r h5).trans ((hr11 r h5).trans ((hr10 r h5).trans ((hr9 r h5).trans
      ((hr8 r h28).trans ((hr7 r h5).trans ((hr6 r h5).trans ((hr5 r h5).trans ((hr4 r h6).trans
        ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r))))))))))))
  have hm13 : t13.mem = st.mem :=
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have hx28_13 : t13.getReg .x28 = BitVec.ofNat 64 (src + 8 * (((s0 + i) * t + (s0 + j)) * L)) := by
    rw [hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide),
        hr9 .x28 (by decide), hx28_8, hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hx11,
        hx5_7, hx5_6, hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide),
        hr2 .x14 (by decide), hr1 .x14, hx14, hx5_5, hx6_4, hr3 .x13 (by decide), hr2 .x13 (by decide),
        hr1 .x13, hx13, hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17, hx17,
        hr4 .x5 (by decide), hx5_3, hr2 .x12 (by decide), hr1 .x12, hx12, hx5_2, hr1 .x13, hx13, hr1 .x16, hx16,
        bv64_add, bv64_add, mp_mul_bv _ _, bv64_add,
        mp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hx29_13' : t13.getReg .x29 = BitVec.ofNat 64 (dst + 8 * ((i * k + j) * L)) := by
    rw [hx29_13, hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide),
        hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide),
        hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide),
        hr1 .x10, hx10, hx5_12, hx5_11, hr10 .x14 (by decide), hr9 .x14 (by decide), hr8 .x14 (by decide),
        hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide),
        hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14, hx14, hx5_10, hr9 .x17 (by decide),
        hr8 .x17 (by decide), hr7 .x17 (by decide), hr6 .x17 (by decide), hr5 .x17 (by decide),
        hr4 .x17 (by decide), hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17, hx17,
        hx5_9, hr8 .x16 (by decide), hr7 .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide),
        hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16, hx16,
        hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15, hx15,
        mp_mul_bv _ _, bv64_add,
        mp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hsl_cp : SliceAt image (base + 17) mpInlineCopyCode :=
    hslice.of_subslice_eq (off := 17) (by decide) rfl
  have hdst_sub : BufOk regions image (dst + 8 * ((i * k + j) * L)) L true :=
    hdst.sub (off := (i * k + j) * L) (by omega)
  have hsrc_sub : BufOk regions image (src + 8 * (((s0 + i) * t + (s0 + j)) * L)) L false :=
    hsrc.sub (off := ((s0 + i) * t + (s0 + j)) * L) (by omega)
  have hdisj_sub : (dst + 8 * ((i * k + j) * L)) + 8 * L ≤ src + 8 * (((s0 + i) * t + (s0 + j)) * L) ∨
      (src + 8 * (((s0 + i) * t + (s0 + j)) * L)) + 8 * L ≤ dst + 8 * ((i * k + j) * L) := by
    rcases hdisj with h | h <;> [left; right] <;> omega
  obtain ⟨c1, rc1, hpc1, hregc1, hmemc1, hcpy⟩ :=
    mp_inline_copy_spec hsl_cp hdst_sub hsrc_sub hdisj_sub (by omega)
      (by rw [hp13]) ((hkeep13 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14) hx28_13 hx29_13'
  have hpc1' : c1.pc = pcAt (base + 26) := by rw [hpc1]
  obtain ⟨e1, re1, hpe1, hme1, hx17_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc1') hpc1' (by decide)
      ((hregc1 .x17 (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep13 .x17 (by decide) (by decide) (by decide) (by decide)).trans hx17)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpe1) hpe1
      (mp_pcAt_jl base (by omega) (by decide) (by decide))
  have hkeep_e2 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
      e2.getReg r = st.getReg r := fun r h5 h6 h7 h17 h28 h29 h30 =>
    (hre2 r).trans ((hre1 r h17).trans ((hregc1 r h5 h6 h7 h30).trans (hkeep13 r h5 h6 h28 h29)))
  have r1_13 := ((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13)
  have hrun := ((GuardedRunsLe.of_exact r1_13).thenDo rc1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpe2,
    fun r hr => (hkeep_e2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs r hr),
    (hkeep_e2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10,
    (hkeep_e2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
    (hkeep_e2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
    (hkeep_e2 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13,
    (hkeep_e2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14,
    (hkeep_e2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15,
    (hkeep_e2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16,
    (hre2 .x17).trans hx17_e1,
    ((MemOnlyIn.of_mem_eq hm13 _ _).trans hmemc1).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    fun m hm => ?_⟩
  have h1 : rdW e2 (dst + 8 * ((i * k + j) * L) + 8 * m) = rdW c1 (dst + 8 * ((i * k + j) * L) + 8 * m) := by
    unfold rdW MachineState.getMem; rw [hme2, hme1]
  have h2 : rdW t13 (src + 8 * (((s0 + i) * t + (s0 + j)) * L) + 8 * m) =
      rdW s (src + 8 * (((s0 + i) * t + (s0 + j)) * L) + 8 * m) :=
    (by unfold rdW MachineState.getMem; rw [hm13] : rdW t13 _ = rdW st _).trans
      (hsrc_mem _ ⟨by omega, by omega⟩)
  exact h1.trans ((hcpy m hm).trans h2)

/-- **Master Relocatable Spec for `dualExtractSuffixUCode` (31 instrs):**
Extracts the strictly upper suffix `U_hi[i, j] = MU[s₀ + i, s₀ + j]` (`0 ≤ i < j < t - s₀`)
into dense row-major `dst`, preserving ALL `IsCalleeSaved` and touching ONLY `dst[0..k*k*L)`. -/
theorem dualExtractSuffixU_spec {regions : MemoryRegions} {image : Image}
    {base dst src t s0 L ret : Nat} {s : State}
    (hslice : SliceAt image base dualExtractSuffixUCode)
    (hdst : BufOk regions image dst ((t - s0) * (t - s0) * L) true)
    (hsrc : BufOk regions image src (t * t * L) false)
    (hdisj : dst + 8 * ((t - s0) * (t - s0) * L) ≤ src ∨ src + 8 * (t * t * L) ≤ dst)
    (hs0 : s0 < t) (ht : t ≤ 2 ^ 16) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t) (hx13 : s.getReg .x13 = BitVec.ofNat 64 s0)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L) :
    let k := t - s0
    ∃ sf : State, GuardedRunsLe regions image s sf (extractSuffixUCyc k L) (extractSuffixUCyc k L) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * (k * k * L)) ∧
      (∀ i < k, ∀ j < k, i < j →
        getS sf (dst + 8 * ((i * k + j) * L)) L =
        getS s (src + 8 * (((s0 + i) * t + (s0 + j)) * L)) L) := by
  dsimp only
  set k := t - s0
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hp1, hm1, hx15_1, hr1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨p2, rp2, hp2, hm2, hx16_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  rw [sext12_zero] at hx16_2
  have hx15_p2 : p2.getReg .x15 = BitVec.ofNat 64 k := by
    rw [hr2 .x15 (by decide), hx15_1, hx12, hx13, mp_sub_bv (by omega) (by omega)]
  let IInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 2) ∧ (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x10 = BitVec.ofNat 64 dst ∧ st.getReg .x11 = BitVec.ofNat 64 src ∧
    st.getReg .x12 = BitVec.ofNat 64 t ∧ st.getReg .x13 = BitVec.ofNat 64 s0 ∧
    st.getReg .x14 = BitVec.ofNat 64 L ∧ st.getReg .x15 = BitVec.ofNat 64 k ∧
    st.getReg .x16 = BitVec.ofNat 64 i ∧
    MemOnlyIn s st dst (dst + 8 * (k * k * L)) ∧
    (∀ r < i, ∀ c < k, r < c →
      ∀ m < L, rdW st (dst + 8 * ((r * k + c) * L) + 8 * m) =
        rdW s (src + 8 * (((s0 + r) * t + (s0 + c)) * L) + 8 * m))
  have hi0 : IInv 0 p2 := ⟨hp2,
    fun r hr => (hr2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      (hr1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
    (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10),
    (hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11),
    (hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12),
    (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13),
    (hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14),
    hx15_p2, hx16_2, MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have histep : ∀ i st, i < k → IInv i st →
      ∃ st', GuardedRunsLe regions image st st' (5 + k * (21 + 8 * L)) (5 + k * (21 + 8 * L)) ∧
        MemOnlyIn st st' dst (dst + 8 * (k * k * L)) ∧ IInv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hcs_i, hx10_i, hx11_i, hx12_i, hx13_i, hx14_i, hx15_i, hx16_i, hmem_i, hok_i⟩
    have hlt_ik : (st.getReg .x16).toNat < (st.getReg .x15).toNat := by
      rw [hx16_i, hx15_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_i) hpc_i hlt_ik
    obtain ⟨b2, rb2, hpb2, hmb2, hx17_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpb1) hpb1 (by decide) ((hrb1 .x16).trans hx16_i) (by decide)
    let JInv : Nat → State → Prop := fun d u =>
      u.pc = pcAt (base + 4) ∧ (∀ r, IsCalleeSaved r → u.getReg r = s.getReg r) ∧
      u.getReg .x10 = BitVec.ofNat 64 dst ∧ u.getReg .x11 = BitVec.ofNat 64 src ∧
      u.getReg .x12 = BitVec.ofNat 64 t ∧ u.getReg .x13 = BitVec.ofNat 64 s0 ∧
      u.getReg .x14 = BitVec.ofNat 64 L ∧ u.getReg .x15 = BitVec.ofNat 64 k ∧
      u.getReg .x16 = BitVec.ofNat 64 i ∧ u.getReg .x17 = BitVec.ofNat 64 (i + 1 + d) ∧
      MemOnlyIn s u dst (dst + 8 * (k * k * L)) ∧
      (∀ r < i, ∀ c < k, r < c →
        ∀ m < L, rdW u (dst + 8 * ((r * k + c) * L) + 8 * m) =
          rdW s (src + 8 * (((s0 + r) * t + (s0 + c)) * L) + 8 * m)) ∧
      (∀ c, i < c → c < i + 1 + d →
        ∀ m < L, rdW u (dst + 8 * ((i * k + c) * L) + 8 * m) =
          rdW s (src + 8 * (((s0 + i) * t + (s0 + c)) * L) + 8 * m))
    have hj0 : JInv 0 b2 := ⟨hpb2,
      fun r hr => (hrb2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hrb1 r).trans (hcs_i r hr)),
      (hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_i),
      (hrb2 .x11 (by decide)).trans ((hrb1 .x11).trans hx11_i),
      (hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans hx12_i),
      (hrb2 .x13 (by decide)).trans ((hrb1 .x13).trans hx13_i),
      (hrb2 .x14 (by decide)).trans ((hrb1 .x14).trans hx14_i),
      (hrb2 .x15 (by decide)).trans ((hrb1 .x15).trans hx15_i),
      (hrb2 .x16 (by decide)).trans ((hrb1 .x16).trans hx16_i),
      by rw [hx17_b2, Nat.add_zero],
      hmem_i.trans (MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _),
      fun r hr c hc hrc m hm => (by unfold rdW MachineState.getMem; rw [hmb2, hmb1] : rdW b2 _ = rdW st _).trans (hok_i r hr c hc hrc m hm),
      fun _ h1 h2 => absurd h2 (by omega)⟩
    have hjstep : ∀ d u, d < k - (i + 1) → JInv d u →
        ∃ u', GuardedRunsLe regions image u u' (21 + 8 * L) (21 + 8 * L) ∧
          MemOnlyIn u u' dst (dst + 8 * (k * k * L)) ∧ JInv (d + 1) u' := by
      intro d u hd ⟨hpc_u, hcs_u, h10, h11, h12, h13, h14, h15, h16, h17, hms_u, hprev, hcur⟩
      have hjlt : i + 1 + d < k := by omega
      have hsrc_u : ∀ a, InRange a src (src + 8 * (t * t * L)) → rdW u a = rdW s a := fun a ⟨ha1, ha2⟩ =>
        hms_u.rdW_eq (by have := hsrc.lt_pow64; omega) (by rcases hdisj with h | h <;> omega)
      obtain ⟨u', ru', hpc', hcs', h10', h11', h12', h13', h14', h15', h16', h17', hmem', hcpy'⟩ :=
        dualExtract_inner_step hslice hdst hsrc hdisj hs0 ht hLpos hL hi (by omega) hjlt
          hpc_u hcs_u h10 h11 h12 h13 h14 h15 h16 h17 hsrc_u
      change MemOnlyIn u u' (dst + 8 * ((i * k + (i + 1 + d)) * L)) (dst + 8 * ((i * k + (i + 1 + d)) * L) + 8 * L) at hmem'
      have hidx : ((i * k + (i + 1 + d)) + 1) * L ≤ k * k * L := by
        have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
        rw [Nat.succ_mul] at h1
        exact Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hidx
      have hmem_dst : MemOnlyIn u u' dst (dst + 8 * (k * k * L)) :=
        hmem'.mono (by omega) (by omega)
      refine ⟨u', ru', hmem_dst, hpc', hcs', h10', h11', h12', h13', h14', h15', h16',
        by rw [h17', Nat.add_assoc], hms_u.trans hmem_dst, ?_, ?_⟩
      · intro r hr c hc hrc m hm
        have hlt_rc : (r * k + c + 1) * L ≤ (i * k + (i + 1 + d)) * L := by
          have h1 : (r + 1) * k ≤ i * k := Nat.mul_le_mul_right k hr; rw [Nat.succ_mul] at h1
          exact Nat.mul_le_mul_right L (by omega)
        rw [Nat.succ_mul] at hlt_rc
        exact (hmem'.rdW_eq (by have := hdst.lt_pow64; omega) (by left; omega)).trans (hprev r hr c hc hrc m hm)
      · intro c h1 h2 m hm
        by_cases hceq : c = i + 1 + d
        · subst hceq; exact hcpy' m hm
        · have hlt_c : (i * k + c + 1) * L ≤ (i * k + (i + 1 + d)) * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.succ_mul] at hlt_c
          exact (hmem'.rdW_eq (by have := hdst.lt_pow64; omega) (by left; omega)).trans (hcur c h1 (by omega) m hm)
    obtain ⟨u3, rjloop, hmj, hpc3, hcs3, h10_3, h11_3, h12_3, h13_3, h14_3, h15_3, h16_3, h17_3, hms_3, hprev3, hcur3⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
        (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) (k - (i + 1)) hjstep hj0
    have hge_j : (u3.getReg .x15).toNat ≤ (u3.getReg .x17).toNat := by
      rw [h17_3, h15_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3 hge_j (mp_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨e2, re2, hpe2, hme2, hx16_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpe1) hpe1 (by decide) ((hre1 .x16).trans h16_3) (by decide)
    obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpe2) hpe2 (mp_pcAt_jl base (by omega) (by decide) (by decide))
    have hcyc_le : (k - (i + 1)) * (21 + 8 * L) ≤ k * (21 + 8 * L) := Nat.mul_le_mul_right _ (by omega)
    have hrun := ((GuardedRunsLe.of_exact (rb1.thenDo rb2)).thenDo rjloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
    have hm_e : e3.mem = u3.mem := hme3.trans (hme2.trans hme1)
    refine ⟨e3, hrun.mono (by omega) (by omega),
      ((MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _).trans hmj).trans (MemOnlyIn.of_mem_eq hm_e _ _),
      hpe3,
      fun r hr => (hre3 r).trans ((hre2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hre1 r).trans (hcs3 r hr))),
      (hre3 .x10).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10).trans h10_3)),
      (hre3 .x11).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11).trans h11_3)),
      (hre3 .x12).trans ((hre2 .x12 (by decide)).trans ((hre1 .x12).trans h12_3)),
      (hre3 .x13).trans ((hre2 .x13 (by decide)).trans ((hre1 .x13).trans h13_3)),
      (hre3 .x14).trans ((hre2 .x14 (by decide)).trans ((hre1 .x14).trans h14_3)),
      (hre3 .x15).trans ((hre2 .x15 (by decide)).trans ((hre1 .x15).trans h15_3)),
      (hre3 .x16).trans hx16_e2,
      hms_3.trans (MemOnlyIn.of_mem_eq hm_e _ _), ?_⟩
    intro r hr c hc hrc m hm
    have heq : rdW e3 (dst + 8 * ((r * k + c) * L) + 8 * m) = rdW u3 (dst + 8 * ((r * k + c) * L) + 8 * m) := by
      unfold rdW MachineState.getMem; rw [hm_e]
    rw [heq]
    by_cases hri : r = i
    · subst hri; exact hcur3 c hrc (by omega) m hm
    · exact hprev3 r (by omega) c hc hrc m hm
  obtain ⟨p3, riloop, hmi, hp3, hcs3, _, _, _, _, _, hx15_3, hx16_3, hms_3, hok3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) k histep hi0
  have hge_i : (p3.getReg .x15).toNat ≤ (p3.getReg .x16).toNat := by
    rw [hx16_3, hx15_3, bv64_toNat_eq (by omega)]
  obtain ⟨p4, rp4, hp4, hm4, hr4⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp3) hp3 hge_i (mp_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hp4) hp4 ((hr4 .x1).trans ((hcs3 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact (rp1.thenDo rp2)).thenDo riloop).thenDo (GuardedRunsLe.of_exact (rp4.thenDo rsf))
  refine ⟨sf, hrun.mono (by unfold extractSuffixUCyc; omega) (by unfold extractSuffixUCyc; omega),
    hpf, fun r hr => (hrf r).trans ((hr4 r).trans (hcs3 r hr)),
    hms_3.trans (MemOnlyIn.of_mem_eq (hmf.trans hm4) _ _), ?_⟩
  intro i hi j hj hij
  exact getS_congr_ptr fun m hm =>
    (by unfold rdW MachineState.getMem; rw [hmf, hm4] : rdW sf _ = rdW p3 _).trans (hok3 i hi j hj hij m hm)

-- =====================================================================
-- Section 2: Mode B Reversed Suffix `W_fp` (`dualReverseWCode`, 32 instrs)
-- =====================================================================

/-- Relocatable leaf RV64IM kernel (32 instrs, 0 scratch) building Mode B reversed strictly upper
`W_fp[i, j] := MU[(t - 1) - j, (t - 1) - i]` (`0 ≤ i < j < k = t - s₀`, note
`(t - 1) - j = s₀ + (k - 1 - j)`) directly into `W_ptr` for `dualWtuSolveCode`.
Args: `x10 = dst`, `x11 = src`, `x12 = t`, `x13 = s₀`, `x14 = L`. Preserves ALL `IsCalleeSaved`. -/
def dualReverseWCode : List Instruction :=
  [ .base (.SUB  .x15 .x12 .x13)                   -- 0:  k = t - s0
  , .base (.ADDI .x31 .x12 (BitVec.ofInt 12 (-1))) -- 1:  t - 1
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))        -- 2:  i = 0
  , .base (.BGEU .x16 .x15 (relBranchOff 3 31))    -- 3:  if i >= k goto 31 (ret)
  , .base (.ADDI .x17 .x16 (1 : BitVec 12))        -- 4:  j = i + 1
  , .base (.BGEU .x17 .x15 (relBranchOff 5 29))    -- 5:  if j >= k goto 29 (next i)
  , .base (.SUB  .x5  .x31 .x17)                   -- 6:  r_src = (t - 1) - j
  , .base (.MUL  .x5  .x5  .x12)                   -- 7:  r_src * t
  , .base (.SUB  .x6  .x31 .x16)                   -- 8:  c_src = (t - 1) - i
  , .base (.ADD  .x5  .x5  .x6)                    -- 9:  r_src * t + c_src
  , .base (.MUL  .x5  .x5  .x14)                   -- 10: * L
  , .base (.SLLI .x5  .x5  (3#6))                  -- 11: * 8
  , .base (.ADD  .x28 .x11 .x5)                    -- 12: src_entry
  , .base (.MUL  .x5  .x16 .x15)                   -- 13: i * k
  , .base (.ADD  .x5  .x5  .x17)                   -- 14: i * k + j
  , .base (.MUL  .x5  .x5  .x14)                   -- 15: * L
  , .base (.SLLI .x5  .x5  (3#6))                  -- 16: * 8
  , .base (.ADD  .x29 .x10 .x5)                    -- 17: dst_entry
  ] ++ mpInlineCopyCode ++
  [ .base (.ADDI .x17 .x17 (1 : BitVec 12))        -- 27: j++
  , .base (.JAL  .x0  (relJalOff 28 5))            -- 28: goto 5
  , .base (.ADDI .x16 .x16 (1 : BitVec 12))        -- 29: i++
  , .base (.JAL  .x0  (relJalOff 30 3))            -- 30: goto 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))        -- 31: ret
  ]

theorem dualReverseWCode_length : dualReverseWCode.length = 32 := rfl
theorem dualReverseWCode_encodable : dualReverseWCode.all isEncodable = true := by decide

/-- Cycle budget for `dualReverseWCode`. -/
def reverseWCyc (k L : Nat) : Nat :=
  5 + k * (5 + k * (21 + 8 * L))

private theorem dualReverseW_inner_step {regions : MemoryRegions} {image : Image}
    {base dst src t s0 L i j : Nat} {s st : State}
    (hslice : SliceAt image base dualReverseWCode)
    (hdst : BufOk regions image dst ((t - s0) * (t - s0) * L) true)
    (hsrc : BufOk regions image src (t * t * L) false)
    (hdisj : dst + 8 * ((t - s0) * (t - s0) * L) ≤ src ∨ src + 8 * (t * t * L) ≤ dst)
    (hs0 : s0 < t) (ht : t ≤ 2 ^ 16) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hi : i < t - s0) (_hij : i < j) (hj : j < t - s0)
    (hpc : st.pc = pcAt (base + 5))
    (hcs : ∀ r, IsCalleeSaved r → st.getReg r = s.getReg r)
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : st.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : st.getReg .x12 = BitVec.ofNat 64 t) (hx13 : st.getReg .x13 = BitVec.ofNat 64 s0)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 L) (hx15 : st.getReg .x15 = BitVec.ofNat 64 (t - s0))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 i) (hx17 : st.getReg .x17 = BitVec.ofNat 64 j)
    (hx31 : st.getReg .x31 = BitVec.ofNat 64 (t - 1))
    (hsrc_mem : ∀ a, InRange a src (src + 8 * (t * t * L)) → rdW st a = rdW s a) :
    let k := t - s0
    let dstE := dst + 8 * ((i * k + j) * L)
    let srcE := src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L)
    ∃ st' : State, GuardedRunsLe regions image st st' (21 + 8 * L) (21 + 8 * L) ∧
      st'.pc = pcAt (base + 5) ∧
      (∀ r, IsCalleeSaved r → st'.getReg r = s.getReg r) ∧
      st'.getReg .x10 = BitVec.ofNat 64 dst ∧ st'.getReg .x11 = BitVec.ofNat 64 src ∧
      st'.getReg .x12 = BitVec.ofNat 64 t ∧ st'.getReg .x13 = BitVec.ofNat 64 s0 ∧
      st'.getReg .x14 = BitVec.ofNat 64 L ∧ st'.getReg .x15 = BitVec.ofNat 64 k ∧
      st'.getReg .x16 = BitVec.ofNat 64 i ∧ st'.getReg .x17 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x31 = BitVec.ofNat 64 (t - 1) ∧
      MemOnlyIn st st' dstE (dstE + 8 * L) ∧
      (∀ m, m < L → rdW st' (dstE + 8 * m) = rdW s (srcE + 8 * m)) := by
  dsimp only
  set k := t - s0
  have hk_le : k ≤ t := Nat.sub_le t s0
  have hr_lt : (t - 1) - j < t := by omega
  have hc_lt : (t - 1) - i < t := by omega
  have hrc_t : ((t - 1) - j) * t + ((t - 1) - i) < t * t := by
    have h1 : ((t - 1) - j + 1) * t ≤ t * t := Nat.mul_le_mul_right t hr_lt
    rw [Nat.succ_mul] at h1; omega
  have hik_j : i * k + j < k * k := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at h1; omega
  have hsrc_idx : ((((t - 1) - j) * t + ((t - 1) - i)) + 1) * L ≤ t * t * L := Nat.mul_le_mul_right L hrc_t
  rw [Nat.succ_mul] at hsrc_idx
  have hdst_idx : ((i * k + j) + 1) * L ≤ k * k * L := Nat.mul_le_mul_right L hik_j
  rw [Nat.succ_mul] at hdst_idx
  have httL : t * t * L < 2 ^ 54 := by
    have : t * t ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul ht ht
    have : t * t * L < (2 ^ 16 * 2 ^ 16) * 2 ^ 20 := Nat.mul_lt_mul_of_le_of_lt this hL (by positivity)
    omega
  have hkkL : k * k * L < 2 ^ 54 := by
    have : k * k ≤ t * t := Nat.mul_le_mul hk_le hk_le
    have : k * k * L ≤ t * t * L := Nat.mul_le_mul_right L this
    omega
  have hlt_jk : (st.getReg .x17).toNat < (st.getReg .x15).toNat := by
    rw [hx17, hx15, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc) hpc hlt_jk
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx6_4, hr4⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx5_6, hr6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx5_7, hr7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hm8, hx28_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp7) hp7 (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx5_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, rt11, hp11, hm11, hx5_11, hr11⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx5_12, hr12⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, rt13, hp13, hm13, hx29_13, hr13⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hp12) hp12 (by decide)
  have hkeep13 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x28 → r ≠ .x29 → t13.getReg r = st.getReg r := fun r h5 h6 h28 h29 =>
    (hr13 r h29).trans ((hr12 r h5).trans ((hr11 r h5).trans ((hr10 r h5).trans ((hr9 r h5).trans
      ((hr8 r h28).trans ((hr7 r h5).trans ((hr6 r h5).trans ((hr5 r h5).trans ((hr4 r h6).trans
        ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r))))))))))))
  have hm13 : t13.mem = st.mem :=
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have hx28_13 : t13.getReg .x28 = BitVec.ofNat 64 (src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L)) := by
    rw [hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide),
        hr9 .x28 (by decide), hx28_8, hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hx11,
        hx5_7, hx5_6, hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide),
        hr2 .x14 (by decide), hr1 .x14, hx14, hx5_5, hx6_4, hr3 .x31 (by decide), hr2 .x31 (by decide),
        hr1 .x31, hx31, hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16, hx16,
        hr4 .x5 (by decide), hx5_3, hr2 .x12 (by decide), hr1 .x12, hx12, hx5_2, hr1 .x31, hx31, hr1 .x17, hx17,
        mp_sub_bv (by omega) (by omega), mp_sub_bv (by omega) (by omega),
        mp_mul_bv _ _, bv64_add,
        mp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hx29_13' : t13.getReg .x29 = BitVec.ofNat 64 (dst + 8 * ((i * k + j) * L)) := by
    rw [hx29_13, hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide),
        hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide),
        hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide),
        hr1 .x10, hx10, hx5_12, hx5_11, hr10 .x14 (by decide), hr9 .x14 (by decide), hr8 .x14 (by decide),
        hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide),
        hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14, hx14, hx5_10, hr9 .x17 (by decide),
        hr8 .x17 (by decide), hr7 .x17 (by decide), hr6 .x17 (by decide), hr5 .x17 (by decide),
        hr4 .x17 (by decide), hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17, hx17,
        hx5_9, hr8 .x16 (by decide), hr7 .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide),
        hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16, hx16,
        hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15, hx15,
        mp_mul_bv _ _, bv64_add,
        mp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hsl_cp : SliceAt image (base + 18) mpInlineCopyCode :=
    hslice.of_subslice_eq (off := 18) (by decide) rfl
  have hdst_sub : BufOk regions image (dst + 8 * ((i * k + j) * L)) L true :=
    hdst.sub (off := (i * k + j) * L) (by omega)
  have hsrc_sub : BufOk regions image (src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L)) L false :=
    hsrc.sub (off := (((t - 1) - j) * t + ((t - 1) - i)) * L) (by omega)
  have hdisj_sub : (dst + 8 * ((i * k + j) * L)) + 8 * L ≤ src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L) ∨
      (src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L)) + 8 * L ≤ dst + 8 * ((i * k + j) * L) := by
    rcases hdisj with h | h <;> [left; right] <;> omega
  obtain ⟨c1, rc1, hpc1, hregc1, hmemc1, hcpy⟩ :=
    mp_inline_copy_spec hsl_cp hdst_sub hsrc_sub hdisj_sub (by omega)
      (by rw [hp13]) ((hkeep13 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14) hx28_13 hx29_13'
  have hpc1' : c1.pc = pcAt (base + 27) := by rw [hpc1]
  obtain ⟨e1, re1, hpe1, hme1, hx17_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc1') hpc1' (by decide)
      ((hregc1 .x17 (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep13 .x17 (by decide) (by decide) (by decide) (by decide)).trans hx17)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpe1) hpe1
      (mp_pcAt_jl base (by omega) (by decide) (by decide))
  have hkeep_e2 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
      e2.getReg r = st.getReg r := fun r h5 h6 h7 h17 h28 h29 h30 =>
    (hre2 r).trans ((hre1 r h17).trans ((hregc1 r h5 h6 h7 h30).trans (hkeep13 r h5 h6 h28 h29)))
  have r1_13 := ((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13)
  have hrun := ((GuardedRunsLe.of_exact r1_13).thenDo rc1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpe2,
    fun r hr => (hkeep_e2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs r hr),
    (hkeep_e2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10,
    (hkeep_e2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
    (hkeep_e2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
    (hkeep_e2 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13,
    (hkeep_e2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14,
    (hkeep_e2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15,
    (hkeep_e2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16,
    (hre2 .x17).trans hx17_e1,
    (hkeep_e2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx31,
    ((MemOnlyIn.of_mem_eq hm13 _ _).trans hmemc1).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    fun m hm => ?_⟩
  have h1 : rdW e2 (dst + 8 * ((i * k + j) * L) + 8 * m) = rdW c1 (dst + 8 * ((i * k + j) * L) + 8 * m) := by
    unfold rdW MachineState.getMem; rw [hme2, hme1]
  have h2 : rdW t13 (src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L) + 8 * m) =
      rdW s (src + 8 * ((((t - 1) - j) * t + ((t - 1) - i)) * L) + 8 * m) :=
    (by unfold rdW MachineState.getMem; rw [hm13] : rdW t13 _ = rdW st _).trans
      (hsrc_mem _ ⟨by omega, by omega⟩)
  exact h1.trans ((hcpy m hm).trans h2)

/-- **Master Relocatable Spec for `dualReverseWCode` (32 instrs):**
Builds Mode B's reversed strictly upper factor `W_fp[i, j] = MU[s₀ + (k - 1 - j), s₀ + (k - 1 - i)]`
(`0 ≤ i < j < k = t - s₀`) directly in dense row-major `dst`, preserving ALL `IsCalleeSaved`
and touching ONLY `dst[0..k*k*L)`. -/
theorem dualReverseW_spec {regions : MemoryRegions} {image : Image}
    {base dst src t s0 L ret : Nat} {s : State}
    (hslice : SliceAt image base dualReverseWCode)
    (hdst : BufOk regions image dst ((t - s0) * (t - s0) * L) true)
    (hsrc : BufOk regions image src (t * t * L) false)
    (hdisj : dst + 8 * ((t - s0) * (t - s0) * L) ≤ src ∨ src + 8 * (t * t * L) ≤ dst)
    (hs0 : s0 < t) (ht : t ≤ 2 ^ 16) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t) (hx13 : s.getReg .x13 = BitVec.ofNat 64 s0)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L) :
    let k := t - s0
    ∃ sf : State, GuardedRunsLe regions image s sf (reverseWCyc k L) (reverseWCyc k L) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * (k * k * L)) ∧
      (∀ i < k, ∀ j < k, i < j →
        getS sf (dst + 8 * ((i * k + j) * L)) L =
        getS s (src + 8 * (((s0 + (k - 1 - j)) * t + (s0 + (k - 1 - i))) * L)) L) := by
  dsimp only
  set k := t - s0
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hp1, hm1, hx15_1, hr1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨p2, rp2, hp2, hm2, hx31_2, hr2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨p3, rp3, hp3, hm3, hx16_3, hr3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  rw [sext12_zero] at hx16_3
  have hx15_p3 : p3.getReg .x15 = BitVec.ofNat 64 k := by
    rw [hr3 .x15 (by decide), hr2 .x15 (by decide), hx15_1, hx12, hx13, mp_sub_bv (by omega) (by omega)]
  have hx31_p3 : p3.getReg .x31 = BitVec.ofNat 64 (t - 1) := by
    rw [hr3 .x31 (by decide), hx31_2, hr1 .x12 (by decide), hx12, mp_addi_neg1_bv (by omega) (by omega)]
  let IInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 3) ∧ (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x10 = BitVec.ofNat 64 dst ∧ st.getReg .x11 = BitVec.ofNat 64 src ∧
    st.getReg .x12 = BitVec.ofNat 64 t ∧ st.getReg .x13 = BitVec.ofNat 64 s0 ∧
    st.getReg .x14 = BitVec.ofNat 64 L ∧ st.getReg .x15 = BitVec.ofNat 64 k ∧
    st.getReg .x16 = BitVec.ofNat 64 i ∧ st.getReg .x31 = BitVec.ofNat 64 (t - 1) ∧
    MemOnlyIn s st dst (dst + 8 * (k * k * L)) ∧
    (∀ r < i, ∀ c < k, r < c →
      ∀ m < L, rdW st (dst + 8 * ((r * k + c) * L) + 8 * m) =
        rdW s (src + 8 * ((((t - 1) - c) * t + ((t - 1) - r)) * L) + 8 * m))
  have hi0 : IInv 0 p3 := ⟨hp3,
    fun r hr => (hr3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hr2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hr1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))),
    (hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)),
    (hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)),
    (hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)),
    (hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)),
    (hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)),
    hx15_p3, hx16_3, hx31_p3, MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) _ _,
    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have histep : ∀ i st, i < k → IInv i st →
      ∃ st', GuardedRunsLe regions image st st' (5 + k * (21 + 8 * L)) (5 + k * (21 + 8 * L)) ∧
        MemOnlyIn st st' dst (dst + 8 * (k * k * L)) ∧ IInv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hcs_i, hx10_i, hx11_i, hx12_i, hx13_i, hx14_i, hx15_i, hx16_i, hx31_i, hmem_i, hok_i⟩
    have hlt_ik : (st.getReg .x16).toNat < (st.getReg .x15).toNat := by
      rw [hx16_i, hx15_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_i) hpc_i hlt_ik
    obtain ⟨b2, rb2, hpb2, hmb2, hx17_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpb1) hpb1 (by decide) ((hrb1 .x16).trans hx16_i) (by decide)
    let JInv : Nat → State → Prop := fun d u =>
      u.pc = pcAt (base + 5) ∧ (∀ r, IsCalleeSaved r → u.getReg r = s.getReg r) ∧
      u.getReg .x10 = BitVec.ofNat 64 dst ∧ u.getReg .x11 = BitVec.ofNat 64 src ∧
      u.getReg .x12 = BitVec.ofNat 64 t ∧ u.getReg .x13 = BitVec.ofNat 64 s0 ∧
      u.getReg .x14 = BitVec.ofNat 64 L ∧ u.getReg .x15 = BitVec.ofNat 64 k ∧
      u.getReg .x16 = BitVec.ofNat 64 i ∧ u.getReg .x17 = BitVec.ofNat 64 (i + 1 + d) ∧
      u.getReg .x31 = BitVec.ofNat 64 (t - 1) ∧
      MemOnlyIn s u dst (dst + 8 * (k * k * L)) ∧
      (∀ r < i, ∀ c < k, r < c →
        ∀ m < L, rdW u (dst + 8 * ((r * k + c) * L) + 8 * m) =
          rdW s (src + 8 * ((((t - 1) - c) * t + ((t - 1) - r)) * L) + 8 * m)) ∧
      (∀ c, i < c → c < i + 1 + d →
        ∀ m < L, rdW u (dst + 8 * ((i * k + c) * L) + 8 * m) =
          rdW s (src + 8 * ((((t - 1) - c) * t + ((t - 1) - i)) * L) + 8 * m))
    have hj0 : JInv 0 b2 := ⟨hpb2,
      fun r hr => (hrb2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hrb1 r).trans (hcs_i r hr)),
      (hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_i),
      (hrb2 .x11 (by decide)).trans ((hrb1 .x11).trans hx11_i),
      (hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans hx12_i),
      (hrb2 .x13 (by decide)).trans ((hrb1 .x13).trans hx13_i),
      (hrb2 .x14 (by decide)).trans ((hrb1 .x14).trans hx14_i),
      (hrb2 .x15 (by decide)).trans ((hrb1 .x15).trans hx15_i),
      (hrb2 .x16 (by decide)).trans ((hrb1 .x16).trans hx16_i),
      by rw [hx17_b2, Nat.add_zero],
      (hrb2 .x31 (by decide)).trans ((hrb1 .x31).trans hx31_i),
      hmem_i.trans (MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _),
      fun r hr c hc hrc m hm => (by unfold rdW MachineState.getMem; rw [hmb2, hmb1] : rdW b2 _ = rdW st _).trans (hok_i r hr c hc hrc m hm),
      fun _ h1 h2 => absurd h2 (by omega)⟩
    have hjstep : ∀ d u, d < k - (i + 1) → JInv d u →
        ∃ u', GuardedRunsLe regions image u u' (21 + 8 * L) (21 + 8 * L) ∧
          MemOnlyIn u u' dst (dst + 8 * (k * k * L)) ∧ JInv (d + 1) u' := by
      intro d u hd ⟨hpc_u, hcs_u, h10, h11, h12, h13, h14, h15, h16, h17, h31, hms_u, hprev, hcur⟩
      have hjlt : i + 1 + d < k := by omega
      have hsrc_u : ∀ a, InRange a src (src + 8 * (t * t * L)) → rdW u a = rdW s a := fun a ⟨ha1, ha2⟩ =>
        hms_u.rdW_eq (by have := hsrc.lt_pow64; omega) (by rcases hdisj with h | h <;> omega)
      obtain ⟨u', ru', hpc', hcs', h10', h11', h12', h13', h14', h15', h16', h17', h31', hmem', hcpy'⟩ :=
        dualReverseW_inner_step hslice hdst hsrc hdisj hs0 ht hLpos hL hi (by omega) hjlt
          hpc_u hcs_u h10 h11 h12 h13 h14 h15 h16 h17 h31 hsrc_u
      change MemOnlyIn u u' (dst + 8 * ((i * k + (i + 1 + d)) * L)) (dst + 8 * ((i * k + (i + 1 + d)) * L) + 8 * L) at hmem'
      have hidx : ((i * k + (i + 1 + d)) + 1) * L ≤ k * k * L := by
        have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
        rw [Nat.succ_mul] at h1
        exact Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hidx
      have hmem_dst : MemOnlyIn u u' dst (dst + 8 * (k * k * L)) :=
        hmem'.mono (by omega) (by omega)
      refine ⟨u', ru', hmem_dst, hpc', hcs', h10', h11', h12', h13', h14', h15', h16',
        by rw [h17', Nat.add_assoc], h31', hms_u.trans hmem_dst, ?_, ?_⟩
      · intro r hr c hc hrc m hm
        have hlt_rc : (r * k + c + 1) * L ≤ (i * k + (i + 1 + d)) * L := by
          have h1 : (r + 1) * k ≤ i * k := Nat.mul_le_mul_right k hr; rw [Nat.succ_mul] at h1
          exact Nat.mul_le_mul_right L (by omega)
        rw [Nat.succ_mul] at hlt_rc
        exact (hmem'.rdW_eq (by have := hdst.lt_pow64; omega) (by left; omega)).trans (hprev r hr c hc hrc m hm)
      · intro c h1 h2 m hm
        by_cases hceq : c = i + 1 + d
        · subst hceq; exact hcpy' m hm
        · have hlt_c : (i * k + c + 1) * L ≤ (i * k + (i + 1 + d)) * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.succ_mul] at hlt_c
          exact (hmem'.rdW_eq (by have := hdst.lt_pow64; omega) (by left; omega)).trans (hcur c h1 (by omega) m hm)
    obtain ⟨u3, rjloop, hmj, hpc3, hcs3, h10_3, h11_3, h12_3, h13_3, h14_3, h15_3, h16_3, h17_3, h31_3, hms_3, hprev3, hcur3⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
        (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) (k - (i + 1)) hjstep hj0
    have hge_j : (u3.getReg .x15).toNat ≤ (u3.getReg .x17).toNat := by
      rw [h17_3, h15_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc3) hpc3 hge_j (mp_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨e2, re2, hpe2, hme2, hx16_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpe1) hpe1 (by decide) ((hre1 .x16).trans h16_3) (by decide)
    obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpe2) hpe2 (mp_pcAt_jl base (by omega) (by decide) (by decide))
    have hcyc_le : (k - (i + 1)) * (21 + 8 * L) ≤ k * (21 + 8 * L) := Nat.mul_le_mul_right _ (by omega)
    have hrun := ((GuardedRunsLe.of_exact (rb1.thenDo rb2)).thenDo rjloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
    have hm_e : e3.mem = u3.mem := hme3.trans (hme2.trans hme1)
    refine ⟨e3, hrun.mono (by omega) (by omega),
      ((MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _).trans hmj).trans (MemOnlyIn.of_mem_eq hm_e _ _),
      hpe3,
      fun r hr => (hre3 r).trans ((hre2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((hre1 r).trans (hcs3 r hr))),
      (hre3 .x10).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10).trans h10_3)),
      (hre3 .x11).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11).trans h11_3)),
      (hre3 .x12).trans ((hre2 .x12 (by decide)).trans ((hre1 .x12).trans h12_3)),
      (hre3 .x13).trans ((hre2 .x13 (by decide)).trans ((hre1 .x13).trans h13_3)),
      (hre3 .x14).trans ((hre2 .x14 (by decide)).trans ((hre1 .x14).trans h14_3)),
      (hre3 .x15).trans ((hre2 .x15 (by decide)).trans ((hre1 .x15).trans h15_3)),
      (hre3 .x16).trans hx16_e2,
      (hre3 .x31).trans ((hre2 .x31 (by decide)).trans ((hre1 .x31).trans h31_3)),
      hms_3.trans (MemOnlyIn.of_mem_eq hm_e _ _), ?_⟩
    intro r hr c hc hrc m hm
    have heq : rdW e3 (dst + 8 * ((r * k + c) * L) + 8 * m) = rdW u3 (dst + 8 * ((r * k + c) * L) + 8 * m) := by
      unfold rdW MachineState.getMem; rw [hm_e]
    rw [heq]
    by_cases hri : r = i
    · subst hri; exact hcur3 c hrc (by omega) m hm
    · exact hprev3 r (by omega) c hc hrc m hm
  obtain ⟨p4, riloop, _, hp4, hcs4, _, _, _, _, _, hx15_4, hx16_4, _, hms_4, hok4⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) k histep hi0
  have hge_i : (p4.getReg .x15).toNat ≤ (p4.getReg .x16).toNat := by
    rw [hx16_4, hx15_4, bv64_toNat_eq (by omega)]
  obtain ⟨p5, rp5, hp5, hm5, hr5⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp4) hp4 hge_i (mp_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hp5) hp5 ((hr5 .x1).trans ((hcs4 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3)).thenDo riloop).thenDo (GuardedRunsLe.of_exact (rp5.thenDo rsf))
  refine ⟨sf, hrun.mono (by unfold reverseWCyc; omega) (by unfold reverseWCyc; omega),
    hpf, fun r hr => (hrf r).trans ((hr5 r).trans (hcs4 r hr)),
    hms_4.trans (MemOnlyIn.of_mem_eq (hmf.trans hm5) _ _), ?_⟩
  intro i hi j hj hij
  have hr_eq : (t - 1) - j = s0 + (k - 1 - j) := by omega
  have hc_eq : (t - 1) - i = s0 + (k - 1 - i) := by omega
  rw [← hr_eq, ← hc_eq]
  exact getS_congr_ptr fun m hm =>
    (by unfold rdW MachineState.getMem; rw [hmf, hm5] : rdW sf _ = rdW p4 _).trans (hok4 i hi j hj hij m hm)

-- =====================================================================
-- Section 3: High-to-Low `U_hi → U_lo` Rounding (`dualPrepULoCode`, 63 instrs)
-- =====================================================================

/-- Descriptor layout for `dualPrepULoCode` (`7` dwords at `desc_ptr`):
`[k, L_hi, L_lo, sh, u_hi_ptr, u_lo_ptr, save_ptr]`. -/
structure PrepULoDesc where
  desc_ptr : Nat
  k        : Nat
  L_hi     : Nat
  L_lo     : Nat
  sh       : Nat
  u_hi_ptr : Nat
  u_lo_ptr : Nat
  save_ptr : Nat
  deriving DecidableEq, Repr

namespace PrepULoDesc

def ModRange (d : PrepULoDesc) (a : Nat) : Prop :=
  InRange a d.u_lo_ptr (d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo)) ∨
  InRange a d.save_ptr (d.save_ptr + 56)

def Matches (d : PrepULoDesc) (s : State) : Prop :=
  rdW s (d.desc_ptr + 0)  = BitVec.ofNat 64 d.k ∧
  rdW s (d.desc_ptr + 8)  = BitVec.ofNat 64 d.L_hi ∧
  rdW s (d.desc_ptr + 16) = BitVec.ofNat 64 d.L_lo ∧
  rdW s (d.desc_ptr + 24) = BitVec.ofNat 64 d.sh ∧
  rdW s (d.desc_ptr + 32) = BitVec.ofNat 64 d.u_hi_ptr ∧
  rdW s (d.desc_ptr + 40) = BitVec.ofNat 64 d.u_lo_ptr ∧
  rdW s (d.desc_ptr + 48) = BitVec.ofNat 64 d.save_ptr

structure Ok (d : PrepULoDesc) (regions : MemoryRegions) (image : Image) : Prop where
  hk_bound   : d.k ≤ 2 ^ 16
  hLlo_pos   : 0 < d.L_lo
  hfit_in    : d.sh + d.L_lo ≤ d.L_hi
  hLhi_bound : d.L_hi < 2 ^ 20
  hdesc      : BufOk regions image d.desc_ptr 7 false
  huhi       : BufOk regions image d.u_hi_ptr (d.k * d.k * d.L_hi) false
  hulo       : BufOk regions image d.u_lo_ptr (d.k * d.k * d.L_lo) true
  hsave      : BufOk regions image d.save_ptr 7 true
  hdisj_dh   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.desc_ptr ∨ d.desc_ptr + 56 ≤ d.u_lo_ptr
  hdisj_ds   : d.save_ptr + 56 ≤ d.desc_ptr ∨ d.desc_ptr + 56 ≤ d.save_ptr
  hdisj_lh   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.u_hi_ptr ∨ d.u_hi_ptr + 8 * (d.k * d.k * d.L_hi) ≤ d.u_lo_ptr
  hdisj_sh   : d.save_ptr + 56 ≤ d.u_hi_ptr ∨ d.u_hi_ptr + 8 * (d.k * d.k * d.L_hi) ≤ d.save_ptr
  hdisj_ls   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.save_ptr ∨ d.save_ptr + 56 ≤ d.u_lo_ptr

end PrepULoDesc

/-- Main body of `dualPrepULoCode` (42 instrs); `biRoundShiftWordsCode` sits at offset `42`. -/
def dualPrepULoMainCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (BitVec.ofNat 12 48))        -- 0:  save_ptr
  , .base (.SD   .x5  .x1  (BitVec.ofNat 12 0))         -- 1:  save ra
  , .base (.SD   .x5  .x8  (BitVec.ofNat 12 8))         -- 2:  save s0
  , .base (.SD   .x5  .x9  (BitVec.ofNat 12 16))        -- 3:  save s1
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 24))        -- 4:  save s2
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 32))        -- 5:  save s3
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 40))        -- 6:  save s4
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 48))        -- 7:  save s5
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))             -- 8:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))             -- 9:  s1 = save_ptr
  , .base (.LD   .x18 .x8  (BitVec.ofNat 12 0))         -- 10: s2 = k
  , .base (.LD   .x21 .x8  (BitVec.ofNat 12 16))        -- 11: s5 = L_lo
  , .base (.ADDI .x19 .x0  (0 : BitVec 12))             -- 12: s3 = i = 0
  , .base (.BGEU .x19 .x18 (relBranchOff 13 34))        -- 13: if i >= k goto 34
  , .base (.ADDI .x20 .x19 (1 : BitVec 12))             -- 14: s4 = j = i + 1
  , .base (.BGEU .x20 .x18 (relBranchOff 15 32))        -- 15: if j >= k goto 32
  , .base (.MUL  .x5  .x19 .x18)                        -- 16: i * k
  , .base (.ADD  .x5  .x5  .x20)                        -- 17: i * k + j
  , .base (.MUL  .x6  .x5  .x21)                        -- 18: (i*k+j) * L_lo
  , .base (.SLLI .x6  .x6  (3#6))                       -- 19: * 8
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 40))        -- 20: u_lo_ptr
  , .base (.ADD  .x10 .x7  .x6)                         -- 21: u_lo_entry
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 8))         -- 22: L_hi
  , .base (.MUL  .x5  .x5  .x6)                         -- 23: (i*k+j) * L_hi
  , .base (.SLLI .x5  .x5  (3#6))                       -- 24: * 8
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 32))        -- 25: u_hi_ptr
  , .base (.ADD  .x11 .x7  .x5)                         -- 26: u_hi_entry
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 24))        -- 27: sh
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))             -- 28: L_lo
  , .base (.JAL  .x1  (relJalOff 29 42))                -- 29: biRoundShiftWords
  , .base (.ADDI .x20 .x20 (1 : BitVec 12))             -- 30: j++
  , .base (.JAL  .x0  (relJalOff 31 15))                -- 31: goto 15
  , .base (.ADDI .x19 .x19 (1 : BitVec 12))             -- 32: i++
  , .base (.JAL  .x0  (relJalOff 33 13))                -- 33: goto 13
  , .base (.LD   .x1  .x9  (BitVec.ofNat 12 0))         -- 34: restore ra
  , .base (.LD   .x8  .x9  (BitVec.ofNat 12 8))         -- 35: restore s0
  , .base (.LD   .x18 .x9  (BitVec.ofNat 12 24))        -- 36: restore s2
  , .base (.LD   .x19 .x9  (BitVec.ofNat 12 32))        -- 37: restore s3
  , .base (.LD   .x20 .x9  (BitVec.ofNat 12 40))        -- 38: restore s4
  , .base (.LD   .x21 .x9  (BitVec.ofNat 12 48))        -- 39: restore s5
  , .base (.LD   .x9  .x9  (BitVec.ofNat 12 16))        -- 40: restore s1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))             -- 41: ret
  ]

/-- Full relocatable `U_hi → U_lo` rounding kernel (63 instrs = 42 main + 21 `biRoundShiftWordsCode`). -/
def dualPrepULoCode : List Instruction :=
  dualPrepULoMainCode ++ biRoundShiftWordsCode

theorem dualPrepULoMainCode_length : dualPrepULoMainCode.length = 42 := rfl
theorem dualPrepULoCode_length : dualPrepULoCode.length = 63 := rfl
theorem dualPrepULoMainCode_encodable : dualPrepULoMainCode.all isEncodable = true := by decide
theorem dualPrepULoCode_encodable : dualPrepULoCode.all isEncodable = true := by
  unfold dualPrepULoCode
  simp only [List.all_append, dualPrepULoMainCode_encodable, biRoundShiftWordsCode_encodable, Bool.and_self]

/-- Cycle budget for `dualPrepULoCode`. -/
def prepULoCyc (k L_lo : Nat) : Nat :=
  22 + k * (5 + k * (32 + 10 * L_lo))

private theorem prepULo_inner_step {regions : MemoryRegions} {image : Image}
    {base i j : Nat} {d : PrepULoDesc} {s0 st : State}
    (hslice : SliceAt image base dualPrepULoCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoCode.length) < 2 ^ 64)
    (hi : i < d.k) (_hij : i < j) (hj : j < d.k)
    (hlo_fit : -(2 ^ (64 * d.L_lo - 1) : Int) ≤
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh)
    (hhi_fit : roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh <
      (2 ^ (64 * d.L_lo - 1) : Int))
    (hpc : st.pc = pcAt (base + 15))
    (hmem0 : MemExcept s0 st d.ModRange)
    (hcs_save : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      st.getReg r = s0.getReg r)
    (hs0 : st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr)
    (hs1 : st.getReg .x9 = BitVec.ofNat 64 d.save_ptr)
    (hs2 : st.getReg .x18 = BitVec.ofNat 64 d.k)
    (hs3 : st.getReg .x19 = BitVec.ofNat 64 i)
    (hs4 : st.getReg .x20 = BitVec.ofNat 64 j)
    (hs5 : st.getReg .x21 = BitVec.ofNat 64 d.L_lo) :
    let loE := d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)
    let hiE := d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)
    ∃ st' : State, GuardedRunsLe regions image st st' (32 + 10 * d.L_lo) (32 + 10 * d.L_lo) ∧
      st'.pc = pcAt (base + 15) ∧
      MemOnlyIn st st' loE (loE + 8 * d.L_lo) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        st'.getReg r = s0.getReg r) ∧
      st'.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧
      st'.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
      st'.getReg .x18 = BitVec.ofNat 64 d.k ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧
      st'.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
      getS st' loE d.L_lo = roundShiftWords (getS s0 hiE d.L_hi) d.sh := by
  dsimp only
  have hsl_m : SliceAt image base dualPrepULoMainCode := hslice.left
  have hsl_rs : SliceAt image (base + 42) biRoundShiftWordsCode := by
    have h := hslice.right; rw [dualPrepULoMainCode_length] at h; exact h
  have hk_b := hok.hk_bound; have hLhi_b := hok.hLhi_bound; have hfit := hok.hfit_in; have hLlo_p := hok.hLlo_pos
  have hik_j : i * d.k + j < d.k * d.k := by
    have h1 : (i + 1) * d.k ≤ d.k * d.k := Nat.mul_le_mul_right d.k hi; rw [Nat.succ_mul] at h1; omega
  have hlo_idx : ((i * d.k + j) + 1) * d.L_lo ≤ d.k * d.k * d.L_lo := Nat.mul_le_mul_right d.L_lo hik_j
  rw [Nat.succ_mul] at hlo_idx
  have hhi_idx : ((i * d.k + j) + 1) * d.L_hi ≤ d.k * d.k * d.L_hi := Nat.mul_le_mul_right d.L_hi hik_j
  rw [Nat.succ_mul] at hhi_idx
  have hkk_hi : d.k * d.k * d.L_hi < 2 ^ 54 := by
    have : d.k * d.k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hk_b hk_b
    have : d.k * d.k * d.L_hi < (2 ^ 16 * 2 ^ 16) * 2 ^ 20 := Nat.mul_lt_mul_of_le_of_lt this hLhi_b (by positivity)
    omega
  have hkk_lo : d.k * d.k * d.L_lo ≤ d.k * d.k * d.L_hi := Nat.mul_le_mul_left _ (by omega)
  have hdesc_st : ∀ idx, idx < 7 → rdW st (d.desc_ptr + 8 * idx) = rdW s0 (d.desc_ptr + 8 * idx) := fun idx hidx =>
    hmem0.rdW_eq (by have := hok.hdesc.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hok.hdisj_dh with h | h <;> omega
      · rcases hok.hdisj_ds with h | h <;> omega)
  have hlt_jk : (st.getReg .x20).toNat < (st.getReg .x18).toNat := by
    rw [hs4, hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl_m (k := 15) (by decide) hpc) hpc hlt_jk
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_m (k := 16) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_m (k := 17) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx6_4, hr4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_m (k := 18) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx6_5, hr5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl_m (k := 19) (by decide) hp4) hp4 (by decide)
  have had40 : t5.getReg .x8 + signExtend12 (BitVec.ofNat 12 40) = BitVec.ofNat 64 (d.desc_ptr + 8 * 5) := by
    rw [hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hs0,
        show signExtend12 (BitVec.ofNat 12 40) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨t6, rt6, hp6, hm6, hx7_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 20) (by decide) hp5) hp5 hok.hdesc (by decide) had40 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx10_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_m (k := 21) (by decide) hp6) hp6 (by decide)
  have had8 : t7.getReg .x8 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (d.desc_ptr + 8 * 1) := by
    rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide),
        hr2 .x8 (by decide), hr1 .x8, hs0, show signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨t8, rt8, hp8, hm8, hx6_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 22) (by decide) hp7) hp7 hok.hdesc (by decide) had8 (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_m (k := 23) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx5_10, hr10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl_m (k := 24) (by decide) hp9) hp9 (by decide)
  have had32 : t10.getReg .x8 + signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 (d.desc_ptr + 8 * 4) := by
    rw [hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide),
        hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hs0,
        show signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨t11, rt11, hp11, hm11, hx7_11, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 25) (by decide) hp10) hp10 hok.hdesc (by decide) had32 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx11_12, hr12⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_m (k := 26) (by decide) hp11) hp11 (by decide)
  have had24 : t12.getReg .x8 + signExtend12 (BitVec.ofNat 12 24) = BitVec.ofNat 64 (d.desc_ptr + 8 * 3) := by
    rw [hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide),
        hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide),
        hr2 .x8 (by decide), hr1 .x8, hs0, show signExtend12 (BitVec.ofNat 12 24) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨t13, rt13, hp13, hm13, hx12_13, hr13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 27) (by decide) hp12) hp12 hok.hdesc (by decide) had24 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx13_14, hr14⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_m (k := 28) (by decide) hp13) hp13 (by decide)
  obtain ⟨t15, rt15, hp15, hm15, hx1_15, hr15⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hsl_m (k := 29) (by decide) hp14) hp14
      (mp_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm15 : t15.mem = st.mem :=
    hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))
  have hcs15 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t15.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr15 r h1).trans ((hr14 r hne.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.1).trans
      ((hr12 r hne.2.2.2.2.1).trans ((hr11 r hne.2.2.1).trans ((hr10 r hne.1).trans
        ((hr9 r hne.1).trans ((hr8 r hne.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.1).trans
          ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r))))))))))))))
  have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (i * d.k + j) := by
    rw [hx5_3, hx5_2, hr1 .x19, hs3, hr1 .x18, hs2, hr2 .x20 (by decide), hr1 .x20, hs4,
        mp_mul_bv _ _, bv64_add]
  have hx10_15 : t15.getReg .x10 = BitVec.ofNat 64 (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) := by
    rw [hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10 (by decide),
        hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide),
        hx10_7, hx7_6, hr6 .x6 (by decide), hx6_5, hx6_4, h5_3, hr3 .x21 (by decide), hr2 .x21 (by decide),
        hr1 .x21, hs5, mp_mul_bv _ _, slli3_eq_mul8' (by omega)]
    have hulo_rd : rdW t5 (d.desc_ptr + 8 * 5) = BitVec.ofNat 64 d.u_lo_ptr :=
      (by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1] : rdW t5 _ = rdW st _).trans
        ((hdesc_st 5 (by decide)).trans hdesc.2.2.2.2.2.1)
    rw [hulo_rd, bv64_add]
  have hx11_15 : t15.getReg .x11 = BitVec.ofNat 64 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) := by
    rw [hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12, hx7_11,
        hr11 .x5 (by decide), hx5_10, hx5_9, hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide),
        hr5 .x5 (by decide), hr4 .x5 (by decide), h5_3, hx6_8]
    have hlhi_rd : rdW t7 (d.desc_ptr + 8 * 1) = BitVec.ofNat 64 d.L_hi :=
      (by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t7 _ = rdW st _).trans
        ((hdesc_st 1 (by decide)).trans hdesc.2.1)
    have huhi_rd : rdW t10 (d.desc_ptr + 8 * 4) = BitVec.ofNat 64 d.u_hi_ptr :=
      (by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t10 _ = rdW st _).trans
        ((hdesc_st 4 (by decide)).trans hdesc.2.2.2.2.1)
    rw [hlhi_rd, huhi_rd, mp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hx12_15 : t15.getReg .x12 = BitVec.ofNat 64 d.sh := by
    rw [hr15 .x12 (by decide), hr14 .x12 (by decide), hx12_13]
    exact (by unfold rdW MachineState.getMem; rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t12 _ = rdW st _).trans
      ((hdesc_st 3 (by decide)).trans hdesc.2.2.2.1)
  have hx13_15 : t15.getReg .x13 = BitVec.ofNat 64 d.L_lo := by
    rw [hr15 .x13 (by decide), hx13_14]
    exact (hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans
      ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans
        ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans
          ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hs5))))))))))))
  have huhi_t15 : getS t15 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi =
      getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi :=
    getS_congr_ptr fun m hm =>
      (by unfold rdW MachineState.getMem; rw [hm15] : rdW t15 _ = rdW st _).trans
        (hmem0.rdW_eq (by have := hok.huhi.lt_pow64; omega) (by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases hok.hdisj_lh with h | h <;> omega
          · rcases hok.hdisj_sh with h | h <;> omega))
  have hlo_buf : BufOk regions image (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) d.L_lo true :=
    hok.hulo.sub (off := (i * d.k + j) * d.L_lo) (by omega)
  have hhi_buf : BufOk regions image (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi false :=
    hok.huhi.sub (off := (i * d.k + j) * d.L_hi) (by omega)
  have hdisj_e : (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) + 8 * d.L_lo ≤ d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi) ∨
      (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) + 8 * d.L_hi ≤ d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo) := by
    rcases hok.hdisj_lh with h | h <;> [left; right] <;> omega
  obtain ⟨r1, rr1, hpr1, hnt_r1, hmem_r1, hval_r1⟩ :=
    biRoundShiftWords_spec (ret := base + 30) hsl_rs hlo_buf hhi_buf hdisj_e hLlo_p hfit (by omega)
      (by rw [huhi_t15]; exact hlo_fit) (by rw [huhi_t15]; exact hhi_fit)
      (by rw [dualPrepULoCode_length] at hbase; omega) hp15
      (by rw [hx1_15, show base + 15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 30 by omega])
      hx10_15 hx11_15 hx12_15 hx13_15
  obtain ⟨e1, re1, hpe1, hme1, hx20_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 30) (by decide) hpr1) hpr1 (by decide)
      ((hnt_r1 .x20 (by decide)).trans ((hcs15 .x20 (by decide) (by decide)).trans hs4)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hsl_m (k := 31) (by decide) hpe1) hpe1
      (mp_pcAt_jl base (by omega) (by decide) (by decide))
  have r1_15 := ((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15)
  have hrun := ((GuardedRunsLe.of_exact r1_15).thenDo rr1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  have hcs_e2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x20 → e2.getReg r = st.getReg r := fun r hr h1 h20 =>
    (hre2 r).trans ((hre1 r h20).trans ((hnt_r1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs15 r hr h1)))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpe2,
    ((MemOnlyIn.of_mem_eq hm15 _ _).trans hmem_r1).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    fun r hr h1 h8 h9 h18 h19 h20 h21 => (hcs_e2 r hr h1 h20).trans (hcs_save r hr h1 h8 h9 h18 h19 h20 h21),
    (hcs_e2 .x8 (by decide) (by decide) (by decide)).trans hs0,
    (hcs_e2 .x9 (by decide) (by decide) (by decide)).trans hs1,
    (hcs_e2 .x18 (by decide) (by decide) (by decide)).trans hs2,
    (hcs_e2 .x19 (by decide) (by decide) (by decide)).trans hs3,
    (hre2 .x20).trans hx20_e1,
    (hcs_e2 .x21 (by decide) (by decide) (by decide)).trans hs5, ?_⟩
  rw [huhi_t15] at hval_r1
  exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]).trans hval_r1

private theorem prepULo_row_step {regions : MemoryRegions} {image : Image}
    {base i : Nat} {d : PrepULoDesc} {s0 p13 st : State}
    (hslice : SliceAt image base dualPrepULoCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoCode.length) < 2 ^ 64)
    (hi : i < d.k)
    (hfit : ∀ j < d.k, i < j →
      -(2 ^ (64 * d.L_lo - 1) : Int) ≤ roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh ∧
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh < (2 ^ (64 * d.L_lo - 1) : Int))
    (hpc_i : st.pc = pcAt (base + 13)) (hme_i : MemExcept s0 st d.ModRange)
    (hsv_i : ∀ m < 7, rdW st (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m))
    (hcs_i : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      st.getReg r = s0.getReg r)
    (hs0_i : st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr) (hs1_i : st.getReg .x9 = BitVec.ofNat 64 d.save_ptr)
    (hs2_i : st.getReg .x18 = BitVec.ofNat 64 d.k) (hs3_i : st.getReg .x19 = BitVec.ofNat 64 i)
    (hs5_i : st.getReg .x21 = BitVec.ofNat 64 d.L_lo)
    (hok_i : ∀ r < i, ∀ c < d.k, r < c →
      getS st (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.k + c) * d.L_hi)) d.L_hi) d.sh) :
    ∃ st', GuardedRunsLe regions image st st' (5 + d.k * (32 + 10 * d.L_lo)) (5 + d.k * (32 + 10 * d.L_lo)) ∧
      MemExcept st st' d.ModRange ∧ st'.pc = pcAt (base + 13) ∧ MemExcept s0 st' d.ModRange ∧
      (∀ m < 7, rdW st' (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        st'.getReg r = s0.getReg r) ∧
      st'.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ st'.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
      st'.getReg .x18 = BitVec.ofNat 64 d.k ∧ st'.getReg .x19 = BitVec.ofNat 64 (i + 1) ∧
      st'.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
      (∀ r < i + 1, ∀ c < d.k, r < c →
        getS st' (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
        roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.k + c) * d.L_hi)) d.L_hi) d.sh) := by
  have hsl_m : SliceAt image base dualPrepULoMainCode := hslice.left
  have hk_b := hok.hk_bound
  have hlt_ik : (st.getReg .x19).toNat < (st.getReg .x18).toNat := by
    rw [hs3_i, hs2_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl_m (k := 13) (by decide) hpc_i) hpc_i hlt_ik
  obtain ⟨b2, rb2, hpb2, hmb2, hx20_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 14) (by decide) hpb1) hpb1 (by decide) ((hrb1 .x19).trans hs3_i) (by decide)
  let JInv : Nat → State → Prop := fun step u =>
    u.pc = pcAt (base + 15) ∧ MemExcept s0 u d.ModRange ∧
    (∀ m < 7, rdW u (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → u.getReg r = s0.getReg r) ∧
    u.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ u.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
    u.getReg .x18 = BitVec.ofNat 64 d.k ∧ u.getReg .x19 = BitVec.ofNat 64 i ∧
    u.getReg .x20 = BitVec.ofNat 64 (i + 1 + step) ∧ u.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
    (∀ r < i, ∀ c < d.k, r < c → getS u (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo = roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.k + c) * d.L_hi)) d.L_hi) d.sh) ∧
    (∀ c, i < c → c < i + 1 + step → getS u (d.u_lo_ptr + 8 * ((i * d.k + c) * d.L_lo)) d.L_lo = roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + c) * d.L_hi)) d.L_hi) d.sh)
  have hj0 : JInv 0 b2 := ⟨hpb2, hme_i.trans (MemExcept.of_mem_eq (hmb2.trans hmb1) _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hmb2, hmb1] : rdW b2 _ = rdW st _).trans (hsv_i m hm),
    fun r hr h1 h8 h9 h18 h19 h20 h21 => (hrb2 r h20).trans ((hrb1 r).trans (hcs_i r hr h1 h8 h9 h18 h19 h20 h21)),
    (hrb2 .x8 (by decide)).trans ((hrb1 .x8).trans hs0_i), (hrb2 .x9 (by decide)).trans ((hrb1 .x9).trans hs1_i),
    (hrb2 .x18 (by decide)).trans ((hrb1 .x18).trans hs2_i), (hrb2 .x19 (by decide)).trans ((hrb1 .x19).trans hs3_i),
    by rw [hx20_b2, Nat.add_zero], (hrb2 .x21 (by decide)).trans ((hrb1 .x21).trans hs5_i),
    fun r hr c hc hrc => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb2, hmb1]).trans (hok_i r hr c hc hrc),
    fun _ h1 h2 => absurd h2 (by omega)⟩
  have hjstep : ∀ step u, step < d.k - (i + 1) → JInv step u →
      ∃ u', GuardedRunsLe regions image u u' (32 + 10 * d.L_lo) (32 + 10 * d.L_lo) ∧ MemExcept u u' d.ModRange ∧ JInv (step + 1) u' := by
    intro step u hstep ⟨hpc_u, hme_u, hsv_u, hcs_u, h8, h9, h18, h19, h20, h21, hprev, hcur⟩
    have hjlt : i + 1 + step < d.k := by omega
    have hfit_e := hfit (i + 1 + step) hjlt (by omega)
    obtain ⟨u', ru', hpc', hmem', hcs', h8', h9', h18', h19', h20', h21', hval'⟩ :=
      prepULo_inner_step hslice hok hdesc hbase hi (by omega) hjlt hfit_e.1 hfit_e.2 hpc_u hme_u hcs_u h8 h9 h18 h19 h20 h21
    have hidx : ((i * d.k + (i + 1 + step)) + 1) * d.L_lo ≤ d.k * d.k * d.L_lo := by
      have h1 : (i + 1) * d.k ≤ d.k * d.k := Nat.mul_le_mul_right d.k hi; rw [Nat.succ_mul] at h1
      exact Nat.mul_le_mul_right d.L_lo (by omega)
    rw [Nat.succ_mul] at hidx
    have hme_mod : MemExcept u u' d.ModRange := MemExcept.of_memOnlyIn hmem' fun _ h1 h2 => Or.inl ⟨by omega, by omega⟩
    refine ⟨u', ru', hme_mod, hpc', hme_u.trans hme_mod,
      fun m hm => (hmem'.rdW_eq (by have := hok.hsave.lt_pow64; omega) (by rcases hok.hdisj_ls with h | h <;> [right; left] <;> omega)).trans (hsv_u m hm),
      hcs', h8', h9', h18', h19', by rw [h20', Nat.add_assoc], h21', ?_, ?_⟩
    · intro r hr c hc hrc
      have hlt_rc : (r * d.k + c + 1) * d.L_lo ≤ (i * d.k + (i + 1 + step)) * d.L_lo := by
        have h1 : (r + 1) * d.k ≤ i * d.k := Nat.mul_le_mul_right d.k hr; rw [Nat.succ_mul] at h1
        exact Nat.mul_le_mul_right d.L_lo (by omega)
      rw [Nat.succ_mul] at hlt_rc
      exact (getS_congr_ptr fun m hm => hmem'.rdW_eq (by have := hok.hulo.lt_pow64; omega) (by left; omega)).trans (hprev r hr c hc hrc)
    · intro c h1 h2
      by_cases hceq : c = i + 1 + step
      · subst hceq; exact hval'
      · have hlt_c : (i * d.k + c + 1) * d.L_lo ≤ (i * d.k + (i + 1 + step)) * d.L_lo := Nat.mul_le_mul_right d.L_lo (by omega)
        rw [Nat.succ_mul] at hlt_c
        exact (getS_congr_ptr fun m hm => hmem'.rdW_eq (by have := hok.hulo.lt_pow64; omega) (by left; omega)).trans (hcur c h1 (by omega))
  obtain ⟨u3, rjloop, hmj, hpc3, hme_u3, hsv3, hcs3, h8_3, h9_3, h18_3, h19_3, h20_3, h21_3, hprev3, hcur3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b d.ModRange) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) (d.k - (i + 1)) hjstep hj0
  have hge_j : (u3.getReg .x18).toNat ≤ (u3.getReg .x20).toNat := by rw [h20_3, h18_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl_m (k := 15) (by decide) hpc3) hpc3 hge_j (mp_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpe2, hme2, hx19_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 32) (by decide) hpe1) hpe1 (by decide) ((hre1 .x19).trans h19_3) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_m (k := 33) (by decide) hpe2) hpe2 (mp_pcAt_jl base (by omega) (by decide) (by decide))
  have hcyc_le : (d.k - (i + 1)) * (32 + 10 * d.L_lo) ≤ d.k * (32 + 10 * d.L_lo) := Nat.mul_le_mul_right _ (by omega)
  have hrun := ((GuardedRunsLe.of_exact (rb1.thenDo rb2)).thenDo rjloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  have hm_e : e3.mem = u3.mem := hme3.trans (hme2.trans hme1)
  refine ⟨e3, hrun.mono (by omega) (by omega), ((MemExcept.of_mem_eq (hmb2.trans hmb1) _).trans hmj).trans (MemExcept.of_mem_eq hm_e _),
    hpe3, hme_u3.trans (MemExcept.of_mem_eq hm_e _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hm_e] : rdW e3 _ = rdW u3 _).trans (hsv3 m hm),
    fun r hr h1 h8 h9 h18 h19 h20 h21 => (hre3 r).trans ((hre2 r h19).trans ((hre1 r).trans (hcs3 r hr h1 h8 h9 h18 h19 h20 h21))),
    (hre3 .x8).trans ((hre2 .x8 (by decide)).trans ((hre1 .x8).trans h8_3)),
    (hre3 .x9).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9).trans h9_3)),
    (hre3 .x18).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18).trans h18_3)),
    (hre3 .x19).trans hx19_e2, (hre3 .x21).trans ((hre2 .x21 (by decide)).trans ((hre1 .x21).trans h21_3)), ?_⟩
  intro r hr c hc hrc
  rw [getS_congr_ptr (s1 := e3) (s2 := u3) (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_e])]
  by_cases hri : r = i
  · subst hri; exact hcur3 c hrc (by omega)
  · exact hprev3 r (by omega) c hc hrc

/-- **Master Relocatable Spec for `dualPrepULoCode` (63 instrs):**
Rounds every strictly upper entry `U_hi[i, j]` (`0 ≤ i < j < k`) right by `d.sh` 64-bit words
into `U_lo[i, j]` (`d.L_lo` limbs), preserving ALL `IsCalleeSaved` and touching ONLY `d.ModRange`. -/
theorem dualPrepULo_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {d : PrepULoDesc} {s0 : State}
    (hslice : SliceAt image base dualPrepULoCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 d.desc_ptr)
    (hfit : ∀ i < d.k, ∀ j < d.k, i < j →
      -(2 ^ (64 * d.L_lo - 1) : Int) ≤ roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh ∧
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh < (2 ^ (64 * d.L_lo - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (prepULoCyc d.k d.L_lo) (prepULoCyc d.k d.L_lo) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf d.ModRange ∧
      (∀ i < d.k, ∀ j < d.k, i < j →
        getS sf (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) d.L_lo =
        roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.k + j) * d.L_hi)) d.L_hi) d.sh) := by
  have hsl_m : SliceAt image base dualPrepULoMainCode := hslice.left
  have hk_b := hok.hk_bound
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  -- Prologue (0..12): save 7 regs and load s0..s5
  have had48 : s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 (d.desc_ptr + 8 * 6) := by
    rw [hx10, show signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨p1, rp1, hp1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 0) (by decide) hpc0) hpc0 hok.hdesc (by decide) had48 (by decide)
  have hx5_sv : p1.getReg .x5 = BitVec.ofNat 64 d.save_ptr := hx5_1.trans hdesc.2.2.2.2.2.2
  have hsv_a : ∀ (st : State) (off : Nat), st.getReg .x5 = BitVec.ofNat 64 d.save_ptr → off < 7 →
      st.getReg .x5 + signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (d.save_ptr + 8 * off) := fun st off h5 hoff => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (8 * off) := by
      interval_cases off <;> decide
    rw [h5, hse, bv64_add]
  obtain ⟨p2, rp2, hp2, hsd0, hso0, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 1) (by decide) hp1) hp1 hok.hsave (by decide) (hsv_a p1 0 hx5_sv (by decide))
  obtain ⟨p3, rp3, hp3, hsd1, hso1, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 2) (by decide) hp2) hp2 hok.hsave (by decide) (hsv_a p2 1 ((hr2 .x5).trans hx5_sv) (by decide))
  obtain ⟨p4, rp4, hp4, hsd2, hso2, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 3) (by decide) hp3) hp3 hok.hsave (by decide) (hsv_a p3 2 ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv)) (by decide))
  obtain ⟨p5, rp5, hp5, hsd3, hso3, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 4) (by decide) hp4) hp4 hok.hsave (by decide) (hsv_a p4 3 ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv))) (by decide))
  obtain ⟨p6, rp6, hp6, hsd4, hso4, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 5) (by decide) hp5) hp5 hok.hsave (by decide) (hsv_a p5 4 ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv)))) (by decide))
  obtain ⟨p7, rp7, hp7, hsd5, hso5, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 6) (by decide) hp6) hp6 hok.hsave (by decide) (hsv_a p6 5 ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv))))) (by decide))
  obtain ⟨p8, rp8, hp8, hsd6, hso6, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 7) (by decide) hp7) hp7 hok.hsave (by decide) (hsv_a p7 6 ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv)))))) (by decide))
  obtain ⟨p9, rp9, hp9, hm9, hx8_9, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_m (k := 8) (by decide) hp8) hp8 (by decide)
  obtain ⟨p10, rp10, hp10, hm10, hx9_10, hr10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_m (k := 9) (by decide) hp9) hp9 (by decide)
  have hm_sv : MemExcept s0 p10 d.ModRange := by
    have hst : ∀ a, a < 2 ^ 64 → ¬InRange a d.save_ptr (d.save_ptr + 56) → rdW p8 a = rdW s0 a := fun a ha hnot => by
      have hn : ∀ m < 7, a ≠ d.save_ptr + 8 * m := fun m hm he => hnot ⟨by omega, by omega⟩
      exact (hso6 a ha (hn 6 (by decide))).trans ((hso5 a ha (hn 5 (by decide))).trans
        ((hso4 a ha (hn 4 (by decide))).trans ((hso3 a ha (hn 3 (by decide))).trans
          ((hso2 a ha (hn 2 (by decide))).trans ((hso1 a ha (hn 1 (by decide))).trans
            ((hso0 a ha (hn 0 (by decide))).trans (by unfold rdW MachineState.getMem; rw [hm1])))))))
    intro a ha hnot
    exact (by unfold rdW MachineState.getMem; rw [hm10, hm9] : rdW p10 a = rdW p8 a).trans
      (hst a ha fun h => hnot (Or.inr h))
  have hx8_10 : p10.getReg .x8 = BitVec.ofNat 64 d.desc_ptr :=
    (hr10 .x8 (by decide)).trans (hx8_9.trans ((hr8 .x10).trans ((hr7 .x10).trans ((hr6 .x10).trans ((hr5 .x10).trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)))))))))
  have hx9_10' : p10.getReg .x9 = BitVec.ofNat 64 d.save_ptr :=
    hx9_10.trans ((hr9 .x5 (by decide)).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_sv))))))))
  have had0 : p10.getReg .x8 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (d.desc_ptr + 8 * 0) := by
    rw [hx8_10, show signExtend12 (BitVec.ofNat 12 0) = 0#64 by decide, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨p11, rp11, hp11, hm11, hx18_11, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 10) (by decide) hp10) hp10 hok.hdesc (by decide) had0 (by decide)
  have had16 : p11.getReg .x8 + signExtend12 (BitVec.ofNat 12 16) = BitVec.ofNat 64 (d.desc_ptr + 8 * 2) := by
    rw [hr11 .x8 (by decide), hx8_10, show signExtend12 (BitVec.ofNat 12 16) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨p12, rp12, hp12, hm12, hx21_12, hr12⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 11) (by decide) hp11) hp11 hok.hdesc (by decide) had16 (by decide)
  obtain ⟨p13, rp13, hp13, hm13, hx19_13, hr13⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl_m (k := 12) (by decide) hp12) hp12 (by decide)
  rw [sext12_zero] at hx19_13
  have hm_p13 : MemExcept s0 p13 d.ModRange := hm_sv.trans (MemExcept.of_mem_eq (hm13.trans (hm12.trans hm11)) _)
  have hsaved_p13 :
      rdW p13 (d.save_ptr + 0) = s0.getReg .x1 ∧ rdW p13 (d.save_ptr + 8) = s0.getReg .x8 ∧
      rdW p13 (d.save_ptr + 16) = s0.getReg .x9 ∧ rdW p13 (d.save_ptr + 24) = s0.getReg .x18 ∧
      rdW p13 (d.save_ptr + 32) = s0.getReg .x19 ∧ rdW p13 (d.save_ptr + 40) = s0.getReg .x20 ∧
      rdW p13 (d.save_ptr + 48) = s0.getReg .x21 := by
    have hlt := hok.hsave.lt_pow64
    have hm13_8 : p13.mem = p8.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
    have hreg_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := hr1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans ((hso5 _ (by omega) (by omega)).trans ((hso4 _ (by omega) (by omega)).trans ((hso3 _ (by omega) (by omega)).trans ((hso2 _ (by omega) (by omega)).trans ((hso1 _ (by omega) (by omega)).trans (hsd0.trans (hreg_p1 .x1 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans ((hso5 _ (by omega) (by omega)).trans ((hso4 _ (by omega) (by omega)).trans ((hso3 _ (by omega) (by omega)).trans ((hso2 _ (by omega) (by omega)).trans (hsd1.trans ((hr2 .x8).trans (hreg_p1 .x8 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans ((hso5 _ (by omega) (by omega)).trans ((hso4 _ (by omega) (by omega)).trans ((hso3 _ (by omega) (by omega)).trans (hsd2.trans ((hr3 .x9).trans ((hr2 .x9).trans (hreg_p1 .x9 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans ((hso5 _ (by omega) (by omega)).trans ((hso4 _ (by omega) (by omega)).trans (hsd3.trans ((hr4 .x18).trans ((hr3 .x18).trans ((hr2 .x18).trans (hreg_p1 .x18 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans ((hso5 _ (by omega) (by omega)).trans (hsd4.trans ((hr5 .x19).trans ((hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans (hreg_p1 .x19 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans ((hso6 _ (by omega) (by omega)).trans (hsd5.trans ((hr6 .x20).trans ((hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans (hreg_p1 .x20 (by decide)))))))))
    · exact (by unfold rdW MachineState.getMem; rw [hm13_8] : rdW p13 _ = rdW p8 _).trans (hsd6.trans ((hr7 .x21).trans ((hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans (hreg_p1 .x21 (by decide)))))))))
  have hx18_13 : p13.getReg .x18 = BitVec.ofNat 64 d.k := by
    rw [hr13 .x18 (by decide), hr12 .x18 (by decide), hx18_11]
    refine (hm_sv.rdW_eq (by have := hok.hdesc.lt_pow64; omega) ?_).trans hdesc.1
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases hok.hdisj_dh with h | h <;> omega
    · rcases hok.hdisj_ds with h | h <;> omega
  have hx21_13 : p13.getReg .x21 = BitVec.ofNat 64 d.L_lo := by
    rw [hr13 .x21 (by decide), hx21_12]
    refine (by unfold rdW MachineState.getMem; rw [hm11] : rdW p11 _ = rdW p10 _).trans ((hm_sv.rdW_eq (by have := hok.hdesc.lt_pow64; omega) ?_).trans hdesc.2.2.1)
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases hok.hdisj_dh with h | h <;> omega
    · rcases hok.hdisj_ds with h | h <;> omega
  -- Outer i-loop
  let IInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 13) ∧ MemExcept s0 st d.ModRange ∧
    (∀ m < 7, rdW st (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      st.getReg r = s0.getReg r) ∧
    st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ st.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
    st.getReg .x18 = BitVec.ofNat 64 d.k ∧ st.getReg .x19 = BitVec.ofNat 64 i ∧
    st.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
    (∀ r < i, ∀ c < d.k, r < c →
      getS st (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.k + c) * d.L_hi)) d.L_hi) d.sh)
  have hi0 : IInv 0 p13 := ⟨hp13, hm_p13, fun _ _ => rfl,
    fun r hr h1 h8 h9 h18 h19 h20 h21 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr13 r h19).trans ((hr12 r h21).trans ((hr11 r h18).trans ((hr10 r h9).trans ((hr9 r h8).trans
        ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5))))))))))))
    , (hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)),
    (hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hx9_10')),
    hx18_13, hx19_13, hx21_13, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have histep : ∀ i st, i < d.k → IInv i st →
      ∃ st', GuardedRunsLe regions image st st' (5 + d.k * (32 + 10 * d.L_lo)) (5 + d.k * (32 + 10 * d.L_lo)) ∧
        MemExcept st st' d.ModRange ∧ IInv (i + 1) st' :=
    fun i st hi ⟨hpc_i, hme_i, hsv_i, hcs_i, hs0_i, hs1_i, hs2_i, hs3_i, hs5_i, hok_i⟩ =>
      prepULo_row_step hslice hok hdesc hbase hi (hfit i hi) hpc_i hme_i hsv_i hcs_i hs0_i hs1_i hs2_i hs3_i hs5_i hok_i
  obtain ⟨q0, riloop, _, hpq0, hme_q0, hsv_q0, hcs_q0, _, hs1_q0, hs2_q0, hs3_q0, _, hok_q0⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b d.ModRange)
      (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) d.k histep hi0
  have hge_i : (q0.getReg .x18).toNat ≤ (q0.getReg .x19).toNat := by
    rw [hs3_q0, hs2_q0, bv64_toNat_eq (by omega)]
  obtain ⟨q1, rq1, hpq1, hmq1, hrq1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl_m (k := 13) (by decide) hpq0) hpq0 hge_i (mp_pcAt_br base (by omega) (by decide) (by decide))
  -- Epilogue (34..41): restore 7 regs and ret
  have hld_a : ∀ (st : State) (off : Nat), st.getReg .x9 = BitVec.ofNat 64 d.save_ptr → off < 7 →
      st.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (d.save_ptr + 8 * off) := fun st off h9 hoff => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (8 * off) := by
      interval_cases off <;> decide
    rw [h9, hse, bv64_add]
  obtain ⟨q2, rq2, hpq2, hmq2, hx1_q2, hrq2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 34) (by decide) hpq1) hpq1 hok.hsave.toRead (by decide) (hld_a q1 0 ((hrq1 .x9).trans hs1_q0) (by decide)) (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx8_q3, hrq3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 35) (by decide) hpq2) hpq2 hok.hsave.toRead (by decide) (hld_a q2 1 ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0)) (by decide)) (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx18_q4, hrq4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 36) (by decide) hpq3) hpq3 hok.hsave.toRead (by decide) (hld_a q3 3 ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0))) (by decide)) (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx19_q5, hrq5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 37) (by decide) hpq4) hpq4 hok.hsave.toRead (by decide) (hld_a q4 4 ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0)))) (by decide)) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx20_q6, hrq6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 38) (by decide) hpq5) hpq5 hok.hsave.toRead (by decide) (hld_a q5 5 ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0))))) (by decide)) (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx21_q7, hrq7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 39) (by decide) hpq6) hpq6 hok.hsave.toRead (by decide) (hld_a q6 6 ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0)))))) (by decide)) (by decide)
  obtain ⟨q8, rq8, hpq8, hmq8, hx9_q8, hrq8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 40) (by decide) hpq7) hpq7 hok.hsave.toRead (by decide) (hld_a q7 2 ((hrq7 .x9 (by decide)).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9).trans hs1_q0))))))) (by decide)) (by decide)
  have hx1_q8 : q8.getReg .x1 = pcAt ret := by
    rw [hrq8 .x1 (by decide), hrq7 .x1 (by decide), hrq6 .x1 (by decide), hrq5 .x1 (by decide),
        hrq4 .x1 (by decide), hrq3 .x1 (by decide), hx1_q2]
    exact (by unfold rdW MachineState.getMem; rw [hmq1] : rdW q1 _ = rdW q0 _).trans
      ((hsv_q0 0 (by decide)).trans (hsaved_p13.1.trans hra))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hsl_m (k := 41) (by decide) hpq8) hpq8 hx1_q8 hret
  have rpro := ((((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11).thenDo rp12).thenDo rp13)
  have repi := ((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rsf)
  have hrun := ((GuardedRunsLe.of_exact rpro).thenDo riloop).thenDo (GuardedRunsLe.of_exact repi)
  have hmf_q0 : sf.mem = q0.mem := hmf.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))))))
  refine ⟨sf, hrun.mono (by unfold prepULoCyc; omega) (by unfold prepULoCyc; omega),
    hpf, ?_, hme_q0.trans (MemExcept.of_mem_eq hmf_q0 _), ?_⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hrf .x1).trans (hx1_q8.trans hra.symm)
    · rw [hrf .x8, hrq8 .x8 (by decide), hrq7 .x8 (by decide), hrq6 .x8 (by decide), hrq5 .x8 (by decide), hrq4 .x8 (by decide), hx8_q3]
      exact (by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW q0 _).trans ((hsv_q0 1 (by decide)).trans hsaved_p13.2.1)
    · rw [hrf .x9, hx9_q8]
      exact (by unfold rdW MachineState.getMem; rw [hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1] : rdW q7 _ = rdW q0 _).trans ((hsv_q0 2 (by decide)).trans hsaved_p13.2.2.1)
    · rw [hrf .x18, hrq8 .x18 (by decide), hrq7 .x18 (by decide), hrq6 .x18 (by decide), hrq5 .x18 (by decide), hx18_q4]
      exact (by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1] : rdW q3 _ = rdW q0 _).trans ((hsv_q0 3 (by decide)).trans hsaved_p13.2.2.2.1)
    · rw [hrf .x19, hrq8 .x19 (by decide), hrq7 .x19 (by decide), hrq6 .x19 (by decide), hx19_q5]
      exact (by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1] : rdW q4 _ = rdW q0 _).trans ((hsv_q0 4 (by decide)).trans hsaved_p13.2.2.2.2.1)
    · rw [hrf .x20, hrq8 .x20 (by decide), hrq7 .x20 (by decide), hx20_q6]
      exact (by unfold rdW MachineState.getMem; rw [hmq5, hmq4, hmq3, hmq2, hmq1] : rdW q5 _ = rdW q0 _).trans ((hsv_q0 5 (by decide)).trans hsaved_p13.2.2.2.2.2.1)
    · rw [hrf .x21, hrq8 .x21 (by decide), hx21_q7]
      exact (by unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1] : rdW q6 _ = rdW q0 _).trans ((hsv_q0 6 (by decide)).trans hsaved_p13.2.2.2.2.2.2)
    · exact (hrf .x22).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22).trans (hcs_q0 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x23).trans ((hrq8 .x23 (by decide)).trans ((hrq7 .x23 (by decide)).trans ((hrq6 .x23 (by decide)).trans ((hrq5 .x23 (by decide)).trans ((hrq4 .x23 (by decide)).trans ((hrq3 .x23 (by decide)).trans ((hrq2 .x23 (by decide)).trans ((hrq1 .x23).trans (hcs_q0 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x24).trans ((hrq8 .x24 (by decide)).trans ((hrq7 .x24 (by decide)).trans ((hrq6 .x24 (by decide)).trans ((hrq5 .x24 (by decide)).trans ((hrq4 .x24 (by decide)).trans ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24).trans (hcs_q0 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x25).trans ((hrq8 .x25 (by decide)).trans ((hrq7 .x25 (by decide)).trans ((hrq6 .x25 (by decide)).trans ((hrq5 .x25 (by decide)).trans ((hrq4 .x25 (by decide)).trans ((hrq3 .x25 (by decide)).trans ((hrq2 .x25 (by decide)).trans ((hrq1 .x25).trans (hcs_q0 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x26).trans ((hrq8 .x26 (by decide)).trans ((hrq7 .x26 (by decide)).trans ((hrq6 .x26 (by decide)).trans ((hrq5 .x26 (by decide)).trans ((hrq4 .x26 (by decide)).trans ((hrq3 .x26 (by decide)).trans ((hrq2 .x26 (by decide)).trans ((hrq1 .x26).trans (hcs_q0 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x27).trans ((hrq8 .x27 (by decide)).trans ((hrq7 .x27 (by decide)).trans ((hrq6 .x27 (by decide)).trans ((hrq5 .x27 (by decide)).trans ((hrq4 .x27 (by decide)).trans ((hrq3 .x27 (by decide)).trans ((hrq2 .x27 (by decide)).trans ((hrq1 .x27).trans (hcs_q0 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · intro i hi j hj hij
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_q0]).trans (hok_q0 i hi j hj hij)

end Compressor.Dual
